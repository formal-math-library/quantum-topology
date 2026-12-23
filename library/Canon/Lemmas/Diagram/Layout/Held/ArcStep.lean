/-
Moving one free arc to its chord, in a layout with held arcs.
-/
import Canon.Lemmas.Diagram.Layout.ArcStep
import Canon.Lemmas.Diagram.Layout.Held.Chord
import Canon.Lemmas.Diagram.Layout.Held.TopArc

/-!
# One free arc to its chord, with held arcs

The free arcs of a layout with held arcs are moved one by one, from the highest down, as in a
layout.  Where an arc passes over the region of the held arcs it is high, so it never meets them.

## Main definitions and results

* `Diagram.Layout.IsStageOff`: some free arcs lie in their regions and nothing else has changed.
* `Diagram.Layout.IsStageOff.next`: one more arc is moved.
-/

open scoped ContDiff Topology
open Set

noncomputable section

namespace Diagram.Layout

variable {k : ℕ} {F : Frame k} {H : Finset F.Arc} {O : Set (EuclideanSpace ℝ (Fin 2))} {η : ℝ}
  {rank : F.Arc → ℕ} {p q P : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)} {z Z : Fin k → ℝ → ℝ}
  {g : F.Arc}

/-- Near a point outside the arc no member of a family of corrections changes the function. -/
theorem Frame.eventually_updateArc_eq {E : Type*} [NormedAddCommGroup E] {f : Fin k → ℝ → E}
    {d : ℝ → ℝ → E} {u v : ℝ} {y : CirclePoint k} (hu : F.start g < u) (hv : v < F.stop g)
    (hd : ∀ s t, t ∉ Icc u v → d s t = 0) (hy : ¬ F.InArc g y) :
    ∀ᶠ r in 𝓝 y.2, ∀ s, F.updateArc g f (d s) y.1 r = f y.1 r := by
  classical
  have h := Frame.updateArc_eventuallyEq (f := fun _ _ => (0 : ℝ))
    (d := fun t => if t ∈ Icc u v then 1 else 0) hu hv (fun t ht => if_neg ht) hy
  filter_upwards [h] with r hr s
  simp only [Frame.updateArc, repeatCircle, zero_add] at hr ⊢
  split_ifs at hr ⊢ with h1 h2
  · exact absurd hr one_ne_zero
  · rw [hd s _ h2, add_zero]
  · rw [add_zero]

/-- The data `P`, `Z` arise from the layout `p`, `z` with held arcs: the free arcs of `T` lie in
their regions `A`, nothing else has changed, and the two data are joined off the held arcs. -/
structure IsStageOff (F : Frame k) (H : Finset F.Arc) (O : Set (EuclideanSpace ℝ (Fin 2)))
    (p : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)) (z : Fin k → ℝ → ℝ)
    (A : F.Arc → Set (EuclideanSpace ℝ (Fin 2))) (T : Finset F.Arc)
    (P : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)) (Z : Fin k → ℝ → ℝ) : Prop where
  /-- The data are joined. -/
  joined : JoinedOff (F.held H) O p z P Z
  /-- The projection is unchanged off the moved arcs. -/
  proj_eq : ∀ x : CirclePoint k, (∀ f ∈ T, ¬ F.InArc f x) → P x.1 x.2 = p x.1 x.2
  /-- The height is unchanged off the moved arcs. -/
  height_eq : ∀ x : CirclePoint k, (∀ f ∈ T, ¬ F.InArc f x) → Z x.1 x.2 = z x.1 x.2
  /-- The moved arcs are in their regions. -/
  mem : ∀ f ∈ T, ∀ x : CirclePoint k, F.InArc f x → P x.1 x.2 ∈ A f

variable {A : F.Arc → Set (EuclideanSpace ℝ (Fin 2))} {T : Finset F.Arc}

/-- Where the image of an inner point of the next arc is met from outside the arc, the arc is
higher and not prohibited. -/
theorem IsStageOff.of_meet (hlay : IsLayoutOff F H O η rank p z)
    (hst : IsStageOff F H O p z A T P Z) (hg : g ∉ F.tree) (hgH : g ∉ H) (hgT : g ∉ T)
    (hlow : ∀ e ∉ H, e ∉ F.tree → e ∉ T → rank e ≤ rank g)
    (havoid : ∀ f ∈ T, ∀ e ∉ H, e ∉ F.tree → e ≠ f → ∀ x, F.InArc e x → p x.1 x.2 ∉ A f)
    {x y : CirclePoint k} (hx : F.InArc g x) (hyH : y ∉ F.held H) (hy : ¬ F.InArc g y)
    (hxy : p x.1 x.2 = P y.1 y.2) : ¬ F.Prohibited η x ∧ Z y.1 y.2 < z x.1 x.2 := by
  by_cases hyT : ∃ f ∈ T, F.InArc f y
  · obtain ⟨f, hf, hfy⟩ := hyT
    exact absurd (hxy ▸ hst.mem f hf y hfy) (havoid f hf g hgH hg (fun e => hgT (e ▸ hf)) x hx)
  · push Not at hyT
    rw [hst.proj_eq y hyT] at hxy
    rw [hst.height_eq y hyT]
    have hns : ¬ SamePoint x y := fun e => hy (hx.congr e.symm)
    have hxP : ¬ F.Prohibited η x := fun hP =>
      hx.not_isPair (hlay.toIsProjection.isPair hP hxy hns)
    rcases F.core_or_inArc y with hc | ⟨e, he, hey⟩
    · exact absurd (hlay.toIsProjection.isPair (Frame.prohibited_of_core hlay.margin.1.le hc)
        hxy.symm fun e => hns e.symm).symm hx.not_isPair
    · have heg : g ≠ e := fun h => hy (h ▸ hey)
      have heH : e ∉ H := fun h => hyH (hey.mem_held h)
      rcases hlay.stacked g hgH e heH x y hg he hx hey hxy heg with h | h
      · exact absurd (hlow e heH he fun h' => hyT e h' hey) (not_le.2 h.1)
      · exact ⟨hxP, h.2⟩

open Classical in
set_option maxHeartbeats 1000000 in
/-- **One more arc is moved to its chord.** -/
theorem IsStageOff.next (hlay : IsLayoutOff F H O η rank p z) (hst : IsStageOff F H O p z A T P Z)
    (hg : g ∉ F.tree) (hgH : g ∉ H) (hgT : g ∉ T)
    (hlow : ∀ e ∉ H, e ∉ F.tree → e ∉ T → rank e ≤ rank g)
    (havoid : ∀ f ∈ T, ∀ e ∉ H, e ∉ F.tree → e ≠ f → ∀ x, F.InArc e x → p x.1 x.2 ∉ A f)
    {w : ℝ} {Q : ℝ → EuclideanSpace ℝ (Fin 2)} (hch : IsChordOff F H η p q g (A g) w Q)
    (hann : ∀ τ ∈ Icc (F.start g + η / 16) (F.start g + η) ∪
      Icc (F.stop g - η) (F.stop g - η / 16), z (F.comp g) τ = 0)
    {f : ℝ → ℝ} {m r : ℝ}
    (hf : IsProfile f (F.start g + η / 8) (F.start g + η / 4) (chordStop F η g - 6 * w) m
      (chordStop F η g - w) (chordStop F η g + w) r)
    (hbr : chordStop F η g + w < r) (hr : r ≤ F.stop g - η / 8) {M amp : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x : CirclePoint k, Z x.1 x.2 ≤ M) (hamp : M < amp * f (chordStop F η g + w)) :
    IsStageOff F H O p z A (insert g T) (F.updateArc g P (chordShift F p g Q))
      (F.updateArc g Z (liftShift F η z g amp f)) := by
  classical
  set i := F.comp g with hi
  set L := F.start g with hL
  set R := F.stop g with hR
  set b := chordStop F η g with hb
  set K := collapseMap b w with hKdef
  have hη := hlay.margin.1
  have hηg := hlay.margin.2 g
  have hLR := F.stop_le g
  have hw := hch.width_pos
  have hwη := hch.width_le
  have hbR : b = R - η / 4 := rfl
  have hm1 := hf.lt_max
  have hm2 := hf.max_lt
  have hamp0 : 0 < amp := by
    have := hf.pos_stop (by linarith) hbr
    by_contra h
    nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 h)) this.le]
  obtain ⟨hpz, hPZ⟩ := hst.joined.isSpatialOff
  have hgK : ∀ {x}, F.InArc g x → x ∉ F.held H := fun hx => hx.notMem_held hgH
  have hpO : ∀ {x}, F.InArc g x → p x.1 x.2 ∉ O := fun {x} hx h => hgK hx ((hlay.mem_iff x).1 h)
  -- inside the arc nothing has been changed
  have hfree : ∀ {x}, F.InArc g x → ∀ e ∈ T, ¬ F.InArc e x := fun hx e he he' =>
    hgT (hx.unique he' ▸ he)
  have hP : ∀ τ ∈ Ioo L R, P i τ = p i τ := fun τ hτ =>
    hst.proj_eq (i, τ) (hfree (Frame.inArc_of_mem hτ))
  have hZ : ∀ τ ∈ Ioo L R, Z i τ = z i τ := fun τ hτ =>
    hst.height_eq (i, τ) (hfree (Frame.inArc_of_mem hτ))
  -- the lift
  set dz := liftShift F η z g amp f with hdz
  have hzvan : ∀ t ∈ Ioo (L + η / 16) (R - η / 16), t < L + η / 8 ∨ R - η / 8 < t →
      amp * f t - z i t = 0 := fun t ht h => by
    rw [hf.eq_zero t (fun h' => by rcases h with h | h <;> linarith [h'.1, h'.2]), mul_zero,
      hann t (h.imp (fun h => ⟨ht.1.le, by linarith⟩) fun h => ⟨by linarith, ht.2.le⟩), sub_zero]
  have hdz0 : ∀ t, t ∉ Icc (L + η / 8) (R - η / 8) → dz t = 0 := fun t ht =>
    truncate_eq_zero hzvan ht
  have hdzs : ContDiff ℝ ∞ dz :=
    contDiff_truncate ((contDiff_const.mul hf.contDiff).sub (hlay.contDiff_height i))
      (by linarith) (by linarith) hzvan
  set Z₁ := F.updateArc g Z dz with hZ₁def
  have hZ₁s : ∀ j, ContDiff ℝ ∞ (Z₁ j) := fun j =>
    Frame.contDiff_updateArc (hPZ.contDiff_height j) hdzs (by linarith) (by linarith)
      (by linarith) hdz0
  have hZ₁per : ∀ j, Function.Periodic (Z₁ j) (2 * Real.pi) :=
    Frame.periodic_updateArc g dz hPZ.periodic_height
  have hZ₁out : ∀ x : CirclePoint k, ¬ F.InArc g x → Z₁ x.1 x.2 = Z x.1 x.2 := fun x hx =>
    Frame.updateArc_of_not_inArc (by linarith) (by linarith) hdz0 hx
  have hZ₁mid : ∀ τ ∈ Ioo (L + η / 16) (R - η / 16), Z₁ i τ = amp * f τ := fun τ hτ => by
    rw [hZ₁def, Frame.updateArc_of_mem g _ _ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩,
      hZ τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩, hdz, liftShift, truncate, if_pos hτ]
    ring
  have hZ₁end : ∀ τ ∈ Ioo L R, τ ∉ Ioo (L + η / 16) (R - η / 16) → Z₁ i τ = Z i τ :=
    fun τ hτ h => by
      rw [hZ₁def, Frame.updateArc_of_mem g _ _ hτ, hdz, liftShift, truncate, if_neg h, add_zero]
  have hZ₁d : ∀ τ ∈ Ioo (L + η / 16) (R - η / 16), deriv (Z₁ i) τ = amp * deriv f τ := by
    intro τ hτ
    rw [← deriv_const_mul amp (hf.contDiff.differentiable (by simp) τ)]
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hτ] with s hs using hZ₁mid s hs
  have horder : ∀ x ∉ F.held H, ∀ y ∉ F.held H, P x.1 x.2 = P y.1 y.2 →
      Z x.1 x.2 < Z y.1 y.2 → Z₁ x.1 x.2 < Z₁ y.1 y.2 := by
    intro x hxH y hyH hxy hlt
    by_cases hx : F.InArc g x <;> by_cases hy : F.InArc g y
    · rw [hst.proj_eq x (hfree hx), hst.proj_eq y (hfree hy)] at hxy
      exact absurd ((hlay.embedded g hgH x y hx hy hxy).apply_eq hPZ.periodic_height) hlt.ne
    · rw [hst.proj_eq x (hfree hx)] at hxy
      rw [hst.height_eq x (hfree hx)] at hlt
      exact absurd hlt (hst.of_meet hlay hg hgH hgT hlow havoid hx hyH hy hxy).2.not_gt
    · rw [hst.proj_eq y (hfree hy)] at hxy
      obtain ⟨hnp, -⟩ := hst.of_meet hlay hg hgH hgT hlow havoid hy hxH hx hxy.symm
      obtain ⟨τ, hτ, hs⟩ := hy.exists_lift
      obtain ⟨h1, h2⟩ := not_or.1 fun h =>
        hnp (((Frame.prohibited_iff_of_mem hlay.margin hg hτ).2 h).congr hs)
      rw [hZ₁out x hx, hs.apply_eq hZ₁per, hZ₁mid τ ⟨by linarith, by linarith⟩]
      calc Z x.1 x.2 ≤ M := hM x
        _ < amp * f (b + w) := hamp
        _ ≤ amp * f τ := mul_le_mul_of_nonneg_left
            (hf.le_of_mem (by linarith) hbr ⟨by linarith, by linarith⟩) hamp0.le
    · rwa [hZ₁out x hx, hZ₁out y hy]
  have hstop : ∀ x ∉ F.held H, deriv (P x.1) x.2 = 0 →
      0 < deriv (Z x.1) x.2 * deriv (Z₁ x.1) x.2 := by
    rintro ⟨j, t⟩ hjt ht
    by_cases hx : F.InArc g (j, t)
    · obtain ⟨τ, hτ, hs⟩ := hx.exists_lift
      have h1 : deriv (P j) t = deriv (P i) τ :=
        hs.apply_eq fun j => periodic_deriv (hPZ.periodic_proj j)
      have h2 : deriv (P i) τ = deriv (p i) τ := Filter.EventuallyEq.deriv_eq (by
        filter_upwards [isOpen_Ioo.mem_nhds hτ] with s hs using hP s hs)
      exact absurd (by rw [← h2, ← h1, ht]) (hlay.immersed_off (i, τ) (hgK (Frame.inArc_of_mem hτ)))
    · rw [(Frame.updateArc_eventuallyEq (y := (j, t)) (by linarith) (by linarith) hdz0 hx).deriv_eq]
      exact mul_self_pos.2 (hPZ.immersed (j, t) hjt ht)
  have step₁ : JoinedOff (F.held H) O P Z P Z₁ := by
    refine hPZ.joinedOff_of_order hZ₁s hZ₁per horder hstop (fun x hxH hxO => ?_) fun x hx => ?_
    · by_cases hx : F.InArc g x
      · exact absurd (hst.proj_eq x (hfree hx) ▸ hxO) (hpO hx)
      · rw [hZ₁out x hx]
        exact hPZ.above x hxH hxO
    · exact Frame.updateArc_eventuallyEq (by linarith) (by linarith) hdz0 fun h => hgK h hx
  have hPZ₁ := step₁.isSpatialOff.2
  -- the descent over the point
  set D : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun s t =>
    p i (t + Real.smoothTransition s * (K t - t)) - p i t with hD
  have hD0 : ∀ s t, t ∉ Icc (b - 2 * w) (b + 2 * w) → D s t = 0 := fun s t ht => by
    have : K t = t := collapseMap_of_le_abs hw (by
      rcases not_and_or.1 ht with h | h
      · rw [abs_of_neg (by linarith [not_le.1 h])]; linarith [not_le.1 h]
      · rw [abs_of_pos (by linarith [not_le.1 h])]; linarith [not_le.1 h])
    simp [hD, this]
  have hDs : ContDiff ℝ ∞ fun y : ℝ × ℝ => D y.1 y.2 :=
    ((hlay.contDiff i).comp (contDiff_snd.add ((Real.smoothTransition.contDiff.comp
      contDiff_fst).mul (((contDiff_collapseMap b w).comp contDiff_snd).sub contDiff_snd)))).sub
      ((hlay.contDiff i).comp contDiff_snd)
  have hKmem : ∀ s, ∀ τ ∈ Ioo L R, τ + Real.smoothTransition s * (K τ - τ) ∈ Ioo L R := by
    intro s τ hτ
    have h := collapseMap_mem_uIcc b w τ
    have h0 := Real.smoothTransition.nonneg s
    have h1 := Real.smoothTransition.le_one s
    rw [mem_uIcc] at h
    rcases h with h | h
    · constructor
      · nlinarith [h.1, h.2, hτ.1]
      · nlinarith [h.1, h.2, hτ.2]
    · constructor
      · nlinarith [h.1, h.2, hτ.1]
      · nlinarith [h.1, h.2, hτ.2]
  have hPs : ∀ s, ∀ τ ∈ Ioo L R,
      F.updateArc g P (D s) i τ = p i (τ + Real.smoothTransition s * (K τ - τ)) := fun s τ hτ => by
    rw [Frame.updateArc_of_mem g _ _ hτ, hP τ hτ]
    simp [hD]
  have hDout : ∀ s (x : CirclePoint k), ¬ F.InArc g x →
      F.updateArc g P (D s) x.1 x.2 = P x.1 x.2 := fun s x hx =>
    Frame.updateArc_of_not_inArc (by linarith) (by linarith) (hD0 s) hx
  have hKd : ∀ s τ, HasDerivAt (fun t => t + Real.smoothTransition s * (K t - t))
      (1 + Real.smoothTransition s * (deriv K τ - 1)) τ := fun s τ =>
    (hasDerivAt_id τ).add ((((contDiff_collapseMap b w).differentiable (by simp) τ).hasDerivAt.sub
      (hasDerivAt_id τ)).const_mul _)
  have hKpos : ∀ s τ, ¬ (Real.smoothTransition s = 1 ∧ |τ - b| ≤ w) →
      0 < 1 + Real.smoothTransition s * (deriv K τ - 1) := fun s τ hn => by
    obtain ⟨h0, h1⟩ := deriv_collapseMap_nonneg b w τ
    rcases (Real.smoothTransition.le_one s).eq_or_lt with he | hlt
    · rw [he]
      linarith [h1 hw (not_le.1 fun h => hn ⟨he, h⟩)]
    · nlinarith [mul_nonneg (Real.smoothTransition.nonneg s) h0]
  have hinj : ∀ s τ τ', τ ∈ Ioo L R → τ' ∈ Ioo L R → τ ≤ τ' →
      τ + Real.smoothTransition s * (K τ - τ) = τ' + Real.smoothTransition s * (K τ' - τ') →
      Z₁ i τ = Z₁ i τ' → τ = τ' := by
    intro s τ τ' hτ hτ' hle he hz
    by_contra hne
    have hlt := lt_of_le_of_ne hle hne
    have hmono : MonotoneOn (fun t => t + Real.smoothTransition s * (K t - t)) (Icc τ τ') :=
      monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun t _ => (hKd s t).continuousAt.continuousWithinAt)
        (fun t _ => (hKd s t).differentiableAt.differentiableWithinAt) fun t _ => by
          rw [(hKd s t).deriv]
          nlinarith [mul_nonneg (Real.smoothTransition.nonneg s) (deriv_collapseMap_nonneg b w t).1,
            Real.smoothTransition.le_one s]
    have hzero : ∀ t ∈ Ioo τ τ', |t - b| ≤ w := fun t ht => by
      by_contra hc
      refine (hKpos s t fun h => hc h.2).ne' ?_
      rw [← (hKd s t).deriv]
      refine (Filter.EventuallyEq.deriv_eq ?_).trans
        (deriv_const t (τ + Real.smoothTransition s * (K τ - τ)))
      filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
      exact le_antisymm ((hmono ⟨hu.1.le, hu.2.le⟩ ⟨hle, le_rfl⟩ hu.2.le).trans he.ge)
        (hmono ⟨le_rfl, hle⟩ ⟨hu.1.le, hu.2.le⟩ hu.1.le)
    have hlo : b - w ≤ τ := by
      by_contra hc
      have h := hzero ((τ + min τ' (b - w)) / 2)
        ⟨by linarith [lt_min hlt (not_le.1 hc)], by linarith [min_le_left τ' (b - w)]⟩
      linarith [(abs_le.1 h).1, min_le_right τ' (b - w), not_le.1 hc]
    have hhi : τ' ≤ b + w := by
      by_contra hc
      have h := hzero ((τ' + max τ (b + w)) / 2)
        ⟨by linarith [le_max_left τ (b + w)], by linarith [max_lt hlt (not_le.1 hc)]⟩
      linarith [(abs_le.1 h).2, le_max_right τ (b + w), not_le.1 hc]
    rw [hZ₁mid τ ⟨by linarith, by linarith⟩, hZ₁mid τ' ⟨by linarith, by linarith⟩] at hz
    have := mul_lt_mul_of_pos_left (strictAntiOn_of_deriv_neg (convex_Icc τ τ')
      hf.contDiff.continuous.continuousOn (fun t ht => by
        rw [interior_Icc] at ht
        exact hf.deriv_neg t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hlt) hamp0
    linarith
  have hspatial : ∀ s, IsSpatialOff (F.held H) O (F.updateArc g P (D s)) Z₁ := by
    intro s
    refine ⟨fun j => Frame.contDiff_updateArc (hPZ.contDiff_proj j)
      (hDs.comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun t : ℝ => (s, t)))
      (by linarith) (by linarith) (by linarith) (hD0 s), hZ₁s,
      Frame.periodic_updateArc g _ hPZ.periodic_proj, hZ₁per, ?_,
      fun x hxH y hyH hxy hz => ?_, fun x hxH hxO => ?_⟩
    · rintro ⟨j, t⟩ hjt ht
      by_cases hx : F.InArc g (j, t)
      · obtain ⟨τ, hτ, hs⟩ := hx.exists_lift
        have hzt : deriv (Z₁ j) t = deriv (Z₁ i) τ :=
          hs.apply_eq fun j => periodic_deriv (hZ₁per j)
        have hpt : deriv (F.updateArc g P (D s) j) t = deriv (F.updateArc g P (D s) i) τ :=
          hs.apply_eq fun j => periodic_deriv (Frame.periodic_updateArc g _ hPZ.periodic_proj j)
        have hd : HasDerivAt (fun t => p i (t + Real.smoothTransition s * (K t - t)))
            ((1 + Real.smoothTransition s * (deriv K τ - 1)) •
              deriv (p i) (τ + Real.smoothTransition s * (K τ - τ))) τ :=
          ((hlay.contDiff i).differentiable (by simp) _).hasDerivAt.scomp τ (hKd s τ)
        have hzero : (1 + Real.smoothTransition s * (deriv K τ - 1)) •
            deriv (p i) (τ + Real.smoothTransition s * (K τ - τ)) = 0 := by
          rw [← hd.deriv, ← Filter.EventuallyEq.deriv_eq (show F.updateArc g P (D s) i =ᶠ[𝓝 τ]
            fun t => p i (t + Real.smoothTransition s * (K t - t)) by
              filter_upwards [isOpen_Ioo.mem_nhds hτ] with u hu using hPs s u hu), ← hpt, ht]
        have hflat : Real.smoothTransition s = 1 ∧ |τ - b| ≤ w := by
          by_contra hn
          exact hlay.immersed_off (i, _) (hgK (Frame.inArc_of_mem (hKmem s τ hτ)))
            ((smul_eq_zero.1 hzero).resolve_left (hKpos s τ hn).ne')
        obtain ⟨h1, h2⟩ := abs_le.1 hflat.2
        rw [hzt, hZ₁d τ ⟨by linarith, by linarith⟩]
        exact (mul_neg_of_pos_of_neg hamp0 (hf.deriv_neg τ ⟨by linarith, by linarith⟩)).ne
      · rw [(Frame.updateArc_eventuallyEq (y := (j, t)) (by linarith) (by linarith) (hD0 s)
          hx).deriv_eq] at ht
        exact hPZ₁.immersed (j, t) hjt ht
    · have key : ∀ x y : CirclePoint k, F.InArc g x → y ∉ F.held H → ¬ F.InArc g y →
          F.updateArc g P (D s) x.1 x.2 = F.updateArc g P (D s) y.1 y.2 →
          Z₁ x.1 x.2 = Z₁ y.1 y.2 → SamePoint x y := by
        intro x y hx hyH hy hxy hz
        obtain ⟨τ, hτ, hs⟩ := hx.exists_lift
        rw [hs.apply_eq (Frame.periodic_updateArc g _ hPZ.periodic_proj), hPs s τ hτ,
          hDout s y hy] at hxy
        set τ' := τ + Real.smoothTransition s * (K τ - τ) with hτ'
        obtain ⟨hnp, -⟩ := hst.of_meet hlay hg hgH hgT hlow havoid
          (x := (i, τ')) (Frame.inArc_of_mem (hKmem s τ hτ)) hyH hy hxy
        have hnot : ¬ (τ' ≤ L + η ∨ R - η ≤ τ') := fun h =>
          hnp ((Frame.prohibited_iff_of_mem hlay.margin hg (hKmem s τ hτ)).2 h)
        have hfix : K τ = τ := by
          by_contra hne
          have hlt : |τ - b| < 2 * w := not_le.1 fun h => hne (collapseMap_of_le_abs hw h)
          obtain ⟨h1, h2⟩ := abs_lt.1 hlt
          have h0 := Real.smoothTransition.nonneg s
          have h0' := Real.smoothTransition.le_one s
          refine hnot (Or.inr ?_)
          have hK' := collapseMap_mem_uIcc b w τ
          rw [mem_uIcc] at hK'
          rcases hK' with hK' | hK' <;> nlinarith [hK'.1, hK'.2]
        have hττ : τ' = τ := by rw [hτ', hfix]; ring
        rw [hττ] at hxy
        refine hPZ₁.injective x (hgK hx) y hyH ?_ hz
        rw [hs.apply_eq hPZ.periodic_proj, hP τ hτ]
        exact hxy
      by_cases hx : F.InArc g x <;> by_cases hy : F.InArc g y
      · obtain ⟨τ, hτ, hs⟩ := hx.exists_lift
        obtain ⟨τ', hτ', hs'⟩ := hy.exists_lift
        rw [hs.apply_eq (Frame.periodic_updateArc g _ hPZ.periodic_proj), hPs s τ hτ,
          hs'.apply_eq (Frame.periodic_updateArc g _ hPZ.periodic_proj), hPs s τ' hτ'] at hxy
        rw [hs.apply_eq hZ₁per, hs'.apply_eq hZ₁per] at hz
        obtain ⟨-, n, hn⟩ := hlay.embedded g hgH (i, _) (i, _) (Frame.inArc_of_mem (hKmem s τ hτ))
          (Frame.inArc_of_mem (hKmem s τ' hτ')) hxy
        have he := lift_eq_of_mem hLR (hKmem s τ hτ) (Ioo_subset_Icc_self (hKmem s τ' hτ')) hn
        have : τ = τ' := (le_total τ τ').elim (fun h => hinj s τ τ' hτ hτ' h he hz)
          fun h => (hinj s τ' τ hτ' hτ h he.symm hz.symm).symm
        exact hs.trans (this ▸ hs'.symm)
      · exact key x y hx hyH hy hxy hz
      · exact (key y x hy hxH hx hxy.symm hz.symm).symm
      · rw [hDout s x hx, hDout s y hy] at hxy
        exact hPZ₁.injective x hxH y hyH hxy hz
    · by_cases hx : F.InArc g x
      · obtain ⟨τ, hτ, hs⟩ := hx.exists_lift
        rw [hs.apply_eq (Frame.periodic_updateArc g _ hPZ.periodic_proj), hPs s τ hτ] at hxO
        exact absurd hxO (hpO (x := (i, _)) (Frame.inArc_of_mem (hKmem s τ hτ)))
      · rw [hDout s x hx] at hxO
        exact hPZ₁.above x hxH hxO
  set P₁ := F.updateArc g P (D 1) with hP₁def
  have step₂ : JoinedOff (F.held H) O P Z₁ P₁ Z₁ := by
    refine joinedOff_of_family (P := fun s => F.updateArc g P (D s)) (Z := fun _ => Z₁)
      (fun j => Frame.contDiff_updateArc_family (hPZ.contDiff_proj j) hDs (by linarith)
        (by linarith) (by linarith) hD0)
      (fun j => (hZ₁s j).comp contDiff_snd) hspatial
      (fun x hx => (Frame.eventually_updateArc_eq (by linarith) (by linarith) hD0
        fun h => hgK h hx).mono fun t ht s => ⟨ht s, rfl⟩) ⟨?_, rfl⟩ ⟨rfl, rfl⟩
    funext j t
    by_cases hx : F.InArc g (j, t)
    · obtain ⟨τ, hτ, hs⟩ := hx.exists_lift
      show F.updateArc g P (D 0) (j, t).1 (j, t).2 = P (j, t).1 (j, t).2
      rw [hs.apply_eq (Frame.periodic_updateArc g _ hPZ.periodic_proj), hPs 0 τ hτ,
        hs.apply_eq hPZ.periodic_proj, hP τ hτ]
      simp [Real.smoothTransition.zero]
    · exact hDout 0 (j, t) hx
  -- the chord
  have hP₁in : ∀ τ ∈ Ioo L R, P₁ i τ = p i (K τ) := fun τ hτ => by
    rw [hP₁def, hPs 1 τ hτ, Real.smoothTransition.one]
    congr 1
    ring
  set dq := chordShift F p g Q with hdq
  have hqvan : ∀ t ∈ Ioo L R, t < L + η / 2 ∨ b + 2 * w < t → Q t - p i t = 0 := fun t ht h => by
    rw [sub_eq_zero]
    rcases h with h | h
    · exact hch.eq_start t ⟨ht.1.le, h.le⟩
    · rw [hch.eq_stop t ⟨by linarith, ht.2.le⟩, collapseMap_of_le_abs hw (by
        rw [abs_of_pos (by linarith)]; linarith)]
  have hdq0 : ∀ t, t ∉ Icc (L + η / 2) (b + 2 * w) → dq t = 0 := fun t ht =>
    truncate_eq_zero hqvan ht
  have hdqs : ContDiff ℝ ∞ dq :=
    contDiff_truncate (hch.contDiff.sub (hlay.contDiff i)) (by linarith) (by linarith) hqvan
  set P₂ := F.updateArc g P dq with hP₂def
  have hP₂in : ∀ τ ∈ Ioo L R, P₂ i τ = Q τ := fun τ hτ => by
    rw [hP₂def, Frame.updateArc_of_mem g _ _ hτ, hP τ hτ, hdq, chordShift, truncate, if_pos hτ]
    abel
  have hP₂out : ∀ x : CirclePoint k, ¬ F.InArc g x → P₂ x.1 x.2 = P x.1 x.2 := fun x hx =>
    Frame.updateArc_of_not_inArc (by linarith) (by linarith) hdq0 hx
  have hP₁per : ∀ j, Function.Periodic (P₁ j) (2 * Real.pi) := (hspatial 1).periodic_proj
  have hP₂per : ∀ j, Function.Periodic (P₂ j) (2 * Real.pi) :=
    Frame.periodic_updateArc g _ hPZ.periodic_proj
  have hKlt : ∀ τ, τ < b - w → K τ < b := fun τ h => collapseMap_lt hw h
  have hKlo : ∀ τ, L < τ → τ ≤ b → L < K τ := fun τ h1 h2 => by
    have h := collapseMap_mem_uIcc b w τ
    rw [uIcc_of_ge h2] at h
    exact h1.trans_le h.1
  have hKflat : ∀ τ ∈ Icc (b - w) (b + w), K τ = b := fun τ hτ =>
    collapseMap_of_abs_le (abs_le.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
  have step₃ : JoinedOff (F.held H) O P₁ Z₁ P₂ Z₁ := by
    refine joinedOff_topArc (hspatial 1) i (a := L + η / 4) (a' := L + η / 2)
      (m₁ := b - 6 * w) (m := m) (d := b - w) (b := b + w) (by linarith) (by linarith) hm1 hm2
      (by linarith) (by linarith) (p i b)
      (fun j => Frame.contDiff_updateArc (hPZ.contDiff_proj j) hdqs (by linarith)
        (by linarith) (by linarith) hdq0) hP₂per (fun j t h => ?_)
      (fun x hx n hn hmem => hgK (x := x) ⟨hn, n, by linarith [hmem.1], by linarith [hmem.2]⟩ hx)
      (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_)
      (fun t ht => ?_) (fun t ht => ?_) ?_ ?_ fun y _ hy => ?_
    · by_cases hx : F.InArc g (j, t)
      · obtain ⟨τ, hτ, hs⟩ := hx.exists_lift
        show P₂ (j, t).1 (j, t).2 = P₁ (j, t).1 (j, t).2
        rw [hs.apply_eq hP₂per, hs.apply_eq hP₁per, hP₁in τ hτ, hP₂in τ hτ]
        obtain ⟨hj, n, hn⟩ := hs
        have hnot := h (-n) hj
        simp only [mem_Ioo, not_and, not_lt] at hnot hn
        push_cast at hnot
        rcases le_or_gt τ (L + η / 2) with hle | hgt
        · have e : K τ = τ := collapseMap_of_le_abs hw (by
            rw [abs_of_neg (by linarith)]
            linarith)
          rw [hch.eq_start τ ⟨hτ.1.le, hle⟩, e]
        · exact hch.eq_stop τ ⟨by linarith [hnot (by linarith)], hτ.2.le⟩
      · exact (hP₂out (j, t) hx).trans (hDout 1 (j, t) hx).symm
    · rw [hP₁in t ⟨by linarith [ht.1], by linarith [ht.2]⟩, hKflat t ht]
    · have ht' : t ∈ Ioo L R := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [hP₁in t ht']
      exact apply_ne_chordStop_of_mem hlay.toIsProjection hg
        ⟨(hKlo t ht'.1 (by linarith [ht.2])).le, by linarith [hKlt t ht.2]⟩ (hKlt t ht.2).ne
    · rw [hP₂in t ⟨by linarith [ht.1], by linarith [ht.2]⟩]
      exact hch.ne t ⟨by linarith [ht.1], ht.2⟩
    · have ht' : t ∈ Ioo L R := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [hP₁in t ht', hP₂in t ht']
      exact hch.flip t ht
    · have ht' : t ∈ Ioo L R := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hd : HasDerivAt (fun u => p i (K u)) (deriv K t • deriv (p i) (K t)) t :=
        ((hlay.contDiff i).differentiable (by simp) _).hasDerivAt.scomp t
          ((contDiff_collapseMap b w).differentiable (by simp) t).hasDerivAt
      rw [hP₁in t ht', Filter.EventuallyEq.deriv_eq (show P₁ i =ᶠ[𝓝 t] fun u => p i (K u) by
        filter_upwards [isOpen_Ioo.mem_nhds ht'] with u hu using hP₁in u hu), hd.deriv,
        real_inner_smul_right]
      refine mul_neg_of_pos_of_neg ((deriv_collapseMap_nonneg b w t).2 hw ?_)
        (hch.radial _ ⟨?_, hKlt t ht.2⟩)
      · rw [abs_of_neg (by linarith [ht.2])]
        linarith [ht.2]
      · have h := collapseMap_mem_uIcc b w t
        rw [uIcc_of_ge (by linarith [ht.2])] at h
        linarith [h.1, ht.1]
    · rw [hZ₁d t ⟨by linarith [ht.1], by linarith [ht.2]⟩]
      exact mul_pos hamp0 (hf.deriv_pos t ⟨by linarith [ht.1], ht.2⟩)
    · rw [hZ₁d t ⟨by linarith [ht.1], by linarith [ht.2]⟩]
      exact mul_neg_of_pos_of_neg hamp0 (hf.deriv_neg t ⟨ht.1, by linarith [ht.2]⟩)
    · rw [hZ₁mid _ ⟨by linarith, by linarith⟩, hZ₁mid _ ⟨by linarith, by linarith⟩]
      exact mul_lt_mul_of_pos_left hf.high hamp0
    · rw [hZ₁mid (L + η / 4) ⟨by linarith, by linarith⟩]
      exact mul_pos hamp0 hf.pos
    · rw [hZ₁mid (L + η / 4) ⟨by linarith, by linarith⟩]
      have hMa : M < amp * f (L + η / 4) :=
        hamp.trans (mul_lt_mul_of_pos_left hf.stop_lt hamp0)
      by_cases hx : F.InArc g y
      · obtain ⟨τ, hτ, hs⟩ := hx.exists_lift
        rw [hs.apply_eq hZ₁per]
        by_cases hτ' : τ ∈ Ioo (L + η / 16) (R - η / 16)
        · rw [hZ₁mid τ hτ']
          obtain ⟨hj, n, hn⟩ := hs
          refine mul_lt_mul_of_pos_left (hf.lt_start (by linarith) (by linarith) fun hmem =>
            hy (-n) hj ?_) hamp0
          simp only [mem_Icc] at hn hmem ⊢
          push_cast
          constructor <;> linarith [hmem.1, hmem.2]
        · rw [hZ₁end τ hτ hτ']
          exact (hM (i, τ)).trans_lt hMa
      · rw [hZ₁out y hx]
        exact (hM y).trans_lt hMa
  refine ⟨hst.joined.trans (step₁.trans (step₂.trans step₃)),
    fun x hx => ?_, fun x hx => ?_, fun e he x hx => ?_⟩
  · rw [hP₂out x (hx g (Finset.mem_insert_self g T))]
    exact hst.proj_eq x fun e he => hx e (Finset.mem_insert_of_mem he)
  · rw [hZ₁out x (hx g (Finset.mem_insert_self g T))]
    exact hst.height_eq x fun e he => hx e (Finset.mem_insert_of_mem he)
  · rcases Finset.mem_insert.1 he with rfl | heT
    · obtain ⟨τ, hτ, hs⟩ := hx.exists_lift
      rw [hs.apply_eq hP₂per, hP₂in τ hτ]
      exact hch.mem τ hτ
    · rw [hP₂out x fun h => hgT (h.unique hx ▸ heT)]
      exact hst.mem e heT x hx

end Diagram.Layout
