/-
Ball charts at bicollared spheres and at ends, and the collapse of a ball to a point.
-/
import Canon.Bridge.Proofs.KneserMilnor.Uniqueness.Punctures
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Schoenflies.Straighten
import Canon.Lemmas.TopManifold.Basic

/-!
# Balls, ends and collapses

* `KneserMilnor.exists_side_disjoint`: a bicollared sphere that bounds a ball has a side of its
  collar outside the ball.
* `KneserMilnor.exists_ballChart`: such a ball is the closed unit ball of a chart of space.
* `KneserMilnor.exists_collapse`: the complement of a tame ball is the complement of a point, by
  a homeomorphism fixed away from the ball.
* `KneserMilnor.exists_endChart`: an embedded product end in a compact manifold is a punctured
  chart at one of the missing points.
* `KneserMilnor.exists_sphere_homeomorph_inversion`: the three-sphere less a point is space, so
  that a given chart at the point becomes the inversion.
-/

open Set Metric Filter Topology TopManifold

noncomputable section

namespace KneserMilnor

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of space. -/
private abbrev S2 := ↥(sphere (0 : E3) 1)

/-- The closed unit ball of space. -/
private abbrev B3 := ↥(closedBall (0 : E3) 1)

private instance : Nonempty S2 := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype

private theorem isPreconnected_univ_S2 : IsPreconnected (univ : Set S2) := by
  rw [← IsInducing.subtypeVal.isPreconnected_image, image_univ, Subtype.range_coe]
  exact isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 1

private theorem norm_S2 (u : S2) : ‖(u : E3)‖ = 1 := mem_sphere_zero_iff_norm.1 u.2

/-- The direction of a vector. -/
private def direction (z : E3) : S2 :=
  if h : z = 0 then Classical.arbitrary S2
  else ⟨‖z‖⁻¹ • z, by simp [norm_smul, norm_ne_zero_iff.2 h]⟩

private theorem coe_direction {z : E3} (h : z ≠ 0) : (direction z : E3) = ‖z‖⁻¹ • z := by
  simp [direction, h]

private theorem norm_smul_direction {z : E3} (h : z ≠ 0) : ‖z‖ • (direction z : E3) = z := by
  rw [coe_direction h, smul_inv_smul₀ (norm_ne_zero_iff.2 h)]

private theorem direction_smul {t : ℝ} (ht : 0 < t) (u : S2) : direction (t • (u : E3)) = u := by
  have h1 : ‖t • (u : E3)‖ = t := by rw [norm_smul, norm_S2, mul_one, Real.norm_of_nonneg ht.le]
  have h0 : t • (u : E3) ≠ 0 := fun h => ht.ne' (by simpa [h] using h1.symm)
  exact Subtype.ext (by rw [coe_direction h0, h1, inv_smul_smul₀ ht.ne'])

private theorem continuousOn_direction : ContinuousOn direction {0}ᶜ := by
  rw [IsInducing.subtypeVal.continuousOn_iff]
  refine ((continuous_norm.continuousOn.inv₀ fun z hz => norm_ne_zero_iff.2 hz).smul
    continuousOn_id).congr fun z hz => coe_direction hz

private theorem smul_S2_ne {t : ℝ} (ht : 0 < t) (u : S2) : t • (u : E3) ≠ 0 :=
  smul_ne_zero ht.ne' (norm_ne_zero_iff.1 (by rw [norm_S2]; exact one_ne_zero))

variable {X : Type*} [TopologicalSpace X]

/-- A bicollared sphere that is the boundary of an embedded ball has a side of its collar
outside the ball. -/
theorem exists_side_disjoint [T2Space X] {c : S2 × ℝ → X} (hc : IsOpenEmbedding c) {f : B3 → X}
    (hf : IsEmbedding f) (hfo : IsOpen (f '' {x | ‖(x : E3)‖ < 1}))
    (hfS : f '' {x | ‖(x : E3)‖ = 1} = range fun x => c (x, 0)) :
    (∀ x t, 0 < t → c (x, t) ∉ range f) ∨ ∀ x t, t < 0 → c (x, t) ∉ range f := by
  have hclosed : IsClosed (range f) := (isCompact_range hf.continuous).isClosed
  have hside : ∀ T : Set ℝ, IsPreconnected T → (0 : ℝ) ∉ T →
      c '' univ ×ˢ T ⊆ range f ∨ c '' univ ×ˢ T ⊆ (range f)ᶜ := by
    intro T hT hT0
    by_cases hne : (c '' univ ×ˢ T ∩ f '' {x | ‖(x : E3)‖ < 1}).Nonempty
    · refine .inl (fun y hy => ?_)
      have h := ((isPreconnected_univ_S2.prod hT).image c hc.continuous.continuousOn)
        |>.subset_left_of_subset_union hfo hclosed.isOpen_compl
          (disjoint_left.2 fun z hz hz' => hz' (image_subset_range _ _ hz)) ?_ hne hy
      · exact image_subset_range _ _ h
      rintro _ ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩
      by_cases hr : c (x, t) ∈ range f
      · obtain ⟨z, hz⟩ := hr
        refine .inl ⟨z, (mem_closedBall_zero_iff.1 z.2).lt_of_ne fun h1 => ?_, hz⟩
        obtain ⟨x', hx'⟩ := hfS.subset (mem_image_of_mem f h1)
        have := hc.injective (hx'.trans hz)
        have h0 : (0 : ℝ) = t := (Prod.ext_iff.1 this).2
        exact hT0 (h0 ▸ ht)
      · exact .inr hr
    · refine .inr fun y hy hyr => hne ⟨y, hy, ?_⟩
      obtain ⟨z, rfl⟩ := hyr
      refine ⟨z, (mem_closedBall_zero_iff.1 z.2).lt_of_ne fun h1 => ?_, rfl⟩
      obtain ⟨⟨x, t⟩, ⟨-, ht⟩, hxy⟩ := hy
      obtain ⟨x', hx'⟩ := hfS.subset (mem_image_of_mem f h1)
      have h0 : t = (0 : ℝ) := (Prod.ext_iff.1 (hc.injective (hxy.trans hx'.symm))).2
      exact hT0 (h0 ▸ ht)
  rcases hside (Ioi 0) isPreconnected_Ioi self_notMem_Ioi with hp | hp
  swap
  · exact .inl fun x t ht => hp ⟨(x, t), ⟨trivial, ht⟩, rfl⟩
  rcases hside (Iio 0) isPreconnected_Iio self_notMem_Iio with hn | hn
  swap
  · exact .inr fun x t ht => hn ⟨(x, t), ⟨trivial, ht⟩, rfl⟩
  -- otherwise the collar lies in the ball, and a point of the sphere would be interior to it
  exfalso
  have hall : range c ⊆ range f := by
    rintro _ ⟨⟨x, t⟩, rfl⟩
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · exact hn ⟨(x, t), ⟨trivial, ht⟩, rfl⟩
    · exact image_subset_range f _ (hfS.superset ⟨x, rfl⟩)
    · exact hp ⟨(x, t), ⟨trivial, ht⟩, rfl⟩
  let P := (Schoenflies.isOpenEmbedding_exp_smul (E := E3)).toOpenPartialHomeomorph _
  let g : E3 → E3 := fun z => (hf.toHomeomorph.symm ⟨c (P.symm z), hall ⟨_, rfl⟩⟩ : B3)
  have hfg : ∀ z, f (hf.toHomeomorph.symm ⟨c (P.symm z), hall ⟨_, rfl⟩⟩) = c (P.symm z) := fun z =>
    congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply ⟨c (P.symm z), hall ⟨_, rfl⟩⟩)
  have hgc : ContinuousOn g P.target := by
    refine continuous_subtype_val.comp_continuousOn
      (hf.toHomeomorph.symm.continuous.comp_continuousOn ?_)
    rw [IsInducing.subtypeVal.continuousOn_iff]
    exact hc.continuous.comp_continuousOn P.continuousOn_symm
  have hgi : InjOn g P.target := fun a ha b hb h => by
    refine P.symm.injOn ha hb (hc.injective ?_)
    rw [← hfg a, ← hfg b, Subtype.ext h]
  obtain ⟨x⟩ : Nonempty S2 := inferInstance
  have hx : P (x, 0) ∈ P.target := P.map_source (mem_univ _)
  have hnhds : g '' P.target ∈ 𝓝 (g (P (x, 0))) :=
    (Brouwer.isOpen_image_of_injOn P.open_target hgc hgi).mem_nhds (mem_image_of_mem g hx)
  have hsub : g '' P.target ⊆ closedBall 0 1 := by
    rintro _ ⟨z, -, rfl⟩
    exact (hf.toHomeomorph.symm ⟨c (P.symm z), hall ⟨_, rfl⟩⟩).2
  have hint : g (P (x, 0)) ∈ interior (closedBall (0 : E3) 1) :=
    mem_interior_iff_mem_nhds.2 (mem_of_superset hnhds hsub)
  rw [interior_closedBall _ one_ne_zero, mem_ball_zero_iff] at hint
  obtain ⟨z, hz, hzx⟩ : c (x, 0) ∈ f '' {x | ‖(x : E3)‖ = 1} := hfS.superset ⟨x, rfl⟩
  have h0 : g (P (x, 0)) = z := congrArg Subtype.val (hf.injective (by
    rw [hfg, P.left_inv (mem_univ (x, (0 : ℝ))), hzx]))
  rw [h0] at hint
  exact hint.ne hz

/-- A ball bounded by a bicollared sphere, with one side of the collar outside it, is the unit
ball of a chart of space. -/
theorem exists_ballChart [T2Space X] {c : S2 × ℝ → X} (hc : IsOpenEmbedding c) {f : B3 → X}
    (hf : IsEmbedding f) (hfo : IsOpen (f '' {x | ‖(x : E3)‖ < 1}))
    (hfS : f '' {x | ‖(x : E3)‖ = 1} = range fun x => c (x, 0))
    (hside : ∀ x t, 0 < t → c (x, t) ∉ range f) :
    ∃ i : E3 → X, IsOpenEmbedding i ∧ i '' closedBall 0 1 = range f ∧
      i '' sphere 0 1 = (range fun x => c (x, 0)) ∧
      range i ⊆ range f ∪ c '' univ ×ˢ Ici 0 := by
  classical
  let C := hc.toOpenPartialHomeomorph c
  have hCt : ∀ {y}, y ∈ range c → y ∈ C.target := fun h => by simpa [C] using h
  let g : S2 → S2 := fun u => (C.symm (f ⟨u, sphere_subset_closedBall u.2⟩)).1
  have hgc : ∀ u : S2, c (g u, 0) = f ⟨u, sphere_subset_closedBall u.2⟩ := fun u => by
    obtain ⟨x, hx⟩ := hfS.subset
      (mem_image_of_mem f (show ‖(⟨u.1, sphere_subset_closedBall u.2⟩ : B3).1‖ = 1 from norm_S2 u))
    simp only at hx
    simp only [g, ← hx, C, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
  have hgcont : Continuous g := by
    refine continuous_fst.comp (C.continuousOn_symm.comp_continuous (hf.continuous.comp
      (continuous_subtype_val.subtype_mk _)) fun u => hCt ?_)
    exact ⟨_, hgc u⟩
  let b : E3 → X := fun z => f (if h : ‖z‖ ≤ 1 then ⟨z, mem_closedBall_zero_iff.2 h⟩
    else ⟨0, mem_closedBall_self zero_le_one⟩)
  let o : E3 → X := fun z => c (g (direction z), ‖z‖ - 1)
  let i : E3 → X := fun z => if ‖z‖ ≤ 1 then b z else o z
  have hb : ∀ z (h : ‖z‖ ≤ 1), i z = f ⟨z, mem_closedBall_zero_iff.2 h⟩ := fun z h => by
    simp only [i, b, if_pos h, dif_pos h]
  have hbo : ∀ z, ‖z‖ = 1 → b z = o z := fun z hz => by
    have h0 : z ≠ 0 := fun h => by simp [h] at hz
    simp only [b, o, hz, sub_self, hgc]
    exact congrArg f (Subtype.ext (by simp [coe_direction h0, hz]))
  have ho : ∀ z, 1 ≤ ‖z‖ → i z = o z := fun z h => by
    by_cases h' : ‖z‖ ≤ 1
    · simp only [i, if_pos h', hbo z (le_antisymm h' h)]
    · simp only [i, if_neg h']
  have hcont : Continuous i := by
    have h1 : ContinuousOn i {z | ‖z‖ ≤ 1} := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (hf.continuous.comp (continuous_subtype_val.subtype_mk fun z =>
        mem_closedBall_zero_iff.2 z.2)).congr fun z => (hb z.1 z.2).symm
    have h2 : ContinuousOn i {z | 1 ≤ ‖z‖} := by
      refine ContinuousOn.congr ?_ ho
      refine hc.continuous.comp_continuousOn (ContinuousOn.prodMk ?_ (by fun_prop))
      exact hgcont.comp_continuousOn (continuousOn_direction.mono fun z (hz : 1 ≤ ‖z‖) h => by
        rw [mem_singleton_iff] at h; simp [h] at hz; linarith)
    rw [← continuousOn_univ, show (univ : Set E3) = {z | ‖z‖ ≤ 1} ∪ {z | 1 ≤ ‖z‖} from
      (eq_univ_of_forall fun z => le_total ‖z‖ 1).symm]
    exact h1.union_of_isClosed h2 (isClosed_le continuous_norm continuous_const)
      (isClosed_le continuous_const continuous_norm)
  have hginj : Function.Injective g := fun u v h => by
    have h1 := hf.injective ((hgc u).symm.trans ((congrArg (fun s => c (s, 0)) h).trans (hgc v)))
    exact Subtype.ext (congrArg Subtype.val h1 :)
  have hinj : Function.Injective i := by
    intro a a' h
    wlog hle : ‖a‖ ≤ ‖a'‖ generalizing a a'
    · exact (this h.symm (not_le.1 hle).le).symm
    rcases le_or_gt ‖a'‖ 1 with ha' | ha'
    · rw [hb a (hle.trans ha'), hb a' ha'] at h
      exact congrArg Subtype.val (hf.injective h)
    rcases le_or_gt ‖a‖ 1 with ha | ha
    · rw [hb a ha, ho a' ha'.le] at h
      exact absurd ⟨_, h⟩ (hside _ _ (by linarith))
    · rw [ho a ha.le, ho a' ha'.le] at h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hc.injective h)
      rw [← norm_smul_direction (z := a) (fun h => by simp [h] at ha; linarith),
        ← norm_smul_direction (z := a') (fun h => by simp [h] at ha'; linarith), hginj h1,
        show ‖a‖ = ‖a'‖ by simpa using h2]
  have hopen : IsOpenMap i := by
    intro U hU
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨z, hz, rfl⟩
    rcases lt_or_ge ‖z‖ 1 with h1 | h1
    · have hU' : IsOpen ({w : B3 | ‖(w : E3)‖ < 1 ∧ (w : E3) ∈ U}) :=
        (isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const).inter (hU.preimage continuous_subtype_val)
      obtain ⟨V, hV, hVeq⟩ := hf.isInducing.isOpen_iff.1 hU'
      refine mem_of_superset ((hV.inter hfo).mem_nhds ⟨?_, ⟨⟨z, mem_closedBall_zero_iff.2 h1.le⟩,
        h1, (hb z h1.le).symm⟩⟩) ?_
      · rw [hb z h1.le]
        exact hVeq.superset ⟨h1, hz⟩
      · rintro _ ⟨hwV, w, -, rfl⟩
        obtain ⟨hw, hwU⟩ := hVeq.subset hwV
        exact ⟨w, hwU, hb w hw.le⟩
    · -- near the sphere and beyond, invariance of domain in the collar
      let P : S2 × ℝ → E3 := fun q => Real.exp q.2 • (q.1 : E3)
      have hP : IsOpenEmbedding P := Schoenflies.isOpenEmbedding_exp_smul
      let U' : Set E3 := U ∩ i ⁻¹' range c
      have hU' : IsOpen U' := hU.inter (hc.isOpen_range.preimage hcont)
      have hzU' : z ∈ U' := ⟨hz, ⟨_, (ho z h1).symm⟩⟩
      have hc' : ContinuousOn (fun w => P (C.symm (i w))) U' :=
        hP.continuous.comp_continuousOn
          (C.continuousOn_symm.comp hcont.continuousOn fun w hw => hCt hw.2)
      have hi' : InjOn (fun w => P (C.symm (i w))) U' := fun a ha a' ha' h =>
        hinj (C.symm.injOn (hCt ha.2) (hCt ha'.2) (hP.injective h))
      have himg := (Brouwer.isOpen_image_of_injOn hU' hc' hi').preimage hP.continuous
      refine mem_of_superset ((hc.isOpenMap _ himg).mem_nhds
        ⟨C.symm (i z), ⟨z, hzU', rfl⟩, hc.toOpenPartialHomeomorph_right_inv c hzU'.2⟩) ?_
      rintro _ ⟨q, ⟨w, hw, hwq⟩, rfl⟩
      exact ⟨w, hw.1, by rw [← hP.injective hwq]; exact (hc.toOpenPartialHomeomorph_right_inv c hw.2).symm⟩
  refine ⟨i, .of_continuous_injective_isOpenMap hcont hinj hopen, ?_, ?_, ?_⟩
  · refine subset_antisymm (image_subset_iff.2 fun z hz => ⟨_, (hb z (by simpa using hz)).symm⟩) ?_
    rintro _ ⟨w, rfl⟩
    exact ⟨w.1, w.2, hb w.1 (mem_closedBall_zero_iff.1 w.2)⟩
  · rw [← hfS]
    refine subset_antisymm (image_subset_iff.2 fun z hz =>
      ⟨⟨z, sphere_subset_closedBall hz⟩, by simpa using hz, (hb z (by simp at hz; exact hz.le)).symm⟩) ?_
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨w.1, by simpa using hw, hb w.1 (le_of_eq hw)⟩
  · rintro _ ⟨z, rfl⟩
    rcases le_total ‖z‖ 1 with h | h
    · exact .inl ⟨_, (hb z h).symm⟩
    · exact .inr ⟨(g (direction z), ‖z‖ - 1), ⟨trivial, mem_Ici.2 (sub_nonneg.2 h)⟩, (ho z h).symm⟩

/-- The map that keeps the direction of a vector and changes its norm by a profile. -/
private def radialMap (μ : ℝ → ℝ) (z : E3) : E3 := (μ ‖z‖ / ‖z‖) • z

private theorem norm_radialMap {μ : ℝ → ℝ} {z : E3} (hz : z ≠ 0) (h : 0 ≤ μ ‖z‖) :
    ‖radialMap μ z‖ = μ ‖z‖ := by
  rw [radialMap, norm_smul, Real.norm_of_nonneg (by positivity),
    div_mul_cancel₀ _ (norm_ne_zero_iff.2 hz)]

private theorem radialMap_eq_self {μ : ℝ → ℝ} {z : E3} (h : μ ‖z‖ = ‖z‖) : radialMap μ z = z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [radialMap]
  · rw [radialMap, h, div_self (norm_ne_zero_iff.2 hz), one_smul]

private theorem radialMap_radialMap {μ ν : ℝ → ℝ} {z : E3} (hz : z ≠ 0) (h : 0 < μ ‖z‖)
    (hνμ : ν (μ ‖z‖) = ‖z‖) : radialMap ν (radialMap μ z) = z := by
  rw [radialMap, norm_radialMap hz h.le, hνμ, radialMap, smul_smul,
    div_mul_div_cancel₀ h.ne', div_self (norm_ne_zero_iff.2 hz), one_smul]

private theorem continuousAt_radialMap {μ : ℝ → ℝ} (hμ : Continuous μ) {z : E3} (hz : z ≠ 0) :
    ContinuousAt (radialMap μ) z :=
  ((hμ.comp continuous_norm).continuousAt.div continuous_norm.continuousAt
    (norm_ne_zero_iff.2 hz)).smul continuousAt_id

/-- The complement of a tame ball is homeomorphic to that of its centre, by a map that is the
identity away from the ball. -/
theorem exists_collapse [T2Space X] {i : E3 → X} (hi : IsOpenEmbedding i) :
    ∃ K : OpenPartialHomeomorph X X, K.source = (i '' closedBall 0 1)ᶜ ∧ K.target = {i 0}ᶜ ∧
      ∀ x ∉ i '' closedBall 0 2, K x = x := by
  classical
  let μ : ℝ → ℝ := fun s => max 0 (min s (2 * s - 2))
  let ν : ℝ → ℝ := fun t => max t (t / 2 + 1)
  have hμ2 : ∀ s, 2 ≤ s → μ s = s := fun s hs => by
    simp only [μ]; rw [min_eq_left (by linarith), max_eq_right (by linarith)]
  have hν2 : ∀ s, 2 ≤ s → ν s = s := fun s hs => max_eq_left (by linarith)
  have hμpos : ∀ s, 1 < s → 0 < μ s := fun s hs =>
    lt_max_of_lt_right (lt_min (by linarith) (by linarith))
  have hν1 : ∀ t, 0 < t → 1 < ν t := fun t ht => lt_max_of_lt_right (by linarith)
  have hνμ : ∀ s, 1 < s → ν (μ s) = s := fun s hs => by
    rcases le_total 2 s with h | h
    · rw [hμ2 s h, hν2 s h]
    · simp only [μ, ν]
      rw [min_eq_right (by linarith), max_eq_right (by linarith : 0 ≤ 2 * s - 2),
        max_eq_right (by linarith)]
      ring
  have hμν : ∀ t, 0 < t → μ (ν t) = t := fun t ht => by
    rcases le_total 2 t with h | h
    · rw [hν2 t h, hμ2 t h]
    · simp only [μ, ν]
      rw [max_eq_right (by linarith : t ≤ t / 2 + 1), min_eq_right (by linarith),
        max_eq_right (by linarith)]
      ring
  let F : (ℝ → ℝ) → X → X := fun m => Function.extend i (i ∘ radialMap m) id
  have hFi : ∀ m z, F m (i z) = i (radialMap m z) := fun m z => hi.injective.extend_apply _ _ _
  have hFo : ∀ m y, y ∉ range i → F m y = y := fun m y hy => Function.extend_apply' _ _ _ hy
  have hfix : ∀ m, (∀ s, 2 ≤ s → m s = s) → ∀ y ∉ i '' closedBall 0 2, F m y = y := by
    intro m hm y hy
    by_cases hr : y ∈ range i
    · obtain ⟨z, rfl⟩ := hr
      rw [hFi, radialMap_eq_self (hm _ (le_of_lt (not_le.1 fun h =>
        hy ⟨z, mem_closedBall_zero_iff.2 h, rfl⟩)))]
    · exact hFo m y hr
  have hcont : ∀ m, Continuous m → (∀ s, 2 ≤ s → m s = s) → ∀ y ≠ i 0, ContinuousAt (F m) y := by
    intro m hmc hm y hy
    by_cases hr : y ∈ range i
    · obtain ⟨z, rfl⟩ := hr
      rw [← hi.continuousAt_iff, show F m ∘ i = i ∘ radialMap m from funext (hFi m)]
      exact hi.continuous.continuousAt.comp
        (continuousAt_radialMap hmc fun h => hy (congrArg i h))
    · refine continuousAt_id.congr (eventually_of_mem ((((isCompact_closedBall (0 : E3) 2).image
        hi.continuous).isClosed.isOpen_compl).mem_nhds fun h => hr (image_subset_range _ _ h))
        fun w hw => (hfix m hm w hw).symm)
  refine ⟨{
    toFun := F μ
    invFun := F ν
    source := (i '' closedBall 0 1)ᶜ
    target := {i 0}ᶜ
    map_source' := fun y hy => ?_
    map_target' := fun y hy => ?_
    left_inv' := fun y hy => ?_
    right_inv' := fun y hy => ?_
    open_source := ((isCompact_closedBall (0 : E3) 1).image hi.continuous).isClosed.isOpen_compl
    open_target := isOpen_compl_singleton
    continuousOn_toFun := ?_
    continuousOn_invFun := ?_ }, rfl, rfl, hfix μ hμ2⟩
  all_goals first
    | by_cases hr : y ∈ range i
    | skip
  · obtain ⟨z, rfl⟩ := hr
    have hz : 1 < ‖z‖ := not_le.1 fun h => hy ⟨z, mem_closedBall_zero_iff.2 h, rfl⟩
    rw [hFi, mem_compl_iff, mem_singleton_iff]
    intro h
    have := norm_radialMap (μ := μ) (z := z) (norm_pos_iff.1 (by linarith)) (hμpos _ hz).le
    rw [hi.injective h, norm_zero] at this
    exact (hμpos _ hz).ne this
  · rw [hFo μ y hr]
    exact fun h => hr ⟨0, (mem_singleton_iff.1 h).symm⟩
  · obtain ⟨z, rfl⟩ := hr
    have hz : z ≠ 0 := fun h => hy (congrArg i h)
    rw [hFi]
    rintro ⟨w, hw, hwz⟩
    have := norm_radialMap (μ := ν) hz (zero_le_one.trans (hν1 _ (norm_pos_iff.2 hz)).le)
    rw [← hi.injective hwz] at this
    linarith [mem_closedBall_zero_iff.1 hw, hν1 _ (norm_pos_iff.2 hz)]
  · rw [hFo ν y hr]
    exact fun h => hr (image_subset_range _ _ h)
  · obtain ⟨z, rfl⟩ := hr
    have hz : 1 < ‖z‖ := not_le.1 fun h => hy ⟨z, mem_closedBall_zero_iff.2 h, rfl⟩
    rw [hFi, hFi, radialMap_radialMap (norm_pos_iff.1 (by linarith)) (hμpos _ hz) (hνμ _ hz)]
  · rw [hFo μ y hr, hFo ν y hr]
  · obtain ⟨z, rfl⟩ := hr
    have hz : z ≠ 0 := fun h => hy (congrArg i h)
    rw [hFi, hFi, radialMap_radialMap hz (zero_lt_one.trans (hν1 _ (norm_pos_iff.2 hz)))
      (hμν _ (norm_pos_iff.2 hz))]
  · rw [hFo ν y hr, hFo μ y hr]
  · exact continuousOn_of_forall_continuousAt fun y hy => hcont μ (by fun_prop) hμ2 y fun h =>
      hy ⟨0, mem_closedBall_self zero_le_one, h.symm⟩
  · exact continuousOn_of_forall_continuousAt fun y hy => hcont ν (by fun_prop) hν2 y hy

/-- An embedded product end in a compact manifold, closed off by finitely many points, is a
punctured chart of space at one of them. -/
theorem exists_endChart [CompactSpace X] (hX : IsTopologicalManifold 3 X) {ψ : S2 × ℝ → X}
    (hψ : IsOpenEmbedding ((univ ×ˢ Ioi (0 : ℝ)).domRestrict ψ)) {Z : Set X} (hZ : Z.Finite)
    (hψZ : Disjoint (ψ '' univ ×ˢ Ioi 0) Z)
    (hcl : closure (ψ '' univ ×ˢ Ioc 0 1) ⊆ ψ '' univ ×ˢ Ioc 0 1 ∪ Z) :
    ∃ p ∈ Z, ∃ i : E3 → X, IsOpenEmbedding i ∧ i 0 = p ∧
      ∀ (u : S2) (t : ℝ), 0 < t → i (t • (u : E3)) = ψ (u, t) := by
  classical
  have := hX.t2Space
  set H : Set (S2 × ℝ) := univ ×ˢ Ioi 0
  set l : Filter (S2 × ℝ) := (⊤ : Filter S2) ×ˢ 𝓝[>] (0 : ℝ)
  have hHo : IsOpen H := isOpen_univ.prod isOpen_Ioi
  have hcont : ContinuousOn ψ H := continuousOn_iff_continuous_domRestrict.2 hψ.continuous
  have hinj : InjOn ψ H := injOn_iff_injective.2 hψ.injective
  have hopen : ∀ V ⊆ H, IsOpen V → IsOpen (ψ '' V) := fun V hV hVo => by
    have := hψ.isOpenMap _ (hVo.preimage continuous_subtype_val)
    rwa [show H.domRestrict ψ '' (Subtype.val ⁻¹' V) = ψ '' V from by
      rw [domRestrict_eq, image_comp, Subtype.image_preimage_coe, inter_eq_right.2 hV]] at this
  have hHmem : H ∈ l := prod_mem_prod univ_mem self_mem_nhdsWithin
  have hclr : ∀ r ∈ Ioc (0 : ℝ) 1,
      closure (ψ '' univ ×ˢ Ioc 0 r) ⊆ ψ '' univ ×ˢ Ioc 0 r ∪ Z := by
    intro r hr y hy
    rcases hcl (closure_mono (image_mono (prod_mono le_rfl (Ioc_subset_Ioc le_rfl hr.2))) hy) with
      ⟨⟨u, t⟩, ⟨-, ht⟩, rfl⟩ | h
    · by_contra hnot
      rw [mem_union, not_or] at hnot
      have htr : r < t := not_le.1 fun h => hnot.1 ⟨(u, t), ⟨trivial, ht.1, h⟩, rfl⟩
      obtain ⟨_, ⟨a, ⟨-, ha⟩, rfl⟩, ⟨b, ⟨-, hb⟩, hab⟩⟩ := mem_closure_iff.1 hy
        (ψ '' univ ×ˢ Ioi r) (hopen _ (prod_mono le_rfl (Ioi_subset_Ioi hr.1.le))
          (isOpen_univ.prod isOpen_Ioi)) ⟨(u, t), ⟨trivial, htr⟩, rfl⟩
      have := hinj (show a ∈ H from ⟨trivial, hr.1.trans ha⟩) (show b ∈ H from ⟨trivial, hb.1⟩) hab.symm
      rw [this] at ha
      exact absurd hb.2 (not_le.2 ha)
    · exact .inr h
  obtain ⟨p, hp, hlim⟩ : ∃ p ∈ Z, Tendsto ψ l (𝓝 p) := by
    refine exists_tendsto_of_eventually_notMem hZ hHmem hcont (fun s hs => ?_) fun K hK hKZ => ?_
    · obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.1 hs
      obtain ⟨b, hb, hbB⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hB
      exact ⟨univ ×ˢ Ioo 0 b, prod_mem_prod univ_mem (Ioo_mem_nhdsGT hb),
        (prod_mono (fun x _ => (Filter.mem_top.1 hA).symm ▸ trivial) hbB).trans hAB,
        isPreconnected_univ_S2.prod isPreconnected_Ioo⟩
    · set C := closure (ψ '' univ ×ˢ Ioc 0 1) ∩ K
      have hC : C ⊆ ψ '' H := fun y hy => by
        rcases hcl hy.1 with h | h
        · exact image_mono (Set.prod_mono Subset.rfl Ioc_subset_Ioi_self) h
        · exact (disjoint_left.1 hKZ hy.2 h).elim
      have hpre : IsCompact (Prod.snd ∘ Subtype.val '' (H.domRestrict ψ ⁻¹' C)) :=
        (hψ.isInducing.isCompact_preimage' (hK.inter_left isClosed_closure)
          (by rw [range_domRestrict]; exact hC)).image (continuous_snd.comp continuous_subtype_val)
      have h0 : (0 : ℝ) ∉ Prod.snd ∘ Subtype.val '' (H.domRestrict ψ ⁻¹' C) :=
        fun ⟨q, _, hq⟩ => (ne_of_gt q.2.2) hq
      filter_upwards [prod_mem_prod univ_mem (inter_mem
        (nhdsWithin_le_nhds (hpre.isClosed.isOpen_compl.mem_nhds h0))
        (Ioc_mem_nhdsGT (zero_lt_one' ℝ)))] with q hq hqK
      exact hq.2.1 ⟨⟨q, trivial, hq.2.2.1⟩,
        ⟨subset_closure ⟨q, ⟨trivial, hq.2.2⟩, rfl⟩, hqK⟩, rfl⟩
  have hpψ : ∀ q ∈ H, ψ q ≠ p := fun q hq h =>
    disjoint_left.1 hψZ (mem_image_of_mem ψ hq) (h ▸ hp)
  let i : E3 → X := fun z => if z = 0 then p else ψ (direction z, ‖z‖)
  have hi0 : i 0 = p := if_pos rfl
  have hiψ : ∀ (u : S2) (t : ℝ), 0 < t → i (t • (u : E3)) = ψ (u, t) := fun u t ht => by
    simp only [i, if_neg (smul_S2_ne ht u), direction_smul ht u]
    rw [norm_smul, norm_S2, mul_one, Real.norm_of_nonneg ht.le]
  have hiz : ∀ z, z ≠ 0 → i z = ψ (direction z, ‖z‖) := fun z hz => if_neg hz
  have hicont : Continuous i := continuous_iff_continuousAt.2 fun z => by
    rcases eq_or_ne z 0 with rfl | hz
    · rw [continuousAt_iff_punctured_nhds, hi0]
      refine (hlim.comp (show Tendsto (fun w : E3 => (direction w, ‖w‖)) (𝓝[≠] 0) l from
        tendsto_top.prodMk ?_)).congr'
        (eventually_of_mem self_mem_nhdsWithin fun w hw => (hiz w hw).symm)
      exact tendsto_norm_nhdsNE_zero
    · refine ContinuousAt.congr (f := fun w => ψ (direction w, ‖w‖)) ?_
        (eventually_of_mem (isOpen_compl_singleton.mem_nhds hz) fun w hw => (hiz w hw).symm)
      exact ContinuousAt.comp (f := fun w : E3 => (direction w, ‖w‖))
        (hcont.continuousAt (hHo.mem_nhds ⟨trivial, norm_pos_iff.2 hz⟩))
        ((continuousOn_direction.continuousAt (isOpen_compl_singleton.mem_nhds hz)).prodMk
          continuous_norm.continuousAt)
  have hiinj : Function.Injective i := by
    intro a b h
    rcases eq_or_ne a 0 with rfl | ha <;> rcases eq_or_ne b 0 with rfl | hb
    · rfl
    · exact absurd ((hiz b hb) ▸ hi0 ▸ h).symm
        (hpψ (direction b, ‖b‖) ⟨trivial, mem_Ioi.2 (norm_pos_iff.2 hb)⟩)
    · exact absurd ((hiz a ha) ▸ hi0 ▸ h)
        (hpψ (direction a, ‖a‖) ⟨trivial, mem_Ioi.2 (norm_pos_iff.2 ha)⟩)
    · rw [hiz a ha, hiz b hb] at h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hinj
        (show (direction a, ‖a‖) ∈ H from ⟨trivial, mem_Ioi.2 (norm_pos_iff.2 ha)⟩)
        (show (direction b, ‖b‖) ∈ H from ⟨trivial, mem_Ioi.2 (norm_pos_iff.2 hb)⟩) h)
      rw [← norm_smul_direction ha, ← norm_smul_direction hb]
      simp_all
  have hiopen : IsOpenMap i := fun U hU => isOpen_iff_mem_nhds.2 <| by
    rintro _ ⟨z, hz, rfl⟩
    rcases eq_or_ne z 0 with rfl | hz0
    · obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds hz)
      set r := min ε 1
      have hr : r ∈ Ioc (0 : ℝ) 1 := ⟨lt_min hε one_pos, min_le_right _ _⟩
      have hmid : IsClosed (ψ '' univ ×ˢ {r}) :=
        ((isCompact_univ.prod isCompact_singleton).image_of_continuousOn
          (hcont.mono fun q hq => ⟨trivial, by rw [mem_Ioi, hq.2]; exact hr.1⟩)).isClosed
      obtain ⟨W, hWsub, hW, hpW, hWc, -⟩ := exists_isOpen_isPreconnected_diff_singleton hX
        (U := (Z \ {p})ᶜ ∩ (ψ '' univ ×ˢ {r})ᶜ) (inter_mem
          (hZ.sdiff.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
          (hmid.isOpen_compl.mem_nhds fun ⟨q, hq, hqp⟩ =>
            hpψ q ⟨trivial, by rw [mem_Ioi, hq.2]; exact hr.1⟩ hqp))
      have hsub : ψ '' univ ×ˢ Ioo 0 r ⊆ i '' U := by
        rintro _ ⟨⟨u, t⟩, ⟨-, ht⟩, rfl⟩
        refine ⟨t • (u : E3), hεU ?_, hiψ u t ht.1⟩
        rw [mem_ball_zero_iff, norm_smul, norm_S2, mul_one, Real.norm_of_nonneg ht.1.le]
        exact ht.2.trans_le (min_le_left _ _)
      rw [hi0]
      refine mem_of_superset (hW.mem_nhds hpW) fun w hw => ?_
      rcases eq_or_ne w p with rfl | hwp
      · exact ⟨0, hz, hi0⟩
      refine hsub (hWc.subset_left_of_subset_union (hopen _ (prod_mono le_rfl Ioo_subset_Ioi_self)
        (isOpen_univ.prod isOpen_Ioo)) isClosed_closure.isOpen_compl
        (disjoint_left.2 fun x hx hx' => hx' (subset_closure
          (image_mono (Set.prod_mono Subset.rfl Ioo_subset_Ioc_self) hx))) (fun x hx => ?_) ?_ ⟨hw, hwp⟩)
      · by_cases hxc : x ∈ closure (ψ '' univ ×ˢ Ioc 0 r)
        · rcases hclr r hr hxc with ⟨⟨u, t⟩, ⟨-, ht⟩, rfl⟩ | hxZ
          · exact .inl ⟨(u, t), ⟨trivial, ht.1, ht.2.lt_of_ne fun h =>
              (hWsub hx.1).2 ⟨(u, t), ⟨trivial, h⟩, rfl⟩⟩, rfl⟩
          · exact absurd hxZ fun h => (hWsub hx.1).1 ⟨h, hx.2⟩
        · exact .inr hxc
      · obtain ⟨q, hqW, hq⟩ := ((hlim.eventually (hW.mem_nhds hpW)).and
          (prod_mem_prod univ_mem (Ioo_mem_nhdsGT hr.1) : univ ×ˢ Ioo 0 r ∈ l)).exists
        exact ⟨ψ q, ⟨hqW, hpψ q ⟨trivial, hq.2.1⟩⟩, mem_image_of_mem ψ hq⟩
    · refine mem_of_superset ((hopen (H ∩ (fun q : S2 × ℝ => q.2 • (q.1 : E3)) ⁻¹' U)
        inter_subset_left (hHo.inter (hU.preimage (by fun_prop)))).mem_nhds
        ⟨(direction z, ‖z‖), ⟨⟨trivial, norm_pos_iff.2 hz0⟩, ?_⟩, (hiz z hz0).symm⟩) ?_
      · rw [mem_preimage, norm_smul_direction hz0]
        exact hz
      · rintro _ ⟨⟨u, t⟩, ⟨⟨-, ht⟩, hq⟩, rfl⟩
        exact ⟨t • (u : E3), hq, hiψ u t ht⟩
  exact ⟨p, hp, i, .of_continuous_injective_isOpenMap hicont hiinj hiopen, hi0, hiψ⟩

/-- The three-sphere less the centre of a chart is space, the chart becoming the inversion. -/
theorem exists_sphere_homeomorph_inversion {γ : E3 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hγ : IsOpenEmbedding γ) :
    ∃ Θ : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) E3,
      Θ.source = {γ 0}ᶜ ∧ Θ.target = univ ∧
        ∀ y : E3, y ≠ 0 → ‖y‖ ≤ 1 → Θ (γ y) = EuclideanGeometry.inversion 0 1 y := by
  let S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hS : IsTopologicalManifold 3 S3 := .of_chartedSpace_euclideanSpace
  obtain ⟨w, hw⟩ : ∃ w : S3, w ∉ range γ := by
    by_contra! hall
    have hc : IsCompact (γ ⁻¹' univ) :=
      hγ.isInducing.isCompact_preimage' isCompact_univ fun y _ => hall y
    rw [preimage_univ] at hc
    exact noncompact_univ E3 hc
  set σ := stereographic' 3 w
  have hσs : σ.source = {w}ᶜ := stereographic'_source w
  have hσt : σ.target = univ := stereographic'_target w
  have hσi : IsOpenEmbedding σ.symm := σ.symm.isOpenEmbedding (by simp [hσt])
  have hσr : range σ.symm = {w}ᶜ := by
    rw [← image_univ, ← hσt, ← σ.symm.toPartialEquiv.image_source_eq_target.trans hσs]
    rfl
  have hσfin : (range σ.symm)ᶜ.Finite := by rw [hσr, compl_compl]; exact finite_singleton _
  have hγs : ∀ y, γ y ∈ σ.source := fun y => hσs ▸ fun h => hw ⟨y, h⟩
  obtain ⟨Θ₀, hΘ₀⟩ := Schoenflies.exists_homeomorph_straighten (γ := σ ∘ γ) <| by
    refine .of_continuous_injective_isOpenMap (σ.continuousOn.comp_continuous hγ.continuous hγs)
      (fun a b h => hγ.injective (σ.injOn (hγs a) (hγs b) h)) fun U hU => ?_
    rw [image_comp]
    exact σ.isOpen_image_of_subset_source (hγ.isOpenMap U hU) (image_subset_iff.2 fun y _ => hγs y)
  obtain ⟨Φ₁, hΦ₁⟩ := exists_homeomorph_extending_punctures hS hS hσi hσfin
    (hσi.comp Θ₀.isOpenEmbedding) (by rwa [range_comp, Θ₀.range_coe, image_univ])
  -- the inversion, extended over the two poles
  let I := EuclideanGeometry.inversion (0 : E3) 1
  have hI0 : ∀ y : E3, y ≠ 0 → I y ≠ 0 := fun y hy h => by
    simp [I, EuclideanGeometry.inversion_eq_center one_ne_zero, hy] at h
  let J : OpenPartialHomeomorph E3 E3 :=
    { toFun := I, invFun := I, source := {0}ᶜ, target := {0}ᶜ
      map_source' := hI0
      map_target' := hI0
      left_inv' := fun y _ => EuclideanGeometry.inversion_inversion _ one_ne_zero y
      right_inv' := fun y _ => EuclideanGeometry.inversion_inversion _ one_ne_zero y
      open_source := isOpen_compl_singleton
      open_target := isOpen_compl_singleton
      continuousOn_toFun := continuousOn_const.inversion continuousOn_const continuousOn_id
        fun y hy => hy
      continuousOn_invFun := continuousOn_const.inversion continuousOn_const continuousOn_id
        fun y hy => hy }
  have hv : IsOpenEmbedding (Subtype.val : ({0}ᶜ : Set E3) → E3) :=
    isOpen_compl_singleton.isOpenEmbedding_subtypeVal
  have hJr : range (fun y : ({0}ᶜ : Set E3) => I y) = {0}ᶜ :=
    (image_eq_range I _).symm.trans J.toPartialEquiv.image_source_eq_target
  have hfin0 : ∀ A : Set E3, A = {0}ᶜ → (σ.symm '' A)ᶜ.Finite := fun A hA => by
    refine ((finite_singleton w).insert (σ.symm 0)).subset fun x hx => ?_
    by_contra h
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at h
    obtain ⟨y, rfl⟩ : x ∈ range σ.symm := hσr.symm ▸ h.2
    exact hx ⟨y, hA ▸ fun hy => h.1 (congrArg σ.symm hy), rfl⟩
  obtain ⟨Φ₂, hΦ₂⟩ := exists_homeomorph_extending_punctures hS hS (hσi.comp hv)
    (by rw [range_comp, Subtype.range_coe]; exact hfin0 _ rfl)
    (e' := σ.symm ∘ fun y : ({0}ᶜ : Set E3) => I y)
    (hσi.comp J.isOpenEmbedding_restrict) (by rw [range_comp, hJr]; exact hfin0 _ rfl)
  have hpole : Φ₂ (σ.symm 0) = w := by
    by_contra hne
    obtain ⟨a, ha⟩ : Φ₂ (σ.symm 0) ∈ range σ.symm := hσr.symm ▸ hne
    obtain ⟨v, hv⟩ : ∃ v : E3, v ≠ 0 := exists_ne 0
    have htend : Tendsto (fun s : ℝ => σ (Φ₂ (σ.symm (s • v)))) (𝓝 0) (𝓝 a) := by
      have h1 : ContinuousAt (fun s : ℝ => σ (Φ₂ (σ.symm (s • v)))) 0 := by
        refine ContinuousAt.comp (g := σ) ?_ ((Φ₂.continuous.comp (hσi.continuous.comp
          (continuous_id.smul continuous_const))).continuousAt)
        rw [zero_smul, ← ha]
        exact σ.continuousAt (σ.map_target (hσt ▸ trivial))
      have h2 := h1.tendsto
      rwa [zero_smul, ← ha, σ.right_inv (hσt ▸ trivial)] at h2
    have hnorm : ∀ s : ℝ, 0 < s → ‖σ (Φ₂ (σ.symm (s • v)))‖ = (s * ‖v‖)⁻¹ := fun s hs => by
      rw [show Φ₂ (σ.symm (s • v)) = σ.symm (I (s • v)) from
        hΦ₂ ⟨s • v, smul_ne_zero hs.ne' hv⟩, σ.right_inv (hσt ▸ trivial), ← dist_zero_right,
        EuclideanGeometry.dist_inversion_center, one_pow, dist_zero_right, norm_smul,
        Real.norm_of_nonneg hs.le, one_div]
    have h3 : Tendsto (fun s : ℝ => (s * ‖v‖)⁻¹) (𝓝[>] 0) atTop := by
      refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · simpa using (tendsto_id.mul_const ‖v‖).mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)))
      · exact eventually_of_mem self_mem_nhdsWithin fun s hs =>
          mul_pos hs (norm_pos_iff.2 hv)
    exact not_tendsto_nhds_of_tendsto_atTop h3 _
      ((htend.norm.mono_left nhdsWithin_le_nhds).congr'
        (eventually_of_mem self_mem_nhdsWithin hnorm))
  refine ⟨(Φ₁.trans Φ₂).toOpenPartialHomeomorph.trans σ, ?_, ?_, fun y hy hy1 => ?_⟩
  · ext x
    simp only [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
      univ_inter, mem_preimage, hσs, mem_compl_iff, mem_singleton_iff]
    have hγ0 : Φ₁ (γ 0) = σ.symm 0 := by
      rw [← σ.left_inv (hγs 0), hΦ₁, Function.comp_apply]
      exact congrArg σ.symm (hΘ₀ 0 (mem_closedBall_self zero_le_one))
    rw [← hpole, Homeomorph.toOpenPartialHomeomorph_apply, Homeomorph.trans_apply,
      Φ₂.injective.eq_iff, ← hγ0, Φ₁.injective.eq_iff]
  · simp [hσt]
  · rw [OpenPartialHomeomorph.trans_apply, Homeomorph.toOpenPartialHomeomorph_apply,
      Homeomorph.trans_apply, ← σ.left_inv (hγs y), hΦ₁, Function.comp_apply,
      show Θ₀ (σ (γ y)) = y from hΘ₀ y (mem_closedBall_zero_iff.2 hy1),
      show Φ₂ (σ.symm y) = σ.symm (I y) from hΦ₂ ⟨y, hy⟩, σ.right_inv (hσt ▸ trivial)]

end KneserMilnor
