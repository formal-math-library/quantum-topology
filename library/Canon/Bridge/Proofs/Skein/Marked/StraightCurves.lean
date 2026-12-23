/-
Framed curves made affine along the strands of a crossing.
-/
import Canon.Bridge.Proofs.Skein.Marked.CurveReparam
import Canon.Bridge.Proofs.Skein.Marked.StraightParameter
import Canon.Bridge.Proofs.Skein.Marked.StrandInterval
import Canon.Bridge.Proofs.Skein.Marked.Windows

/-!
# Windows of framed curves at a crossing

Framed curves whose points in an open cube of a chart of space are the cores of the two strands
of the standard crossing get, after a change of parameters, windows along these cores.

## Main result

* `Skein.MarkedBridge.exists_straight_curves`: the change of parameters and the windows.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

open KRel

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- The point of a component of a system of framed curves. -/
def curvePoint {n m : ℕ} (loop : Fin n → ℝ → FramedPoint F) (arc : Fin m → ℝ → FramedPoint F) :
    Fin n ⊕ Fin m → ℝ → F × ℝ :=
  Sum.elim (fun i t => (loop i t).proj) fun j t => (arc j t).proj

variable [IsManifold (𝓡∂ 2) ∞ F] {B : Set F} {n m : ℕ} {loop : Fin n → ℝ → FramedPoint F}
  {arc : Fin m → ℝ → FramedPoint F} {φ : EuclideanSpace ℝ (Fin 3) → F × ℝ}

/-- One point of the curves has one parameter, up to the period of a loop. -/
theorem IsMarkedCurves.eq_of_curvePoint_eq (h : IsMarkedCurves B loop arc) {k k' : Fin n ⊕ Fin m}
    {t t' : ℝ} (ht : t ∈ coreDom k) (ht' : t' ∈ coreDom k')
    (e : curvePoint loop arc k t = curvePoint loop arc k' t') :
    k = k' ∧ ∃ z : ℤ, t' = t + z ∧ (k.isRight → z = 0) := by
  rcases k with i | i <;> rcases k' with j | j
  · obtain ⟨rfl, z, hz⟩ := h.loops.injective i j t t' e
    exact ⟨rfl, z, hz, by simp⟩
  · exact absurd e (h.disjoint i j t t' ht')
  · exact absurd e.symm (h.disjoint j i t' t ht)
  · obtain ⟨rfl, rfl⟩ := h.injective i j t ht t' ht' e
    exact ⟨rfl, 0, by simp, fun _ => rfl⟩

/-- The parameters along one strand and a change of parameter which straightens them. -/
theorem IsMarkedCurves.exists_strand_parameter [T2Space F] (h : IsMarkedCurves B loop arc)
    (hemb : Topology.IsOpenEmbedding φ) (hsm : ContMDiff (𝓡 3) thickeningModel ∞ φ)
    (hbij : ∀ p, Bijective (mfderiv (𝓡 3) thickeningModel φ p))
    (hint : ∀ p, (𝓡∂ 2).IsInteriorPoint (φ p).1)
    (hlines : ∀ k, ∀ t ∈ coreDom k, ∀ p : EuclideanSpace ℝ (Fin 3), (∀ i, |p i| < 4) →
      curvePoint loop arc k t = φ p → ∃ w X, p = crossStrip w (X, 0))
    (w : Fin 2) (hw : ∃ k, ∃ t ∈ coreDom k, curvePoint loop arc k t = φ (crossStrip w (0, 0))) :
    ∃ (k : Fin n ⊕ Fin m) (τ v p q : ℝ) (θ : ℝ → ℝ), v ≠ 0 ∧ |v| * (39 / 10) < 1 / 2 ∧
      (∀ i, k = Sum.inl i → IsLoopParameter θ) ∧ (∀ j, k = Sum.inr j → IsArcParameter θ) ∧
      Ioo p q ⊆ interior (coreDom k) ∧
      (∀ t ∈ Ioo p q, ∃ X, curvePoint loop arc k t = φ (crossStrip w (X, 0))) ∧
      (∀ t ∈ coreDom k, (∀ z : ℤ, (k.isRight → z = 0) → t + z ∉ Ioo p q) → θ t = t) ∧
      ∀ X, |X| ≤ 39 / 10 → τ + v * X ∈ Ioo p q ∧ θ (τ + v * X) ∈ Ioo p q ∧
        curvePoint loop arc k (θ (τ + v * X)) = φ (crossStrip w (X, 0)) := by
  obtain ⟨k, τ, hτ, hτ0⟩ := hw
  set w' : Fin 2 := if w = 0 then 1 else 0 with hw'
  have hline : ∀ t ∈ coreDom k, ∀ p : EuclideanSpace ℝ (Fin 3), (∀ i, |p i| < 4) →
      curvePoint loop arc k t = φ p → ∃ X, p = crossStrip w (X, 0) ∨ p = crossStrip w' (X, 0) := by
    intro t ht p hp e
    obtain ⟨u, X, rfl⟩ := hlines k t ht p hp e
    refine ⟨X, ?_⟩
    fin_cases u <;> fin_cases w <;> simp [hw']
  have hne : ∀ X Y : ℝ, crossStrip w (X, 0) ≠ crossStrip w' (Y, 0) := fun X Y e => by
    have := eq_of_crossStrip_eq (by simp) (by simp) e
    fin_cases w <;> simp [hw'] at this
  have hnb : ∀ j b, (arc j (endTime b)).proj ∉ range φ := fun j b ⟨p, hp⟩ =>
    ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).1 (h.end_boundary j b) (hp ▸ hint p)
  have hproj : ContMDiff thickeningModel.tangent thickeningModel ∞
      (Bundle.TotalSpace.proj : FramedPoint F → F × ℝ) :=
    Bundle.contMDiff_proj (IB := thickeningModel) (TangentSpace thickeningModel : F × ℝ → Type _)
  -- the interval
  obtain ⟨t₁, t₂, ht₁, ht₂, hD, hexit⟩ : ∃ t₁ t₂, t₁ < τ ∧ τ < t₂ ∧ Icc t₁ t₂ ⊆ coreDom k ∧
      ∀ t ∈ ({t₁, t₂} : Set ℝ),
        curvePoint loop arc k t ∉ range φ ∨ curvePoint loop arc k t = curvePoint loop arc k τ := by
    cases k with
    | inl i =>
      refine ⟨τ - 1, τ + 1, by linarith, by linarith, subset_univ _, ?_⟩
      rintro t (rfl | rfl) <;> right
      · exact congrArg Bundle.TotalSpace.proj ((h.loops.periodic i).sub_eq τ)
      · exact congrArg Bundle.TotalSpace.proj (h.loops.periodic i τ)
    | inr j =>
      have h0 : τ ≠ 0 := fun e => hnb j false ⟨_, (e ▸ hτ0).symm⟩
      have h1 : τ ≠ 1 := fun e => hnb j true ⟨_, (e ▸ hτ0).symm⟩
      refine ⟨0, 1, hτ.1.lt_of_ne' h0, hτ.2.lt_of_ne h1, subset_rfl, ?_⟩
      rintro t (rfl | rfl) <;> left
      exacts [hnb j false, hnb j true]
  have hsmooth : ∀ t ∈ interior (coreDom k),
      ContMDiffAt 𝓘(ℝ) thickeningModel ∞ (curvePoint loop arc k) t ∧
        mfderiv 𝓘(ℝ) thickeningModel (curvePoint loop arc k) t (1 : ℝ) ≠ 0 := by
    intro t ht
    cases k with
    | inl i => exact ⟨(hproj.comp (h.loops.smooth i)).contMDiffAt,
        (h.loops.independent i t).ne_zero 0⟩
    | inr j =>
      rw [coreDom_inr] at ht
      have hn : Icc (0 : ℝ) 1 ∈ 𝓝 t := mem_interior_iff_mem_nhds.1 ht
      refine ⟨(hproj.comp_contMDiffOn (h.smooth j)).contMDiffAt hn, ?_⟩
      have := (h.independent j t (interior_subset ht)).ne_zero 0
      simp only [arcVelocity] at this
      rwa [mfderivWithin_of_mem_nhds hn] at this
  have hcont : ContinuousOn (curvePoint loop arc k) (coreDom k) := by
    cases k with
    | inl i => exact (hproj.comp (h.loops.smooth i)).continuous.continuousOn
    | inr j => exact (hproj.comp_contMDiffOn (h.smooth j)).continuousOn
  have hrint : ∀ t ∈ coreDom k, curvePoint loop arc k t ∈ range φ → t ∈ interior (coreDom k) := by
    intro t ht hr
    cases k with
    | inl i => simp
    | inr j =>
      rw [coreDom_inr] at ht ⊢
      rw [interior_Icc]
      refine ⟨ht.1.lt_of_ne' fun e => ?_, ht.2.lt_of_ne fun e => ?_⟩ <;> subst e
      exacts [hnb j false hr, hnb j true hr]
  obtain ⟨p, q, hp, hq, hτpq, hsub, hg, hgd, hgl, hgs⟩ :=
    exists_strand_interval (E := Vec3) hemb hsm hbij (b := 4) (by norm_num) hcont
      (fun t ht => (hsmooth t ht).1) (fun t ht => (hsmooth t ht).2) hrint
      (L := fun X => crossStrip w (X, 0)) (L' := fun X => crossStrip w' (X, 0)) (i := crossAxis w)
      ((contDiff_crossStrip w).comp (contDiff_id.prodMk contDiff_const))
      (fun X => crossStrip_crossAxis w _) ((contDiff_crossStrip w').continuous.comp (by fun_prop))
      (i' := crossAxis w') (fun X => crossStrip_crossAxis w' _)
      (fun X hX => abs_crossStrip_lt (by norm_num) hX (by simp)) hne
      (fun t ht p hp e => hline t ht p hp e) hτ hτ0 ht₁ ht₂ hD hexit
  set g : ℝ → ℝ := fun t => invFun φ (curvePoint loop arc k t) (crossAxis w) with hgdef
  have hg0 : g τ = 0 := by
    simp only [hgdef, hτ0, leftInverse_invFun hemb.injective _, crossStrip_crossAxis]
  have hinj : InjOn g (Ioo p q) := by
    rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Ioo p q) (fun t ht =>
      ((hg.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt
        (by simp)).hasDerivAt.hasDerivWithinAt) hgd with hs | hs
    · exact (strictAntiOn_of_deriv_neg (convex_Ioo p q) hg.continuousOn
        (by rwa [interior_Ioo])).injOn
    · exact (strictMonoOn_of_deriv_pos (convex_Ioo p q) hg.continuousOn
        (by rwa [interior_Ioo])).injOn
  have hlen : q - p ≤ 1 := by
    by_contra hgt
    have ha : (p + q - 1) / 2 ∈ Ioo p q := ⟨by linarith, by linarith⟩
    have hb : (p + q - 1) / 2 + 1 ∈ Ioo p q := ⟨by linarith, by linarith⟩
    cases k with
    | inl i =>
      have := hinj ha hb (by
        simp only [hgdef, curvePoint, Sum.elim_inl]
        rw [h.loops.periodic i _])
      linarith
    | inr j =>
      have hab := hsub ha
      have hbb := hsub hb
      rw [coreDom_inr, interior_Icc] at hab hbb
      linarith [hab.1, hbb.2]
  have hA : ∀ X ∈ Icc (-(79 / 20) : ℝ) (79 / 20), ∃ t ∈ Ioo p q, g t = X :=
    hgs _ (by norm_num)
  have hcurve : ∀ t ∈ Ioo p q, curvePoint loop arc k t = φ (crossStrip w (g t, 0)) :=
    fun t ht => (hgl t ht).2
  obtain ⟨θ, v, hv, hpar, harc, hfix, hX⟩ : ∃ (θ : ℝ → ℝ) (v : ℝ), v ≠ 0 ∧
      (∀ i, k = Sum.inl i → IsLoopParameter θ) ∧ (∀ j, k = Sum.inr j → IsArcParameter θ) ∧
      (∀ t ∈ coreDom k, (∀ z : ℤ, (k.isRight → z = 0) → t + z ∉ Ioo p q) → θ t = t) ∧
      ∀ X ∈ Icc (-(39 / 10) : ℝ) (39 / 10),
        τ + v * X ∈ Ioo p q ∧ θ (τ + v * X) ∈ Ioo p q ∧ g (θ (τ + v * X)) = X := by
    cases k with
    | inl i =>
      obtain ⟨θ, v, hv, hθ, hd, hper, hfix, hX⟩ := exists_periodic_straight_parameter hτpq hlen
        hg hgd hg0 (show (0 : ℝ) < 39 / 10 by norm_num) (by norm_num) hA
      exact ⟨θ, v, hv, fun _ _ => ⟨hθ, hd, hper⟩, fun j hj => (by simp at hj),
        fun t _ ht => hfix t fun z => ht z (by simp), hX⟩
    | inr j =>
      obtain ⟨θ, v, p', q', hv, hp', -, hq', hθ, hd, hid, hX⟩ := exists_straight_parameter hτpq
        hg hgd hg0 (show (0 : ℝ) < 39 / 10 by norm_num) (by norm_num) hA
      have h01 := hD ⟨le_rfl, ht₁.le.trans ht₂.le⟩
      have h01' := hD ⟨ht₁.le.trans ht₂.le, le_rfl⟩
      rw [coreDom_inr] at h01 h01'
      refine ⟨θ, v, hv, fun i hi => (by simp at hi), fun _ _ => ⟨hθ, hd, hid 0 (Or.inl ?_),
        hid 1 (Or.inr ?_)⟩, fun t _ ht => hid t ?_, fun X hXA => ?_⟩
      · linarith [h01.1]
      · linarith [h01'.2]
      · have := ht 0 fun _ => rfl
        simp only [Int.cast_zero, add_zero, mem_Ioo, not_and_or, not_lt] at this
        rcases this with h' | h'
        exacts [Or.inl (by linarith), Or.inr (by linarith)]
      · obtain ⟨k1, k2, k3⟩ := hX X hXA
        exact ⟨⟨by linarith [k1.1], by linarith [k1.2]⟩, ⟨by linarith [k2.1], by linarith [k2.2]⟩,
          k3⟩
  refine ⟨k, τ, v, p, q, θ, hv, ?_, hpar, harc, hsub, fun t ht => ⟨g t, hcurve t ht⟩, hfix,
    fun X hXA => ?_⟩
  · obtain ⟨a1, -⟩ := hX (39 / 10) ⟨by norm_num, le_rfl⟩
    obtain ⟨b1, -⟩ := hX (-(39 / 10)) ⟨le_rfl, by norm_num⟩
    rcases abs_cases v with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;>
      linarith [a1.1, a1.2, b1.1, b1.2]
  · obtain ⟨k1, k2, k3⟩ := hX X (abs_le.1 hXA)
    exact ⟨k1, k2, by rw [hcurve _ k2, k3]⟩

/-- **Straight curves.**  After a change of parameters the curves have windows along the cores of
the two strands. -/
theorem exists_straight_curves [T2Space F] (T : MarkedCurves F B)
    (hemb : Topology.IsOpenEmbedding φ) (hsm : ContMDiff (𝓡 3) thickeningModel ∞ φ)
    (hbij : ∀ p, Bijective (mfderiv (𝓡 3) thickeningModel φ p))
    (hint : ∀ p, (𝓡∂ 2).IsInteriorPoint (φ p).1)
    (hlines : ∀ k, ∀ t ∈ coreDom k, ∀ p : EuclideanSpace ℝ (Fin 3), (∀ i, |p i| < 4) →
      curvePoint T.loop T.arc k t = φ p → ∃ w X, p = crossStrip w (X, 0))
    (hmid : ∀ w, ∃ k, ∃ t ∈ coreDom k,
      curvePoint T.loop T.arc k t = φ (crossStrip w (0, 0))) :
    ∃ (loop : Fin T.numLoops → ℝ → FramedPoint F) (arc : Fin T.numArcs → ℝ → FramedPoint F)
      (hT : IsMarkedCurves B loop arc),
      T.IsStep ⟨T.numLoops, T.numArcs, loop, arc, hT⟩ ∧
      (∀ i, range (loop i) = range (T.loop i)) ∧
      (∀ j, arc j '' Icc 0 1 = T.arc j '' Icc 0 1) ∧
      ∃ ι τ v, IsWindows φ (curvePoint loop arc) ι τ v := by
  choose κ τ v p q θ hv hshort hloop harc hsub hline hfix hX using fun w =>
    T.isMarkedCurves.exists_strand_parameter hemb hsm hbij hint hlines w (hmid w)
  let θk : Fin 2 → Fin T.numLoops ⊕ Fin T.numArcs → ℝ → ℝ := fun w k =>
    if κ w = k then θ w else id
  have hθl : ∀ w i, IsLoopParameter (θk w (Sum.inl i)) := fun w i => by
    simp only [θk]
    split_ifs with h
    exacts [hloop w i h, .id]
  have hθa : ∀ w j, IsArcParameter (θk w (Sum.inr j)) := fun w j => by
    simp only [θk]
    split_ifs with h
    exacts [harc w j h, .id]
  let Θ : Fin T.numLoops ⊕ Fin T.numArcs → ℝ → ℝ := fun k => θk 0 k ∘ θk 1 k
  have hΘl : ∀ i, IsLoopParameter (Θ (Sum.inl i)) := fun i => (hθl 0 i).comp (hθl 1 i)
  have hΘa : ∀ j, IsArcParameter (Θ (Sum.inr j)) := fun j => (hθa 0 j).comp (hθa 1 j)
  refine ⟨fun i t => T.loop i (Θ (Sum.inl i) t), fun j t => T.arc j (Θ (Sum.inr j) t),
    T.isMarkedCurves.reparam hΘl hΘa, T.isStep_reparam hΘl hΘa, fun i => ?_, fun j => ?_,
    κ, τ, v, hv, hshort, fun w X hXw => hsub w (hX w X hXw).1, fun w X hXw => ?_, fun i t => ?_⟩
  · exact (hΘl i).surjective.range_comp (T.loop i)
  · show (T.arc j ∘ Θ (Sum.inr j)) '' Icc 0 1 = _
    rw [image_comp,
      (hΘa j).image_Icc]
  · -- the other change does not move the window
    obtain ⟨h1, h2, h3⟩ := hX w X hXw
    have other : ∀ w', w' ≠ w → ∀ t ∈ Ioo (p w) (q w), θk w' (κ w) t = t := by
      intro w' hne t ht
      simp only [θk]
      split_ifs with hk
      · refine hfix w' t (hk ▸ interior_subset (hsub w ht)) fun z hz hmem => ?_
        obtain ⟨Y, hY⟩ := hline w' _ hmem
        obtain ⟨Y', hY'⟩ := hline w t ht
        have hper : curvePoint T.loop T.arc (κ w') (t + z) =
            curvePoint T.loop T.arc (κ w) t := by
          rw [hk]
          revert hz
          rw [hk]
          cases κ w with
          | inl i =>
            intro _
            exact congrArg Bundle.TotalSpace.proj
              (by simpa using (T.isMarkedCurves.loops.periodic i).int_mul z t)
          | inr j => intro hz; rw [hz rfl, Int.cast_zero, add_zero]
        rw [hY, hY'] at hper
        exact hne (eq_of_crossStrip_eq (by simp) (by simp) (hemb.injective hper))
      · rfl
    have hw : θk w (κ w) = θ w := by simp [θk]
    have hΘ : Θ (κ w) (τ w + v w * X) = θ w (τ w + v w * X) := by
      rcases Fin.exists_fin_two.1 ⟨w, rfl⟩ with rfl | rfl
      · show θk 0 (κ 0) (θk 1 (κ 0) _) = _
        rw [other 1 (by decide) _ h1, hw]
      · show θk 0 (κ 1) (θk 1 (κ 1) _) = _
        rw [hw, other 0 (by decide) _ h2]
    rw [← h3, ← hΘ]
    cases κ w <;> rfl
  · show (T.loop i (Θ (Sum.inl i) (t + 1))).proj = _
    rw [(hΘl i).map_add_one]
    exact congrArg Bundle.TotalSpace.proj (T.isMarkedCurves.loops.periodic i _)

end Skein.MarkedBridge
