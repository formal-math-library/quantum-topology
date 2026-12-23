/-
Maps of corners which exchange the two edges.
-/
import Canon.Bordism.HalfLine
import Canon.Lemmas.Checks.OpenClosed.CollarFaces
import Canon.Manifold.Orientation.Interval
import Canon.Manifold.Orientation.Prod

/-!
# Maps which exchange the edges at a corner

Two collars of a surface with corners which meet at a corner have its two edges as their bottoms.
If both preserve orientation, the one curve ends at the corner and the other one starts there.

## Main results

* `Checks.toFun_eq_line_iff_of_swap`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Manifold Module

noncomputable section

namespace Checks

/-- The direction of the line. -/
abbrev unitVector : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1

/-- A linear isomorphism of the plane which sends the half axes to each other reverses
orientation. -/
theorem map_prod_line_eq_neg
    (A : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ≃ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n)
    (h1 : A (unitVector, 0) = (0, m • unitVector)) (h2 : A (0, unitVector) = (n • unitVector, 0)) :
    _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))) A
        (_root_.Orientation.prod Manifold.Orientation.line Manifold.Orientation.line) =
      -_root_.Orientation.prod Manifold.Orientation.line Manifold.Orientation.line := by
  rw [_root_.Orientation.map_eq_neg_iff_det_neg _ _ (by simp)]
  let e := (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
  let B := (e.prod e).reindex finSumFinEquiv
  have e0 : finSumFinEquiv.symm (0 : Fin (1 + 1)) = Sum.inl 0 := by decide
  have e1 : finSumFinEquiv.symm (1 : Fin (1 + 1)) = Sum.inr 0 := by decide
  have hB0 : B 0 = (unitVector, 0) := by
    rw [Basis.reindex_apply, e0]
    simp [e]
  have hB1 : B 1 = (0, unitVector) := by
    rw [Basis.reindex_apply, e1]
    simp [e]
  have hr : ∀ w, B.repr w 0 = w.1 0 ∧ B.repr w 1 = w.2 0 := fun w => by
    constructor
    · rw [Basis.repr_reindex_apply, e0]
      simp [e]
    · rw [Basis.repr_reindex_apply, e1]
      simp [e]
  have hdet : LinearMap.det (A : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) = -(n * m) := by
    rw [← LinearMap.det_toMatrix B, Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply, hB0, hB1, LinearEquiv.coe_coe, h1, h2, (hr _).1, (hr _).2]
    simp
  have hne := A.isUnit_det'.ne_zero
  rw [hdet] at hne ⊢
  exact neg_lt_zero.2 (lt_of_le_of_ne (mul_nonneg hn hm) fun h => hne (by rw [← h, neg_zero]))

/-- An orientation-preserving map which exchanges the half axes carries the one direction to the
other. -/
theorem eq_line_iff_of_map_prod_eq
    (A : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ≃ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n)
    (h1 : A (unitVector, 0) = (0, m • unitVector)) (h2 : A (0, unitVector) = (n • unitVector, 0))
    {a b : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 1))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1))))}
    (hab : _root_.Orientation.map
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))) A
      (_root_.Orientation.prod Manifold.Orientation.line a) =
        _root_.Orientation.prod Manifold.Orientation.line b) :
    a = Manifold.Orientation.line ↔ b ≠ Manifold.Orientation.line := by
  have hneg := map_prod_line_eq_neg A hm hn h1 h2
  have hline : Manifold.Orientation.line ≠ -Manifold.Orientation.line :=
    Module.Ray.ne_neg_self _
  rcases _root_.Orientation.eq_or_eq_neg a Manifold.Orientation.line (Fintype.card_fin _)
    with rfl | rfl <;> rcases _root_.Orientation.eq_or_eq_neg b Manifold.Orientation.line
      (Fintype.card_fin _) with rfl | rfl
  · exact absurd (hab.symm.trans hneg) (Module.Ray.ne_neg_self _)
  · exact iff_of_true rfl hline.symm
  · exact iff_of_false hline.symm fun h => h rfl
  · rw [_root_.Orientation.prod_neg_right, _root_.Orientation.map_neg, hneg] at hab
    exact absurd hab.symm (Module.Ray.ne_neg_self _)

variable {P Q : Type*} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 1) P]
  [IsManifold (𝓡∂ 1) ∞ P] [TopologicalSpace Q] [ChartedSpace (EuclideanHalfSpace 1) Q]
  [IsManifold (𝓡∂ 1) ∞ Q] {oP : Manifold.Orientation (𝓡∂ 1) P} {oQ : Manifold.Orientation (𝓡∂ 1) Q}
  {C : EuclideanHalfSpace 1 × P → EuclideanHalfSpace 1 × Q} {p : P} {q : Q}

/-- **A map which exchanges the edges at a corner** reverses the orientation of the charts. -/
theorem toFun_eq_line_iff_of_swap (hp : (𝓡∂ 1).IsBoundaryPoint p) (hq : (𝓡∂ 1).IsBoundaryPoint q)
    (hC : MDifferentiableAt quarterPlane quarterPlane C (halfLineMk 0, p))
    (h0 : C (halfLineMk 0, p) = (halfLineMk 0, q))
    (h1 : ∀ᶠ t in 𝓝 (halfLineMk 0), (C (t, p)).1 = halfLineMk 0)
    (h2 : ∀ᶠ y in 𝓝 p, (C (halfLineMk 0, y)).2 = q)
    (ho : (BordismB.halfLine.prod oP).PreservesAt (BordismB.halfLine.prod oQ) C
      (halfLineMk 0, p)) :
    oP.toFun p = Manifold.Orientation.line ↔ oQ.toFun q ≠ Manifold.Orientation.line := by
  set x : EuclideanHalfSpace 1 × P := (halfLineMk 0, p) with hx
  let L : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) := mfderiv quarterPlane quarterPlane C x
  let W : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →
      EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
    writtenInExtChartAt quarterPlane quarterPlane x C
  have hxx : extChartAt quarterPlane x x = 0 := (isCornerPoint_prod_iff _ p).2 ⟨rfl, hp⟩
  have hyy : extChartAt quarterPlane (C x) (C x) = 0 := by
    rw [h0]
    exact (isCornerPoint_prod_iff _ q).2 ⟨rfl, hq⟩
  have hW : HasFDerivWithinAt W L (range quarterPlane) 0 := by
    have h := hC.hasMFDerivAt.2
    rwa [hxx] at h
  have hW0 : W 0 = 0 := by
    have h := extChartAt_to_inv (I := quarterPlane) x
    rw [hxx] at h
    show extChartAt quarterPlane (C x) (C ((extChartAt quarterPlane x).symm 0)) = 0
    rw [h, hyy]
  -- a function which does not decrease along a half axis has a nonnegative derivative
  have axis : ∀ (w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
      (ℓ : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ),
      segment ℝ 0 w ⊆ range quarterPlane → (∀ᶠ y in 𝓝[segment ℝ 0 w] 0, 0 ≤ ℓ (W y)) →
        0 ≤ ℓ (L w) := by
    intro w ℓ hw h
    have h3 : IsLocalMinOn (ℓ ∘ W) (segment ℝ 0 w) 0 := by
      filter_upwards [h] with y hy
      simpa [hW0] using hy
    exact h3.hasFDerivWithinAt_nonneg (f' := ℓ.comp L)
      (ℓ.hasFDerivAt.comp_hasFDerivWithinAt _ (hW.mono hw))
      (mem_posTangentConeAt_of_segment_subset (y := w) (by rw [zero_add]))
  have hpos : ∀ y, 0 ≤ (W y).1 0 ∧ 0 ≤ (W y).2 0 := fun y =>
    ⟨(chartAt (EuclideanHalfSpace 1) (C x).1 _).2, (chartAt (EuclideanHalfSpace 1) (C x).2 _).2⟩
  let ℓ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let ℓ₁ := ℓ.comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
  let ℓ₂ := ℓ.comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
  have hr : ∀ s t : EuclideanHalfSpace 1, segment ℝ 0 (s.1, t.1) ⊆ range quarterPlane := fun s t =>
    quarterPlane.convex_range.segment_subset ⟨chartAt _ x x, hxx⟩ ⟨(s, t), rfl⟩
  have hu : (halfLineMk 1).1 = unitVector := by
    ext i
    rw [Subsingleton.elim i 0]
    exact (halfLineCoord_mk_of_nonneg zero_le_one).trans (by simp)
  have hz : (halfLineMk 0).1 = 0 := by
    ext i
    rw [Subsingleton.elim i 0]
    exact halfLineCoord_mk_of_nonneg le_rfl
  have hsymm : Tendsto (extChartAt quarterPlane x).symm (𝓝 0) (𝓝 x) := by
    have h := continuousAt_extChartAt_symm (I := quarterPlane) x
    rwa [ContinuousAt, extChartAt_to_inv, hxx] at h
  -- a point on a half axis stays on an edge
  have hseg : ∀ {w y : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)}, y ∈ segment ℝ 0 w →
      (w.1 = 0 → y.1 = 0) ∧ (w.2 = 0 → y.2 = 0) := by
    intro w y hy
    rw [segment_eq_image'] at hy
    obtain ⟨s, -, rfl⟩ := hy
    constructor <;> intro h <;> simp [h]
  have hzero : ∀ (w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
      (ℓ : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ),
      segment ℝ 0 w ⊆ range quarterPlane → (∀ᶠ y in 𝓝[segment ℝ 0 w] 0, ℓ (W y) = 0) →
        ℓ (L w) = 0 := fun w ℓ hw h =>
    le_antisymm (neg_nonneg.1 (axis w (-ℓ) hw (h.mono fun y hy => by simp [hy])))
      (axis w ℓ hw (h.mono fun y hy => hy.ge))
  have hp0 : (extChartAt (𝓡∂ 1) p).symm 0 = p := by
    have h := extChartAt_to_inv (I := 𝓡∂ 1) p
    rwa [(extChartAt_eq_zero_iff p).2 hp] at h
  have ht0 : (extChartAt (𝓡∂ 1) (halfLineMk 0)).symm 0 = halfLineMk 0 := by
    have h := extChartAt_to_inv (I := 𝓡∂ 1) (halfLineMk 0)
    rwa [show extChartAt (𝓡∂ 1) (halfLineMk 0) (halfLineMk 0) = 0 from hz] at h
  have hq0 : extChartAt (𝓡∂ 1) (C x).2 q = 0 := by
    rw [h0]
    exact (extChartAt_eq_zero_iff q).2 hq
  have hL1 : L (unitVector, 0) = (0, (L (unitVector, 0)).2 0 • unitVector) := by
    have h : ℓ₁ (L (unitVector, 0)) = 0 := by
      refine hzero _ ℓ₁ (by simpa only [hu, hz] using hr (halfLineMk 1) (halfLineMk 0)) ?_
      filter_upwards [(hsymm.fst_nhds.eventually h1).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with y h3 hy
      have h4 : (extChartAt quarterPlane x).symm y =
          (((extChartAt quarterPlane x).symm y).1, p) := by
        refine Prod.ext rfl ?_
        show (extChartAt (𝓡∂ 1) p).symm y.2 = p
        rw [(hseg hy).2 rfl, hp0]
      show (C ((extChartAt quarterPlane x).symm y)).1.1 0 = 0
      rw [h4, h3, hz]
      rfl
    refine Prod.ext ?_ ?_ <;> ext i <;> rw [Subsingleton.elim i 0]
    · exact h
    · simp
  have hL2 : L (0, unitVector) = ((L (0, unitVector)).1 0 • unitVector, 0) := by
    have h : ℓ₂ (L (0, unitVector)) = 0 := by
      refine hzero _ ℓ₂ (by simpa only [hu, hz] using hr (halfLineMk 0) (halfLineMk 1)) ?_
      filter_upwards [(hsymm.snd_nhds.eventually h2).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with y h3 hy
      have h4 : (extChartAt quarterPlane x).symm y =
          (halfLineMk 0, ((extChartAt quarterPlane x).symm y).2) := by
        refine Prod.ext ?_ rfl
        show (extChartAt (𝓡∂ 1) (halfLineMk 0)).symm y.1 = halfLineMk 0
        rw [(hseg hy).1 rfl, ht0]
      show extChartAt (𝓡∂ 1) (C x).2 (C ((extChartAt quarterPlane x).symm y)).2 0 = 0
      rw [h4, h3, hq0]
      rfl
    refine Prod.ext ?_ ?_ <;> ext i <;> rw [Subsingleton.elim i 0]
    · simp
    · exact h
  obtain ⟨A, hA, hAo⟩ := ho
  refine eq_line_iff_of_map_prod_eq A
    (axis _ ℓ₂ (by simpa only [hu, hz] using hr (halfLineMk 1) (halfLineMk 0))
      (.of_forall fun y => (hpos y).2))
    (axis _ ℓ₁ (by simpa only [hu, hz] using hr (halfLineMk 0) (halfLineMk 1))
      (.of_forall fun y => (hpos y).1)) ((hA _).trans hL1) ((hA _).trans hL2)
    ((Manifold.Orientation.reindex_finCongr_self _ _).symm.trans (hAo.trans ?_))
  exact congrArg (fun z : EuclideanHalfSpace 1 × Q => (show _root_.Orientation ℝ
    (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) (Fin (finrank ℝ
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))) from
        (BordismB.halfLine.prod oQ).toFun z)) h0

/-- **Collars which meet at a corner.**  If the bottom of each of two orientation-preserving collars
is at the side of the other one, then the one curve starts at the corner and the other one ends. -/
theorem toFun_eq_line_iff_of_collars {W : Type*} [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 1)) W]
    [IsManifold quarterPlane ∞ W] {o : Manifold.Orientation quarterPlane W}
    {c : EuclideanHalfSpace 1 × Q → W} {g : EuclideanHalfSpace 1 × P → W}
    (hc : IsLocalDiffeomorph quarterPlane quarterPlane ∞ c) (hci : Injective c)
    (hg : IsLocalDiffeomorph quarterPlane quarterPlane ∞ g)
    (hco : (BordismB.halfLine.prod oQ).Preserves o c)
    (hgo : (BordismB.halfLine.prod oP).Preserves o g) (hp : (𝓡∂ 1).IsBoundaryPoint p)
    (hq : (𝓡∂ 1).IsBoundaryPoint q) (h0 : g (halfLineMk 0, p) = c (halfLineMk 0, q))
    (h1 : ∀ᶠ t in 𝓝 (halfLineMk 0), ∃ y, g (t, p) = c (halfLineMk 0, y))
    (h2 : ∀ᶠ y in 𝓝 p, ∃ t, g (halfLineMk 0, y) = c (t, q)) :
    oP.toFun p = Manifold.Orientation.line ↔ oQ.toFun q ≠ Manifold.Orientation.line := by
  let Φ := (hc (halfLineMk 0, q)).localInverse
  have hsrc : g (halfLineMk 0, p) ∈ Φ.source :=
    h0 ▸ (hc (halfLineMk 0, q)).localInverse_mem_source
  have hΦ : ∀ w ∈ Φ.source, c (Φ w) = w := fun w hw =>
    (hc (halfLineMk 0, q)).localInverse_right_inv hw
  have hev : ∀ᶠ x in 𝓝 (halfLineMk 0, p), g x ∈ Φ.source :=
    hg.contMDiff.continuous.continuousAt.preimage_mem_nhds (Φ.open_source.mem_nhds hsrc)
  have hd : MDifferentiableAt quarterPlane quarterPlane (Φ ∘ g) (halfLineMk 0, p) :=
    (Φ.mdifferentiableAt (by simp) hsrc).comp _ ((hg _).mdifferentiableAt (by simp))
  refine toFun_eq_line_iff_of_swap (C := Φ ∘ g) hp hq hd (hci ((hΦ _ hsrc).trans h0)) ?_ ?_ ?_
  · filter_upwards [h1, (Continuous.prodMk_left p).continuousAt.eventually hev] with t ⟨y, hy⟩ ht
    exact congrArg Prod.fst (hci ((hΦ _ ht).trans hy))
  · filter_upwards [h2, (Continuous.prodMk_right (halfLineMk 0)).continuousAt.eventually hev]
      with y ⟨t, ht⟩ hy
    exact congrArg Prod.snd (hci ((hΦ _ hy).trans ht))
  · refine Manifold.Orientation.PreservesAt.of_comp_left (g := c) (hco _) ?_
      (hc.mdifferentiable (by simp) _) hd
    exact (hgo _).congr_of_eventuallyEq (hev.mono fun x hx => (hΦ _ hx).symm)

end Checks
