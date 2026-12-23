/-
Tests for oriented world sheets.
-/
import Canon.DefectTQFT.FRS.BoundaryFields.Sanity
import Canon.DefectTQFT.FRS.WorldSheet
import Canon.DefectTQFT.FRS.Witnesses.Disc
import Canon.Lemmas.DefectTQFT.FRS.SurfacePairs
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.HandleData.SheetMaps
import Canon.Lemmas.Supplements.DefectTQFT.MatrixBulkField
import Canon.TensorCat.FRS.InductionBimodule.Sanity
import Mathlib.Algebra.Category.FGModuleCat.Basic

/-!
# Tests for oriented world sheets

On the disc with the orientation of the plane the positive vectors of the boundary point
clockwise; a vector pointing into the disc is not positive.  At a boundary point there is a
positive vector, positivity does not depend on the chart, reversal of the orientation exchanges
positive and negative, and a non-zero tangent of the boundary or its opposite is positive.  A world sheet has
on both sides of each boundary insertion segments with the modules of that insertion, so a
single insertion on a connected boundary has twice the same module, and two insertions on the
circle can change it.  A boundary insertion of the trivial colour is a morphism of its two modules.
-/

noncomputable section

namespace DefectTQFT.FRS.WorldSheetSanity

open CategoryTheory MonoidalCategory MonObj Module Manifold DiscWitness
open scoped ContDiff Manifold Topology RealInnerProductSpace

universe w v u

section Orientation

/-- On the disc the standard basis is a positive pair and the exchanged pair is not. -/
theorem isPositivePair_disc_centre :
    let p : Disc := ClosedBall.mk 0 (by simp)
    IsPositivePair (ClosedBall.orientation 2) p (discVector p (EuclideanSpace.single 0 1))
        (discVector p (EuclideanSpace.single 1 1)) ∧
      ¬ IsPositivePair (ClosedBall.orientation 2) p (discVector p (EuclideanSpace.single 1 1))
        (discVector p (EuclideanSpace.single 0 1)) := by
  simp only [DiscWitness.isPositivePair_iff, planeVector_discVector]
  simp [area]

/-- At the right end of the disc the downward vector is positive for the boundary. -/
theorem isBoundaryPositive_disc_down :
    IsBoundaryPositive (ClosedBall.orientation 2) (diameterEnd true)
      (discVector _ (-EuclideanSpace.single 1 1)) := by
  rw [DiscWitness.isBoundaryPositive_iff (norm_diameterEnd true), planeVector_discVector]
  simp [area, val_diameterEnd, EuclideanSpace.inner_single_left]

/-- The upward vector, counterclockwise, is not positive. -/
theorem not_isBoundaryPositive_disc_up :
    ¬ IsBoundaryPositive (ClosedBall.orientation 2) (diameterEnd true)
      (discVector _ (EuclideanSpace.single 1 1)) := by
  rw [DiscWitness.isBoundaryPositive_iff (norm_diameterEnd true), planeVector_discVector]
  simp [area, val_diameterEnd, EuclideanSpace.inner_single_left]

/-- A vector that points downwards and into the disc is not positive. -/
theorem not_isBoundaryPositive_disc_inward :
    ¬ IsBoundaryPositive (ClosedBall.orientation 2) (diameterEnd true)
      (discVector _ (-EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1)) := by
  rw [DiscWitness.isBoundaryPositive_iff (norm_diameterEnd true), planeVector_discVector]
  simp [area, val_diameterEnd, EuclideanSpace.inner_single_left, inner_sub_left]

/-- On the upper half of the line `x₀ = 0` of the half-plane, positively oriented, the vector
`(0, 1)` is positive. -/
theorem isBoundaryPositive_halfPlane :
    IsBoundaryPositive (Manifold.Orientation.ofModel (𝓡∂ 2)
        ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).orientation)
      ((𝓡∂ 2).symm 0)
      (show EuclideanSpace ℝ (Fin 2) from EuclideanSpace.single 1 1) := by
  refine ⟨by simp [tangentCoord], fun n hn => ?_⟩
  have h := (exists_basis_iff_det (o := Manifold.Orientation.ofModel (𝓡∂ 2)
        ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).orientation)
    (chartBasis ((𝓡∂ 2).symm 0)) rfl n
    (show EuclideanSpace ℝ (Fin 2) from EuclideanSpace.single 1 1)).2
  refine h ?_
  refine lt_of_lt_of_eq ?_ (chartBasis_det n _).symm
  simpa [area, tangentCoord] using hn

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) 1 X]

omit [IsManifold (𝓡∂ 2) 1 X] in
/-- At a boundary point the differential of a function `h ≥ 0` that vanishes there is a multiple,
by a number `≥ 0`, of the coordinate of the chart which vanishes on the boundary. -/
theorem exists_mfderiv_eq_coord_zero {h : X → ℝ} {p : X} (hp : p ∈ (𝓡∂ 2).boundary X)
    {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ} (hh : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℝ) h p L)
    (h0 : ∀ x, 0 ≤ h x) (hp0 : h p = 0) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ v : TangentSpace (𝓡∂ 2) p, L (tangentCoord v) = c * tangentCoord v 0 := by
  set g := writtenInExtChartAt (𝓡∂ 2) 𝓘(ℝ, ℝ) p h with hg
  set a := extChartAt (𝓡∂ 2) p p with ha
  have hd : HasFDerivWithinAt g L (Set.range (𝓡∂ 2)) a := hh.2
  have hmin : IsLocalMinOn g (Set.range (𝓡∂ 2)) a :=
    Filter.Eventually.of_forall fun y => by
      simp only [hg, ha, writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
        id_eq, Function.comp_apply, extChartAt_to_inv, hp0]
      exact h0 _
  have ha0 : a 0 = 0 := by
    have h1 := (ModelWithCorners.isBoundaryPoint_iff).1 hp
    rw [frontier_range_modelWithCornersEuclideanHalfSpace] at h1
    exact h1.symm
  have hcone : ∀ v : EuclideanSpace ℝ (Fin 2), 0 ≤ v 0 → 0 ≤ L v := fun v hv => by
    refine hmin.hasFDerivWithinAt_nonneg hd (mem_posTangentConeAt_of_segment_subset ?_)
    rw [range_modelWithCornersEuclideanHalfSpace, segment_eq_image]
    rintro _ ⟨t, ht, rfl⟩
    show 0 ≤ ((1 - t) • a + t • (a + v)) 0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ha0]
    nlinarith [ht.1]
  have h1 : L (EuclideanSpace.single 1 1) = 0 :=
    le_antisymm (by simpa using hcone (-EuclideanSpace.single 1 1) (by simp))
      (hcone _ (by simp))
  refine ⟨L (EuclideanSpace.single 0 1), hcone _ (by simp), fun v => ?_⟩
  have e : tangentCoord v = (tangentCoord v 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (tangentCoord v 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext i
    fin_cases i <;> simp
  show L (tangentCoord v) = _
  conv_lhs => rw [e]
  simp [h1, mul_comm]

/-- **Without charts**: for a regular equation `h ≥ 0` of the boundary, a vector at a boundary
point is positive when `dh` vanishes on it and every vector with `dh > 0` followed by it is a
positive pair.  So at the boundary the notion is the boundary orientation by the inward
normal. -/
theorem isBoundaryPositive_iff_of_defining (o : Manifold.Orientation (𝓡∂ 2) X) {h : X → ℝ}
    {p : X} (hp : p ∈ (𝓡∂ 2).boundary X) {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ}
    (hh : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℝ) h p L) (h0 : ∀ x, 0 ≤ h x) (hp0 : h p = 0) (hne : L ≠ 0)
    (v : TangentSpace (𝓡∂ 2) p) :
    IsBoundaryPositive o p v ↔ L (tangentCoord v) = 0 ∧
      ∀ n : TangentSpace (𝓡∂ 2) p, 0 < L (tangentCoord n) → IsPositivePair o p n v := by
  obtain ⟨c, hc, hcv⟩ := exists_mfderiv_eq_coord_zero hp hh h0 hp0
  have hc0 : 0 < c := hc.lt_of_ne fun e => hne <| ContinuousLinearMap.ext fun w => by
    refine (hcv w).trans ?_
    rw [← e, zero_mul]
    rfl
  simp only [IsBoundaryPositive, hcv, mul_eq_zero, hc0.ne', false_or, mul_pos_iff_of_pos_left hc0]

/-- Reversing the orientation of the surface exchanges positive and negative vectors. -/
theorem isBoundaryPositive_neg_orientation_iff (o : Manifold.Orientation (𝓡∂ 2) X) {p : X}
    {v : TangentSpace (𝓡∂ 2) p} :
    IsBoundaryPositive (-o) p v ↔ IsBoundaryPositive o p (-v) := by
  obtain ⟨σ, -, hσ⟩ := exists_sign_isPositivePair o p
  refine and_congr (by simp [tangentCoord_neg]) (forall₂_congr fun n _ => ?_)
  rw [isPositivePair_neg_iff, hσ, hσ, tangentCoord_neg]
  simp [area]
  constructor <;> intro h <;> linarith

end Orientation

section Sheet

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A]

/-- Both modules of a boundary insertion label segments of the boundary. -/
theorem source_and_target_mem_range (X : WorldSheet k A) (b : X.Bdry) :
    X.bdrySource b ∈ Set.range X.segmentLabel ∧ X.bdryTarget b ∈ Set.range X.segmentLabel := by
  obtain ⟨v, hv⟩ := exists_isBoundaryPositive X.orientation (X.bdryPt b)
  obtain ⟨O, hO, hX⟩ := X.segmentLabel_near b v hv
  obtain ⟨σ, -, hσ⟩ := exists_sign_isBoundaryPositive X.orientation (X.bdryPt b)
  have hv1 : tangentCoord v 1 ≠ 0 := right_ne_zero_of_mul ((hσ v).1 hv).2.ne'
  obtain ⟨x, hx, hxO, hxF, h⟩ := exists_boundary_side (X.bdryPt_boundary b) hO
    (Set.finite_range X.bdryPt) hv1
  obtain ⟨y, hy, hyO, hyF, h'⟩ := exists_boundary_side (X.bdryPt_boundary b) hO
    (Set.finite_range X.bdryPt) (neg_ne_zero.2 hv1)
  exact ⟨⟨⟨x, hx, hxF⟩, (hX _ hxO).1 h⟩, ⟨⟨y, hy, hyF⟩, (hX _ hyO).2 (by
    rw [mul_neg] at h'
    linarith)⟩⟩

/-- At every boundary insertion some vector is positive for the boundary, and it is not zero. -/
theorem exists_isBoundaryPositive_ne_zero (X : WorldSheet k A) (b : X.Bdry) :
    ∃ v : TangentSpace (𝓡∂ 2) (X.bdryPt b),
      IsBoundaryPositive X.orientation (X.bdryPt b) v ∧ v ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_isBoundaryPositive X.orientation (X.bdryPt b)
  exact ⟨v, hv, IsPositivePair.right_ne_zero
    (hv.2 (show TangentSpace (𝓡∂ 2) (X.bdryPt b) from EuclideanSpace.single 0 (1 : ℝ))
      (by simp [tangentCoord]))⟩

/-- The disc with two boundary insertions changes between any two modules, the segment below
carrying the first one, and has a bulk insertion with any two objects. -/
theorem disc_labels (U V : C) (φ : bulkFields k A U V) (M N : Mod C A) (W W' : C)
    (ψ : boundaryFields k M N W) (ψ' : boundaryFields k N M W') :
    let X := disc U V φ M N W W' ψ ψ'
    X.bdrySource true = M ∧ X.bdryTarget true = N ∧ Fintype.card X.Bulk = 1 ∧
      ∀ x : ↥((𝓡∂ 2).boundary Disc \ Set.range diameterEnd),
        x.1.val = -EuclideanSpace.single 1 1 → X.segmentLabel x = M := by
  intro X
  refine ⟨rfl, rfl, rfl, fun x hx => ?_⟩
  change (if x.1.val 1 < 0 then M else N) = M
  rw [if_pos]
  simp [hx]

end Sheet

/-- The vector space with basis `Fin n`, as a module of the trivial algebra. -/
def trivialModule (n : ℕ) :
    Mod (FGModuleCat ℚ) (𝟙_ (FGModuleCat ℚ)) where
  X := FGModuleCat.of ℚ (Fin n → ℚ)
  mod := inferInstance

/-- Two different modules of the trivial algebra meet on one world sheet. -/
theorem exists_change_of_boundary_condition :
    ∃ (X : WorldSheet ℚ (𝟙_ (FGModuleCat ℚ))) (b : X.Bdry), X.bdrySource b ≠ X.bdryTarget b := by
  refine ⟨disc (𝟙_ _) (𝟙_ _) 0 (trivialModule 1) (trivialModule 2) (𝟙_ _) (𝟙_ _) 0 0, true,
    fun h => ?_⟩
  have h1 : Module.finrank ℚ (Fin 1 → ℚ) = Module.finrank ℚ (Fin 2 → ℚ) :=
    congrArg (fun M : Mod (FGModuleCat ℚ) (𝟙_ (FGModuleCat ℚ)) => Module.finrank ℚ M.X.obj) h
  simp at h1

/-- The germ of every boundary insertion is positive or negative for the boundary. -/
theorem bdryVec_positive_or_negative (X : WorldSheet ℚ (𝟙_ (FGModuleCat ℚ))) (b : X.Bdry) :
    IsBoundaryPositive X.orientation (X.bdryPt b) (X.bdryVec b) ∨
      IsBoundaryPositive X.orientation (X.bdryPt b) (-X.bdryVec b) := by
  rw [isBoundaryPositive_neg_iff (X.bdryVec_ne_zero b) (X.bdryVec_tangent b)]
  exact em _

/-- Bulk and boundary insertions are at different points. -/
theorem bulkPt_ne_bdryPt (X : WorldSheet ℚ (𝟙_ (FGModuleCat ℚ))) (b : X.Bulk) (c : X.Bdry) :
    X.bulkPt b ≠ X.bdryPt c := fun h => by
  have hi : (𝓡∂ 2).IsInteriorPoint (X.bdryPt c) := h ▸ X.bulkPt_interior b
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint] at hi
  exact hi (X.bdryPt_boundary c)

/-- The insertions have pairwise disjoint neighbourhoods, so that the surface can be cut around
each of them. -/
theorem exists_disjoint_nhds (X : WorldSheet ℚ (𝟙_ (FGModuleCat ℚ))) :
    ∃ U : X.Bulk ⊕ X.Bdry → Set X.carrier,
      (∀ i, U i ∈ 𝓝 (Sum.elim X.bulkPt X.bdryPt i)) ∧ ∀ i j, i ≠ j → Disjoint (U i) (U j) := by
  have hinj : Function.Injective (Sum.elim X.bulkPt X.bdryPt) :=
    X.bulkPt_injective.sumElim X.bdryPt_injective (bulkPt_ne_bdryPt X)
  obtain ⟨U, hU, hd⟩ := (Set.finite_range (Sum.elim X.bulkPt X.bdryPt)).t2_separation
  exact ⟨fun i => U _, fun i => (hU _).2.mem_nhds (hU _).1,
    fun i j hij => hd ⟨i, rfl⟩ ⟨j, rfl⟩ (hinj.ne hij)⟩

/-- The arc germ of a bulk insertion is the first vector of a positive basis. -/
theorem exists_isPositivePair_bulkVec (X : WorldSheet ℚ (𝟙_ (FGModuleCat ℚ))) (b : X.Bulk) :
    ∃ v, IsPositivePair X.orientation (X.bulkPt b) (X.bulkVec b) v := by
  obtain ⟨u, -, h⟩ := exists_isPositivePair X.orientation (X.bulkPt b) (X.bulkVec_ne_zero b)
  exact ⟨-u, h⟩

/-- Non-example. The half-plane is the surface of no world sheet, though it has an orientation and
a connected boundary. -/
theorem isEmpty_homeomorph_halfPlane (X : WorldSheet ℚ (𝟙_ (FGModuleCat ℚ))) :
    IsEmpty (X.carrier ≃ₜ EuclideanHalfSpace 2) := by
  refine ⟨fun e => ?_⟩
  have : CompactSpace (EuclideanHalfSpace 2) := e.compactSpace
  have hc : Continuous fun x : EuclideanHalfSpace 2 => ‖x.1‖ := continuous_subtype_val.norm
  obtain ⟨r, hr⟩ := (isCompact_range hc).bddAbove
  have h := hr ⟨⟨EuclideanSpace.single 0 (|r| + 1), by simp; positivity⟩, rfl⟩
  simp only [PiLp.norm_single, Real.norm_eq_abs] at h
  linarith [le_abs_self (|r| + 1), le_abs_self r]

/-- If the boundary stays connected without its one insertion, that insertion does not change the
module. -/
theorem source_eq_target_of_isPreconnected (X : WorldSheet ℚ (𝟙_ (FGModuleCat ℚ))) (b : X.Bdry)
    (h : IsPreconnected ((𝓡∂ 2).boundary X.carrier \ Set.range X.bdryPt)) :
    X.bdrySource b = X.bdryTarget b := by
  have : PreconnectedSpace ↥((𝓡∂ 2).boundary X.carrier \ Set.range X.bdryPt) :=
    isPreconnected_iff_preconnectedSpace.1 h
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := source_and_target_mem_range X b
  rw [← hx, ← hy]
  exact X.isLocallyConstant_segmentLabel.apply_eq_of_preconnectedSpace x y

/-- A bulk field commutes with the left action, crossing `U`. -/
theorem bulkField_actLeft (X : WorldSheet ℚ (𝟙_ (FGModuleCat ℚ))) (b : X.Bulk) :
    X.bulkField b ∈ bulkFields ℚ (𝟙_ (FGModuleCat ℚ)) (X.bulkLeft b) (X.bulkRight b) :=
  X.bulkField_mem b

open scoped MonObj ModObj in
/-- A boundary insertion of the trivial colour is a morphism of the two boundary conditions. -/
theorem exists_hom_of_bdryColour_iso {A : FGModuleCat ℚ} [MonObj A] (X : WorldSheet ℚ A)
    (b : X.Bdry) (e : 𝟙_ (FGModuleCat ℚ) ≅ X.bdryColour b) :
    ∃ f : X.bdrySource b ⟶ X.bdryTarget b,
      ((X.bdrySource b).X ◁ e.hom) ≫ X.bdryField b = (ρ_ (X.bdrySource b).X).hom ≫ f.hom := by
  have h : ((X.bdrySource b).X ◁ e.hom) ≫ X.bdryField b ∈
      boundaryFields ℚ (X.bdrySource b) (X.bdryTarget b) (𝟙_ _) := by
    have hb : (A ◁ X.bdryField b) ≫ (γ[A, (X.bdryTarget b).X] : A ⊗ _ ⟶ _) = _ := X.bdryField_mem b
    change (A ◁ (((X.bdrySource b).X ◁ e.hom) ≫ X.bdryField b)) ≫ _ = _
    rw [whiskerLeft_comp, Category.assoc, hb, associator_inv_naturality_right_assoc,
      whisker_exchange_assoc]
  rw [← Iso.hom_inv_id_assoc (ρ_ (X.bdrySource b).X) (_ ≫ _)] at h
  exact ⟨Mod.Hom.mk' _ ((BoundaryFieldsSanity.mem_boundaryFields_unit _ _ _).1 h).smul_hom,
    (Iso.hom_inv_id_assoc _ _).symm⟩

/-- Leaving an insertion along the boundary in the positive direction one is on the segment of
the module `M`. -/
theorem segmentLabel_along_path (X : WorldSheet ℚ (𝟙_ (FGModuleCat ℚ))) (b : X.Bdry)
    (c : ℝ → X.carrier) (v : EuclideanSpace ℝ (Fin 2)) (h0 : c 0 = X.bdryPt b)
    (hv : IsBoundaryPositive X.orientation (c 0) v)
    (hc : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 2) c 0 (ContinuousLinearMap.toSpanSingleton ℝ v)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ h : c t ∈ (𝓡∂ 2).boundary X.carrier \ Set.range X.bdryPt,
      X.segmentLabel ⟨c t, h⟩ = X.bdrySource b := by
  rw [h0] at hv
  obtain ⟨O, hO, hX⟩ := X.segmentLabel_near b v hv
  obtain ⟨σ, -, hσ⟩ := exists_sign_isBoundaryPositive X.orientation (X.bdryPt b)
  have hv1 : v 1 ≠ 0 := right_ne_zero_of_mul ((hσ v).1 hv).2.ne'
  let g : ℝ → ℝ := fun t =>
    (extChartAt (𝓡∂ 2) (X.bdryPt b) (c t) 1 -
      extChartAt (𝓡∂ 2) (X.bdryPt b) (X.bdryPt b) 1) * v 1
  have hd : HasDerivAt g (v 1 * v 1) 0 := by
    have h1 := hc.2
    simp only [writtenInExtChartAt, h0, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, Function.comp_id, id_eq, modelWithCornersSelf_coe, Set.range_id] at h1
    have h2 := ((EuclideanSpace.proj (1 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp (0 : ℝ) h1.hasFDerivAt_of_univ).hasDerivAt
    have h3 : HasDerivAt (fun t => extChartAt (𝓡∂ 2) (X.bdryPt b) (c t) 1) (v 1) 0 := by
      exact h2.congr_deriv (by
        change (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
          ((1 : ℝ) • v) = v 1
        simp)
    exact (h3.sub_const _).mul_const _
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < g t := by
    have h := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
      (nhdsWithin_mono 0 (fun t (ht : (0 : ℝ) < t) => ht.ne'))
    filter_upwards [h.eventually (lt_mem_nhds (mul_self_pos.2 hv1)), self_mem_nhdsWithin]
      with t ht ht0
    have e : g 0 = 0 := by simp [g, h0]
    rw [slope_def_field, e, sub_zero, sub_zero] at ht
    exact (div_pos_iff_of_pos_right ht0).1 ht
  have hin : ∀ᶠ t in 𝓝[>] (0 : ℝ), c t ∈ O :=
    (hc.1.tendsto.eventually_mem (h0 ▸ hO)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hev, hin] with t ht htO h
  exact (hX ⟨c t, h⟩ htO).1 ht

/-- On the disc with two modules the segment entered by the clockwise path carries the first
one. -/
theorem disc_segmentLabel_circlePath :
    let X := disc (k := ℚ) (𝟙_ _) (𝟙_ _) 0 (trivialModule 1) (trivialModule 2) (𝟙_ _) (𝟙_ _) 0 0
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ h : circlePath t ∈ (𝓡∂ 2).boundary Disc \ Set.range diameterEnd,
      X.segmentLabel ⟨circlePath t, h⟩ = trivialModule 1 := by
  refine segmentLabel_along_path
    (disc (k := ℚ) (𝟙_ _) (𝟙_ _) 0 (trivialModule 1) (trivialModule 2) (𝟙_ _) (𝟙_ _) 0 0) true
    circlePath _ circlePath_zero ?_ hasMFDerivAt_circlePath
  refine (DiscWitness.isBoundaryPositive_iff ?_ _).2 ?_
  · rw [circlePath_zero]
    exact norm_diameterEnd true
  · rw [planeVector_discVector, circlePath_zero]
    simp [area, val_diameterEnd, EuclideanSpace.inner_single_left]

section Matrices

open TensorProduct Supplements.MatrixBulkField

attribute [local instance] matrixMonObj

/-- A bulk field is a morphism of bimodules.  So for the algebra of two by two matrices, in which
only the scalars commute with everything, every bulk field on a world sheet multiplies the matrices
by a number, whatever its two objects are. -/
theorem exists_smul_bulkField (X : WorldSheet ℚ matrixAlgebra) (b : X.Bulk)
    (u : X.bulkLeft b) (v : X.bulkRight b) : ∃ c : ℚ, ∀ a : Matrix (Fin 2) (Fin 2) ℚ,
      (X.bulkField b).hom.hom ((u ⊗ₜ[ℚ] a) ⊗ₜ[ℚ] v) = c • a :=
  exists_smul (X.bulkField_mem b) u v

end Matrices

section Klein

open KleinGroupAlgebra PointedFusion
open scoped PointedFusion.HMat PointedFusion.GMat MonObj ModObj

/-- Real example with an algebra that is not the unit object, in a category whose braiding is not
symmetric: the disc carries a non-zero bulk field of the Klein group algebra that joins two
different simple objects. -/
theorem exists_sheet_klein :
    ∃ (X : WorldSheet ℂ algebra) (b : X.Bulk),
      X.bulkLeft b = line (0, 1) ∧ X.bulkRight b = line (1, 0) ∧ X.bulkField b ≠ 0 ∧
        Fintype.card X.Bdry = 2 := by
  have h : 0 < Module.finrank ℂ (bulkFields ℂ algebra (line (0, 1)) (line (1, 0))) :=
    lt_of_lt_of_eq one_pos TensorCat.InductionBimoduleSanity.inductionMultiplicity_klein_false_true.symm
  have : Nontrivial (bulkFields ℂ algebra (line (0, 1)) (line (1, 0))) :=
    Module.nontrivial_of_finrank_pos h
  obtain ⟨φ, hφ⟩ := exists_ne (0 : bulkFields ℂ algebra (line (0, 1)) (line (1, 0)))
  exact ⟨disc (line (0, 1)) (line (1, 0)) φ (Mod.regular algebra) (Mod.regular algebra)
    (line (0, 0)) (line (0, 0)) 0 0, (), rfl, rfl, fun e => hφ (Subtype.ext e), rfl⟩

end Klein

end DefectTQFT.FRS.WorldSheetSanity

end
