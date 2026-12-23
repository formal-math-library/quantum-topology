import Canon.Lemmas.ComplementaryLemmas.ProjectiveScheme.Conic
import Mathlib.AlgebraicGeometry.AffineSpace

/-!
# Two projective lines that meet in one point

The conic `x y = 0` in the projective plane over a field is connected and proper.  Without the point
of intersection it is the disjoint union of two affine lines, which are open and dense.

## Main statements

* `ComplementaryLemmas.ProjectiveScheme.exists_two_lines`.
-/

open AlgebraicGeometry CategoryTheory MvPolynomial

noncomputable section

universe u

namespace ComplementaryLemmas.ProjectiveScheme

attribute [local instance] MvPolynomial.gradedAlgebra

section Chart

variable {σ : Type} {R : Type u} [CommRing R] (I : HomogeneousIdeal (homogeneousSubmodule σ R))

/-- The part of the scheme where a coordinate does not vanish, as an open subset. -/
abbrev coordOpen (i : σ) : (scheme I).Opens :=
  Proj.basicOpen (quotientGrading I) (Ideal.Quotient.mk I.toIdeal (X i))

theorem opensRange_chart (j : σ) : (chart I j).opensRange = coordOpen I j :=
  (Scheme.Hom.opensRange_comp_of_isIso _ _).trans (Proj.opensRange_awayι _ _ _ _)

/-- A point of a chart lies in another chart if and only if the coordinate does not vanish there. -/
theorem chart_mem_coordOpen_iff (j i : σ) (y : Spec (.of (ChartRing I j))) :
    chart I j y ∈ coordOpen I i ↔ coord I j i ∉ y.asIdeal := by
  have h := Proj.awayι_preimage_basicOpen (quotientGrading I) (mk_X_mem I j) one_pos (mk_X_mem I i)
    one_pos
  have h1 : awayChartEquiv I j (HomogeneousLocalization.Away.isLocalizationElem (mk_X_mem I j)
      (mk_X_mem I i)) = coord I j i := by
    refine (awayToQuotient_mk _ _ _ _ _).trans ?_
    rw [pow_one]
    rfl
  rw [← h1]
  exact (SetLike.ext_iff.1 h (Spec.map (awayChartEquiv I j).toCommRingCatIso.hom y))

end Chart

section Lines

variable {k : Type u} [Field k]

/-- The coordinates of the two affine lines through `(0 : 0 : 1)` on the conic `x y = 0`. -/
def linePoint (i : Fin 2) : Fin 3 → MvPolynomial (ULift.{u} (Fin 1)) k :=
  ![![X ⟨0⟩, 0, 1], ![0, X ⟨0⟩, 1]] i

/-- The functions on the chart `z ≠ 0` of the conic `x y = 0` restricted to one of the lines. -/
def restrictLine (i : Fin 2) :
    ChartRing (conicIdeal (0 : k)) 2 →ₐ[k] MvPolynomial (ULift.{u} (Fin 1)) k :=
  chartLift (linePoint i) (conicIdeal_le_ker 0 (by match i with | 0 | 1 => simp [linePoint]))
    (by match i with | 0 | 1 => rfl)

theorem restrictLine_coord (i : Fin 2) (l : Fin 3) :
    restrictLine i (coord (conicIdeal (0 : k)) 2 l) = linePoint i l :=
  chartLift_coord _ _ _ l

/-- The affine lines through `(0 : 0 : 1)` on the conic `x y = 0`. -/
def line (k : Type u) [Field k] (i : Fin 2) :
    Spec (.of (MvPolynomial (ULift.{u} (Fin 1)) k)) ⟶ scheme (conicIdeal (0 : k)) :=
  Spec.map (CommRingCat.ofHom (restrictLine i).toRingHom) ≫ chart _ 2

theorem line_mem_coordOpen_iff (i : Fin 2) (y : Spec (.of (MvPolynomial (ULift.{u} (Fin 1)) k))) :
    line k i y ∈ coordOpen _ i.castSucc ↔ X ⟨0⟩ ∉ y.asIdeal := by
  rw [line, Scheme.Hom.comp_apply, chart_mem_coordOpen_iff]
  refine not_congr ?_
  change restrictLine i (coord _ 2 i.castSucc) ∈ y.asIdeal ↔ _
  rw [restrictLine_coord]
  match i with
  | 0 | 1 => rfl

/-- The lines lie in the closure of the parts of the conic away from `(0 : 0 : 1)`. -/
theorem range_line_subset (i : Fin 2) :
    Set.range (line k i) ⊆ closure (coordOpen (conicIdeal (0 : k)) i.castSucc) := by
  have hne : Dense (SetLike.coe (line k i ⁻¹ᵁ coordOpen _ i.castSucc)) :=
    (line k i ⁻¹ᵁ coordOpen _ i.castSucc).2.dense ⟨(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum _),
      (line_mem_coordOpen_iff i _).2 (by simp)⟩
  rw [← Set.image_univ, ← hne.closure_eq]
  refine (image_closure_subset_closure_image (line k i).continuous).trans (closure_mono ?_)
  rintro _ ⟨y, hy, rfl⟩
  exact hy

/-- The lines meet. -/
theorem exists_mem_range_line : ∃ x, ∀ i, x ∈ Set.range (line k i) := by
  let a : MvPolynomial (ULift.{u} (Fin 1)) k →ₐ[k] k := aeval 0
  have h (i : Fin 2) : Spec.map (CommRingCat.ofHom a.toRingHom) ≫ line k i =
      Spec.map (CommRingCat.ofHom a.toRingHom) ≫ line k 0 := by
    rw [line, line, ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    congr 2
    refine CommRingCat.hom_ext (congrArg AlgHom.toRingHom (?_ :
      a.comp (restrictLine i) = a.comp (restrictLine 0)))
    refine chart_algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, restrictLine_coord, restrictLine_coord]
    match i, l with
    | 0, _ => rfl
    | 1, 0 | 1, 1 | 1, 2 => simp [linePoint, a]
  let y : Spec (.of k) := Classical.arbitrary _
  exact ⟨line k 0 (Spec.map (CommRingCat.ofHom a.toRingHom) y), fun i =>
    ⟨Spec.map (CommRingCat.ofHom a.toRingHom) y, congrArg (fun f => f y) (h i)⟩⟩

/-- The closures of the parts of the conic away from `(0 : 0 : 1)` cover the conic. -/
theorem exists_mem_closure (x : scheme (conicIdeal (0 : k))) :
    ∃ i : Fin 2, x ∈ closure (coordOpen (conicIdeal (0 : k)) i.castSucc : Set _) := by
  obtain ⟨j, y, rfl⟩ := exists_chart _ x
  match j with
  | 0 => exact ⟨0, subset_closure (opensRange_chart (conicIdeal (0 : k)) 0 ▸ ⟨y, rfl⟩)⟩
  | 1 => exact ⟨1, subset_closure (opensRange_chart (conicIdeal (0 : k)) 1 ▸ ⟨y, rfl⟩)⟩
  | 2 =>
    let q : Ideal (ChartRing (conicIdeal (0 : k)) 2) := y.asIdeal
    have : q.IsPrime := y.isPrime
    let ψ := Ideal.Quotient.mkₐ k q
    have h01 : ψ (coord _ 2 0) * ψ (coord _ 2 1) = 0 := by
      rw [← map_mul, coord_mul_coord, map_zero, zero_mul, map_zero]
    obtain ⟨i, hi⟩ : ∃ i : Fin 2, ∀ l, aeval (R := k) (fun _ => ψ (coord _ 2 i.castSucc))
        (linePoint i l) = ψ (coord _ 2 l) := by
      rcases mul_eq_zero.1 h01 with h | h
      · refine ⟨1, fun l => ?_⟩
        match l with
        | 0 => simpa [linePoint] using h.symm
        | 1 => simp [linePoint]
        | 2 => simp [linePoint, coord_self]
      · refine ⟨0, fun l => ?_⟩
        match l with
        | 0 => simp [linePoint]
        | 1 => simpa [linePoint] using h.symm
        | 2 => simp [linePoint, coord_self]
    let θ : MvPolynomial (ULift.{u} (Fin 1)) k →ₐ[k] _ :=
      aeval (R := k) (fun _ => ψ (coord _ 2 i.castSucc))
    have hψ : θ.comp (restrictLine i) = ψ := chart_algHom_ext fun l => by
      rw [AlgHom.comp_apply, restrictLine_coord, hi]
    let z : Spec (.of (MvPolynomial (ULift.{u} (Fin 1)) k)) :=
      ⟨RingHom.ker θ, RingHom.ker_isPrime θ⟩
    refine ⟨i, range_line_subset i ⟨z, congrArg (chart (conicIdeal (0 : k)) 2) ?_⟩⟩
    refine PrimeSpectrum.ext (Ideal.ext fun b => ?_)
    change θ (restrictLine i b) = 0 ↔ _
    rw [← AlgHom.comp_apply, hψ]
    exact Ideal.Quotient.eq_zero_iff_mem

/-- The coordinates of the two affine lines away from `(0 : 0 : 1)`. -/
def openPoint (i : Fin 2) : Fin 3 → MvPolynomial (ULift.{u} (Fin 1)) k :=
  ![![1, 0, X ⟨0⟩], ![0, 1, X ⟨0⟩]] i

/-- The functions on the parts of the conic away from `(0 : 0 : 1)` are polynomials. -/
def openEquiv (i : Fin 2) :
    ChartRing (conicIdeal (0 : k)) i.castSucc ≃ₐ[k] MvPolynomial (ULift.{u} (Fin 1)) k :=
  have hP : openPoint i 0 * openPoint i 1 = algebraMap k (MvPolynomial (ULift.{u} (Fin 1)) k) 0 *
      openPoint i 2 ^ 2 := by match i with | 0 | 1 => simp [openPoint]
  .ofAlgHom (chartLift (openPoint i) (conicIdeal_le_ker 0 hP) (by match i with | 0 | 1 => rfl))
    (aeval fun _ => coord _ i.castSucc 2) (MvPolynomial.algHom_ext fun l => by
      rw [AlgHom.comp_apply, aeval_X, chartLift_coord]
      match i with
      | 0 | 1 => exact congrArg X (Subsingleton.elim _ _))
    (chart_algHom_ext fun l => by
      have h01 := coord_mul_coord (0 : k) i.castSucc
      rw [map_zero, zero_mul] at h01
      rw [AlgHom.comp_apply, chartLift_coord]
      match i, l with
      | 0, 0 | 1, 1 => simp [openPoint, coord_self]
      | 0, 2 | 1, 2 => simp [openPoint]
      | 0, 1 | 1, 0 => simpa [openPoint, coord_self] using h01.symm)

/-- The parts of the conic away from `(0 : 0 : 1)` are affine lines. -/
theorem exists_affineLine (i : Fin 2) :
    ∃ j : 𝔸(ULift.{u} (Fin 1); Spec (.of k)) ⟶ scheme (conicIdeal (0 : k)), IsOpenImmersion j ∧
      j ≫ hom (conicIdeal (0 : k)) = 𝔸(ULift.{u} (Fin 1); Spec (.of k)) ↘ Spec (.of k) ∧
      Set.range j = coordOpen (conicIdeal (0 : k)) i.castSucc := by
  let e := (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of k)) ≪≫
    Scheme.Spec.mapIso (openEquiv (k := k) i).toRingEquiv.toCommRingCatIso.op
  refine ⟨e.hom ≫ chart _ i.castSucc, inferInstance, ?_, ?_⟩
  · rw [Category.assoc, chart_hom, ← Iso.eq_inv_comp, Iso.trans_inv, Category.assoc,
      AffineSpace.SpecIso_inv_over]
    refine Eq.trans (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun r => ?_)))
      (Spec.map_comp _ _)
    exact ((openEquiv (k := k) i).symm.commutes r).symm
  · rw [← opensRange_chart, ← Scheme.Hom.opensRange_comp_of_isIso e.hom]
    rfl

/-- **Two projective lines that meet in one point.** There are a connected proper scheme over `k`
and two disjoint open subschemes of it that are affine lines and together are dense. -/
theorem exists_two_lines (k : Type u) [Field k] : ∃ (N : Scheme.{u}) (n : N ⟶ Spec (.of k))
    (j₁ j₂ : 𝔸(ULift.{u} (Fin 1); Spec (.of k)) ⟶ N), IsProper n ∧ ConnectedSpace N ∧
      IsOpenImmersion j₁ ∧ IsOpenImmersion j₂ ∧
      j₁ ≫ n = 𝔸(ULift.{u} (Fin 1); Spec (.of k)) ↘ Spec (.of k) ∧
      j₂ ≫ n = 𝔸(ULift.{u} (Fin 1); Spec (.of k)) ↘ Spec (.of k) ∧
      Disjoint (Set.range j₁) (Set.range j₂) ∧ Dense (Set.range j₁ ∪ Set.range j₂) := by
  choose j hj hjn hr using exists_affineLine (k := k)
  refine ⟨_, hom (conicIdeal (0 : k)), j 0, j 1, inferInstance, ?_, hj 0, hj 1, hjn 0, hjn 1, ?_,
    ?_⟩
  · obtain ⟨x, hx⟩ := exists_mem_range_line (k := k)
    have h (i : Fin 2) : _root_.IsConnected (closure (Set.range (j i))) := by
      rw [← Set.image_univ]
      exact (isConnected_univ.image _ (j i).continuous.continuousOn).closure
    have hu : closure (Set.range (j 0)) ∪ closure (Set.range (j 1)) = Set.univ :=
      Set.eq_univ_of_forall fun y => by
        obtain ⟨i, hi⟩ := exists_mem_closure y
        rw [← hr i] at hi
        match i with
        | 0 => exact .inl hi
        | 1 => exact .inr hi
    exact connectedSpace_iff_univ.2 (hu ▸ (h 0).union ⟨x, hr 0 ▸ range_line_subset 0 (hx 0),
      hr 1 ▸ range_line_subset 1 (hx 1)⟩ (h 1))
  · have h : Ideal.Quotient.mk (conicIdeal (0 : k)).toIdeal (X 0) *
        Ideal.Quotient.mk _ (X 1) = 0 := by
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (by simp)
    have h' := Proj.basicOpen_mul (quotientGrading (conicIdeal (0 : k))) (Ideal.Quotient.mk _ (X 0))
      (Ideal.Quotient.mk _ (X 1))
    rw [h, Proj.basicOpen_zero] at h'
    rw [hr, hr, Set.disjoint_iff_inter_eq_empty]
    exact congrArg SetLike.coe h'.symm
  · intro y
    obtain ⟨i, hi⟩ := exists_mem_closure y
    rw [← hr i] at hi
    match i with
    | 0 => exact closure_mono Set.subset_union_left hi
    | 1 => exact closure_mono Set.subset_union_right hi

end Lines

end ComplementaryLemmas.ProjectiveScheme
