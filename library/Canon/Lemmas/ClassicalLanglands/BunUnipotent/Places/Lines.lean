/-
A line bundle trivialised on two affine charts of a curve: its complex and its degree.
-/
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Places.AffineOpen
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Places.Euler
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Order

/-!
# Lines on two affine charts of a curve

For a module with frames `e₀`, `e₁` on affine opens `U₀`, `U₁` covering a smooth projective
connected curve and `e₁ = t • e₀` on the intersection, the map `(a, b) ↦ a - t b` has
finite-dimensional kernel and cokernel, and the dimension of the cokernel minus that of the kernel
is `g - 1` minus the degree of the module.

## Main results

* `ClassicalLanglands.CurveBridge.sectionDegree_frame_eq`,
  `ClassicalLanglands.CurveBridge.finrank_lineDifference_frames`.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace AlgebraicSet CurveField BunUnipotent Module

noncomputable section

namespace ClassicalLanglands.CurveBridge

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- The sections over an open subset as an algebra over the constants. -/
def chartAlg (U : X.Opens) : CommAlgCat.{u} k :=
  letI := (constants f U).toAlgebra
  CommAlgCat.of k Γ(X, U)

/-- Restriction as a map of algebras. -/
def chartAlgRes {U V : X.Opens} (h : V ≤ U) : chartAlg f U ⟶ chartAlg f V :=
  letI := (constants f U).toAlgebra
  letI := (constants f V).toAlgebra
  CommAlgCat.ofHom
    { (X.presheaf.map (homOfLE h).op).hom with commutes' := map_constants f h }

variable [IsAlgClosed k] [AlgebraicGeometry.IsIntegral X] [IsSmoothProjectiveCurve f]

/-- The places on an intersection. -/
theorem placesOn_inf (U V : X.Opens) :
    letI := functionFieldAlgebra f
    placesOn f (U ⊓ V) = placesOn f U ∩ placesOn f V := by
  let _ := functionFieldAlgebra f
  ext x
  refine ⟨fun ⟨y, hy, h⟩ ↦ ⟨⟨y, hy.1, h⟩, y, hy.2, h⟩, ?_⟩
  rintro ⟨⟨y, hy, rfl⟩, y', hy', he⟩
  exact ⟨y, ⟨hy, toPlace_injective f he ▸ hy'⟩, rfl⟩

/-- A point of the place set of an open lies in it. -/
theorem mem_placesOn_iff {U : X.Opens} (y : closedPoints X) :
    letI := functionFieldAlgebra f
    toPlace f y ∈ placesOn f U ↔ (y : X) ∈ U :=
  ⟨fun ⟨_, hy, h⟩ ↦ toPlace_injective f h ▸ hy, fun h ↦ ⟨y, h, rfl⟩⟩

/-- Two opens covering the curve carry all places. -/
theorem placesOn_union {U V : X.Opens} (hcov : U ⊔ V = ⊤) :
    letI := functionFieldAlgebra f
    placesOn f U ∪ placesOn f V = Set.univ := by
  let _ := functionFieldAlgebra f
  refine Set.eq_univ_of_forall fun x ↦ ?_
  obtain ⟨y, rfl⟩ := toPlace_surjective f x
  rcases (show (y : X) ∈ U ⊔ V from hcov ▸ trivial) with h | h
  · exact Or.inl ⟨y, h, rfl⟩
  · exact Or.inr ⟨y, h, rfl⟩

variable [IsLocallyNoetherian X] (L : X.Modules) {U₀ U₁ : X.Opens} [Nonempty U₀] [Nonempty U₁]
  [Nonempty ↑(U₀ ⊓ U₁)] (h₀ : IsAffineOpen U₀) {e₀ : Γ(L, U₀)} {e₁ : Γ(L, U₁)}
  {t : Γ(X, U₀ ⊓ U₁)}

omit [AlgebraicGeometry.IsIntegral X] [IsLocallyNoetherian X] [Nonempty U₀] [Nonempty U₁]
  [Nonempty ↑(U₀ ⊓ U₁)] in
/-- The transition between two frames is a unit. -/
theorem isUnit_transition (he₀ : L.IsTrivializingSection e₀) (he₁ : L.IsTrivializingSection e₁)
    (ht : L.presheaf.map (homOfLE inf_le_right).op e₁ =
      t • L.presheaf.map (homOfLE inf_le_left).op e₀) : IsUnit t := by
  obtain ⟨c, hc⟩ := (he₁ (U₀ ⊓ U₁) inf_le_right).2 (L.presheaf.map (homOfLE inf_le_left).op e₀)
  refine IsUnit.of_mul_eq_one c ((he₀ (U₀ ⊓ U₁) inf_le_left).1 ?_)
  simp only at hc ⊢
  rw [mul_comm, mul_smul, ← ht, hc, one_smul]

omit [Nonempty U₁] in
/-- **The degree of a module with frames on two charts.** -/
theorem sectionDegree_frame_eq (hcov : U₀ ⊔ U₁ = ⊤) (he₀ : L.IsTrivializingSection e₀) (he₁ : L.IsTrivializingSection e₁)
    (ht : L.presheaf.map (homOfLE inf_le_right).op e₁ =
      t • L.presheaf.map (homOfLE inf_le_left).op e₀) :
    letI := functionFieldAlgebra f
    L.sectionDegree f e₀ =
      degree (glueDivisor (isAffineSet_placesOn f h₀) (X.germToFunctionField (U₀ ⊓ U₁) t)) := by
  classical
  let _ := functionFieldAlgebra f
  obtain ⟨u, hu⟩ := isUnit_transition L he₀ he₁ ht
  have hord : ∀ P : Place k X.functionField, L.orderAt e₀ ((placeEquiv f).symm P : X) =
      glueDivisor (isAffineSet_placesOn f h₀) (X.germToFunctionField (U₀ ⊓ U₁) t) P := by
    intro P
    obtain ⟨y, rfl⟩ := (placeEquiv f).surjective P
    rw [Equiv.symm_apply_apply]
    refine Scheme.Modules.orderAt_eq _ ?_
    by_cases hy : (y : X) ∈ U₀
    · refine ⟨U₀, e₀, hy, he₀, U₀, le_rfl, le_rfl, ‹_›, 1, one_ne_zero, ?_, ?_⟩
      · rw [one_smul]
      · rw [Scheme.ord_of_isUnit isUnit_one hy]
        exact (glueDivisor_of_mem (isAffineSet_placesOn f h₀) _
          ((mem_placesOn_iff f y).2 hy)).symm
    · have hy₁ : (y : X) ∈ U₁ :=
        ((show (y : X) ∈ U₀ ⊔ U₁ from hcov ▸ trivial).resolve_left hy)
      refine ⟨U₁, e₁, hy₁, he₁, U₀ ⊓ U₁, inf_le_left, inf_le_right, ‹_›, (↑u⁻¹ : Γ(X, U₀ ⊓ U₁)),
        Units.ne_zero _, ?_, ?_⟩
      · rw [ht, ← hu, smul_smul, Units.inv_mul, one_smul]
      · refine Eq.trans ?_ (glueDivisor_of_notMem (isAffineSet_placesOn f h₀) _
          (fun h ↦ hy ((mem_placesOn_iff f y).1 h))).symm
        rw [map_units_inv, ord_toPlace f y, CurveField.ord_inv, hu]
  rw [sectionDegree_eq_finsum_place, finsum_congr hord, degree, Finsupp.sum]
  exact finsum_eq_sum_of_support_subset _ fun P hP ↦ Finsupp.mem_support_iff.2 hP

include h₀ in
/-- **Riemann–Roch for a module with frames on two charts.** -/
theorem finrank_lineDifference_frames (h₁ : IsAffineOpen U₁) (h₀₁ : IsAffineOpen (U₀ ⊓ U₁))
    (hcov : U₀ ⊔ U₁ = ⊤) (he₀ : L.IsTrivializingSection e₀) (he₁ : L.IsTrivializingSection e₁)
    (ht : L.presheaf.map (homOfLE inf_le_right).op e₁ =
      t • L.presheaf.map (homOfLE inf_le_left).op e₀) :
    let D := lineDifference (R₀ := chartAlg f U₀) (R₁ := chartAlg f U₁)
      (R := chartAlg f (U₀ ⊓ U₁)) (chartAlgRes f inf_le_left) (chartAlgRes f inf_le_right) t
    FiniteDimensional k (LinearMap.ker D) ∧
      FiniteDimensional k (chartAlg f (U₀ ⊓ U₁) ⧸ LinearMap.range D) ∧
      (finrank k (chartAlg f (U₀ ⊓ U₁) ⧸ LinearMap.range D) : ℤ) -
          finrank k (LinearMap.ker D) =
        (letI := functionFieldAlgebra f; (genus k X.functionField : ℤ)) - 1 -
          L.sectionDegree f e₀ := by
  let _ := functionFieldAlgebra f
  intro D
  have := isCurveField f
  let A₀ := placesOn f U₀
  let A₁ := placesOn f U₁
  let s₀ : chartAlg f U₀ ≃ₐ[k] regularOn A₀ := sectionsEquivRegularOn f h₀
  let s₁ : chartAlg f U₁ ≃ₐ[k] regularOn A₁ := sectionsEquivRegularOn f h₁
  let s₀₁ : chartAlg f (U₀ ⊓ U₁) ≃ₐ[k] regularOn (placesOn f (U₀ ⊓ U₁)) :=
    sectionsEquivRegularOn f h₀₁
  let s : chartAlg f (U₀ ⊓ U₁) ≃ₐ[k] regularOn (A₀ ∩ A₁) :=
    s₀₁.trans (Subalgebra.equivOfEq _ _ (congrArg regularOn (placesOn_inf f U₀ U₁)))
  have hu := isUnit_transition L he₀ he₁ ht
  have hts : ∀ x ∈ A₀ ∩ A₁, ((s t : regularOn (A₀ ∩ A₁)) : X.functionField)⁻¹ ∈ x.ring := by
    intro x hx
    obtain ⟨u, rfl⟩ := hu
    change (X.germToFunctionField (U₀ ⊓ U₁) (u : Γ(X, U₀ ⊓ U₁)))⁻¹ ∈ _
    rw [← map_units_inv]
    exact (s (↑u⁻¹ : Γ(X, U₀ ⊓ U₁))).2 x hx
  have ht0 : ((s t : regularOn (A₀ ∩ A₁)) : X.functionField) ≠ 0 :=
    (map_ne_zero_iff _ (X.germToFunctionField_injective _)).2 hu.ne_zero
  obtain ⟨hk, hq, he⟩ := finrank_glueDifference (t := s t) (isAffineSet_placesOn f h₀)
    (isAffineSet_placesOn f h₁) (placesOn_union f hcov) hts ht0
  let e := s₀.toLinearEquiv.prodCongr s₁.toLinearEquiv
  have hD : ∀ p, s (D p) = glueDifference A₀ A₁ (s t) (e p) := by
    intro p
    refine Subtype.ext ?_
    rw [coe_glueDifference]
    change X.germToFunctionField (U₀ ⊓ U₁)
      (X.presheaf.map (homOfLE (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).op p.1 +
        -(t * X.presheaf.map (homOfLE (inf_le_right : U₀ ⊓ U₁ ≤ U₁)).op p.2)) =
      X.germToFunctionField U₀ p.1 -
        X.germToFunctionField (U₀ ⊓ U₁) t * X.germToFunctionField U₁ p.2
    rw [map_add, map_neg, map_mul, sub_eq_add_neg]
    exact congrArg₂ (fun a b ↦ a + -(_ * b))
      (Scheme.Modules.germToFunctionField_map (inf_le_left : U₀ ⊓ U₁ ≤ U₀) p.1)
      (Scheme.Modules.germToFunctionField_map (inf_le_right : U₀ ⊓ U₁ ≤ U₁) p.2)
  have hker : (LinearMap.ker D).map e.toLinearMap =
      LinearMap.ker (glueDifference A₀ A₁ (s t)) := by
    ext q
    obtain ⟨p, rfl⟩ := e.surjective q
    rw [LinearMap.mem_ker, Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply,
      LinearMap.mem_ker, ← hD]
    exact (map_eq_zero_iff _ s.injective).symm
  have hrange : (LinearMap.range D).map s.toLinearEquiv.toLinearMap =
      LinearMap.range (glueDifference A₀ A₁ (s t)) := by
    ext q
    constructor
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
      exact ⟨e p, (hD p).symm⟩
    · rintro ⟨p, rfl⟩
      obtain ⟨p, rfl⟩ := e.surjective p
      exact ⟨_, ⟨p, rfl⟩, hD p⟩
  let eK := (e.submoduleMap (LinearMap.ker D)).trans (LinearEquiv.ofEq _ _ hker)
  let eQ := Submodule.Quotient.equiv _ _ s.toLinearEquiv hrange
  refine ⟨Module.Finite.equiv eK.symm, Module.Finite.equiv eQ.symm, ?_⟩
  rw [eQ.finrank_eq, eK.finrank_eq, he, sectionDegree_frame_eq f L h₀ hcov he₀ he₁ ht]
  rfl

end ClassicalLanglands.CurveBridge
