import Canon.AlgebraicGeometry.Hamiltonian.Basic
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.CotangentExistence
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.SpecialLinearAdjoint
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.SlTwoLie
import Canon.Lemmas.Hamiltonian.Point
import Canon.Lemmas.Poisson.PlaneBracket
import Mathlib.Algebra.Category.CommHopfAlgCat

/-!
# Tests for Hamiltonian actions

The torus acting on the symplectic plane by `t ∙ (x, y) = (t x, t⁻¹ y)` with comoment `x y`, and
`SL₂` acting on `T*SL₂`, whose comoment map is equivariant for the adjoint action and not for its
inverse.  The trivial group, the torus and `SL₂` have the expected Lie algebras.  The groups are
Mathlib's commutative Hopf algebras of finite type.
-/

noncomputable section

namespace HamiltonianBasicSanity

open TensorProduct HopfAlgebra MvPolynomial HamiltonianWitness ComplexAlgebraicGroup

/-- The points of `𝔾_m` are the nonzero complex numbers. -/
theorem point_surjective (g : multiplicativeGroup.Point) :
    ∃ t : ℂˣ, g (character 1) = t ∧ point t = g := by
  have h : IsUnit (g (character 1)) := IsUnit.of_mul_eq_one _ (point_mul_neg g 1)
  refine ⟨h.unit, h.unit_spec.symm, algHom_ext fun n ↦ ?_⟩
  rw [point_character]
  have hpow : ∀ m : ℕ, g (character (m : ℤ)) = g (character 1) ^ m := fun m ↦ by
    induction m with
    | zero => simp [character_zero]
    | succ l hl => rw [Nat.cast_succ, ← character_mul, map_mul, hl, pow_succ]
  induction n using Int.negInduction with
  | nat m => rw [hpow, zpow_natCast, Units.val_pow_eq_pow_val, h.unit_spec]
  | neg ih m =>
    have hm := point_mul_neg g m
    rw [hpow] at hm
    rw [zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, h.unit_spec]
    exact inv_eq_of_mul_eq_one_right hm

/-- The complex algebraic groups are Mathlib's commutative Hopf algebras over `ℂ` of finite
type. -/
def equivCommHopfAlgCat :
    ComplexAlgebraicGroup ≃ {A : CommHopfAlgCat.{0} ℂ // Algebra.FiniteType ℂ A} where
  toFun G := ⟨.of ℂ G.functions, G.finiteType⟩
  invFun A := { functions := A.1, finiteType := A.2 }
  left_inv _ := rfl
  right_inv _ := rfl

/-- The coordinate ring of a complex algebraic group is finitely generated. -/
theorem finiteType (G : ComplexAlgebraicGroup) : Algebra.FiniteType ℂ G.functions :=
  inferInstance

/-- Two points multiply by multiplying their parameters. -/
theorem point_mul (s t : ℂˣ) :
    (WithConv.toConv (point s) * WithConv.toConv (point t)).ofConv = point (s * t) :=
  algHom_ext fun n ↦ by
    rw [AlgHom.convMul_apply, comul_character]
    simp [point_character, mul_zpow]

/-- The point `t` sends the coordinate `x` to `t⁻¹ x`, the pullback along `t⁻¹`. -/
theorem act_coordinate (t : ℂˣ) :
    planeAction.act (point t) (X 0) = ((t⁻¹ : ℂˣ) : ℂ) • (X 0 : PoissonPlane.Plane ℂ) :=
  (HamiltonianAction.act_apply planeAction (point t) (X 0)).trans
    ((formAction_point _ _).trans (by simp [planeAct, point_character]))

/-- The comoment of the generator is `x y`. -/
theorem comoment_generator :
    planeAction.comoment (tangent 1) = (X 0 * X 1 : PoissonPlane.Plane ℂ) := by
  change planeComoment (tangent 1) = _
  rw [planeComoment_apply, toForm_tangent, one_smul]

/-- The opposite comoment map does not generate the action: no Hamiltonian action on the plane
with the same coaction has the negated comoment map. -/
theorem no_negated_comoment :
    ¬ ∃ a : HamiltonianAction planePoisson multiplicativeGroup,
      a.coaction = planeComodule ∧ a.comoment = -planeComoment := by
  rintro ⟨a, hc, hm⟩
  have h := a.bracket_comoment (tangent 1) (X 0)
  rw [hc, hm, LinearMap.neg_apply, map_neg, LinearMap.neg_apply, bracket_planeComoment,
    infinitesimal_X_zero, toForm_tangent] at h
  have h' := congrArg (MvPolynomial.eval fun _ : Fin 2 ↦ (1 : ℂ)) h
  norm_num at h'

/-- A trivial action with a comoment map whose brackets do not vanish is not Hamiltonian. -/
theorem no_trivial_action_nonzero_comoment :
    ¬ ∃ a : HamiltonianAction planePoisson multiplicativeGroup,
      a.coaction = RightComodule.trivialAlgebra ℂ _ _ ∧ a.comoment = planeComoment := by
  rintro ⟨a, hc, hm⟩
  have h := a.bracket_comoment (tangent 1) (X 0)
  rw [hc, hm, bracket_planeComoment, infinitesimal_X_zero, toForm_tangent,
    formAction_trivialAlgebra, PointDerivation.toForm_one] at h
  have h' := congrArg (MvPolynomial.eval fun _ : Fin 2 ↦ (1 : ℂ)) h
  norm_num at h'

/-- Non-example: a Hamiltonian action preserves the bracket `{x, y} = 1`, so no point reflects the
plane in an axis. For the group of order two only this excludes the reflection, as its Lie algebra
is zero. -/
theorem no_reflection {G : ComplexAlgebraicGroup} (a : HamiltonianAction planePoisson G)
    (g : G.Point) : ¬ (a.act g (X 0) = X 0 ∧ a.act g (X 1) = -X 1) := by
  rintro ⟨h0, h1⟩
  have h := a.act_bracket g (X 0) (X 1)
  rw [← a.act_apply, ← a.act_apply, ← a.act_apply, h0, h1, map_neg,
    PoissonPlane.planeBracket_X_X, map_one] at h
  have h' := congrArg (MvPolynomial.eval fun _ : Fin 2 ↦ (1 : ℂ)) h
  norm_num at h'

/-- A coaction of a group that preserves products preserves one. -/
theorem coact_one_of_coact_mul {G : ComplexAlgebraicGroup} {A : Type} [CommRing A] [Algebra ℂ A]
    (a : RightComodule ℂ G.functions A)
    (h : ∀ x y, a.coact (x * y) = a.coact x * a.coact y) : a.coact 1 = 1 := by
  let F : A ⊗[ℂ] G.functions →ₗ[ℂ] A ⊗[ℂ] G.functions :=
    LinearMap.mul' ℂ (A ⊗[ℂ] G.functions) ∘ₗ
      TensorProduct.map a.coact ((Algebra.TensorProduct.includeRight :
        G.functions →ₐ[ℂ] A ⊗[ℂ] G.functions).toLinearMap ∘ₗ antipode ℂ)
  have hF : ∀ t, a.coact 1 * F t = F t := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [F, ← mul_assoc, ← h]
    | add x y hx hy => rw [map_add, mul_add, hx, hy]
  have hG : ∀ t, F t = (LinearMap.mul' ℂ G.functions ∘ₗ (antipode ℂ).lTensor G.functions).lTensor A
      (TensorProduct.assoc ℂ A G.functions G.functions
        (a.coact.rTensor G.functions t)) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, hx, hy, map_add, map_add, map_add]
    | tmul x y =>
      rw [LinearMap.rTensor_tmul]
      simp only [F, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply]
      induction a.coact x using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => rw [add_mul, hu, hv, add_tmul, map_add, map_add]
      | tmul u v => simp
  have h1 : F (a.coact 1) = 1 := by
    have h2 := LinearMap.congr_fun a.coassoc 1
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h2
    rw [hG, h2, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
    have h3 : (LinearMap.mul' ℂ G.functions ∘ₗ (antipode ℂ).lTensor G.functions) ∘ₗ
        Coalgebra.comul = Algebra.linearMap ℂ G.functions ∘ₗ Coalgebra.counit := by
      rw [LinearMap.comp_assoc]; exact mul_antipode_lTensor_comul
    rw [h3, LinearMap.lTensor_comp, LinearMap.comp_apply]
    have h4 := LinearMap.congr_fun a.coact_counit 1
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply] at h4
    rw [← (TensorProduct.rid ℂ A).symm_apply_apply
      ((Coalgebra.counit (R := ℂ) (A := G.functions)).lTensor A (a.coact 1)), h4]
    simp [Algebra.TensorProduct.one_def]
  rw [← h1, ← hF, h1, mul_one]

/-- Non-example: points act by automorphisms of the algebra, so on the line with the zero bracket
none exchanges the functions `x` and `x ^ 2`. -/
theorem no_exchange {G : ComplexAlgebraicGroup}
    (a : HamiltonianAction (PoissonPlane.zeroBracket ℂ (Polynomial ℂ)) G) (g : G.Point) :
    ¬ (a.coaction.formAction g.toLinearMap Polynomial.X = Polynomial.X ^ 2 ∧
      a.coaction.formAction g.toLinearMap (Polynomial.X ^ 2) = Polynomial.X) := by
  rintro ⟨h, h'⟩
  rw [← a.act_apply] at h h'
  rw [map_pow, h, ← pow_mul] at h'
  simpa using congrArg Polynomial.natDegree h'

/-- Non-example: a comoment map is equivariant for the points of all components of the group.  So on
the line with the zero bracket it takes the value `x` at no vector that is fixed by a point that
reflects the line. -/
theorem no_odd_comoment {G : ComplexAlgebraicGroup}
    (a : HamiltonianAction (PoissonPlane.zeroBracket ℂ (Polynomial ℂ)) G) (g : G.Point)
    (ξ : G.LieAlg) (h : PointDerivation.adjoint g ξ = ξ) (hξ : a.comoment ξ = Polynomial.X) :
    a.act g Polynomial.X ≠ -Polynomial.X := fun h1 ↦ by
  rw [← hξ, a.act_apply, a.comoment_adjoint, h, hξ] at h1
  have h2 := congrArg (Polynomial.eval 1) h1
  norm_num at h2

/-- The infinitesimal action of a Hamiltonian action kills one. -/
theorem bracket_comoment_one {A : Type} [CommRing A] [Algebra ℂ A] {P : PoissonAlgebra ℂ A}
    {G : ComplexAlgebraicGroup} (a : HamiltonianAction P G) (ξ : G.LieAlg) :
    a.coaction.formAction (PointDerivation.toForm ℂ G.functions ξ) 1 = 0 := by
  rw [← a.bracket_comoment]
  exact (HamiltonianAction.bracket_one P _).2

/-- The infinitesimal action is an action of the Lie algebra. -/
theorem infinitesimal_lie {A : Type} [CommRing A] [Algebra ℂ A] {P : PoissonAlgebra ℂ A}
    {G : ComplexAlgebraicGroup} (a : HamiltonianAction P G) (ξ η : G.LieAlg) (x : A) :
    a.coaction.formAction (PointDerivation.toForm ℂ G.functions ⁅ξ, η⁆) x =
      a.coaction.formAction (PointDerivation.toForm ℂ G.functions ξ)
          (a.coaction.formAction (PointDerivation.toForm ℂ G.functions η) x) -
        a.coaction.formAction (PointDerivation.toForm ℂ G.functions η)
          (a.coaction.formAction (PointDerivation.toForm ℂ G.functions ξ) x) := by
  simp only [← a.bracket_comoment, a.comoment_lie]
  rw [eq_sub_iff_add_eq]
  exact (P.jacobi _ _ _).symm

/-- A Hamiltonian action on the symplectic plane by a torus scaling `x` by `t⁻¹` on functions has
`{φ ξ, x} = -x` at the standard generator. -/
theorem comoment_sign :
    ∀ (a : HamiltonianAction (PoissonPlane.planeBracket (1 : PoissonPlane.Plane ℂ))
        ({ functions := AddMonoidAlgebra ℂ ℤ } : ComplexAlgebraicGroup)),
      a.coaction.coact (X 0) = X 0 ⊗ₜ AddMonoidAlgebra.single (-1 : ℤ) (1 : ℂ) →
      ∀ ξ : PointDerivation ℂ (AddMonoidAlgebra ℂ ℤ),
        PointDerivation.toForm ℂ _ ξ (AddMonoidAlgebra.single (1 : ℤ) (1 : ℂ)) = 1 →
        (PoissonPlane.planeBracket (1 : PoissonPlane.Plane ℂ)).bracket (a.comoment ξ) (X 0) =
          -X 0 := by
  intro a ha ξ hξ
  rw [a.bracket_comoment, RightComodule.formAction_apply, ha, LinearMap.lTensor_tmul,
    TensorProduct.rid_tmul]
  have h : PointDerivation.toForm ℂ _ ξ (AddMonoidAlgebra.single (-1 : ℤ) (1 : ℂ)) = -1 :=
    (toForm_character ξ (-1)).trans (by
      change ((-1 : ℤ) : ℂ) * PointDerivation.toForm ℂ _ ξ (character 1) = -1
      rw [show PointDerivation.toForm ℂ _ ξ (character 1) = 1 from hξ]
      norm_num)
  exact (congrArg (· • (X 0 : PoissonPlane.Plane ℂ)) h).trans (neg_one_smul ℂ _)

/-- Linear functions on the fibres of `T*G` are faithful. -/
theorem fibreFunction_injective (G : ComplexAlgebraicGroup) :
    Function.Injective fun ξ : G.LieAlg ↦ ComplexAlgebraicGroup.fibreFunction ξ := by
  intro ξ η h
  have h1 := congrArg (ComplexAlgebraicGroup.restrictFibre
    (Bialgebra.counitAlgHom ℂ G.functions)) h
  simp [ComplexAlgebraicGroup.restrictFibre] at h1
  refine (Module.forall_dual_apply_eq_zero_iff ℂ (ξ - η)).1 (fun φ ↦ ?_) |> sub_eq_zero.1
  rw [map_sub, sub_eq_zero]
  simpa using congrArg (SymmetricAlgebra.lift φ) h1

/-- The right copy of `SL₂` acting on `T*SL₂`: a Hamiltonian action of a group that is not
commutative, with comoment map `η ↦ -η` linear along the fibres. -/
theorem exists_rightAction_specialLinearTwo :
    ∃ (P : PoissonAlgebra ℂ (ComplexAlgebraicGroup.mk
        (SpecialLinearFunctions ℂ 2)).CotangentFunctions)
      (a : HamiltonianAction P (ComplexAlgebraicGroup.mk (SpecialLinearFunctions ℂ 2))),
      Function.Injective a.comoment := by
  have : Algebra.Smooth ℂ (ComplexAlgebraicGroup.mk (SpecialLinearFunctions ℂ 2)).functions :=
    SpecialLinearFunctions.smooth
  obtain ⟨P, hbb, hfb, hff⟩ := exists_cotangentPoisson
    (ComplexAlgebraicGroup.mk (SpecialLinearFunctions ℂ 2))
  obtain ⟨a, -, -, hμ⟩ := exists_rightAction hbb hfb hff
  exact ⟨P, a, fun ξ η h ↦ fibreFunction_injective _ (neg_injective ((hμ ξ).symm.trans
    (h.trans (hμ η))))⟩

/-- An injective comoment map on a Hamiltonian algebra of a group that is not commutative. -/
theorem exists_injective_comoment :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ A) (P : PoissonAlgebra ℂ A)
      (a : HamiltonianAction P (ComplexAlgebraicGroup.mk (SpecialLinearFunctions ℂ 2))),
      Function.Injective a.comoment :=
  ⟨_, inferInstance, inferInstance, exists_rightAction_specialLinearTwo⟩

/-- On `T*SL₂` a point moves the comoment map by its adjoint action and not by that of the
inverse point. -/
theorem exists_act_comoment_ne :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ A) (P : PoissonAlgebra ℂ A)
      (a : HamiltonianAction P (ComplexAlgebraicGroup.mk (SpecialLinearFunctions ℂ 2)))
      (g : SpecialLinearFunctions ℂ 2 →ₐ[ℂ] ℂ)
      (ξ : PointDerivation ℂ (SpecialLinearFunctions ℂ 2)),
      a.act g (a.comoment ξ) = a.comoment (PointDerivation.adjoint g ξ) ∧
        a.act g (a.comoment ξ) ≠ a.comoment (PointDerivation.adjoint (pointInv g) ξ) := by
  obtain ⟨A, i, j, P, a, ha⟩ := exists_injective_comoment
  obtain ⟨g, -, -, η, -, hη⟩ := SpecialLinearFunctions.exists_adjoint_noncommuting
  have he : a.act g (a.comoment η) = a.comoment (PointDerivation.adjoint g η) :=
    (a.act_apply g _).trans (a.comoment_adjoint g η)
  exact ⟨A, i, j, P, a, g, η, he, fun h ↦ hη (ha (he.symm.trans h))⟩

/-- The trivial group has one point and no tangent vector. -/
theorem trivialGroup_point :
    Subsingleton trivialGroup.Point ∧ ∀ ξ : trivialGroup.LieAlg, ξ = 0 :=
  ⟨⟨fun f g ↦ algHom_trivialGroup f g⟩, eq_zero_of_trivialGroup⟩

/-- The Lie algebra of `𝔾_m` is the line of the values at the identity character. -/
theorem finrank_multiplicativeGroup : Module.finrank ℂ multiplicativeGroup.LieAlg = 1 := by
  let e : multiplicativeGroup.LieAlg →ₗ[ℂ] ℂ :=
    (LinearMap.applyₗ (character 1)) ∘ₗ PointDerivation.toForm ℂ _
  have he : Function.Bijective e :=
    ⟨fun ξ η h ↦ tangent_ext h, fun c ↦ ⟨tangent c, toForm_tangent c⟩⟩
  rw [(LinearEquiv.ofBijective e he).finrank_eq, Module.finrank_self]

/-- The Lie algebra of `SL₂` has dimension three. -/
theorem finrank_specialLinearTwo : Module.finrank ℂ (specialLinear 2).LieAlg = 3 := by
  rw [SlTwo.coordinates.finrank_eq, Module.finrank_fin_fun]

/-- A free abelian group of infinite rank is not finitely generated. -/
theorem not_fg_finsupp : ¬ AddMonoid.FG (ℕ →₀ ℤ) := by
  rintro ⟨⟨S, hS⟩⟩
  let N := (S.sup fun f ↦ f.support.sup id) + 1
  have hle : AddSubmonoid.closure (S : Set (ℕ →₀ ℤ)) ≤
      AddMonoidHom.mker (Finsupp.applyAddHom (M := ℤ) N) := by
    refine AddSubmonoid.closure_le.2 fun f hf ↦ ?_
    refine Finsupp.notMem_support_iff.1 fun hN ↦ ?_
    have h1 : N ≤ f.support.sup id := Finset.le_sup (f := id) hN
    have h2 : f.support.sup id ≤ S.sup fun f ↦ f.support.sup id :=
      Finset.le_sup (f := fun f : ℕ →₀ ℤ ↦ f.support.sup id) hf
    omega
  rw [hS] at hle
  have h : (Finsupp.single N (1 : ℤ)) N = 0 := hle (AddSubmonoid.mem_top (Finsupp.single N 1))
  simp at h

/-- An infinite product of tori is no algebraic group. -/
theorem no_infiniteTorus :
    ¬ ∃ G : ComplexAlgebraicGroup,
      Nonempty (G.functions ≃ₐ[ℂ] AddMonoidAlgebra ℂ (ℕ →₀ ℤ)) := by
  rintro ⟨G, ⟨e⟩⟩
  exact not_fg_finsupp
    (AddMonoidAlgebra.finiteType_iff_fg.1 (G.finiteType.equiv e))

end HamiltonianBasicSanity

end
