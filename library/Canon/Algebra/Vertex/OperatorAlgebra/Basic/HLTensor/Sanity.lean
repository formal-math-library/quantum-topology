import Canon.Algebra.Vertex.OperatorAlgebra.Basic.HLTensor
import Canon.Algebra.Vertex.OperatorAlgebra.Basic.Sanity
import Canon.Lemmas.ComplementaryLemmas.VertexAssociativity.Action
import Canon.Lemmas.ComplementaryLemmas.VertexAssociativity.Uniqueness

noncomputable section

namespace VertexOperatorAlgebra

open CategoryTheory MonoidalCategory VertexOperator

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Huang–Lepowsky's tensor structure gives condition (3) of `StandingConditions`
(`StandingConditions.rigidBraided`): a rigid braided monoidal structure whose tensor objects are
fusion products.
Catalogue: qt-def-standing-niceness-conditions-on-a-vertex-operator-algebra. -/
theorem hlTensor_rigidBraided {A : VertexOperatorAlgebra V} (S : HLTensorStructure A) :
    ∃ mon : MonoidalCategory A.ModuleCat, letI := mon;
      Nonempty (BraidedCategory A.ModuleCat) ∧ Nonempty (RigidCategory A.ModuleCat) ∧
        ∀ M N : A.ModuleCat, ∃ 𝒴 : IntertwiningOperator M N (M ⊗ N), IsFusionProduct 𝒴 :=
  letI := S.mon
  ⟨S.mon, ⟨S.braided⟩, ⟨S.rigid⟩, fun M N => ⟨S.fusion M N, S.isFusion M N⟩⟩

/-- The standing conditions with (3) read through Huang–Lepowsky's tensor structure imply the
standing conditions.
Catalogue: qt-def-standing-niceness-conditions-on-a-vertex-operator-algebra. -/
theorem StandingConditionsHL.toStandingConditions {A : VertexOperatorAlgebra V}
    (hA : A.StandingConditionsHL) : A.StandingConditions where
  conformalDimension := hA.conformalDimension
  isRational := hA.isRational
  finite_intertwiningOperator := hA.finite_intertwiningOperator
  isIrreducible := hA.isIrreducible
  rigidBraided := hlTensor_rigidBraided hA.hlTensor.some

/-- The unit object of Huang–Lepowsky's tensor structure is `V`: a linear isomorphism
`V ≃ 𝟙` intertwining the fields (an API projection of `unitEquiv`).
Catalogue: qt-def-standing-niceness-conditions-on-a-vertex-operator-algebra. -/
theorem hlTensor_unit_isomorphic {A : VertexOperatorAlgebra V} (S : HLTensorStructure A) :
    letI := S.mon
    ∃ e : V ≃ₗ[ℂ] (𝟙_ A.ModuleCat).carrier, IsHom A.Y (𝟙_ A.ModuleCat).Y e.toLinearMap :=
  ⟨S.unitEquiv, S.unit_isHom⟩

/-- Where the conformal vector is zero (so `L₋₁ = 0`), the braiding of Huang–Lepowsky's tensor
structure is `β(x_(h) y) = e^{-πi(h+1)} y_(h) x` on the fusion operators: the braiding is fixed by
the fusion operators, not free. Degenerate, conditional; no inhabitant shown.
Catalogue: qt-def-standing-niceness-conditions-on-a-vertex-operator-algebra. -/
theorem hlTensor_braiding_mode_of_conformalVector_eq_zero {A : VertexOperatorAlgebra V}
    (S : HLTensorStructure A) (hω : A.conformalVector = 0) (M N : A.ModuleCat) (h : ℂ)
    (x : M.carrier) (y : N.carrier) :
    letI := S.mon
    letI := S.braided
    (β_ M N).hom.1 ((S.fusion M N).mode h x y) =
      Complex.exp (-(Real.pi * Complex.I * (h + 1))) • (S.fusion N M).mode h y x := by
  let _ := S.mon
  let _ := S.braided
  have hL : ((N ⊗ M).Y A.conformalVector).stressCoeff (-1) = 0 := by
    rw [hω, map_zero]
    simp only [VertexOperator.stressCoeff, Pi.zero_apply, map_zero]
  have hk : ∀ k : ℕ, k ≠ 0 →
      (((k.factorial : ℂ))⁻¹ * Complex.exp (-(Real.pi * Complex.I * (h + k + 1)))) •
        ((((N ⊗ M).Y A.conformalVector).stressCoeff (-1)) ^ k)
          ((S.fusion N M).mode (h + k) y x) = 0 := fun k hk => by
    rw [hL, zero_pow hk, LinearMap.zero_apply, smul_zero]
  rw [S.braiding_mode, finsum_eq_single _ 0 hk]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, Nat.cast_zero,
    add_zero, Module.End.one_apply]

end VertexOperatorAlgebra

namespace ComplementaryLemmas.HLTensor

open CategoryTheory MonoidalCategory VertexOperator VertexOperatorAlgebra

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- If the conformal vector is zero, so that `L₋₁ = 0`, then an intertwining operator has no other
mode than `-1`. -/
theorem mode_eq_zero_of_conformalVector {A : VertexOperatorAlgebra V}
    (hω : A.conformalVector = 0) {M₁ M₂ M₃ : A.ModuleCat} (I : IntertwiningOperator M₁ M₂ M₃)
    {h : ℂ} (hh : h ≠ -1) : I.mode h = 0 := by
  ext x : 1
  have h1 := I.mode_translation (h + 1) x
  rw [hω, map_zero] at h1
  simp only [VertexOperator.stressCoeff, Pi.zero_apply, LinearMap.zero_apply, map_zero,
    add_sub_cancel_right] at h1
  rcases smul_eq_zero.1 h1.symm with h0 | h0
  · exact absurd (by linear_combination -h0) hh
  · exact h0

/-- If the conformal vector is zero, then the law of the associativity isomorphism has no powers
left in it: `f` maps `(x y) z` to `x (y z)`, where the products are the modes `-1`. -/
theorem isAssociativityMap_iff_of_conformalVector {A : VertexOperatorAlgebra V}
    (hω : A.conformalVector = 0) {M₁ M₂ M₃ M₁₂ M₂₃ P Q : A.ModuleCat}
    {𝒴₁ : IntertwiningOperator M₁ M₂₃ Q} {𝒴₂ : IntertwiningOperator M₂ M₃ M₂₃}
    {𝒴₃ : IntertwiningOperator M₁ M₂ M₁₂} {𝒴₄ : IntertwiningOperator M₁₂ M₃ P}
    {f : P.carrier →ₗ[ℂ] Q.carrier} : IsAssociativityMap 𝒴₁ 𝒴₂ 𝒴₃ 𝒴₄ f ↔
      ∀ x y z, f (𝒴₄.mode (-1) (𝒴₃.mode (-1) x y) z) = 𝒴₁.mode (-1) x (𝒴₂.mode (-1) y z) := by
  have key (g : ℂ × ℂ → ℂ) (hg : ∀ p, p ≠ (-1, -1) → g p = 0) (r s : ℝ) :
      HasSum (fun p : ℂ × ℂ => g p * ((r : ℂ) ^ (-p.1 - 1) * (s : ℂ) ^ (-p.2 - 1)))
        (g (-1, -1)) := by
    have h := hasSum_single
      (f := fun p : ℂ × ℂ => g p * ((r : ℂ) ^ (-p.1 - 1) * (s : ℂ) ^ (-p.2 - 1)))
      (-1, -1) fun p hp => by rw [hg p hp, zero_mul]
    simpa using h
  have hmode {N₁ N₂ N₃ : A.ModuleCat} (I : IntertwiningOperator N₁ N₂ N₃) {h : ℂ}
      (hh : h ≠ -1) (x y) : I.mode h x y = 0 := by
    rw [mode_eq_zero_of_conformalVector hω I hh]
    rfl
  have h1 (x y z) (w : Q.carrier →ₗ[ℂ] ℂ) := key (fun p => w (𝒴₁.mode p.1 x (𝒴₂.mode p.2 y z)))
    fun p hp => by
      by_cases h : p.1 = -1
      · rw [hmode 𝒴₂ fun h' => hp (Prod.ext h h'), map_zero, map_zero]
      · rw [hmode 𝒴₁ h, map_zero]
  have h2 (x y z) (w : Q.carrier →ₗ[ℂ] ℂ) := key
    (fun p => w (f (𝒴₄.mode p.2 (𝒴₃.mode p.1 x y) z))) fun p hp => by
      by_cases h : p.1 = -1
      · rw [hmode 𝒴₄ fun h' => hp (Prod.ext h h'), map_zero, map_zero]
      · rw [hmode 𝒴₃ h, map_zero, LinearMap.zero_apply, map_zero, map_zero]
  constructor
  · intro H x y z
    rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
    intro w
    have hfin : {h : ℂ | ∃ v ∈ ((Q.Y A.conformalVector).stressCoeff 0).eigenspace h,
        w v ≠ 0}.Finite := by
      refine (Set.finite_singleton 0).subset ?_
      rintro h ⟨v, hv, hw⟩
      have hv' : (0 : Q.carrier) = h • v := by
        rw [← Module.End.mem_eigenspace_iff.1 hv, hω, map_zero]
        rfl
      by_contra h0
      rw [eq_comm, smul_eq_zero] at hv'
      exact hw (by rw [hv'.resolve_left h0, map_zero])
    obtain ⟨c, hc, hc'⟩ := H x y z w hfin 3 2 (by norm_num) (by norm_num)
    rw [map_sub, sub_eq_zero]
    exact ((h2 x y z w _ _).unique hc').trans ((h1 x y z w _ _).unique hc).symm
  · intro H x y z w _ r s _ _
    refine ⟨_, h1 x y z w r s, ?_⟩
    have := h2 x y z w (r - s) s
    rwa [H] at this

/-- The law distinguishes the identity from its double: for the numbers as a module over themselves,
`(x y) z = x (y z)`, and the double of the left side is another number. -/
theorem exists_isAssociativityMap_id_and_not_two_smul : ∃ (V : Type) (_ : AddCommGroup V)
    (_ : Module ℂ V) (A : VertexOperatorAlgebra V) (M : A.ModuleCat)
    (I : IntertwiningOperator M M M), IsAssociativityMap I I I I LinearMap.id ∧
      ¬ IsAssociativityMap I I I I ((2 : ℂ) • LinearMap.id) := by
  let I : IntertwiningOperator (scalarModule ℂ) (scalarModule ℂ) (scalarModule ℂ) :=
    ofCommAlgebra.intertwiner (LinearMap.mul ℂ ℂ) (fun a x y => mul_assoc a x y)
      fun a x y => mul_left_comm x a y
  have hI (x y : ℂ) : I.mode (-1) x y = x * y :=
    LinearMap.congr_fun₂ (ofCommAlgebra.intertwiner_mode_neg_one _ _ _) x y
  refine ⟨ℂ, _, _, ofCommAlgebra ℂ, scalarModule ℂ, I,
    (isAssociativityMap_iff_of_conformalVector rfl).2 fun x y z => ?_, fun h => ?_⟩
  · rw [LinearMap.id_apply]
    erw [hI, hI, hI, hI]
    exact mul_assoc x y z
  · have h1 := (isAssociativityMap_iff_of_conformalVector rfl).1 h (1 : ℂ) (1 : ℂ) (1 : ℂ)
    erw [hI, hI, hI, LinearMap.smul_apply] at h1
    norm_num at h1

/-- **The vertex operators of the algebra obey the law**:
`Y(Y(a, r - s) b, s) x = Y(a, r) Y(b, s) x` on every module. Here `U` is the algebra `A` as a module
over itself. -/
theorem exists_isAssociativityMap_id {A : VertexOperatorAlgebra V} {U : A.ModuleCat}
    (e : V ≃ₗ[ℂ] U.carrier) (he : IsHom A.Y U.Y e.toLinearMap) (M : A.ModuleCat) :
    ∃ (I : IntertwiningOperator U M M) (J : IntertwiningOperator U U U),
      (∀ (n : ℤ) (a : V) (x : M.carrier), I.mode n (e a) x = ncoeff (M.Y a) n x) ∧
      (∀ (n : ℤ) (a b : V), J.mode n (e a) (e b) = e (ncoeff (A.Y a) n b)) ∧
      IsAssociativityMap I I J I LinearMap.id := by
  refine ⟨VertexAssociativity.action he M, VertexAssociativity.action he U, fun n a x => ?_,
    fun n a b => ?_, VertexAssociativity.isAssociativityMap_action he M⟩
  · exact (VertexAssociativity.actionMode_intCast M n (e a) x).trans (by rw [e.symm_apply_apply])
  · refine (VertexAssociativity.actionMode_intCast U n (e a) (e b)).trans ?_
    rw [e.symm_apply_apply]
    exact (he a n b).symm

/-- **The intertwining operators determine the associativity isomorphism**: no other morphism
carries the iterates to the products. -/
theorem eq_associator {A : VertexOperatorAlgebra V} (S : HLTensorStructure A)
    (X Y Z : A.ModuleCat) : letI := S.mon
    ∀ f : (X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z), IsAssociativityMap (S.fusion X (Y ⊗ Z)) (S.fusion Y Z)
      (S.fusion X Y) (S.fusion (X ⊗ Y) Z) f.1 → f = (α_ X Y Z).hom :=
  letI := S.mon
  fun _ hf => Subtype.ext (VertexAssociativity.isAssociativityMap_unique_of_isFusionProduct
    (S.isFusion X Y) (S.isFusion (X ⊗ Y) Z) hf (S.associator_mode X Y Z))

/-- Where the conformal vector is zero, the associativity isomorphism of Huang and Lepowsky's tensor
structure maps `(x y) z` to `x (y z)`. -/
theorem associator_mode_of_conformalVector {A : VertexOperatorAlgebra V} (S : HLTensorStructure A)
    (hω : A.conformalVector = 0) (X Y Z : A.ModuleCat) (x : X.carrier) (y : Y.carrier)
    (z : Z.carrier) : letI := S.mon
    (α_ X Y Z).hom.1 ((S.fusion (X ⊗ Y) Z).mode (-1) ((S.fusion X Y).mode (-1) x y) z) =
      (S.fusion X (Y ⊗ Z)).mode (-1) x ((S.fusion Y Z).mode (-1) y z) :=
  letI := S.mon
  (isAssociativityMap_iff_of_conformalVector hω).1 (S.associator_mode X Y Z) x y z

attribute [local instance] finiteDimensional_carrier

/-- Over the one-dimensional vertex operator algebra, `x ⊗ y` is the mode `-1` of the fusion
operator. -/
theorem fusionOp_mode_neg_one (M N : trivialVOA.ModuleCat) (x : M.carrier) (y : N.carrier) :
    (fusionOp M N).mode (-1) x y =
      (TensorProduct.tmul ℂ x y : TensorProduct ℂ M.carrier N.carrier) :=
  congrArg (fun I : M.carrier →ₗ[ℂ] N.carrier →ₗ[ℂ] _ => I x y) (if_pos rfl)

/-- The fusion operator has no other mode. -/
theorem fusionOp_mode_of_ne (M N : trivialVOA.ModuleCat) {h : ℂ} (hh : h ≠ -1) (x : M.carrier)
    (y : N.carrier) : (fusionOp M N).mode h x y = 0 := by
  rw [mode_eq_zero_of_ne _ hh]
  rfl

/-- The number `a` acts on a module by `a`, as the mode `-1`. -/
theorem ncoeff_module_apply (M : trivialVOA.ModuleCat) (a : ℂ) (n : ℤ) (x : M.carrier) :
    ncoeff (M.Y a) n x = if n = -1 then a • x else 0 := by
  have h : M.Y a = a • M.Y trivialVOA.vacuum := by
    rw [← map_smul]
    exact congrArg M.Y (mul_one a).symm
  rw [h, map_smul, Pi.smul_apply, M.ncoeff_Y_vacuum]
  split_ifs
  · rfl
  · exact smul_zero a

/-- Over the one-dimensional vertex operator algebra, the tensor products of vector spaces are a
tensor structure in the sense of Huang and Lepowsky. -/
def hlTensorTrivialVOA : HLTensorStructure trivialVOA :=
  letI : RigidCategory (FGModuleCat ℂ) := BraidedCategory.rigidCategoryOfRightRigidCategory
  letI : MonoidalCategory trivialVOA.ModuleCat := Monoidal.transport moduleEquiv
  letI : BraidedCategory trivialVOA.ModuleCat :=
    (inferInstance : BraidedCategory (Monoidal.Transported moduleEquiv))
  letI : RigidCategory trivialVOA.ModuleCat := (rigidCategoryOfEquivalence
        (Monoidal.equivalenceTransported moduleEquiv).symm.toAdjunction :
          RigidCategory (Monoidal.Transported moduleEquiv))
  { fusion := fusionOp
    isFusion := isFusionProduct_fusionOp
    tensorHom_mode {M M' N N'} f g h x y := by
      by_cases hh : h = -1
      · subst hh
        exact (congrArg (f ⊗ₘ g).1 (fusionOp_mode_neg_one M N x y)).trans
          (fusionOp_mode_neg_one M' N' (f.1 x) (g.1 y)).symm
      · exact (congrArg (f ⊗ₘ g).1 (fusionOp_mode_of_ne M N hh x y)).trans
          ((map_zero (f ⊗ₘ g).1).trans (fusionOp_mode_of_ne M' N' hh (f.1 x) (g.1 y)).symm)
    unitEquiv := LinearEquiv.refl ℂ ℂ
    unit_isHom a n x := (ncoeff_module_apply adjointModule a n x).trans
      (ncoeff_module_apply (𝟙_ trivialVOA.ModuleCat) a n x).symm
    leftUnitor_mode M a n x := by
      rw [ncoeff_module_apply]
      by_cases hn : n = -1
      · have hn' : (n : ℂ) = -1 := by rw [hn]; norm_num
        rw [if_pos hn, hn']
        exact congrArg (λ_ M).hom.1 (fusionOp_mode_neg_one (𝟙_ trivialVOA.ModuleCat) M a x)
      · have hn' : (n : ℂ) ≠ -1 := fun h => hn (by exact_mod_cast h)
        rw [if_neg hn]
        exact (congrArg (λ_ M).hom.1
          (fusionOp_mode_of_ne (𝟙_ trivialVOA.ModuleCat) M hn' a x)).trans (map_zero _)
    braiding_mode M N h x y := by
      have hL : ((N ⊗ M).Y trivialVOA.conformalVector).stressCoeff (-1) = 0 := by
        change VertexOperator.stressCoeff ((N ⊗ M).Y 0) (-1) = 0
        rw [map_zero]
        rfl
      rw [finsum_eq_single _ 0 fun k hk => (by
        rw [hL, zero_pow hk, LinearMap.zero_apply, smul_zero]), pow_zero, Module.End.one_apply,
        Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, Nat.cast_zero, add_zero]
      by_cases hh : h = -1
      · subst hh
        rw [neg_add_cancel, mul_zero, neg_zero, Complex.exp_zero, one_smul]
        exact (congrArg (β_ M N).hom.1 (fusionOp_mode_neg_one M N x y)).trans
          (fusionOp_mode_neg_one N M y x).symm
      · exact (congrArg (β_ M N).hom.1 (fusionOp_mode_of_ne M N hh x y)).trans
          ((map_zero _).trans ((smul_zero _).symm.trans
            (congrArg _ (fusionOp_mode_of_ne N M hh y x).symm)))
    associator_mode X Y Z := (isAssociativityMap_iff_of_conformalVector rfl).2 fun x y z => by
      have h1 := fusionOp_mode_neg_one X Y x y
      have h2 := fusionOp_mode_neg_one Y Z y z
      have h3 := fusionOp_mode_neg_one (X ⊗ Y) Z
        (TensorProduct.tmul ℂ x y : TensorProduct ℂ X.carrier Y.carrier) z
      have h4 := fusionOp_mode_neg_one X (Y ⊗ Z) x
        (TensorProduct.tmul ℂ y z : TensorProduct ℂ Y.carrier Z.carrier)
      refine (congrArg (fun v => (α_ X Y Z).hom.1 ((fusionOp (X ⊗ Y) Z).mode (-1) v z)) h1).trans
        ((congrArg (α_ X Y Z).hom.1 h3).trans
          (Eq.trans ?_ (h4.symm.trans (congrArg ((fusionOp X (Y ⊗ Z)).mode (-1) x) h2.symm))))
      rfl }

/-- The one-dimensional vertex operator algebra satisfies the standing conditions in the form that
asks for the tensor structure of Huang and Lepowsky. -/
theorem standingConditionsHL_trivialVOA : trivialVOA.StandingConditionsHL where
  conformalDimension := conformalDimensionCondition_trivialVOA
  isRational := isRational_trivialVOA
  finite_intertwiningOperator := finite_intertwiningOperator
  isIrreducible := isHolomorphic_trivialVOA.2.1
  hlTensor := ⟨hlTensorTrivialVOA⟩

end ComplementaryLemmas.HLTensor
