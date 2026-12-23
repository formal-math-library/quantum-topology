import Canon.Lemmas.ComplementaryLemmas.Localization.EquivariantHom
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Tensor
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RepresentationTheory.Subrepresentation

/-!
# Sections over an orbit

Let `G` be an affine group, `B` a subgroup and `Z` the orbit of the pair `(B, w B)` in `G/B × G/B`,
with its projections `p₁` and `p₂` to `G/B`. Let `ν` be a character of `B`. The sections over `Z` of
the pull-back along `p₂` of the line bundle of `ν` are `A ⊗ k[G]`, where `A` consists of the regular
functions on `B` on which the stabilizer of `(B, w B)` acts on the left by `ν`. This computes the
intertwining functor of `w` on the line bundle. The result is zero if a vector field along the
fibres of `p₁` is surjective on `A`.

## Main definitions and results

All names are in `ComplementaryLemmas.RegularFunctions`.

* `semiInvariants`: the functions `A`.
* `orbitSections`: the module `A ⊗ k[G]`.
* `bijective_toCorrespondence`: it is the direct image along `p₁` of the pull-back along `p₂`.
* `subsingleton_twistedQuotient`: the vanishing of the intertwining functor.
-/

universe u

noncomputable section

open CategoryTheory HopfAlgebra TensorProduct
open scoped ModuleCat

namespace ComplementaryLemmas.RegularFunctions

variable {k G : Type u} [Field k] [Group G] (S : RegularFunctions k G)
  (B : Subgroup G) (w : G) (ν : B →* kˣ)

/-- The regular functions `a` on `B` with `a (h b) = ν (w⁻¹ h w) a(b)` for all `h` in the stabilizer
of the pair of points `(B, w B)` of `G/B`. -/
def semiInvariants : Subrepresentation (S.restrict B).rightRegular where
  toSubmodule :=
    { carrier := {a | ∀ (h : pairStabilizer B w) (b : B),
        (S.restrict B).eval (Subgroup.inclusion inf_le_left h * b) a =
          ν (conjugation B w h) * (S.restrict B).eval b a}
      zero_mem' h b := by rw [map_zero, map_zero, mul_zero]
      add_mem' ha ha' h b := by rw [map_add, map_add, ha, ha', mul_add]
      smul_mem' c a ha h b := by rw [map_smul, map_smul, ha, smul_eq_mul, smul_eq_mul,
        mul_left_comm] }
  apply_mem_toSubmodule x a ha h b := by
    rw [eval_rightRegular, eval_rightRegular, mul_assoc]
    exact ha h (b * x)

/-- The derivative of the right translations of the semi-invariant functions. -/
def semiInvariantsField (η : PointDerivation k (S.restrict B).Ring) :
    Module.End k (S.semiInvariants B w ν).toSubmodule :=
  (Published3.invariantDerivation k (S.restrict B).Ring η).toLinearMap.restrict
    ((S.restrict B).isAlgebraic_rightRegular.derivative_mem
      (fun x _ h ↦ (S.semiInvariants B w ν).apply_mem_toSubmodule x h) η)

/-- The representation of `B` on the semi-invariant functions is algebraic. -/
theorem isAlgebraic_semiInvariants : (S.restrict B).IsAlgebraic
    (S.semiInvariants B w ν).toRepresentation (S.semiInvariantsField B w ν) :=
  (S.restrict B).isAlgebraic_rightRegular.of_injective _ (Submodule.injective_subtype _)
    (fun _ _ ↦ rfl) fun _ _ ↦ rfl

/-- The action of the differential operators on `A ⊗ k[G]`. -/
def operatorsTensor (A : Type u) [AddCommGroup A] [Module k A] :
    S.Operators →ₐ[k] Module.End k (A ⊗[k] S.Ring) :=
  (Module.End.lTensorAlgHom k S.Ring A).comp (Algebra.diffOp k S.Ring).val

/-- The sections over the orbit of `(B, w B)` of the pull-back along the second projection of the
line bundle of `ν`. -/
def orbitSections : ModuleCat.{u} (S.EquivariantOperators B) :=
  ofActions (V := (S.semiInvariants B w ν).toSubmodule ⊗[k] S.Ring) (operatorsTensor S _)
    ((S.semiInvariants B w ν).toRepresentation.tprod (S.rightRegular.comp B.subtype)) fun b P ↦ by
      refine TensorProduct.ext' fun a f ↦ ?_
      change _ ⊗ₜ S.rightTranslation b (P.1 ((S.rightTranslation b).symm
        (S.rightTranslation b f))) = _ ⊗ₜ S.rightTranslation b (P.1 f)
      rw [AlgEquiv.symm_apply_apply]
      rfl

/-- The orbit sections as a vector space. -/
def toOrbitSections : (S.semiInvariants B w ν).toSubmodule ⊗[k] S.Ring ≃ₗ[k]
    S.orbitSections B w ν :=
  toOfActions _ _ _

variable {S B w ν}

/-- The action of `B` on the sections over the orbit. -/
theorem translation_orbitSections (b : B)
    (z : (S.semiInvariants B w ν).toSubmodule ⊗[k] S.Ring) :
    translation (S.orbitSections B w ν) b (S.toOrbitSections B w ν z) =
      S.toOrbitSections B w ν ((S.semiInvariants B w ν).toRepresentation.tprod
        (S.rightRegular.comp B.subtype) b z) :=
  translation_ofActions _ _ _ b z

/-- The action of the differential operators on the sections over the orbit. -/
theorem operator_orbitSections (P : S.Operators)
    (z : (S.semiInvariants B w ν).toSubmodule ⊗[k] S.Ring) :
    operator (S.orbitSections B w ν) P (S.toOrbitSections B w ν z) =
      S.toOrbitSections B w ν (operatorsTensor S _ P z) :=
  operator_ofActions _ _ _ P z

variable (S B w ν) in
/-- The value of `a ⊗ f` at the point `(B, w B)` is the right translate of `a(1) f` by `w⁻¹`. -/
def valueAtPoint : (S.semiInvariants B w ν).toSubmodule ⊗[k] S.Ring →ₗ[k] S.Ring :=
  (TensorProduct.lid k S.Ring).toLinearMap ∘ₗ TensorProduct.map (((S.restrict B).eval 1).toLinearMap
    ∘ₗ (S.semiInvariants B w ν).toSubmodule.subtype) (S.rightRegular w⁻¹)

/-- The value of `a ⊗ f` at the point `(B, w B)`. -/
theorem valueAtPoint_tmul (a : (S.semiInvariants B w ν).toSubmodule) (f : S.Ring) :
    S.valueAtPoint B w ν (a ⊗ₜ f) = (S.restrict B).eval 1 a.1 • S.rightRegular w⁻¹ f := rfl

/-- The value at the point `(B, w B)` commutes with the differential operators. -/
theorem valueAtPoint_operator (P : S.Operators)
    (z : (S.semiInvariants B w ν).toSubmodule ⊗[k] S.Ring) :
    S.valueAtPoint B w ν (operatorsTensor S _ P z) =
      (w⁻¹ • P : S.Operators).1 (S.valueAtPoint B w ν z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add z z' h h' => simp only [map_add, h, h']
  | tmul a f =>
    change (S.restrict B).eval 1 a.1 • S.rightTranslation w⁻¹ (P.1 f) =
      S.rightTranslation w⁻¹ (P.1 ((S.rightTranslation w⁻¹).symm
        ((S.restrict B).eval 1 a.1 • S.rightTranslation w⁻¹ f)))
    rw [map_smul, AlgEquiv.symm_apply_apply, map_smul, map_smul]

/-- The value at the point `(B, w B)` commutes with the stabilizer of this point. -/
theorem valueAtPoint_translation (h : pairStabilizer B w)
    (z : (S.semiInvariants B w ν).toSubmodule ⊗[k] S.Ring) :
    S.valueAtPoint B w ν ((S.semiInvariants B w ν).toRepresentation.tprod
      (S.rightRegular.comp B.subtype) (Subgroup.inclusion inf_le_left h) z) =
      (ν (conjugation B w h) : k) •
        S.rightRegular (conjugation B w h) (S.valueAtPoint B w ν z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, smul_zero]
  | add z z' h h' => simp only [map_add, h, h', smul_add]
  | tmul a f =>
    have h1 := a.2 h 1
    rw [mul_one] at h1
    have h2 : S.rightRegular (conjugation B w h) (S.rightRegular w⁻¹ f) =
        S.rightRegular w⁻¹ (S.rightRegular h f) := by
      rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
      exact congrArg (S.rightRegular · f) (mul_inv_cancel_right (w⁻¹ * (h : G)) w)
    change (S.restrict B).eval (1 * Subgroup.inclusion inf_le_left h) a.1 •
      S.rightRegular w⁻¹ (S.rightRegular h f) = _
    rw [one_mul, h1, valueAtPoint_tmul, map_smul, h2, mul_smul]

variable (S B w ν) in
/-- The value of a section over the orbit at the point `(B, w B)`, as a map of modules over the
equivariant operators of the stabilizer. -/
def valueHom : (ModuleCat.restrictScalars (S.firstProjection B w)).obj (S.orbitSections B w ν) ⟶
    (ModuleCat.restrictScalars (S.secondProjection B w)).obj (lineBundle S ν) :=
  let g : S.orbitSections B w ν →ₗ[k] lineBundle S ν := (toLineBundle S ν).toLinearMap ∘ₗ
    S.valueAtPoint B w ν ∘ₗ (S.toOrbitSections B w ν).symm.toLinearMap
  have hg z : g (S.toOrbitSections B w ν z) = toLineBundle S ν (S.valueAtPoint B w ν z) :=
    congrArg _ (congrArg _ ((S.toOrbitSections B w ν).symm_apply_apply z))
  homOfEquivariant (S := S) (B := pairStabilizer B w) g.toAddMonoidHom
    (fun P x ↦ by
      obtain ⟨z, rfl⟩ := (S.toOrbitSections B w ν).surjective x
      refine (congrArg (fun r ↦ g (r • S.toOrbitSections B w ν z))
        (S.firstProjection_ofOperator B w P)).trans (Eq.trans ?_
          (congrArg (· • g (S.toOrbitSections B w ν z)) (S.secondProjection_ofOperator B w P)).symm)
      refine (congrArg g (operator_orbitSections P z)).trans ((hg _).trans ?_)
      rw [valueAtPoint_operator, hg]
      exact (operator_lineBundle _ _).symm)
    (fun h x ↦ by
      obtain ⟨z, rfl⟩ := (S.toOrbitSections B w ν).surjective x
      refine (congrArg (fun r ↦ g (r • S.toOrbitSections B w ν z))
        (S.firstProjection_ofGroup B w h)).trans (Eq.trans ?_
          (congrArg (· • g (S.toOrbitSections B w ν z)) (S.secondProjection_ofGroup B w h)).symm)
      refine (congrArg g (translation_orbitSections _ z)).trans ((hg _).trans ?_)
      rw [valueAtPoint_translation, hg]
      exact (translation_lineBundle _ _).symm)

section TensorValue

variable {K V : Type*} [Group K] [AddCommGroup V] [Module k V] {T : RegularFunctions k K}

variable (T V) in
/-- The value at `b` of a regular function with coefficients in `V`. -/
def tensorValue (b : K) : T.Ring ⊗[k] V →ₗ[k] V :=
  (TensorProduct.lid k V).toLinearMap ∘ₗ (T.eval b).toLinearMap.rTensor V

/-- The value of a pure tensor. -/
@[simp]
theorem tensorValue_tmul (b : K) (f : T.Ring) (v : V) :
    T.tensorValue V b (f ⊗ₜ v) = T.eval b f • v := rfl

/-- In an algebraic representation `ρ(b⁻¹) v` is a regular function of `b` with coefficients in the
space of the representation. -/
theorem IsAlgebraic.exists_tensorValue_inv {ρ : Representation k K V}
    {a : PointDerivation k T.Ring → Module.End k V} (h : T.IsAlgebraic ρ a) (v : V) :
    ∃ t, ∀ b, T.tensorValue V b t = ρ b⁻¹ v := by
  obtain ⟨n, f, y, hy, -⟩ := isAlgebraic_iff_forall_exists_sum.1 h v
  refine ⟨∑ i, antipode k (f i) ⊗ₜ y i, fun b ↦ ?_⟩
  rw [hy, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [tensorValue_tmul, eval_antipode]

/-- The product of a regular function and one with coefficients in `V`. -/
theorem tensorValue_smul (b : K) (f : T.Ring) (t : T.Ring ⊗[k] V) :
    T.tensorValue V b (f • t) = T.eval b f • T.tensorValue V b t := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [smul_zero, map_zero]
  | add t t' h h' => simp only [smul_add, map_add, h, h']
  | tmul g v => rw [TensorProduct.smul_tmul', smul_eq_mul, tensorValue_tmul, tensorValue_tmul,
      map_mul, mul_smul]

/-- A tensor lies in `A ⊗ V` if all its coefficients lie in `A`. -/
theorem exists_rTensor_subtype_eq {C : Type*} [AddCommGroup C] [Module k C] {A : Submodule k C}
    {t : C ⊗[k] V} (h : ∀ ℓ : Module.Dual k V, TensorProduct.rid k C (ℓ.lTensor C t) ∈ A) :
    ∃ s, A.subtype.rTensor V s = t := by
  let b := Module.Basis.ofVectorSpace k V
  obtain ⟨c, rfl⟩ := TensorProduct.eq_repr_basis_right b t
  have hc (i) : c i ∈ A := by
    refine (?_ : _ = c i) ▸ h (b.coord i)
    rw [Finsupp.sum, map_sum, map_sum, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · intro hi
      simp [Finsupp.notMem_support_iff.1 hi]
  refine ⟨c.sum fun i _ ↦ ⟨c i, hc i⟩ ⊗ₜ b i, ?_⟩
  rw [Finsupp.sum, map_sum]
  rfl

/-- The values of a coefficient of a regular function with coefficients in `V`. -/
theorem eval_rid_lTensor (b : K) (ℓ : Module.Dual k V) (t : T.Ring ⊗[k] V) :
    T.eval b (TensorProduct.rid k T.Ring (ℓ.lTensor T.Ring t)) = ℓ (T.tensorValue V b t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add t t' h h' => simp only [map_add, h, h']
  | tmul f v => simp [mul_comm]

end TensorValue

variable (S B w ν) in
/-- A section over the orbit as a member of the coextension. -/
def toCoextension : S.orbitSections B w ν ⟶
    (ModuleCat.coextendScalars (S.firstProjection B w)).obj
      ((ModuleCat.restrictScalars (S.secondProjection B w)).obj (lineBundle S ν)) :=
  ModuleCat.RestrictionCoextensionAdj.HomEquiv.fromRestriction _ (S.valueHom B w ν)

/-- The values of a section over the orbit at the elements of `B`. -/
theorem toCoextension_apply (b : B) (z : (S.semiInvariants B w ν).toSubmodule ⊗[k] S.Ring) :
    ((S.toCoextension B w ν).hom (S.toOrbitSections B w ν z)) (S.ofGroup B b) =
      toLineBundle S ν (S.rightRegular w⁻¹ (S.rightRegular b ((S.restrict B).tensorValue S.Ring b
        ((S.semiInvariants B w ν).toSubmodule.subtype.rTensor S.Ring z)))) := by
  have h1 : ((S.toCoextension B w ν).hom (S.toOrbitSections B w ν z)) (S.ofGroup B b) =
      (S.valueHom B w ν).hom (translation (S.orbitSections B w ν) b (S.toOrbitSections B w ν z)) :=
    rfl
  have h2 (z) : (S.valueHom B w ν).hom (S.toOrbitSections B w ν z) =
      toLineBundle S ν (S.valueAtPoint B w ν z) :=
    congrArg _ (congrArg _ ((S.toOrbitSections B w ν).symm_apply_apply z))
  rw [h1, translation_orbitSections, h2]
  congr 1
  clear h1
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add z z' h h' => simp only [map_add, h, h']
  | tmul a f =>
    change (S.restrict B).eval (1 * b) a.1 • S.rightRegular w⁻¹ (S.rightRegular b f) = _
    rw [one_mul, LinearMap.rTensor_tmul, tensorValue_tmul, map_smul, map_smul]
    rfl

/-- The members of the coextension on which `B` acts algebraically are sections over the orbit. -/
theorem exists_toCoextension_eq {x : (ModuleCat.coextendScalars (S.firstProjection B w)).obj
    ((ModuleCat.restrictScalars (S.secondProjection B w)).obj (lineBundle S ν))}
    (hx : x ∈ algebraicPart _) :
    ∃ z, (S.toCoextension B w ν).hom (S.toOrbitSections B w ν z) = x := by
  obtain ⟨n, f, y, -, h⟩ := isAlgebraicOn_algebraicPart _ x hx
  let v (b : B) : S.Ring := (toLineBundle S ν).symm (x (S.ofGroup B b))
  let u (i : Fin n) : S.Ring := (toLineBundle S ν).symm (y i (1 : S.EquivariantOperators B))
  let g : (ModuleCat.coextendScalars (S.firstProjection B w)).obj
      ((ModuleCat.restrictScalars (S.secondProjection B w)).obj (lineBundle S ν)) →ₗ[k] S.Ring :=
    { toFun y := (toLineBundle S ν).symm (y (1 : S.EquivariantOperators B))
      map_add' y y' := map_add (toLineBundle S ν).symm _ _
      map_smul' := coextension_smul_apply_one }
  have hv (b : B) : v b = ∑ i, (S.restrict B).eval b (f i) • u i := by
    have e := congrArg g (h b)
    rw [map_sum] at e
    refine Eq.trans ?_ (e.trans (Finset.sum_congr rfl fun i _ ↦ map_smul g _ _))
    exact congrArg (fun r ↦ (toLineBundle S ν).symm (x r)) (one_mul (S.ofGroup B b)).symm
  have hv' (h : pairStabilizer B w) (b : B) : v (Subgroup.inclusion inf_le_left h * b) =
      (ν (conjugation B w h) : k) • S.rightRegular (conjugation B w h) (v b) := by
    exact (congrArg (toLineBundle S ν).symm (coextension_apply_mul x h b)).trans
      (translation_restrictScalars _ _)
  have hB : (S.restrict B).IsAlgebraic (S.rightRegular.comp B.subtype) _ :=
    S.isAlgebraic_rightRegular.comp_hom B.subtype (comp_subtype_mem S B)
  choose t ht using fun i ↦ hB.exists_tensorValue_inv (S.rightRegular w (u i))
  have ht' (b : B) : (S.restrict B).tensorValue S.Ring b (∑ i, f i • t i) =
      S.rightRegular (b⁻¹ : B) (S.rightRegular w (v b)) := by
    rw [hv, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [tensorValue_smul, ht, map_smul, map_smul]
    rfl
  obtain ⟨z, hz⟩ : ∃ z, (S.semiInvariants B w ν).toSubmodule.subtype.rTensor S.Ring z =
      ∑ i, f i • t i := by
    refine exists_rTensor_subtype_eq fun ℓ h b ↦ ?_
    rw [eval_rid_lTensor, eval_rid_lTensor, ht', ht', hv', map_smul, map_smul, map_smul,
      smul_eq_mul]
    congr 2
    simp only [← Module.End.mul_apply, ← map_mul]
    congr 2
    change ((h : G) * (b : G))⁻¹ * (w * (w⁻¹ * (h : G) * w)) = (b : G)⁻¹ * w
    group
  refine ⟨z, coextension_ext fun b ↦ ?_⟩
  rw [toCoextension_apply, hz, ht']
  have e : S.rightRegular w⁻¹ (S.rightRegular b (S.rightRegular (b⁻¹ : B)
      (S.rightRegular w (v b)))) = v b := by
    have h1 : w⁻¹ * ((b : G) * (((b⁻¹ : B) : G) * w)) = 1 := by
      rw [InvMemClass.coe_inv]
      group
    simp only [← Module.End.mul_apply, ← map_mul]
    rw [h1, map_one, Module.End.one_apply]
  rw [e]
  exact (toLineBundle S ν).apply_symm_apply _

/-- If the action of `B` is algebraic, then the differences between its derivative and that of the
twist are relations. -/
theorem derivative_sub_mem_twistedRelations {M : ModuleCat.{u} (S.EquivariantOperators B)}
    {D : PointDerivation k (S.restrict B).Ring → Module.End k M}
    (h : (S.restrict B).IsAlgebraic (translation M) D)
    (χ : Module.Dual k (PointDerivation k (S.restrict B).Ring))
    (η : PointDerivation k (S.restrict B).Ring) (x : M) :
    D η x - (operator M (S.rightField B η) x + χ η • x) ∈ twistedRelations χ M := by
  obtain ⟨n, f, y, hy, hy'⟩ := isAlgebraic_iff_forall_exists_sum.1 h x
  rw [hy']
  exact Submodule.subset_span ⟨x, n, f, y, η, hy, rfl⟩

/-- `B` acts algebraically on the sections over the orbit. -/
theorem isAlgebraic_orbitSections : (S.restrict B).IsAlgebraic (translation (S.orbitSections B w ν))
    fun η ↦ (S.toOrbitSections B w ν).conj ((S.semiInvariantsField B w ν η).rTensor S.Ring +
      (S.rightField B η).1.lTensor _) := by
  have h := (S.isAlgebraic_semiInvariants B w ν).tprod
    (S.isAlgebraic_rightRegular.comp_hom B.subtype (comp_subtype_mem S B))
  refine h.of_surjective (S.toOrbitSections B w ν).toLinearMap (S.toOrbitSections B w ν).surjective
    (fun b z ↦ (translation_orbitSections b z).symm) fun η z ↦ ?_
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rfl

variable (χ : Module.Dual k (PointDerivation k (S.restrict B).Ring))

/-- The relations between the sections over the orbit contain the derivatives along the fibres of
the first projection. -/
theorem tmul_mem_twistedRelations (η : PointDerivation k (S.restrict B).Ring)
    (a : (S.semiInvariants B w ν).toSubmodule) (f : S.Ring) :
    S.toOrbitSections B w ν ((S.semiInvariantsField B w ν η a - χ η • a) ⊗ₜ f) ∈
      twistedRelations χ (S.orbitSections B w ν) := by
  have h := derivative_sub_mem_twistedRelations isAlgebraic_orbitSections χ η
    (S.toOrbitSections B w ν (a ⊗ₜ f))
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, operator_orbitSections] at h
  have e : S.toOrbitSections B w ν ((S.semiInvariantsField B w ν η a - χ η • a) ⊗ₜ f) =
      S.toOrbitSections B w ν (S.semiInvariantsField B w ν η a ⊗ₜ f +
        a ⊗ₜ (S.rightField B η).1 f) - (S.toOrbitSections B w ν (a ⊗ₜ (S.rightField B η).1 f) +
          χ η • S.toOrbitSections B w ν (a ⊗ₜ f)) := by
    rw [TensorProduct.sub_tmul, ← TensorProduct.smul_tmul', map_sub, map_smul, map_add]
    abel
  rw [e]
  exact h

/-- If a vector field along the fibres of the first projection is surjective on the semi-invariant
functions, then the sections over the orbit have no quotient over the twisted differential
operators. -/
theorem twistedRelations_orbitSections {η : PointDerivation k (S.restrict B).Ring}
    (h : Function.Surjective fun a ↦ S.semiInvariantsField B w ν η a - χ η • a) :
    twistedRelations χ (S.orbitSections B w ν) = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ ?_
  obtain ⟨z, rfl⟩ := (S.toOrbitSections B w ν).surjective x
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | add z z' hz hz' => rw [map_add]; exact add_mem (hz trivial) (hz' trivial)
  | tmul a f =>
    obtain ⟨a, rfl⟩ := h a
    exact tmul_mem_twistedRelations χ η a f

variable (S B w ν) in
/-- A section over the orbit as a member of the direct image along the first projection of the
pull-back of the line bundle along the second. -/
def toCorrespondence : S.orbitSections B w ν ⟶ (S.correspondence B w).obj (lineBundle S ν) :=
  have htop : IsAlgebraicOn (M := S.orbitSections B w ν) ⊤ := fun x _ ↦ by
    obtain ⟨n, f, y, hy, -⟩ := isAlgebraic_iff_forall_exists_sum.1 isAlgebraic_orbitSections x
    exact ⟨n, f, y, fun _ ↦ trivial, hy⟩
  have hle : ⊤ ≤ algebraicPart (S.orbitSections B w ν) := le_sSup htop
  ModuleCat.ofHom (R := S.EquivariantOperators B) (X := S.orbitSections B w ν)
    ((S.toCoextension B w ν).hom.codRestrict (algebraicPart _) fun x ↦
      map_algebraicPart_le (S.toCoextension B w ν) (x := x) (hle trivial))

/-- The direct image along the first projection of the pull-back of the line bundle along the second
consists of the sections over the orbit. -/
theorem bijective_toCorrespondence : Function.Bijective (S.toCorrespondence B w ν).hom := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    obtain ⟨z, rfl⟩ := (S.toOrbitSections B w ν).surjective x
    have h (b : B) : (S.restrict B).tensorValue S.Ring b
        ((S.semiInvariants B w ν).toSubmodule.subtype.rTensor S.Ring z) = 0 := by
      have e := (toCoextension_apply b z).symm.trans
        (congrArg (fun y ↦ y (S.ofGroup B b)) (congrArg Subtype.val hx))
      have e1 := (toLineBundle S ν).injective (e.trans (map_zero (toLineBundle S ν)).symm)
      exact (S.rightTranslation b).injective ((S.rightTranslation w⁻¹).injective
        (e1.trans (by rw [map_zero, map_zero])))
    have h' : (S.semiInvariants B w ν).toSubmodule.subtype.rTensor S.Ring z = 0 :=
      tensor_ext fun b ↦ (h b).trans (map_zero ((S.restrict B).tensorValue S.Ring b)).symm
    rw [Module.Flat.rTensor_preserves_injective_linearMap (M := S.Ring) _
      (Submodule.injective_subtype _) (h'.trans (map_zero _).symm), map_zero]
  · intro y
    obtain ⟨z, hz⟩ := exists_toCoextension_eq y.2
    exact ⟨_, Subtype.ext hz⟩

/-- If a vector field along the fibres of the first projection is surjective on the semi-invariant
functions, then the intertwining functor sends the line bundle to zero. -/
theorem subsingleton_twistedQuotient {η : PointDerivation k (S.restrict B).Ring}
    (h : Function.Surjective fun a ↦ S.semiInvariantsField B w ν η a - χ η • a) :
    Subsingleton ((twistedQuotient χ).obj ((S.correspondence B w).obj (lineBundle S ν))) := by
  refine Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 fun y _ ↦ ?_)
  obtain ⟨x, rfl⟩ := bijective_toCorrespondence.2 y
  refine map_twistedRelations_le χ (S.toCorrespondence B w ν) ?_
  rw [twistedRelations_orbitSections χ h]
  trivial

end ComplementaryLemmas.RegularFunctions
