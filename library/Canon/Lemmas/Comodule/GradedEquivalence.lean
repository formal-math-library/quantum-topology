import Canon.Comodule.Category
import Canon.Lemmas.Comodule.WeightDecomposition
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.CategoryTheory.GradedObject

/-!
# Comodules over a monoid algebra are graded vector spaces

A comodule of any dimension over `k[X]` is the direct sum of the vectors of each weight, and the
comodule category is equivalent to the category of `X`-graded vector spaces: representations of
the diagonalisable group with character group `X` are graded. For `X = ℤ` this is the splitting
of quasi-coherent sheaves on the classifying stack of `𝔾ₘ` into weights.

## Main definitions

* `Comod.weightProj`: the projection to a weight.
* `Comod.weightPart`: the vectors of one weight.
* `Comod.toGraded`: the functor to graded vector spaces.

## Main results

* `Comod.isEquivalence_toGraded`: it is an equivalence.
-/

open scoped TensorProduct DirectSum

open CategoryTheory

universe u x w

noncomputable section

namespace Comod

variable {k : Type u} [Field k] {X : Type x} [AddCommMonoid X]

/-- The coefficient of the character `χ` in `V ⊗ k[X]`. -/
def coeffAt (V : Type w) [AddCommGroup V] [Module k V] (χ : X) :
    V ⊗[k] AddMonoidAlgebra k X →ₗ[k] V :=
  Finsupp.lapply χ ∘ₗ (FDComod.monoidAlgebraCoeffs V).toLinearMap

omit [AddCommMonoid X] in
/-- The coefficient of a pure tensor. -/
theorem coeffAt_tmul {V : Type w} [AddCommGroup V] [Module k V] (χ : X) (v : V)
    (a : AddMonoidAlgebra k X) : coeffAt V χ (v ⊗ₜ[k] a) = a.coeff χ • v := by
  simp [coeffAt, FDComod.monoidAlgebraCoeffs, TensorProduct.finsuppScalarRight_apply_tmul_apply]

variable (M : Comod.{u, max u x, w} k (AddMonoidAlgebra k X))

/-- The projection to the weight `χ`. -/
def weightProj (χ : X) : M →ₗ[k] M :=
  coeffAt M.carrier χ ∘ₗ M.coact

/-- The vectors of weight `χ`. -/
def weightPart (χ : X) : Submodule k M :=
  LinearMap.eqLocus M.coact
    ((TensorProduct.mk k M.carrier (AddMonoidAlgebra k X)).flip (AddMonoidAlgebra.single χ 1))

omit [AddCommMonoid X] in
/-- Membership of a weight. -/
theorem mem_weightPart {χ : X} {v : M} :
    v ∈ weightPart M χ ↔ M.coact v = v ⊗ₜ[k] AddMonoidAlgebra.single χ 1 :=
  Iff.rfl

/-- All coefficients of the coaction at once. -/
def weightFamily : M →ₗ[k] X →₀ M :=
  (FDComod.monoidAlgebraCoeffs M.carrier).toLinearMap ∘ₗ M.coact

omit [AddCommMonoid X] in
/-- The components of the family of coefficients are the projections. -/
theorem weightFamily_apply (v : M) (χ : X) : weightFamily M v χ = weightProj M χ v := rfl

omit [AddCommMonoid X] in
/-- A vector is the sum of its projections. -/
theorem sum_weightFamily (v : M) :
    Finsupp.lsum k (fun _ : X => (LinearMap.id : M →ₗ[k] M)) (weightFamily M v) = v := by
  have h : (Finsupp.lsum k (fun _ : X => (LinearMap.id : M →ₗ[k] M))) ∘ₗ
        (FDComod.monoidAlgebraCoeffs M.carrier).toLinearMap =
      (TensorProduct.rid k M).toLinearMap ∘ₗ
        (Coalgebra.counit (R := k) (A := AddMonoidAlgebra k X)).lTensor M := by
    refine TensorProduct.ext' fun m a => ?_
    induction a using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
    | single φ r =>
      simp [FDComod.monoidAlgebraCoeffs, TensorProduct.finsuppScalarRight_apply_tmul]
  have h1 := LinearMap.congr_fun h (M.coact v)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, M.counit_apply, TensorProduct.rid_tmul,
    one_smul] at h1
  exact h1

omit [AddCommMonoid X] in
/-- The projections are orthogonal idempotents. -/
theorem weightProj_weightProj [DecidableEq X] (ψ χ : X) (v : M) :
    weightProj M ψ (weightProj M χ v) = if ψ = χ then weightProj M χ v else 0 := by
  obtain ⟨Q, hQ⟩ : ∃ Q : M ⊗[k] (AddMonoidAlgebra k X ⊗[k] AddMonoidAlgebra k X) →ₗ[k] M,
      ∀ (m : M) (a b : AddMonoidAlgebra k X),
        Q (m ⊗ₜ (a ⊗ₜ b)) = (a.coeff ψ * b.coeff χ) • m :=
    ⟨(TensorProduct.rid k M).toLinearMap ∘ₗ
      ((TensorProduct.lid k k).toLinearMap ∘ₗ
        TensorProduct.map (Finsupp.lapply ψ ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap)
          (Finsupp.lapply χ ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap)).lTensor M,
      fun m a b => by simp⟩
  have hl' : ∀ (s : M ⊗[k] AddMonoidAlgebra k X) (b : AddMonoidAlgebra k X),
      Q (TensorProduct.assoc k M _ _ (s ⊗ₜ b)) = b.coeff χ • coeffAt M.carrier ψ s := by
    intro s b
    induction s using TensorProduct.induction_on with
    | zero => rw [TensorProduct.zero_tmul, map_zero, map_zero, map_zero, smul_zero]
    | add s s' hs hs' => simp only [TensorProduct.add_tmul, map_add, smul_add, hs, hs']
    | tmul n a => rw [TensorProduct.assoc_tmul, hQ, coeffAt_tmul, smul_smul, mul_comm]
  have hl : ∀ t, Q (TensorProduct.assoc k M _ _ (M.coact.rTensor _ t)) =
      weightProj M ψ (coeffAt M.carrier χ t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t t' ht ht' => simp only [map_add, ht, ht']
    | tmul m b => rw [coeffAt_tmul, map_smul, LinearMap.rTensor_tmul, hl']; rfl
  have hr : ∀ t, Q ((Coalgebra.comul (R := k)).lTensor M t) =
      if ψ = χ then coeffAt M.carrier χ t else 0 := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t t' ht ht' => simp only [map_add, ht, ht']; split_ifs <;> simp
    | tmul m b =>
      induction b using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add a a' ha ha' =>
        simp only [TensorProduct.tmul_add, map_add, ha, ha']; split_ifs <;> simp
      | single φ r =>
        rw [LinearMap.lTensor_tmul, AddMonoidAlgebra.comul_single, CommSemiring.comul_apply,
          TensorProduct.map_tmul, hQ, coeffAt_tmul]
        by_cases hψ : ψ = χ
        · subst hψ
          by_cases hφ : φ = ψ <;> simp [hφ]
        · by_cases hφ : φ = ψ
          · subst hφ; simp [hψ]
          · simp [hψ, hφ]
  show weightProj M ψ (coeffAt M.carrier χ (M.coact v)) = _
  rw [← hl, M.coassoc_apply, hr]
  rfl

omit [AddCommMonoid X] in
/-- The projection to a weight has values of that weight. -/
theorem weightProj_mem (χ : X) (v : M) : weightProj M χ v ∈ weightPart M χ := by
  classical
  rw [mem_weightPart]
  refine (FDComod.monoidAlgebraCoeffs M.carrier).injective (Finsupp.ext fun ψ => ?_)
  rw [FDComod.monoidAlgebraCoeffs_tmul_single, Finsupp.single_apply]
  refine (weightProj_weightProj M ψ χ v).trans ?_
  by_cases h : ψ = χ <;> simp [h, Ne.symm]

omit [AddCommMonoid X] in
/-- On a vector of weight `χ` the family of coefficients is concentrated at `χ`. -/
theorem weightFamily_of_mem {χ : X} {v : M} (h : v ∈ weightPart M χ) :
    weightFamily M v = Finsupp.single χ v := by
  rw [weightFamily, LinearMap.comp_apply, (mem_weightPart M).1 h]
  exact FDComod.monoidAlgebraCoeffs_tmul_single v χ

omit [AddCommMonoid X] in
variable {M} in
/-- A comodule map preserves weights. -/
theorem map_mem_weightPart {N : Comod.{u, max u x, w} k (AddMonoidAlgebra k X)} (f : M ⟶ N)
    {χ : X} {v : M} (h : v ∈ weightPart M χ) :
    Hom.toLinearMap f v ∈ weightPart N χ := by
  rw [mem_weightPart, Hom.comm_apply, (mem_weightPart M).1 h, LinearMap.rTensor_tmul]

variable (k X) in
/-- The graded vector space of the weights of a comodule. -/
def toGraded : Comod.{u, max u x, w} k (AddMonoidAlgebra k X) ⥤
    GradedObject X (ModuleCat.{w} k) where
  obj M χ := ModuleCat.of k (weightPart M χ)
  map f _ := ModuleCat.ofHom
    ((Hom.toLinearMap f).restrict fun _ h => map_mem_weightPart f h)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A comodule map is determined on the weight vectors. -/
instance faithful_toGraded : (toGraded k X).Faithful where
  map_injective {M N} f g h := by
    refine hom_ext (LinearMap.ext fun v => ?_)
    rw [← sum_weightFamily M v, Finsupp.lsum_apply, Finsupp.sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun χ _ => ?_
    have hχ := congrFun h χ
    exact congrArg Subtype.val (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hχ)
      ⟨_, weightProj_mem M χ v⟩)

/-- Every family of linear maps of weights is a comodule map. -/
instance full_toGraded : (toGraded k X).Full where
  map_surjective {M N} g := by
    let F : M →ₗ[k] N := Finsupp.lsum k (fun χ : X => (weightPart N χ).subtype ∘ₗ (g χ).hom ∘ₗ
      (weightProj M χ).codRestrict (weightPart M χ) (weightProj_mem M χ)) ∘ₗ weightFamily M
    have hF : ∀ χ (v : weightPart M χ), F v = ((g χ).hom v : weightPart N χ).1 := by
      intro χ v
      simp only [F, LinearMap.comp_apply, weightFamily_of_mem M v.2, Finsupp.lsum_single,
        Submodule.coe_subtype]
      refine congrArg (fun y : weightPart M χ => ((g χ).hom y : weightPart N χ).1)
        (Subtype.ext ?_)
      show weightProj M χ v = v
      rw [← weightFamily_apply, weightFamily_of_mem M v.2, Finsupp.single_eq_same]
    refine ⟨ofHom F ?_, funext fun χ => ?_⟩
    · refine LinearMap.ext fun v => ?_
      conv_lhs => rw [← sum_weightFamily M v]
      conv_rhs => rw [← sum_weightFamily M v]
      simp only [LinearMap.comp_apply, Finsupp.lsum_apply, Finsupp.sum, map_sum, LinearMap.id_apply]
      refine Finset.sum_congr rfl fun χ _ => ?_
      let w : weightPart M χ := ⟨_, weightProj_mem M χ v⟩
      show N.coact (F w) = F.rTensor _ (M.coact w)
      rw [(mem_weightPart M).1 w.2, LinearMap.rTensor_tmul, hF χ w]
      exact (mem_weightPart N).1 ((g χ).hom w : weightPart N χ).2
    · refine ModuleCat.hom_ext (LinearMap.ext fun (v : weightPart M χ) => Subtype.ext ?_)
      exact hF χ v

/-- The coaction of a graded vector space. -/
def gradedCoact [DecidableEq X] (V : X → Type w) [∀ χ, AddCommGroup (V χ)] [∀ χ, Module k (V χ)] :
    (⨁ χ, V χ) →ₗ[k] (⨁ χ, V χ) ⊗[k] AddMonoidAlgebra k X :=
  DirectSum.toModule k X _ fun χ =>
    (TensorProduct.mk k (⨁ ψ, V ψ) (AddMonoidAlgebra k X)).flip (AddMonoidAlgebra.single χ 1) ∘ₗ
      DirectSum.lof k X V χ

omit [AddCommMonoid X] in
/-- The coaction of a graded vector space on a homogeneous vector. -/
theorem gradedCoact_lof [DecidableEq X] (V : X → Type w) [∀ χ, AddCommGroup (V χ)]
    [∀ χ, Module k (V χ)] (χ : X) (v : V χ) :
    gradedCoact V (DirectSum.lof k X V χ v) =
      DirectSum.lof k X V χ v ⊗ₜ[k] AddMonoidAlgebra.single χ 1 := by
  simp [gradedCoact]

omit [AddCommMonoid X] in
/-- The coefficients of the coaction of a graded vector space are its components. -/
theorem coeffAt_gradedCoact [DecidableEq X] (V : X → Type w) [∀ χ, AddCommGroup (V χ)]
    [∀ χ, Module k (V χ)] (ψ : X) (y : ⨁ χ, V χ) :
    coeffAt (⨁ χ, V χ) ψ (gradedCoact (k := k) V y) =
      DirectSum.lof k X V ψ (DirectSum.component k X V ψ y) := by
  revert y
  suffices coeffAt (⨁ χ, V χ) ψ ∘ₗ gradedCoact (k := k) V =
      DirectSum.lof k X V ψ ∘ₗ DirectSum.component k X V ψ from LinearMap.congr_fun this
  refine DirectSum.linearMap_ext k fun φ => LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, gradedCoact_lof, coeffAt_tmul]
  by_cases h : φ = ψ
  · subst h; simp
  · simp [h, DirectSum.lof_eq_of, ← DirectSum.apply_eq_component,
      DirectSum.of_eq_of_ne _ _ v (Ne.symm h)]

/-- The comodule of a graded vector space. -/
def ofGraded [DecidableEq X] (G : GradedObject X (ModuleCat.{max x w} k)) :
    Comod.{u, max u x, max x w} k (AddMonoidAlgebra k X) where
  carrier := ⨁ χ, G χ
  coact := gradedCoact fun χ => G χ
  coassoc := by
    refine DirectSum.linearMap_ext k fun χ => LinearMap.ext fun v => ?_
    simp [gradedCoact_lof]
  counit := by
    refine DirectSum.linearMap_ext k fun χ => LinearMap.ext fun v => ?_
    simp [gradedCoact_lof]

/-- Every graded vector space comes from a comodule. -/
instance essSurj_toGraded :
    (toGraded.{u, x, max x w} k X).EssSurj where
  mem_essImage G := by
    classical
    let V : X → Type max x w := fun χ => G χ
    refine ⟨ofGraded.{u, x, w} G, ⟨GradedObject.isoMk _ _ fun χ =>
      LinearEquiv.toModuleIso (LinearEquiv.symm
        (LinearEquiv.ofBijective ((DirectSum.lof k X V χ).codRestrict
          (weightPart (ofGraded.{u, x, w} G) χ) fun v => gradedCoact_lof V χ v) ⟨?_, ?_⟩))⟩⟩
    · intro v v' h
      exact DirectSum.of_injective χ (congrArg Subtype.val h)
    · rintro ⟨z, hz⟩
      refine ⟨DirectSum.component k X V χ z, Subtype.ext ?_⟩
      refine (coeffAt_gradedCoact V χ z).symm.trans ?_
      exact (DFunLike.congr_fun (weightFamily_of_mem _ hz) χ).trans Finsupp.single_eq_same

/-- Comodules over a monoid algebra are graded vector spaces. -/
theorem isEquivalence_toGraded : (toGraded.{u, x, max x w} k X).IsEquivalence where

end Comod
