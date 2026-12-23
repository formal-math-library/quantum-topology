/-
The sum over the simple objects of `C_A` through the objects induced from `C`.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Average.Semisimple
import Canon.Lemmas.DefectTQFT.Orbifold.Trace.Formula
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.MultiplicityTrace
import Canon.Lemmas.TensorCat.PremodularFamily
import Canon.Lemmas.TensorCat.SplitSimple

/-!
# The Kirby colour of `C_A` through that of `C`

Let objects `R a` of `C_A` represent `X ↦ (X.X ⟶ a)` for the simple objects `a` of `C`, as the
pipe objects do, and let `e a` be the endomorphism of `R a` that composition with the weight
`ω²` gives.  A cyclic linear family then takes on the sum of the `dim a • e a` the sum over the
simple objects `x` of `C_A` of its value at `x` times the weighted trace of `x` in `C`, which is
`tr ψ⁴` times the dimension of `x` in `C_A`.

## Main results

* `FieldTheoryResults.Orbifold.weightEndo`: the endomorphism of a representing object given by `ω²`.
* `FieldTheoryResults.Orbifold.sum_dim_smul_eq_sum_weight_smul`: the identity.
-/

open CategoryTheory MonoidalCategory CategoryTheory.Semisimple DefectTQFT
  DefectTQFT.SpecialOrbifoldDatum

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}

/-- The endomorphism of an object `R` representing `X ↦ (X.X ⟶ Z)` that corresponds to the
weight `ω²`. -/
def weightEndo {Z : C} {R : D.CrossingObject}
    (φ : ∀ X : D.CrossingObject, (X ⟶ R) ≃ₗ[k] (X.X ⟶ Z)) : R ⟶ R :=
  (φ R).symm (R.weightSq ≫ φ R (𝟙 R))

/-- Composition with the endomorphism of the weight is composition with the weight. -/
theorem map_comp_weightEndo {Z : C} {R : D.CrossingObject}
    (φ : ∀ X : D.CrossingObject, (X ⟶ R) ≃ₗ[k] (X.X ⟶ Z))
    (hφ : ∀ (X Y : D.CrossingObject) (u : X ⟶ Y) (f : Y ⟶ R), φ X (u ≫ f) = u.1 ≫ φ Y f)
    {X : D.CrossingObject} (f : X ⟶ R) :
    φ X (f ≫ weightEndo φ) = X.weightSq ≫ φ X f := by
  rw [hφ, weightEndo, LinearEquiv.apply_symm_apply,
    reassoc_of% CrossingObject.weightSq_naturality (X := X) f, ← hφ, Category.comp_id]

variable [IsAlgClosed k]

open TensorCat in
/-- **The sum over the simple objects of `C_A`**: for objects `R a` representing
`X ↦ (X.X ⟶ a)` and a cyclic linear family `T`, the values at the endomorphisms of the weight,
weighted by the dimensions in `C`, sum to the values at the simple objects of `C_A`, weighted by
their traces with the weight. -/
theorem sum_dim_smul_eq_sum_weight_smul (hC : IsPremodular k θ) [Fintype (SimpleClass C)]
    [Fintype (SimpleClass D.CrossingObject)] (R : SimpleClass C → D.CrossingObject)
    (φ : ∀ a (X : D.CrossingObject), (X ⟶ R a) ≃ₗ[k] (X.X ⟶ a.out))
    (hφ : ∀ a (X Y : D.CrossingObject) (u : X ⟶ Y) (f : Y ⟶ R a),
      φ a X (u ≫ f) = u.1 ≫ φ a Y f)
    {V : Type*} [AddCommGroup V] [Module k V] (T : ∀ A : D.CrossingObject, (A ⟶ A) →ₗ[k] V)
    (hT : ∀ (A B : D.CrossingObject) (f : A ⟶ B) (g : B ⟶ A), T A (f ≫ g) = T B (g ≫ f)) :
    ∑ a : SimpleClass C, ribbonScalarDim k θ a.out • T (R a) (weightEndo (φ a)) =
      ∑ x : SimpleClass D.CrossingObject,
        endScalar k (ribbonTrace θ x.out.weightSq) • T x.out (𝟙 x.out) := by
  obtain ⟨tr, htr, hcyc, -, -, -⟩ := exists_cyclicTrace_of_isPremodular k θ hC
  have := hC.1
  have := (CrossingObject.isFiniteAbelian D).toIsLocallyFinite
  have := CrossingObject.isSemisimple D
  obtain ⟨_, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  have : Limits.HasKernels D.CrossingObject := by
    obtain ⟨a', ha'⟩ := IsLocallyFinite.abelian (k := k) (C := D.CrossingObject)
    rw [← ha']
    exact a'.has_kernels
  have hD : ∀ a : SimpleClass C, Nonempty (Decomposition
      (fun x : SimpleClass D.CrossingObject => x.out) (R a)) := fun a =>
    nonempty_decomposition_out k (R a)
  have hM : ∀ x : SimpleClass D.CrossingObject, Nonempty (Decomposition
      (fun a : SimpleClass C => a.out) x.out.X) := fun x => nonempty_decomposition_out k _
  have key := sum_smul_trace_representing (k := k) SimpleClass.homOrthogonal_out
    (fun a f => (exists_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end k a.out) f).imp
      fun _ h => h.symm) SimpleClass.id_out_ne_zero tr hcyc SimpleClass.homOrthogonal_out
    (fun x f => (exists_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end k x.out) f).imp
      fun _ h => h.symm) SimpleClass.id_out_ne_zero (fun x => (hM x).some)
    (fun x => x.out.weightSq) (fun a => (hD a).some) (fun a => weightEndo (φ a))
    (fun a x => φ a x.out) (fun a x f => map_comp_weightEndo (φ a) (hφ a) f) T hT
  simp only [htr] at key
  exact key

end FieldTheoryResults.Orbifold

end
