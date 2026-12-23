/-
The pivotal structure of graded vector spaces comes from the double duals of vector spaces.
-/
import Canon.TensorCat.VecG.Pivotal
import Canon.Lemmas.TensorCat.VecG.Fibre
import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# The pivotal structure of `Vec_G` and the double dual of a vector space

Etingof, Gelaki, Nikshych and Ostrik (*Tensor categories*, Example 4.7.10) take on `Vec_G` the
pivotal structure that comes from the natural isomorphisms `V ≅ V**` of vector spaces.  Let
`F : Vec_G ⥤ Vec` be the fibre functor.  The evaluation `X* ⊗ X ⟶ 𝟙` identifies `F X*` with the
dual space of `F X`.  Under these identifications the isomorphism `X ≅ X**` of
`TensorCat.VecG.pivotalCategory` is the map that sends a vector to the evaluation at it, and it is
the only morphism with this property.

## Main results

* `Checks.VecGPivotal.dualEquiv`: the identification.
* `Checks.VecGPivotal.dualEquiv_pivotalIso`, `Checks.VecGPivotal.eq_pivotalIso_hom_iff`.
-/

universe u v

open CategoryTheory MonoidalCategory TensorCat TensorCat.VecG

noncomputable section

namespace Checks.VecGPivotal

variable {k : Type u} [CommRing k] {G : Type v} [Group G] {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- A morphism `X ⊗ Y ⟶ 𝟙` as a bilinear form on the underlying vector spaces. -/
def form {X Y : VecG k ω} (e : X ⊗ Y ⟶ 𝟙_ (VecG k ω)) :
    (toModuleCat ω).obj X →ₗ[k] Module.Dual k ((toModuleCat ω).obj Y) :=
  TensorProduct.curry
    ((toModuleCatμ ω X Y).hom ≫ (toModuleCat ω).map e ≫ (toModuleCatε ω).inv).hom

/-- The form of a morphism is given by its matrix. -/
theorem form_apply {X Y : VecG k ω} (e : X ⊗ Y ⟶ 𝟙_ (VecG k ω)) (x : X.ι → k) (y : Y.ι → k) :
    form e x y = ∑ p : X.ι × Y.ι, x p.1 * y p.2 * mat e p PUnit.unit := by
  refine Finset.sum_congr rfl fun p _ => ?_
  exact congrArg (· * mat e p PUnit.unit) (toModuleCatμ_hom_tmul x y p)

/-- The form of a composite with a morphism whiskered on the right. -/
theorem form_whiskerRight {X X' Y : VecG k ω} (a : X ⟶ X') (e : X' ⊗ Y ⟶ 𝟙_ (VecG k ω))
    (x : (toModuleCat ω).obj X) : form (a ▷ Y ≫ e) x = form e ((toModuleCat ω).map a x) := by
  refine LinearMap.ext fun y => ?_
  have h := congrArg (fun t => (t ≫ (toModuleCat ω).map e ≫ (toModuleCatε ω).inv).hom (x ⊗ₜ[k] y))
    (toModuleCatμ_natural_left a Y)
  exact (congrArg (fun t => ((toModuleCatμ ω X Y).hom ≫ t ≫ (toModuleCatε ω).inv).hom (x ⊗ₜ[k] y))
    ((toModuleCat ω).map_comp (a ▷ Y) e)).trans h.symm

/-- The sum over the diagonal is the pairing of coordinates. -/
theorem sum_mul_ite_eq_dotProduct {I : Type} [Fintype I] [DecidableEq I] (x y : I → k) :
    ∑ p : I × I, x p.1 * y p.2 * (if p.1 = p.2 then 1 else 0) = x ⬝ᵥ y := by
  simp [Fintype.sum_prod_type, dotProduct]

/-- The form of the plain evaluation `X ⊗ X* ⟶ 𝟙` is the pairing of coordinates. -/
theorem form_pivotalEv (X : VecG k ω) (x f : X.ι → k) : form (pivotalEv X) x f = x ⬝ᵥ f :=
  (form_apply (pivotalEv X) x f).trans (sum_mul_ite_eq_dotProduct x f)

variable (hω : ∀ a b c : G, ω.1 a b c = 1)
include hω

/-- The form of the evaluation `X* ⊗ X ⟶ 𝟙` is the pairing of coordinates. -/
theorem form_evaluation (X : VecG k ω) (f x : X.ι → k) : form (ε_ X Xᘁ) f x = f ⬝ᵥ x := by
  have h : ∀ g, (evScalar ω g : k) = 1 := fun g => by simp [evScalar, hω]
  have h' : ∑ p : X.ι × X.ι, f p.1 * x p.2 * (if p.1 = p.2 then (evScalar ω (X.deg p.1) : k) else 0)
      = f ⬝ᵥ x := by
    simp_rw [h]
    exact sum_mul_ite_eq_dotProduct f x
  exact (form_apply (ε_ X Xᘁ) f x).trans h'

/-- **The dual object of a graded vector space is its dual space**, by the evaluation. -/
def dualEquiv (X : VecG k ω) :
    (toModuleCat ω).obj (Xᘁ : VecG k ω) ≃ₗ[k] Module.Dual k ((toModuleCat ω).obj X) :=
  LinearEquiv.ofBijective (form (ε_ X Xᘁ)) <| by
    have h : ⇑(form (ε_ X Xᘁ)) = ⇑(dotProductEquiv k X.ι) :=
      funext fun f => LinearMap.ext fun x => form_evaluation hω X f x
    rw [h]
    exact (dotProductEquiv k X.ι).bijective

/-- **The pivotal isomorphism is the map to the double dual**: it sends a vector to the evaluation
at this vector. -/
theorem dualEquiv_pivotalIso (X : VecG k ω) (x : (toModuleCat ω).obj X) :
    dualEquiv hω (Xᘁ : VecG k ω) ((toModuleCat ω).map (PivotalCategoryB.pivotalIso X).hom x) =
      Module.Dual.eval k _ x ∘ₗ (dualEquiv hω X).toLinearMap := by
  have h : (PivotalCategoryB.pivotalIso X).hom ▷ (Xᘁ : VecG k ω) ≫
      ε_ (Xᘁ : VecG k ω) ((Xᘁ : VecG k ω)ᘁ : VecG k ω) = pivotalEv X :=
    PivotalCategoryB.isoOfLeftDualPairing_hom_evaluation (pivotalPairing X)
  refine (form_whiskerRight _ _ x).symm.trans (LinearMap.ext fun f => ?_)
  rw [h]
  exact (form_pivotalEv X x f).trans
    ((dotProduct_comm _ _).trans (form_evaluation hω X f x).symm)

/-- The pivotal isomorphism is the only morphism that sends each vector to the evaluation at it. -/
theorem eq_pivotalIso_hom_iff {X : VecG k ω} (a : X ⟶ ((Xᘁ : VecG k ω)ᘁ : VecG k ω)) :
    a = (PivotalCategoryB.pivotalIso X).hom ↔ ∀ x : (toModuleCat ω).obj X,
      dualEquiv hω (Xᘁ : VecG k ω) ((toModuleCat ω).map a x) =
        Module.Dual.eval k _ x ∘ₗ (dualEquiv hω X).toLinearMap := by
  refine ⟨fun h x => h ▸ dualEquiv_pivotalIso hω X x, fun h => ?_⟩
  refine (toModuleCat ω).map_injective (ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
  exact (dualEquiv hω (Xᘁ : VecG k ω)).injective ((h x).trans (dualEquiv_pivotalIso hω X x).symm)

end Checks.VecGPivotal

end
