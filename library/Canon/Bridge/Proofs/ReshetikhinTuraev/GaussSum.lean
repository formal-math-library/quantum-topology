/-
The Gauss sum in the two parts of the library.
-/
import Canon.Bridge.Proofs.ReshetikhinTuraev.EndScalar
import Canon.Bridge.Proofs.SpinModular.Pair.Algebra
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.TensorCat.EndScalar
import Canon.ReshetikhinTuraev.Invariant

/-!
# The Gauss sum in the two parts of the library

The Gauss sum of a family of representatives of the simple classes of a modular category is that of
the category.
-/

universe w v u

namespace ReshetikhinTuraev

open CategoryTheory MonoidalCategory Limits

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [Canon.IsModularCategory k C]
  [∀ s : Canon.SimpleClass C, Canon.HasScalarEnd_o k s.rep] [Fintype (Canon.SimpleClass C)]
  {θ : 𝟭 C ≅ 𝟭 C} {I : Type*} [Fintype I] {V : I → C}

/-- The Gauss sum of a family of representatives of the simple classes is that of the
category. -/
theorem gaussSumInv_eq_other
    (htr : ∀ {X : C} (f : X ⟶ X), Canon.catTrace f = TensorCat.ribbonTrace θ f)
    (htw : ∀ X : C, θ.hom.app X = (Canon.RibbonCategory.twist X).hom)
    (σ : I ≃ Canon.SimpleClass C) (hV : ∀ i, Nonempty (V i ≅ (σ i).rep)) :
    braidClosureValue.gaussSumInv k θ V = Canon.gaussSumInv k C := by
  rw [braidClosureValue.gaussSumInv, Canon.gaussSumInv]
  refine (Fintype.sum_equiv σ _
    (fun s => (Canon.twistScalar k s.rep)⁻¹ * Canon.qdim k s.rep ^ 2) fun i => ?_).trans
      (Finset.sum_congr (by ext; simp) fun _ _ => rfl)
  refine congrArg₂ (fun a b : k => a⁻¹ * b ^ 2) ?_ ?_
  · rw [TensorCat.twistScalar, TensorCat.endScalar_app_eq_of_iso k θ.hom (hV i).some, htw]
    exact endScalar_eq_other k (X := (σ i).rep) _
  · rw [TensorCat.ribbonScalarDim, TensorCat.ribbonDim_eq_of_iso θ (hV i).some,
      TensorCat.ribbonDim, ← htr, endScalar_eq_other]
    exact congrArg (fun f => Canon.endScalar k (Canon.leftQuantumTrace f)) (Category.id_comp _)

end ReshetikhinTuraev
