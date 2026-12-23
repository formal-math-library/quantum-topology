/-
The Hamiltonian reduction along two quantum moment maps exists.
-/
import Canon.Lemmas.CoendAlgebra.InvariantProduct
import Canon.Lemmas.CoendAlgebra.ReductionUnique
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The Hamiltonian reduction exists

Along two quantum moment maps the invariants of `B ⊗_F C` are the values of the endomorphisms of
this bimodule on the class of the units, each of exactly one.  So they multiply as these
endomorphisms, in the opposite order, and form an algebra.

## Main result

* `Bimod.isHamiltonianReduction_iff_nonempty_algEquiv_end`: the Hamiltonian reductions are the
  algebras isomorphic to this one.
-/

universe v u w w'

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace Bimod

variable {𝒞 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞] {B C : Mon 𝒞} (k : Type w)
  [CommSemiring k] [Preadditive 𝒞] [Linear k 𝒞] [MonoidalPreadditive 𝒞] [MonoidalLinear k 𝒞]

/-- The endomorphisms of a bimodule, as an algebra of endomorphisms of the underlying object. -/
def endSubalgebra (M : Bimod B C) : Subalgebra k (End M.X) where
  carrier := {e | M.actLeft ≫ e = B.X ◁ e ≫ M.actLeft ∧ M.actRight ≫ e = e ▷ C.X ≫ M.actRight}
  mul_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq, End.mul_def, whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    exact ⟨by rw [← ha.1, reassoc_of% hb.1], by rw [← ha.2, reassoc_of% hb.2]⟩
  add_mem' := fun {a b : M.X ⟶ M.X} ha hb => by
    change M.actLeft ≫ (a + b) = B.X ◁ (a + b) ≫ M.actLeft ∧
      M.actRight ≫ (a + b) = (a + b) ▷ C.X ≫ M.actRight
    rw [Preadditive.comp_add, Preadditive.comp_add, MonoidalPreadditive.whiskerLeft_add,
      MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, Preadditive.add_comp, ha.1, hb.1,
      ha.2, hb.2]
    exact ⟨rfl, rfl⟩
  algebraMap_mem' := fun r => by
    change M.actLeft ≫ (r • 𝟙 M.X) = B.X ◁ (r • 𝟙 M.X) ≫ M.actLeft ∧
      M.actRight ≫ (r • 𝟙 M.X) = (r • 𝟙 M.X) ▷ C.X ≫ M.actRight
    simp

variable {k} [BraidedCategory 𝒞] [HasCoequalizers 𝒞]
  [∀ X : 𝒞, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : 𝒞, PreservesColimitsOfSize.{0, 0} (tensorRight X)] {F : BraidedCategory.CoendAlgebra 𝒞}
  {φ : F.toMon ⟶ B} {ψ : F.toMon ⟶ C}

/-- **There is exactly one quantum Hamiltonian reduction** along two quantum moment maps, up to
isomorphism: the opposite of the algebra of endomorphisms of the bimodule `B ⊗_F C`. -/
theorem isHamiltonianReduction_iff_nonempty_algEquiv_end (hφ : F.IsQuantumMomentMap φ.hom)
    (hψ : F.IsQuantumMomentMap ψ.hom) {𝔸 : Type w'} [Semiring 𝔸] [Algebra k 𝔸] :
    IsHamiltonianReduction k 𝔸 φ ψ ↔
      Nonempty (𝔸 ≃ₐ[k] (endSubalgebra k (relTensor φ ψ))ᵐᵒᵖ) := by
  let S := endSubalgebra k (relTensor φ ψ)
  have key (g : 𝟙_ 𝒞 ⟶ (relTensor φ ψ).X) : ∃! e : S, relTensorOne φ ψ ≫ e.1 = g := by
    obtain ⟨e, he, hu⟩ :=
      BraidedCategory.CoendAlgebra.existsUnique_relTensorOne_hom F φ ψ hφ hψ g
    refine ⟨⟨e.hom, e.left_act_hom, e.right_act_hom⟩, he, fun a ha => Subtype.ext ?_⟩
    exact congrArg Bimod.Hom.hom (hu ⟨a.1, a.2.1, a.2.2⟩ ha)
  let f : Sᵐᵒᵖ →ₗ[k] (𝟙_ 𝒞 ⟶ (relTensor φ ψ).X) :=
    { toFun := fun e => relTensorOne φ ψ ≫ e.unop.1
      map_add' := fun a b => Preadditive.comp_add _ _ _ _ _ _
      map_smul' := fun r a => Linear.comp_smul _ _ _ _ _ _ }
  have hf : Function.Bijective f := (Function.bijective_iff_existsUnique f).2 fun g => by
    obtain ⟨e, he, hu⟩ := key g
    exact ⟨.op e, he, fun a ha => congrArg MulOpposite.op (hu a.unop ha)⟩
  have h : IsHamiltonianReduction k Sᵐᵒᵖ φ ψ := by
    refine ⟨hφ, hψ, LinearEquiv.ofBijective f hf, fun a b h => ⟨fun ⟨e, he, he'⟩ => ?_, fun h' =>
      ⟨⟨b.unop.1, b.unop.2.1, b.unop.2.2⟩, rfl, ?_⟩⟩⟩
    · have hb : e.hom = b.unop.1 := congrArg Subtype.val ((key _).unique (y₁ :=
        ⟨e.hom, e.left_act_hom, e.right_act_hom⟩) he rfl)
      rw [← he', hb]
      exact Category.assoc _ _ _
    · rw [h']
      exact Category.assoc _ _ _
  exact h.iff_nonempty_algEquiv

end Bimod
