/-
The pairing drawing in a modular category.
-/
import Canon.Bridge.Proofs.TensorCat.RibbonFusion
import Canon.Homfly.GraphBasis.Proofs.Count.RingPairing
import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# The pairing drawings separate the fillings

In a modular category, fillings with loops round the holes, in the colours of a list of the simple
objects, are independent as soon as they are told apart by the values of the pairing drawings.

## Main results

* `SkeinStructure.GraphBasis.eq_zero_of_forall_sum_eval_pairingDiagram`
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits RibbonDiagramB

namespace SkeinStructure.GraphBasis

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **A combination of fillings all of whose pairing drawings have value zero is zero.** -/
theorem eq_zero_of_forall_sum_eval_pairingDiagram (hmod : TensorCat.IsModular k θ)
    (hS : ∀ X : C, Simple X → IsSimpleObject k X) {ι : Type*} [Fintype ι] {V : ι → C}
    (e : ι ≃ TensorCat.SimpleClass C) (he : ∀ i, Nonempty ((e i).out ≅ V i))
    {R : FreeMonoidalCategory (C × Bool)} {n : ℕ}
    (f : ∀ a : Fin n → ι, 𝟙_ C ⟶ obj R ⊗ lowerLoops n fun i => V (a i))
    (hf : ∀ (b : Fin n → ι) (g : obj R ⊗ upperLoops n (fun i => V (b i)) ⟶ 𝟙_ C),
      ∑ a, eval θ (pairingDiagram R (loopPairs n (fun i => V (a i)) fun i => V (b i))
        (f a ≫ obj R ◁ eqToHom (obj_lowerRow_loopPairs n _ _).symm)
        (obj R ◁ eqToHom (obj_upperRow_loopPairs n _ _) ≫ g)) = 0) (a : Fin n → ι) :
    f a = 0 := by
  have hF : TensorCat.IsFusion k C := hmod.1.1
  obtain ⟨ab, rfl⟩ := hF.abelian
  have := hF.monoidalPreadditiveB
  have : MonoidalLinear k C := hF.monoidalLinear
  obtain ⟨rigid⟩ := hF.rigid
  let : RigidCategory C :=
    { toRightRigidCategory := ‹RightRigidCategory C›
      toLeftRigidCategory := rigid.toLeftRigidCategory }
  let := TensorCat.toOtherRibbonCategory θ hmod.1.2
  have : Canon.IsModularCategory k C := hmod.toOtherModular k
  have : ∀ s : Canon.SimpleClass C, Canon.HasScalarEnd_o k s.rep := fun s =>
    TensorCat.hasScalarEnd_other k (hS s.rep inferInstance)
  have : Finite (Canon.SimpleClass C) := Canon.IsMultifusionCategory.finite_simpleClass (k := k)
  let _ : Fintype (Canon.SimpleClass C) := Fintype.ofFinite _
  refine eq_zero_of_forall_sum_pairing k (e.trans TensorCat.otherSimpleClassEquiv.symm)
    (fun i => (he i).some.symm) f (fun b g => (Finset.sum_congr rfl fun c _ => ?_).trans (hf b g)) a
  simp [eval_pairingDiagram, ringsMap_loopPairs]

end SkeinStructure.GraphBasis

end
