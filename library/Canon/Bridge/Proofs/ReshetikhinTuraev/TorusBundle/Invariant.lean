import Canon.Bridge.Proofs.ReshetikhinTuraev.ClosedInvariant
import Canon.Bridge.Proofs.ReshetikhinTuraev.TorusBundle.MonodromyValue
import Canon.Other.Proofs.QuantumInvariant.WRT.Manifold

/-!
# The invariants of the manifolds of necklaces

For a modular category over `ℂ` and a square root of its dimension, the Reshetikhin–Turaev
invariant of a manifold presented by a necklace is a function of the monodromy of the necklace,
which is equal on matrices with equal invariants of Rademacher and conjugate reductions.

## Main results

* `ReshetikhinTuraev.exists_monodromyInvariant`: the function.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits
open scoped Manifold ContDiff MatrixGroups

universe v u

namespace ReshetikhinTuraev

open Canon in
/-- **The invariant of the manifold of a necklace.** -/
theorem exists_monodromyInvariant {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
    (hmod : TensorCat.IsModular ℂ θ) {D : ℂ} (hD : D ^ 2 = TensorCat.premodularDim ℂ θ) :
    ∃ F : SL(2, ℤ) → ℂ,
      (∀ (M : BordismB.ClosedOrientedManifold 3) (L : SpatialFramedLink) (m : ℕ)
        (a : Fin (2 * (m + 1)) → ℤ) (ε δ : ℤ)
        (e : Fin (2 * (m + 1) + 1) ≃ Fin L.numComponents),
        L.IsNecklaceModel a ε δ e → ε * ε = 1 → δ * δ = 1 →
        Matrix.IsChainRegular (Fin.tail (a : Fin (2 * m + 1 + 1) → ℤ)) →
        2 < |Matrix.trace (necklaceWord a : Matrix (Fin 2) (Fin 2) ℤ)| →
        M.toOther.IsPresentedBy L →
        ∀ z, IsInvariant ℂ θ D M.carrier M.orientation z ↔ z = F (necklaceWord a)) ∧
      ∀ A B : SL(2, ℤ),
        Matrix.SpecialLinearGroup.rademacherPsi A = Matrix.SpecialLinearGroup.rademacherPsi B →
        (∀ n : ℕ, 2 ≤ n →
          IsConj (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod n)) A)
            (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod n)) B)) →
        F A = F B := by
  classical
  have hF : TensorCat.IsFusion ℂ C := hmod.1.1
  obtain ⟨a, rfl⟩ := hF.abelian
  have := hF.monoidalPreadditiveB
  have : MonoidalLinear ℂ C := hF.monoidalLinear
  obtain ⟨rigid⟩ := hF.rigid
  let : RigidCategory C :=
    { toRightRigidCategory := ‹RightRigidCategory C›
      toLeftRigidCategory := rigid.toLeftRigidCategory }
  let := TensorCat.toOtherRibbonCategory θ hmod.1.2
  have : Canon.IsModularCategory ℂ C := hmod.toOtherModular ℂ
  have := Canon.IsMultifusionCategory.finite_simpleClass (k := ℂ) (C := C)
  let : Fintype (Canon.SimpleClass C) := Fintype.ofFinite _
  have htw : TensorCat.otherTwist C = θ := Iso.ext (NatTrans.ext rfl)
  have hsimple : ∀ X : C, Simple X → IsSimpleObject ℂ X := fun X hX =>
    (isSimpleObject_iff_simple_of_isSemisimple ℂ X).2 hX
  have hdim : D ^ 2 = Canon.sphericalDim ℂ C := by
    rw [hD, TensorCat.otherSphericalDim_eq ℂ hmod.1.2 hmod.1]
  rw [← htw] at hmod ⊢
  obtain ⟨F, hval, heq⟩ := Canon.exists_monodromyValue ℂ C hdim
  refine ⟨F, fun M L m a ε δ e hL hε hδ ha htr hM z => ?_, heq⟩
  obtain ⟨N, hN, hNM⟩ := hM
  obtain ⟨d, hd⟩ := L.exists_isNumberedDiagram
  have hy : IsReshetikhinTuraevValue ℂ C D N.orientation
      (reshetikhinTuraevFormula ℂ C D L d hd.isComponentLabelled) :=
    ⟨hdim, L, _, d, hd.isComponentLabelled, hN, hd.representsFramed, rfl⟩
  rw [← Modular.linkValue_eq D hd.isComponentLabelled hd.representsFramed,
    hval L m a ε δ e hL hε hδ ha htr] at hy
  have hv : IsMultiplicativeReshetikhinTuraevValue ℂ C D M.toOther (F (necklaceWord a)) :=
    ⟨hdim, 1, fun _ => N, fun _ => _, (AreOrientedHomeomorphic.disjointUnion_empty N).trans hNM,
      fun _ => hy, by simp⟩
  rw [isInvariant_iff_multiplicativeValue hdim hmod hsimple M z]
  exact ⟨fun hz => IsMultiplicativeReshetikhinTuraevValue.unique (fun _ _ _ _ h hy hy' =>
    Modular.isReshetikhinTuraevValue_eq_of_areOrientedHomeomorphic h hy hy') hz hv,
    fun h => h ▸ hv⟩

end ReshetikhinTuraev

end
