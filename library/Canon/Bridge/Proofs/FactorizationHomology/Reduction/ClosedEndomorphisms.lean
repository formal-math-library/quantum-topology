/-
Endomorphisms at a closed surface as Hamiltonian reductions.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.Counit
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.Hamiltonian
import Canon.Other.Proofs.Lemmas.Category.HamiltonianReduction

/-!
# Endomorphisms at a closed surface

Endomorphisms that are the invariants of the reduction along a map and the counit, with their
products, are a Hamiltonian reduction, also after a fully faithful linear functor and along an
isomorphism of the algebras.

* `FactorizationHomology.Bridge.isInvariantAlgebra_end_of_functor`
* `FactorizationHomology.Bridge.exists_counit_isInvariantAlgebra_end`
-/

universe w v u uD uD'

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace FactorizationHomology.Bridge

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [HasCoequalizers A] [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorRight X)] [Preadditive A] [Linear k A]
  {D' : Type uD'} [Category.{v} D'] [Preadditive D'] [Linear k D']
  {D : Type uD} [Category.{v} D] [Preadditive D] [Linear k D]

/-- Reductions are carried along fully faithful linear functors. -/
theorem isInvariantAlgebra_end_of_functor {R B C : Mon A} {φ : R ⟶ B} {ψ : R ⟶ C}
    (Φ : D' ⥤ D) [Φ.Additive] [Φ.Linear k] [Φ.Full] [Φ.Faithful] {X : D'} {Y : D}
    (i : Φ.obj X ≅ Y) (h : Bimod.IsInvariantAlgebra k (End X)ᵐᵒᵖ φ ψ) :
    Bimod.IsInvariantAlgebra k (End Y)ᵐᵒᵖ φ ψ := by
  refine isInvariantAlgebra_end_of_iso i ?_
  let g := (Functor.FullyFaithful.ofFullyFaithful Φ).mulEquivEnd X
  let l : End (Φ.obj X) ≃ₐ[k] End X := AlgEquiv.ofLinearEquiv
    { toFun := g.symm
      invFun := g
      left_inv := g.right_inv
      right_inv := g.left_inv
      map_add' := fun f h => g.injective (by
        rw [MulEquiv.apply_symm_apply]
        refine Eq.trans ?_ (Φ.map_add).symm
        exact (congrArg₂ (· + ·) (g.apply_symm_apply f) (g.apply_symm_apply h)).symm)
      map_smul' := fun r f => g.injective (by
        rw [MulEquiv.apply_symm_apply, RingHom.id_apply]
        exact ((Φ.map_smul r _).trans (congrArg (r • ·) (g.apply_symm_apply f))).symm) }
    g.symm.map_one g.symm.map_mul
  obtain ⟨e, he⟩ := h
  exact ⟨(AlgEquiv.op l).toLinearEquiv.trans e, fun a b z => (he _ _ z).trans
    (iff_of_eq (congrArg (fun t => z = e t) (map_mul (AlgEquiv.op l) a b).symm))⟩

variable [BraidedCategory A] [∀ X : A, (tensorLeft X).IsLeftAdjoint]
  (F : BraidedCategory.CoendAlgebra A) {B B' : Mon A}
  {μB : (coendToOther F).toMon ⟶ B} (φB : B ≅ B') {μB' : F.toMon ⟶ B'}
  (hφB : μB ≫ φB.hom = μB')
  {X : D'} (φ : End X ≃ₗ[k]
    (𝟙_ A ⟶ (Canon.reductionBimodule μB (coendToOther F).counit).X))
  (hφ : ∀ f g, Canon.IsReductionProduct μB (coendToOther F).counit (φ f) (φ g) (φ (f * g)))
  (Φ : D' ⥤ D) [Φ.Additive] [Φ.Linear k] [Φ.Full] [Φ.Faithful] {Y : D} (i : Φ.obj X ≅ Y)

include φB hφB hφ Φ i in
/-- The endomorphisms at a closed surface are the reduction along the moment map and the only
counit. -/
theorem exists_counit_isInvariantAlgebra_end :
    ∃ ε : F.toMon ⟶ Mon.trivial A,
      (∀ ε' : F.toMon ⟶ Mon.trivial A,
        (∀ (V : A) [HasRightDual V], F.ι V ≫ ε'.hom = ε_ V (Vᘁ : A)) ↔ ε' = ε) ∧
      Bimod.IsInvariantAlgebra k (End Y)ᵐᵒᵖ μB' ε := by
  obtain ⟨ε, hε⟩ := exists_forall_counit_iff F
  have h : (coendToOther F).counit = ε :=
    (hε _).1 fun V _ => (coendToOther F).ι_counitHom V
  refine ⟨ε, hε, isInvariantAlgebra_end_of_functor Φ i ?_⟩
  refine isInvariantAlgebra_of_iso φB (Iso.refl _) hφB ((Category.comp_id _).trans h) ?_
  exact isInvariantAlgebra_of_products φ fun f g z =>
    ⟨fun w => w.unique (hφ f g), fun e => e ▸ hφ f g⟩

end FactorizationHomology.Bridge

end
