import Canon.AlgebraicTopology.Spectrum.Symmetric.NonSymmetric
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.Data.Finite.Perm

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace FreeOfSequenceWidening

/-- `U ∘ G` evaluated in sets: level `n` of `U(GX)` is `Σₙ × Xₙ`, with `n! · |Xₙ|` elements. -/
theorem card_forget_freeOfSequence (X : ℕ → Type) (n : ℕ) :
    Nat.card ((SymmetricSequence.forget Type).obj
      ((SymmetricSequence.freeOfSequence Type).obj X) n) = n.factorial * Nat.card (X n) := by
  change Nat.card (((SymmetricSequence.freeOfSequence Type).obj X).obj ⟨n⟩) = _
  let e₁ : ((SymmetricSequence.freeOfSequence Type).obj X).obj ⟨n⟩ ≃
      Σ m : ℕ, Σ _ : (Fin m ≃ Fin n), X m :=
    (sigmaObjIso _ _ ≪≫ Types.coproductIso _).toEquiv.trans
      (Equiv.sigmaCongrRight fun m => (Types.coproductIso fun _ : Fin m ≃ Fin n => X m).toEquiv)
  let e₂ : (Σ m : ℕ, Σ _ : (Fin m ≃ Fin n), X m) ≃ Equiv.Perm (Fin n) × X n :=
    { toFun := fun ⟨m, σ, x⟩ => by
        obtain rfl : m = n := Fin.equiv_iff_eq.mp ⟨σ⟩
        exact (σ, x)
      invFun := fun p => ⟨n, p.1, p.2⟩
      left_inv := fun ⟨m, σ, x⟩ => by
        obtain rfl : m = n := Fin.equiv_iff_eq.mp ⟨σ⟩
        rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr (e₁.trans e₂), Nat.card_prod, Nat.card_perm, Nat.card_fin]

/-- `Type` is not equivalent to pointed simplicial sets: the point `Under.mk (𝟙 (𝟙_ SSet))` is
initial and terminal there, and an equivalence would carry it to a set that is both empty
(it maps to the empty set) and inhabited (the one-point set maps to it). -/
theorem not_nonempty_equivalence_pointedSSet : ¬ Nonempty (Type ≌ PointedSSet.{0}) := by
  rintro ⟨e⟩
  let P : PointedSSet.{0} := Under.mk (𝟙 (𝟙_ SSet.{0}))
  have hT : IsTerminal P := IsTerminal.ofUniqueHom
    (fun Y => Under.homMk (toUnit Y.right) (toUnit_unique _ _))
    (fun _ _ => Under.UnderMorphism.ext (toUnit_unique _ _))
  have hI : IsInitial P := Under.mkIdInitial
  let z : PUnit.{1} ⟶ e.inverse.obj P := e.toAdjunction.homEquiv _ _ (hT.from _)
  let f : e.inverse.obj P ⟶ PEmpty.{1} := (e.symm.toAdjunction.homEquiv _ _).symm (hI.to _)
  exact (f (z PUnit.unit)).elim

/-- The printed case: pointed simplicial sets have coproducts indexed by `Type 0`, so
`SymmetricSequence.freeOfSequence` is defined at the source's `M = S∗`. -/
theorem pointedSSet_hasCoproducts : HasCoproducts.{0} PointedSSet.{0} :=
  inferInstance

end FreeOfSequenceWidening
