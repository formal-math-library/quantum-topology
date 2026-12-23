/-
The double loops at the regular algebra of a braided fusion category.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.Chains.LoopExists
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.Fibonacci.ArrowLoops
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.Fibonacci.CompactEndFunctor
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.Fibonacci.CompactEndPoint
import Canon.PrTensor.Presentation.Proofs.Invertible.Spaces

/-!
# The double loops at the regular algebra

Let `W` be the ind-completion of a braided fusion category `A`, an object of a presented 4-category
`D` of braided fusion categories. The regular algebra of `W` is an arrow from the unit to `W`. Its
double loops are `A`, in every space that contains the arrows from the unit to `W` fully faithfully.

* `FurtherNotions.exists_loopComparisons_regular`
-/

open CategoryTheory MonoidalCategory PrTensor HigherFusion HigherCat TensorCat
  HigherCat.NUpleSimplicialSpace BraidedDualizability.Objects FurtherProofs.TVRT
open Canon.Bridge.PrTensorCells (algBack)

noncomputable section

namespace FurtherNotions

/-- **The double loops at the regular algebra** of the ind-completion `W` of `A` are the category
`A`, in every space `X` that contains the arrows from the unit to `W` fully faithfully. -/
theorem exists_loopComparisons_regular {X : NUpleSimplicialSpace.{0} 3}
    (hX : IsCompleteNFoldSegal X) {S : SubBrTens ℂ} (hS : S.IsBrFus)
    {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 4} (P : BrTensPresentation S D) {W : S.Obj}
    {A : Type 1} [Category.{0} A] [IsIdempotentComplete A] [MonoidalCategory A]
    (I : A ⥤ W.1.carrier) [I.Monoidal] (hI : IsIndCompletion I) {u v : (D.obj (1 : ℕ)).Obj}
    (hu : IsUnitObj D u) (hv : IsEquivalentObj (D.obj (1 : ℕ)) (P.obj W) v)
    (i : (D.obj (1 : ℕ)).homSpace u v ⟶ X)
    (hi : ∀ f g, IsDwyerKanEquivalence (homSpaceMap i f g)) :
    ∃ (x : X.Obj) (B : Type) (_ : Category.{0} B) (_ : MonoidalCategory B) (_ : BraidedCategory B)
      (R : B ⥤ A), Nonempty (GridComparisons X x B) ∧ R.IsEquivalence ∧
        Nonempty (R.obj (𝟙_ B) ≅ 𝟙_ A) := by
  let p : S.One ⟨BrTensCat.vect ℂ, S.obj_vect⟩ W := ⟨algBack (point W.1), one_point hS W⟩
  obtain ⟨-, e, he⟩ := hu
  obtain ⟨x, hx⟩ := exists_obj_loopComparisons P.complete hX
    ((BraidedDualizability.Invertible.isEquivalentObj_unit_iff P.symmetricMonoidal P.complete
      P.obj_vect e u).1 (isEquivalentObj_symm he)) (isEquivalentObj_symm hv) i hi (P.one p)
  obtain ⟨B, _, _, _, ⟨c⟩⟩ := exists_loopComparisons (x := x) hX
  obtain ⟨c'⟩ := hx B c
  obtain ⟨G, _, hG⟩ := exists_compactEnd_functor hS P p c'.toEndComparisons
  obtain ⟨H, _, hH⟩ := exists_compactEnd_point I hI
  obtain ⟨j⟩ := hG _ hH
  exact ⟨x, B, _, _, _, (H ⋙ G).inv, ⟨c⟩, inferInstance,
    ⟨(H ⋙ G).inv.mapIso j.symm ≪≫ ((H ⋙ G).asEquivalence.unitIso.app _).symm⟩⟩

end FurtherNotions

end
