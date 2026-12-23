import Canon.CobordismLow.Powers.Proofs.Cotensor
import Canon.CobordismLow.Structured.Proofs.Local.Power
import Canon.HigherCat.MonoidalFun
import Canon.HigherCat.Truncation

/-!
# Powers of a three-fold target by grids

For a fibrant symmetric monoidal complete three-fold Segal space `Z` and a multi-index
`q = (r, s)`, the power of `Z` by the representable of `(0, s, r)`, cut down to its first two
directions, is a functor to bisimplicial spaces: at `(a, b)` it holds the commuting grids of `b`
by `s` cells of the second direction, with `r` steps of the third. These are the targets whose
undercategories make up the two-level lax coslice. The representable is not the globular walking
cell, which is a point as soon as its first entry is zero.

## Main definitions

* `FusionFieldTheory.CosliceTwo.gridIndex`: the multi-index of a pair `(r, s)`.
* `FusionFieldTheory.CosliceTwo.representables`: the representables, functorially.
* `FusionFieldTheory.CosliceTwo.gridPower Z`: the powers, functorial in the pair.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite HigherCat

noncomputable section

namespace FusionFieldTheory.CosliceTwo

attribute [local instance] Functor.functorCategoryMonoidalClosed

/-- The entries of the index of a pair `(r, s)`: no steps, `s` steps and `r` steps. -/
def gridEntry : Fin 3 → ((Fin 2 → SimplexCategory) ⥤ SimplexCategory) :=
  ![(Functor.const _).obj ⦋0⦌, Pi.eval _ 1, Pi.eval _ 0]

/-- The index with `q 1` steps in the second and `q 0` steps in the third direction. -/
def gridIndex : (Fin 2 → SimplexCategory) ⥤ (Fin 3 → SimplexCategory) :=
  Functor.pi' gridEntry

/-- The representable multi-simplicial spaces, functorially in the index. -/
def representables : (Fin 3 → SimplexCategory) ⥤ Canon.MultiSimplicialSpace.{0} 3 :=
  yoneda ⋙ (Functor.whiskeringRight _ _ _).obj (Functor.const SimplexCategoryᵒᵖ)

/-- The representable of a pair as a diagram constant in the labels. -/
def gridShape : (Fin 2 → SimplexCategory) ⥤ Canon.GammaSpace.{0} 3 :=
  gridIndex ⋙ representables ⋙
    (Functor.whiskeringLeft _ _ _).obj (CategoryTheory.Prod.snd _ _)

/-- The first two directions of a diagram on the pointed form of the indices. -/
def firstTwo : Canon.GammaSpace.{0} 3 ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) :=
  Functor.curry ⋙ (Functor.whiskeringLeft _ _ _).obj HigherCat.Bridge.toCanonGamma ⋙
    (Functor.whiskeringRight _ _ _).obj (NUpleSimplicialSpace.truncation 2 1)

/-- **The powers by grids**, cut down to the first two directions. -/
def gridPower (Z : Canon.GammaSpace.{0} 3) :
    (Fin 2 → SimplexCategory)ᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) :=
  gridShape.op ⋙ MonoidalClosed.internalHom.flip.obj Z ⋙ firstTwo

/-- A power by a grid is the cotensor cut down to the first two directions. -/
theorem gridPower_obj (Z : Canon.GammaSpace.{0} 3) (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    (gridPower Z).obj q = firstTwo.obj
      (CobordismLow.Powers.cotensor Z (representables.obj (gridIndex.obj q.unop))) :=
  rfl

/-- The levels of the first two directions. -/
theorem firstTwo_obj (Z : Canon.GammaSpace.{0} 3) :
    firstTwo.obj Z =
      HigherCat.Bridge.ofGammaSpace Z ⋙ NUpleSimplicialSpace.truncation 2 1 :=
  rfl

/-- A line in the first two directions, followed by a zero, is the line at the appended index. -/
def sliceAppendZeroIso (i : Fin 2) (k : Fin 2 → SimplexCategory) :
    sliceFunctor i k ⋙ appendZeroFunctor 2 1 ≅
      sliceFunctor i.castSucc ((appendZeroFunctor 2 1).obj k) :=
  eqToIso (Functor.pi_ext _ _ fun j ↦ by fin_cases i <;> fin_cases j <;> rfl)

variable {Z : Canon.GammaSpace.{0} 3}

/-- The powers by grids of a fibrant symmetric monoidal complete three-fold Segal space are
targets. -/
theorem isTarget_gridPower (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
    (hZ' : Canon.IsInjectivelyFibrant Z) (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    CobordismLow.Local.IsTarget ((gridPower Z).obj q) := by
  have h := CobordismLow.Local.isTarget_ofGammaSpace_cotensor hZ hZ'
    (representables.obj (gridIndex.obj q.unop))
  refine ⟨fun d ↦ h.kan (d.1, (appendZeroFunctor 2 1).op.obj d.2),
    fun m k ↦ h.special m ((appendZeroFunctor 2 1).op.obj k), fun m i k ↦ ?_⟩
  exact (h.segal m i.castSucc ((appendZeroFunctor 2 1).obj k)).of_iso
    (Functor.isoWhiskerRight (NatIso.op (sliceAppendZeroIso i k)) _ ≪≫ Iso.refl _)

end FusionFieldTheory.CosliceTwo
