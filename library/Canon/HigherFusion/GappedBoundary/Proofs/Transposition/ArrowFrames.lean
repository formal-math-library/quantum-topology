/-
Compositions of arrows read in the homotopy bicategory.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.ThreeCells.UnitSections
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.Arrows
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.Framed
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.Tetrahedron

/-!
# Compositions of arrows in the homotopy bicategory

The compositions of arrows of a complete fold Segal space are read in its homotopy bicategory by
the comparisons at witnesses; associativity is read as the associator and identity arrows at
based paths as identity 1-morphisms.

* `HigherFusion.arrowFrame`, `HigherFusion.isFramed_tripleAssoc`: the reading.
* `HigherFusion.nonempty_pathArrow_iso_id`: identities.
-/

universe v

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  BraidedDualizability.Reading BraidedDualizability.ThreeCells
open scoped Bicategory

noncomputable section

namespace HigherFusion

variable {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 3)} (hX : IsCompleteNFoldSegal X)
  {x y z w : X.Obj}

/-- The arrows as 1-morphisms of the homotopy bicategory. -/
abbrev arrowHom (x y : X.Obj) : hoCat (X.homSpace x y) ⥤
    (markedObj (n := n + 1) hX x ⟶ markedObj (n := n + 1) hX y) := markedHom (n := n + 1) hX x y

/-- **Compositions of arrows are read in the homotopy bicategory.** -/
def arrowFrame (x y z : X.Obj) :
    (arrowSpan hX x y z).Frame (arrowHom hX x y) (arrowHom hX y z) (arrowHom hX x z) :=
  CompSpan.Frame.ofWitness (n := n) (P := @NUpleSimplicialSpace.compSpace (n + 1 + 1) X x y z)
    (α := @NUpleSimplicialSpace.compFirst (n + 1 + 1) X x y z)
    (β := @NUpleSimplicialSpace.compSecond (n + 1 + 1) X x y z)
    (γ := @NUpleSimplicialSpace.compComposite (n + 1 + 1) X x y z)
    (FA := markedHom (n := n + 1) hX x y) (FB := markedHom (n := n + 1) hX y z)
    (FD := markedHom (n := n + 1) hX x z) (isPairSpan_comp (n := n + 1) hX x y z)
    (fun {t a b d} => @namedCompIso (n + 1) X hX x y z a b d t)
    (fun {t t' a a' b b' d d'} => @markedHom_map_named (n + 1) X hX x y z a a' b b' d d' t t')

/-- **Associativity is read as the associator.** -/
theorem isFramed_tripleAssoc (x y z w : X.Obj) :
    (tripleAssoc hX x y z w).IsFramed (arrowFrame hX x y z) (arrowFrame hX x y w)
      (arrowFrame hX x z w) (arrowFrame hX y z w) :=
  CompSpan.Assoc.isFramed_of_witness (n := n)
    (T := @NUpleSimplicialSpace.tripleSpace (n + 1 + 1) X x y z w)
    (f₃ := @NUpleSimplicialSpace.tripleFace₃ (n + 1 + 1) X x y z w)
    (f₂ := @NUpleSimplicialSpace.tripleFace₂ (n + 1 + 1) X x y z w)
    (f₁ := @NUpleSimplicialSpace.tripleFace₁ (n + 1 + 1) X x y z w)
    (f₀ := @NUpleSimplicialSpace.tripleFace₀ (n + 1 + 1) X x y z w)
    (e₁ := @NUpleSimplicialSpace.tripleFace_first (n + 1 + 1) X x y z w)
    (e₂ := @NUpleSimplicialSpace.tripleFace_right (n + 1 + 1) X x y z w)
    (e₃ := (@NUpleSimplicialSpace.tripleFace_second (n + 1 + 1) X x y z w).symm)
    (e₄ := @NUpleSimplicialSpace.tripleFace_left (n + 1 + 1) X x y z w)
    (e₅ := (@NUpleSimplicialSpace.tripleFace_third (n + 1 + 1) X x y z w).symm)
    (e₆ := @NUpleSimplicialSpace.tripleFace_total (n + 1 + 1) X x y z w)
    (arrowFrame hX x y z) (arrowFrame hX x y w)
    (arrowFrame hX x z w) (arrowFrame hX y z w)
    (fun t {f g q p r c} => @namedCompIso_associator (n + 1) X hX x y z w t f g q p r c)

/-- The identity arrow at a based path is read as the identity 1-morphism. -/
theorem nonempty_pathArrow_iso_id (y : X.Obj) (p : (pathsTo X y).Obj) :
    Nonempty ((arrowHom hX y y).obj (hoCat.mk (objMap (pathArrow X y) p)) ≅ 𝟙 _) := by
  have hL := isNFoldSegal_pathsTo hX.1 y
  have hw := isWeakEquivalence_toPoint_pathsTo (X := X) y
  obtain ⟨-, -, ⟨c⟩, -⟩ := trivial_homSpace_of_contractible (n := n) hL hw p
    (objMap (startPath X y y) (X.idHom y))
  have := isIso_homMk_of_contractible (n := n) hL hw c.as
  obtain ⟨j⟩ := nonempty_iso_id_markedHom_idHom (n := n + 1) hX y
  exact ⟨(arrowHom hX y y).mapIso ((hoCat.map (pathArrow X y)).mapIso
    (@asIso _ _ _ _ (hoCat.homMk c.as) this) ≪≫
    eqToIso (congrArg hoCat.mk (objMap_pathArrow_idHom y))) ≪≫ j⟩

instance (x y : X.Obj) : (arrowHom hX x y).Full := full_markedHom (n := n + 1) hX x y

instance (x y : X.Obj) : (arrowHom hX x y).Faithful := faithful_markedHom (n := n + 1) hX x y

end HigherFusion

end
