import Canon.CobordismGeneral.Generation.Proofs.Configuration.CubeCorner
import Canon.CobordismGeneral.Values.Proofs.Cap.Supplies
import Canon.CobordismGeneral.Values.Proofs.Configuration.Boundary
import Canon.CobordismGeneral.Values.Proofs.ObjectsPairs.HalfSides

/-!
# Pairs with a universal cap on the cube times the corner are objects

The cap of a dimension lives on the corner times the cube of the earlier directions, with boundary
the boundary of the corner together with the ends of the cube.  Its sides are those of the corner
with the same ends.  Universal caps are their left sides, so, given the maps of the sides into the
two halves, pairs of a theory without critical points and a universal cap are objects.

## Main results

* `CobordismGeneral.Values.isWeakEquivalence_cubeCapPairs_of_sides`
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HigherBord CobordismLow
open CobordismLow.Local (part part_mono Sub.homOfLE capPairs pairCorner cornerLeft cornerLeft_le
  cornerSides cornerSides_le cornerBoundary cornerBoundary_le)
open CobordismLow.Slices (elementMap)
open Canon (mapSpace componentsSubcomplex componentsLift)
open CobordismGeneral.Slices (forgetLast slicedType regularMap labelledPoint)
open CobordismGeneral.Generation (filtration cubeWith cubeWith_mono cubeCorner cubeCornerBoundary
  cubeCornerBoundary_le)

noncomputable section

namespace CobordismGeneral.Values

variable {n : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 2)}

/-- The sides of the corner with the ends of the cube lie in its boundary. -/
theorem cubeSides_le_cubeCornerBoundary :
    cubeWith n pairCorner cornerSides ≤ cubeCornerBoundary n :=
  cubeWith_mono n cornerSides_le

/-- **Pairs with a universal cap are objects.**  Let the sides `S` of the cap be its left sides
and a right side `R` glued along `E`, seen in the two halves and the overlap by `l`, `r`, `w`,
giving the boundary `v` of the cap up to homotopy.  If the theories on the upper half are the
components `U'` of their pairs, and these hold the right sides of universal caps over lower
halves, evaluation at the labelled point is a weak equivalence on the pairs of a theory without
critical points and a universal cap. -/
theorem isWeakEquivalence_cubeCapPairs_of_sides (hC : IsSymmetricMonoidalComplete C)
    (hd : HasDuals C)
    (hframed : ∀ D : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1),
      IsSymmetricMonoidalComplete D → HasDuals D →
        HigherCat.IsWeakEquivalence (PBordFrGamma.evalPoint (n + 1) D))
    {v : (part (cubeCornerBoundary n)).toDiagram ⟶ (filtration (n + 1) 0).toDiagram}
    (hj : Canon.IsWeakEquivalence (mapSpace.precomp
      (Sub.homOfLE (part_mono cubeSides_le_cubeCornerBoundary)) (Local.model C)))
    (hσ : Canon.IsWeakEquivalence (mapSpace.precomp
      (cubeSide (cornerLeft_le.trans (cornerSides_le.trans cornerBoundary_le)) n) (Local.model C)))
    {R E : Local.Diagram (n + 2)}
    {inR : R ⟶ (part (cubeWith n pairCorner cornerSides)).toDiagram}
    {ends : E ⟶ (part (cubeWith n pairCorner cornerLeft)).toDiagram} {ιE : E ⟶ R} [Mono ιE]
    (sides : IsPushout ends ιE (Sub.homOfLE (part_mono (cubeWith_mono n cornerLeft_le))) inR)
    {l : (part (cubeWith n pairCorner cornerLeft)).toDiagram ⟶ halfDiagram n (-1)}
    {r : R ⟶ halfDiagram n 1} {w : E ⟶ overlapDiagram n}
    (hl : ends ≫ l = w ≫ Functor.whiskerLeft (forgetLast (n + 1))
      (Sub.homOfLE (overlapSub_le (n := n) (ε := -1))))
    (hr : w ≫ Functor.whiskerLeft (forgetLast (n + 1))
      (Sub.homOfLE (overlapSub_le (n := n) (ε := 1))) = ιE ≫ r)
    {g : (part (cubeWith n pairCorner cornerSides)).toDiagram ⟶
      forgetLast (n + 1) ⋙ Opens.fieldBord (slicedType (n + 1))}
    (hgL : Sub.homOfLE (part_mono (cubeWith_mono n cornerLeft_le)) ≫ g =
      l ≫ Functor.whiskerLeft (forgetLast (n + 1)) (halfSub n (-1)).ι)
    (hgR : inR ≫ g = r ≫ Functor.whiskerLeft (forgetLast (n + 1)) (halfSub n 1).ι)
    (hhom : Canon.IsHomotopic
      (mapSpace.precomp (Sub.homOfLE (part_mono cubeSides_le_cubeCornerBoundary) ≫ v)
        (Local.model C))
      (mapSpace.precomp (g ≫ regularMap (n + 1)) (Local.model C)))
    (hidle : ∀ z, SSet.π₀.mk ((mapSpace.precomp
      (cubeSide (cornerLeft_le.trans (cornerSides_le.trans cornerBoundary_le)) n ≫ l)
        (Local.model C)).app (op ⦋0⦌) z) ∈ leftSideClasses hC)
    (U' : Set (SSet.π₀ (pullback (mapSpace.precomp w (Local.model C))
      (mapSpace.precomp ιE (Local.model C)) : SSet.{0})))
    (hP : ∃ h, Canon.IsWeakEquivalence (componentsLift U' (pairsMap hr (Local.model C)) h))
    (hgood : ∀ (z : (mapSpace (halfDiagram n (-1)) (Local.model C)) _⦋0⦌)
      (b : (mapSpace (part (cubeCorner n)).toDiagram (Local.model C)) _⦋0⦌)
      (y : (pullback (mapSpace.precomp w (Local.model C))
        (mapSpace.precomp ιE (Local.model C)) : SSet.{0}) _⦋0⦌),
      SSet.π₀.mk b ∈
        presentedCaps (B := (part (cubeCorner n)).toDiagram) hC (cubeAll pairCorner n) →
      (mapSpace.precomp (Sub.homOfLE (part_mono (cubeWith_mono n cornerLeft_le)) ≫
          Sub.homOfLE (part_mono cubeSides_le_cubeCornerBoundary) ≫
            Sub.homOfLE (part_mono (cubeCornerBoundary_le n))) (Local.model C)).app (op ⦋0⦌) b =
        (mapSpace.precomp l (Local.model C)).app (op ⦋0⦌) z →
      (pullback.fst (mapSpace.precomp w (Local.model C))
        (mapSpace.precomp ιE (Local.model C))).app (op ⦋0⦌) y =
        (restrictOverlap n (-1) (Local.model C)).app (op ⦋0⦌) z →
      (pullback.snd (mapSpace.precomp w (Local.model C))
        (mapSpace.precomp ιE (Local.model C))).app (op ⦋0⦌) y =
        (mapSpace.precomp (inR ≫ Sub.homOfLE (part_mono cubeSides_le_cubeCornerBoundary) ≫
          Sub.homOfLE (part_mono (cubeCornerBoundary_le n))) (Local.model C)).app (op ⦋0⦌) b →
      SSet.π₀.mk y ∈ U') :
    Canon.IsWeakEquivalence
      ((capPairs (mapSpace.precomp v (Local.model C))
        (mapSpace.precomp (Sub.homOfLE (part_mono (cubeCornerBoundary_le n))) (Local.model C))
          (presentedCaps (B := (part (cubeCorner n)).toDiagram) hC (cubeAll pairCorner n))).ι ≫
            pullback.fst _ _ ≫
        mapSpace.precomp (elementMap (labelledPoint (n + 1))) (Local.model C)) := by
  refine isWeakEquivalence_capPairs_of_sides hC hd hframed hj sides hl hr hgL hgR hhom
    (presentedCaps (B := (part (cubeCorner n)).toDiagram) hC (cubeAll pairCorner n))
    (exists_isWeakEquivalence_presentedCaps_of_sides hC hd.2 (cubeAll pairCorner n) hσ ?_)
    (fun z ↦ π₀_mk_mem_preimage_leftSideClasses hC l z (hidle z)) U' hP hgood
  refine (Canon.mapSpace.precomp_comp _ _ _).symm.trans
    (Eq.trans (congrArg (mapSpace.precomp · (Local.model C)) ?_)
      (Canon.mapSpace.precomp_comp _ _ _))
  exact (congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (Local.Sub.homOfLE_comp _ _)).trans
    (Local.Sub.homOfLE_comp _ _))).trans (cubeSide_cubeAll _ n)

end CobordismGeneral.Values
