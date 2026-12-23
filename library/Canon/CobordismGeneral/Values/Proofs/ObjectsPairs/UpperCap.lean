import Canon.CobordismGeneral.Values.Proofs.Hemispheres.UpperTilt
import Canon.CobordismGeneral.Values.Proofs.ObjectsPairs.UpperHalf
import Canon.CobordismGeneral.Values.Proofs.Pairs.Reversed
import Canon.CobordismGeneral.Values.Proofs.Reverse.Cells

/-!
# The upper half and the reversed cap

The cap of one dimension less, read backwards in the last of its directions, is the cap of the
upper half.  So, when framed theories in the reversed truncation are pairs with a chosen cap,
theories on the upper half are pairs of a theory on the overlap and the cell of such a cap moved
to the right side.

## Main definitions

* `CobordismGeneral.Values.reversedCapClasses`: the chosen caps, read backwards.

## Main results

* `CobordismGeneral.Values.exists_isWeakEquivalence_upperPairs_reversed`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat HigherBord Canon.Bordism
  CobordismLow
open Canon (mapSpace componentsLift)
open CobordismLow.Local (part boundary corep)
open CobordismGeneral.Slices (forgetLast)

noncomputable section

namespace CobordismGeneral.Values

variable {n : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 2)} {O B : Local.Diagram (n + 1)}

/-- The chosen caps of the reversed truncation, read backwards in the truncation. -/
abbrev reversedCapClasses
    (U : Set (SSet.π₀ (mapSpace B (Local.model ((revTarget (Fin.last n)).obj
      (C ⋙ NUpleSimplicialSpace.truncation (n + 1) 1)))))) :
    Set (SSet.π₀ (mapSpace (revIndex (Fin.last n) ⋙ B)
      (Local.model (C ⋙ NUpleSimplicialSpace.truncation (n + 1) 1)))) :=
  SSet.mapπ₀ (revReading (Fin.last n) _ B) ⁻¹' U

/-- **The upper half from the reversed cap.**  Let framed theories in the truncation read
backwards in its last direction be pairs with a cap `c` in `U`, made of its boundary and a cell,
and let `Hr` be a path with boundary `Hw` in the overlap from the right side `r` to the tilt of
the upper hemisphere of the cell of the cap read backwards.  Then restriction is a weak
equivalence from theories on the upper half onto the components `upperClasses`. -/
theorem exists_isWeakEquivalence_upperPairs_reversed (hC : IsSymmetricMonoidalComplete C)
    {v : O ⟶ (regularFrames n).toDiagram} {i : O ⟶ B} [Mono i]
    {c : B ⟶ Opens.fieldBord (frameType (n + 1) (n + 1))} {hc : v ≫ (regularFrames n).ι = i ≫ c}
    {U : Set (SSet.π₀ (mapSpace B (Local.model ((revTarget (Fin.last n)).obj
      (C ⋙ NUpleSimplicialSpace.truncation (n + 1) 1)))))}
    (hP : IsPairsForm hc U) (hd : HasDuals C) (hn : 0 < n)
    (hlow : ∀ D : SegalGamma ⥤ NUpleSimplicialSpace.{0} n, IsSymmetricMonoidalComplete D →
      HasDuals D → HigherCat.IsWeakEquivalence (PBordFrGamma.evalPoint n D))
    (hframed : ∀ D : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1),
      IsSymmetricMonoidalComplete D → HasDuals D →
        HigherCat.IsWeakEquivalence (PBordFrGamma.evalPoint (n + 1) D))
    {m : ℕ} {q : Fin (n + 1) → SimplexCategory}
    {e : (part (boundary m q)).toDiagram ⟶ O} {k : corep (Local.Index.mk m q) ⟶ B}
    (sq : IsPushout e (part (boundary m q)).ι i k)
    {Hw : (forgetLast (n + 1) ⋙ (part (boundary m q)).toDiagram) ⋙
      tensorRight (Δ[1] : SSet.{0}) ⟶ overlapDiagram n}
    {w : forgetLast (n + 1) ⋙ (part (boundary m q)).toDiagram ⟶ overlapDiagram n}
    (hw₀ : ∀ d, SSet.ι₀ ≫ Hw.app d = w.app d)
    (hw₁ : ∀ d, SSet.ι₁ ≫ Hw.app d = (Functor.whiskerLeft (forgetLast (n + 1))
      ((revCellBoundary (Fin.last n) m q).inv ≫ Functor.whiskerLeft (revIndex (Fin.last n)) e) ≫
        Functor.whiskerLeft (forgetLast (n + 1)) (revCapBoundary (Fin.last n) v) ≫
          Functor.whiskerLeft (forgetLast (n + 1)) (upperOverlapTilt n)).app d)
    (Hr : (forgetLast (n + 1) ⋙ corep (Local.Index.mk m q)) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
      halfDiagram n 1)
    (hH : Hw ≫ Functor.whiskerLeft (forgetLast (n + 1))
        (Local.Sub.homOfLE (overlapSub_le (n := n) (ε := 1))) =
      Functor.whiskerRight (Functor.whiskerLeft (forgetLast (n + 1)) (part (boundary m q)).ι) _ ≫
        Hr)
    {r : forgetLast (n + 1) ⋙ corep (Local.Index.mk m q) ⟶ halfDiagram n 1}
    (hr₀ : ∀ d, SSet.ι₀ ≫ Hr.app d = r.app d)
    (hr₁ : ∀ d, SSet.ι₁ ≫ Hr.app d = (Functor.whiskerLeft (forgetLast (n + 1))
        ((revCell (Fin.last n) (Local.Index.mk m q)).inv ≫
          Functor.whiskerLeft (revIndex (Fin.last n)) k) ≫
      Functor.whiskerLeft (forgetLast (n + 1)) (revCap (Fin.last n) c) ≫
        Functor.whiskerLeft (forgetLast (n + 1)) (upperTilt n)).app d)
    (hr : w ≫ Functor.whiskerLeft (forgetLast (n + 1))
        (Local.Sub.homOfLE (overlapSub_le (n := n) (ε := 1))) =
      Functor.whiskerLeft (forgetLast (n + 1)) (part (boundary m q)).ι ≫ r) :
    ∃ h, Canon.IsWeakEquivalence (componentsLift
      (upperClasses (isPushout_revCell (Fin.last n) sq)
        (Functor.whiskerLeft (forgetLast (n + 1)) (revCapBoundary (Fin.last n) v) ≫
          Functor.whiskerLeft (forgetLast (n + 1)) (upperOverlapTilt n)) Hw w
        (reversedCapClasses U)) (pairsMap hr (Local.model C)) h) := by
  have : Mono (Functor.whiskerLeft (revIndex (Fin.last n)) i) :=
    Canon.mono_whiskerLeft (F := revIndex (Fin.last n)) i inferInstance
  exact exists_isWeakEquivalence_upperPairs hC (isPushout_revCell (Fin.last n) sq) Hw hw₀ hw₁ _
    (hP.reverse (Fin.last n) (Slices.isSymmetricMonoidalComplete_truncation hC))
    ((Functor.whiskerLeft_comp (forgetLast (n + 1)) _ _).symm.trans
      ((congrArg (Functor.whiskerLeft (forgetLast (n + 1))) upperOverlapTilt_ι.symm).trans
        (Functor.whiskerLeft_comp (forgetLast (n + 1)) _ _)))
    (isWeakEquivalence_precomp_forgetLast_upperTilt hC)
    (isWeakEquivalence_precomp_forgetLast_upperOverlapTilt hn hlow hframed hC hd) rfl
    Hr hH hr₀ hr₁ hr

end CobordismGeneral.Values
