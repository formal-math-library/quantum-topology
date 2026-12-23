/-
Homotopies to the rows of lines which carry units into units.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.LegLoops

/-!
# Homotopies to rows

Let two maps of lines to the values of a hub send units to units, and let the units of the source
and of the hub be contractible.  If the maps are homotopic and the loops at the leg of units are
connected, one homotopy joins them which carries units into units.

## Main results

* `FusionFieldTheory.CosliceTwo.exists_hubRowsHomotopy`: **the homotopy.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace
open CartesianMonoidalCategory (toUnit)
open FusionFieldTheory.Converse (LoopsConnected)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable {Up Xp : NUpleSimplicialSpace.{0} 2} {uP : Up ⟶ Xp} [IsSplitMono uP]
  {U X : NUpleSimplicialSpace.{0} 3} (u : U ⟶ X)

/-- **The homotopy**: homotopic values carrying units into units are joined by a homotopy which
carries units into units. -/
theorem exists_hubRowsHomotopy (kU : ∀ K, SSet.KanComplex (U.obj K))
    (kX : ∀ K, SSet.KanComplex (X.obj K)) (hY : Canon.IsInjectivelyFibrant (hubPairs u))
    (hL : ∀ w : (U.curry _⦋1⦌).Obj, LoopsConnected (relHom u).core (objMap (relUnit u) w))
    (hV : Canon.IsInjectivelyFibrant (unitLineDiagram (truncated U)))
    (cV : ∀ a, HigherCat.IsWeakEquivalence
      (toUnit (((truncated U).curry _⦋1⦌).obj (op (lineLevel a)))))
    (cP : ∀ a, HigherCat.IsWeakEquivalence (toUnit ((Up.curry _⦋1⦌).obj (op (lineLevel a)))))
    (w₀ : ((Up.curry _⦋1⦌).obj (op (lineLevel ⦋0⦌))) _⦋0⦌)
    {R R' : lineDiagram uP ⟶ values (hubPairs u)}
    {r r' : unitLineDiagram Up ⟶ unitLineDiagram (truncated U)}
    (hR : unitLines uP ≫ R = r ≫ unitLines (truncatedMap u) ≫ hubRows u)
    (hR' : unitLines uP ≫ R' = r' ≫ unitLines (truncatedMap u) ≫ hubRows u)
    (h : SameClass R R') :
    ∃ (H : lineDiagram uP ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ values (hubPairs u))
      (K : unitLineDiagram Up ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ unitLineDiagram (truncated U)),
      Functor.whiskerRight (unitLines uP) (tensorRight (Δ[1] : SSet.{0})) ≫ H =
          K ≫ unitLines (truncatedMap u) ≫ hubRows u ∧
        (∀ n, SSet.ι₀ ≫ H.app n = R.app n) ∧ (∀ n, SSet.ι₁ ≫ H.app n = R'.app n) ∧
        (∀ n, SSet.ι₀ ≫ K.app n = r.app n) ∧ ∀ n, SSet.ι₁ ≫ K.app n = r'.app n := by
  have := mono_unitLines (u := uP)
  let C : SimplexCategoryᵒᵖ ⥤ SSet.{0} := Canon.mapSpace.corep (op ⦋0⦌)
  have hs : ∀ n, Subsingleton (op ⦋0⦌ ⟶ n) := fun n ↦
    ⟨fun f g ↦ Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)⟩
  let u₀ : C ⟶ unitLineDiagram Up := toUnit C ≫ unitPoint w₀
  have : ∀ n, IsIso (toUnit (C.obj n)) := fun n ↦ by
    exact @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun m ↦ (isIso_iff_bijective _).2
      ⟨fun x y _ ↦ (hs n).allEq x y, fun y ↦ ⟨(SimplexCategory.const n.unop ⦋0⦌ 0).op, rfl⟩⟩
  have : Mono u₀ := (NatTrans.mono_iff_mono_app _).2 fun n ↦ by
    exact (NatTrans.mono_iff_mono_app _).2 fun m ↦ (CategoryTheory.mono_iff_injective _).2
      fun x y _ ↦ (hs n).allEq x y
  have hu₀ : Canon.IsLevelwiseWeakEquivalence u₀ := fun n ↦ by
    refine (Bridge.isWeakEquivalence_iff _).2 (IsWeakEquivalence.of_comp_right
      (g := toUnit ((unitLineDiagram Up).obj n)) (cP n.unop) ?_)
    rw [CartesianMonoidalCategory.toUnit_unique (u₀.app n ≫ _) (toUnit _)]
    exact isWeakEquivalence_of_isIso _
  exact exists_homotopy_carrying_part (isInjectivelyFibrant_values hY) hV
    (fun n ↦ (Bridge.isWeakEquivalence_iff _).2 (cV n.unop)) (unitLines uP) u₀ hu₀
    (unitLines (truncatedMap u) ≫ hubRows u) hR hR' h
    (exists_legLoopsHomotopy u kU kX hY hL)

end FusionFieldTheory.CosliceTwo
