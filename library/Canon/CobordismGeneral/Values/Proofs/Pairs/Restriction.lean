import Canon.CobordismLow.DimensionTwo.Proofs.Assembly.CapPairs
import Canon.CobordismLow.DimensionTwo.Proofs.Generation.AttachedEvaluation

/-!
# Theories as pairs of a theory without critical points and a universal cap

Let a cap be given on a diagram `T` with its boundary in a smaller diagram `N`.  If evaluation at a
vertex of `N` is a weak equivalence both on the maps out of `T` and on the pairs of a map out of
`N` and a cap in chosen components, and every map out of `T` puts the cap in these components,
then restriction is a weak equivalence from the maps out of `T` onto these pairs.  This is the
form in which a dimension is used by the next one.

## Main results

* `CobordismGeneral.Values.pairsMap`, `pairsRestriction`: the restriction, and into the pairs.
* `CobordismGeneral.Values.isWeakEquivalence_pairsRestriction`: it is a weak equivalence.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HomotopicalAlgebra CobordismLow
open CobordismLow.Local (capPairs)
open Canon (mapSpace componentsSubcomplex componentsLift)

noncomputable section

namespace CobordismGeneral.Values

variable {n : ℕ} {Z : Local.Diagram n} {O B N T : Local.Diagram n} {v : O ⟶ N} {i : O ⟶ B}
  {a : N ⟶ T} {c : B ⟶ T}

/-- The pair of a map out of `T`. -/
abbrev pairsMap (w : v ≫ a = i ≫ c) (Z : Local.Diagram n) :
    mapSpace T Z ⟶ pullback (mapSpace.precomp v Z) (mapSpace.precomp i Z) :=
  pullback.lift (mapSpace.precomp a Z) (mapSpace.precomp c Z)
    (by rw [← Canon.mapSpace.precomp_comp, w, Canon.mapSpace.precomp_comp])

/-- Restriction of a map out of `T` to `N` and to the cap lands in the pairs. -/
def pairsRestriction (w : v ≫ a = i ≫ c) (U : Set (SSet.π₀ (mapSpace B Z)))
    (hU : ∀ y : (mapSpace T Z) _⦋0⦌, SSet.π₀.mk ((mapSpace.precomp c Z).app (op ⦋0⦌) y) ∈ U) :
    mapSpace T Z ⟶ (capPairs (mapSpace.precomp v Z) (mapSpace.precomp i Z) U : SSet.{0}) :=
  componentsLift _ (pairsMap w Z)
    fun y ↦ by
      rw [Set.mem_preimage, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, pullback.lift_snd]
      exact hU y

/-- The pair of a map out of `T` has its restriction as first component. -/
theorem pairsRestriction_fst (w : v ≫ a = i ≫ c) (U : Set (SSet.π₀ (mapSpace B Z)))
    (hU : ∀ y : (mapSpace T Z) _⦋0⦌, SSet.π₀.mk ((mapSpace.precomp c Z).app (op ⦋0⦌) y) ∈ U) :
    pairsRestriction w U hU ≫
        (capPairs (mapSpace.precomp v Z) (mapSpace.precomp i Z) U).ι ≫ pullback.fst _ _ =
      mapSpace.precomp a Z := by
  rw [pairsRestriction, Canon.componentsLift_ι_assoc, pullback.lift_fst]

/-- **Theories as pairs.** When evaluation along `p` is a weak equivalence on the pairs and on the
maps out of `T`, all of whose caps are in the chosen components, restriction of these maps to
pairs is a weak equivalence. -/
theorem isWeakEquivalence_pairsRestriction (w : v ≫ a = i ≫ c)
    (U : Set (SSet.π₀ (mapSpace B Z)))
    (hU : ∀ y : (mapSpace T Z) _⦋0⦌, SSet.π₀.mk ((mapSpace.precomp c Z).app (op ⦋0⦌) y) ∈ U)
    {W : Local.Diagram n} (p : W ⟶ N)
    (hbase : Canon.IsWeakEquivalence
      ((capPairs (mapSpace.precomp v Z) (mapSpace.precomp i Z) U).ι ≫ pullback.fst _ _ ≫
        mapSpace.precomp p Z))
    (hT : Canon.IsWeakEquivalence (mapSpace.precomp (p ≫ a) Z)) :
    Canon.IsWeakEquivalence (pairsRestriction w U hU) := by
  have e : pairsRestriction w U hU ≫
      (capPairs (mapSpace.precomp v Z) (mapSpace.precomp i Z) U).ι ≫ pullback.fst _ _ ≫
        mapSpace.precomp p Z = mapSpace.precomp (p ≫ a) Z :=
    (Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ mapSpace.precomp p Z) ((Category.assoc _ _ _).trans
        (pairsRestriction_fst w U hU))).trans (Canon.mapSpace.precomp_comp p a Z).symm))
  rw [← e] at hT
  exact (Canon.IsWeakEquivalence.comp_iff_left hbase).1 hT

end CobordismGeneral.Values
