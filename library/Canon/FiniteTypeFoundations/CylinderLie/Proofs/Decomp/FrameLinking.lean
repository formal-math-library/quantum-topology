/-
The leaves of a framed plat of bands count only by linking, up to one degree more.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.Linking
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.MovesSound
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.SplitPlat
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.PresentedPairs

/-!
# Framed plats by linking

With a braid of depth `k` plugged on its leaves, the class of a framed plat up to
`Y_{k+1}`-equivalence depends on the leaves only through linking.

## Main results

* `FiniteTypeFoundations.slotEq_plug_framedPlat_linking`: framed plats of bands by linking.
-/

open CategoryTheory MonoidalCategory Braid TangleB TangleB.RibbonCat
open FiniteTypeFoundations.LinkedRings

noncomputable section

namespace FiniteTypeFoundations

/-- **The leaves of a framed plat count only by linking**, up to one degree more than the plugged
braid. -/
theorem slotEq_plug_framedPlat_linking {g f : ℕ} {v u : List Bool} {L : List RibbonCat} {ℓ : ℕ}
    (hℓ : L.length = ℓ) (ι : ofList v ⟶ prodList L) (τ : prodList L ⟶ ofList u) {k n : ℕ}
    {c : ↥(PureBraidGroup n)} (hc : c ∈ pureLCS n k)
    {x y : ↥(PureBraidGroup (ℓ + 2 * n))} (t : Fin n → ℤ)
    (h : PureBraid.SameLinking ℓ x y) :
    SlotEq (presentedUpTo g f (k + 1) (v := v) (u := u))
      (plug (RibbonCat.cup true) (cap' true) c
        (framedPlat (cap' true) L hℓ ι τ twistPowApp x t))
      (plug (RibbonCat.cup true) (cap' true) c
        (framedPlat (cap' true) L hℓ ι τ twistPowApp y t)) := by
  subst hℓ
  exact plug_leafPlat_linking (RibbonCat.cup true) (cap' true)
    (fun σ B F => slotEq_presentedUpTo_of_presentsHom _ (presentsHom_linkedPair' σ B F))
    (fun _ _ hφ => slotEq_presentedUpTo_of_isDeepMap (Nat.le_add_left 1 _) hφ) hc _ ι τ
    (fun i => twistPowApp (t i)) (fun i X => isEventFamily_presentedUpTo_twistPowApp (t i) X) h

end FiniteTypeFoundations

end
