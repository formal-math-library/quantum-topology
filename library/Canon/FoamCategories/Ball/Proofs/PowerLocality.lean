/-
The power that a degree fixes is a property of the pieces inside the disc.
-/
import Canon.FoamCategories.Ball.Proofs.ApartHeld
import Canon.Lemmas.FloerLinks.Locality.RootPowers

/-!
# Powers in two completions

The level of a diagram is its number of circles and its writhe.  In two completions of two tangles
the growths of circles differ as twice the powers of the root values, and the growths of writhe
are the same, so the power that a degree fixes passes from one completion to the other.

## Main results

* `FloerLinks.LocalMaps.exists_power_of_sameInside`: **the fixed power passes on.**
-/

noncomputable section

open FoamCat GlFoam

namespace FloerLinks.LocalMaps

set_option maxSynthPendingDepth 3

variable {N : ℕ} {D D' E E' : DrawnDiagram} {U : Set (ℝ × ℝ)} {m m' : ℕ} {d e : ℤ}
  {tf : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)} {f : GradedChainMap N D D' d}
  {F : GradedChainMap N E E' d}

/-- The level of a diagram is its number of circles and the sum of the signs of its crossings. -/
theorem rootLevel_eq (D : DrawnDiagram) :
    rootLevel D = ((D.resolution (RootValue.orientedState D)).circlesOf Finset.univ : ℤ) +
      ∑ c, D.crossingSign c := by
  rw [rootLevel]
  congr 1

/-- **The power that a degree fixes passes on** to another completion of the same pieces. -/
theorem exists_power_of_sameInside (hN : 0 < N) (hA : AgreeOutside D D' U m)
    (hA' : AgreeOutside E E' U m') (hs : SameInside D E U m m') (hs' : SameInside D' E' U m m')
    (hf : IsLocalMapWith U m tf f) (hF : IsLocalMapWith U m' tf F) {p : ℤ}
    (hp : 2 * p = e + (rootLevel D' - rootLevel D)) (hn : TangleMaps.IsRootNormal p f) :
    ∃ q, 2 * q = e + (rootLevel E' - rootLevel E) ∧ TangleMaps.IsRootNormal q F := by
  obtain ⟨q, hq, hqn⟩ := Locality.exists_isRootNormal_of_sameInside hN hA hA' hs hs' hf hF hn
  refine ⟨q, ?_, hqn⟩
  have hw := Locality.sum_crossingSign_sub_eq hA hA' hs hs'
  simp only [rootLevel_eq] at hp ⊢
  omega

end FloerLinks.LocalMaps

end
