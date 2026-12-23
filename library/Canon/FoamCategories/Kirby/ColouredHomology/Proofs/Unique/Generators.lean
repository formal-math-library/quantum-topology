/-
The generator shells of a tube have one map.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Unique.Shells
import Canon.Lemmas.FoamCategories.Kirby.CablingRelations.PairAngles
import Canon.Lemmas.Lasagna.Twist.Proofs.Shells.Isotopic

/-!
# Shells over the annuli of the generators

The annuli born, or dying, at given places are isotopic whatever their pictures, and a framing of
such an annulus differs from another only by twists at its ends.  An algebra that ignores framings
thus gives all shells over them one map.  What remains of the hypothesis of uniqueness concerns
handled cylinders only.

## Main results

* `FoamCat.KirbyColour.hasUniqueGeneratorShells_of`: from one map for handled cylinders.
-/

noncomputable section

open scoped Manifold

namespace FoamCat.KirbyColour

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {k : Type} [Field k] [CharZero k]

omit [CharZero k] in
/-- **The shells of births and deaths have one map each** in an algebra that ignores framings, so
uniqueness needs one map only for the shells over each handled cylinder. -/
theorem hasUniqueGeneratorShells_of (A : Lasagna.Theory.{0} k 2) (T : Knot.Tube L)
    (hI : ∀ K, A.IgnoresFraming K)
    (handle : ∀ m a, ∃ f, ∀ (S : Knot.LinkCobordism (alternatingCable T m) (alternatingCable T m))
      (E : Lasagna.Diagram (fun _ : Unit => framedCable T m) (framedCable T m)),
      IsHandledCylinder T m a S → E.IsShellOver S → A.totalMap E = f) :
    HasUniqueGeneratorShells A T where
  birth _ _ _ _ _ _ _ hS hE hS' hE' :=
    A.totalMap_eq_of_isotopicB hI hE hE' (hS.isotopicB hS') hS.hasAngles
  death _ _ _ _ _ _ _ hS hE hS' hE' :=
    A.totalMap_eq_of_isotopicB hI hE hE' (hS.isotopicB hS') hS.hasAngles
  handle m a S S' E E' hS hE hS' hE' := by
    obtain ⟨f, hf⟩ := handle m a
    rw [hf S E hS hE, hf S' E' hS' hE']

end FoamCat.KirbyColour

end
