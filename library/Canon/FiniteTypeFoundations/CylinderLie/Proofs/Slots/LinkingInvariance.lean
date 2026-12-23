/-
Moves of trees with a node keep the linking integrals of closed components.
-/
import Canon.Bridge.Proofs.Clasper.BraidBallBack
import Canon.Lemmas.Clasper.PEquivalenceLinking
import Canon.Lemmas.Knot.UnitUnlink
import Canon.Other.Proofs.Lemmas.FiniteType.Tree.Word

/-!
# Linking under moves of trees

A move of a tree with a node replaces straight strands by a commutator of pure braids, so it
keeps the Gauss linking integrals of the circles of a link in space without arcs.

## Main results

* `FiniteTypeFoundations.Slots.linkingIntegral_circle_eq_of_isCkEquivalent`.
-/

open Set Clasper
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.Slots

/-- A circle of a link, read with the period `2π`. -/
def scaledCircle {c : ℕ} (L : Canon.ProperLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) c 0) (i : Fin c)
    (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  L.circle i ((2 * Real.pi)⁻¹ * s)

/-- Links related by the moves of trees with nodes have the same linking integrals of distinct
circles. -/
theorem linkingIntegral_circle_eq_of_isCkEquivalent {c k : ℕ} (hk : 2 ≤ k)
    {L L' : Canon.ProperLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) c 0}
    (h : L.IsCkEquivalent (Manifold.Orientation.euclidean 3).toOther k L') {i j : Fin c}
    (hij : i ≠ j) :
    Knot.linkingIntegral (scaledCircle L' i) (scaledCircle L' j) =
      Knot.linkingIntegral (scaledCircle L i) (scaledCircle L j) := by
  let γ₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (fun p : Fin 0 × Bool => p.1.elim0) c :=
    Link.ofLink (Knot.unlink c)
  induction h with
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih'.trans ih
  | rel A B hAB =>
    have hiso : ∀ {A B : Canon.ProperLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) c 0}, A.IsIsotopic B →
        Knot.linkingIntegral (scaledCircle B i) (scaledCircle B j) =
          Knot.linkingIntegral (scaledCircle A i) (scaledCircle A j) := fun {A B} hi => by
      have e : (γ₀.ofProperLink A fun l => l.elim0).Equivalent
          (γ₀.ofProperLink B fun l => l.elim0) :=
        Link.Equivalent.of_isIsotopic (.trans _ _ _ (Link.isIsotopic_toProperLink_ofProperLink γ₀ A _)
          (.trans _ _ _ hi (.symm _ _ (Link.isIsotopic_toProperLink_ofProperLink γ₀ B _))))
      exact (Knot.Link.IsotopicB.linkingIntegral_eq e.isotopic_toLink hij).symm
    rcases hAB with ⟨g, g', hg, hg', w, hw, hr⟩ | hi
    swap
    · exact hiso hi
    have hlcs : 2 - 1 ≤ k - 1 := by omega
    have hmem : (⟨Canon.BraidGroup.ofWord w, MonoidHom.mem_ker.2 hw.isPure⟩ :
        Canon.BraidGroup.pureBraidGroup (k - 1 + 2)) ∈ (⊤ : Subgroup _).lowerCentralSeries (2 - 1) :=
      Subgroup.lowerCentralSeries_antitone _ hlcs hw.mem_lowerCentralSeries
    have key : ∀ {g g' : Canon.ProperLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) c 0},
        g'.ReplacesBraid (Manifold.Orientation.euclidean 3).toOther w g →
          Knot.linkingIntegral (scaledCircle g' i) (scaledCircle g' j) =
            Knot.linkingIntegral (scaledCircle g i) (scaledCircle g j) := fun {g g'} hr =>
      (Link.PEquivalentUpToIsotopy.of_isPkPrimeEquivalent
        (γ := γ₀.ofProperLink g fun l => l.elim0) (γ' := γ₀.ofProperLink g' fun l => l.elim0)
        ⟨g, g', Link.isIsotopic_toProperLink_ofProperLink γ₀ g _,
          .symm _ _ (Link.isIsotopic_toProperLink_ofProperLink γ₀ g' _), _, w, _, hmem, hr⟩)
        |>.linkingIntegral_eq le_rfl hij
    refine (hiso hg').trans (Eq.trans ?_ (hiso hg))
    rcases hr with hr | hr
    exacts [(key hr).symm, key hr]

end FiniteTypeFoundations.Slots

end
