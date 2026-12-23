/-
The bounded surface carried by two-sided numbers of a class.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.BandClassMap
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.BandEdgePart
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.BandTarget
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.FlatBandFamily
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.FlatSetCompact
import Canon.Manifold3.Hierarchy.Proofs.StageSound

/-!
# The surface of two-sided numbers of a class

Numbers with sides whose signed discs are the numbers of a class have a band whose surface is that
of the class: the map to the circle has a logarithm off the band and gains one turn across it.  The
space cut along the band is a manifold, and if the discs retreat the components that reach the
boundary carry the class as well.

## Main results

* `LowDimensionalTopology.Tower.exists_bandFamily_of_classNumbers`: the surface.

This file contains auxiliary lemmas only.
-/

open Set Function Topology Real NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3
open NormalSurfaces.Haken NormalSurfaces.Haken.Hierarchy Diagram Canon.Chartwise

noncomputable section

namespace LowDimensionalTopology.Tower

variable {d : ℕ × List (List ℕ)} {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
  {x : Fin (tetraList d).length × Fin 10 → ℕ}

/-- **The space cut along the band of sided numbers is a manifold.** -/
theorem isTopologicalManifold_compl_band (hd : IsTetrahedronList d)
    (hman : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace d))
    (hemb : ∃ e : tetrahedraSpace d → EuclideanSpace ℝ (Fin 3), IsEmbedding e)
    (hV : ∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b)
    (hx : IsLabelledNumbers V x) {ν : Fin (tetraList d).length × Fin 7 × ℕ → Bool}
    (hν : IsEdgeSideChoice V x ν) {U : Set (tetrahedraSpace d)}
    (hU : Subtype.val '' Uᶜ = cutComplement V x) :
    TopManifold.IsTopologicalManifold 3 ↥Uᶜ := by
  rcases isEmpty_or_nonempty (tetrahedraSpace d) with hY | hY
  · have hUu : Uᶜ = univ := Subsingleton.elim _ _
    rw [hUu]
    exact hman.of_homeomorph (Homeomorph.Set.univ _).symm
  have := compactSpace_tetrahedraSpace (d := d)
  obtain ⟨-, horient, -⟩ :=
    exists_flatStage hd (isOrientableManifold_of_embedding hman hemb) hV hx hν
  obtain ⟨e⟩ := IsLabelledNumbers.nonempty_homeomorph_cutList hV hx
  refine (TopManifold.IsTopologicalManifold.ofOther (horient.1.of_homeomorph e)).of_homeomorph ?_
  rw [← hU]
  exact (IsEmbedding.subtypeVal.homeomorphImage _).symm

/-- **The surface of numbers with the sides of a class.** -/
theorem exists_bandFamily_of_classNumbers {w : ℕ} (hd : IsTetrahedronList d)
    (hman : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace d))
    (hemb : ∃ e : tetrahedraSpace d → EuclideanSpace ℝ (Fin 3), IsEmbedding e)
    (hV : ∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b)
    (hx : IsLabelledNumbers V x) (hw : ∀ t, ∑ k : Fin 10, x (t, k) ≤ w)
    {ν : Fin (tetraList d).length × Fin 7 × ℕ → Bool} (hν : IsEdgeSideChoice V x ν)
    (hinj : DiscsRetreat univ (flatSet V x)) {z : Fin (d.1 + 1) → Fin (d.1 + 1) → ℤ}
    (hz : ∀ t a b, (z (V t a) (V t b) : ℝ) =
      signedDiscs x (fun t k j => if ν (t, k, j) then -1 else 1) t a b)
    {G : tetrahedraSpace d → Circle}
    (hGz : ∀ l ∈ d.2, ∀ o : Fin (d.1 + 1), (o : ℕ) ∈ l → ∀ p : tetrahedraSpace d,
      (∀ i : Fin (d.1 + 1), (i : ℕ) ∉ l → p.1 i = 0) →
        G p = Circle.exp (2 * π * ∑ v, p.1 v * z o v)) :
    ∃ (S : Set (tetrahedraSpace d)) (c : S × ℝ → tetrahedraSpace d),
      IsBandFamily (iteratedExp 3 ((tetraList d).length + d.1 + w + 10)) S c ∧
      DiscsRetreat univ S ∧ TopManifold.IsTopologicalManifold 3 ↥(c '' {p | |p.2| < 1})ᶜ ∧
      (∀ p : S, ∃ u ∈ connectedComponent p,
        (u : tetrahedraSpace d) ∈ edgeSet (univ : Set (tetrahedraSpace d))) ∧
      (∀ u ∈ edgeSet (univ : Set (tetrahedraSpace d)), u ∈ S ↔ u ∈ flatSet V x) ∧
      ∃ θ : C(tetrahedraSpace d, ℝ),
        (∀ p ∈ (c '' {p | |p.2| < 1})ᶜ, G p = Circle.exp (θ p)) ∧
        ∀ p : S × ℝ, |p.2| ≤ 1 → G (c p) = Circle.exp (θ (c p) + π * (p.2 + 1)) := by
  obtain ⟨V₀, hV₀, hinjV, -, hmem, hspace⟩ := exists_memberLabels hd
  obtain rfl : V = V₀ :=
    funext fun t => funext fun b => Fin.ext ((hV t b).symm.trans (hV₀ t b))
  obtain ⟨c, hb, hcut, -, hlevel⟩ := exists_bandFamily_flat_of_sides hd hman hV hx hw
    (isCompact_flatSet V x) hν
  have hmanc := isTopologicalManifold_compl_band hd hman hemb hV hx hν hcut
  obtain ⟨θ, hoff, hon⟩ := exists_bandClassMap hx.numbers
    (fun t k j => by split_ifs <;> simp) hinjV (fun p => (hspace p).1 p.2)
    (fun t => by
      obtain ⟨l, hl, h⟩ := hmem t
      exact ⟨l, hl, fun a => (h _).1 ⟨a, rfl⟩⟩)
    hlevel hz hGz
  obtain ⟨S, c', hb', hman', hinj', hedge, hS, θ', hoff', hon'⟩ :=
    hb.exists_edge_part hman hemb hmanc hinj θ hoff hon
  exact ⟨S, c', hb', hinj', hman', hedge, hS, θ', hoff', hon'⟩

end LowDimensionalTopology.Tower
