/-
Graph-like vectors without circles round the holes.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.NoCircles
import Canon.FurtherTheorems.GraphLikeBasis

/-!
# Coloured graphs without circles

If each loop has half the colour of its stick, then no circle goes round a hole, and the graph-like
vector is a power of `1 - A²` times the vector of the coloured graph.  This is the graph-like sum
of the same colouring when no edge counts as a loop.

## Main results

* `FurtherTheorems.GraphLikeBasis.isGraphLikeVector_iff_smul`: the vector of the coloured graph.
-/

open BordismB WRT

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE g g' : ℕ} {G : Skein.StripGraph F nV nE} {loop : Fin g → Fin nE} {loop' : Fin g' → Fin nE}
  {S E : ExtendedSurface} [IsEmpty E.surface.carrier] {P : BandedPoints S} {p : ℕ} {A : ℂˣ}
  {H : ExtendedBordismB E S} {κ : H.toBordismB.carrier → F × ℝ} {σ : Fin nE → ℕ}

/-- Flat vectors without circles do not depend on the loops. -/
theorem IsFlatVector.of_empty {D : ∀ e, TemperleyLiebB.Diagram (σ e) (σ e)} {n : Fin g → ℕ}
    {n' : Fin g' → ℕ} {w : PointStateSpace p A P}
    (h : IsFlatVector G loop H κ σ D (∅ : Finset (Σ i, Fin (n i))) w) :
    IsFlatVector G loop' H κ σ D (∅ : Finset (Σ i, Fin (n' i))) w := by
  obtain ⟨C, Z, l, T, K, hT, h1, -, -, h2, h3, h4, h5⟩ := h
  exact ⟨C, fun _ => ∅, fun _ => 0, T, K, hT, h1, by simp, by simp, h2, by simpa using h3,
    by simpa using h4, h5⟩

/-- **Without circles round the holes** the combination that gives the graph-like vector (see
`IsGraphLikeVector.eq_sum`) is a power of `1 - A²` times the vector of the coloured graph. -/
theorem isGraphLikeVector_iff_smul (h : ∀ i, stickColour G loop σ i = 2 * σ (loop i))
    (v : PointStateSpace p A P) :
    (∃ w, (∀ D s, IsFlatVector G loop H κ (halfStickColouring G loop σ) D s (w D s)) ∧
        v = graphLikeSum G loop A σ w) ↔
      ∃ u : PointStateSpace p A P,
        (∃ w, (∀ D s, IsFlatVector G (Fin.elim0 : Fin 0 → Fin nE) H κ
            (halfStickColouring G (Fin.elim0 : Fin 0 → Fin nE) σ) D s (w D s)) ∧
          u = graphLikeSum G (Fin.elim0 : Fin 0 → Fin nE) A σ w) ∧
        v = relLollipopFactor G loop A σ • u := by
  have h1 : relLollipopFactor G (Fin.elim0 : Fin 0 → Fin nE) A σ = 1 := by
    simp [relLollipopFactor]
  have key : ∀ {g : ℕ} {loop : Fin g → Fin nE}, (∀ i, stickColour G loop σ i = 2 * σ (loop i)) →
      ∀ v : PointStateSpace p A P,
        (∃ w, (∀ D s, IsFlatVector G loop H κ (halfStickColouring G loop σ) D s (w D s)) ∧
          v = graphLikeSum G loop A σ w) ↔ _ := fun h v =>
    exists_sum_iff h (fun _ D _ s w => IsFlatVector G _ H κ _ D s w) _ _ _ v
  refine (key h v).trans ⟨?_, ?_⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨_, (key (fun i => i.elim0) _).2 ⟨w, fun D => (hw D).of_empty, by rw [h1, one_smul]⟩, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨w, hw, rfl⟩ := (key (fun i => i.elim0) u).1 hu
    exact ⟨w, fun D => (hw D).of_empty, by rw [h1, one_smul]⟩

end FurtherTheorems.GraphLikeBasis
