/-
The linear extension of the map of a frontier and the functions that cut out its simplices.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Level
import Canon.Lemmas.LowDimensionalTopology.Tower.SignSubdivision

/-!
# The images of the simplices of a frontier

The map of the frontier of a piece extends to a linear map of weights.  The images of the faces
with at most four labels are hulls, so finitely many functions on the target make them closed
unions of cells.  Points of the frontier whose images have a cell and a face of it then have
supports in the same order, and every face of the cell of an image is an image.

## Main definitions

* `LowDimensionalTopology.Tower.frontierLinear`: the linear extension.

## Main results

* `LowDimensionalTopology.Tower.exists_frontierForms`: the functions.
* `LowDimensionalTopology.Tower.IsPulledPiece.exists_frontierPreimage`: the faces of an image are images.
-/

open Set Function AbstractSimplicialComplex Manifold3

noncomputable section

namespace LowDimensionalTopology.Tower

variable {s : ℕ} {dY d : ℕ × List (List ℕ)} {X : Set (EuclideanSpace ℝ (Fin 3))}
  {g : EuclideanSpace ℝ (Fin 3) → Fin (dY.1 + 1) → ℝ}
  {P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}
  {f : Fin (d.1 + 1) → Fin (dY.1 + 1)} {π : Fin (d.1 + 1) → Fin (d.1 + 1) → List (Fin (dY.1 + 1))}

/-- The linear map of weights with the values of `g ∘ P` at the vertices. -/
def frontierLinear (g : EuclideanSpace ℝ (Fin 3) → Fin (dY.1 + 1) → ℝ)
    (P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] Fin (dY.1 + 1) → ℝ :=
  Fintype.linearCombination ℝ fun i => g (P (Pi.single i 1))

/-- The image of a face is the hull of the images of its vertices. -/
theorem image_frontierLinear_closedFace (S : Finset (Fin (d.1 + 1))) :
    frontierLinear g P '' closedFace S =
      convexHull ℝ (((fun i => frontierLinear g P (Pi.single i 1))
        '' (S : Set (Fin (d.1 + 1))))) := by
  refine subset_antisymm ?_ (convexHull_min ?_ ?_)
  · rintro _ ⟨u, ⟨hu, hu0⟩, rfl⟩
    have he : frontierLinear g P u = ∑ i, u i • frontierLinear g P (Pi.single i 1) := by
      conv_lhs => rw [pi_eq_sum_univ' u, map_sum]
      simp only [map_smul]
    rw [he, ← Finset.sum_subset (Finset.subset_univ S) fun i _ hi => by rw [hu0 i hi, zero_smul]]
    refine (convex_convexHull ℝ _).sum_mem (fun i _ => hu.1 i) ?_ fun i hi =>
      subset_convexHull ℝ _ ⟨i, hi, rfl⟩
    rw [Finset.sum_subset (Finset.subset_univ S) fun i _ hi => hu0 i hi]
    exact hu.2
  · rintro _ ⟨i, hi, rfl⟩
    exact ⟨Pi.single i 1, ⟨single_mem_stdSimplex ℝ i, fun j hj =>
      Pi.single_eq_of_ne (M := fun _ => ℝ) (fun e : j = i => hj (e ▸ hi)) _⟩, rfl⟩
  · refine Convex.linear_image ?_ _
    intro a ha b hb r t hr ht hrt
    exact ⟨convex_stdSimplex ℝ _ ha.1 hb.1 hr ht hrt, fun i hi => by simp [ha.2 i hi, hb.2 i hi]⟩

/-- **The functions of the images of the faces.** -/
theorem exists_frontierForms (g : EuclideanSpace ℝ (Fin 3) → Fin (dY.1 + 1) → ℝ)
    (P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    ∃ ψ : Finset (Fin (d.1 + 1)) × Fin (2 ^ 4 * (dY.1 + 2)) →
        (Fin (dY.1 + 1) → ℝ) →ᵃ[ℝ] ℝ,
      ∀ S : Finset (Fin (d.1 + 1)), S.card ≤ 4 →
        IsSignClosed ψ (frontierLinear g P '' closedFace S) := by
  classical
  have h : ∀ S : Finset (Fin (d.1 + 1)), ∃ ψ : Fin (2 ^ 4 * (dY.1 + 2)) →
      (Fin (dY.1 + 1) → ℝ) →ᵃ[ℝ] ℝ,
      S.card ≤ 4 → IsSignClosed ψ (frontierLinear g P '' closedFace S) := by
    intro S
    by_cases hS : S.card ≤ 4
    · obtain ⟨ψ, hψ⟩ := exists_hull_coords (E := Fin (dY.1 + 1) → ℝ) (d := 4)
        (S := S.image fun i => frontierLinear g P (Pi.single i 1)) (Finset.card_image_le.trans hS)
      rw [Finset.coe_image, ← image_frontierLinear_closedFace] at hψ
      have hn : 2 ^ 4 * (dY.1 + 2) = 2 ^ 4 * (Module.finrank ℝ (Fin (dY.1 + 1) → ℝ) + 1) := by
        simp
      refine ⟨ψ ∘ Fin.cast hn, fun _ => IsSignClosed.of_comp (e := Fin.cast hn.symm) ?_⟩
      simpa [Function.comp_def] using hψ
    · exact ⟨fun _ => AffineMap.const ℝ _ 0, fun h => absurd h hS⟩
  choose ψ hψ using h
  exact ⟨fun p => ψ p.1 p.2, fun S hS => IsSignClosed.of_comp (e := Prod.mk S) (hψ S hS)⟩

namespace IsPulledPiece

variable (h : IsPulledPiece s dY X g d P f π)
include h

/-- The linear map extends the map of the frontier. -/
theorem frontierLinear_apply {u : Fin (d.1 + 1) → ℝ} (hu : u ∈ tetrahedraSpace d)
    (hfr : P u ∈ frontier X) : frontierLinear g P u = g (P u) := by
  rw [h.linear_frontier u hu hfr, frontierLinear, Fintype.linearCombination_apply]

/-- The linear map is one to one on the frontier. -/
theorem frontierLinear_injOn {u v : Fin (d.1 + 1) → ℝ} (hu : u ∈ tetrahedraSpace d)
    (hv : v ∈ tetrahedraSpace d) (hfu : P u ∈ frontier X) (hfv : P v ∈ frontier X)
    (he : frontierLinear g P u = frontierLinear g P v) : u = v := by
  rw [h.frontierLinear_apply hu hfu, h.frontierLinear_apply hv hfv] at he
  exact h.injOn hu hv (h.bijOn.injOn hfu hfv he)

variable {κ : Type*} {φ : κ → (Fin (dY.1 + 1) → ℝ) →ᵃ[ℝ] ℝ}
  (hφ : ∀ S : Finset (Fin (d.1 + 1)), S.card ≤ 4 →
    IsSignClosed φ (frontierLinear g P '' closedFace S))
include hφ

/-- **The faces of an image are images** of points with smaller support. -/
theorem exists_frontierPreimage {x : Fin (d.1 + 1) → ℝ} (hx : x ∈ tetrahedraSpace d)
    (hfr : P x ∈ frontier X) {z : Fin (dY.1 + 1) → ℝ}
    (hz : IsSignFace (signsAt φ (frontierLinear g P x)) (signsAt φ z)) :
    ∃ y ∈ tetrahedraSpace d, P y ∈ frontier X ∧ frontierLinear g P y = z ∧
      ∀ i, y i ≠ 0 → x i ≠ 0 := by
  classical
  obtain ⟨l, hl, hx1, hx0⟩ := NormalSurfaces.Conjugacy.mem_tetrahedraSpace.1 hx
  set S : Finset (Fin (d.1 + 1)) := {i | x i ≠ 0}
  have hmem : ∀ i ∈ S, (i : ℕ) ∈ l := fun i hi =>
    by_contra fun hn => (Finset.mem_filter.1 hi).2 (hx0 i hn)
  have hS : S.card ≤ 4 := by
    rw [← Finset.card_image_of_injective S Fin.val_injective, ← (h.isList l hl).1]
    exact (Finset.card_le_card fun a ha => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha
      exact List.mem_toFinset.2 (hmem i hi)).trans (List.toFinset_card_le l)
  obtain ⟨y, ⟨hy1, hy0⟩, rfl⟩ := hφ S hS _ ⟨x, ⟨hx1, fun i hi => by simpa [S] using hi⟩, rfl⟩ z hz
  have hsupp : ∀ i, y i ≠ 0 → x i ≠ 0 := fun i hi => by
    have := Not.imp hi (hy0 i)
    simpa [S] using this
  have hy : y ∈ tetrahedraSpace d := NormalSurfaces.Conjugacy.mem_tetrahedraSpace.2
    ⟨l, hl, hy1, fun i hi => hy0 i fun hS => hi (hmem i hS)⟩
  exact ⟨y, hy, h.frontier_faces x hx y hy (fun i hi => by_contra fun hn => hsupp i hn hi) hfr,
    rfl, hsupp⟩

/-- A face of the cell of an image is the image of a point with smaller support. -/
theorem weight_ne_zero_of_isSignFace {x y : Fin (d.1 + 1) → ℝ} (hx : x ∈ tetrahedraSpace d)
    (hy : y ∈ tetrahedraSpace d) (hfx : P x ∈ frontier X) (hfy : P y ∈ frontier X)
    (hface : IsSignFace (signsAt φ (frontierLinear g P x)) (signsAt φ (frontierLinear g P y)))
    {i : Fin (d.1 + 1)} (hi : y i ≠ 0) : x i ≠ 0 := by
  obtain ⟨y', hy', hfy', he, hsupp⟩ := h.exists_frontierPreimage hφ hx hfx hface
  obtain rfl := h.frontierLinear_injOn hy' hy hfy' hfy he
  exact hsupp i hi

end IsPulledPiece

end LowDimensionalTopology.Tower
