/-
Topological manifolds, their boundaries and their submanifolds in half-spaces cut out by the last
coordinate.
-/
import Canon.Lemmas.Checks.TopManifold.LastCoordinates
import Canon.Lemmas.TopManifold.NhdsChart

/-!
# Charts with values in half-spaces cut out by the last coordinate

The source calls a homeomorphism `Φ : U → V` from an open neighbourhood `U` of `x` onto a set `V` a
chart at `x` if `V` is open in `ℝⁿ`, or if `V` is open in the half-space `xₙ ≥ 0` and the last
coordinate of `Φ x` vanishes.  It takes the last `k` coordinates for the model `k`-plane of a
submanifold.  The library has partial homeomorphisms, a half-space cut out by the first coordinate
and the first `k` coordinates instead.  The notions are the same.

## Main results

* `Checks.LastCoordinateCharts.isTopologicalManifold_iff`,
  `Checks.LastCoordinateCharts.mem_boundary_iff`,
  `Checks.LastCoordinateCharts.isProperSubmanifold_iff`: the manifolds, boundary points and proper
  submanifolds in the source's form.
* `Checks.LastCoordinateCharts.exists_image_subset`: a chart that only has to send the subset into
  the model plane exists for a point of `ℝⁿ` and a plane of any dimension, so the subset must be
  sent onto the slice.
-/

open Set Topology TopManifold Checks.TopManifold

namespace Checks.LastCoordinateCharts

variable {X H H' : Type*} [TopologicalSpace X] [TopologicalSpace H] [TopologicalSpace H']
  {n k : ℕ} {x : X} {S : Set X}

/-- Partial homeomorphisms around `x` with values in a space `H'` homeomorphic to `H` are the same
as homeomorphisms from an open neighbourhood of `x` onto an open subset of `H`, also when the value
at `x` and the values at the points of a set `S` are prescribed. -/
theorem exists_homeomorph_iff (e : H ≃ₜ H') {p q : H → Prop} {p' q' : H' → Prop}
    (hp : ∀ y, p' (e y) ↔ p y) (hq : ∀ y, q' (e y) ↔ q y) :
    (∃ (U : Set X) (hx : x ∈ U) (V : Set H) (Φ : U ≃ₜ V), IsOpen U ∧ IsOpen V ∧
      p (Φ ⟨x, hx⟩) ∧ ∀ y : U, (y : X) ∈ S ↔ q (Φ y)) ↔
      ∃ Φ : OpenPartialHomeomorph X H', x ∈ Φ.source ∧ p' (Φ x) ∧
        Φ '' (Φ.source ∩ S) = Φ.target ∩ {y | q' y} := by
  constructor
  · rintro ⟨U, hx, V, Φ, hU, hV, hpx, hS⟩
    obtain ⟨Ψ, hxΨ, hΨU, hΨ⟩ := exists_chart_of_nhds_homeomorph (hU.mem_nhds hx) hV Φ
    refine ⟨Ψ.transHomeomorph e, hxΨ, ?_, ?_⟩
    · rw [OpenPartialHomeomorph.transHomeomorph_apply, Function.comp_apply, hp, hΨ x hx hxΨ]
      exact hpx
    · refine OpenPartialHomeomorph.IsImage.image_eq fun y hy => ?_
      rw [OpenPartialHomeomorph.transHomeomorph_apply, Function.comp_apply, mem_ofPred_eq, hq,
        hΨ y (hΨU hy) hy]
      exact (hS ⟨y, hΨU hy⟩).symm
  · rintro ⟨Φ, hx, hpx, hS⟩
    let Ψ := Φ.transHomeomorph e.symm
    have hΨ (y : Ψ.source) : e (Ψ.toHomeomorphSourceTarget y) = Φ y := e.apply_symm_apply _
    refine ⟨Ψ.source, hx, Ψ.target, Ψ.toHomeomorphSourceTarget, Ψ.open_source, Ψ.open_target, ?_,
      fun y => ?_⟩
    · rwa [← hp, hΨ]
    · rw [← hq, hΨ]
      exact ((OpenPartialHomeomorph.IsImage.of_image_eq hS).apply_mem_iff y.2).symm

/-- Reversing the order of the coordinates makes the last coordinate the first one. -/
theorem reverseHalfSpace_apply_zero
    (y : {y : EuclideanSpace ℝ (Fin (n + 1)) // 0 ≤ y (Fin.last n)}) :
    (reverseHalfSpace n y).1 0 = y.1 (Fin.last n) :=
  reverse_apply_zero y.1

/-- The boundary points are the points `x` with a homeomorphism from an open neighbourhood of `x`
onto an open subset of the half-space `xₙ ≥ 0` that sends `x` to a point whose last coordinate
vanishes. -/
theorem mem_boundary_iff :
    x ∈ boundary (n + 1) X ↔
      ∃ (U : Set X) (hx : x ∈ U)
        (V : Set {y : EuclideanSpace ℝ (Fin (n + 1)) // 0 ≤ y (Fin.last n)}) (Φ : U ≃ₜ V),
        IsOpen U ∧ IsOpen V ∧ (Φ ⟨x, hx⟩).1.1 (Fin.last n) = 0 := by
  have h := exists_homeomorph_iff (x := x) (S := univ) (reverseHalfSpace n)
    (p := fun y => y.1 (Fin.last n) = 0) (p' := fun y => y.1 0 = 0) (q := fun _ => True)
    (q' := fun _ => True) (fun y => by rw [reverseHalfSpace_apply_zero]) (fun _ => Iff.rfl)
  simp only [mem_univ, imp_true_iff, and_true, inter_univ, ofPred_true,
    OpenPartialHomeomorph.image_source_eq_target] at h
  exact h.symm

/-- The manifolds are the second countable Hausdorff spaces in which every point `x` has a
homeomorphism from an open neighbourhood onto an open subset of `ℝⁿ`, or onto an open subset of the
half-space `xₙ ≥ 0` that sends `x` to a point whose last coordinate vanishes. -/
theorem isTopologicalManifold_iff :
    IsTopologicalManifold (n + 1) X ↔ SecondCountableTopology X ∧ T2Space X ∧ ∀ x : X,
      (∃ U : Set X, IsOpen U ∧ x ∈ U ∧
        ∃ V : Set (EuclideanSpace ℝ (Fin (n + 1))), IsOpen V ∧ Nonempty (U ≃ₜ V)) ∨
      ∃ (U : Set X) (hx : x ∈ U)
        (V : Set {y : EuclideanSpace ℝ (Fin (n + 1)) // 0 ≤ y (Fin.last n)}) (Φ : U ≃ₜ V),
        IsOpen U ∧ IsOpen V ∧ (Φ ⟨x, hx⟩).1.1 (Fin.last n) = 0 := by
  refine and_congr_right' (and_congr_right' (forall_congr' fun x => or_congr ?_ ?_))
  · constructor
    · rintro ⟨Φ, hx⟩
      exact ⟨Φ.source, Φ.open_source, hx, Φ.target, Φ.open_target, ⟨Φ.toHomeomorphSourceTarget⟩⟩
    · rintro ⟨U, hU, hx, V, hV, ⟨e⟩⟩
      exact exists_nhds_homeomorph_iff.1 ⟨U, hU.mem_nhds hx, V, hV, ⟨e⟩⟩
  · rw [← mem_boundary_iff]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨inferInstance, h⟩⟩

/-- The proper `k`-dimensional submanifolds are the closed subsets `S` such that every point `x` of
`S` has a homeomorphism `Φ : U → V` of one of two kinds from an open neighbourhood of `x`, for which
the points of `U ∩ S` are those that `Φ` sends to the plane `(0, …, 0, x₁, …, xₖ)`: `V` is open in
`ℝⁿ`, or `k ≠ 0`, `V` is open in the half-space `xₙ ≥ 0` and the last coordinate of `Φ x`
vanishes. -/
theorem isProperSubmanifold_iff :
    IsProperSubmanifold (n + 1) k S ↔ k ≤ n + 1 ∧ IsClosed S ∧ ∀ x ∈ S,
      (∃ (U : Set X) (_ : x ∈ U) (V : Set (EuclideanSpace ℝ (Fin (n + 1)))) (Φ : U ≃ₜ V),
        IsOpen U ∧ IsOpen V ∧
          ∀ y : U, (y : X) ∈ S ↔ ∀ i : Fin (n + 1), i + k < n + 1 → (Φ y).1 i = 0) ∨
      (0 < k ∧ ∃ (U : Set X) (hx : x ∈ U)
        (V : Set {y : EuclideanSpace ℝ (Fin (n + 1)) // 0 ≤ y (Fin.last n)}) (Φ : U ≃ₜ V),
        IsOpen U ∧ IsOpen V ∧ (Φ ⟨x, hx⟩).1.1 (Fin.last n) = 0 ∧
          ∀ y : U, (y : X) ∈ S ↔ ∀ i : Fin (n + 1), i + k < n + 1 → (Φ y).1.1 i = 0) := by
  refine and_congr_right' (and_congr_right' (forall₂_congr fun x _ => or_congr ?_
    (and_congr_right' ?_)))
  · have h := exists_homeomorph_iff (x := x) (S := S) (reverse (n + 1)) (p := fun _ => True)
      (p' := fun _ => True) (q' := fun y => y ∈ coordPlane (n + 1) k) (fun _ => Iff.rfl)
      reverse_mem_coordPlane_iff
    simp only [true_and] at h
    exact h.symm
  · have h := exists_homeomorph_iff (x := x) (S := S) (reverseHalfSpace n)
      (p := fun y => y.1 (Fin.last n) = 0) (p' := fun y => y.1 0 = 0)
      (q' := fun y => y.1 ∈ coordPlane (n + 1) k) (fun y => by rw [reverseHalfSpace_apply_zero])
      fun y => reverse_mem_coordPlane_iff y.1
    exact h.symm

/-- Around every point `x` of `ℝⁿ` there is a chart that sends the part of `{x}` in its domain into
the plane `(0, …, 0, x₁, …, xₖ)`, whatever `k` is.  Yet a point is not a submanifold of positive
dimension: a chart has to carry the submanifold onto the slice. -/
theorem exists_image_subset [NeZero n] (hk : 0 < k) (x : EuclideanSpace ℝ (Fin n)) :
    (∃ Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)),
      x ∈ Φ.source ∧ Φ '' (Φ.source ∩ {x}) ⊆ {y | ∀ i : Fin n, i + k < n → y i = 0}) ∧
      ¬ IsProperSubmanifold n k {x} := by
  refine ⟨⟨(Homeomorph.addRight (-x)).toOpenPartialHomeomorph, mem_univ _, ?_⟩, fun h =>
    not_isSubmanifold_singleton hk x (h.isSubmanifold isTopologicalManifold_euclideanSpace)⟩
  rintro _ ⟨y, ⟨-, rfl⟩, rfl⟩ i -
  simp

end Checks.LastCoordinateCharts
