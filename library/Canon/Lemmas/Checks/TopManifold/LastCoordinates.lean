/-
The submanifolds of Friedl–Nagel–Orson–Powell, Definition 2.5, in the coordinates of the source,
and its printed inclusion.
-/
import Canon.Lemmas.TopManifold.BoundaryLastCoordinate
import Canon.Lemmas.TopManifold.SubmanifoldBasic

/-!
# Submanifolds in the coordinates of the source

`TopManifold.IsSubmanifold` uses the plane of the first `k` coordinates and the half-space of the
coordinate of index `0`.  The source uses the plane of the last `k` coordinates and the half-space
of the last coordinate.  Reversing the order of the coordinates carries one convention to the
other.

The source prints an inclusion where `TopManifold.IsSubmanifold` has an equality: the image of the
subset lies in the plane.  With the inclusion every subset of a submanifold would be a submanifold
of the same dimension; a point would be a submanifold of dimension `2`.

## Main results

* `Checks.TopManifold.isSubmanifold_iff_last`: the definition in the coordinates of the source.
* `Checks.TopManifold.exists_chart_image_subset_lastPlane`: a point of `ℝ⁴` satisfies the printed
  inclusion in dimension `2`, and it is not a submanifold of dimension `2`.
-/

open Set Topology TopManifold

namespace Checks.TopManifold

variable {M : Type*} [TopologicalSpace M]

/-- The plane of the last `k` coordinates of `ℝⁿ`: the points `(0, …, 0, x₁, …, x_k)`. -/
def lastPlane (n k : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | ∀ i : Fin n, (i : ℕ) + k < n → y i = 0}

/-- The homeomorphism of `ℝⁿ` that reverses the order of the coordinates. -/
noncomputable def reverse (n : ℕ) : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ Fin.revPerm).toHomeomorph

/-- The coordinate `i` of the reversed point is the coordinate `i`, counted from the end, of
the point. -/
theorem reverse_apply {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    reverse n y i = y i.rev := by
  change (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ Fin.revPerm y) i = _
  simp [LinearIsometryEquiv.piLpCongrLeft_apply]

/-- Reversal carries the plane of the last `k` coordinates to the plane of the first `k`. -/
theorem reverse_mem_coordPlane_iff {n k : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    reverse n y ∈ coordPlane n k ↔ y ∈ lastPlane n k := by
  constructor
  · intro h i hi
    have := h i.rev (by rw [Fin.val_rev]; omega)
    rwa [reverse_apply, Fin.rev_rev] at this
  · intro h i hi
    rw [reverse_apply]
    exact h i.rev (by rw [Fin.val_rev]; omega)

/-- The first coordinate of the reversed point is the last coordinate of the point. -/
theorem reverse_apply_zero {m : ℕ} (y : EuclideanSpace ℝ (Fin (m + 1))) :
    reverse (m + 1) y 0 = y (Fin.last m) := by
  rw [reverse_apply, Fin.rev_zero]

/-- The half-space of the last coordinate, carried to that of the coordinate of index `0`. -/
noncomputable def reverseHalfSpace (m : ℕ) :
    {y : EuclideanSpace ℝ (Fin (m + 1)) // 0 ≤ y (Fin.last m)} ≃ₜ EuclideanHalfSpace (m + 1) :=
  (reverse (m + 1)).subtype fun y => by rw [reverse_apply_zero]

/-- A change of coordinates in the model carries charts adapted to a subset to charts adapted to
it. -/
theorem exists_chart_iff {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H'] (e : H ≃ₜ H')
    {p T : Set H} {p' T' : Set H'} (hp : ∀ y, e y ∈ p' ↔ y ∈ p) (hT : ∀ y, e y ∈ T' ↔ y ∈ T)
    {S : Set M} {x : M} :
    (∃ Φ : OpenPartialHomeomorph M H', x ∈ Φ.source ∧ Φ x ∈ p' ∧
      Φ '' (Φ.source ∩ S) = Φ.target ∩ T') ↔
    ∃ Φ : OpenPartialHomeomorph M H, x ∈ Φ.source ∧ Φ x ∈ p ∧
      Φ '' (Φ.source ∩ S) = Φ.target ∩ T := by
  constructor
  · rintro ⟨Φ, hx, h0, hΦ⟩
    refine ⟨Φ.transHomeomorph e.symm, hx, ?_, image_source_inter_eq_of_mem_iff _ _ _ fun y hy => ?_⟩
    · rw [← hp]
      simpa using h0
    · rw [← hT, mem_iff_of_image_source_inter_eq Φ hΦ hy]
      simp
  · rintro ⟨Φ, hx, h0, hΦ⟩
    refine ⟨Φ.transHomeomorph e, hx, ?_, image_source_inter_eq_of_mem_iff _ _ _ fun y hy => ?_⟩
    · exact (hp _).2 h0
    · rw [mem_iff_of_image_source_inter_eq Φ hΦ hy]
      exact (hT _).symm

/-- **Submanifolds in the coordinates of the source.**  The charts of type (α), (β) and (γ) may be
read with the plane `(0, …, 0, x₁, …, x_k)` and the half-space `0 ≤ x_k` of the last coordinate. -/
theorem isSubmanifold_iff_last {m k : ℕ} {S : Set M} :
    IsSubmanifold (m + 1) k S ↔ IsTopologicalManifold (m + 1) M ∧ k ≤ m + 1 ∧ ∀ x ∈ S,
      (∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (m + 1))), x ∈ Φ.source ∧
        Φ '' (Φ.source ∩ S) = Φ.target ∩ lastPlane (m + 1) k) ∨
      (0 < k ∧ ∃ Φ : OpenPartialHomeomorph M
          {y : EuclideanSpace ℝ (Fin (m + 1)) // 0 ≤ y (Fin.last m)},
        x ∈ Φ.source ∧ (Φ x).1 (Fin.last m) = 0 ∧
          Φ '' (Φ.source ∩ S) = Φ.target ∩ {y | y.1 ∈ lastPlane (m + 1) k}) ∨
      (0 < k ∧ ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (m + 1))),
        x ∈ Φ.source ∧ Φ x (Fin.last m) = 0 ∧
          Φ '' (Φ.source ∩ S) =
            Φ.target ∩ {y | y ∈ lastPlane (m + 1) k ∧ 0 ≤ y (Fin.last m)}) := by
  refine and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun x _ => ?_
  refine or_congr ?_ ?_
  · have h := exists_chart_iff (M := M) (reverse (m + 1)) (p := univ) (p' := univ)
      (fun _ => Iff.rfl) (reverse_mem_coordPlane_iff (k := k)) (S := S) (x := x)
    simp only [mem_univ, true_and] at h
    exact h
  · have hβ := exists_chart_iff (M := M) (reverseHalfSpace m)
      (p := {y | y.1 (Fin.last m) = 0}) (p' := {y | y.1 0 = 0})
      (T := {y | y.1 ∈ lastPlane (m + 1) k}) (T' := {y | y.1 ∈ coordPlane (m + 1) k})
      (fun y => by
        change reverse (m + 1) y.1 0 = 0 ↔ _
        rw [reverse_apply_zero]
        rfl)
      (fun y => reverse_mem_coordPlane_iff y.1) (S := S) (x := x)
    have hγ := exists_chart_iff (M := M) (reverse (m + 1))
      (p := {y | y (Fin.last m) = 0}) (p' := {y | y 0 = 0})
      (T := {y | y ∈ lastPlane (m + 1) k ∧ 0 ≤ y (Fin.last m)})
      (T' := {y | y ∈ coordPlane (m + 1) k ∧ 0 ≤ y 0})
      (fun y => by
        change reverse (m + 1) y 0 = 0 ↔ _
        rw [reverse_apply_zero]
        rfl)
      (fun y => by
        change reverse (m + 1) y ∈ coordPlane (m + 1) k ∧ 0 ≤ reverse (m + 1) y 0 ↔ _
        rw [reverse_mem_coordPlane_iff, reverse_apply_zero]
        rfl) (S := S) (x := x)
    constructor
    · rintro ⟨hn, ⟨hk, h⟩ | ⟨hk, h⟩⟩
      · exact Or.inl ⟨hk, hβ.1 h⟩
      · exact Or.inr ⟨hk, hγ.1 h⟩
    · rintro (⟨hk, h⟩ | ⟨hk, h⟩)
      · exact ⟨inferInstance, Or.inl ⟨hk, hβ.2 h⟩⟩
      · exact ⟨inferInstance, Or.inr ⟨hk, hγ.2 h⟩⟩

/-- **The printed inclusion.**  Near the origin of `ℝ⁴` there is a chart which carries the set `{0}`
into the plane of the last two coordinates, and yet the point is not a submanifold of
dimension `2`. -/
theorem exists_chart_image_subset_lastPlane :
    (∃ Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)),
      0 ∈ Φ.source ∧ Φ '' (Φ.source ∩ {0}) ⊆ lastPlane 4 2) ∧
      ¬ IsSubmanifold 4 2 ({0} : Set (EuclideanSpace ℝ (Fin 4))) := by
  refine ⟨⟨OpenPartialHomeomorph.refl _, mem_univ _, ?_⟩, not_isSubmanifold_singleton two_pos 0⟩
  rintro _ ⟨x, ⟨-, rfl⟩, rfl⟩
  exact fun i _ => rfl

end Checks.TopManifold
