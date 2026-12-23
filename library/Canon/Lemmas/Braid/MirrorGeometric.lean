/-
The reflection of space in the plane of the picture of a braid, and the mirror image of a
geometric braid.
-/
import Canon.Braid.Box
import Canon.Braid.Representative
import Canon.Lemmas.Braid.GeometricSymmetry
import Canon.Lemmas.Braid.Mirror

/-!
# Mirror images of geometric braids

The reflection of space in the plane of the picture of a braid, `(x, y, z) ↦ (x, -y, z)`, maps
the box of geometric braids and the trivial braid to themselves.  It maps a braid that
represents an element `b` of the braid group to a braid that represents the mirror image of `b`.

## Main definitions and results

* `Braid.pictureReflection`: the reflection, a linear isometry of space.
* `Braid.image_pictureReflection_braidBox`, `Braid.image_pictureReflection_geometricBraid`: its
  effect on the box and on the geometric braid of a word.
* `Braid.IsGeometricBraidOf.mirror`: the mirror image of a braid of class `b` is a braid of
  class `Braid.BraidGroup.mirror n b`.
-/

namespace Braid

open scoped ContDiff

/-- The reflection of space in the plane of the picture of a braid: the plane spanned by the
first and the third coordinate axes. -/
noncomputable def pictureReflection :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (ℝ ∙ (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))ᗮ.reflection

/-- The reflection changes the sign of the second coordinate. -/
theorem pictureReflection_apply (p : EuclideanSpace ℝ (Fin 3)) :
    pictureReflection p = !₂[p 0, -p 1, p 2] := by
  have h : pictureReflection p = p - (2 * p 1) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
    unfold pictureReflection
    rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
    simp [EuclideanSpace.inner_single_left, two_mul, add_smul, two_nsmul]
  rw [h]
  ext j
  fin_cases j
  · simp
  · simp
    ring
  · simp

/-- The reflection is an involution. -/
@[simp]
theorem pictureReflection_pictureReflection (p : EuclideanSpace ℝ (Fin 3)) :
    pictureReflection (pictureReflection p) = p :=
  Submodule.reflection_reflection _ p

/-- The reflection maps the box of geometric braids to itself. -/
theorem pictureReflection_mem_braidBox_iff {n : ℕ} {p : EuclideanSpace ℝ (Fin 3)} :
    pictureReflection p ∈ braidBox n ↔ p ∈ braidBox n := by
  rw [pictureReflection_apply]
  show (-1 / 2 ≤ (!₂[p 0, -p 1, p 2] : EuclideanSpace ℝ (Fin 3)) 0 ∧
    (!₂[p 0, -p 1, p 2] : EuclideanSpace ℝ (Fin 3)) 0 ≤ n - 1 / 2 ∧
    -1 ≤ (!₂[p 0, -p 1, p 2] : EuclideanSpace ℝ (Fin 3)) 1 ∧
    (!₂[p 0, -p 1, p 2] : EuclideanSpace ℝ (Fin 3)) 1 ≤ 1 ∧
    0 ≤ (!₂[p 0, -p 1, p 2] : EuclideanSpace ℝ (Fin 3)) 2 ∧
    (!₂[p 0, -p 1, p 2] : EuclideanSpace ℝ (Fin 3)) 2 ≤ 1) ↔
    (-1 / 2 ≤ p 0 ∧ p 0 ≤ n - 1 / 2 ∧ -1 ≤ p 1 ∧ p 1 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨h1, h2, by linarith, by linarith, h5, h6⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨h1, h2, by linarith, by linarith, h5, h6⟩

/-- The image of the box of geometric braids under the reflection is the box. -/
theorem image_pictureReflection_braidBox (n : ℕ) :
    pictureReflection '' braidBox n = braidBox n := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact pictureReflection_mem_braidBox_iff.2 hq
  · intro hp
    exact ⟨pictureReflection p, pictureReflection_mem_braidBox_iff.2 hp,
      pictureReflection_pictureReflection p⟩

/-- The image under the reflection of the geometric braid of a word is the geometric braid of
the word in which every letter is replaced by its inverse. -/
theorem image_pictureReflection_geometricBraid {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    pictureReflection '' geometricBraid w = geometricBraid (w.map fun a => (a.1, !a.2)) := by
  ext p
  rw [mem_geometricBraid_map_not, ← pictureReflection_apply]
  constructor
  · rintro ⟨q, hq, rfl⟩
    rwa [pictureReflection_pictureReflection]
  · intro hp
    exact ⟨pictureReflection p, hp, pictureReflection_pictureReflection p⟩

/-- The reflection maps the trivial braid to itself. -/
theorem image_pictureReflection_geometricBraid_nil (n : ℕ) :
    pictureReflection '' geometricBraid ([] : List (Fin (n - 1) × Bool)) =
      geometricBraid ([] : List (Fin (n - 1) × Bool)) :=
  image_pictureReflection_geometricBraid []

/-- The image under the reflection of a union of graphs of curves over the height is the union
of the graphs of the complex conjugate curves. -/
theorem image_pictureReflection_graphs {n : ℕ} (f : Fin n → ℝ → ℂ) :
    pictureReflection '' {p | ∃ (k : Fin n) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
        p = !₂[(f k s).re, (f k s).im, 1 - s]} =
      {p | ∃ (k : Fin n) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
        p = !₂[((starRingEnd ℂ) (f k s)).re, ((starRingEnd ℂ) (f k s)).im, 1 - s]} := by
  ext p
  constructor
  · rintro ⟨q, ⟨k, s, h0, h1, rfl⟩, rfl⟩
    refine ⟨k, s, h0, h1, ?_⟩
    rw [pictureReflection_apply]
    simp
  · rintro ⟨k, s, h0, h1, rfl⟩
    refine ⟨!₂[(f k s).re, (f k s).im, 1 - s], ⟨k, s, h0, h1, rfl⟩, ?_⟩
    rw [pictureReflection_apply]
    simp

/-- The mirror image, in the plane of the picture, of a braid that represents the element `b` of
the braid group is a braid that represents the mirror image of `b`. -/
theorem IsGeometricBraidOf.mirror {n : ℕ} {b : BraidGroup n}
    {β : Set (EuclideanSpace ℝ (Fin 3))} (h : IsGeometricBraidOf b β) :
    IsGeometricBraidOf (BraidGroup.mirror n b) (pictureReflection '' β) := by
  obtain ⟨w, Γ, hb, hΓ, hend, hinj, hbd, h0, h1⟩ := h
  refine ⟨w.map fun a => (a.1, !a.2), fun v k s => (starRingEnd ℂ) (Γ v k s), ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [← hb, BraidGroup.mirror_mk_mk]
  · intro k
    exact Complex.conjCLE.contDiff.comp (hΓ k)
  · intro v hv k
    refine ⟨?_, ?_⟩
    · show (starRingEnd ℂ) (Γ v k 0) = _
      rw [(hend v hv k).1, Complex.conj_natCast]
    · show (starRingEnd ℂ) (Γ v k 1) = (starRingEnd ℂ) (Γ 0 k 1)
      rw [(hend v hv k).2]
  · intro v hv s hs a a' haa'
    exact hinj v hv s hs ((starRingEnd ℂ).injective haa')
  · intro v hv s hs k
    show -1 / 2 < ((starRingEnd ℂ) (Γ v k s)).re ∧ ((starRingEnd ℂ) (Γ v k s)).re < n - 1 / 2 ∧
      |((starRingEnd ℂ) (Γ v k s)).im| < 1
    rw [Complex.conj_re, Complex.conj_im, abs_neg]
    exact hbd v hv s hs k
  · rw [← image_pictureReflection_geometricBraid, h0, image_pictureReflection_graphs]
  · rw [h1, image_pictureReflection_graphs]

end Braid
