/-
The piecewise affine map which straightens the corner where a product is attached to a band.
-/
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Analysis.Real.Sqrt

/-!
# Straightening a corner

In the plane let `L` be the union of `[-1, 1] × [0, 1]` and `[0, 1] × [-1, 0]`: a band with a
product attached below its right half.  The map `(u, t) ↦ (squeezeSpread u t, squeezeHeight u t)`,
affine on four triangles with apex `(1/2, 1)`, carries the rectangle `[-1, 1] × [0, 1]`
homeomorphically onto `L`, fixes the left edge and the top edge, and stretches the right edge.

## Main results

* `FiniteTypeFoundations.squeeze_unsqueeze`, `unsqueeze_squeeze`, `squeeze_mem`, `unsqueeze_mem`.
-/

noncomputable section

namespace FiniteTypeFoundations

/-- The horizontal coordinate of the image of `(u, t)`. -/
def squeezeSpread (u t : ℝ) : ℝ := u + max 0 (min (u + 1 - 3 * t / 2) (t / 2 - u))

/-- The vertical coordinate of the image of `(u, t)`. -/
def squeezeHeight (u t : ℝ) : ℝ := t - max 0 (min (2 * u + 1 - 2 * t) (1 - t))

/-- The horizontal coordinate of the preimage of `(s, η)`. -/
def unsqueezeSpread (s η : ℝ) : ℝ :=
  s - max 0 (min ((s + 1 - 3 * η / 2) / 2) ((η + 1 - 4 * s) / 2))

/-- The vertical coordinate of the preimage of `(s, η)`. -/
def unsqueezeHeight (s η : ℝ) : ℝ := max η (min (2 * s) ((η + 1) / 2))

/-- The four affine pieces of the map. -/
theorem squeeze_cases {u t : ℝ} (ht : t ≤ 1) :
    (u + 1 - 3 * t / 2 ≤ 0 ∧ squeezeSpread u t = u ∧ squeezeHeight u t = t) ∨
    (0 ≤ u + 1 - 3 * t / 2 ∧ 2 * u + 1 - 2 * t ≤ 0 ∧
      squeezeSpread u t = u + (u + 1 - 3 * t / 2) ∧ squeezeHeight u t = t) ∨
    (0 ≤ 2 * u + 1 - 2 * t ∧ u ≤ t / 2 ∧
      squeezeSpread u t = t / 2 ∧ squeezeHeight u t = 3 * t - 2 * u - 1) ∨
    (t / 2 ≤ u ∧ squeezeSpread u t = u ∧ squeezeHeight u t = 2 * t - 1) := by
  rcases le_total (u + 1 - 3 * t / 2) 0 with h₁ | h₁
  · refine .inl ⟨h₁, ?_, ?_⟩
    · rw [squeezeSpread, max_eq_left ((min_le_left _ _).trans h₁), add_zero]
    · rw [squeezeHeight, max_eq_left ((min_le_left _ _).trans (by linarith)), sub_zero]
  rcases le_total (2 * u + 1 - 2 * t) 0 with h₂ | h₂
  · refine .inr (.inl ⟨h₁, h₂, ?_, ?_⟩)
    · rw [squeezeSpread, min_eq_left (by linarith), max_eq_right h₁]
    · rw [squeezeHeight, max_eq_left ((min_le_left _ _).trans h₂), sub_zero]
  rcases le_total u (t / 2) with h₃ | h₃
  · refine .inr (.inr (.inl ⟨h₂, h₃, ?_, ?_⟩))
    · rw [squeezeSpread, min_eq_right (by linarith), max_eq_right (by linarith)]; ring
    · rw [squeezeHeight, min_eq_left (by linarith), max_eq_right h₂]; ring
  · refine .inr (.inr (.inr ⟨h₃, ?_, ?_⟩))
    · rw [squeezeSpread, max_eq_left ((min_le_right _ _).trans (by linarith)), add_zero]
    · rw [squeezeHeight, min_eq_right (by linarith), max_eq_right (by linarith)]; ring

/-- The four affine pieces of the inverse. -/
theorem unsqueeze_cases {s η : ℝ} (hη : η ≤ 1) :
    (s + 1 - 3 * η / 2 ≤ 0 ∧ unsqueezeSpread s η = s ∧ unsqueezeHeight s η = η) ∨
    (0 ≤ s + 1 - 3 * η / 2 ∧ 2 * s ≤ η ∧
      unsqueezeSpread s η = s - (s + 1 - 3 * η / 2) / 2 ∧ unsqueezeHeight s η = η) ∨
    (η ≤ 2 * s ∧ 4 * s ≤ η + 1 ∧
      unsqueezeSpread s η = s - (η + 1 - 4 * s) / 2 ∧ unsqueezeHeight s η = 2 * s) ∨
    (η + 1 ≤ 4 * s ∧ unsqueezeSpread s η = s ∧ unsqueezeHeight s η = (η + 1) / 2) := by
  rcases le_total (s + 1 - 3 * η / 2) 0 with h₁ | h₁
  · refine .inl ⟨h₁, ?_, ?_⟩
    · rw [unsqueezeSpread, max_eq_left ((min_le_left _ _).trans (by linarith)), sub_zero]
    · rw [unsqueezeHeight, max_eq_left ((min_le_left _ _).trans (by linarith))]
  rcases le_total (2 * s) η with h₂ | h₂
  · refine .inr (.inl ⟨h₁, h₂, ?_, ?_⟩)
    · rw [unsqueezeSpread, min_eq_left (by linarith), max_eq_right (by linarith)]
    · rw [unsqueezeHeight, max_eq_left ((min_le_left _ _).trans h₂)]
  rcases le_total (4 * s) (η + 1) with h₃ | h₃
  · refine .inr (.inr (.inl ⟨h₂, h₃, ?_, ?_⟩))
    · rw [unsqueezeSpread, min_eq_right (by linarith), max_eq_right (by linarith)]
    · rw [unsqueezeHeight, min_eq_left (by linarith), max_eq_right h₂]
  · refine .inr (.inr (.inr ⟨h₃, ?_, ?_⟩))
    · rw [unsqueezeSpread, max_eq_left ((min_le_right _ _).trans (by linarith)), sub_zero]
    · rw [unsqueezeHeight, min_eq_right (by linarith), max_eq_right (by linarith)]

/-- The rectangle goes into `L`. -/
theorem squeeze_mem {u t : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    squeezeSpread u t ∈ Set.Icc (-1 : ℝ) 1 ∧ squeezeHeight u t ∈ Set.Icc (-1 : ℝ) 1 ∧
      (squeezeSpread u t < 0 → 0 ≤ squeezeHeight u t) := by
  obtain ⟨hu0, hu1⟩ := hu
  obtain ⟨ht0, ht1⟩ := ht
  rcases squeeze_cases (u := u) ht1 with ⟨a, e, e'⟩ | ⟨a, b, e, e'⟩ | ⟨a, b, e, e'⟩ | ⟨a, e, e'⟩ <;>
    rw [e, e'] <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, fun h => ?_⟩ <;> linarith

/-- `L` goes into the rectangle. -/
theorem unsqueeze_mem {s η : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) (hη : η ∈ Set.Icc (-1 : ℝ) 1)
    (h : s < 0 → 0 ≤ η) :
    unsqueezeSpread s η ∈ Set.Icc (-1 : ℝ) 1 ∧ unsqueezeHeight s η ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨hs0, hs1⟩ := hs
  obtain ⟨hη0, hη1⟩ := hη
  rcases le_or_gt 0 s with h0 | h0
  · rcases unsqueeze_cases (s := s) hη1 with ⟨a, e, e'⟩ | ⟨a, b, e, e'⟩ | ⟨a, b, e, e'⟩ |
      ⟨a, e, e'⟩ <;> rw [e, e'] <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
  · have := h h0
    rcases unsqueeze_cases (s := s) hη1 with ⟨a, e, e'⟩ | ⟨a, b, e, e'⟩ | ⟨a, b, e, e'⟩ |
      ⟨a, e, e'⟩ <;> rw [e, e'] <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

/-- The inverse on the left. -/
theorem unsqueeze_squeeze {u t : ℝ} (ht : t ≤ 1) :
    unsqueezeSpread (squeezeSpread u t) (squeezeHeight u t) = u ∧
      unsqueezeHeight (squeezeSpread u t) (squeezeHeight u t) = t := by
  rcases squeeze_cases (u := u) ht with ⟨a, e, e'⟩ | ⟨a, b, e, e'⟩ | ⟨a, b, e, e'⟩ | ⟨a, e, e'⟩ <;>
    rw [e, e']
  · rcases unsqueeze_cases (s := u) ht with ⟨c, d, d'⟩ | ⟨c, c', d, d'⟩ | ⟨c, c', d, d'⟩ |
      ⟨c, d, d'⟩ <;> rw [d, d'] <;> constructor <;> linarith
  · rcases unsqueeze_cases (s := u + (u + 1 - 3 * t / 2)) ht with ⟨c, d, d'⟩ | ⟨c, c', d, d'⟩ |
      ⟨c, c', d, d'⟩ | ⟨c, d, d'⟩ <;> rw [d, d'] <;> constructor <;> linarith
  · rcases unsqueeze_cases (s := t / 2) (η := 3 * t - 2 * u - 1) (by linarith) with ⟨c, d, d'⟩ |
      ⟨c, c', d, d'⟩ | ⟨c, c', d, d'⟩ | ⟨c, d, d'⟩ <;> rw [d, d'] <;> constructor <;> linarith
  · rcases unsqueeze_cases (s := u) (η := 2 * t - 1) (by linarith) with ⟨c, d, d'⟩ |
      ⟨c, c', d, d'⟩ | ⟨c, c', d, d'⟩ | ⟨c, d, d'⟩ <;> rw [d, d'] <;> constructor <;> linarith

/-- The inverse on the right. -/
theorem squeeze_unsqueeze {s η : ℝ} (hη : η ≤ 1) :
    squeezeSpread (unsqueezeSpread s η) (unsqueezeHeight s η) = s ∧
      squeezeHeight (unsqueezeSpread s η) (unsqueezeHeight s η) = η := by
  rcases unsqueeze_cases (s := s) hη with ⟨a, e, e'⟩ | ⟨a, b, e, e'⟩ | ⟨a, b, e, e'⟩ |
    ⟨a, e, e'⟩ <;> rw [e, e']
  · rcases squeeze_cases (u := s) hη with ⟨c, d, d'⟩ | ⟨c, c', d, d'⟩ | ⟨c, c', d, d'⟩ |
      ⟨c, d, d'⟩ <;> rw [d, d'] <;> constructor <;> linarith
  · rcases squeeze_cases (u := s - (s + 1 - 3 * η / 2) / 2) hη with ⟨c, d, d'⟩ | ⟨c, c', d, d'⟩ |
      ⟨c, c', d, d'⟩ | ⟨c, d, d'⟩ <;> rw [d, d'] <;> constructor <;> linarith
  · rcases squeeze_cases (u := s - (η + 1 - 4 * s) / 2) (t := 2 * s) (by linarith) with ⟨c, d, d'⟩ |
      ⟨c, c', d, d'⟩ | ⟨c, c', d, d'⟩ | ⟨c, d, d'⟩ <;> rw [d, d'] <;> constructor <;> linarith
  · rcases squeeze_cases (u := s) (t := (η + 1) / 2) (by linarith) with ⟨c, d, d'⟩ |
      ⟨c, c', d, d'⟩ | ⟨c, c', d, d'⟩ | ⟨c, d, d'⟩ <;> rw [d, d'] <;> constructor <;> linarith

/-- Both coordinates are continuous. -/
theorem continuous_squeeze :
    Continuous (fun p : ℝ × ℝ => squeezeSpread p.1 p.2) ∧
      Continuous (fun p : ℝ × ℝ => squeezeHeight p.1 p.2) := by
  constructor <;> simp only [squeezeSpread, squeezeHeight] <;> fun_prop

/-- The top edge is fixed, the left edge is fixed, the right edge is stretched, and the bottom
edge bends round the corner. -/
theorem squeeze_edges :
    (∀ u : ℝ, squeezeSpread u 1 = u ∧ squeezeHeight u 1 = 1) ∧
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 → squeezeSpread (-1) t = -1 ∧ squeezeHeight (-1) t = t) ∧
    (∀ t : ℝ, t ≤ 1 → squeezeSpread 1 t = 1 ∧ squeezeHeight 1 t = 2 * t - 1) ∧
    (∀ u : ℝ, 0 ≤ u → squeezeSpread u 0 = u ∧ squeezeHeight u 0 = -1) ∧
    (∀ u ∈ Set.Icc (-1 / 2 : ℝ) 0, squeezeSpread u 0 = 0 ∧ squeezeHeight u 0 = -2 * u - 1) ∧
    ∀ u ∈ Set.Icc (-1 : ℝ) (-1 / 2), squeezeSpread u 0 = 2 * u + 1 ∧ squeezeHeight u 0 = 0 := by
  refine ⟨fun u => ?_, fun t h0 h1 => ?_, fun t h1 => ?_, fun u h0 => ?_, fun u hu => ?_,
    fun u hu => ?_⟩
  · rcases squeeze_cases (u := u) (le_refl (1 : ℝ)) with ⟨c, d, d'⟩ | ⟨c, c', d, d'⟩ |
      ⟨c, c', d, d'⟩ | ⟨c, d, d'⟩ <;> rw [d, d'] <;> constructor <;> linarith
  · rcases squeeze_cases (u := -1) h1 with ⟨c, d, d'⟩ | ⟨c, c', d, d'⟩ | ⟨c, c', d, d'⟩ |
      ⟨c, d, d'⟩ <;> rw [d, d'] <;> constructor <;> linarith
  · rcases squeeze_cases (u := 1) h1 with ⟨c, d, d'⟩ | ⟨c, c', d, d'⟩ | ⟨c, c', d, d'⟩ |
      ⟨c, d, d'⟩ <;> rw [d, d'] <;> constructor <;> linarith
  · rcases squeeze_cases (u := u) (zero_le_one (α := ℝ)) with ⟨c, d, d'⟩ | ⟨c, c', d, d'⟩ |
      ⟨c, c', d, d'⟩ | ⟨c, d, d'⟩ <;> rw [d, d'] <;> constructor <;> linarith
  · rcases squeeze_cases (u := u) (zero_le_one (α := ℝ)) with ⟨c, d, d'⟩ | ⟨c, c', d, d'⟩ |
      ⟨c, c', d, d'⟩ | ⟨c, d, d'⟩ <;> rw [d, d'] <;> constructor <;> linarith [hu.1, hu.2]
  · rcases squeeze_cases (u := u) (zero_le_one (α := ℝ)) with ⟨c, d, d'⟩ | ⟨c, c', d, d'⟩ |
      ⟨c, c', d, d'⟩ | ⟨c, d, d'⟩ <;> rw [d, d'] <;> constructor <;> linarith [hu.1, hu.2]

end FiniteTypeFoundations

end
