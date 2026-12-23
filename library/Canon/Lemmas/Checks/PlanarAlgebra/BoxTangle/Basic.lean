import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Drawing
import Canon.Skein.Planar.BoxTangle

/-!
# Tangles in the standard box and their drawings

Jones's planar `k`-tangles lie in the standard `k`-box. They consist of strings and of boxes, which
are images of standard boxes under diffeomorphisms of the plane. In a drawing the boxes are replaced
by round discs, about vertices from which the strings run straight in given directions.

## Main definitions

* `Checks.BoxTangle.IsBoxIsotopy`: the isotopies that fix the boundary of the standard box.
* `Checks.BoxTangle.IsTurn`: turning a standard box so that all its marked points are on top.
* `Checks.BoxTangle.IsBoxDrawing`: a drawing of a list of slices in the standard box.
* `Checks.BoxTangle.IsNormal`: tangles that are straight near all boxes.
* `Checks.BoxTangle.IsShownBy`, `Checks.BoxTangle.IsDrawnBy`: a diffeomorphism or a homeomorphism
  carries a tangle onto a drawing.
-/

open Set Metric Filter Topology PlanarAlgebra FurtherNotions.PlanarIsotopy
open scoped ContDiff

noncomputable section

namespace Checks.BoxTangle

/-! ### Diffeomorphisms of the standard box -/

/-- A smooth isotopy of the plane that fixes the boundary of the standard `k`-box. -/
structure IsBoxIsotopy (k : ℕ) (Φ : ℝ → ℂ ≃ₜ ℂ) : Prop where
  smooth : ContDiff ℝ ∞ fun p : ℝ × ℂ => Φ p.1 p.2
  diffeo : ∀ t, IsOrientedDiffeo (Φ t)
  zero : ∀ z, Φ 0 z = z
  boundary : ∀ t, ∀ z ∈ frontier (standardBox k), Φ t z = z

/-- The map `φ` moves only points of a compact part of the open `k`-box. -/
def IsInside (k : ℕ) (φ : ℂ ≃ₜ ℂ) : Prop :=
  ∃ C ⊆ interior (standardBox k), IsCompact C ∧ ∀ z ∉ C, φ z = z

/-- The interior of the standard `k`-box. -/
theorem mem_interior_standardBox {k : ℕ} {z : ℂ} :
    z ∈ interior (standardBox k) ↔ z.re ∈ Ioo 0 ((k : ℝ) + 1) ∧ z.im ∈ Ioo 0 1 := by
  rw [show standardBox k = Icc 0 ((k : ℝ) + 1) ×ℂ Icc 0 1 from rfl, Complex.interior_reProdIm,
    interior_Icc, interior_Icc]
  rfl

namespace IsInside

variable {k : ℕ} {φ ψ : ℂ ≃ₜ ℂ}

/-- The points outside the open box are fixed. -/
theorem apply_eq (h : IsInside k φ) {z : ℂ} (hz : z ∉ interior (standardBox k)) : φ z = z :=
  let ⟨_, hC, _, hφ⟩ := h
  hφ z fun h => hz (hC h)

/-- The open box is preserved. -/
theorem mem_interior_iff (h : IsInside k φ) {z : ℂ} :
    φ z ∈ interior (standardBox k) ↔ z ∈ interior (standardBox k) := by
  refine ⟨fun hz => by_contra fun h' => h' (h.apply_eq h' ▸ hz), fun hz => by_contra fun h' => ?_⟩
  exact h' (by rwa [φ.injective (h.apply_eq h')])

/-- The closed box is preserved. -/
theorem mem_standardBox_iff (h : IsInside k φ) {z : ℂ} :
    φ z ∈ standardBox k ↔ z ∈ standardBox k := by
  by_cases hz : z ∈ interior (standardBox k)
  · exact iff_of_true (interior_subset (h.mem_interior_iff.2 hz)) (interior_subset hz)
  · rw [h.apply_eq hz]

/-- The identity moves no point. -/
theorem refl (k : ℕ) : IsInside k (.refl ℂ) :=
  ⟨∅, empty_subset _, isCompact_empty, fun _ _ => rfl⟩

/-- The inverse map moves the same points. -/
theorem symm (h : IsInside k φ) : IsInside k φ.symm :=
  let ⟨C, hC, hCc, hφ⟩ := h
  ⟨C, hC, hCc, fun z hz => φ.symm_apply_eq.2 (hφ z hz).symm⟩

/-- One map after the other moves only points that one of them moves. -/
theorem trans (h : IsInside k φ) (h' : IsInside k ψ) : IsInside k (φ.trans ψ) :=
  let ⟨C, hC, hCc, hφ⟩ := h
  let ⟨D, hD, hDc, hψ⟩ := h'
  ⟨C ∪ D, union_subset hC hD, hCc.union hDc, fun z hz => by
    rw [φ.trans_apply, hφ z fun h => hz (.inl h), hψ z fun h => hz (.inr h)]⟩

end IsInside

/-! ### Spokes and turns -/

/-- The centre of the standard `m`-box. -/
def centre (m : ℕ) : ℂ := ⟨((m : ℝ) + 1) / 2, 1 / 2⟩

/-- The ray from the centre of the standard `m`-box through its marked point `j`. -/
def spoke (m : ℕ) (j : Fin (2 * m)) : Set ℂ :=
  {z | ∃ t : ℝ, 0 < t ∧ z = centre m + t * (standardBoxMark m j - centre m)}

/-- The rays from the centre of the standard `m`-box through its marked points. -/
def spokes (m : ℕ) : Set ℂ := ⋃ j, spoke m j

/-- The turn `J` of the standard `m`-box about its centre, scaled by `s`: outside a small disc it
maps rays to rays, the marked points come to lie in the directions of a picture, and the left side
of the box comes to lie below. -/
structure IsTurn (m : ℕ) (s : ℝ) (J : ℂ ≃ₜ ℂ) : Prop where
  diffeo : IsOrientedDiffeo J
  pos : 0 < s
  norm_eq : ∀ z, ‖J z‖ = s * ‖z - centre m‖
  ray : ∀ z, 1 / 4 ≤ ‖z - centre m‖ → ∀ t : ℝ, 1 ≤ t →
    J (centre m + t * (z - centre m)) = t * J z
  left : ∀ t : ℝ, 1 / 4 ≤ t → J (centre m - t) = -(s * t * Complex.I)
  mark : ∀ j : Fin (2 * m), J (standardBoxMark m j) = ‖J (standardBoxMark m j)‖ * markDir (2 * m) j
  subset : J '' standardBox m ⊆ ball 0 1

/-! ### Drawings in the standard box -/

/-- The abscissas of the strings at the edges of the standard `k`-box, seen from its middle. -/
def places (k : ℕ) : Set ℝ := {x | ∃ j < k, x = (j : ℝ) + 1 - (k + 1) / 2}

variable {ι : Type}

/-- The set `S` is a drawing of the list `u` in the standard `k`-box, with `k` strings below and `k`
above, which are vertical near the edges of the box and outside. About every vertex `v i` there is a
disc of radius `2 ρ i` in which `S` consists of the rays to the marked points. -/
structure IsBoxDrawing (X : ι → ShadedPlanar.Colour) (k : ℕ) (u : List (ShadedPlanar.Slice ι))
    (v : ι → ℂ) (ρ : ι → ℝ) (S : Set ℂ) : Prop where
  isDrawing : ∃ δ ∈ Ioo (0 : ℝ) (1 / 2), IsDrawing X (fun i => v i - (((k : ℝ) + 1) / 2 : ℝ)) δ
    (1 - δ) (((k : ℝ) + 1) / 2) (places k) u (places k)
    ((fun z => z - (((k : ℝ) + 1) / 2 : ℝ)) '' S)
  pos : ∀ i, 0 < ρ i
  subset : ∀ i, closedBall (v i) (2 * ρ i) ⊆ interior (standardBox k)
  disjoint : Pairwise fun i j => Disjoint (closedBall (v i) (2 * ρ i)) (closedBall (v j) (2 * ρ j))
  mem_iff : ∀ i, ∀ z ∈ closedBall (v i) (2 * ρ i), z ∈ S ↔ z - v i ∈ cone (2 * (X i).2)

/-- The strings `A` and the boxes `c i`, of sizes `m i`, in the standard `k`-box are in normal
position: the strings are vertical near the upper and the lower edge, and they are spokes near the
inner boxes. -/
structure IsNormal (k : ℕ) (J : ℕ → ℂ ≃ₜ ℂ) (A : Set ℂ) (m : ι → ℕ) (c : ι → ℂ ≃ₜ ℂ) : Prop where
  isClosed : IsClosed (A ∩ standardBox k)
  re_pos : ∀ z ∈ A ∩ standardBox k, 0 < z.re ∧ z.re < k + 1
  vertical : ∃ δ > 0, ∀ z ∈ standardBox k, z.im ≤ δ ∨ 1 - δ ≤ z.im →
    (z ∈ A ↔ ∃ j < k, z.re = (j : ℝ) + 1)
  chart : ∀ i, IsOrientedDiffeo (c i)
  inside : ∀ i z, ‖J (m i) z‖ ≤ 3 → c i z ∈ interior (standardBox k)
  disjoint : Pairwise fun i j =>
    Disjoint (c i '' {z | ‖J (m i) z‖ ≤ 3}) (c j '' {z | ‖J (m j) z‖ ≤ 3})
  inner : ∀ i z, ‖J (m i) z‖ ≤ 3 →
    (c i z ∈ A ↔ z ∈ spokes (m i) ∧ z ∉ interior (standardBox (m i)))
  curve : ∀ z ∈ A ∩ interior (standardBox k), (∀ i, z ∉ c i '' standardBox (m i)) → IsCurveAt A z

/-- The diffeomorphism `Θ` of the box carries the strings and boxes of a tangle in normal position
onto the drawing `S` with round discs: the box `i` with its surroundings onto the disc `i`. -/
structure IsShownBy (k : ℕ) (J : ℕ → ℂ ≃ₜ ℂ) (A : Set ℂ) (m : ι → ℕ) (c : ι → ℂ ≃ₜ ℂ) (v : ι → ℂ)
    (ρ : ι → ℝ) (S : Set ℂ) (Θ : ℂ ≃ₜ ℂ) : Prop where
  diffeo : IsOrientedDiffeo Θ
  isInside : IsInside k Θ
  inner : ∀ i z, ‖J (m i) z‖ ≤ 1 → Θ (c i z) = v i + ρ i * J (m i) z
  mem_iff : ∀ z ∈ standardBox k, (∀ i, Θ z ∉ ball (v i) (ρ i)) → (z ∈ A ↔ Θ z ∈ S)

/-- The homeomorphism `θ`, which fixes all points outside the open `k`-box, carries the boxes `c i`
onto the discs of the drawing `S` and the strings onto the strings. The marked points of the boxes
and the intervals between them go where the turns `J` say. -/
structure IsDrawnBy (k : ℕ) (J : ℕ → ℂ ≃ₜ ℂ) (A : Set ℂ) (m : ι → ℕ) (c : ι → ℂ ≃ₜ ℂ) (v : ι → ℂ)
    (ρ : ι → ℝ) (S : Set ℂ) (θ : ℂ ≃ₜ ℂ) : Prop where
  fix : ∀ z ∉ interior (standardBox k), θ z = z
  image_inner : ∀ i, θ '' (c i '' standardBox (m i)) = closedBall (v i) (ρ i)
  mem_iff : ∀ z ∈ standardBox k, (∀ i, z ∉ c i '' interior (standardBox (m i))) →
    (z ∈ A ↔ θ z ∈ S)
  mark : ∀ i j, θ (c i (standardBoxMark (m i) j)) = v i + ρ i * markDir (2 * m i) j
  gap : ∀ i, ∀ z ∈ frontier (standardBox (m i)), z ∉ range (standardBoxMark (m i)) →
    θ (c i z) ∈ connectedComponentIn (sphere (v i) (ρ i) \ S)
      (v i + ρ i * (J (m i) z / ‖J (m i) z‖))

end Checks.BoxTangle

end
