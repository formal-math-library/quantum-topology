/-
The lifted capped body on which the static construction of null caps works.
-/
import Canon.Lemmas.DiscEmbedding.Good.CopySets
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Analysis.Complex.Circle

/-!
# A lifted capped body

The input of the static construction of caps with trivial labels: in a space `E` with an action of
the deck group, a thickened root surface with curve pairs, on each curve a thickened child stage,
on each curve of these a thickened cap, in coordinates in which everything that hangs on the curve
of half `h` leaves along `0 ≤ (sideFlip h w).re` with fibre `(across, w.im)`.  The only coincidences,
translates included, are these attachments, the common points at depth `0` of what hangs on the
two halves of one pair, where their curves cross, both with trivial group element, and plumbings
of caps, each with its element.

## Main definitions

* `DiscEmbedding.CopyInput`: this data.
-/

open Set Complex

namespace DiscEmbedding

/-- The representatives of the torus `ℂ / ℤ[i]`. -/
def torusSquare : Set ℂ :=
  {z | z.re ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2) ∧ z.im ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2)}

/-- The points within `δ` of one of the two curves of a torus. -/
def nearCurves (δ : ℝ) : Set ℂ := {z | |z.re| < δ ∨ |z.im| < δ}

/-- The point at depth `ρ` on the ray at the angle `s` of the unit disc. -/
noncomputable def collarPoint (s ρ : ℝ) : ℂ :=
  (1 - ρ : ℝ) * exp ((2 * Real.pi * s : ℝ) * Complex.I)

/-- **A lifted capped body.** The root surface has the curve pairs `ι`; the curve `c : ι × Bool`
bounds a stage with the pairs `J c`, whose curves bound caps. A plumbing `(k, x, k', y, g, b)`
says that the cap `k` at `x` meets the translate by `g` of the cap `k'` at `y` by the swap of
coordinates with flip `b`. -/
structure CopyInput (G E : Type*) [Group G] [TopologicalSpace E] [MulAction G E] where
  /-- The curve pairs of the root surface. -/
  ι : Type
  /-- The root surface. -/
  Ω₀ : Type
  /-- The child stages. -/
  Ω₁ : ι × Bool → Type
  /-- The curve pairs of the children. -/
  J : ι × Bool → Type
  /-- The topology of the root surface. -/
  [topΩ₀ : TopologicalSpace Ω₀]
  /-- The topologies of the children. -/
  [topΩ₁ : ∀ c, TopologicalSpace (Ω₁ c)]
  /-- The size of the coordinates. -/
  δ : ℝ
  /-- The coordinates of the root surface. -/
  φ₀ : Ω₀ × ℂ → E
  /-- The coordinates of the children. -/
  φ₁ : ∀ c, Ω₁ c × ℂ → E
  /-- The coordinates of the caps. -/
  φ₂ : (Σ c, J c × Bool) → ℂ × ℂ → E
  /-- The tori of the root surface. -/
  σ : ι → ℂ → Ω₀
  /-- The tori of the children. -/
  τ : ∀ c, J c → ℂ → Ω₁ c
  /-- The collars of the children, by angle and depth. -/
  rim : ∀ c, ℝ → ℝ → Ω₁ c
  /-- The plumbings of the caps, in both orders. -/
  pairs : Set ((Σ c, J c × Bool) × ℂ × (Σ c, J c × Bool) × ℂ × G × Bool)
  /-- The size is small. -/
  δ_pos : 0 < δ ∧ δ < 1 / 8
  /-- The coordinates of the root surface are continuous. -/
  continuous_φ₀ : ContinuousOn φ₀ {u | squareNorm u.2 < δ}
  /-- The coordinates of the children are continuous. -/
  continuous_φ₁ : ∀ c, ContinuousOn (φ₁ c) {u | squareNorm u.2 < δ}
  /-- The coordinates of the caps are continuous. -/
  continuous_φ₂ : ∀ k, ContinuousOn (φ₂ k) {u | ‖u.1‖ ≤ 1 ∧ squareNorm u.2 < δ}
  /-- The root surface meets its translates and itself only trivially. -/
  eq_root_root : ∀ (g : G) u u', squareNorm u.2 < δ → squareNorm u'.2 < δ →
    φ₀ u = g • φ₀ u' → g = 1 ∧ u = u'
  /-- The children meet one another and their translates only trivially, except where the curves
  of the two halves of a pair cross. -/
  eq_child_child : ∀ (g : G) c c' u u', squareNorm u.2 < δ → squareNorm u'.2 < δ →
    φ₁ c u = g • φ₁ c' u' → g = 1 ∧ ((∃ h : c' = c, u = h ▸ u') ∨
      c' = (c.1, !c.2) ∧ ∃ z ∈ torusSquare, ∃ t : ℝ, |z.re| < δ ∧ |z.im| < δ ∧
        u.1 = rim c (alongCoord c.2 z) 0 ∧ u.2 = ⟨acrossCoord c.2 z, t⟩ ∧
        u'.1 = rim c' (alongCoord c'.2 z) 0 ∧ u'.2 = ⟨acrossCoord c'.2 z, t⟩)
  /-- A child meets the root surface only in its collar along its curve. -/
  eq_child_root : ∀ (g : G) c u u', squareNorm u.2 < δ → squareNorm u'.2 < δ →
    φ₁ c u = g • φ₀ u' → g = 1 ∧ ∃ z ∈ torusSquare, |acrossCoord c.2 z| < δ ∧
      0 ≤ (sideFlip c.2 u'.2).re ∧
      u'.1 = σ c.1 z ∧ u.1 = rim c (alongCoord c.2 z) (sideFlip c.2 u'.2).re ∧
      u.2 = ⟨acrossCoord c.2 z, u'.2.im⟩
  /-- Caps miss the root surface. -/
  eq_cap_root : ∀ (g : G) k u u', ‖u.1‖ ≤ 1 → squareNorm u.2 < δ → squareNorm u'.2 < δ →
    φ₂ k u ≠ g • φ₀ u'
  /-- A cap meets the children only in its collar along its curve. -/
  eq_cap_child : ∀ (g : G) k c u u', ‖u.1‖ ≤ 1 → squareNorm u.2 < δ → squareNorm u'.2 < δ →
    φ₂ k u = g • φ₁ c u' → g = 1 ∧ ∃ h : c = k.1, ∃ z ∈ torusSquare,
      |acrossCoord k.2.2 z| < δ ∧ 0 ≤ (sideFlip k.2.2 u'.2).re ∧ (h ▸ u'.1) = τ k.1 k.2.1 z ∧
      u.1 = collarPoint (alongCoord k.2.2 z) (sideFlip k.2.2 u'.2).re ∧
      u.2 = ⟨acrossCoord k.2.2 z, u'.2.im⟩
  /-- Caps meet one another and their translates only at plumbings and where the curves of the two
  halves of a pair cross. -/
  eq_cap_cap : ∀ (g : G) k k' u u', ‖u.1‖ ≤ 1 → squareNorm u.2 < δ → ‖u'.1‖ ≤ 1 →
    squareNorm u'.2 < δ → φ₂ k u = g • φ₂ k' u' → g = 1 ∧ k = k' ∧ u = u' ∨
      (∃ x y b, (k, x, k', y, g, b) ∈ pairs ∧ squareNorm (u.1 - x) < δ ∧
        (u'.1 - y, u'.2) = plumbSwap b (u.1 - x, u.2)) ∨
      g = 1 ∧ k' = ⟨k.1, k.2.1, !k.2.2⟩ ∧ ∃ z ∈ torusSquare, ∃ t : ℝ, |z.re| < δ ∧ |z.im| < δ ∧
        u.1 = collarPoint (alongCoord k.2.2 z) 0 ∧ u.2 = ⟨acrossCoord k.2.2 z, t⟩ ∧
        u'.1 = collarPoint (alongCoord k'.2.2 z) 0 ∧ u'.2 = ⟨acrossCoord k'.2.2 z, t⟩
  /-- At a plumbing the two sheets coincide by the swap of coordinates. -/
  plumbed : ∀ k x k' y g b, (k, x, k', y, g, b) ∈ pairs → ∀ u v : ℂ, squareNorm u < δ →
    squareNorm v < δ → φ₂ k (x + u, v) = g • φ₂ k' (y + sheetFlip b v, sheetFlip b u)
  /-- The plumbings come in both orders. -/
  rev_mem : ∀ k x k' y g b, (k, x, k', y, g, b) ∈ pairs → (k', y, k, x, g⁻¹, b) ∈ pairs
  /-- The plumbings are away from the collars. -/
  pairs_norm : ∀ k x k' y g b, (k, x, k', y, g, b) ∈ pairs → ‖x‖ + 2 * δ < 1 - δ
  /-- A cap is glued to its curve. -/
  glue_cap : ∀ k z ρ t, z ∈ torusSquare → |acrossCoord k.2.2 z| < δ → ρ ∈ Ico 0 δ → |t| < δ →
    φ₂ k (collarPoint (alongCoord k.2.2 z) ρ, ⟨acrossCoord k.2.2 z, t⟩) =
      φ₁ k.1 (τ k.1 k.2.1 z, sideFlip k.2.2 ⟨ρ, t⟩)
  /-- A child is glued to its curve. -/
  glue_child : ∀ c z ρ t, z ∈ torusSquare → |acrossCoord c.2 z| < δ → ρ ∈ Ico 0 δ → |t| < δ →
    φ₁ c (rim c (alongCoord c.2 z) ρ, ⟨acrossCoord c.2 z, t⟩) = φ₀ (σ c.1 z, sideFlip c.2 ⟨ρ, t⟩)
  /-- The tori of the root surface are periodic. -/
  σ_periodic : ∀ i z, ∀ l ∈ gaussLattice, σ i (z + l) = σ i z
  /-- The tori of the children are periodic. -/
  τ_periodic : ∀ c j z, ∀ l ∈ gaussLattice, τ c j (z + l) = τ c j z
  /-- The tori of the root surface are continuous near their curves. -/
  continuous_σ : ∀ i, ContinuousOn (σ i) {z | ∃ l ∈ gaussLattice, z - l ∈ nearCurves δ}
  /-- The tori of the children are continuous near their curves. -/
  continuous_τ : ∀ c j, ContinuousOn (τ c j) {z | ∃ l ∈ gaussLattice, z - l ∈ nearCurves δ}
  /-- The collars of the children are continuous. -/
  continuous_rim : ∀ c, ContinuousOn (fun u : ℝ × ℝ => rim c u.1 u.2) (univ ×ˢ Icc 0 δ)
  /-- The collars of the children are neighbourhoods of their circles. -/
  isOpen_rim : ∀ c, ∀ a ≤ δ, IsOpen ((fun u : ℝ × ℝ => rim c u.1 u.2) ''
    (Ioc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Ico 0 a))
  /-- The tori of the root surface are disjoint near their curves. -/
  σ_inj : ∀ i i' z z', z ∈ torusSquare → z' ∈ torusSquare → z ∈ nearCurves δ →
    σ i z = σ i' z' → i = i' ∧ z = z'
  /-- The tori of a child are disjoint near their curves. -/
  τ_inj : ∀ c j j' z z', z ∈ torusSquare → z' ∈ torusSquare → z ∈ nearCurves δ →
    τ c j z = τ c j' z' → j = j' ∧ z = z'
  /-- The collar of a child is embedded. -/
  rim_inj : ∀ c s s' ρ ρ', s ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2) → s' ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2) →
    ρ ∈ Ico 0 δ → ρ' ∈ Ico 0 δ → rim c s ρ = rim c s' ρ' → s = s' ∧ ρ = ρ'
  /-- The collar of a child misses its curves. -/
  rim_ne_τ : ∀ c j z s ρ, z ∈ torusSquare → z ∈ nearCurves δ →
    ρ ∈ Ico 0 δ → rim c s ρ ≠ τ c j z

end DiscEmbedding
