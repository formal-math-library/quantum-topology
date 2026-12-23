/-
Degenerations of branched covers of the sphere, and of their total spaces.
-/
import Canon.Lemmas.BareCurves.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Degenerations of Riemann surfaces

Branched covers of the sphere with a bounded number of branch values have a limit along an
ultrafilter: the branch values form clusters, each cluster has its own coordinate of the plane, and
in each coordinate the covers tend to one.  What is left of the surfaces lies in discs and annuli.

## Main definitions

* `BareCurves.IsScaling`: the coordinates for the clusters of finite sets of the plane.
* `BareCurves.IsCoverLimit`: the limit of the covers in these coordinates.
* `BareCurves.IsDegeneration`: the limit of the surfaces, without the covers.
-/

open Filter Function MeasureTheory Set Topology
open scoped ComplexConjugate Manifold OnePoint

noncomputable section

namespace BareCurves

/-- The set `K` of the plane is compact and does not meet the finite set `E` of the sphere. -/
def IsCompactOff (E : Finset (OnePoint ℂ)) (K : Set ℂ) : Prop :=
  IsCompact K ∧ ∀ v ∈ K, (v : OnePoint ℂ) ∉ E

/-- Along the filter `l` the finite sets `Z a` of points of the plane have the **scales**
`v ↦ c i a + r i a * v`, and `s` is the complex conjugation on the scales.

In the coordinate of the scale `i` the points of `Z a` tend to the finite set `E i` of ends, one of
which is the point at infinity.  Different scales see different parts of the plane.  What none of
them sees lies in open sets with at most two ends that are small for every measure resolved by
`Z a`. -/
structure IsScaling {α : Type*} (l : Filter α) (Z : α → Finset ℂ) {m : ℕ} (s : Fin m → Fin m)
    (c : Fin m → α → ℂ) (r : Fin m → α → ℝ) (E : Fin m → Finset (OnePoint ℂ)) : Prop where
  involutive : Involutive s
  eventually_conj : ∀ᶠ a in l, ∀ i, 0 < r i a ∧ c (s i) a = conj (c i a) ∧ r (s i) a = r i a
  infty_mem : ∀ i, ∞ ∈ E i
  conj_mem : ∀ i (v : ℂ), (v : OnePoint ℂ) ∈ E i → ((conj v : ℂ) : OnePoint ℂ) ∈ E (s i)
  eventually_notMem : ∀ i K, IsCompactOff (E i) K → ∀ᶠ a in l, ∀ v ∈ K, c i a + r i a * v ∉ Z a
  eventually_ne : ∀ i j K K', i ≠ j → IsCompactOff (E i) K → IsCompactOff (E j) K' →
    ∀ᶠ a in l, ∀ v ∈ K, ∀ v' ∈ K', c i a + r i a * v ≠ c j a + r j a * v'
  exists_cells : ∀ U : Fin m → OnePoint ℂ → Set (OnePoint ℂ), (∀ i, ∀ e ∈ E i, U i e ∈ 𝓝 e) →
    ∃ K : Fin m → Set ℂ, (∀ i, IsCompactOff (E i) (K i)) ∧
      ∀ᶠ a in l, ∀ w : OnePoint ℂ, (∃ i, ∃ v ∈ K i, w = ((c i a + r i a * v : ℂ) : OnePoint ℂ)) ∨
        ∃ N, IsOpen N ∧ w ∈ N ∧ N ≠ univ ∧
          (∀ ħ ν, IsResolved ħ (Z a) ν → ν ((↑) ⁻¹' N \ ↑(Z a)) ≤ ENNReal.ofReal ħ) ∧
          ∃ i, ∃ e ∈ E i, ∃ j, ∃ e' ∈ E j, ∀ w' ∈ frontier N,
            (∃ v ∈ K i, (v : OnePoint ℂ) ∈ U i e ∧ w' = ((c i a + r i a * v : ℂ) : OnePoint ℂ)) ∨
            ∃ v ∈ K j, (v : OnePoint ℂ) ∈ U j e' ∧ w' = ((c j a + r j a * v : ℂ) : OnePoint ℂ)

variable {α : Type*} (l : Filter α) {D : α → Type*} [∀ a, TopologicalSpace (D a)]
  [∀ a, ChartedSpace ℂ (D a)] (τ : ∀ a, D a → D a) {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace ℂ Y] (σ : Y → Y) (Q : Finset Y)

/-- In the scales `v ↦ c i a + r i a * v` the covers `f a` of the sphere with `d` sheets and poles
`P a` **tend to** the function `φ` on `Y` without the finite set `Q`, where `t y` is the scale of
the point `y`; over compact parts the covers are equal by `ψ a`. -/
structure IsCoverLimit (f : ∀ a, D a → ℂ) (P : ∀ a, Finset (D a)) (d : ℕ) {m : ℕ}
    (c : Fin m → α → ℂ) (r : Fin m → α → ℝ) (E : Fin m → Finset (OnePoint ℂ)) (t : Y → Fin m)
    (φ : Y → ℂ) (ψ : ∀ a, Y → D a) : Prop where
  isRealStructure : IsRealStructure σ
  mem_iff : ∀ y, σ y ∈ Q ↔ y ∈ Q
  isLocallyConstant : IsLocallyConstant t
  continuousAt : ∀ y ∉ Q, ContinuousAt φ y ∧ (φ y : OnePoint ℂ) ∉ E (t y)
  exists_tendsto : ∀ q ∈ Q, ∃ e ∈ E (t q), Tendsto (fun y => (φ y : OnePoint ℂ)) (𝓝[≠] q) (𝓝 e)
  exists_card_le : ∀ i, ∀ e ∈ E i, ∃ A ⊆ Q, A.card ≤ d ∧ ∀ W : Y → Set Y, (∀ q ∈ A, W q ∈ 𝓝 q) →
    ∃ U ∈ 𝓝 e, ∀ y ∉ Q, t y = i → (φ y : OnePoint ℂ) ∈ U → ∃ q ∈ A, y ∈ W q
  eventually_embedding : ∀ i K, IsCompactOff (E i) K →
    ∃ O : Set Y, IsOpen O ∧ {y | y ∉ Q ∧ t y = i ∧ φ y ∈ K} ⊆ O ∧ ∀ᶠ a in l, InjOn (ψ a) O ∧
      (∀ y ∈ O, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (ψ a) y ∧ ψ a (σ y) = τ a (ψ a y) ∧ ψ a y ∉ P a ∧
        f a (ψ a y) = c i a + r i a * φ y) ∧
      ∀ x ∉ P a, ∀ v ∈ K, f a x = c i a + r i a * v → ∃ y ∉ Q, t y = i ∧ φ y = v ∧ ψ a y = x

/-- Along the filter `l` the Riemann surfaces `D a` with real structures `τ a` and measures `μ a`
**degenerate** to `Y` at the finite set `Q`.

Off neighbourhoods of `Q` the maps `ψ a` are holomorphic embeddings that commute with the real
structures.  Small discs and, round points of `Q`, small annuli have mass at most `ħ` in `D a`.  The
rest of `D a` lies in open connected sets of mass at most `ħ` with frontiers in the images of
neighbourhoods of at most `n` points of `Q`. -/
structure IsDegeneration [∀ a, MeasurableSpace (D a)] (μ : ∀ a, Measure (D a)) (ħ : ℝ) (n : ℕ)
    (ψ : ∀ a, Y → D a) : Prop where
  isRealStructure : IsRealStructure σ
  mem_iff : ∀ y, σ y ∈ Q ↔ y ∈ Q
  eventually_embedding : ∀ W, IsOpen W → ↑Q ⊆ W → ∀ᶠ a in l, ∃ O, IsOpen O ∧ Wᶜ ⊆ O ∧
    InjOn (ψ a) O ∧ ∀ y ∈ O, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (ψ a) y ∧ ψ a (σ y) = τ a (ψ a y)
  exists_measure_le : ∀ y, ∃ B ∈ 𝓝 y, ∀ K ⊆ B \ ↑Q, IsCompact K →
    ∀ᶠ a in l, μ a (ψ a '' K) ≤ ENNReal.ofReal ħ
  exists_cells : ∀ W : Y → Set Y, (∀ q ∈ Q, W q ∈ 𝓝 q) → ∃ K : Set Y, IsCompact K ∧
    (∀ q ∈ Q, q ∉ K) ∧ ∀ᶠ a in l, ∀ x, x ∈ ψ a '' K ∨ ∃ O, IsOpen O ∧ IsPreconnected O ∧ x ∈ O ∧
      μ a O ≤ ENNReal.ofReal ħ ∧ (frontier O).Nonempty ∧ ∃ A ⊆ Q, A.card ≤ n ∧
        ∀ x' ∈ frontier O, ∃ q ∈ A, x' ∈ ψ a '' (K ∩ W q)

end BareCurves
