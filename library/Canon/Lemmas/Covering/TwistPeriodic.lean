/-
The crossing numbers of two homotopic curves between the lines over a family of loops.
-/
import Canon.Lemmas.Covering.LineOrder
import Canon.Lemmas.Covering.TwistInvariance

/-!
# The twist terms of two homotopic lines

Let `p : E → X` be the quotient covering map of a group action on a simply connected space, and
let `c i` be disjoint simple loops of the Hausdorff space `X` with collars.  A closed curve of
`X` which crosses the loops transversally, consecutive crossings being on different loops, lifts
to a line of `E` which crosses the lines over the loops one after the other.

At a crossing, let `Θ₁` be a cocycle on the paths inside a set `Y₁` which contains the arc of
the curve before the crossing, and `Θ₂` a cocycle on the paths inside a set `Y₂` which contains
the arc after it, such that `Θ₁` is trivial on the paths inside the loop of the previous
crossing, `Θ₂` is trivial on the paths inside the loop of the next crossing, and the two agree
on the paths inside the loop of the crossing itself.  The *twist term* of the curve at the
crossing is the product of the value of `Θ₁` on the arc before the crossing and of the value of
`Θ₂` on the arc after it.

* `IsQuotientCoveringMap.exists_int_forall_segOn_mul_segOn_eq_of_periodic_homotopy`: two such
  curves whose lifts are joined by a periodic homotopy have the same number of crossings in a
  period, on the same loops and in the same directions, and the same twist terms, for all
  cocycles on sets over which the loops of `E` are null-homotopic.

For the curves of a pants decomposition of a surface, the sets are the open pairs of pants with
the collars of their three curves and the cocycles are the crossing cocycles of seams of the
pairs of pants; the twist terms then count the turns of the curve around the pants curve on both
sides of the crossing.
-/

open Set Filter Topology VanKampen Separation

namespace IsQuotientCoveringMap

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}
  {G : Type*} [Group G] [MulAction G E] {J : Type*} {c : J → ℝ → X} {s : J → X → ℝ}
  {A : Type*} [CommGroup A]

/-- **Homotopic lines have the same twist terms.**  Let `p : E → X` be the quotient covering
map of a group action on a simply connected space, and let `c i` be disjoint simple loops of
the Hausdorff space `X` with collar coordinates `s i`.  Let `H'` be a homotopy of lines in `E`
which is periodic under an element `g` of the group, whose two ends `H' (0, ·)` and `H' (1, ·)`
cross the loops at the times `t k` and `t' k`, on the loops `c (j k)` and `c (j' k)`, in the
directions `ε k` and `ε' k`, consecutive crossings being on different loops.  Then the two
lines have the same number of crossings in a period, and there is an integer `k₀` such that for
every `k` the `k`-th crossing of the first line and the `(k + k₀)`-th crossing of the second
line are on the same loop, in the same direction, and have the same twist term: for all sets
`Y₁` and `Y₂` over which every loop of `E` is null-homotopic, where `Y₁` contains the loops of
these crossings and of the crossings before them and the arcs of the two lines between them,
and `Y₂` contains the loops of these crossings and of the crossings after them and the arcs of
the two lines between them, and for all cocycles `Θ₁` on the paths inside `Y₁` and `Θ₂` on the
paths inside `Y₂`, with values in a commutative group, such that `Θ₁` is trivial on the paths
inside the loop of the crossing before, `Θ₂` is trivial on the paths inside the loop of the
crossing after, and the two agree on the paths inside the loop `c (j k)`, the product of the
value of `Θ₁` on the arc before the crossing and of the value of `Θ₂` on the arc after it is the
same for the two lines. -/
theorem exists_int_forall_segOn_mul_segOn_eq_of_periodic_homotopy [T2Space X]
    (hp : IsQuotientCoveringMap p G) [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    (hc : ∀ i, Continuous (c i)) (hper : ∀ i t, c i (t + 1) = c i t)
    (hinj : ∀ i i' t t', c i t = c i' t' → i = i' ∧ ∃ k : ℤ, t' = t + k)
    {W : J → Set X} (hW : ∀ i, IsOpen (W i)) (hcW : ∀ i, range (c i) ⊆ W i)
    (hs : ∀ i, ContinuousOn (s i) (W i)) (hs0 : ∀ i, ∀ x ∈ W i, s i x = 0 ↔ x ∈ range (c i))
    {H' : ℝ × ℝ → E} (hH' : Continuous H') (g : G) (hg : ∀ u t, H' (u, t + 1) = g • H' (u, t))
    {m m' : ℕ} {t t' : ℤ → ℝ} {j j' : ℤ → J} {ε ε' : ℤ → Bool}
    (ht : StrictMono t) (htm : ∀ k, t (k + m) = t k + 1)
    (hmem_iff : ∀ x, p (H' (0, x)) ∈ ⋃ i, range (c i) ↔ x ∈ range t)
    (hmem : ∀ k, p (H' (0, t k)) ∈ range (c (j k)))
    (hleft : ∀ k, ∀ᶠ x in 𝓝[<] (t k), (0 < s (j k) (p (H' (0, x))) ↔ ε k = false))
    (hright : ∀ k, ∀ᶠ x in 𝓝[>] (t k), (0 < s (j k) (p (H' (0, x))) ↔ ε k = true))
    (hne : ∀ k, j (k + 1) ≠ j k)
    (ht' : StrictMono t') (ht'm : ∀ k, t' (k + m') = t' k + 1)
    (hmem_iff' : ∀ x, p (H' (1, x)) ∈ ⋃ i, range (c i) ↔ x ∈ range t')
    (hmem' : ∀ k, p (H' (1, t' k)) ∈ range (c (j' k)))
    (hleft' : ∀ k, ∀ᶠ x in 𝓝[<] (t' k), (0 < s (j' k) (p (H' (1, x))) ↔ ε' k = false))
    (hright' : ∀ k, ∀ᶠ x in 𝓝[>] (t' k), (0 < s (j' k) (p (H' (1, x))) ↔ ε' k = true))
    (hne' : ∀ k, j' (k + 1) ≠ j' k) :
    m' = m ∧ ∃ k₀ : ℤ, ∀ k, j' (k + k₀) = j k ∧ ε' (k + k₀) = ε k ∧
      ∀ (Y₁ Y₂ : Set X) (Θ₁ Θ₂ : ∀ a b : X, Path a b → A),
        IsCocycleOn Y₁ Θ₁ → IsCocycleOn Y₂ Θ₂ →
        (∀ (x : ↥(p ⁻¹' Y₁)) (γ : Path x x), γ.Homotopic (Path.refl x)) →
        (∀ (x : ↥(p ⁻¹' Y₂)) (γ : Path x x), γ.Homotopic (Path.refl x)) →
        range (c (j (k - 1))) ⊆ Y₁ → range (c (j k)) ⊆ Y₁ ∩ Y₂ → range (c (j (k + 1))) ⊆ Y₂ →
        (∀ {a b : X} (q : Path a b), (∀ x, q x ∈ range (c (j (k - 1)))) → Θ₁ _ _ q = 1) →
        (∀ {a b : X} (q : Path a b), (∀ x, q x ∈ range (c (j (k + 1)))) → Θ₂ _ _ q = 1) →
        (∀ {a b : X} (q : Path a b), (∀ x, q x ∈ range (c (j k))) → Θ₁ _ _ q = Θ₂ _ _ q) →
        (∀ x ∈ Icc (t (k - 1)) (t k), p (H' (0, x)) ∈ Y₁) →
        (∀ x ∈ Icc (t k) (t (k + 1)), p (H' (0, x)) ∈ Y₂) →
        (∀ x ∈ Icc (t' (k + k₀ - 1)) (t' (k + k₀)), p (H' (1, x)) ∈ Y₁) →
        (∀ x ∈ Icc (t' (k + k₀)) (t' (k + k₀ + 1)), p (H' (1, x)) ∈ Y₂) →
        segOn Θ₁ (fun x => p (H' (0, x))) (t (k - 1)) (t k) *
            segOn Θ₂ (fun x => p (H' (0, x))) (t k) (t (k + 1)) =
          segOn Θ₁ (fun x => p (H' (1, x))) (t' (k + k₀ - 1)) (t' (k + k₀)) *
            segOn Θ₂ (fun x => p (H' (1, x))) (t' (k + k₀)) (t' (k + k₀ + 1)) := by
  have cov := hp.isCoveringMap
  obtain ⟨hm, k₀, hk₀⟩ := exists_int_forall_mem_line_of_periodic_homotopy hp hc hper hinj hW
    hcW hs hs0 hH' g hg ht htm hmem_iff hmem hleft hright hne ht' ht'm hmem_iff' hmem' hleft'
    hright' hne'
  refine ⟨hm, k₀, fun k => ?_⟩
  obtain ⟨hj₀, hε₀, L₀, hL₀, hK₀, hK₀'⟩ := hk₀ k
  obtain ⟨-, -, L₁, hL₁, hK₁, hK₁'⟩ := hk₀ (k - 1)
  obtain ⟨-, -, L₂, hL₂, hK₂, hK₂'⟩ := hk₀ (k + 1)
  refine ⟨hj₀, hε₀, fun Y₁ Y₂ Θ₁ Θ₂ h₁ h₂ hnull₁ hnull₂ hcY₁ hcY₀ hcY₂ h1 h2 h0 hKY₁ hKY₂
    hKY₁' hKY₂' => ?_⟩
  rw [show k - 1 + k₀ = k + k₀ - 1 by ring] at hK₁'
  rw [show k + 1 + k₀ = k + k₀ + 1 by ring] at hK₂'
  have hc0 : ∀ u : ℝ, Continuous fun x : ℝ => H' (u, x) := fun u =>
    hH'.comp (Continuous.prodMk_right u)
  have hle₁ : t (k - 1) ≤ t k := (ht (sub_one_lt k)).le
  have hle₂ : t k ≤ t (k + 1) := (ht (lt_add_one k)).le
  have hle₁' : t' (k + k₀ - 1) ≤ t' (k + k₀) := (ht' (sub_one_lt _)).le
  have hle₂' : t' (k + k₀) ≤ t' (k + k₀ + 1) := (ht' (lt_add_one _)).le
  exact segOn_mul_segOn_eq_of_isPathConnected cov.continuous h₁ h₂ hnull₁ hnull₂
    (isPathConnected_of_mem_lines hL₁) (isPathConnected_of_mem_lines hL₀)
    (isPathConnected_of_mem_lines hL₂)
    (fun e he => hcY₁ (apply_mem_range_of_mem_lines hL₁ he))
    (fun e he => hcY₀ (apply_mem_range_of_mem_lines hL₀ he))
    (fun e he => hcY₂ (apply_mem_range_of_mem_lines hL₂ he))
    (fun q hq => h1 _ fun x => apply_mem_range_of_mem_lines hL₁ (hq x))
    (fun q hq => h2 _ fun x => apply_mem_range_of_mem_lines hL₂ (hq x))
    (fun q hq => h0 _ fun x => apply_mem_range_of_mem_lines hL₀ (hq x))
    (hc0 0).continuousOn (hc0 0).continuousOn (hc0 1).continuousOn (hc0 1).continuousOn
    (fun x hx => hKY₁ x (by rwa [uIcc_of_le hle₁] at hx))
    (fun x hx => hKY₂ x (by rwa [uIcc_of_le hle₂] at hx))
    (fun x hx => hKY₁' x (by rwa [uIcc_of_le hle₁'] at hx))
    (fun x hx => hKY₂' x (by rwa [uIcc_of_le hle₂'] at hx))
    hK₁ hK₀ hK₂ hK₁' hK₀' hK₂'

end IsQuotientCoveringMap
