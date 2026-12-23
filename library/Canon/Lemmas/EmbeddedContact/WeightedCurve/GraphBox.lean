/-
Limits of sets in a symplectisation that are unions of holomorphic discs near a point.
-/
import Canon.Lemmas.EmbeddedContact.ManyValued.Basic
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Thick

/-!
# Branches of limits

A sequence of thick curves in a symplectisation has a limit that is near each point the graph of a
holomorphic function with several values. Hence it is the union of finitely many holomorphic discs
with multiplicities, the branches.

## Main definitions

* `EmbeddedContact.limitSet Z`: the points that are limits of points of infinitely many `Z n`.
* `EmbeddedContact.HasBranches α X Z c p`: near `p` the limit is a union of holomorphic discs.
* `EmbeddedContact.IsGraphBox X Z c R Φ J y`: in the coordinates `Φ` the limit is the graph of `y`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric FarFloer.Taubes

noncomputable section

namespace EmbeddedContact

/-- The points of which each neighbourhood meets infinitely many of the sets `Z n`. -/
def limitSet {Y : Type*} [TopologicalSpace Y] (Z : ℕ → Set Y) : Set Y :=
  {q | ∀ U ∈ 𝓝 q, ∃ᶠ n in atTop, (U ∩ Z n).Nonempty}

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
  (X : M → ℝ × Space →L[ℝ] ℝ × Space) (Z : ℕ → Set (ℝ × M)) (c : ℕ → (ℂ → ℝ × M) → ℤ)

/-- Near `p` the limit set of the `Z n` is the union of finitely many injective holomorphic discs
through `p`, which meet only there. The numbers of intersections with small discs across the `j`-th
one at a point other than `p` tend to `k j`. -/
def HasBranches (p : ℝ × M) : Prop :=
  ∃ (l : ℕ) (φ : Fin l → ℂ → ℝ × M) (k : Fin l → ℕ),
    (∀ j, 0 < k j ∧ φ j 0 = p ∧ IsHolomorphicMap X (ball 0 1) (φ j)) ∧
    InjOn (fun x : Fin l × ℂ => φ x.1 x.2) {x | x.2 ∈ ball 0 1 \ {0}} ∧
    (∀ U ∈ 𝓝 (0 : ℂ), ∀ᶠ q in 𝓝 p, q ∈ limitSet Z → ∃ j, ∃ z ∈ U, φ j z = q) ∧
    ∀ j, ∀ z ∈ ball (0 : ℂ) 1 \ {0}, φ j z ≠ p ∧ ∃ D : ℂ → ℝ × M,
      ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ D ∧ D 0 = φ j z ∧
        intersectionSign α (φ j) D z 0 = 1 ∧
          ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ n in atTop, c n (fun w => D (s * w)) = k j

/-- In the coordinates `Φ` the planes `{x} × ℂ` are complex lines, the sets `Z n` tend to the graph
of a holomorphic function with the values `y x i`, and the numbers `c n` of intersections with discs
in these planes tend to the numbers of values in the discs. -/
structure IsGraphBox (R : ℝ) (Φ : ℂ × ℂ → ℝ × M) (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) {N : ℕ}
    (y : ℂ → Fin N → ℂ) : Prop where
  one_lt : 1 < R
  isBox : IsBox X (ball 0 1 ×ˢ ball 0 R) Φ J
  apply_vertical (p : ℂ × ℂ) (hp : p ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) R) (z : ℂ) :
    J p (0, z) = (0, Complex.I * z)
  exists_isNearlyStandard : ∃ K, IsNearlyStandard J K (ball 0 1 ×ˢ ball 0 R)
  exists_isManyValued : ∃ (K : ℝ) (g : ℂ → ℝ) (a b : ℂ → ℂ → ℂ →L[ℝ] ℂ)
    (y' : ℂ → Fin N → ℂ →L[ℝ] ℂ), IsManyValued K (ball 0 1) g a b y y' ∧
      ∀ x z v, ‖x‖ < 1 → ‖z‖ < 1 → J (x, z) (v, 0) = (a x z v, b x z v)
  norm_lt_one (x : ℂ) (hx : ‖x‖ < 1) (i : Fin N) : ‖y x i‖ < 1
  exists_norm_sub_lt (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ n in atTop,
    ∀ p ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) R, Φ p ∈ Z n → ∃ i, ‖p.2 - y p.1 i‖ < δ
  eventually_eq (x w : ℂ) (s : ℝ) (hx : ‖x‖ < 1) (hs : 0 < s) (hR : ‖w‖ + s < R)
    (hy : ∀ i, ‖y x i - w‖ ≠ s) (D : ℂ → ℝ × M) :
    ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ D →
      (∀ z ∈ closedBall (0 : ℂ) 1, D z = Φ (x, w + s * z)) →
        ∀ᶠ n in atTop, c n D = Nat.card {i // ‖y x i - w‖ < s}

end EmbeddedContact
