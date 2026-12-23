import Canon.Lemmas.DiscEmbedding.Grope.Basic
import Canon.Lemmas.DiscEmbedding.Grope.Negligible

/-!
# Families of dual tori

A disc attached to what lies below it has a family of framed tori dual to it: the normal circle
tori over a curve dual to its boundary, or the Clifford tori at the double point at which its
boundary loop turns.  The real part of the fibre coordinate is the level of a torus; as it tends to
minus infinity the tori close down on what lies below.  A torus meets its own disc once, along the
collar, and no other disc; one of its two curves stays off all tori at real fibre coordinates.
-/

open Set Complex
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM]

/-- The loop `s ↦ R (c + s d, w)` of a torus, for a period `d`, is null-homotopic in `Y`. -/
def IsNullIn {M : Type*} [TopologicalSpace M] (Y : Set M) (R : ℂ × ℂ → M) (c d w : ℂ) : Prop :=
  ∃ γ : C(Circle, ↥Y), (∀ s : ℝ, (γ (Circle.exp (2 * Real.pi * s)) : M) = R (c + s * d, w)) ∧
    γ.Nullhomotopic

/-- Tori dual to the pieces `S i`, with both curves null-homotopic off `X` at level `0`. The
pieces are discs, or stages made from them. -/
structure DualToriOf (J : ModelWithCorners ℝ EM HM) {M : Type*} [TopologicalSpace M]
    [ChartedSpace HM M] {ι : Type*} (X : Set M) (S : ι → Set M) where
  /-- The tori. -/
  torus : ι → ℂ × ℂ → M
  /-- Each is a family of tori. -/
  isTube : ∀ i, IsTube J gaussLattice (torus i)
  /-- They miss `X`. -/
  notMem : ∀ i p, torus i p ∉ X
  /-- Low tori avoid every compact set off `X`. -/
  thin : ∀ K ⊆ J.interior M \ X, IsCompact K → ∃ N : ℝ, ∀ i z w, w.re < N → torus i (z, w) ∉ K
  /-- At levels up to `0` they meet the pieces only over the point `0`. -/
  mem_support : ∀ i z w, w.re ≤ 0 → torus i (z, w) ∈ ⋃ j, S j → z ∈ gaussLattice
  /-- At levels up to `0` the point `0` lies in the piece of the torus. -/
  mem_disc : ∀ i w, w.re ≤ 0 → torus i (0, w) ∈ S i
  /-- It lies in no other piece. -/
  disc_eq : ∀ i j w, w.re ≤ 0 → torus i (0, w) ∈ S j → i = j
  /-- A point determines the level. -/
  level : ∀ i k z z' w w', w.re ≤ 0 → torus i (z, w) = torus k (z', w') → w.re = w'.re
  /-- At levels up to `0` different tori are disjoint. -/
  disjoint : ∀ i k, i ≠ k → ∀ p q : ℂ × ℂ, p.2.re ≤ 0 → torus i p ≠ torus k q
  /-- The first curve is null-homotopic off `X`. -/
  null_fst : ∀ i, IsNullIn (J.interior M \ X) (torus i) (Complex.I / 2) 1 0
  /-- The second curve is null-homotopic off `X`. -/
  null_snd : ∀ i, IsNullIn (J.interior M \ X) (torus i) (1 / 2) Complex.I 0

/-- Dual tori for discs attached to `X`. -/
abbrev DualTori (J : ModelWithCorners ℝ EM HM) {M : Type*} [TopologicalSpace M]
    [ChartedSpace HM M] {ι : Type*} (X : Set M) (D : PlumbedDiscs J M ι) :=
  DualToriOf J X D.disc

end DiscEmbedding
