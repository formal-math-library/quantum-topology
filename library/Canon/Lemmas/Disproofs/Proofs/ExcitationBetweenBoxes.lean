/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.HigherFusion.WalkerWang.Excitation
import Canon.Lemmas.HigherFusion.WalkerWang.TrivialTerms

/-!
# Excitations of the Walker–Wang model between two boxes at the least distance

Two boxes that face each other at distance `2 * ℓ + 1` have `2 * ℓ` layers of points between them,
while a ball of radius `ℓ` has `2 * ℓ + 1` layers. So a ball that misses both boxes also misses the
space between them, and a state with an excitation there counts as one with excitations in the two
boxes alone.

## Main results

* `Disproofs.disjoint_ball_between`: the balls that miss the boxes miss what lies between them.
* `Disproofs.isExcitation_pair_of_between`: an excitation between the boxes is one in them.
* `Disproofs.not_isViolatedIn_trivial`: in the trivial theory no term is ever violated.
-/

open HigherFusion.WalkerWang Quantum.Lattice

namespace Disproofs

variable {a b c : ℤ} {I : Finset (ℤ × ℕ)} {ℓ : ℕ}

/-- A ball of radius `ℓ` that misses two facing boxes at distance `2 * ℓ + 1` also misses every
set of points between them. -/
theorem disjoint_ball_between (hab : a ≤ b) (hbc : b + 2 * ℓ < c) {R₀ : Finset Point}
    (hR₀ : R₀ ⊆ Finset.Ioc b (b + 2 * ℓ) ×ˢ I) {x : Point}
    (hR : Disjoint (nbhd {x} ℓ) (Finset.Icc a b ×ˢ I : Finset Point))
    (hR' : Disjoint (nbhd {x} ℓ) (Finset.Icc (b + 2 * ℓ + 1) c ×ˢ I : Finset Point)) :
    Disjoint (nbhd {x} ℓ) (R₀ : Set Point) := by
  refine Set.disjoint_left.2 fun q ⟨p, hp, h₁, h₂⟩ hq => ?_
  obtain rfl : p = x := hp
  obtain ⟨hq₁, hq₂⟩ := Finset.mem_product.1 (hR₀ hq)
  rw [Finset.mem_Ioc] at hq₁
  rw [abs_le] at h₁
  rcases le_or_gt p.1 (b + ℓ) with h | h
  · have hb : (b, q.2) ∈ nbhd {p} ℓ := ⟨p, rfl, abs_le.2 (by dsimp only; omega), h₂⟩
    exact Set.disjoint_left.1 hR hb <| Finset.mem_coe.2 <|
      Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨hab, le_rfl⟩, hq₂⟩
  · have hb : (b + 2 * ℓ + 1, q.2) ∈ nbhd {p} ℓ :=
      ⟨p, rfl, abs_le.2 (by dsimp only; omega), h₂⟩
    exact Set.disjoint_left.1 hR' hb <| Finset.mem_coe.2 <|
      Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨le_rfl, hbc⟩, hq₂⟩

variable {M : Type} [Fintype M] [DecidableEq M] (S : HalfSpaceLattice) (T : FusionTheory M)
  (B : T.Braiding) {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset Site, VolumeOp (localDim T) X →⋆ₐ[ℂ] A}
  (hι : IsQuasiLocalAlgebra (localDim T) ι)

/-- **An excitation between two boxes counts as one in the boxes** when these face each other at
distance `2 * ℓ + 1`: it may be any excitation in any region between them. -/
theorem isExcitation_pair_of_between (hab : a ≤ b) (hbc : b + 2 * ℓ < c) {R₀ : Finset Point}
    (hR₀ : R₀ ⊆ Finset.Ioc b (b + 2 * ℓ) ×ˢ I) {ω ψ : A →ₗ[ℂ] ℂ}
    (hψ : IsExcitation S T B hι ℓ ω ψ {R₀}) :
    IsExcitation S T B hι ℓ ω ψ
      {Finset.Icc a b ×ˢ I, Finset.Icc (b + 2 * ℓ + 1) c ×ˢ I} where
  vacuum := hψ.vacuum
  isState := hψ.isState
  range_le := hψ.range_le
  separated := by
    have key : ∀ p ∈ Finset.Icc a b ×ˢ I, ∀ q ∈ Finset.Icc (b + 2 * ℓ + 1) c ×ˢ I,
        ((2 * ℓ : ℕ) : ℤ) < |q.1 - p.1| := fun p hp q hq => by
      have hp := (Finset.mem_product.1 hp).1
      have hq := (Finset.mem_product.1 hq).1
      rw [Finset.mem_Icc] at hp hq
      rw [lt_abs]
      omega
    intro R hR R' hR' hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hR hR'
    refine Set.disjoint_left.2 fun q ⟨p, hp, h₁, _⟩ hq => ?_
    rcases hR with rfl | rfl <;> rcases hR' with rfl | rfl
    · exact hne rfl
    · exact absurd h₁ (key p hp q hq).not_ge
    · exact absurd h₁ (abs_sub_comm q.1 p.1 ▸ key q hq p hp).not_ge
    · exact hne rfl
  agrees x hx := hψ.agrees x fun R hR => by
    rw [Finset.mem_singleton.1 hR]
    exact disjoint_ball_between hab hbc hR₀ (hx _ (by simp)) (hx _ (by simp))

/-- **In the trivial theory no term is ever violated**: the theory of the vector spaces has no
excitation with a violated term. -/
theorem not_isViolatedIn_trivial {B : FusionTheory.trivial.Braiding}
    (hB : ∀ a b c i j, B.R a b c i j = 1)
    {ι : ∀ X : Finset Site, VolumeOp (localDim FusionTheory.trivial) X →⋆ₐ[ℂ] A}
    (hι : IsQuasiLocalAlgebra (localDim FusionTheory.trivial) ι) (R : Finset Point)
    {ψ : A →ₗ[ℂ] ℂ} (hψ : CStarAlgebra.IsState ψ) :
    ¬ IsViolatedIn S FusionTheory.trivial B hι R ψ := by
  rintro ⟨x | P, -, h⟩ <;>
    simp [hamiltonianTerms, vertexTerm_trivial, plaquetteTerm_trivial S B hB, hψ.apply_one] at h

end Disproofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
