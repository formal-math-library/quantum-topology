/-
Lowest weight data with large labels above a weight.
-/
import Canon.Bridge.Proofs.KacMoody.Canonical.Vanish.LowestCorner
import Canon.Bridge.Proofs.Stendhal.GeneralLift

/-!
# Lowest weight data above a weight

For a Cartan datum of finite type and a weight `a`, there are labels `μ` of two red strands, as
large as we like, and a content `ν₀` such that `a` is the weight of the block `ν₀` under the
highest weight of `μ` and `ν₀` is the content of the lowest weight space of `V(μ 0)`. The first
labels are a constant `N` and the second ones are `h j a + N`.

## Main results

* `Canon.Stendhal.Components.linearIndependent_root`: in finite type the roots are linearly
  independent.
* `Canon.Stendhal.Components.exists_lowestData`: the labels, the content and the idempotent.
-/

noncomputable section

universe u v w

namespace Canon.Stendhal.Components

open Canon.TensorProductAlgebra
open scoped Classical

variable {I : Type u} [Fintype I] {C : _root_.QuantumGroup.CartanDatum I} {X : Type w}
  [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}

/-- In finite type, roots that pair with coroots by the Cartan matrix are independent. -/
theorem linearIndependent_root (hC : C.IsFiniteType) (hα : ∀ i j, h i (α j) = C.cartan i j) :
    LinearIndependent ℤ α := by
  refine Fintype.linearIndependent_iff.2 fun g hg => congrFun (hC.toWeight_injective ?_)
  funext i
  have h0 := congrArg (h i) hg
  simp only [map_sum, map_zsmul, hα, smul_eq_mul, map_zero] at h0
  rw [show (fun _ : I => (0 : ℤ)) = 0 from rfl, _root_.QuantumGroup.CartanDatum.toWeight_zero,
    Pi.zero_apply, _root_.QuantumGroup.CartanDatum.toWeight_apply, ← h0]

variable {k : Type v} [Field k] (P : KLRParameters C.toOther k)

/-- **Lowest weight data above a weight.** For every bound `B` there are labels `μ ≥ B` of two
red strands, a content `ν₀` and a highest weight `Λ` of `μ` whose block `ν₀` has weight `a`, such
that more than `ν₀` between the red strands gives zero and `T^(μ 0)(ν₀)` has an idempotent of
degree zero with scalar corner that the second red strand does not kill. -/
theorem exists_lowestData (hC : C.IsFiniteType) (hα : ∀ i j, h i (α j) = C.cartan i j) (a : X)
    (B : ℕ) :
    ∃ (μ : Fin 2 → I → ℕ) (ν₀ : I →₀ ℕ) (Λ : X), (∀ m i, B ≤ μ m i) ∧
      IsHighestWeight C μ α h Λ ∧ generalWeight α Λ (contentBlock ν₀) = a ∧
      (∀ (β : I →₀ ℕ) (w : Stendhal.Triple (ν₀ + β) 2) (u : List I) (z : List (Option I)),
        w.1 = none :: (u.map some ++ none :: z) → ¬(u : Multiset I) ≤ Finsupp.toMultiset ν₀ →
          e P μ w = 0) ∧
      ∃ ε : TensorProductAlgebra P (Fin.init μ) ν₀, IsIdempotentElem ε ∧
        ε ∈ degreePiece P (Fin.init μ) ν₀ 0 ∧ ε ≠ 0 ∧
        (∀ b, ε * b * ε = b → ∃ c : k, b = c • ε) ∧ appendRed P ν₀ μ ε ≠ 0 := by
  set N : ℕ := B + ∑ j, (h j a).natAbs
  have hle : ∀ j, (h j a).natAbs ≤ ∑ j, (h j a).natAbs := fun j =>
    Finset.single_le_sum (f := fun j => (h j a).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)
  set μ : Fin 2 → I → ℕ := ![fun _ => N, fun j => (h j a + N).toNat]
  obtain ⟨ν₀, -, hconst, hvan, -, ε, hidem, hdeg, hne, hend, hone⟩ :=
    exists_lowestContent P (Fin.init μ) hC
  have hwt : ∀ j, (ν₀.sum fun i m => (m : ℤ) * C.cartan j i) = 2 * (N : ℤ) := fun j => by
    have h1 := hconst N (fun _ => rfl) j
    have h2 : Fin.init μ 0 j = N := rfl
    rw [h2] at h1
    omega
  refine ⟨μ, ν₀, a + ν₀.sum fun b n => (n : ℤ) • α b, ?_, ⟨hα, fun i => ?_⟩, ?_,
    fun β w u z hw hu => hvan μ rfl w u _ hw hu, ε, hidem, hdeg, hne, hend,
    appendRed_ne_zero P hne hone⟩
  · intro m i
    have := hle i
    fin_cases m
    · show B ≤ N
      omega
    · show B ≤ (h i a + N).toNat
      omega
  · have hsum : h i (ν₀.sum fun b n => (n : ℤ) • α b) = 2 * (N : ℤ) := by
      rw [← hwt i, map_finsuppSum]
      exact Finsupp.sum_congr fun b _ => by rw [map_zsmul, hα, smul_eq_mul]
    rw [map_add, hsum, Fin.sum_univ_two]
    show h i a + 2 * (N : ℤ) = (N : ℤ) + ((h i a + N).toNat : ℤ)
    have := hle i
    omega
  · rw [generalWeight_contentBlock, add_sub_cancel_right]

end Canon.Stendhal.Components

end
