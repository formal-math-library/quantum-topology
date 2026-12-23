/-
The number of paths with given ends under decompositions of words.
-/
import Canon.Lemmas.Bicategory.PresentedPathEnds
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Counting paths

If a word is the direct sum of `n` copies of another one, by combinations of diagrams whose
operators are inverse, then it has `n` times as many paths with given ends.

* `PresentedBicategory.card_paths_eq_mul`: **the number of paths.**
-/

universe u₁ u₂ u₃ u₄ u₅ u₆

open Finsupp (single supported)

namespace PresentedBicategory

variable {X : Type u₁} {L : Type u₂} {G : Type u₃} {Λ : Type u₅} {k : Type u₄} [CommRing k]
  {K : Type u₆} [Field K] [Algebra k K] {act : L → X → X} {reg : G → X} {dom cod : G → List L}
  {ok : X → Λ → Prop} {step : L → Λ → Λ → Prop} {loc : G → List Λ → (List Λ →₀ K)}
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A space with the basis `A` that is the sum of copies of one with the basis `B`. -/
theorem card_eq_mul_of_inverse {α : Type*} {A B : Set α} {p q : ι → Module.End K (α →₀ K)}
    (hp : ∀ i, ∀ v ∈ supported K K A, p i v ∈ supported K K B)
    (hq : ∀ i, ∀ v ∈ supported K K B, q i v ∈ supported K K A)
    (h₁ : ∀ s ∈ A, ∑ i, q i (p i (single s 1)) = single s 1)
    (h₂ : ∀ i j, ∀ s ∈ B, p i (q j (single s 1)) = if i = j then single s 1 else 0) :
    Nat.card A = Fintype.card ι * Nat.card B := by
  have hext : ∀ {A : Set α} {f g : Module.End K (α →₀ K)},
      (∀ s ∈ A, f (single s 1) = g (single s 1)) → ∀ v ∈ supported K K A, f v = g v := by
    intro A f g h v hv
    rw [Finsupp.supported_eq_span_single] at hv
    refine LinearMap.eqOn_span (fun w hw => ?_) hv
    obtain ⟨s, hs, rfl⟩ := hw
    exact h s hs
  have k₁ := hext (f := ∑ i, q i * p i) (g := 1) fun s hs => by
    simpa [LinearMap.sum_apply] using h₁ s hs
  have k₂ := fun i j => hext (f := p i * q j) (g := if i = j then 1 else 0) fun s hs => by
    rw [Module.End.mul_apply, h₂ i j s hs]
    split_ifs <;> rfl
  let e : supported K K A ≃ₗ[K] (ι → supported K K B) :=
    { toFun := fun v i => ⟨p i v, hp i v v.2⟩
      map_add' := fun v w => funext fun i => Subtype.ext (map_add (p i) v.1 w.1)
      map_smul' := fun c v => funext fun i => Subtype.ext (map_smul (p i) c v.1)
      invFun := fun g => ⟨∑ i, q i (g i), sum_mem fun i _ => hq i _ (g i).2⟩
      left_inv := fun v => Subtype.ext (by simpa [LinearMap.sum_apply] using k₁ v v.2)
      right_inv := fun g => funext fun i => Subtype.ext (by
        have : ∀ j, p i (q j (g j)) = if i = j then (g j).1 else 0 := fun j => by
          have := k₂ i j _ (g j).2
          rw [Module.End.mul_apply] at this
          rw [this]
          split_ifs <;> rfl
        simp [this]) }
  let b (A : Set α) := Module.Basis.ofRepr (Finsupp.supportedEquivFinsupp (M := K) (R := K) A)
  rw [Nat.card_congr (((b A).indexEquiv ((Pi.basis fun _ : ι => b B).map e.symm)).trans
    (Equiv.sigmaEquivProd ι B)), Nat.card_prod, Nat.card_eq_fintype_card]

/-- **The number of paths** with given ends of a direct sum. -/
theorem card_paths_eq_mul (hstep : ∀ l a c d, step l c d → ok a d → ok (act l a) c)
    (hloc : ∀ g t, IsPath ok step (reg g) (dom g) t → loc g t ∈ supported K K
      {t' | IsChain step (cod g) t' ∧ t'.head? = t.head? ∧ t'.getLast? = t.getLast?})
    {a : X} {x y : List L} {P Q : ι → PreCell k L G}
    (hP : ∀ i, P i ∈ cells k act reg dom cod a x y) (hQ : ∀ i, Q i ∈ cells k act reg dom cod a y x)
    (h₁ : ∀ s, IsPath ok step a x s → pathOp k loc (∑ i, P i * Q i) (single s 1) = single s 1)
    (h₂ : ∀ i j s, IsPath ok step a y s →
      pathOp k loc (Q i * P j) (single s 1) = if i = j then single s 1 else 0) (b c : Option Λ) :
    Nat.card {s | IsPath ok step a x s ∧ s.head? = b ∧ s.getLast? = c} =
      Fintype.card ι * Nat.card {s | IsPath ok step a y s ∧ s.head? = b ∧ s.getLast? = c} := by
  refine card_eq_mul_of_inverse
    (p := fun i => pathOp k loc (P i)) (q := fun i => pathOp k loc (Q i))
    (fun i v => pathOp_mem_ends hstep hloc (hP i)) (fun i v => pathOp_mem_ends hstep hloc (hQ i))
    (fun s hs => ?_) fun i j s hs => ?_
  · simpa [pathOp_mul, LinearMap.sum_apply] using h₁ s hs.1
  · simpa [pathOp_mul, eq_comm] using h₂ j i s hs.1

end PresentedBicategory
