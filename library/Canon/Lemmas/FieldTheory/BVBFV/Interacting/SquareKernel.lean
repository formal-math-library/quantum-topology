/-
The kernel of the square of the boundary operator as a combination of single composite fields.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.Isolation
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.SquareTransport

/-!
# The kernel of the square as a combination

On a list of variables the kernel of `Ω ∘ Ω` is a combination of constants and single composite
fields, so the criterion by probes applies to it.  On a formal functional of residual and boundary
fields `Ω ∘ Ω` only involves this kernel for the data without residual fields.

## Main results

* `BVBFV.exists_combination_squareValue`: the kernel of the square is such a combination.
* `BVBFV.coeff_boundaryOperator_boundaryOperator_eq_zero`: `Ω ∘ Ω = 0` to an order when the kernel
  without residual fields kills the functionals symmetric in the letters to this order.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

section General

variable {W : GradedSpace.{0}} {R : Type*} [CommRing R] {P : List W.Point → Prop}

/-- The form on functionals is the value of a combination of lists with the property `P`. -/
def IsCombination (P : List W.Point → Prop) (Φ : (List W.Point → R) → R) : Prop :=
  ∃ p : List (R × List W.Point), (∀ e ∈ p, P e.2) ∧ ∀ g, Φ g = listKernelValue p g

/-- A sum of two combinations. -/
theorem IsCombination.add {Φ Ψ : (List W.Point → R) → R} (hΦ : IsCombination P Φ)
    (hΨ : IsCombination P Ψ) : IsCombination P fun g => Φ g + Ψ g := by
  obtain ⟨p, hp, hpv⟩ := hΦ
  obtain ⟨q, hq, hqv⟩ := hΨ
  exact ⟨p ++ q, fun e he => (List.mem_append.1 he).elim (hp e) (hq e), fun g => by
    simp only [listKernelValue_append, hpv, hqv]⟩

/-- A multiple of a combination. -/
theorem IsCombination.const_mul {Φ : (List W.Point → R) → R} (hΦ : IsCombination P Φ) (a : R) :
    IsCombination P fun g => a * Φ g := by
  obtain ⟨p, hp, hpv⟩ := hΦ
  refine ⟨p.map fun c => (a * c.1, c.2), fun e he => ?_, fun g => ?_⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 he
    exact hp c hc
  · simpa [hpv] using (listKernelValue_map_mul a 1 p g).symm

/-- A finite sum of combinations. -/
theorem IsCombination.list_sum {α : Type*} (L : List α) {Φ : α → (List W.Point → R) → R}
    (h : ∀ a ∈ L, IsCombination P (Φ a)) :
    IsCombination P fun g => (L.map fun a => Φ a g).sum := by
  induction L with
  | nil => exact ⟨[], by simp, fun g => by simp⟩
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h a List.mem_cons_self).add (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- The value of combinations on a combination. -/
theorem IsCombination.listKernelValue (q : List (R × List W.Point))
    {Φ : List W.Point → (List W.Point → R) → R} (h : ∀ c ∈ q, IsCombination P (Φ c.2)) :
    IsCombination P fun g => BVBFV.listKernelValue q fun m => Φ m g :=
  IsCombination.list_sum q fun c hc => (h c hc).const_mul c.1

/-- A derivation of the values of combinations is a combination. -/
theorem isCombination_derivation [Algebra ℝ R] {s : ℤ} (L : GradedMap W W s)
    (κ : List W.Point → List (R × List W.Point)) (hκ : ∀ S, ∀ c ∈ κ S, P c.2)
    (l : List W.Point) :
    IsCombination P fun g => derivation L (fun S => BVBFV.listKernelValue (κ S) g) l := by
  induction l generalizing κ with
  | nil => exact ⟨[], by simp, fun g => rfl⟩
  | cons x l ih =>
    simp only [derivation_cons]
    exact (IsCombination.list_sum (L.apply x) fun y _ => ⟨κ (y :: l), hκ _, fun g => rfl⟩).add
      ((ih (fun S => κ (x :: S)) fun S => hκ _).const_mul _)

end General

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
  {ι : Type} (V : Interaction n M ι) (G : GaugeData n M N) (hA : IsClopen G.aPart)
  (oN : Manifold.Orientation (𝓡 n) N) (K : ℕ)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A collapse gives a constant or a composite field. -/
theorem shape_of_mem_operatorKernel {S : List (G.variables ι).Point}
    {c : StateRing × List (G.variables ι).Point} (hc : c ∈ operatorKernel V G oN K S) :
    c.2 = [] ∨ ∃ inA J q α, c.2 = [wordPoint inA J q α] := by
  simp only [operatorKernel, List.mem_flatMap] at hc
  obtain ⟨inA, -, hc⟩ := hc
  split_ifs at hc with h
  · simp only [List.mem_flatMap, graphEntry, List.mem_map, collapsedEntry] at hc
    obtain ⟨k', -, τ, -, Q, -, d, hd, rfl⟩ := hc
    split_ifs at hd
    · exact .inr ⟨_, _, _, _, congrArg Prod.snd (List.mem_singleton.1 hd)⟩
    · simp at hd
    · exact .inl (congrArg Prod.snd (List.mem_singleton.1 hd))
    · simp at hd
  · simp at hc

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The kernel of the square is a combination of constants and composite fields.** -/
theorem exists_combination_squareValue (U : List (G.variables ι).Point) :
    ∃ p : List (StateRing × List (G.variables ι).Point),
      (∀ e ∈ p, e.2 = [] ∨ ∃ inA J q α, e.2 = [wordPoint inA J q α]) ∧
      ∀ g, squareValue G hA V oN K U g = listKernelValue p g := by
  let P : List (G.variables ι).Point → Prop :=
    fun m => m = [] ∨ ∃ inA J q α, m = [wordPoint inA J q α]
  have hzero : IsCombination P fun _ => (0 : StateRing) := ⟨[], by simp, fun g => by simp⟩
  have hκ : ∀ S, ∀ c ∈ operatorKernel V G oN K S, P c.2 := fun S c hc =>
    shape_of_mem_operatorKernel V G oN K hc
  have h₁ := isCombination_derivation (P := P) (boundaryMap G hA) _ hκ U
  show IsCombination P fun g => squareValue G hA V oN K U g
  simp only [squareValue, nestedValue, splitSum]
  refine ((h₁.add (IsCombination.listKernelValue _ fun c hc => ?_)).const_mul _).add
    (IsCombination.list_sum _ fun t _ =>
      (IsCombination.listKernelValue _ fun c hc => ?_).const_mul t.2.2)
  · rcases hκ _ c hc with h | ⟨inA, J, q, α, h⟩ <;> simp only [h]
    · exact hzero
    · refine IsCombination.list_sum _ fun z hz => ⟨[(1, [z])], fun e he => ?_, fun g => ?_⟩
      · obtain rfl := List.mem_singleton.1 he
        obtain rfl := List.mem_singleton.1 (show z ∈ [_] from hz)
        exact .inr ⟨_, _, _, _, rfl⟩
      · simp [BVBFV.listKernelValue]
  · rcases hκ _ c hc with h | ⟨inA, J, q, α, h⟩ <;> simp only [h]
    · exact hzero
    · exact ⟨_, hκ _, fun g => rfl⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space N] [CompactSpace N] in
/-- A list without residual variables consists of boundary variables. -/
theorem exists_map_boundaryInclusion (U : List (G.variables ι).Point)
    (hU : ∀ x ∈ U, CompositeIndex.block? x.1 ≠ none) :
    ∃ U' : List ((G.boundaryData G.eta).variables ι).Point,
      U'.map (boundaryInclusion G G.eta) = U := by
  induction U with
  | nil => exact ⟨[], rfl⟩
  | cons x U ih =>
    obtain ⟨U', hU'⟩ := ih fun y hy => hU y (List.mem_cons_of_mem _ hy)
    obtain ⟨_ | c, α⟩ := x
    · exact absurd rfl (hU _ List.mem_cons_self)
    · exact ⟨⟨Sum.inr c, α⟩ :: U', by rw [List.map_cons, hU']; rfl⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space N] [CompactSpace N] in
/-- A formal functional with the last variables fixed is one of the boundary fields. -/
theorem mem_formalFunctionals_inclusion_append {F : List (G.variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals (G.variables ι) StateRing) (T : List (G.variables ι).Point) :
    (fun m => F (m.map (boundaryInclusion G G.eta) ++ T)) ∈
      formalFunctionals ((G.boundaryData G.eta).variables ι) StateRing := by
  refine ⟨fun pre post i v v' => ?_, fun pre post i a v => ?_, fun pre post x y => ?_⟩
  · obtain ⟨_, _, r⟩ | c := i
    · exact (r : Empty).elim
    · simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append]
      exact hF.1 _ _ (Sum.inr c) v v'
  · obtain ⟨_, _, r⟩ | c := i
    · exact (r : Empty).elim
    · simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append]
      exact hF.2.1 _ _ (Sum.inr c) a v
  · simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append]
    rw [← (degree_boundaryInclusion G x).1, ← (degree_boundaryInclusion G y).1]
    exact hF.2.2 _ _ _ _

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space N] [CompactSpace N] in
/-- The same for the symmetry in the letters. -/
theorem isWordSymmetric_inclusion_append {F : List (G.variables ι).Point → StateRing}
    (hF : IsWordSymmetric G F) (T : List (G.variables ι).Point) :
    IsWordSymmetric (G.boundaryData G.eta)
      fun m => F (m.map (boundaryInclusion G G.eta) ++ T) := fun pre post inA u v a b q α => by
  simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append]
  exact hF _ (post.map (boundaryInclusion G G.eta) ++ T) inA u v a b q α

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **`Ω ∘ Ω` vanishes to an order** when, without residual fields, the kernel of the square kills
the formal functionals symmetric in the letters to this order. -/
theorem coeff_boundaryOperator_boundaryOperator_eq_zero [Fintype ι] (hn : n ≠ 0)
    (h : ∀ (U : List ((G.boundaryData G.eta).variables ι).Point),
      ∀ g ∈ formalFunctionals ((G.boundaryData G.eta).variables ι) StateRing,
      IsWordSymmetric (G.boundaryData G.eta) g → ∀ i ≤ K,
      PowerSeries.coeff i (squareValue (G.boundaryData G.eta) hA V oN K U g) = 0)
    {F : List (G.variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals (G.variables ι) StateRing) (hFw : IsWordSymmetric G F) {j : ℕ}
    (hjK : j ≤ K) (l : List (G.variables ι).Point) :
    PowerSeries.coeff j (boundaryOperator V G oN (boundaryOperator V G oN F) l) = 0 := by
  rw [coeff_boundaryOperator_boundaryOperator G hA V hn oN hF hjK, splitSum, map_list_sum,
    List.map_map]
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨s, -, rfl⟩ := List.mem_map.1 hx
  simp only [Function.comp_apply, PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun a ha => mul_eq_zero_of_right _ ?_
  have hi : a.2 ≤ K := by have := Finset.mem_antidiagonal.1 ha; omega
  by_cases hU : ∃ y ∈ s.1, CompositeIndex.block? y.1 = none
  · rw [squareValue_eq_zero_of_mem V G hA oN K hU, map_zero]
  · obtain ⟨U', hU'⟩ := exists_map_boundaryInclusion G s.1 fun y hy e => hU ⟨y, hy, e⟩
    rw [← hU', squareValue_inclusion V G hA oN K U']
    exact h U' _ (mem_formalFunctionals_inclusion_append G hF s.2.1)
      (isWordSymmetric_inclusion_append G hFw s.2.1) _ hi

end BVBFV
