import Canon.Garside.Cycling
import Canon.Lemmas.Garside.CyclingCanonicalForm
import Canon.Lemmas.Braid.DualThree
import Canon.Lemmas.Braid.Summit

/-!
# Tests for cycling and decycling

General properties (conjugacy, the product form of both operations, the commutative case),
existence and uniqueness in a group with a Garside structure together with the monotonicity of
infimum and supremum, and worked examples in the braid group on three strands with the band
generators and the element `δ`: a cycling that raises the infimum, a braid whose cycling and
decycling differ, and a braid with non-zero infimum, where the twist by `δ` matters.
-/

namespace Garside.CyclingSanity

open Garside.Summit

/-! ### General properties -/

section General

variable {G : Type*} [Group G]

/-- The cycling of `W` is a conjugate of `W`. -/
theorem exists_conj_of_isCycling (S : Set G) (Δ W W' : G) (h : IsCycling S Δ W W') :
    ∃ X : G, X⁻¹ * W * X = W' := by
  rcases h with ⟨u, -, rfl⟩ | ⟨u, A, l, -, rfl⟩
  · exact ⟨1, by simp⟩
  · exact ⟨_, rfl⟩

/-- The decycling of `W` is a conjugate of `W`. -/
theorem exists_conj_of_isDecycling (S : Set G) (Δ W W' : G) (h : IsDecycling S Δ W W') :
    ∃ X : G, X⁻¹ * W * X = W' := by
  rcases h with ⟨u, -, rfl⟩ | ⟨u, l, A, -, rfl⟩
  · exact ⟨1, by simp⟩
  · exact ⟨A⁻¹, by simp⟩

/-- Cycling moves the first factor to the end: the cycling of `Δ ^ u * (A * A₂ * ⋯ * Aₖ)` is
`Δ ^ u * (A₂ * ⋯ * Aₖ) * (Δ ^ u * A * (Δ ^ u)⁻¹)`. -/
theorem isCycling_cons (S : Set G) (Δ W A : G) (u : ℤ) (l : List G)
    (h : IsLeftCanonicalForm S Δ W u (A :: l)) :
    IsCycling S Δ W (Δ ^ u * l.prod * (Δ ^ u * A * (Δ ^ u)⁻¹)) := by
  refine Or.inr ⟨u, A, l, h, ?_⟩
  rw [h.2.2, List.prod_cons]
  group

/-- Decycling moves the last factor to the front: the decycling of
`Δ ^ u * (A₁ * ⋯ * Aₖ₋₁ * A)` is `Δ ^ u * ((Δ ^ u)⁻¹ * A * Δ ^ u) * (A₁ * ⋯ * Aₖ₋₁)`. -/
theorem isDecycling_concat (S : Set G) (Δ W A : G) (u : ℤ) (l : List G)
    (h : IsLeftCanonicalForm S Δ W u (l ++ [A])) :
    IsDecycling S Δ W (Δ ^ u * ((Δ ^ u)⁻¹ * A * Δ ^ u) * l.prod) := by
  refine Or.inr ⟨u, l, A, h, ?_⟩
  rw [h.2.2, List.prod_append, List.prod_singleton]
  group

/-- An element whose left-canonical form has no factor is its own cycling and decycling. -/
theorem isCycling_nil (S : Set G) (Δ W : G) (u : ℤ) (h : IsLeftCanonicalForm S Δ W u []) :
    IsCycling S Δ W W ∧ IsDecycling S Δ W W :=
  ⟨Or.inl ⟨u, h, rfl⟩, Or.inl ⟨u, h, rfl⟩⟩

/-- In a commutative group cycling and decycling change nothing. -/
theorem eq_of_isCycling_of_comm {A : Type*} [CommGroup A] (S : Set A) (Δ W W' : A) :
    (IsCycling S Δ W W' → W' = W) ∧ (IsDecycling S Δ W W' → W' = W) := by
  constructor
  · rintro (⟨u, -, rfl⟩ | ⟨u, B, l, -, rfl⟩)
    · rfl
    · rw [mul_comm, mul_inv_cancel_left]
  · rintro (⟨u, -, rfl⟩ | ⟨u, l, B, -, rfl⟩)
    · rfl
    · rw [mul_comm B W, mul_inv_cancel_right]

end General

/-! ### Groups with a Garside structure -/

section Hyp

variable {G : Type*} [Group G] {S : Set G} {Δ : G} {ℓ : G → ℤ}

/-- Cycling is the cycling step of the lemma files, which is defined through greatest lower
bounds instead of the left-canonical form. -/
theorem isCyclingStep_of_isCycling (h : Hyp S Δ ℓ) {W W' : G} (hc : IsCycling S Δ W W') :
    IsCyclingStep S Δ W W' := by
  rcases hc with ⟨u, hW, rfl⟩ | ⟨u, A, l, hW, rfl⟩
  · exact h.isCyclingStep_of_isLeftCanonicalForm_nil hW
  · exact h.isCyclingStep_of_isLeftCanonicalForm_cons hW

theorem isDecyclingStep_of_isDecycling (h : Hyp S Δ ℓ) {W W' : G}
    (hc : IsDecycling S Δ W W') : IsDecyclingStep S Δ W W' := by
  rcases hc with ⟨u, hW, rfl⟩ | ⟨u, l, A, hW, rfl⟩
  · exact h.isDecyclingStep_of_isLeftCanonicalForm_nil hW
  · exact h.isDecyclingStep_of_isLeftCanonicalForm_concat hW

/-- Every element has exactly one cycling. -/
theorem existsUnique_isCycling (h : Hyp S Δ ℓ) (W : G) : ∃! W' : G, IsCycling S Δ W W' := by
  obtain ⟨⟨u, l⟩, hW, -⟩ := h.existsUnique_isLeftCanonicalForm W
  have hex : ∃ W' : G, IsCycling S Δ W W' := by
    cases l with
    | nil => exact ⟨W, Or.inl ⟨u, hW, rfl⟩⟩
    | cons A l => exact ⟨_, Or.inr ⟨u, A, l, hW, rfl⟩⟩
  obtain ⟨W', hW'⟩ := hex
  exact ⟨W', hW', fun W'' hW'' => h.isCyclingStep_unique (isCyclingStep_of_isCycling h hW'')
    (isCyclingStep_of_isCycling h hW')⟩

/-- Every element has exactly one decycling. -/
theorem existsUnique_isDecycling (h : Hyp S Δ ℓ) (W : G) :
    ∃! W' : G, IsDecycling S Δ W W' := by
  obtain ⟨⟨u, l⟩, hW, -⟩ := h.existsUnique_isLeftCanonicalForm W
  have hex : ∃ W' : G, IsDecycling S Δ W W' := by
    rcases List.eq_nil_or_concat l with rfl | ⟨l', A, rfl⟩
    · exact ⟨W, Or.inl ⟨u, hW, rfl⟩⟩
    · exact ⟨_, Or.inr ⟨u, l', A, by simpa using hW, rfl⟩⟩
  obtain ⟨W', hW'⟩ := hex
  exact ⟨W', hW', fun W'' hW'' => h.isDecyclingStep_unique
    (isDecyclingStep_of_isDecycling h hW'') (isDecyclingStep_of_isDecycling h hW')⟩

/-- Cycling does not lower the infimum and does not raise the supremum. -/
theorem inf_le_sup_le_of_isCycling (h : Hyp S Δ ℓ) {W W' : G} (hc : IsCycling S Δ W W') :
    inf S Δ W ≤ inf S Δ W' ∧ sup S Δ W' ≤ sup S Δ W :=
  ⟨h.inf_le_of_isCyclingStep (isCyclingStep_of_isCycling h hc),
    h.sup_le_of_isCyclingStep (isCyclingStep_of_isCycling h hc)⟩

/-- Decycling does not lower the infimum and does not raise the supremum. -/
theorem inf_le_sup_le_of_isDecycling (h : Hyp S Δ ℓ) {W W' : G} (hc : IsDecycling S Δ W W') :
    inf S Δ W ≤ inf S Δ W' ∧ sup S Δ W' ≤ sup S Δ W :=
  ⟨h.inf_le_of_isDecyclingStep (isDecyclingStep_of_isDecycling h hc),
    h.sup_le_of_isDecyclingStep (isDecyclingStep_of_isDecycling h hc)⟩

end Hyp

/-! ### Braid groups -/

section BraidGroups

open Braid Braid.BraidGroup

/-- In the braid group on `n ≥ 2` strands with the band generators and the element `δ`, every
braid has exactly one cycling and exactly one decycling. -/
theorem existsUnique_isCycling_band (n : ℕ) (hn : 2 ≤ n) (W : BraidGroup n) :
    (∃! W' : BraidGroup n, IsCycling (bandGenerators n) (dualGarside n) W W') ∧
      ∃! W' : BraidGroup n, IsDecycling (bandGenerators n) (dualGarside n) W W' :=
  ⟨existsUnique_isCycling (dualSummitHyp n hn) W, existsUnique_isDecycling (dualSummitHyp n hn) W⟩

/-- The same holds with the Artin generators and the half twist. -/
theorem existsUnique_isCycling_artin (n : ℕ) (hn : 2 ≤ n) (W : BraidGroup n) :
    (∃! W' : BraidGroup n, IsCycling (Set.range σ) (garside n) W W') ∧
      ∃! W' : BraidGroup n, IsDecycling (Set.range σ) (garside n) W W' :=
  ⟨existsUnique_isCycling (summitHyp n hn) W, existsUnique_isDecycling (summitHyp n hn) W⟩

/-- Cycling and decycling a braid, for the band generators and `δ`, do not lower its infimum
and do not raise its supremum. -/
theorem inf_le_sup_le_of_isCycling_band (n : ℕ) (hn : 2 ≤ n) {W W' : BraidGroup n}
    (hc : IsCycling (bandGenerators n) (dualGarside n) W W' ∨
      IsDecycling (bandGenerators n) (dualGarside n) W W') :
    inf (bandGenerators n) (dualGarside n) W ≤ inf (bandGenerators n) (dualGarside n) W' ∧
      sup (bandGenerators n) (dualGarside n) W' ≤ sup (bandGenerators n) (dualGarside n) W := by
  rcases hc with hc | hc
  · exact inf_le_sup_le_of_isCycling (dualSummitHyp n hn) hc
  · exact inf_le_sup_le_of_isDecycling (dualSummitHyp n hn) hc

end BraidGroups

/-! ### The braid group on three strands with the band generators -/

section Braid

open Braid Braid.BraidGroup Braid.DualThree

theorem mem_bandGenerators_of_mem_pair {a b x : BraidGroup 3} (ha : a ∈ bandGenerators 3)
    (hb : b ∈ bandGenerators 3) (hx : x ∈ [a, b]) : x ∈ bandGenerators 3 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ha
  · exact hb

/-- The left-canonical form of `σ 0 * σ 1` for the band generators has the two factors `σ 0`
and `σ 1`, since their product is not `δ = σ 1 * σ 0`. -/
theorem isLeftCanonicalForm_σ_zero_mul_σ_one :
    IsLeftCanonicalForm (bandGenerators 3) (dualGarside 3) ((σ 0 : BraidGroup 3) * σ 1) 0
      [σ 0, σ 1] := by
  have := isLeftCanonicalForm_of_chain 0 (l := [(σ 0 : BraidGroup 3), σ 1])
    (fun x hx => mem_bandGenerators_of_mem_pair (σ_mem_bandGenerators 0)
      (σ_mem_bandGenerators 1) hx)
    (List.IsChain.cons_cons (by rw [dualGarside_three]; exact σ_zero_mul_σ_one_ne)
      (List.IsChain.singleton _))
  simpa using this

/-- A cycling that raises the infimum: the cycling of `σ 0 * σ 1` is `σ 1 * σ 0 = δ`, of
infimum 1, while `σ 0 * σ 1` has infimum 0. -/
theorem isCycling_σ_zero_mul_σ_one :
    IsCycling (bandGenerators 3) (dualGarside 3) ((σ 0 : BraidGroup 3) * σ 1) (dualGarside 3) ∧
      inf (bandGenerators 3) (dualGarside 3) ((σ 0 : BraidGroup 3) * σ 1) = 0 ∧
      inf (bandGenerators 3) (dualGarside 3) (dualGarside 3) = 1 := by
  have h := dualSummitHyp 3 (by norm_num)
  refine ⟨?_, h.inf_eq_of_isLeftCanonicalForm isLeftCanonicalForm_σ_zero_mul_σ_one, ?_⟩
  · have := isCycling_cons _ _ _ _ _ _ isLeftCanonicalForm_σ_zero_mul_σ_one
    simpa [dualGarside_three] using this
  · apply h.inf_eq_of_isLeftCanonicalForm (l := [])
    exact ⟨by simp, List.IsChain.nil, by simp⟩

/-- The left-canonical form of `σ 0 * σ 0 * σ 1` has the three factors `σ 0`, `σ 0`, `σ 1`. -/
theorem isLeftCanonicalForm_σ_zero_sq_mul_σ_one :
    IsLeftCanonicalForm (bandGenerators 3) (dualGarside 3)
      ((σ 0 : BraidGroup 3) * σ 0 * σ 1) 0 [σ 0, σ 0, σ 1] := by
  have := isLeftCanonicalForm_of_chain 0 (l := [(σ 0 : BraidGroup 3), σ 0, σ 1])
    (fun x hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact σ_mem_bandGenerators 0
      · exact mem_bandGenerators_of_mem_pair (σ_mem_bandGenerators 0)
          (σ_mem_bandGenerators 1) hx)
    (List.IsChain.cons_cons
      (by rw [dualGarside_three]; exact fun h => σ_zero_ne_σ_one (mul_right_cancel h))
      (List.IsChain.cons_cons (by rw [dualGarside_three]; exact σ_zero_mul_σ_one_ne)
        (List.IsChain.singleton _)))
  simpa [mul_assoc] using this

/-- With three factors cycling and decycling differ: the cycling of `σ 0 * σ 0 * σ 1` moves
the first factor to the end and gives `σ 0 * σ 1 * σ 0`, the decycling moves the last factor to
the front and gives `σ 1 * σ 0 * σ 0`. -/
theorem isCycling_σ_zero_sq_mul_σ_one :
    IsCycling (bandGenerators 3) (dualGarside 3) ((σ 0 : BraidGroup 3) * σ 0 * σ 1)
        (σ 0 * σ 1 * σ 0) ∧
      IsDecycling (bandGenerators 3) (dualGarside 3) ((σ 0 : BraidGroup 3) * σ 0 * σ 1)
        (σ 1 * σ 0 * σ 0) := by
  constructor
  · have := isCycling_cons _ _ _ _ _ _ isLeftCanonicalForm_σ_zero_sq_mul_σ_one
    simpa using this
  · have := isDecycling_concat (bandGenerators 3) (dualGarside 3) _ (σ 1) 0 [σ 0, σ 0]
      isLeftCanonicalForm_σ_zero_sq_mul_σ_one
    simpa [mul_assoc] using this

theorem σ_zero_mul_σ_one_mul_σ_zero_ne :
    (σ 0 : BraidGroup 3) * σ 1 * σ 0 ≠ σ 1 * σ 0 * σ 0 := fun h =>
  σ_zero_mul_σ_one_ne (mul_right_cancel h)

/-- The decycling of `σ 0 * σ 0 * σ 1` is not its cycling, and conversely. -/
theorem not_isCycling_σ_zero_sq_mul_σ_one :
    ¬IsCycling (bandGenerators 3) (dualGarside 3) ((σ 0 : BraidGroup 3) * σ 0 * σ 1)
        (σ 1 * σ 0 * σ 0) ∧
      ¬IsDecycling (bandGenerators 3) (dualGarside 3) ((σ 0 : BraidGroup 3) * σ 0 * σ 1)
        (σ 0 * σ 1 * σ 0) := by
  have h := dualSummitHyp 3 (by norm_num)
  constructor
  · intro hc
    exact σ_zero_mul_σ_one_mul_σ_zero_ne
      ((existsUnique_isCycling h _).unique isCycling_σ_zero_sq_mul_σ_one.1 hc)
  · intro hd
    exact σ_zero_mul_σ_one_mul_σ_zero_ne
      ((existsUnique_isDecycling h _).unique hd isCycling_σ_zero_sq_mul_σ_one.2)

/-- The left-canonical form of `δ * σ 0` is `δ ^ 1` times the single factor `σ 0`. -/
theorem isLeftCanonicalForm_dualGarside_mul_σ_zero :
    IsLeftCanonicalForm (bandGenerators 3) (dualGarside 3)
      (dualGarside 3 * (σ 0 : BraidGroup 3)) 1 [σ 0] := by
  have := isLeftCanonicalForm_of_chain 1 (l := [(σ 0 : BraidGroup 3)])
    (fun x hx => by
      rw [List.mem_singleton.1 hx]
      exact σ_mem_bandGenerators 0)
    (List.IsChain.singleton _)
  simpa using this

/-- With a non-zero infimum the moved factor is twisted by `δ`: the cycling of `δ * σ 0` is
`δ * (δ * σ 0 * δ⁻¹)`, which is `δ` times the band generator of the strands `2` and `0`; its
decycling is `σ 0 * δ`. -/
theorem isCycling_dualGarside_mul_σ_zero :
    IsCycling (bandGenerators 3) (dualGarside 3) (dualGarside 3 * (σ 0 : BraidGroup 3))
        (dualGarside 3 * band (2 : Fin 3) 0) ∧
      IsDecycling (bandGenerators 3) (dualGarside 3) (dualGarside 3 * (σ 0 : BraidGroup 3))
        (σ 0 * dualGarside 3) := by
  constructor
  · have := isCycling_cons _ _ _ _ _ _ isLeftCanonicalForm_dualGarside_mul_σ_zero
    simpa [dualGarside_conj_σ_zero] using this
  · have := isDecycling_concat (bandGenerators 3) (dualGarside 3) _ (σ 0) 1 []
      isLeftCanonicalForm_dualGarside_mul_σ_zero
    simpa [mul_assoc] using this

/-- The cycling of `δ * σ 0` is neither `δ * σ 1`, which the twist by the inverse of `δ` would
give, nor the conjugate `σ 0⁻¹ * (δ * σ 0) * σ 0` by the untwisted first factor, nor the
decycling `σ 0 * δ`. -/
theorem not_isCycling_dualGarside_mul_σ_zero :
    ¬IsCycling (bandGenerators 3) (dualGarside 3) (dualGarside 3 * (σ 0 : BraidGroup 3))
        (dualGarside 3 * σ 1) ∧
      ¬IsCycling (bandGenerators 3) (dualGarside 3) (dualGarside 3 * (σ 0 : BraidGroup 3))
        ((σ 0)⁻¹ * (dualGarside 3 * σ 0) * σ 0) ∧
      ¬IsCycling (bandGenerators 3) (dualGarside 3) (dualGarside 3 * (σ 0 : BraidGroup 3))
        (σ 0 * dualGarside 3) := by
  have h := dualSummitHyp 3 (by norm_num)
  have key : ∀ X : BraidGroup 3, toPerm 3 X ≠ toPerm 3 (dualGarside 3 * band (2 : Fin 3) 0) →
      ¬IsCycling (bandGenerators 3) (dualGarside 3) (dualGarside 3 * (σ 0 : BraidGroup 3)) X := by
    intro X hX hc
    exact hX (congrArg (toPerm 3)
      ((existsUnique_isCycling h _).unique hc isCycling_dualGarside_mul_σ_zero.1))
  refine ⟨key _ ?_, key _ ?_, key _ ?_⟩ <;>
    · simp only [dualGarside_three, band_two_zero, map_mul, map_inv, toPerm_σ]
      decide

end Braid

end Garside.CyclingSanity
