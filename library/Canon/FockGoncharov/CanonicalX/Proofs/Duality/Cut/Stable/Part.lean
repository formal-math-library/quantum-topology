import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Root

/-!
# Parts with tied weights are loop-like

At each vertex of a part the weight of the class of the vertex is large at the first child and
its negative at the second, up to the tie: every class of value `β` carries a tie `σ` close to
`K * β`, and a negative one when `β = 0`. Then the weights of the short windings are positions
times `4 * K` up to a small error, so the part is loop-like with the total `4 * σ`.

## Main definitions

* `Stable.Tied`: the tie of a class is close to a multiple of its value.
* `Stable.Part`: a part whose weights are a large multiple of the classes plus the tie.

## Main results

* `Stable.Part.loopLike`: such a part is loop-like.
-/

namespace ConjectureProofs.FGDuality.Stable

open FockGoncharov FockGoncharov.TrivalentRibbonGraph

variable {E : Type*}

/-- The tie `σ` of a class of value `β` is at most `R` away from `K * β`, and negative when the
value is zero. -/
def Tied (K R β σ : ℤ) : Prop :=
  K * β - R ≤ σ ∧ σ ≤ K * β + R ∧ (β = 0 → σ < 0)

/-- The weights of a vertex whose children have the coordinates `X`, `Y` and the values `β₁`,
`β₂` are tied: the entries are at most `N`, the main weight is at least `100 * K * N`. -/
structure NodeBound (K R N M X Y β₁ β₂ σ σ₁ σ₂ : ℤ) : Prop where
  /-- The first child coordinate passes its threshold. -/
  nonneg : 0 ≤ Y
  /-- The second child coordinate passes its threshold. -/
  nonpos : X + β₂ ≤ 0
  /-- The value is not negative. -/
  value : 0 ≤ β₁ + β₂ + 2 * (X + Y)
  /-- The entries are bounded. -/
  bound : β₁ + β₂ + Y - X + 2 ≤ N
  /-- The tie is small against its multiplier. -/
  small : 60 * R * N ≤ K
  /-- The main weight is large. -/
  large : 100 * K * N ≤ M
  /-- The tie of the value. -/
  tied : Tied K R (β₁ + β₂ + 2 * (X + Y)) σ

variable {K R N M X Y β₁ β₂ σ σ₁ σ₂ : ℤ}

namespace NodeBound

variable (h : NodeBound K R N M X Y β₁ β₂ σ σ₁ σ₂) (h₁ : Tied K R β₁ σ₁) (h₂ : Tied K R β₂ σ₂)
  (n₁ : 0 ≤ β₁) (n₂ : 0 ≤ β₂)

include h n₁ n₂ in
omit h₁ h₂ in
/-- The constants are positive and ordered. -/
theorem consts : 0 ≤ R ∧ R ≤ R * N ∧ 0 ≤ K ∧ K ≤ K * N ∧ 2 ≤ N := by
  have hN : 2 ≤ N := by have := h.bound; have := h.nonneg; have := h.nonpos; omega
  have hR : 0 ≤ R := by have := h.tied.1; have := h.tied.2.1; omega
  have hRN : R ≤ R * N := le_mul_of_one_le_right hR (by omega)
  have hK : 0 ≤ K := by have := h.small; linarith
  exact ⟨hR, hRN, hK, le_mul_of_one_le_right hK (by omega), hN⟩

include h h₁ h₂ n₁ n₂ in
/-- The windings from a sum `a` that is `M + K * (4 * lo + Δ)` up to `10 * R`, or smaller. -/
theorem turnBound {a lo : ℤ} (ha : a ≤ M + K * (4 * lo + (2 * X - 2 * Y + β₂ - β₁)) + 10 * R)
    (hlo : - (3 * N) ≤ lo) (hlo' : lo ≤ 3 * N) :
    TurnBound X Y β₁ β₂ (M + σ - 2 * σ₁) (-M + σ - 2 * σ₂) (4 * σ₁) (4 * σ₂) a lo := by
  obtain ⟨hR, hRN, hK, hKN, hN⟩ := h.consts n₁ n₂
  obtain ⟨l₁, u₁, -⟩ := h₁
  obtain ⟨l₂, u₂, -⟩ := h₂
  obtain ⟨l, u, hz⟩ := h.tied
  have hY := h.nonneg
  have hX := h.nonpos
  have hN' := h.bound
  have hsmall := h.small
  have hlarge := h.large
  intro j hj
  set β := β₁ + β₂ + 2 * (X + Y) with hβ
  have hβ0 : 0 ≤ β := h.value
  -- `J` stands for `j * β`, `Pj` for the weight of the rounds
  obtain ⟨hJ, hPj⟩ : (j : ℤ) * β ≤ 8 * N ∧ (j : ℤ) * σ ≤ K * (j * β) + 8 * (R * N) := by
    rcases hβ0.eq_or_lt with h0 | h0
    · have hs := hz h0.symm
      rw [← h0, mul_zero, mul_zero]
      exact ⟨by omega, by nlinarith⟩
    · have hJ : (j : ℤ) * β ≤ 8 * N := by
        rcases hj with rfl | hj
        · push_cast; omega
        · have : ((j : ℤ) - 1) * β = j * β - β := by ring
          omega
      have hjle : (j : ℤ) ≤ j * β := le_mul_of_one_le_right (by positivity) h0
      refine ⟨hJ, ?_⟩
      have h1 : (j : ℤ) * σ ≤ j * (K * β + R) := mul_le_mul_of_nonneg_left u (by positivity)
      have h2 : (j : ℤ) * R ≤ 8 * N * R := mul_le_mul_of_nonneg_right (by omega) hR
      linarith
  have hA : a + j * (4 * σ₁ + 4 * σ₂ + 2 * ((M + σ - 2 * σ₁) + (-M + σ - 2 * σ₂))) =
      a + 4 * (j * σ) := by ring
  have lt : ∀ z : ℤ, z < 0 → K * z ≤ -K := fun z hz => by
    have : K * z ≤ K * (-1) := mul_le_mul_of_nonneg_left (by omega) hK
    linarith
  intro A
  have hAd : A = a + 4 * (j * σ) := hA
  refine ⟨fun hc => ?_, fun hc => ?_, ?_, fun hc => ?_, fun hc => ?_⟩
  · have := lt _ hc
    linarith
  · have := lt _ hc
    linarith
  · have : K * (4 * lo + 4 * (j * β) + 8 * X + 4 * β₂ - (2 * X - 2 * Y + β₂ - β₁)) ≤
        K * (60 * N) := mul_le_mul_of_nonneg_left (by omega) hK
    linarith
  · have := lt (lo + j * β + 2 * X + β₂ + Y) (by
      have : ((j : ℤ) + 1) * β = j * β + β := by ring
      omega)
    linarith
  · have := lt (lo + j * β + 2 * X + β₂ + Y + β₁) (by
      have : ((j : ℤ) + 1) * β = j * β + β := by ring
      omega)
    linarith

end NodeBound

variable [Fintype E] [DecidableEq E]

/-- A part of the graph with tied weights: loops, and vertices at which the weight is the main
weight at the first child, its negative at the second and the ties. -/
inductive Part (Γ : TrivalentRibbonGraph E) (m W : E → ℤ) (K R N : ℤ) :
    E × Bool → ℤ → ℤ → Set (E × Bool) → Prop
  | leaf {d y : E × Bool} {σ : ℤ} (h₁ : Γ.rot (otherEnd d) = y) (h₂ : Γ.rot y = otherEnd y)
      (h₃ : Γ.rot (otherEnd y) = otherEnd d) (hm : 0 ≤ m y.1) (hW : W y.1 = 4 * σ)
      (ht : Tied K R (m y.1) σ) :
      Part Γ m W K R N d (m y.1) σ {y, otherEnd y}
  | node {d p₁ p₂ : E × Bool} {β₁ β₂ σ₁ σ₂ σ M : ℤ} {S₁ S₂ : Set (E × Bool)}
      (h₁ : Γ.rot (otherEnd d) = p₁) (h₂ : Γ.rot p₁ = p₂) (h₃ : Γ.rot p₂ = otherEnd d)
      (c₁ : Part Γ m W K R N p₁ β₁ σ₁ S₁) (c₂ : Part Γ m W K R N p₂ β₂ σ₂ S₂)
      (hn : NodeBound K R N M (m p₂.1) (m p₁.1) β₁ β₂ σ σ₁ σ₂)
      (hW₁ : W p₁.1 = M + σ - 2 * σ₁) (hW₂ : W p₂.1 = -M + σ - 2 * σ₂) :
      Part Γ m W K R N d (β₁ + β₂ + 2 * (m p₂.1 + m p₁.1)) σ
        (S₁ ∪ S₂ ∪ {p₁, p₂, otherEnd p₁, otherEnd p₂})

variable {Γ : TrivalentRibbonGraph E} {m W : E → ℤ} {d : E × Bool} {β : ℤ} {S : Set (E × Bool)}

omit [Fintype E] [DecidableEq E] in
/-- The value of a part is tied and not negative. -/
theorem Part.tied (h : Part Γ m W K R N d β σ S) : Tied K R β σ ∧ 0 ≤ β := by
  cases h with
  | leaf _ _ _ hm _ ht => exact ⟨ht, hm⟩
  | node _ _ _ _ _ hn _ _ => exact ⟨hn.tied, hn.value⟩

/-- **A part with tied weights is loop-like of the total `4 * σ`.** -/
theorem Part.loopLike (h : Part Γ m W K R N d β σ S) : LoopLike Γ m W d β (4 * σ) S := by
  induction h with
  | leaf h₁ h₂ h₃ hm hW _ => exact hW ▸ loopLike_of_loop hm h₁ h₂ h₃
  | @node d p₁ p₂ β₁ β₂ σ₁ σ₂ σ M S₁ S₂ h₁ h₂ h₃ c₁ c₂ hn hW₁ hW₂ ih₁ ih₂ =>
    obtain ⟨t₁, n₁⟩ := c₁.tied
    obtain ⟨t₂, n₂⟩ := c₂.tied
    have htb := fun {a lo : ℤ} => hn.turnBound (a := a) (lo := lo) t₁ t₂ n₁ n₂
    obtain ⟨hR, hRN, hK, hKN, hN⟩ := hn.consts n₁ n₂
    obtain ⟨l₁, u₁, -⟩ := t₁
    obtain ⟨l₂, u₂, -⟩ := t₂
    obtain ⟨l, u, -⟩ := hn.tied
    have hY := hn.nonneg
    have hX := hn.nonpos
    have hN' := hn.bound
    have hsmall := hn.small
    have hlarge := hn.large
    have bd : ∀ z : ℤ, z ≤ 20 * N → K * z ≤ K * (20 * N) := fun z hz =>
      mul_le_mul_of_nonneg_left hz hK
    have lt : ∀ z : ℤ, z < 0 → K * z ≤ -K := fun z hz => by
      have : K * z ≤ K * (-1) := mul_le_mul_of_nonneg_left (by omega) hK
      linarith
    rw [show 4 * σ = 4 * σ₁ + 4 * σ₂ + 2 * (W p₁.1 + W p₂.1) by rw [hW₁, hW₂]; ring]
    refine LoopLike.cherry h₁ h₂ h₃ ih₁ ih₂ hn.value hY hX ?_ ?_ ?_ ?_ (fun hc => ?_)
      (fun hc => ?_) (fun hc => ?_) ?_ ?_ ?_ ?_ ?_ <;> simp only [hW₁, hW₂]
    · have := bd (β₁ - β₂ + 2 * (m p₂.1 + m p₁.1)) (by omega)
      linarith
    · have := bd (β₁ + 3 * β₂ + 2 * (m p₂.1 + m p₁.1)) (by omega)
      linarith
    · have := bd (β₁ + 3 * β₂ + 6 * (m p₂.1 + m p₁.1)) (by omega)
      linarith
    · have := bd (5 * β₁ + 3 * β₂ + 6 * (m p₂.1 + m p₁.1)) (by omega)
      linarith
    · have := lt _ hc
      linarith
    · have := lt _ hc
      linarith
    · have := lt _ hc
      linarith
    · refine htb ?_ (by omega) (by omega)
      have := bd (-(4 * -(β₁ + β₂ + 2 * (m p₂.1 + m p₁.1)) +
        (2 * m p₂.1 - 2 * m p₁.1 + β₂ - β₁))) (by omega)
      linarith
    all_goals exact htb (by linarith) (by omega) (by omega)

end ConjectureProofs.FGDuality.Stable
