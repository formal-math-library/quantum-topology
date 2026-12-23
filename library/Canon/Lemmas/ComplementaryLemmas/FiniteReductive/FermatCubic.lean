import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.SupersingularCurve

/-!
# Twisted points of the cubic `x³ + y³ = 1` in characteristic two

Let `k` be an algebraically closed field of characteristic two, `m` a positive integer and `α` and
`β` cube roots of unity in `k`. We count the solutions of `x³ + y³ = 1` with `α x ^ 4 ^ m = x` and
`β y ^ 4 ^ m = y`.
-/

open Finset Polynomial

namespace ComplementaryLemmas.DeligneLusztig

variable {k : Type*} [Field k] [CharP k 2] {m : ℕ} {α β γ : k}

/-- The solutions of `x³ + y³ = 1` on the product of two lines. -/
def fermat (m : ℕ) (α β : k) : Set (k × k) :=
  {p | p.1 ∈ line m α ∧ p.2 ∈ line m β ∧ p.1 ^ 3 + p.2 ^ 3 = 1}

/-- Exchange of the coordinates. -/
theorem ncard_fermat_comm : (fermat m α β).ncard = (fermat m β α).ncard := by
  rw [← Set.ncard_image_of_injective _ Prod.swap_injective]
  congr 1
  ext p
  constructor
  · rintro ⟨p, ⟨h₁, h₂, h⟩, rfl⟩
    exact ⟨h₂, h₁, (add_comm _ _).trans h⟩
  · rintro ⟨h₁, h₂, h⟩
    exact ⟨p.swap, ⟨h₂, h₁, (add_comm _ _).trans h⟩, p.swap_swap⟩

/-- The solutions of `a b (a + b) = 1` on a line. -/
def drinfeld (m : ℕ) (α : k) : Set (k × k) :=
  {p | p.1 ∈ line m α ∧ p.2 ∈ line m α ∧ p.1 * p.2 * (p.1 + p.2) = 1}

/-- The curves `a b (a + b) = 1` and `s² + s = u³` are isomorphic outside the two points with
`u = 0`. -/
theorem ncard_drinfeld_add [IsAlgClosed k] (hm : m ≠ 0) (hα : α ^ 3 = 1) :
    (drinfeld m α).ncard + 2 = Nat.card (Points m (α ^ 2)) := by
  have hα' : (α ^ 2) ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hα, one_pow]
  have hα0 : α ≠ 0 := by rintro rfl; simp at hα
  have := finite_points hm hα'
  let S : Set (k × k) := {p | p.1 ∈ line m (α ^ 2) ∧ p.2 ^ 4 ^ m = p.2 ∧ p.2 ^ 2 + p.2 = p.1 ^ 3}
  have hS : S.Finite := this
  have h2 : ({(0, 0), (0, 1)} : Set (k × k)) ⊆ S := by
    rintro _ (rfl | rfl)
    · simp [S]
    · simp [S, CharTwo.add_self_eq_zero]
  have h := Set.ncard_sdiff_add_ncard_of_subset h2 hS
  rw [Set.ncard_pair (by simp)] at h
  refine Eq.trans ?_ h
  congr 1
  refine Set.ncard_congr (fun p _ ↦ (p.2⁻¹, p.1 / p.2)) ?_ ?_ ?_
  · rintro ⟨a, b⟩ ⟨ha, hb, h⟩
    simp only at h
    have hb0 : b ≠ 0 := by rintro rfl; simp at h
    rw [mem_line] at ha hb
    simp only at ha hb
    have hbN : b ^ 4 ^ m ≠ 0 := pow_ne_zero _ hb0
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rw [mem_line]
      simp only [inv_pow]
      field_simp
      linear_combination - α ^ 2 * hb + b ^ 4 ^ m * hα
    · simp only [div_pow]
      rw [div_eq_div_iff hbN hb0]
      linear_combination b ^ 4 ^ m * ha - a ^ 4 ^ m * hb
    · simp only
      field_simp
      linear_combination h
    · simp [hb0]
  · rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨ha, hb, h⟩ ⟨ha', hb', h'⟩ e
    simp only at h h'
    have hb0 : b ≠ 0 := by rintro rfl; simp at h
    simp only [Prod.mk.injEq, inv_inj] at e
    obtain ⟨rfl, e⟩ := e
    simpa [hb0] using e
  · rintro ⟨u, s⟩ ⟨⟨hu, hs, h⟩, h0⟩
    simp only at h hu hs
    have hu0 : u ≠ 0 := by
      rintro rfl
      have : s * (s + 1) = 0 := by linear_combination h
      obtain rfl | h := mul_eq_zero.1 this
      · simp at h0
      · obtain rfl := CharTwo.add_eq_zero.1 h
        simp at h0
    have hu' : α * u = u ^ 4 ^ m := by
      rw [mem_line] at hu
      linear_combination - α * hu + u ^ 4 ^ m * hα
    refine ⟨(s / u, u⁻¹), ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [mem_line]
      simp only [div_pow, hs, ← hu']
      field_simp
    · rw [mem_line]
      simp only [inv_pow, ← hu']
      field_simp
    · simp only
      field_simp
      linear_combination h
    · simp [hu0]

section Omega

variable {ω : k} (hω : ω ^ 2 + ω + 1 = 0)

include hω

omit [CharP k 2] in
theorem omega_cube : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω

theorem omega_mul_mem {a : k} (ha : a ∈ line m α) : ω * a ∈ line m α := by
  rw [mem_line] at *
  rw [mul_pow, pow_four_eq (by linear_combination ω * (ω - 1) * hω)]
  linear_combination ω * ha

/-- The two cubics `a b (a + b) = 1` and `x³ + y³ = 1` differ by a change of coordinates over the
field with four elements. -/
theorem ncard_fermat_self : (fermat m α α).ncard = (drinfeld m α).ncard := by
  have h2 := CharTwo.two_eq_zero (R := k)
  refine Set.ncard_congr (fun p _ ↦ (p.1 + p.2, ω * p.1 + ω * (ω * p.2))) ?_ ?_ ?_
  · rintro ⟨x, y⟩ ⟨hx, hy, h⟩
    refine ⟨add_mem hx hy,
      add_mem (omega_mul_mem hω hx) (omega_mul_mem hω (omega_mul_mem hω hy)), ?_⟩
    simp only at h ⊢
    grind
  · rintro ⟨x, y⟩ ⟨x', y'⟩ - - e
    simp only [Prod.mk.injEq] at e ⊢
    constructor <;> grind
  · rintro ⟨a, b⟩ ⟨ha, hb, h⟩
    refine ⟨(ω * (ω * a) + b, ω * a + b), ⟨?_, ?_, ?_⟩, ?_⟩
    · exact add_mem (omega_mul_mem hω (omega_mul_mem hω ha)) hb
    · exact add_mem (omega_mul_mem hω ha) hb
    · simp only at h ⊢
      grind
    · simp only [Prod.mk.injEq]
      constructor <;> grind

end Omega

/-- The points of the union of three twisted cubics. -/
def fermatUnion (m : ℕ) (γ : k) : Set (k × k) :=
  {p | p.1 * p.2 ∈ line m γ ∧ (p.1 ^ 3) ^ 4 ^ m = p.1 ^ 3 ∧ p.1 ^ 3 + p.2 ^ 3 = 1}

theorem mem_fermatUnion (hα : α ^ 3 = 1) {p : k × k} (hp : p ∈ fermat m α β) :
    p ∈ fermatUnion m (α * β) := by
  obtain ⟨h₁, h₂, h⟩ := hp
  refine ⟨?_, cube_pow hα h₁, h⟩
  rw [mem_line] at *
  linear_combination p.2 * h₁ + α * p.1 ^ 4 ^ m * h₂

/-- The quotient of the cubic by the cube roots of unity. -/
def toPoints (γ : k) (p : fermatUnion m γ) : Points m γ :=
  ⟨(p.1.1 * p.1.2, p.1.1 ^ 3), p.2.1, p.2.2.1, by
    have := p.2.2.2
    simp only
    linear_combination p.1.1 ^ 3 * this + (p.1.1 ^ 3 - p.1.1 ^ 3 * p.1.2 ^ 3) *
      CharTwo.two_eq_zero (R := k)⟩

/-- A nonzero element has three cube roots. -/
theorem card_cube_root [IsAlgClosed k] {c : k} (hc : c ≠ 0) :
    Nat.card {x : k // x ^ 3 = c} = 3 := by
  have h3 : (3 : k) = 1 := by linear_combination CharTwo.two_eq_zero (R := k)
  have h : (X ^ 3 - C c : k[X]).Separable :=
    separable_X_pow_sub_C c (by simp [h3]) hc
  have := card_root h
  rw [natDegree_X_pow_sub_C] at this
  exact (Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ by simp [sub_eq_zero])).trans this

/-- The fibres of the quotient have three elements. -/
theorem card_toPoints [IsAlgClosed k] (q : Points m γ) :
    Nat.card {p : fermatUnion m γ // toPoints γ p = q} = 3 := by
  obtain ⟨hz, hs, h⟩ := q.2
  have h2 := CharTwo.two_eq_zero (R := k)
  have hp {p : fermatUnion m γ} (hp : toPoints γ p = q) :
      p.1.1 * p.1.2 = q.1.1 ∧ p.1.1 ^ 3 = q.1.2 ∧ p.1.1 ^ 3 + p.1.2 ^ 3 = 1 :=
    ⟨congrArg (fun q : Points m γ ↦ q.1.1) hp, congrArg (fun q : Points m γ ↦ q.1.2) hp, p.2.2.2⟩
  by_cases hs0 : q.1.2 = 0
  · have hz0 : q.1.1 = 0 := by
      rw [hs0] at h
      exact pow_eq_zero_iff (three_ne_zero) |>.1 (by linear_combination -h)
    have hp0 {p : fermatUnion m γ} (h : toPoints γ p = q) : p.1.1 = 0 :=
      pow_eq_zero_iff (three_ne_zero) |>.1 ((hp h).2.1.trans hs0)
    let e : {p : fermatUnion m γ // toPoints γ p = q} ≃ {y : k // y ^ 3 = 1} :=
      { toFun p := ⟨p.1.1.2, by simpa [hp0 p.2] using (hp p.2).2.2⟩
        invFun y := ⟨⟨(0, y), by simp, by simp, by simp [y.2]⟩,
          Subtype.ext (Prod.ext (by simp [toPoints, hz0]) (by simp [toPoints, hs0]))⟩
        left_inv p := Subtype.ext (Subtype.ext (Prod.ext (hp0 p.2).symm rfl))
        right_inv _ := rfl }
    rw [Nat.card_congr e, card_cube_root one_ne_zero]
  · have hx0 (x : {x : k // x ^ 3 = q.1.2}) : (x : k) ≠ 0 := fun h0 ↦ hs0 (by rw [← x.2, h0]; simp)
    let e : {p : fermatUnion m γ // toPoints γ p = q} ≃ {x : k // x ^ 3 = q.1.2} :=
      { toFun p := ⟨p.1.1.1, (hp p.2).2.1⟩
        invFun x := ⟨⟨(x, q.1.1 / x), by simpa [mul_div_cancel₀ _ (hx0 x)] using hz,
          by simpa [x.2] using hs, by
            simp only [div_pow, ← h, x.2]
            field_simp
            linear_combination q.1.2 * h2⟩,
          Subtype.ext (Prod.ext (mul_div_cancel₀ _ (hx0 x)) x.2)⟩
        left_inv p := Subtype.ext (Subtype.ext (Prod.ext rfl (by
          simp only [← (hp p.2).1]
          exact mul_div_cancel_left₀ _ (hx0 ⟨_, (hp p.2).2.1⟩))))
        right_inv _ := rfl }
    rw [Nat.card_congr e, card_cube_root hs0]

theorem finite_fermatUnion [IsAlgClosed k] (hm : m ≠ 0) (hγ : γ ^ 3 = 1) :
    (fermatUnion m γ).Finite := by
  have := finite_points hm hγ
  have (q : Points m γ) : Finite {p : fermatUnion m γ // toPoints γ p = q} :=
    Nat.finite_of_card_ne_zero (by simp [card_toPoints])
  exact .of_equiv _ (Equiv.sigmaFiberEquiv (toPoints γ))

/-- The number of points of the union of the three cubics. -/
theorem ncard_fermatUnion [IsAlgClosed k] (hm : m ≠ 0) (hγ : γ ^ 3 = 1) :
    (fermatUnion m γ).ncard = 3 * Nat.card (Points m γ) := by
  have := finite_points hm hγ
  let _ := Fintype.ofFinite (Points m γ)
  have (q : Points m γ) : Finite {p : fermatUnion m γ // toPoints γ p = q} :=
    Nat.finite_of_card_ne_zero (by simp [card_toPoints])
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.sigmaFiberEquiv (toPoints γ)),
    Nat.card_sigma]
  simp [card_toPoints, mul_comm]

omit [CharP k 2] in
/-- Two different cube roots of unity determine the third. -/
theorem eq_or_eq_or_eq (hα : α ^ 3 = 1) (hβ : β ^ 3 = 1) (h : α ≠ β) {w : k} (hw : w ^ 3 = 1) :
    w = α ∨ w = β ∨ w = (α * β) ^ 2 := by
  have h₁ : α ^ 2 + α * β + β ^ 2 = 0 :=
    mul_left_cancel₀ (sub_ne_zero.2 h) (by linear_combination hα - hβ)
  have h₂ : (α * β) ^ 2 = -(α + β) := by linear_combination α ^ 2 * h₁ - (α + β) * hα
  have : (w - α) * ((w - β) * (w - -(α + β))) = 0 := by
    linear_combination hw - w * h₁ + α * h₁ - hα
  simpa [h₂, sub_eq_zero] using this

/-- The union consists of three cubics. -/
theorem fermatUnion_eq (hα : α ^ 3 = 1) (hβ : β ^ 3 = 1) (h : α ≠ β) :
    fermatUnion m (α * β) = fermat m α β ∪ fermat m β α ∪ fermat m ((α * β) ^ 2) ((α * β) ^ 2) := by
  have hγ : (α * β) ^ 3 = 1 := by rw [mul_pow, hα, hβ, one_mul]
  refine Set.Subset.antisymm ?_ (Set.union_subset (Set.union_subset ?_ ?_) ?_)
  · rintro ⟨x, y⟩ ⟨hxy, hx, hp⟩
    rw [mem_line] at hxy
    simp only at hxy hx hp
    have key (w : k) (hw : w ^ 3 = 1) (hwx : w * x ^ 4 ^ m = x)
        (hwy : w ^ 2 * (α * β) * y ^ 4 ^ m = y) : (x, y) ∈ fermat m α β ∪ fermat m β α ∪
          fermat m ((α * β) ^ 2) ((α * β) ^ 2) := by
      obtain rfl | rfl | rfl := eq_or_eq_or_eq hα hβ h hw
      · refine Or.inl (Or.inl ⟨hwx, ?_, hp⟩)
        rw [mem_line]
        linear_combination hwy - β * y ^ 4 ^ m * hα
      · refine Or.inl (Or.inr ⟨hwx, ?_, hp⟩)
        rw [mem_line]
        linear_combination hwy - α * y ^ 4 ^ m * hβ
      · refine Or.inr ⟨hwx, ?_, hp⟩
        rw [mem_line]
        linear_combination hwy - (α * β) ^ 2 * y ^ 4 ^ m * hγ
    obtain rfl | hx0 := eq_or_ne x 0
    · have hy : y ^ 4 = y := by linear_combination y * hp
      exact key _ hγ (by simp) (by rw [pow_four_eq hy]; linear_combination y * hγ)
    · have hxN : x ^ 4 ^ m ≠ 0 := pow_ne_zero _ hx0
      have hw : (x / x ^ 4 ^ m) ^ 3 = 1 := by
        rw [div_pow, ← pow_mul, mul_comm, pow_mul, hx, div_self (pow_ne_zero _ hx0)]
      refine key _ hw (div_mul_cancel₀ _ hxN) ?_
      have : α * β * y ^ 4 ^ m = x / x ^ 4 ^ m * y := by
        field_simp
        linear_combination hxy
      linear_combination (x / x ^ 4 ^ m) ^ 2 * this + y * hw
  · exact fun p hp ↦ mem_fermatUnion hα hp
  · exact fun p hp ↦ mul_comm α β ▸ mem_fermatUnion hβ hp
  · intro p hp
    have := mem_fermatUnion (by linear_combination ((α * β) ^ 3 + 1) * hγ) hp
    rwa [show (α * β) ^ 2 * (α * β) ^ 2 = α * β by linear_combination α * β * hγ] at this

omit [CharP k 2] in
/-- The third cube root of unity differs from the other two. -/
theorem ne_mul_sq (hα : α ^ 3 = 1) (hβ : β ^ 3 = 1) (h : α ≠ β) : α ≠ (α * β) ^ 2 := fun e ↦
  h (by linear_combination -α * hα + β * hβ + (α ^ 2 + β ^ 2) * (α * e + β ^ 2 * hα))

/-- Cubics with different factors are disjoint. -/
theorem disjoint_fermat {α' β' : k} (hα : α ≠ α') (hβ : β ≠ β') :
    Disjoint (fermat m α β) (fermat m α' β') := by
  rw [Set.disjoint_left]
  rintro ⟨x, y⟩ ⟨hx, hy, h⟩ ⟨hx', hy', -⟩
  have key {a a' z : k} (ha : a ≠ a') (hz : z ∈ line m a) (hz' : z ∈ line m a') : z = 0 := by
    rw [mem_line] at hz hz'
    by_contra h0
    exact ha (mul_right_cancel₀ (pow_ne_zero _ h0) (hz.trans hz'.symm))
  obtain rfl : x = 0 := key hα hx hx'
  obtain rfl : y = 0 := key hβ hy hy'
  simp at h

/-- The number of points of a cubic with different factors. -/
theorem ncard_fermat_of_ne [IsAlgClosed k] (hm : m ≠ 0) (hα : α ^ 3 = 1) (hβ : β ^ 3 = 1)
    (h : α ≠ β) : (fermat m α β).ncard = Nat.card (Points m (α * β)) + 1 := by
  have hγ : (α * β) ^ 3 = 1 := by rw [mul_pow, hα, hβ, one_mul]
  obtain ⟨ω, hω⟩ := exists_omega (k := k)
  have h₁ := ncard_fermatUnion hm hγ
  have hf := finite_fermatUnion hm hγ
  have h₂ := ncard_drinfeld_add (α := (α * β) ^ 2) hm (by linear_combination ((α * β) ^ 3 + 1) * hγ)
  rw [show ((α * β) ^ 2) ^ 2 = α * β by linear_combination α * β * hγ, ← ncard_fermat_self hω] at h₂
  rw [fermatUnion_eq hα hβ h] at h₁ hf
  have hf' := hf.subset Set.subset_union_left
  have hα' := ne_mul_sq hα hβ h
  have hβ' := mul_comm β α ▸ ne_mul_sq hβ hα h.symm
  rw [Set.ncard_union_eq (Set.disjoint_union_left.2
      ⟨disjoint_fermat hα' hβ', disjoint_fermat hβ' hα'⟩) hf' (hf.subset Set.subset_union_right),
    Set.ncard_union_eq (disjoint_fermat h h.symm) (hf'.subset Set.subset_union_left)
      (hf'.subset Set.subset_union_right), ncard_fermat_comm (α := β)] at h₁
  lia

/-! ### Exchanged solutions -/

/-- The solutions of `a b (a + b) = 1` with `b` in the line. -/
def drinfeldUnion (m : ℕ) (α : k) : Set (k × k) :=
  {p | p.2 ∈ line m α ∧ p.1 * p.2 * (p.1 + p.2) = 1}

/-- For each `b` there are two solutions `a`. -/
theorem card_drinfeld_fibre [IsAlgClosed k] {b : k} (hb : b ≠ 0) :
    Nat.card {a : k // a * b * (a + b) = 1} = 2 := by
  classical
  obtain ⟨s, hs⟩ := exists_sq_add (b⁻¹ ^ 3)
  have hs' : (s ^ 2 + s) * b ^ 3 = 1 := by
    rw [hs]
    field_simp
  rw [Nat.subtype_card {s * b, (s + 1) * b}, card_pair]
  · simp [add_mul, hb]
  · intro a
    rw [mem_insert, mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · linear_combination hs'
      · linear_combination hs' + (s + 1) * b ^ 3 * CharTwo.two_eq_zero (R := k)
    · intro h
      have : (a / b) ^ 2 + a / b = b⁻¹ ^ 3 := by
        field_simp
        linear_combination h
      refine (eq_or_eq_of_sq_add hs this).imp ?_ ?_ <;> intro h <;> rw [← h, div_mul_cancel₀ _ hb]

/-- The number of solutions of `a b (a + b) = 1` with `b` in the line. -/
theorem ncard_drinfeldUnion [IsAlgClosed k] (hm : m ≠ 0) (hα : α ^ 3 = 1) :
    (drinfeldUnion m α).ncard + 2 = 2 * 4 ^ m := by
  classical
  have := finite_line hm hα
  let _ := Fintype.ofFinite {b : line m α // b ≠ 0}
  have h0 (p : drinfeldUnion m α) : p.1.2 ≠ 0 := fun h ↦ by simpa [h] using p.2.2
  let e : drinfeldUnion m α ≃
      Σ b : {b : line m α // b ≠ 0}, {a : k // a * (b.1 : k) * (a + (b.1 : k)) = 1} :=
    { toFun p := ⟨⟨⟨p.1.2, p.2.1⟩, fun h ↦ h0 p (congrArg Subtype.val h)⟩, p.1.1, p.2.2⟩
      invFun q := ⟨(q.2, q.1.1), q.1.1.2, q.2.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  have h2 (b : {b : line m α // b ≠ 0}) :
      Nat.card {a : k // a * (b.1 : k) * (a + (b.1 : k)) = 1} = 2 :=
    card_drinfeld_fibre fun h ↦ b.2 (Subtype.ext h)
  have (b : {b : line m α // b ≠ 0}) : Finite {a : k // a * (b.1 : k) * (a + (b.1 : k)) = 1} :=
    Nat.finite_of_card_ne_zero (by simp [h2])
  have hc := card_line (by rintro rfl; simp at hα) hm (α := α)
  have h1 := Nat.card_congr (Equiv.sumCompl fun b : line m α ↦ b = 0)
  rw [Nat.card_sum, Nat.card_unique] at h1
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_sigma, sum_congr rfl fun b _ ↦ h2 b,
    sum_const, card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul]
  lia

/-- The second coordinate is in the line, and the power with exponent `4 ^ m` exchanges the two
solutions for the first one. -/
def drinfeldSwap (m : ℕ) (α : k) : Set (k × k) :=
  {p | α * (p.1 ^ 4 ^ m + p.2 ^ 4 ^ m) = p.1 ∧ p.2 ∈ line m α ∧ p.1 * p.2 * (p.1 + p.2) = 1}

theorem drinfeldUnion_eq (hα : α ^ 3 = 1) :
    drinfeldUnion m α = drinfeld m α ∪ drinfeldSwap m α := by
  ext ⟨a, b⟩
  constructor
  · rintro ⟨hb, h⟩
    rw [mem_line] at hb
    simp only at hb h
    have hb0 : b ≠ 0 := by rintro rfl; simp at h
    have : (α * a ^ 4 ^ m - a) * (α * a ^ 4 ^ m + a + b) = 0 := by
      have h₁ := congrArg (· ^ 4 ^ m) h
      simp only [mul_pow, add_pow_four, one_pow] at h₁
      have h₂ : α * a ^ 4 ^ m * b * (α * a ^ 4 ^ m + b) = 1 := by
        calc α * a ^ 4 ^ m * b * (α * a ^ 4 ^ m + b)
            = α * a ^ 4 ^ m * (α * b ^ 4 ^ m) * (α * a ^ 4 ^ m + α * b ^ 4 ^ m) := by rw [hb]
          _ = 1 := by linear_combination α ^ 3 * h₁ + hα
      exact mul_left_cancel₀ hb0 (by linear_combination h₂ - h)
    obtain h' | h' := mul_eq_zero.1 this
    · exact Or.inl ⟨sub_eq_zero.1 h', hb, h⟩
    · refine Or.inr ⟨?_, hb, h⟩
      simp only
      linear_combination h' + hb - a * CharTwo.two_eq_zero (R := k)
  · rintro (⟨-, hb, h⟩ | ⟨-, hb, h⟩) <;> exact ⟨hb, h⟩

theorem disjoint_drinfeldSwap : Disjoint (drinfeld m α) (drinfeldSwap m α) := by
  rw [Set.disjoint_left]
  rintro ⟨a, b⟩ ⟨ha, hb, h⟩ ⟨ha', -, -⟩
  rw [mem_line] at ha hb
  simp only at ha hb ha' h
  obtain rfl : b = 0 := by linear_combination ha' - ha - hb
  simp at h

/-- The number of solutions that are exchanged. -/
theorem ncard_drinfeldSwap [IsAlgClosed k] (hm : m ≠ 0) (hα : α ^ 3 = 1) :
    (drinfeldSwap m α).ncard + Nat.card (Points m (α ^ 2)) = 2 * 4 ^ m := by
  have h := ncard_drinfeldUnion hm hα
  have hf : (drinfeldUnion m α).Finite := Set.finite_of_ncard_ne_zero fun h0 ↦ by
    have := Nat.one_lt_pow hm (show 1 < 4 by norm_num)
    lia
  rw [drinfeldUnion_eq hα] at h hf
  rw [Set.ncard_union_eq disjoint_drinfeldSwap (hf.subset Set.subset_union_left)
    (hf.subset Set.subset_union_right)] at h
  have h₁ := ncard_drinfeld_add hm hα
  lia

/-! ### Rotated solutions -/

/-- The solutions of `a b (a + b) = 1` that the power with exponent `4 ^ m` permutes cyclically with
`a + b`, up to the factor `α`. -/
def drinfeldRotate (m : ℕ) (α : k) : Set (k × k) :=
  {p | α * p.2 ^ 4 ^ m = p.1 ∧ α * (p.1 ^ 4 ^ m + p.2 ^ 4 ^ m) = p.2 ∧ p.1 * p.2 * (p.1 + p.2) = 1}

theorem ncard_drinfeldRotate [IsAlgClosed k] (hm : m ≠ 0) (hα : α ^ 3 = 1) :
    (drinfeldRotate m α).ncard = Nat.card (Points m (α ^ 2)) + 1 := by
  obtain ⟨ω, hω⟩ := exists_omega (k := k)
  have hω3 := omega_cube hω
  have h2 := CharTwo.two_eq_zero (R := k)
  have hα0 : α ≠ 0 := by rintro rfl; simp at hα
  have hω1 : ω ^ 4 ^ m = ω := pow_four_eq (by linear_combination ω * (ω - 1) * hω) m
  have hω2 : (ω ^ 2) ^ 4 ^ m = ω ^ 2 := by rw [← pow_mul, mul_comm, pow_mul, hω1]
  have h₁ := ncard_fermat_of_ne (α := α * ω) (β := α * ω ^ 2) hm
    (by linear_combination ω ^ 3 * hα + hω3) (by linear_combination ω ^ 6 * hα + (ω ^ 3 + 1) * hω3)
    (fun h ↦ by
      have := mul_left_cancel₀ hα0 h
      grind)
  rw [show α * ω * (α * ω ^ 2) = α ^ 2 by linear_combination α ^ 2 * hω3] at h₁
  rw [← h₁]
  symm
  refine Set.ncard_congr (fun p _ ↦ (p.1 + p.2, ω * p.1 + ω ^ 2 * p.2)) ?_ ?_ ?_
  · rintro ⟨x, y⟩ ⟨hx, hy, h⟩
    rw [mem_line] at hx hy
    simp only at hx hy h
    refine ⟨?_, ?_, ?_⟩
    · simp only [add_pow_four, mul_pow, hω1, hω2]
      grind
    · simp only [add_pow_four, mul_pow, hω1, hω2]
      grind
    · simp only
      grind
  · rintro ⟨x, y⟩ ⟨x', y'⟩ - - e
    simp only [Prod.mk.injEq] at e ⊢
    constructor <;> grind
  · rintro ⟨a, b⟩ ⟨ha, hb, h⟩
    simp only at ha hb h
    refine ⟨(ω ^ 2 * a + b, ω * a + b), ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [mem_line]
      simp only [add_pow_four, mul_pow, hω2]
      grind
    · rw [mem_line]
      simp only [add_pow_four, mul_pow, hω1]
      grind
    · simp only
      grind
    · simp only [Prod.mk.injEq]
      constructor <;> grind

end ComplementaryLemmas.DeligneLusztig
