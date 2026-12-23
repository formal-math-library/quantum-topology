/-
Abelian 3-cocycles that are trivial on a subgroup.
-/
import Canon.Lemmas.AbelianCocycle.Gauge
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Abelian 3-cocycles that vanish on a subgroup come from the quotient

Let `(ω, c)` be a normalized abelian 3-cocycle on `X` with trivial self-braidings that vanishes on
a subgroup `H`. A 2-cochain that vanishes on `H × H` changes it into a cocycle that depends only
on the classes modulo `H` (`exists_inflation`). The cochain is found in four stages: the first
two make `ω (h, ·, ·)` vanish, the third makes the braiding with `H` vanish, and the fourth makes
`ω (·, h, ·)` vanish.
-/

namespace groupCohomology

namespace AddAbelianCocycle

variable {X M : Type*} [AddCommGroup X] [AddCommGroup M] {H : AddSubgroup X}
  {ω : X → X → X → M} {c : X → X → M}

/-- A choice of representatives of the cosets of `H`, zero for the class of `H`. -/
structure Section (H : AddSubgroup X) where
  /-- The representative of the coset of an element. -/
  rep : X → X
  /-- An element and its representative differ by an element of `H`. -/
  sub_rep_mem (x : X) : x - rep x ∈ H
  /-- The representative depends only on the coset. -/
  rep_eq {x y : X} : x - y ∈ H → rep x = rep y
  /-- The representative of the coset `H` is zero. -/
  rep_zero : rep 0 = 0

namespace Section

/-- Every subgroup has a section of its cosets. -/
theorem nonempty (H : AddSubgroup X) : Nonempty (Section H) := by
  classical
  refine ⟨⟨fun x => if x ∈ H then 0 else ((x : X ⧸ H)).out, fun x => ?_, fun {x y} hxy => ?_,
    if_pos H.zero_mem⟩⟩
  · by_cases hx : x ∈ H
    · simp [hx]
    · obtain ⟨h, hh⟩ := QuotientAddGroup.mk_out_eq_add H x
      simp [hx, hh]
  · have hiff : x ∈ H ↔ y ∈ H :=
      ⟨fun hx => by simpa using H.sub_mem hx hxy, fun hy => by simpa using H.add_mem hxy hy⟩
    have heq : (x : X ⧸ H) = (y : X ⧸ H) := QuotientAddGroup.eq_iff_sub_mem.2 hxy
    by_cases hx : x ∈ H <;> simp [hx, ← hiff, heq]

variable (S : Section H)

/-- The representative of an element of `H` is zero. -/
theorem rep_mem {h : X} (hh : h ∈ H) : S.rep h = 0 :=
  (S.rep_eq (y := 0) (by simpa using hh)).trans S.rep_zero

/-- Adding an element of `H` on the left keeps the representative. -/
theorem rep_add_left {h : X} (hh : h ∈ H) (x : X) : S.rep (h + x) = S.rep x :=
  S.rep_eq (by simpa using hh)

/-- The representative is its own representative. -/
theorem rep_rep (x : X) : S.rep (S.rep x) = S.rep x :=
  S.rep_eq (by simpa using H.neg_mem (S.sub_rep_mem x))

/-- The part of an element in `H`. -/
def part (x : X) : X :=
  x - S.rep x

/-- The part in `H` lies in `H`. -/
theorem part_mem (x : X) : S.part x ∈ H :=
  S.sub_rep_mem x

/-- An element is the sum of its part in `H` and its representative. -/
theorem part_add_rep (x : X) : S.part x + S.rep x = x :=
  sub_add_cancel x _

/-- An element of `H` is its own part in `H`. -/
theorem part_of_mem {h : X} (hh : h ∈ H) : S.part h = h := by
  simp [part, S.rep_mem hh]

/-- The part in `H` of a sum with an element of `H`. -/
theorem part_add_left {h : X} (hh : h ∈ H) (x : X) : S.part (h + x) = h + S.part x := by
  simp only [part, S.rep_add_left hh]; abel

/-- The part in `H` of a representative is zero. -/
theorem part_rep (x : X) : S.part (S.rep x) = 0 := by
  simp [part, S.rep_rep]

end Section

section Stages

variable (S : Section H)

include S in
/-- First stage: `ω (h, h', x)` vanishes after a coboundary. -/
theorem exists_gauge_mem_mem (h : Eqns ω c) (hn : Normalized ω)
    (hH : ∀ a ∈ H, ∀ b ∈ H, ∀ d ∈ H, ω a b d = 0) :
    ∃ κ : X → X → M, (∀ y, κ 0 y = 0) ∧ (∀ x, κ x 0 = 0) ∧ (∀ a ∈ H, ∀ b ∈ H, κ a b = 0) ∧
      ∀ a ∈ H, ∀ b ∈ H, ∀ x, ω a b x - dAssoc κ a b x = 0 := by
  classical
  let κ : X → X → M := fun a x => if a ∈ H then ω a (S.part x) (S.rep x) else 0
  have hκ : ∀ a ∈ H, ∀ x, κ a x = ω a (S.part x) (S.rep x) := fun a ha x => if_pos ha
  have hl : ∀ y, κ 0 y = 0 := fun y => by simp [κ, hn.fst, H.zero_mem]
  have hr : ∀ x, κ x 0 = 0 := fun x => by simp [κ, Section.part, S.rep_zero, hn.mid]
  have hm : ∀ a ∈ H, ∀ b ∈ H, κ a b = 0 := fun a ha b hb => by
    simp [hκ a ha, S.rep_mem hb, hn.lst]
  refine ⟨κ, hl, hr, hm, fun a ha b hb x => ?_⟩
  have h' := h.sub κ
  have hrep : ∀ d ∈ H, ∀ e ∈ H, ∀ z, ω d e (S.rep z) - dAssoc κ d e (S.rep z) = 0 :=
    fun d hd e he z => by
      simp [dAssoc, hκ d hd, hκ e he, hκ _ (H.add_mem hd he), S.part_rep, hn.mid,
        S.part_add_left he, S.rep_add_left he, S.rep_rep, S.rep_mem he, hn.lst]
  have h3 : ∀ d ∈ H, ∀ e ∈ H, ∀ f ∈ H, ω d e f - dAssoc κ d e f = 0 := fun d hd e he f hf => by
    simp [dAssoc, hH d hd e he f hf, hm e he f hf, hm _ (H.add_mem hd he) f hf,
      hm d hd _ (H.add_mem he hf), hm d hd e he]
  have h₁ := h'.pentagon a b (S.part x) (S.rep x)
  simp only [S.part_add_rep, hrep _ (H.add_mem ha hb) _ (S.part_mem x),
    hrep _ ha _ (H.add_mem hb (S.part_mem x)), hrep _ hb _ (S.part_mem x),
    h3 a ha b hb _ (S.part_mem x), add_zero, zero_add] at h₁
  exact h₁

include S in
/-- Second stage: `ω (h, x, y)` vanishes after a coboundary. -/
theorem exists_gauge_mem_left (h : Eqns ω c) (hn : Normalized ω)
    (hH : ∀ a ∈ H, ∀ b ∈ H, ∀ x, ω a b x = 0) :
    ∃ κ : X → X → M, (∀ y, κ 0 y = 0) ∧ (∀ x, κ x 0 = 0) ∧ (∀ a ∈ H, ∀ y, κ a y = 0) ∧
      ∀ a ∈ H, ∀ x y, ω a x y - dAssoc κ a x y = 0 := by
  let κ : X → X → M := fun x y => -ω (S.part x) (S.rep x) y
  have hm : ∀ a ∈ H, ∀ y, κ a y = 0 := fun a ha y => by simp [κ, S.rep_mem ha, hn.mid]
  refine ⟨κ, fun y => hm 0 H.zero_mem y, fun x => by simp [κ, hn.lst], hm, fun a ha x y => ?_⟩
  have h' := h.sub κ
  have hrep : ∀ d ∈ H, ∀ z w, ω d (S.rep z) w - dAssoc κ d (S.rep z) w = 0 := fun d hd z w => by
    simp [dAssoc, κ, S.part_rep, hn.fst, S.part_add_left hd, S.rep_add_left hd, S.rep_rep,
      S.rep_mem hd, hn.mid]
  have h2 : ∀ d ∈ H, ∀ e ∈ H, ∀ z, ω d e z - dAssoc κ d e z = 0 := fun d hd e he z => by
    simp [dAssoc, hH d hd e he, hm d hd, hm e he, hm _ (H.add_mem hd he)]
  have h₁ := h'.pentagon a (S.part x) (S.rep x) y
  simp only [S.part_add_rep, hrep _ (H.add_mem ha (S.part_mem x)),
    h2 a ha _ (S.part_mem x), hrep _ (S.part_mem x), add_zero, zero_add] at h₁
  exact h₁.symm

include S in
/-- Third stage: the braiding with `H` vanishes after a coboundary that keeps
`ω (h, x, y)` zero. -/
theorem exists_gauge_braid (h : Eqns ω c) (hn : Normalized ω) (hd : DiagZero c)
    (hH : ∀ a ∈ H, ∀ x y, ω a x y = 0) (hc : ∀ a ∈ H, ∀ b ∈ H, c a b = 0) :
    ∃ κ : X → X → M, (∀ y, κ 0 y = 0) ∧ (∀ x, κ x 0 = 0) ∧ (∀ a ∈ H, ∀ y, κ a y = 0) ∧
      (∀ a ∈ H, ∀ x y, ω a x y - dAssoc κ a x y = 0) ∧
      ∀ a ∈ H, ∀ x, c a x - dBraid κ a x = 0 ∧ c x a - dBraid κ x a = 0 := by
  let κ : X → X → M := fun x y => c (S.part y) (S.rep x)
  have hm : ∀ a ∈ H, ∀ y, κ a y = 0 := fun a ha y => by
    simp [κ, S.rep_mem ha, h.braid_zero_right hn]
  refine ⟨κ, fun y => hm 0 H.zero_mem y,
    fun x => by simp [κ, Section.part, S.rep_zero, h.braid_zero_left hn], hm,
    fun a ha x y => ?_, fun a ha x => ?_⟩
  · have hinv : ∀ z, κ (a + x) z = κ x z := fun z => by simp [κ, S.rep_add_left ha]
    simp [dAssoc, hH a ha, hinv, hm a ha]
  · have h₁ := h.hexagon₁ a (S.part x) (S.rep x)
    have h₂ : ω (S.part x) (S.rep x) a = 0 := hH _ (S.part_mem x) _ _
    simp only [S.part_add_rep, hH a ha, h₂, hH _ (S.part_mem x), hc a ha _ (S.part_mem x),
      add_zero, zero_add] at h₁
    have h₃ : c a x - dBraid κ a x = 0 := by
      simp only [dBraid, κ, hm a ha x, S.part_of_mem ha, h₁, sub_zero, sub_self]
    refine ⟨h₃, ?_⟩
    simp only [dBraid] at h₃ ⊢
    linear_combination (norm := abel) h.add_swap hd a x - h₃

/-- Fourth stage: `ω (x, h, rep y)` vanishes after a coboundary that keeps the earlier
stages. -/
theorem exists_gauge_mem_mid (h : Eqns ω c) (hn : Normalized ω)
    (hH : ∀ a ∈ H, ∀ x y, ω a x y = 0) (hc : ∀ a ∈ H, ∀ x, c a x = 0 ∧ c x a = 0) :
    ∃ κ : X → X → M, (∀ y, κ 0 y = 0) ∧ (∀ x, κ x 0 = 0) ∧ (∀ a ∈ H, ∀ y, κ a y = 0) ∧
      (∀ a ∈ H, ∀ x y, ω a x y - dAssoc κ a x y = 0) ∧
      (∀ a ∈ H, ∀ x, c a x - dBraid κ a x = 0 ∧ c x a - dBraid κ x a = 0) ∧
      ∀ x, ∀ a ∈ H, ∀ y, ω x a (S.rep y) - dAssoc κ x a (S.rep y) = 0 := by
  let κ : X → X → M := fun x y => ω (S.rep x) (S.part y) (S.rep y)
  have hm : ∀ a ∈ H, ∀ y, κ a y = 0 := fun a ha y => by simp [κ, S.rep_mem ha, hn.fst]
  have hmr : ∀ a ∈ H, ∀ x, κ x a = 0 := fun a ha x => by simp [κ, S.rep_mem ha, hn.lst]
  refine ⟨κ, fun y => hm 0 H.zero_mem y, fun x => hmr 0 H.zero_mem x, hm,
    fun a ha x y => ?_, fun a ha x => ?_, fun x a ha y => ?_⟩
  · have hinv : ∀ z, κ (a + x) z = κ x z := fun z => by simp [κ, S.rep_add_left ha]
    simp [dAssoc, hH a ha, hinv, hm a ha]
  · simp [dBraid, hm a ha, hmr a ha, hc a ha]
  · have h₁ := h.pentagon (S.part x) (S.rep x) a (S.rep y)
    simp only [S.part_add_rep, hH _ (S.part_mem x), add_zero, zero_add] at h₁
    simp [dAssoc, κ, h₁, S.part_rep, hn.mid, S.part_add_left ha,
      S.rep_add_left ha, S.rep_rep, S.rep_mem ha, hn.lst]

end Stages

/-- A normalized abelian 3-cocycle with vanishing `ω (h, x, y)`, `ω (x, h, rep y)` and
`c (h, x)`, `c (x, h)` for `h` in `H` depends only on the classes modulo `H`. -/
theorem eq_of_sub_mem (S : Section H) (h : Eqns ω c)
    (hH : ∀ a ∈ H, ∀ x y, ω a x y = 0) (hc : ∀ a ∈ H, ∀ x, c a x = 0 ∧ c x a = 0)
    (h4 : ∀ x, ∀ a ∈ H, ∀ y, ω x a (S.rep y) = 0) :
    (∀ x x' y y' z z', x - x' ∈ H → y - y' ∈ H → z - z' ∈ H → ω x y z = ω x' y' z') ∧
      ∀ x x' y y', x - x' ∈ H → y - y' ∈ H → c x y = c x' y' := by
  have hmm : ∀ x, ∀ a ∈ H, ∀ b ∈ H, ω x a b = 0 := fun x a ha b hb => by
    have h₁ := h.hexagon₁ x b a
    simp only [hH b hb, hc _ (H.add_mem hb ha), hc a ha, hc b hb, add_zero, zero_add] at h₁
    have h₂ := h.hexagon₁ x a b
    simp only [hH a ha, hc _ (H.add_mem ha hb), hc a ha, hc b hb, add_zero, zero_add] at h₂
    exact h₂
  have hmid : ∀ x, ∀ a ∈ H, ∀ y, ω x a y = 0 := fun x a ha y => by
    have h₁ := h.pentagon x a (S.part y) (S.rep y)
    simp only [S.part_add_rep, h4 _ _ (S.part_mem y), h4 _ _ (H.add_mem ha (S.part_mem y)),
      hmm _ a ha _ (S.part_mem y), add_zero, zero_add] at h₁
    exact h₁
  have hlst : ∀ x y, ∀ a ∈ H, ω x y a = 0 := fun x y a ha => by
    have h₁ := h.hexagon₁ a x y
    simp only [hH a ha, hc a ha, hmid x a ha, add_zero] at h₁
    exact h₁
  have i₁ : ∀ a ∈ H, ∀ x y z, ω (x + a) y z = ω x y z := fun a ha x y z => by
    have h₁ := h.pentagon a x y z
    simp only [hH a ha, add_zero, zero_add] at h₁
    rw [add_comm x a, h₁]
  have i₂ : ∀ a ∈ H, ∀ x y z, ω x (y + a) z = ω x y z := fun a ha x y z => by
    have h₁ := h.pentagon x a y z
    simp only [hmid x a ha, hH a ha, i₁ a ha, add_zero, zero_add] at h₁
    rw [add_comm y a, ← h₁]
  have i₃ : ∀ a ∈ H, ∀ x y z, ω x y (z + a) = ω x y z := fun a ha x y z => by
    have h₁ := h.pentagon x y z a
    simpa only [hlst _ _ a ha, add_zero, zero_add] using h₁
  have j₁ : ∀ a ∈ H, ∀ x z, c (x + a) z = c x z := fun a ha x z => by
    have h₁ := h.hexagon₂ x a z
    simpa only [hlst _ _ a ha, hmid _ a ha, hc a ha, add_zero, zero_add, neg_zero] using h₁
  have j₂ : ∀ a ∈ H, ∀ x y, c x (y + a) = c x y := fun a ha x y => by
    have h₁ := h.hexagon₁ x y a
    simpa only [hlst _ _ a ha, hmid _ a ha, hc a ha, add_zero, zero_add] using h₁
  refine ⟨fun x x' y y' z z' hx hy hz => ?_, fun x x' y y' hx hy => ?_⟩
  · have e₁ := i₁ _ hx x' y z
    have e₂ := i₂ _ hy x' y' z
    have e₃ := i₃ _ hz x' y' z'
    simp only [add_sub_cancel] at e₁ e₂ e₃
    rw [e₁, e₂, e₃]
  · have e₁ := j₁ _ hx x' y
    have e₂ := j₂ _ hy x' y'
    simp only [add_sub_cancel] at e₁ e₂
    rw [e₁, e₂]

/-- A normalized abelian 3-cocycle with trivial self-braidings that vanishes on `H` becomes,
after the change by the coboundary of a 2-cochain that vanishes on `H × H`, a cocycle that
depends only on the classes modulo `H`. -/
theorem exists_inflation (h : Eqns ω c) (hn : Normalized ω) (hd : DiagZero c)
    (hω : ∀ a ∈ H, ∀ b ∈ H, ∀ d ∈ H, ω a b d = 0) (hc : ∀ a ∈ H, ∀ b ∈ H, c a b = 0) :
    ∃ κ : X → X → M, (∀ y, κ 0 y = 0) ∧ (∀ x, κ x 0 = 0) ∧ (∀ a ∈ H, ∀ b ∈ H, κ a b = 0) ∧
      (∀ x x' y y' z z', x - x' ∈ H → y - y' ∈ H → z - z' ∈ H →
        ω x y z - dAssoc κ x y z = ω x' y' z' - dAssoc κ x' y' z') ∧
      ∀ x x' y y', x - x' ∈ H → y - y' ∈ H →
        c x y - dBraid κ x y = c x' y' - dBraid κ x' y' := by
  obtain ⟨S⟩ := Section.nonempty H
  obtain ⟨κ₁, l₁, r₁, m₁, p₁⟩ := exists_gauge_mem_mem S h hn hω
  have e₁ := h.sub κ₁
  have n₁ := hn.sub l₁ r₁
  obtain ⟨κ₂, l₂, r₂, m₂, p₂⟩ := exists_gauge_mem_left S e₁ n₁ p₁
  have e₂ := e₁.sub κ₂
  have n₂ := n₁.sub l₂ r₂
  have d₂ := (hd.sub κ₁).sub κ₂
  have c₂ : ∀ a ∈ H, ∀ b ∈ H, c a b - dBraid κ₁ a b - dBraid κ₂ a b = 0 := fun a ha b hb => by
    simp [dBraid, hc a ha b hb, m₁ a ha b hb, m₁ b hb a ha, m₂ a ha b, m₂ b hb a]
  obtain ⟨κ₃, l₃, r₃, m₃, p₃, q₃⟩ := exists_gauge_braid S e₂ n₂ d₂ p₂ c₂
  have e₃ := e₂.sub κ₃
  have n₃ := n₂.sub l₃ r₃
  obtain ⟨κ₄, l₄, r₄, m₄, p₄, q₄, s₄⟩ := exists_gauge_mem_mid S e₃ n₃ p₃ q₃
  have e₄ := e₃.sub κ₄
  obtain ⟨hw, hb⟩ := eq_of_sub_mem S e₄ p₄ q₄ s₄
  refine ⟨κ₁ + κ₂ + κ₃ + κ₄, fun y => by simp [l₁, l₂, l₃, l₄],
    fun x => by simp [r₁, r₂, r₃, r₄],
    fun a ha b hb => by simp [m₁ a ha b hb, m₂ a ha b, m₃ a ha b, m₄ a ha b],
    fun x x' y y' z z' hx hy hz => ?_, fun x x' y y' hx hy => ?_⟩
  · simpa only [dAssoc_add, sub_add_eq_sub_sub] using hw x x' y y' z z' hx hy hz
  · simpa only [dBraid_add, sub_add_eq_sub_sub] using hb x x' y y' hx hy

end AddAbelianCocycle

end groupCohomology
