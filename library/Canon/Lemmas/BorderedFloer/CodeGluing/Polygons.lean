/-
The empty polygons of a glued code.
-/
import Canon.Lemmas.BorderedFloer.CodeGluing.Connect
import Canon.Lemmas.BorderedFloer.CodeGluing.Split

/-!
# Polygons of the glued code

An empty bigon or square of the glued code between joined generators is a counted polygon of one
piece without corners at the extra point, the generator of the other piece staying, or two counted
polygons with opposite corners there.  No topology enters: parities of Euler counts and the loops
in the boundary exclude everything else.

## Main definitions

* `BorderedFloer.CodeGluing.joinGenerator`: the union of generators of the pieces.

## Main statements

* `BorderedFloer.CodeGluing.IsGluedCode.isEmptyPolygon_iff`: the classification.
-/

namespace BorderedFloer.CodeGluing

open Finset Function HeegaardFloer FloerAnalysis.CodeDarts

variable {m₁ m₂ n g₁ g₂ G : ℕ} {p₁ : Fin m₁} {edge₁ : Fin m₁ × ZMod 4 → Fin m₁ × ZMod 4}
  {low₁ : Fin m₁ → Fin g₁ ⊕ Fin 2} {up₁ : Fin m₁ → Fin (g₁ + 1)}
  {P₁ : Finset (Fin m₁ × ZMod 4)} {p₂ : Fin m₂} {edge₂ : Fin m₂ × ZMod 4 → Fin m₂ × ZMod 4}
  {low₂ : Fin m₂ → Fin g₂ ⊕ Fin 2} {up₂ : Fin m₂ → Fin (g₂ + 1)}
  {P₂ : Finset (Fin m₂ × ZMod 4)} {S : Finset (Fin n × ZMod 4)}
  {S₁ : Finset (Fin m₁ × ZMod 4)}
  {e : {p // p ≠ p₁} ⊕ {q // q ≠ p₂} ≃ Fin n}
  {a : (Fin g₁ ⊕ Fin g₂) ⊕ Fin 2 ≃ Fin G} {b : Fin (g₁ + 1) ⊕ Fin (g₂ + 1) ≃ Fin G}
  {edge : Fin n × ZMod 4 → Fin n × ZMod 4} {circ : Fin n × Bool → Fin G}
  {P : Finset (Fin n × ZMod 4)} {x₁ y₁ : Finset (Fin m₁)} {x₂ y₂ : Finset (Fin m₂)}

/-- The union of generators of the two pieces, as crossings of the glued code. -/
def joinGenerator (e : {p // p ≠ p₁} ⊕ {q // q ≠ p₂} ≃ Fin n) (x₁ : Finset (Fin m₁))
    (x₂ : Finset (Fin m₂)) : Finset (Fin n) :=
  Finset.univ.filter fun r =>
    Sum.elim (fun p => decide (p.1 ∈ x₁)) (fun q => decide (q.1 ∈ x₂)) (e.symm r) = true

/-- The crossings of the first piece in a joined generator. -/
theorem mem_joinGenerator_left (p : {p // p ≠ p₁}) :
    e (Sum.inl p) ∈ joinGenerator e x₁ x₂ ↔ p.1 ∈ x₁ := by
  simp [joinGenerator]

/-- The crossings of the second piece in a joined generator. -/
theorem mem_joinGenerator_right (q : {q // q ≠ p₂}) :
    e (Sum.inr q) ∈ joinGenerator e x₁ x₂ ↔ q.1 ∈ x₂ := by
  simp [joinGenerator]

/-- Exchanging the pieces keeps the joined generator. -/
theorem joinGenerator_comm :
    joinGenerator ((Equiv.sumComm _ _).trans e) x₂ x₁ = joinGenerator e x₁ x₂ := by
  ext r
  obtain ⟨p | q, rfl⟩ := e.surjective r <;> simp [joinGenerator]

/-- The local conditions on a counted polygon away from the extra point. -/
structure IsLocal (p₀ : Fin m₁) (S : Finset (Fin m₁ × ZMod 4)) (x y : Finset (Fin m₁)) :
    Prop where
  /-- The boundary along the α-curves runs from `x` to `y`. -/
  domain : ∀ p, p ≠ p₀ → jump S (p, 0) + jump S (p, 2) =
    (if p ∈ x then 1 else 0) - (if p ∈ y then 1 else 0)
  /-- No crossing has three corners. -/
  three : ∀ p, p ≠ p₀ → cornerCount S p ≠ 3
  /-- No point of the generators is inside. -/
  empty : ∀ p, p ∈ x ∪ y → cornerCount S p ≠ 4
  /-- No crossing has two opposite corners only. -/
  opposite : ∀ p j, p ≠ p₀ → (p, j) ∈ S → (p, j + 2) ∈ S → (p, j + 1) ∈ S ∨ (p, j + 3) ∈ S

/-- The two forms of the condition on a domain. -/
theorem jump_form (S : Finset (Fin m₁ × ZMod 4)) (p : Fin m₁) (x y : Finset (Fin m₁)) :
    ((if (p, 1) ∈ S then 1 else 0) + (if (p, 3) ∈ S then 1 else 0) -
        (if (p, 0) ∈ S then 1 else 0) - (if (p, 2) ∈ S then (1 : ℤ) else 0) =
      (if p ∈ y then 1 else 0) - (if p ∈ x then 1 else 0)) ↔
    jump S (p, 0) + jump S (p, 2) = (if p ∈ x then 1 else 0) - (if p ∈ y then 1 else 0) := by
  have e0 : (0 : ZMod 4) - 1 = 3 := by decide
  have e2 : (2 : ZMod 4) - 1 = 1 := by decide
  simp only [jump, e0, e2]
  constructor <;> intro h <;> linarith

/-- A counted polygon by its local conditions, its Euler count and its turns. -/
theorem isCountedPolygon_iff (h₁ : IsLoopCode p₁ edge₁ low₁ P₁)
    (hS₁ : IsFaceUnion edge₁ P₁ S₁) :
    IsCountedPolygon p₁ edge₁ S₁ x₁ y₁ ↔ IsLocal p₁ S₁ x₁ y₁ ∧ IsEmbeddedDisc edge₁ S₁ ∧
      if pointLabels p₁ S₁ = ∅ then (turns p₁ S₁).card = 2 ∨ (turns p₁ S₁).card = 4
      else (turns p₁ S₁).card = 2 := by
  have hzero : cornerCount S₁ p₁ = 0 ↔ pointLabels p₁ S₁ = ∅ := Finset.card_eq_zero
  have hturn : cornerCount S₁ p₁ = 0 →
      (Finset.univ.filter fun p => cornerCount S₁ p = 1) = turns p₁ S₁ := fun h0 =>
    Finset.filter_congr fun p _ => ⟨fun h => ⟨fun e => by subst e; omega, h⟩, fun h => h.2⟩
  simp only [IsCountedPolygon, jump_form]
  constructor
  · rintro ⟨hd, h3, hx, hdisc, -, ht⟩
    refine ⟨⟨hd, h3, hx, fun p j _ => hdisc.2.1 p j⟩, hdisc, ?_⟩
    by_cases h0 : cornerCount S₁ p₁ = 0
    · rw [if_pos (hzero.1 h0)]
      rwa [if_pos h0, hturn h0] at ht
    · rw [if_neg (mt hzero.2 h0)]
      rwa [if_neg h0] at ht
  · rintro ⟨⟨hd, h3, hx, -⟩, hdisc, ht⟩
    refine ⟨hd, h3, hx, hdisc, fun h => hS₁.2 _ h h₁.base_mem, ?_⟩
    by_cases h0 : cornerCount S₁ p₁ = 0
    · rw [if_pos h0, hturn h0]
      rwa [if_pos (hzero.1 h0)] at ht
    · rw [if_neg h0]
      rwa [if_neg (mt hzero.2 h0)] at ht

/-- The corners at the extra point of a domain between generators form one run. -/
theorem labels_run (h₁ : IsLoopCode p₁ edge₁ low₁ P₁) (hS₁ : IsFaceUnion edge₁ P₁ S₁)
    (hloc : IsLocal p₁ S₁ x₁ y₁) (hx : IsBorderedGenerator p₁ low₁ up₁ x₁)
    (hy : IsBorderedGenerator p₁ low₁ up₁ y₁) (h1 : (p₁, 1) ∈ S₁) (h3 : (p₁, 3) ∈ S₁) :
    (p₁, 2) ∈ S₁ := by
  by_contra h2
  have := idem_change h₁ hS₁ hx hy hloc.domain
  rw [if_pos h1, if_pos h3, if_neg h2] at this
  split_ifs at this <;> omega

/-- No crossing of a domain between generators has two opposite corners only. -/
theorem no_opposite (h₁ : IsLoopCode p₁ edge₁ low₁ P₁) (hS₁ : IsFaceUnion edge₁ P₁ S₁)
    (hloc : IsLocal p₁ S₁ x₁ y₁) (hx : IsBorderedGenerator p₁ low₁ up₁ x₁)
    (hy : IsBorderedGenerator p₁ low₁ up₁ y₁) (p : Fin m₁) (j : ZMod 4) (hj : (p, j) ∈ S₁)
    (hj2 : (p, j + 2) ∈ S₁) : (p, j + 1) ∈ S₁ ∨ (p, j + 3) ∈ S₁ := by
  by_cases hp : p = p₁
  · subst hp
    have h0 : (p, (0 : ZMod 4)) ∉ S₁ := fun h => hS₁.2 _ h h₁.base_mem
    have key : ∀ i : ZMod 4, i = 0 ∨ i + 2 = 0 ∨ i = 1 ∧ i + 2 = 3 ∧ i + 1 = 2 ∨
        i = 3 ∧ i + 2 = 1 ∧ i + 3 = 2 := by decide
    rcases key j with h | h | ⟨a, b, c⟩ | ⟨a, b, c⟩
    · exact absurd (h ▸ hj) h0
    · exact absurd (h ▸ hj2) h0
    · exact Or.inl (c ▸ labels_run h₁ hS₁ hloc hx hy (a ▸ hj) (b ▸ hj2))
    · exact Or.inr (c ▸ labels_run h₁ hS₁ hloc hx hy (b ▸ hj2) (a ▸ hj))
  · exact hloc.opposite p j hp hj hj2

/-- The Euler count of a domain between generators with corners at the extra point. -/
theorem euler_half (h₁ : IsLoopCode p₁ edge₁ low₁ P₁) (hS₁ : IsFaceUnion edge₁ P₁ S₁)
    (hloc : IsLocal p₁ S₁ x₁ y₁) (hx : IsBorderedGenerator p₁ low₁ up₁ x₁)
    (hy : IsBorderedGenerator p₁ low₁ up₁ y₁) :
    4 * (S₁.image Prod.fst).card + 4 * (S₁.image (faceOf edge₁)).card =
      2 * (ends S₁).card + (turns p₁ S₁).card + (bigonCorners edge₁ S₁).card +
        if pointLabels p₁ S₁ = ∅ then 0 else 2 := by
  have key : ∀ T : Finset (ZMod 4), 0 ∉ T → (1 ∈ T → (3 : ZMod 4) ∈ T → 2 ∈ T) →
      (if T.card = 1 then 1 else 0) + T.card = excess T + if T = ∅ then 0 else 2 := by decide
  have hk := key (pointLabels p₁ S₁)
    (fun h => hS₁.2 _ (Finset.mem_filter.1 h).2 h₁.base_mem)
    (fun a c => Finset.mem_filter.2 ⟨Finset.mem_univ _, labels_run h₁ hS₁ hloc hx hy
      (Finset.mem_filter.1 a).2 (Finset.mem_filter.1 c).2⟩)
  have he := euler_bordered h₁ hS₁ hloc.three hloc.opposite
  omega

/-- Two generators with the same points have no turning in between. -/
theorem eq_of_turns_eq_empty (hloc : IsLocal p₁ S₁ x₁ y₁) (ht : turns p₁ S₁ = ∅)
    (hx : p₁ ∉ x₁) (hy : p₁ ∉ y₁) : x₁ = y₁ := by
  have key : ∀ T : Finset (ZMod 4), T.card ≠ 1 → T.card ≠ 3 →
      (∀ j ∈ T, j + 2 ∈ T → j + 1 ∈ T ∨ j + 3 ∈ T) →
      ((if 0 ∈ T then 1 else 0) - (if (3 : ZMod 4) ∈ T then 1 else 0) +
        ((if (2 : ZMod 4) ∈ T then 1 else 0) - if 1 ∈ T then 1 else 0) : ℤ) = 0 := by decide
  ext p
  by_cases hp : p = p₁
  · subst hp
    exact iff_of_false hx hy
  have h1 : cornerCount S₁ p ≠ 1 := fun h =>
    Finset.notMem_empty p (ht ▸ Finset.mem_filter.2 ⟨Finset.mem_univ p, hp, h⟩)
  have h0 := key (Finset.univ.filter fun j => (p, j) ∈ S₁) h1 (hloc.three p hp)
    fun j u v => by simpa using hloc.opposite p j hp (by simpa using u) (by simpa using v)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h0
  have hd := hloc.domain p hp
  have e0 : (0 : ZMod 4) - 1 = 3 := by decide
  have e2 : (2 : ZMod 4) - 1 = 1 := by decide
  simp only [jump, e0, e2] at hd
  have hxy : (if p ∈ x₁ then 1 else 0 : ℤ) - (if p ∈ y₁ then 1 else 0) = 0 := by linarith
  by_cases u : p ∈ x₁ <;> by_cases v : p ∈ y₁ <;> simp [u, v] at hxy ⊢

/-- **With corners at the extra point, a domain whose turns and bigon corners are two is a
disc that turns twice**, as soon as it is linked. -/
theorem turns_eq_two (h₁ : IsLoopCode p₁ edge₁ low₁ P₁) (hS₁ : IsFaceUnion edge₁ P₁ S₁)
    (hloc : IsLocal p₁ S₁ x₁ y₁) (hx : IsBorderedGenerator p₁ low₁ up₁ x₁)
    (hy : IsBorderedGenerator p₁ low₁ up₁ y₁) (hlink : IsLinked edge₁ S₁)
    (hne : pointLabels p₁ S₁ ≠ ∅)
    (htb : (turns p₁ S₁).card + (bigonCorners edge₁ S₁).card = 2) :
    (turns p₁ S₁).card = 2 ∧ IsEmbeddedDisc edge₁ S₁ := by
  have he := euler_half h₁ hS₁ hloc hx hy
  rw [if_neg hne, ends] at he
  have hdisc : IsEmbeddedDisc edge₁ S₁ := by
    refine (isEmbeddedDisc_iff h₁.edge_edge hS₁.1).2
      ⟨by omega, no_opposite h₁ hS₁ hloc hx hy, ?_, hlink⟩
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.2 hne
    exact ⟨_, (Finset.mem_filter.1 hj).2⟩
  obtain ⟨r, hr⟩ := even_card_bigonCorners h₁ hS₁
  refine ⟨?_, hdisc⟩
  by_contra hne2
  have ht : turns p₁ S₁ = ∅ := Finset.card_eq_zero.1 (by omega)
  have hchange := idem_change h₁ hS₁ hx hy hloc.domain
  rw [eq_of_turns_eq_empty hloc ht hx.1 hy.1, sub_self] at hchange
  have key : ∀ T : Finset (ZMod 4), 0 ∉ T → T ≠ ∅ →
      (0 : ℤ) = (if (2 : ZMod 4) ∈ T then 1 else 0) - (if 1 ∈ T then 1 else 0) -
        (if (3 : ZMod 4) ∈ T then 1 else 0) → T = {1, 2} ∨ T = {2, 3} := by decide
  rcases key _ (fun h => hS₁.2 _ (Finset.mem_filter.1 h).2 h₁.base_mem) hne
    (by simpa [pointLabels] using hchange) with hT | hT
  · exact false_of_loop_disc h₁ hS₁ hdisc ht hloc.three (j := 1) hT
  · exact false_of_loop_disc h₁ hS₁ hdisc ht hloc.three (j := 2) hT

/-- The empty set has no turns. -/
theorem turns_empty (p₀ : Fin m₁) : turns p₀ (∅ : Finset (Fin m₁ × ZMod 4)) = ∅ :=
  Finset.filter_eq_empty_iff.2 fun p _ h => by simp [cornerCount] at h

/-- The empty set has no bigon corners. -/
theorem bigonCorners_empty (edge₀ : Fin m₁ × ZMod 4 → Fin m₁ × ZMod 4) :
    bigonCorners edge₀ ∅ = ∅ :=
  Finset.filter_empty _

/-- With corners at the extra point, turns and bigon corners are two modulo four. -/
theorem turns_add_mod (h₁ : IsLoopCode p₁ edge₁ low₁ P₁) (hS₁ : IsFaceUnion edge₁ P₁ S₁)
    (hloc : IsLocal p₁ S₁ x₁ y₁) (hx : IsBorderedGenerator p₁ low₁ up₁ x₁)
    (hy : IsBorderedGenerator p₁ low₁ up₁ y₁) (hne : pointLabels p₁ S₁ ≠ ∅) :
    ((turns p₁ S₁).card + (bigonCorners edge₁ S₁).card) % 4 = 2 := by
  have he := euler_half h₁ hS₁ hloc hx hy
  rw [if_neg hne] at he
  obtain ⟨r, hr⟩ := even_card_ends h₁ hS₁
  omega

namespace IsGluedCode

variable (H : IsGluedCode p₁ edge₁ low₁ up₁ P₁ p₂ edge₂ low₂ up₂ P₂ e a b edge circ P)
  (h₁ : IsLoopCode p₁ edge₁ low₁ P₁) (h₂ : IsLoopCode p₂ edge₂ low₂ P₂)
  (hS : IsFaceUnion edge P S)
  (hx₁ : IsBorderedGenerator p₁ low₁ up₁ x₁) (hy₁ : IsBorderedGenerator p₁ low₁ up₁ y₁)
  (hx₂ : IsBorderedGenerator p₂ low₂ up₂ x₂) (hy₂ : IsBorderedGenerator p₂ low₂ up₂ y₂)

omit H in
/-- The local conditions at the crossings of the first piece. -/
theorem isLocal_left (hx : p₁ ∉ x₁) (hy : p₁ ∉ y₁)
    (hd : IsDomain edge P (fun d => if d ∈ S then 1 else 0) (joinGenerator e x₁ x₂)
      (joinGenerator e y₁ y₂))
    (h3 : ∀ r, cornerCount S r ≠ 3)
    (h4 : ∀ r, r ∈ joinGenerator e x₁ x₂ ∪ joinGenerator e y₁ y₂ → cornerCount S r ≠ 4)
    (hopp : ∀ r j, (r, j) ∈ S → (r, j + 2) ∈ S → (r, j + 1) ∈ S ∨ (r, j + 3) ∈ S) :
    IsLocal p₁ (leftHalf edge₁ e S) x₁ y₁ where
  domain p hp := by
    rw [← jump_form]
    simpa only [mem_leftHalf ⟨p, hp⟩, mem_joinGenerator_left ⟨p, hp⟩] using
      hd.2.2 (e (Sum.inl ⟨p, hp⟩))
  three p hp := by
    rw [← cornerCount_left (p := ⟨p, hp⟩)]
    exact h3 _
  empty p hp := by
    have hne : p ≠ p₁ := fun h => by
      subst h
      exact (Finset.mem_union.1 hp).elim hx hy
    rw [← cornerCount_left (p := ⟨p, hne⟩)]
    exact h4 _ (by simpa [mem_joinGenerator_left] using hp)
  opposite p j hp hj hj2 := by
    simp only [mem_leftHalf ⟨p, hp⟩] at hj hj2 ⊢
    exact hopp _ j hj hj2

include H h₁ h₂ hS in
/-- Without labels, a linked union of faces lies in one piece. -/
theorem one_side (hlink : IsLinked edge S) (hJ : pointLabels p₁ (leftHalf edge₁ e S) = ∅) :
    rightHalf edge₂ e S = ∅ ∨ leftHalf edge₁ e S = ∅ := by
  have hno : ∀ j, (p₁, j) ∉ leftHalf edge₁ e S := fun j h =>
    Finset.notMem_empty j (hJ ▸ Finset.mem_filter.2 ⟨Finset.mem_univ j, h⟩)
  have hno' : ∀ j, (p₂, j) ∉ rightHalf edge₂ e S := fun j h =>
    hno _ ((H.mem_rightHalf_iff h₁ h₂ hS j).1 h)
  by_contra hc
  obtain ⟨hR, hL⟩ := not_or.1 hc
  obtain ⟨⟨q, i⟩, hq⟩ := Finset.nonempty_iff_ne_empty.2 hR
  obtain ⟨⟨p, k⟩, hp⟩ := Finset.nonempty_iff_ne_empty.2 hL
  have hpne : p ≠ p₁ := fun h => hno k (h ▸ hp)
  have hqne : q ≠ p₂ := fun h => hno' i (h ▸ hq)
  let Q : Fin n × ZMod 4 → Prop := fun r => Sum.isLeft (e.symm r.1) = true
  have hQ : ∀ x ∈ S, ∀ y ∈ S, IsStep edge x y → Q x → Q y := by
    rintro ⟨r, k⟩ hx y hy hxy hQx
    obtain ⟨p | q, rfl⟩ := e.surjective r
    · rcases hxy with h | h | h
      · rwa [show e (Sum.inl p) = y.1 from congrArg Prod.fst h] at hQx
      · rwa [show e (Sum.inl p) = y.1 from congrArg Prod.fst h] at hQx
      · rcases H.faceNext_left_cases h₁ h₂ hS p k hx with
          ⟨p', l, -, h'⟩ | ⟨j, -, -, -, hj, -⟩
        · rw [← h, h']
          simp [Q]
        · exact absurd hj (hno j)
    · simp [Q] at hQx
  have := hlink Q hQ (e (Sum.inl ⟨p, hpne⟩), k) ((mem_leftHalf ⟨p, hpne⟩ k).1 hp) (by simp [Q])
    (e (Sum.inr ⟨q, hqne⟩), i) ((mem_rightHalf ⟨q, hqne⟩ i).1 hq)
  simp [Q] at this

include H h₁ h₂ hS hx₁ hy₁ hx₂ hy₂ in
/-- An empty bigon or square in the first piece is a counted polygon there. -/
theorem counted_of_polygon_left {r : ℕ} (hr : r = 1 ∨ r = 2)
    (h : IsEmptyPolygon edge P r S (joinGenerator e x₁ x₂) (joinGenerator e y₁ y₂))
    (hR : rightHalf edge₂ e S = ∅) :
    IsCountedPolygon p₁ edge₁ (leftHalf edge₁ e S) x₁ y₁ ∧ x₂ = y₂ := by
  obtain ⟨hd, hT, h3, h4, hdisc⟩ := h
  have hL := H.isFaceUnion_leftHalf h₁ h₂ hS
  obtain ⟨hχ, hopp, hne, hlink⟩ := (isEmbeddedDisc_iff H.edge_edge hS.1).1 hdisc
  have hloc := isLocal_left (edge₁ := edge₁) hx₁.1 hy₁.1 hd h3 h4 hopp
  have hJ : pointLabels p₁ (leftHalf edge₁ e S) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun j _ hj => Finset.notMem_empty (p₂, -j)
      (hR ▸ (H.mem_rightHalf_iff h₁ h₂ hS _).2 (by rwa [neg_neg]))
  have hrun : (p₁, 1) ∈ leftHalf edge₁ e S → (p₁, 3) ∈ leftHalf edge₁ e S →
      (p₁, 2) ∈ leftHalf edge₁ e S := labels_run h₁ hL hloc hx₁ hy₁
  have heL := euler_half h₁ hL hloc hx₁ hy₁
  have heS := H.euler_glued h₁ h₂ hS h3 hopp
  rw [card_turns_eq (edge₁ := edge₁) (edge₂ := edge₂) (e := e)] at hT
  rw [if_pos hJ, ends] at heL
  simp only [hR, turns_empty, bigonCorners_empty, Finset.card_empty, add_zero] at heS
  rw [ends] at heS
  rw [hR, turns_empty, Finset.card_empty, add_zero] at hT
  have hnonempty : (leftHalf edge₁ e S).Nonempty := by
    obtain ⟨⟨s, k⟩, hs⟩ := hne
    obtain ⟨p | q, rfl⟩ := e.surjective s
    · exact ⟨_, (mem_leftHalf p k).2 hs⟩
    · exact absurd (hR ▸ (mem_rightHalf q k).2 hs) (Finset.notMem_empty _)
  refine ⟨(isCountedPolygon_iff h₁ hL).2 ⟨hloc, (isEmbeddedDisc_iff h₁.edge_edge hL.1).2
    ⟨?_, no_opposite h₁ hL hloc hx₁ hy₁, hnonempty,
      H.isLinked_leftHalf h₁ h₂ hS hlink hrun⟩, ?_⟩, ?_⟩
  · omega
  · rw [if_pos hJ]
    omega
  · have hloc₂ := isLocal_left (e := (Equiv.sumComm _ _).trans e) (edge₁ := edge₂) (x₁ := x₂)
      (y₁ := y₂) (x₂ := x₁) (y₂ := y₁) hx₂.1 hy₂.1 (by rwa [joinGenerator_comm, joinGenerator_comm])
      h3 (by rwa [joinGenerator_comm, joinGenerator_comm]) hopp
    rw [show leftHalf edge₂ ((Equiv.sumComm _ _).trans e) S = ∅ from hR] at hloc₂
    exact eq_of_turns_eq_empty hloc₂ (turns_empty p₂) hx₂.1 hy₂.1

include H h₁ h₂ hS hx₁ hy₁ in
/-- A counted polygon of the first piece is an empty bigon or square of the glued code. -/
theorem polygon_of_counted_left (h : IsCountedPolygon p₁ edge₁ (leftHalf edge₁ e S) x₁ y₁)
    (hR : rightHalf edge₂ e S = ∅) (hxy : x₂ = y₂) :
    IsEmptyPolygon edge P 1 S (joinGenerator e x₁ x₂) (joinGenerator e y₁ y₂) ∨
      IsEmptyPolygon edge P 2 S (joinGenerator e x₁ x₂) (joinGenerator e y₁ y₂) := by
  subst hxy
  have hL := H.isFaceUnion_leftHalf h₁ h₂ hS
  obtain ⟨hloc, hdisc, ht⟩ := (isCountedPolygon_iff h₁ hL).1 h
  have hno : ∀ q i, (e (Sum.inr q), i) ∉ S := fun q i hq =>
    Finset.notMem_empty _ (hR ▸ (mem_rightHalf q i).2 hq)
  have hJ : pointLabels p₁ (leftHalf edge₁ e S) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun j _ hj => Finset.notMem_empty (p₂, -j)
      (hR ▸ (H.mem_rightHalf_iff h₁ h₂ hS _).2 (by rwa [neg_neg]))
  rw [if_pos hJ] at ht
  obtain ⟨hχ, -, hne, hlinkL⟩ := (isEmbeddedDisc_iff h₁.edge_edge hL.1).1 hdisc
  have h3 : ∀ r, cornerCount S r ≠ 3 := fun r => by
    obtain ⟨p | q, rfl⟩ := e.surjective r
    · rw [cornerCount_left (edge₁ := edge₁)]
      exact hloc.three p.1 p.2
    · simp [cornerCount, hno q]
  have h4 : ∀ r, r ∈ joinGenerator e x₁ x₂ ∪ joinGenerator e y₁ x₂ → cornerCount S r ≠ 4 :=
    fun r hr => by
      obtain ⟨p | q, rfl⟩ := e.surjective r
      · rw [cornerCount_left (edge₁ := edge₁)]
        exact hloc.empty p.1 (by simpa [mem_joinGenerator_left] using hr)
      · simp [cornerCount, hno q]
  have hopp : ∀ r j, (r, j) ∈ S → (r, j + 2) ∈ S → (r, j + 1) ∈ S ∨ (r, j + 3) ∈ S :=
    fun r j hj hj2 => by
      obtain ⟨p | q, rfl⟩ := e.surjective r
      · simp only [← mem_leftHalf (edge₁ := edge₁)] at hj hj2 ⊢
        exact hloc.opposite p.1 j p.2 hj hj2
      · exact absurd hj (hno q j)
  have hdom : IsDomain edge P (fun d => if d ∈ S then 1 else 0) (joinGenerator e x₁ x₂)
      (joinGenerator e y₁ x₂) := by
    refine ⟨fun d => if_congr (hS.1 d) rfl rfl, fun d hd => if_neg fun h => hS.2 d h hd,
      fun r => ?_⟩
    obtain ⟨p | q, rfl⟩ := e.surjective r
    · simpa only [mem_leftHalf, mem_joinGenerator_left] using
        (jump_form (leftHalf edge₁ e S) p.1 x₁ y₁).2 (hloc.domain p.1 p.2)
    · simp [hno q, mem_joinGenerator_right]
  have heL := euler_half h₁ hL hloc hx₁ hy₁
  have heS := H.euler_glued h₁ h₂ hS h3 hopp
  have hT := card_turns_eq (edge₁ := edge₁) (edge₂ := edge₂) (e := e) (S := S)
  rw [if_pos hJ, ends] at heL
  simp only [hR, turns_empty, bigonCorners_empty, Finset.card_empty, add_zero] at heS
  rw [ends] at heS
  rw [hR, turns_empty, Finset.card_empty, add_zero] at hT
  have hdiscS : IsEmbeddedDisc edge S := by
    refine (isEmbeddedDisc_iff H.edge_edge hS.1).2 ⟨by omega, hopp, ?_, ?_⟩
    · obtain ⟨⟨p, k⟩, hp⟩ := hne
      exact ⟨_, (mem_leftHalf ⟨p, fun e' => by
        subst e'
        exact Finset.notMem_empty k (hJ ▸ Finset.mem_filter.2 ⟨Finset.mem_univ k, hp⟩)⟩ k).1 hp⟩
    · refine H.isLinked_of_halves h₁ h₂ hS hlinkL ?_ (Or.inl hno)
      rw [hR]
      exact fun _ _ d hd => absurd hd (Finset.notMem_empty d)
  rcases ht with ht | ht
  · exact Or.inl ⟨hdom, by omega, h3, h4, hdiscS⟩
  · exact Or.inr ⟨hdom, by omega, h3, h4, hdiscS⟩

include H h₁ h₂ hS hx₁ hy₁ hx₂ hy₂ in
/-- **An empty bigon or square with a label is a pair of counted polygons.** -/
theorem counted_of_polygon_cross {r : ℕ}
    (h : IsEmptyPolygon edge P r S (joinGenerator e x₁ x₂) (joinGenerator e y₁ y₂))
    (hJ : pointLabels p₁ (leftHalf edge₁ e S) ≠ ∅) :
    IsCountedPolygon p₁ edge₁ (leftHalf edge₁ e S) x₁ y₁ ∧
      IsCountedPolygon p₂ edge₂ (rightHalf edge₂ e S) x₂ y₂ := by
  obtain ⟨hd, hT, h3, h4, hdisc⟩ := h
  have hL := H.isFaceUnion_leftHalf h₁ h₂ hS
  have hR : IsFaceUnion edge₂ P₂ (rightHalf edge₂ e S) := H.symm.isFaceUnion_leftHalf h₂ h₁ hS
  obtain ⟨hχ, hopp, -, hlink⟩ := (isEmbeddedDisc_iff H.edge_edge hS.1).1 hdisc
  have hloc := isLocal_left (edge₁ := edge₁) hx₁.1 hy₁.1 hd h3 h4 hopp
  have hloc₂ : IsLocal p₂ (rightHalf edge₂ e S) x₂ y₂ :=
    isLocal_left (e := (Equiv.sumComm _ _).trans e) (edge₁ := edge₂) (x₁ := x₂) (y₁ := y₂)
      (x₂ := x₁) (y₂ := y₁) hx₂.1 hy₂.1 (by rwa [joinGenerator_comm, joinGenerator_comm])
      h3 (by rwa [joinGenerator_comm, joinGenerator_comm]) hopp
  have hJ₂ : pointLabels p₂ (rightHalf edge₂ e S) ≠ ∅ := by
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.2 hJ
    refine Finset.nonempty_iff_ne_empty.1 ⟨-j, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    exact (H.mem_rightHalf_iff h₁ h₂ hS _).2 (by rw [neg_neg]; exact (Finset.mem_filter.1 hj).2)
  have hmod₁ := turns_add_mod h₁ hL hloc hx₁ hy₁ hJ
  have hmod₂ := turns_add_mod h₂ hR hloc₂ hx₂ hy₂ hJ₂
  have heS := H.euler_glued h₁ h₂ hS h3 hopp
  rw [card_turns_eq (edge₁ := edge₁) (edge₂ := edge₂) (e := e)] at hT
  rw [ends] at heS
  obtain ⟨ht₁, hdisc₁⟩ := turns_eq_two h₁ hL hloc hx₁ hy₁
    (H.isLinked_leftHalf h₁ h₂ hS hlink (labels_run h₁ hL hloc hx₁ hy₁)) hJ (by omega)
  obtain ⟨ht₂, hdisc₂⟩ := turns_eq_two h₂ hR hloc₂ hx₂ hy₂
    (H.symm.isLinked_leftHalf h₂ h₁ hS hlink (labels_run h₂ hR hloc₂ hx₂ hy₂)) hJ₂ (by omega)
  exact ⟨(isCountedPolygon_iff h₁ hL).2 ⟨hloc, hdisc₁, by rw [if_neg hJ]; exact ht₁⟩,
    (isCountedPolygon_iff h₂ hR).2 ⟨hloc₂, hdisc₂, by rw [if_neg hJ₂]; exact ht₂⟩⟩

include H h₁ h₂ hS hx₁ hy₁ hx₂ hy₂ in
/-- A pair of counted polygons with opposite labels is an empty square. -/
theorem polygon_of_counted_cross
    (hc₁ : IsCountedPolygon p₁ edge₁ (leftHalf edge₁ e S) x₁ y₁)
    (hc₂ : IsCountedPolygon p₂ edge₂ (rightHalf edge₂ e S) x₂ y₂)
    (hJ : pointLabels p₁ (leftHalf edge₁ e S) ≠ ∅) :
    IsEmptyPolygon edge P 2 S (joinGenerator e x₁ x₂) (joinGenerator e y₁ y₂) := by
  have hL := H.isFaceUnion_leftHalf h₁ h₂ hS
  have hR : IsFaceUnion edge₂ P₂ (rightHalf edge₂ e S) := H.symm.isFaceUnion_leftHalf h₂ h₁ hS
  obtain ⟨hloc, hdisc, ht⟩ := (isCountedPolygon_iff h₁ hL).1 hc₁
  obtain ⟨hloc₂, hdisc₂, ht₂⟩ := (isCountedPolygon_iff h₂ hR).1 hc₂
  obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.2 hJ
  replace hj := (Finset.mem_filter.1 hj).2
  have hJ₂ : pointLabels p₂ (rightHalf edge₂ e S) ≠ ∅ :=
    Finset.nonempty_iff_ne_empty.1 ⟨-j, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (H.mem_rightHalf_iff h₁ h₂ hS _).2 (by rwa [neg_neg])⟩⟩
  rw [if_neg hJ] at ht
  rw [if_neg hJ₂] at ht₂
  obtain ⟨hχ₁, -, -, hl₁⟩ := (isEmbeddedDisc_iff h₁.edge_edge hL.1).1 hdisc
  obtain ⟨hχ₂, -, -, hl₂⟩ := (isEmbeddedDisc_iff h₂.edge_edge hR.1).1 hdisc₂
  have he₁ := euler_half h₁ hL hloc hx₁ hy₁
  have he₂ := euler_half h₂ hR hloc₂ hx₂ hy₂
  rw [if_neg hJ, ends] at he₁
  rw [if_neg hJ₂, ends] at he₂
  have h3 : ∀ r, cornerCount S r ≠ 3 := fun r => by
    obtain ⟨p | q, rfl⟩ := e.surjective r
    · rw [cornerCount_left (edge₁ := edge₁)]
      exact hloc.three p.1 p.2
    · rw [cornerCount_right (edge₂ := edge₂)]
      exact hloc₂.three q.1 q.2
  have hopp : ∀ r j, (r, j) ∈ S → (r, j + 2) ∈ S → (r, j + 1) ∈ S ∨ (r, j + 3) ∈ S :=
    fun r j hj hj2 => by
      obtain ⟨p | q, rfl⟩ := e.surjective r
      · simp only [← mem_leftHalf (edge₁ := edge₁)] at hj hj2 ⊢
        exact hloc.opposite p.1 j p.2 hj hj2
      · simp only [← mem_rightHalf (edge₂ := edge₂)] at hj hj2 ⊢
        exact hloc₂.opposite q.1 j q.2 hj hj2
  have heS := H.euler_glued h₁ h₂ hS h3 hopp
  rw [ends] at heS
  refine ⟨⟨fun d => if_congr (hS.1 d) rfl rfl, fun d hd => if_neg fun h => hS.2 d h hd,
    fun r => ?_⟩, ?_, h3, fun r hr => ?_, (isEmbeddedDisc_iff H.edge_edge hS.1).2
      ⟨by omega, hopp, ?_, H.isLinked_of_halves h₁ h₂ hS hl₁ hl₂ (Or.inr (Or.inr ⟨j, hj⟩))⟩⟩
  · obtain ⟨p | q, rfl⟩ := e.surjective r
    · simpa only [mem_leftHalf, mem_joinGenerator_left] using
        (jump_form (leftHalf edge₁ e S) p.1 x₁ y₁).2 (hloc.domain p.1 p.2)
    · simpa only [mem_rightHalf, mem_joinGenerator_right] using
        (jump_form (rightHalf edge₂ e S) q.1 x₂ y₂).2 (hloc₂.domain q.1 q.2)
  · rw [card_turns_eq (edge₁ := edge₁) (edge₂ := edge₂) (e := e), ht, ht₂]
  · obtain ⟨p | q, rfl⟩ := e.surjective r
    · rw [cornerCount_left (edge₁ := edge₁)]
      exact hloc.empty p.1 (by simpa [mem_joinGenerator_left] using hr)
    · rw [cornerCount_right (edge₂ := edge₂)]
      exact hloc₂.empty q.1 (by simpa [mem_joinGenerator_right] using hr)
  · obtain ⟨_, hmem⟩ := (mem_leftHalf_point j).1 hj
    exact ⟨_, hmem⟩

include H h₁ h₂ hS hx₁ hy₁ hx₂ hy₂ in
/-- **The empty bigons and squares of the glued code.** -/
theorem isEmptyPolygon_iff :
    (IsEmptyPolygon edge P 1 S (joinGenerator e x₁ x₂) (joinGenerator e y₁ y₂) ∨
        IsEmptyPolygon edge P 2 S (joinGenerator e x₁ x₂) (joinGenerator e y₁ y₂)) ↔
      (IsCountedPolygon p₁ edge₁ (leftHalf edge₁ e S) x₁ y₁ ∧
          rightHalf edge₂ e S = ∅ ∧ x₂ = y₂) ∨
        (IsCountedPolygon p₂ edge₂ (rightHalf edge₂ e S) x₂ y₂ ∧
          leftHalf edge₁ e S = ∅ ∧ x₁ = y₁) ∨
        IsCountedPolygon p₁ edge₁ (leftHalf edge₁ e S) x₁ y₁ ∧
          IsCountedPolygon p₂ edge₂ (rightHalf edge₂ e S) x₂ y₂ ∧
          pointLabels p₁ (leftHalf edge₁ e S) ≠ ∅ := by
  constructor
  · intro h
    obtain ⟨r, hr, h⟩ : ∃ r, (r = 1 ∨ r = 2) ∧
        IsEmptyPolygon edge P r S (joinGenerator e x₁ x₂) (joinGenerator e y₁ y₂) :=
      h.elim (fun h => ⟨1, Or.inl rfl, h⟩) fun h => ⟨2, Or.inr rfl, h⟩
    by_cases hJ : pointLabels p₁ (leftHalf edge₁ e S) = ∅
    · rcases H.one_side h₁ h₂ hS ((isEmbeddedDisc_iff H.edge_edge hS.1).1 h.2.2.2.2).2.2.2 hJ with
        hR | hL
      · obtain ⟨hc, he⟩ := H.counted_of_polygon_left h₁ h₂ hS hx₁ hy₁ hx₂ hy₂ hr h hR
        exact Or.inl ⟨hc, hR, he⟩
      · obtain ⟨hc, he⟩ := H.symm.counted_of_polygon_left h₂ h₁ hS hx₂ hy₂ hx₁ hy₁ hr
          (x₁ := x₂) (x₂ := x₁) (y₁ := y₂) (y₂ := y₁)
          (by rwa [joinGenerator_comm, joinGenerator_comm]) hL
        exact Or.inr (Or.inl ⟨hc, hL, he⟩)
    · obtain ⟨ha, hb⟩ := H.counted_of_polygon_cross h₁ h₂ hS hx₁ hy₁ hx₂ hy₂ h hJ
      exact Or.inr (Or.inr ⟨ha, hb, hJ⟩)
  · rintro (⟨hc, hR, he⟩ | ⟨hc, hL, he⟩ | ⟨ha, hb, hJ⟩)
    · exact H.polygon_of_counted_left h₁ h₂ hS hx₁ hy₁ hc hR he
    · have := H.symm.polygon_of_counted_left h₂ h₁ hS hx₂ hy₂ hc hL he
      rwa [joinGenerator_comm, joinGenerator_comm] at this
    · exact Or.inr (H.polygon_of_counted_cross h₁ h₂ hS hx₁ hy₁ hx₂ hy₂ ha hb hJ)

end IsGluedCode

end BorderedFloer.CodeGluing
