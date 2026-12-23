/-
Diagrams on interleaved pairs of a pointed matched circle.
-/
import Canon.BorderedFloer.BorderedAlgebra
import Canon.BorderedFloer.MatchedAlgebra.Sanity
import Mathlib.Order.Fin.Tuple

/-!
# Interleaved pairs

An increasing map of the points carries strand diagrams to strand diagrams and keeps their products
and their differentials.  So the source's elements `x` and `y` of the torus, with
`d(dx · y) = y · x`, are found in every pointed matched circle of positive genus.

## Main results

* `Supplements.StrandsEmbedding.exists_interleaved`: two pairs are interleaved.
* `Supplements.StrandsEmbedding.differential_product`: the equation for two such pairs.
-/

namespace Supplements.StrandsEmbedding

open BorderedFloer Strand Finset
open BorderedFloer.StrandsAlgebra (single differential)

variable {m n : ℕ} (e : Fin m ↪o Fin n)

theorem extend_eq_some {f : Strand m} {i j : Fin n} :
    Function.extend e (fun i => (f.1 i).map e) (fun _ => none) i = some j ↔
      ∃ a b, e a = i ∧ e b = j ∧ f.1 a = some b := by
  by_cases h : ∃ a, e a = i
  · obtain ⟨a, rfl⟩ := h
    rw [e.injective.extend_apply, Option.map_eq_some_iff]
    exact ⟨fun ⟨b, hb, hj⟩ => ⟨a, b, rfl, hj, hb⟩, fun ⟨a', b, ha, hb, hf⟩ =>
      ⟨b, e.injective ha ▸ hf, hb⟩⟩
  · rw [Function.extend_apply' _ _ _ h]
    exact ⟨fun h' => (nomatch h'), fun ⟨a, _, ha, _⟩ => absurd ⟨a, ha⟩ h⟩

/-- A strand diagram carried along an increasing map of the points. -/
noncomputable def push (f : Strand m) : Strand n :=
  ⟨Function.extend e (fun i => (f.1 i).map e) fun _ => none, fun i j h => by
    obtain ⟨a, b, rfl, rfl, hf⟩ := (extend_eq_some e).1 h
    exact e.monotone (f.le hf), fun i i' j h h' => by
    obtain ⟨a, b, rfl, rfl, hf⟩ := (extend_eq_some e).1 h
    obtain ⟨a', b', rfl, hb, hf'⟩ := (extend_eq_some e).1 h'
    exact congrArg e (f.inj hf (e.injective hb ▸ hf'))⟩

variable {e}

theorem push_eq_some {f : Strand m} {i j : Fin n} :
    (push e f).1 i = some j ↔ ∃ a b, e a = i ∧ e b = j ∧ f.1 a = some b :=
  extend_eq_some e

theorem eq_push_iff {f : Strand m} {g : Strand n} :
    g = push e f ↔ ∀ i j, g.1 i = some j ↔ ∃ a b, e a = i ∧ e b = j ∧ f.1 a = some b :=
  ⟨fun h _ _ => h ▸ push_eq_some, fun h => Strand.ext fun i => Option.ext fun j =>
    (h i j).trans push_eq_some.symm⟩

theorem source_push (f : Strand m) : (push e f).source = f.source.map e.toEmbedding := by
  ext i
  simp only [mem_source, push_eq_some, mem_map]
  exact ⟨fun ⟨_, a, b, ha, _, hf⟩ => ⟨a, ⟨b, hf⟩, ha⟩,
    fun ⟨a, ⟨b, hf⟩, ha⟩ => ⟨_, a, b, ha, rfl, hf⟩⟩

theorem target_push (f : Strand m) : (push e f).target = f.target.map e.toEmbedding := by
  ext i
  simp only [mem_target, push_eq_some, mem_map]
  exact ⟨fun ⟨_, a, b, _, hb, hf⟩ => ⟨b, ⟨a, hf⟩, hb⟩,
    fun ⟨b, ⟨a, hf⟩, hb⟩ => ⟨_, a, b, rfl, hb, hf⟩⟩

theorem push_comp (f g : Strand m) : (push e f).comp (push e g) = push e (f.comp g) := by
  refine eq_push_iff.2 fun i j => ?_
  simp only [comp_apply, Option.bind_eq_some_iff, push_eq_some]
  constructor
  · rintro ⟨_, ⟨a, b, ha, rfl, hf⟩, b', c, hb, hc, hg⟩
    exact ⟨a, c, ha, hc, b, hf, e.injective hb ▸ hg⟩
  · rintro ⟨a, c, ha, hc, b, hf, hg⟩
    exact ⟨e b, ⟨a, b, ha, rfl, hf⟩, b, c, rfl, hc, hg⟩

theorem mem_inversions_value {f : Strand n} {p : Fin n × Fin n} :
    p ∈ inversions f.value ↔ p.1 < p.2 ∧ ∃ a b, f.1 p.1 = some a ∧ f.1 p.2 = some b ∧ b < a := by
  rw [mem_inversions]
  refine and_congr_right fun _ => ?_
  simp only [value]
  rcases f.1 p.1 with _ | a <;> rcases f.1 p.2 with _ | b <;> simp

theorem inversions_push (f : Strand m) : inversions (push e f).value =
    (inversions f.value).map (e.toEmbedding.prodMap e.toEmbedding) := by
  ext ⟨i, j⟩
  simp only [mem_inversions_value, push_eq_some, mem_map]
  constructor
  · rintro ⟨hij, _, _, ⟨a, b, rfl, rfl, hf⟩, ⟨a', b', rfl, rfl, hf'⟩, h⟩
    exact ⟨(a, a'), ⟨e.lt_iff_lt.1 hij, b, b', hf, hf', e.lt_iff_lt.1 h⟩, rfl⟩
  · rintro ⟨⟨a, a'⟩, ⟨hij, b, b', hf, hf', h⟩, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ he
    exact ⟨e.lt_iff_lt.2 hij, e b, e b', ⟨a, b, rfl, rfl, hf⟩, ⟨a', b', rfl, rfl, hf'⟩,
      e.lt_iff_lt.2 h⟩

theorem inv_push (f : Strand m) : (push e f).inv = f.inv := by
  rw [inv, inversions_push, card_map, inv]

theorem single_push_mul (f g : Strand m) : single (push e f) * single (push e g) =
    if f.target = g.source ∧ (f.comp g).inv = f.inv + g.inv then single (push e (f.comp g))
      else 0 := by
  rw [StrandsAlgebraTest.single_mul_single, push_comp]
  refine if_congr (and_congr ?_ ?_) rfl rfl
  · rw [target_push, source_push, map_inj]
  · rw [inv_push, inv_push, inv_push]

/-- The differential of a diagram with one inversion, or none. -/
theorem differential_single_of_inversions {f g : Strand n} {σ : Fin n × Fin n}
    (h : inversions f.value = {σ}) (hg : ∀ i, g.1 i = f.1 (Equiv.swap σ.1 σ.2 i)) :
    differential (single f) = single g := by
  have hσ : σ ∈ inversions f.value := h ▸ mem_singleton_self σ
  have h0 : g.inv + 1 = f.inv := by
    have h1 := card_inversions_swap_lt hσ
    have h2 : g.value = swapValues f.value σ := funext fun i => by
      simp only [value, swapValues, hg]
    rw [← h2] at h1
    rw [inv, inv, h, card_singleton] at *
    omega
  ext g'
  rw [StrandsAlgebraTest.differential_single, h, filter_singleton]
  have key : ((fun i => f.1 (Equiv.swap σ.1 σ.2 i)) = g'.1 ∧ g'.inv + 1 = f.inv) ↔ g' = g := by
    constructor
    · exact fun hg' => Strand.ext fun i => (congrFun hg'.1 i).symm.trans (hg i).symm
    · rintro rfl
      exact ⟨funext fun i => (hg i).symm, h0⟩
  rw [if_congr key rfl rfl]
  show _ = if g' = g then (1 : ZMod 2) else 0
  split_ifs <;> simp

theorem differential_single_push {f g : Strand m} {σ : Fin m × Fin m}
    (h : inversions f.value = {σ}) (hg : ∀ i, g.1 i = f.1 (Equiv.swap σ.1 σ.2 i)) :
    differential (single (push e f)) = single (push e g) := by
  refine differential_single_of_inversions (σ := (e σ.1, e σ.2))
    (by rw [inversions_push, h, map_singleton]; rfl) fun i => Option.ext fun j => ?_
  rw [push_eq_some, push_eq_some]
  have hs : ∀ a, Equiv.swap (e σ.1) (e σ.2) (e a) = e (Equiv.swap σ.1 σ.2 a) := fun a =>
    (e.injective.map_swap σ.1 σ.2 a).symm
  constructor
  · rintro ⟨a, b, rfl, rfl, hb⟩
    exact ⟨_, b, (hs a).symm, rfl, hg a ▸ hb⟩
  · rintro ⟨a, b, ha, rfl, hb⟩
    refine ⟨Equiv.swap σ.1 σ.2 a, b, ?_, rfl, ?_⟩
    · rw [← hs, ha, Equiv.swap_apply_self]
    · rw [hg, Equiv.swap_apply_self, hb]

theorem differential_single_push_eq_zero {f : Strand m} (h : inversions f.value = ∅) :
    differential (single (push e f)) = 0 := by
  ext g'
  rw [StrandsAlgebraTest.differential_single, inversions_push, h]
  simp

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- A diagram with one moving strand, within a pair, and a horizontal one. -/
theorem section_iff {p q r : Fin (4 * k)} (hpq : p < q) (hq : Z.matching q = Z.matching p)
    (hr : Z.matching r ≠ Z.matching p) (h : Strand (4 * k)) :
    (h.source.image Z.matching = {Z.matching p, Z.matching r} ∧
        Z.IsSection h ∧ h.moving = {(p, q)}) ↔
      ∃ t, Z.matching t = Z.matching r ∧ ∀ i j, h.1 i = some j ↔ i = p ∧ j = q ∨ i = t ∧ j = t := by
  constructor
  · rintro ⟨hs, hsec, hm⟩
    have hp : h.1 p = some q := by
      have : (p, q) ∈ h.moving := hm ▸ mem_singleton_self _
      simp only [moving, mem_filter] at this
      exact this.2.1
    obtain ⟨t, ht, hrt⟩ := mem_image.1 (hs ▸ mem_insert_of_mem (mem_singleton_self _) :
      Z.matching r ∈ h.source.image Z.matching)
    have hhor : ∀ i j, h.1 i = some j → i = p ∧ j = q ∨ i = j := fun i j hij => by
      by_contra! hne
      have : (i, j) ∈ h.moving := by simp [moving, hij, hne.2]
      rw [hm, mem_singleton, Prod.mk.injEq] at this
      exact hne.1 this.1 this.2
    have htp : t ≠ p := fun e => hr (hrt.symm.trans (congrArg _ e))
    refine ⟨t, hrt, fun i j => ⟨fun hij => ?_, ?_⟩⟩
    · rcases hhor i j hij with e | rfl
      · exact Or.inl e
      · have hi : i ∈ h.source := mem_source.2 ⟨i, hij⟩
        have := hs ▸ mem_image_of_mem Z.matching hi
        rcases mem_insert.1 this with e | e
        · obtain rfl := hsec.1 hi (mem_source.2 ⟨q, hp⟩) e
          exact Or.inl ⟨rfl, Option.some_injective _ (hij.symm.trans hp)⟩
        · obtain rfl := hsec.1 hi ht ((mem_singleton.1 e).trans hrt.symm)
          exact Or.inr ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hp
      · obtain ⟨j, hj⟩ := mem_source.1 ht
        rcases hhor _ j hj with e | rfl
        · exact absurd e.1 htp
        · exact hj
  · rintro ⟨t, ht, hh⟩
    have hs : h.source = {p, t} := by
      ext i
      simp only [mem_source, hh, mem_insert, mem_singleton]
      grind
    have ht' : h.target = {q, t} := by
      ext i
      simp only [mem_target, hh, mem_insert, mem_singleton]
      grind
    refine ⟨by rw [hs, image_insert, image_singleton, ht], ⟨?_, ?_⟩, ?_⟩
    · rw [hs]
      intro a ha b hb hab
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      grind
    · rw [ht']
      intro a ha b hb hab
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      grind
    · ext ⟨i, j⟩
      simp only [moving, mem_filter, mem_univ, true_and, hh, mem_singleton, Prod.mk.injEq]
      grind

open MatchedAlgebra in
/-- The element of a chord within a pair and of a second pair has two diagrams. -/
theorem toStrands_eq {e : Fin m ↪o Fin (4 * k)} {p q r r' : Fin m} (hpq : p < q)
    (hq : Z.matching (e q) = Z.matching (e p)) (hr : Z.matching (e r) ≠ Z.matching (e p))
    (hr' : Z.matching (e r') = Z.matching (e r)) (hne : r' ≠ r) {f g : Strand m}
    (hf : ∀ a b, f.1 a = some b ↔ a = p ∧ b = q ∨ a = r ∧ b = r)
    (hg : ∀ a b, g.1 a = some b ↔ a = p ∧ b = q ∨ a = r' ∧ b = r') :
    (idempotent Z {Z.matching (e p), Z.matching (e r)} * chordElement Z {(e p, e q)}).toStrands =
      single (push e f) + single (push e g) := by
  classical
  have hpush : ∀ {f : Strand m} {s : Fin m},
      (∀ a b, f.1 a = some b ↔ a = p ∧ b = q ∨ a = s ∧ b = s) →
      ∀ i j, (push e f).1 i = some j ↔ i = e p ∧ j = e q ∨ i = e s ∧ j = e s := fun hf i j => by
    simp only [push_eq_some, hf]
    constructor
    · rintro ⟨_, _, rfl, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      exacts [⟨_, _, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩, ⟨_, _, rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩]
  have hpart : e r' = Z.partner (e r) :=
    (Z.eq_or_eq_partner hr').resolve_left fun h => hne (e.injective h)
  ext h
  rw [idempotent_mul_apply]
  show (if _ then (if Z.IsSection h ∧ h.moving = {(e p, e q)} then (1 : ZMod 2) else 0) else 0) =
    (if h = push e f then 1 else 0) + if h = push e g then 1 else 0
  rw [← ite_and]
  have key : (h.source.image Z.matching = {Z.matching (e p), Z.matching (e r)} ∧
      Z.IsSection h ∧ h.moving = {(e p, e q)}) ↔ h = push e f ∨ h = push e g := by
    rw [section_iff (e.lt_iff_lt.2 hpq) hq hr]
    have hext : ∀ {f : Strand m} {s : Fin m},
        (∀ a b, f.1 a = some b ↔ a = p ∧ b = q ∨ a = s ∧ b = s) →
        ((∀ i j, h.1 i = some j ↔ i = e p ∧ j = e q ∨ i = e s ∧ j = e s) ↔ h = push e f) :=
      fun hf => ⟨fun hh => Strand.ext fun i => Option.ext fun j =>
        (hh i j).trans (hpush hf i j).symm, fun hh => hh ▸ hpush hf⟩
    rw [← hext hf, ← hext hg]
    constructor
    · rintro ⟨t, ht, hh⟩
      rcases Z.eq_or_eq_partner ht with rfl | rfl
      · exact Or.inl hh
      · exact Or.inr (hpart ▸ hh)
    · rintro (hh | hh)
      exacts [⟨_, rfl, hh⟩, ⟨_, hr', hh⟩]
  rw [if_congr key rfl rfl]
  by_cases h1 : h = push e f
  · have h2 : h ≠ push e g := fun h2 => by
      have h3 := (hpush hf (e r) (e r)).2 (Or.inr ⟨rfl, rfl⟩)
      rw [← h1, h2, hpush hg] at h3
      rcases h3 with h3 | h3
      · exact hpq.ne (e.injective (h3.1.symm.trans h3.2))
      · exact hne (e.injective h3.1).symm
    simp [h1, h1 ▸ h2]
  · simp [h1]

open MatchedAlgebra BorderedFloer.MatchedAlgebraTest in
/-- The source's example, for any two pairs of points that are interleaved. -/
theorem differential_product (e : Fin 4 ↪o Fin (4 * k)) (h02 : Z.matching (e 2) = Z.matching (e 0))
    (h13 : Z.matching (e 3) = Z.matching (e 1)) (hne : Z.matching (e 1) ≠ Z.matching (e 0)) :
    let x := idempotent Z {Z.matching (e 0), Z.matching (e 1)} * chordElement Z {(e 0, e 2)}
    let y := idempotent Z {Z.matching (e 0), Z.matching (e 1)} * chordElement Z {(e 1, e 3)}
    MatchedAlgebra.differential (MatchedAlgebra.differential x * y) = y * x ∧ y * x ≠ 0 := by
  intro x y
  have hx : x.toStrands = single (push e (pair 0 2 1 1)) + single (push e (pair 0 2 3 3)) :=
    toStrands_eq (by decide) h02 hne h13 (by decide) (by decide) (by decide)
  have hy : y.toStrands = single (push e (pair 1 3 0 0)) + single (push e (pair 1 3 2 2)) := by
    rw [← toStrands_eq (Z := Z) (e := e) (p := 1) (q := 3) (r := 0) (r' := 2) (by decide) h13
      hne.symm h02 (by decide) (by decide) (by decide), pair_comm]
  have h1 : differential (single (push e (pair 0 2 1 1))) = single (push e (pair 0 1 1 2)) :=
    differential_single_push (σ := (0, 1)) (by decide) (by decide)
  have h2 : differential (single (push e (pair 0 2 3 3))) = 0 :=
    differential_single_push_eq_zero (by decide)
  have h3 : single (push e (pair 0 1 1 2)) *
      (single (push e (pair 1 3 0 0)) + single (push e (pair 1 3 2 2))) =
        single (push e (pair 0 3 1 2)) := by
    rw [mul_add, single_push_mul, single_push_mul, if_neg (by decide), if_pos (by decide), zero_add]
    exact congrArg (fun f => single (push e f)) (by decide)
  have h4 : differential (single (push e (pair 0 3 1 2))) = single (push e (pair 0 2 1 3)) :=
    differential_single_push (σ := (0, 1)) (by decide) (by decide)
  have h5 : (single (push e (pair 1 3 0 0)) + single (push e (pair 1 3 2 2))) *
      (single (push e (pair 0 2 1 1)) + single (push e (pair 0 2 3 3))) =
        single (push e (pair 0 2 1 3)) := by
    rw [add_mul, mul_add, mul_add]
    simp only [single_push_mul]
    rw [if_neg (by decide), if_pos (by decide), if_neg (by decide), if_neg (by decide), zero_add,
      add_zero, add_zero]
    exact congrArg (fun f => single (push e f)) (by decide)
  have hyx : (y * x).toStrands = single (push e (pair 0 2 1 3)) := by
    change y.toStrands * x.toStrands = _
    rw [hx, hy, h5]
  refine ⟨toStrands_injective ?_, fun h => ?_⟩
  · change differential (differential x.toStrands * y.toStrands) = _
    rw [hyx, hx, hy, map_add, h1, h2, add_zero, h3, h4]
  · rw [h] at hyx
    have h6 : (0 : ZMod 2) = if push e (pair 0 2 1 3) = push e (pair 0 2 1 3) then 1 else 0 :=
      congrFun hyx (push e (pair 0 2 1 3))
    simp at h6

theorem coe_finRotate_of_lt {n : ℕ} {p q : Fin n} (h : p < q) : (finRotate n p : ℕ) = p + 1 := by
  cases n with
  | zero => exact p.elim0
  | succ n => rw [coe_finRotate, if_neg fun e : p = Fin.last n => (Fin.le_last q).not_gt (e ▸ h)]

/-- In a pointed matched circle of positive genus two pairs are interleaved. -/
theorem exists_interleaved (hk : 0 < k) (Z : PointedMatchedCircle k) :
    ∃ e : Fin 4 ↪o Fin (4 * k), Z.matching (e 2) = Z.matching (e 0) ∧
      Z.matching (e 3) = Z.matching (e 1) ∧ Z.matching (e 1) ≠ Z.matching (e 0) := by
  have hn : 0 < 4 * k := by omega
  let a : Fin (4 * k) := ⟨0, hn⟩
  have ha : ∀ b, b ≠ a → a < b := fun b hb =>
    Fin.lt_def.2 (Nat.pos_of_ne_zero fun h => hb (Fin.ext h))
  -- a point below the partner of `a` whose partner is above it
  obtain ⟨b, hab, hba, hb⟩ : ∃ b, a < b ∧ b < Z.partner a ∧ Z.partner a < Z.partner b := by
    by_contra! hno
    have hstep : ∀ p, p < Z.partner a → surgeryNext Z.matching p < Z.partner a := fun p hp => by
      have hr : (finRotate (4 * k) p : ℕ) = p + 1 := coe_finRotate_of_lt hp
      show Z.partner (finRotate (4 * k) p) < Z.partner a
      have hle : finRotate (4 * k) p ≤ Z.partner a := Fin.le_def.2 (hr ▸ hp)
      rcases hle.eq_or_lt with h | h
      · rw [h, Z.partner_partner]
        exact ha _ (Z.partner_ne a)
      · refine lt_of_le_of_ne (hno _ (ha _ fun e => ?_) h) fun e => ?_
        · rw [e] at hr
          simp [a] at hr
        · rw [← Z.partner_partner (finRotate (4 * k) p), e, Z.partner_partner] at hr
          simp [a] at hr
    obtain ⟨j, hj⟩ := Z.connected a (Z.partner a)
    have : ∀ j, (surgeryNext Z.matching)^[j] a < Z.partner a := fun j => by
      induction j with
      | zero => exact ha _ (Z.partner_ne a)
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        exact hstep _ ih
    exact (this j).ne hj
  refine ⟨OrderEmbedding.ofStrictMono ![a, b, Z.partner a, Z.partner b] (by simp [hab, hba, hb]),
    Z.matching_partner a, Z.matching_partner b, fun h => ?_⟩
  rcases Z.eq_or_eq_partner h with h | h
  exacts [hab.ne' h, hba.ne h]

end Supplements.StrandsEmbedding
