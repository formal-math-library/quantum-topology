/-
Double points of polygons whose vertices are nearly in general position.
-/
import Canon.Lemmas.Checks.LinkHomotopyMoves.GoodVertex
import Canon.Lemmas.Checks.LinkHomotopyMoves.Crossing

/-!
# Double points of nearly general polygons

The vertices of a family of polygons are in general position, except that one of them may lie in
one plane through three others.  Then the polygons have at most one double point, and it is a
transversal crossing.

## Main results

* `Checks.LinkHomotopyMoves.IsNearlyGeneral.meet_cases`
-/

open Set LinkHomotopy AffineMap

namespace Checks.LinkHomotopyMoves

/-- A point on the line through two points lies in each plane through them. -/
theorem vol_lineMap (a b c : ℂ × ℝ) (r : ℝ) : vol c a b (lineMap a b r) = 0 := by
  simp only [vol, lineMap_apply_module, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

/-- The volume as a linear form in the displacement of the last point. -/
def normalForm (a b c : ℂ × ℝ) : ℂ × ℝ →ₗ[ℝ] ℝ where
  toFun z := vol a b c (a + z)
  map_add' y z := by
    simp only [vol, Prod.fst_add, Prod.snd_add, Complex.add_re, Complex.add_im]
    ring
  map_smul' r z := by
    simp only [vol, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Complex.add_re,
      Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul, RingHom.id_apply]
    ring

/-- Differences of volumes. -/
theorem normalForm_sub (a b c p q : ℂ × ℝ) :
    normalForm a b c (p - q) = vol a b c p - vol a b c q := by
  simp only [normalForm, LinearMap.coe_mk, AddHom.coe_mk, vol, Prod.fst_add, Prod.snd_add,
    Prod.fst_sub, Prod.snd_sub, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  ring

namespace IsNearlyGeneral

variable {α : Type*} {u : α → ℂ × ℝ} {x : α}

/-- The exceptional point lies on no line through two others. -/
theorem ne_lineMap_self (h : IsNearlyGeneral u x)
    (h5 : ∀ S : Finset α, S.card ≤ 4 → ∃ d, d ∉ S) {a b : α} (ha : a ≠ x) (hb : b ≠ x)
    (hab : a ≠ b) (r : ℝ) : lineMap (u a) (u b) r ≠ u x := fun e => by
  classical
  obtain ⟨d, hd⟩ := h5 {a, b, x} (Finset.card_le_three.trans (by norm_num))
  obtain ⟨d', hd'⟩ := h5 {a, b, x, d} Finset.card_le_four
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd hd'
  rcases h.once d a b d' a b hd.2.2 ha hb hd'.2.2.1 ha hb hd.1 hd.2.1 hab hd'.1 hd'.2.1 hab
    (by rw [← e, vol_lineMap]) (by rw [← e, vol_lineMap]) with h1 | h1 | h1
  · exact hd'.2.2.2 h1.symm
  · exact hd.1 h1
  · exact hd.2.1 h1

/-- Different points of the family are different. -/
theorem injective (h : IsNearlyGeneral u x) (h5 : ∀ S : Finset α, S.card ≤ 4 → ∃ d, d ∉ S) :
    Function.Injective u := by
  classical
  have hx : ∀ a, a ≠ x → u a ≠ u x := fun a ha e => by
    obtain ⟨b, hb⟩ := h5 {a, x} (Finset.card_le_two.trans (by norm_num))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    exact h.ne_lineMap_self h5 ha hb.2 (Ne.symm hb.1) 0 (by rw [lineMap_apply_zero, e])
  intro a b e
  by_contra hab
  by_cases ha : a = x
  · subst ha
    exact hx b (Ne.symm hab) e.symm
  by_cases hb : b = x
  · subst hb
    exact hx a hab e
  obtain ⟨c, hc⟩ := h5 {a, b, x} (Finset.card_le_three.trans (by norm_num))
  obtain ⟨d, hd⟩ := h5 {a, b, x, c} Finset.card_le_four
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc hd
  refine h.others c a d b hc.2.2 ha hd.2.2.1 hb hc.1 (Ne.symm hd.2.2.2) hc.2.1 (Ne.symm hd.1) hab
    hd.2.1 ?_
  rw [← e, vol_swap_left, neg_eq_zero, vol_self_first]

/-- No three points of the family lie on a line. -/
theorem ne_lineMap (h : IsNearlyGeneral u x) (h5 : ∀ S : Finset α, S.card ≤ 4 → ∃ d, d ∉ S)
    {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (r : ℝ) :
    lineMap (u a) (u b) r ≠ u c := fun e => by
  classical
  by_cases hc : c = x
  · subst hc
    exact h.ne_lineMap_self h5 hac hbc hab r e
  by_cases ha : a = x
  · subst ha
    rcases eq_or_ne r 1 with rfl | hr
    · rw [lineMap_apply_one] at e
      exact hbc (h.injective h5 e)
    · refine h.ne_lineMap_self h5 (Ne.symm hab) hc hbc (1 / (1 - r)) ?_
      rw [← e]
      have : 1 - r ≠ 0 := sub_ne_zero.2 hr.symm
      rw [lineMap_apply_module', lineMap_apply_module']
      match_scalars <;> field_simp <;> ring
  by_cases hb : b = x
  · subst hb
    rcases eq_or_ne r 0 with rfl | hr
    · rw [lineMap_apply_zero] at e
      exact hac (h.injective h5 e)
    · refine h.ne_lineMap_self h5 ha hc hac (1 / r) ?_
      rw [← e, lineMap_apply_module', lineMap_apply_module']
      match_scalars
      all_goals field_simp
      ring
  obtain ⟨d, hd⟩ := h5 {a, b, c, x} Finset.card_le_four
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
  exact h.others d a b c hd.2.2.2 ha hb hc hd.1 hd.2.1 hd.2.2.1 hab hac hbc (by
    rw [← e, vol_lineMap])

end IsNearlyGeneral

/-! ### Edges -/

variable {ι : Type*} {N : ℕ}

/-- The vertex after a given one. -/
def next (e : ι × ZMod N) : ι × ZMod N := (e.1, e.2 + 1)

/-- Different vertices are followed by different vertices. -/
theorem next_injective : Function.Injective (next : ι × ZMod N → ι × ZMod N) := fun _ _ h =>
  Prod.ext (congrArg (fun z => z.1) h) (add_right_cancel (congrArg (fun z => z.2) h))

/-- There are more than four vertices. -/
theorem exists_notMem [Nonempty ι] (hN : 5 ≤ N) (S : Finset (ι × ZMod N)) (hS : S.card ≤ 4) :
    ∃ d, d ∉ S := by
  classical
  by_contra hc
  push Not at hc
  have : NeZero N := ⟨by omega⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h1 := Finset.card_le_card (s := Finset.univ.image fun k : ZMod N => (i, k)) (t := S)
    fun d _ => hc d
  rw [Finset.card_image_of_injective _ (Prod.mk_right_injective i), Finset.card_univ,
    ZMod.card] at h1
  omega

/-- One, two or four steps do not lead back to the same vertex. -/
theorem next_ne (hN : 5 ≤ N) (e : ι × ZMod N) :
    e ≠ next e ∧ e ≠ next (next e) ∧ e ≠ next (next (next (next e))) := by
  have key : ∀ n : ℕ, n ≠ 0 → n < 5 → e.2 ≠ e.2 + n := fun n h0 hn h => by
    have h1 : (n : ZMod N) = 0 := by simpa using h.symm
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) ((ZMod.natCast_eq_zero_iff n N).1 h1)
    omega
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact key 1 (by norm_num) (by norm_num) (by simpa [next] using congrArg (fun z => z.2) h)
  · refine key 2 (by norm_num) (by norm_num) ((congrArg (fun z => z.2) h).trans ?_)
    simp only [next]
    push_cast
    ring
  · refine key 4 (by norm_num) (by norm_num) ((congrArg (fun z => z.2) h).trans ?_)
    simp only [next]
    push_cast
    ring

/-- Two edges without common vertices cross in inner points. -/
structure EdgesCross (u : ι × ZMod N → ℂ × ℝ) (e f : ι × ZMod N) (r r' : ℝ) : Prop where
  ne : e ≠ f
  ne_next : e ≠ next f
  next_ne : next e ≠ f
  next_ne_next : next e ≠ next f
  pos : 0 < r
  lt_one : r < 1
  pos' : 0 < r'
  lt_one' : r' < 1
  eq : lineMap (u e) (u (next e)) r = lineMap (u f) (u (next f)) r'

variable {u : ι × ZMod N → ℂ × ℝ} {x e f e₁ f₁ : ι × ZMod N} {r r' r₁ r₁' : ℝ}

/-- The two edges may be exchanged. -/
theorem EdgesCross.symm (h : EdgesCross u e f r r') : EdgesCross u f e r' r :=
  ⟨h.ne.symm, h.next_ne.symm, h.ne_next.symm, h.next_ne_next.symm, h.pos', h.lt_one', h.pos,
    h.lt_one, h.eq.symm⟩

/-- The four vertices of crossing edges are coplanar. -/
theorem EdgesCross.vol_eq_zero (h : EdgesCross u e f r r') :
    vol (u (next e)) (u f) (u (next f)) (u e) = 0 ∧
      vol (u e) (u f) (u (next f)) (u (next e)) = 0 := by
  have h2 := vol_lineMap (u e) (u (next e)) (u f) r
  rw [h.eq, lineMap_apply_module, vol_combo _ _ _ _ _ (by ring), vol_self_first, mul_zero,
    zero_add] at h2
  have h3 := (mul_eq_zero.1 h2).resolve_left h.pos'.ne'
  constructor
  · rw [vol_swap_right, vol_swap_middle, vol_swap_left, vol_swap_middle, vol_swap_left]
    simpa using h3
  · rw [vol_swap_right, vol_swap_left]
    simpa using h3

namespace IsNearlyGeneral

/-- **How two edges meet.**  Two edges without their last points that have a common point are equal
or cross, and in the second case one of the four vertices is the exceptional one. -/
theorem meet_cases (h : IsNearlyGeneral u x) (hN : 5 ≤ N) (h0 : 0 ≤ r) (h1 : r < 1) (h0' : 0 ≤ r')
    (h1' : r' < 1) (he : lineMap (u e) (u (next e)) r = lineMap (u f) (u (next f)) r') :
    (e = f ∧ r = r') ∨
      (EdgesCross u e f r r' ∧ ((x = e ∨ x = next e) ∨ (x = f ∨ x = next f))) := by
  have : Nonempty ι := ⟨e.1⟩
  have h5 := exists_notMem (ι := ι) hN
  have hne1 : ∀ e : ι × ZMod N, e ≠ next e := fun e => (next_ne hN e).1
  have hne2 : ∀ e : ι × ZMod N, e ≠ next (next e) := fun e => (next_ne hN e).2.1
  -- an edge and the following one
  have hadj : ∀ (e : ι × ZMod N) (r r' : ℝ), 0 ≤ r → r < 1 → 0 ≤ r' → r' < 1 →
      lineMap (u e) (u (next e)) r ≠ lineMap (u (next e)) (u (next (next e))) r' := by
    intro e r r' h0 h1 h0' h1' he
    rcases h0'.eq_or_lt with rfl | hr'
    · rw [lineMap_apply_zero] at he
      have : (1 - r) • (u e - u (next e)) = 0 := by
        rw [lineMap_apply_module] at he
        rw [← sub_eq_zero.2 he]
        module
      rcases smul_eq_zero.1 this with h2 | h2
      · linarith
      · exact hne1 e (h.injective h5 (sub_eq_zero.1 h2))
    · refine h.ne_lineMap h5 (hne1 e) (hne2 e) (hne1 (next e)) (1 - (1 - r) / r') ?_
      have h2 : r' • (lineMap (u e) (u (next e)) (1 - (1 - r) / r') - u (next (next e))) = 0 := by
        rw [← sub_eq_zero.2 he]
        simp only [lineMap_apply_module']
        match_scalars <;> field_simp <;> ring
      exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_left hr'.ne')
  by_cases hef : e = f
  · subst hef
    refine Or.inl ⟨rfl, ?_⟩
    have h2 : (r - r') • (u (next e) - u e) = 0 := by
      rw [← sub_eq_zero.2 he]
      simp only [lineMap_apply_module']
      module
    rcases smul_eq_zero.1 h2 with h2 | h2
    · exact sub_eq_zero.1 h2
    · exact absurd (h.injective h5 (sub_eq_zero.1 h2)).symm (hne1 e)
  by_cases hef' : next e = f
  · subst hef'
    exact absurd he (hadj e r r' h0 h1 h0' h1')
  by_cases hfe : e = next f
  · subst hfe
    exact absurd he.symm (hadj f r' r h0' h1' h0 h1)
  have hr : r ≠ 0 := fun h2 => by
    rw [h2, lineMap_apply_zero] at he
    exact h.ne_lineMap h5 (hne1 f) (Ne.symm hef) (Ne.symm hfe) r' he.symm
  have hr' : r' ≠ 0 := fun h2 => by
    rw [h2, lineMap_apply_zero] at he
    exact h.ne_lineMap h5 (hne1 e) hef hef' r he
  have hcross : EdgesCross u e f r r' := ⟨hef, hfe, hef', next_injective.ne hef,
    lt_of_le_of_ne h0 hr.symm, h1, lt_of_le_of_ne h0' hr'.symm, h1', he⟩
  refine Or.inr ⟨hcross, ?_⟩
  by_contra hx
  push Not at hx
  exact h.others e f (next f) (next e) hx.1.1.symm hx.2.1.symm hx.2.2.symm hx.1.2.symm hef hfe
    (hne1 e) (hne1 f) (Ne.symm hef') (next_injective.ne hef).symm hcross.vol_eq_zero.2

/-- All points of a triple whose plane contains the exceptional point are determined. -/
theorem once_all (h : IsNearlyGeneral u x) {a b c a' b' c' : ι × ZMod N} (ha : a ≠ x) (hb : b ≠ x)
    (hc : c ≠ x) (ha' : a' ≠ x) (hb' : b' ≠ x) (hc' : c' ≠ x) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (hab' : a' ≠ b') (hac' : a' ≠ c') (hbc' : b' ≠ c')
    (e : vol (u a) (u b) (u c) (u x) = 0) (e' : vol (u a') (u b') (u c') (u x) = 0) :
    (a = a' ∨ a = b' ∨ a = c') ∧ (b = a' ∨ b = b' ∨ b = c') ∧ (c = a' ∨ c = b' ∨ c = c') :=
  ⟨h.once a b c a' b' c' ha hb hc ha' hb' hc' hab hac hbc hab' hac' hbc' e e',
    h.once b a c a' b' c' hb ha hc ha' hb' hc' hab.symm hbc hac hab' hac' hbc'
      (by rw [vol_swap_left, e, neg_zero]) e',
    h.once c a b a' b' c' hc ha hb ha' hb' hc' hac.symm hbc.symm hab hab' hac' hbc'
      (by rw [vol_swap_left, vol_swap_middle, e, neg_zero, neg_zero]) e'⟩

/-- The exceptional vertex does not begin an edge of one crossing and end an edge of another. -/
theorem not_edgesCross_mixed (h : IsNearlyGeneral u x) (hN : 5 ≤ N) (hc : EdgesCross u e f r r')
    (hx : x = e) (hc₁ : EdgesCross u e₁ f₁ r₁ r₁') : x ≠ next e₁ := fun hx₁ => by
  subst hx
  have hfn := (next_ne hN f).1
  have hxn := next_ne hN x
  obtain ⟨h1, h2, h3⟩ := h.once_all hxn.1.symm hc.ne.symm hc.ne_next.symm
    (fun h => (next_ne hN e₁).1 (h.trans hx₁)) (fun h => hc₁.next_ne (hx₁.symm.trans h.symm))
    (fun h => hc₁.next_ne_next (hx₁.symm.trans h.symm)) hc.next_ne hc.next_ne_next hfn hc₁.ne
    hc₁.ne_next (next_ne hN f₁).1 hc.vol_eq_zero.1 (by
      have := hc₁.vol_eq_zero.2
      rwa [← hx₁] at this)
  have e1 : next x = f₁ := by
    rcases h1 with h1 | h1 | h1
    · exact absurd (hx₁.trans (congrArg next h1.symm)) hxn.2.1
    · exact h1
    · exact absurd (hx₁.symm.trans (next_injective h1)) hc₁.next_ne
  have e2 : f = next f₁ := by
    rcases h2 with h2 | h2 | h2
    · exact absurd (hx₁.trans (congrArg next h2.symm)) hc.ne_next
    · exact absurd (e1.trans h2.symm) hc.next_ne
    · exact h2
  rcases h3 with h3 | h3 | h3
  · exact hxn.2.2 (by rw [e1, ← e2, h3, ← hx₁])
  · exact hc.ne (next_injective (e1.trans h3.symm))
  · exact hfn (e2.trans (congrArg next (next_injective h3).symm))

/-- There is only one pair of crossing edges. -/
theorem edgesCross_unique (h : IsNearlyGeneral u x) (hN : 5 ≤ N) (hc : EdgesCross u e f r r')
    (hx : x = e ∨ x = next e) (hc₁ : EdgesCross u e₁ f₁ r₁ r₁') (hx₁ : x = e₁ ∨ x = next e₁) :
    e = e₁ ∧ f = f₁ := by
  have hf := (next_ne hN f).1
  have hf₁ := (next_ne hN f₁).1
  -- the edge that avoids the exceptional vertex
  have hsame : ∀ {y : ι × ZMod N}, f ≠ y → next f ≠ y → (f = y ∨ f = f₁ ∨ f = next f₁) →
      (next f = y ∨ next f = f₁ ∨ next f = next f₁) → f = f₁ := fun {y} g1 g2 g3 g4 => by
    rcases g3 with g3 | g3 | g3
    · exact absurd g3 g1
    · exact g3
    · rcases g4 with g4 | g4 | g4
      · exact absurd g4 g2
      · rw [g3] at g4
        exact absurd g4.symm (next_ne hN f₁).2.1
      · exact next_injective g4
  rcases hx with hx | hx <;> rcases hx₁ with hx₁ | hx₁
  · subst hx
    subst hx₁
    obtain ⟨-, h2, h3⟩ := h.once_all (next_ne hN x).1.symm hc.ne.symm hc.ne_next.symm
      (next_ne hN x).1.symm hc₁.ne.symm hc₁.ne_next.symm hc.next_ne hc.next_ne_next hf
      hc₁.next_ne hc₁.next_ne_next hf₁ hc.vol_eq_zero.1 hc₁.vol_eq_zero.1
    exact ⟨rfl, hsame hc.next_ne.symm hc.next_ne_next.symm h2 h3⟩
  · exact absurd hx₁ (h.not_edgesCross_mixed hN hc hx hc₁)
  · exact absurd hx (h.not_edgesCross_mixed hN hc₁ hx₁ hc)
  · obtain rfl := next_injective (hx.symm.trans hx₁)
    subst hx
    obtain ⟨-, h2, h3⟩ := h.once_all (next_ne hN e).1 hc.next_ne.symm hc.next_ne_next.symm
      (next_ne hN e).1 hc₁.next_ne.symm hc₁.next_ne_next.symm hc.ne hc.ne_next hf
      hc₁.ne hc₁.ne_next hf₁ hc.vol_eq_zero.2 hc₁.vol_eq_zero.2
    exact ⟨rfl, hsame hc.ne.symm hc.ne_next.symm h2 h3⟩

/-- The edges of a crossing and a direction that leads the exceptional vertex out of its plane are
independent. -/
theorem linearIndependent (h : IsNearlyGeneral u x) (hN : 5 ≤ N) (hc : EdgesCross u e f r r')
    (hx : x = e ∨ x = next e) {v : ℂ × ℝ}
    (hv : ∀ a b c, a ≠ x → b ≠ x → c ≠ x → a ≠ b → a ≠ c → b ≠ c →
      vol (u a) (u b) (u c) (u x) = 0 → vol (u a) (u b) (u c) (u x + v) ≠ 0) :
    LinearIndependent ℝ ![u (next e) - u e, u (next f) - u f, v] := by
  have : Nonempty ι := ⟨e.1⟩
  have h5 := exists_notMem (ι := ι) hN
  have hen := (next_ne hN e).1
  have hfn := (next_ne hN f).1
  refine Fintype.linearIndependent_iff.2 fun g hg => ?_
  rw [Fin.sum_univ_three] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
  -- the third coefficient
  obtain ⟨a, ha, hae, haf, haf', hax⟩ : ∃ a, a ≠ x ∧
      (vol (u a) (u f) (u (next f)) (u (next e)) = 0 ∧ vol (u a) (u f) (u (next f)) (u e) = 0) ∧
      a ≠ f ∧ a ≠ next f ∧ vol (u a) (u f) (u (next f)) (u x) = 0 := by
    rcases hx with rfl | rfl
    · exact ⟨next x, hen.symm, ⟨vol_self_first _ _ _, hc.vol_eq_zero.1⟩, hc.next_ne,
        hc.next_ne_next, hc.vol_eq_zero.1⟩
    · exact ⟨e, hen, ⟨hc.vol_eq_zero.2, vol_self_first _ _ _⟩, hc.ne, hc.ne_next, hc.vol_eq_zero.2⟩
  have hfx : f ≠ x ∧ next f ≠ x := by
    rcases hx with rfl | rfl
    · exact ⟨hc.ne.symm, hc.ne_next.symm⟩
    · exact ⟨hc.next_ne.symm, hc.next_ne_next.symm⟩
  have h2 : g 2 = 0 := by
    have h1 := congrArg (normalForm (u a) (u f) (u (next f))) hg
    have h3 := hv a f (next f) ha hfx.1 hfx.2 haf haf' hfn hax
    have h4 := normalForm_sub (u a) (u f) (u (next f)) (u x + v) (u x)
    rw [add_sub_cancel_left, hax, sub_zero] at h4
    have h6 : vol (u a) (u f) (u (next f)) (u (next f)) = 0 := by
      simpa using vol_lineMap (u f) (u (next f)) (u a) 1
    have h7 : vol (u a) (u f) (u (next f)) (u f) = 0 := by
      simpa using vol_lineMap (u f) (u (next f)) (u a) 0
    rw [map_add, map_add, map_smul, map_smul, map_smul, normalForm_sub, normalForm_sub, hae.1,
      hae.2, h6, h7, h4, map_zero] at h1
    simpa [h3] using h1
  -- the edges are not parallel
  rw [h2, zero_smul, add_zero] at hg
  have h0 : g 0 = 0 := by
    by_contra h0
    refine h.ne_lineMap h5 hfn hc.ne.symm hc.ne_next.symm (r' + r * (g 1 / g 0)) ?_
    have h3 : g 0 • (u (next e) - u e + (g 1 / g 0) • (u (next f) - u f)) = 0 := by
      rw [smul_add, smul_smul, mul_div_cancel₀ _ h0]
      exact hg
    have h4 := add_eq_zero_iff_eq_neg.1 ((smul_eq_zero.1 h3).resolve_left h0)
    have h6 := hc.eq
    rw [lineMap_apply_module', lineMap_apply_module', h4] at h6
    rw [lineMap_apply_module', ← sub_eq_zero, ← sub_eq_zero.2 h6.symm]
    module
  have h1 : g 1 = 0 := by
    rw [h0, zero_smul, zero_add] at hg
    exact (smul_eq_zero.1 hg).resolve_right fun h3 => hfn (h.injective h5 (sub_eq_zero.1 h3)).symm
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

end IsNearlyGeneral

end Checks.LinkHomotopyMoves
