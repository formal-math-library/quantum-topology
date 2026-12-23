/-
The pieces of a diagram read as slices between fitting lines.
-/
import Canon.Kirby.KerlerLyubashenko.Proofs.Words

/-!
# Pieces read as slices

A piece that does not close an arc is one slice between a line that fits below it and a line that
fits above it, and the line below fits as soon as the one above does.  A pairing of places is
determined by the lines that fit it, so pairings are compared through lines.

## Main definitions

* `Kirby.KL.Op.Shape`: the ends below and above a piece.
* `Kirby.KL.Op.Reads`: the generator of a piece in given colours.
* `Kirby.KL.Op.Closes`: a minimum that closes an arc.

## Main results

* `Kirby.KL.Pairing.ext_fit`: pairings with the same fitting lines agree.
* `Kirby.KL.Op.val_eq_pullW`: below a piece the family is pulled back along its slice.
-/

open CategoryTheory MonoidalCategory Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory
open Lyubashenko.Contraction

noncomputable section

namespace Kirby.KL

universe v u

/-- The leftmost place of a piece. -/
def Op.pos : Op → ℕ
  | .cross i _ => i
  | .cap i => i
  | .cup i => i
  | .ring i _ => i

/-- The number of ends on top of a piece. -/
def Op.top : Op → ℕ
  | .cross _ _ => 2
  | .cap _ => 0
  | .cup _ => 2
  | .ring _ k => k

/-- The number of ends at the bottom of a piece. -/
def Op.bot : Op → ℕ
  | .cross _ _ => 2
  | .cap _ => 2
  | .cup _ => 0
  | .ring _ k => k

/-- The piece moved to another place. -/
def Op.at' : Op → ℕ → Op
  | .cross _ o, p => .cross p o
  | .cap _, p => .cap p
  | .cup _, p => .cup p
  | .ring _ k, p => .ring p k

/-- The pairing below a piece. -/
def Op.mate : Op → (ℕ → ℕ) → ℕ → ℕ
  | .cross i _, m => crossM i m
  | .cap i, m => capM i m
  | .cup i, m => cupM i m
  | .ring _ _, m => m

/-- The ends below and above a piece. -/
def Op.Shape {κ : Type u} : Op → List (TangleEnd κ) → List (TangleEnd κ) → Prop
  | .cross _ _, s, t => ∃ a b, s = [a, b] ∧ t = [b, a]
  | .cap _, s, t => t = [] ∧ ∃ a, s = [a, a.flip]
  | .cup _, s, t => s = [] ∧ ∃ a, t = [a, a.flip]
  | .ring _ k, s, t => s = t ∧ s.length = k

/-- A minimum that closes an arc. -/
def Op.Closes : Op → (ℕ → ℕ) → Prop
  | .cup i, m => m i = i + 1
  | _, _ => False

theorem Op.pos_at' (x : Op) (p : ℕ) : (x.at' p).pos = p := by cases x <;> rfl

theorem Op.top_at' (x : Op) (p : ℕ) : (x.at' p).top = x.top := by cases x <;> rfl

theorem Op.bot_at' (x : Op) (p : ℕ) : (x.at' p).bot = x.bot := by cases x <;> rfl

theorem Op.ok_iff (x : Op) (n : ℕ) : x.Ok n ↔ x.pos + x.top ≤ n := by
  cases x <;> simp only [Op.Ok, Op.pos, Op.top] <;> omega

theorem Op.width_eq {x : Op} {n : ℕ} (h : x.Ok n) :
    x.width n + x.top = n + x.bot := by
  cases x <;> simp only [Op.Ok, Op.width, Op.top, Op.bot] at * <;> omega

theorem Op.Shape.length {κ : Type u} {x : Op} {s t : List (TangleEnd κ)} (h : x.Shape s t) :
    s.length = x.bot ∧ t.length = x.top := by
  cases x with
  | cross i o => obtain ⟨a, b, rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
  | cap i => obtain ⟨rfl, a, rfl⟩ := h; exact ⟨rfl, rfl⟩
  | cup i => obtain ⟨rfl, a, rfl⟩ := h; exact ⟨rfl, rfl⟩
  | ring i k => obtain ⟨rfl, hk⟩ := h; exact ⟨hk, hk⟩

theorem Op.Shape.at' {κ : Type u} {x : Op} {s t : List (TangleEnd κ)} (h : x.Shape s t) (p : ℕ) :
    (x.at' p).Shape s t := by cases x <;> exact h

/-- A line with the colours of the arcs. -/
private def testLine (n : ℕ) (m : ℕ → ℕ) : List (TangleEnd ℕ) :=
  (List.range n).map fun y => (min y (m y), decide (y < m y))

/-- Partners are recognised on the lines that fit. -/
theorem Pairing.eq_of_forall_fit {n p q : ℕ} {m : ℕ → ℕ} (hm : Pairing n m) (hp : p < n)
    (hq : q < n)
    (h : ∀ L : List (TangleEnd ℕ), Fit n m L → L[q]? = L[p]?.map TangleEnd.flip) :
    m p = q := by
  have hget : ∀ y < n, (testLine n m)[y]? = some (min y (m y), decide (y < m y)) := fun y hy => by
    simp [testLine, hy]
  have hfit : Fit n m (testLine n m) := by
    refine ⟨by simp [testLine], fun y hy => ?_⟩
    have h₁ := hm.inv y hy
    have h₂ := hm.ne y hy
    rw [hget y hy, hget _ (hm.lt y hy), h₁]
    simp only [Option.map_some, TangleEnd.flip, Option.some.injEq, Prod.mk.injEq]
    exact ⟨min_comm _ _, by rw [← decide_not]; exact decide_eq_decide.2 (by omega)⟩
  have e := h _ hfit
  have hq' := hm.inv q hq
  have hp' := hm.inv p hp
  rw [hget q hq, hget p hp] at e
  simp only [Option.map_some, TangleEnd.flip, Option.some.injEq, Prod.mk.injEq, ← decide_not,
    decide_eq_decide] at e
  obtain ⟨e₁, e₂⟩ := e
  rcases min_choice q (m q) with a | a <;> rcases min_choice p (m p) with b | b <;>
    rw [a, b] at e₁
  · subst e₁; tauto
  · exact e₁.symm
  · rw [← e₁, hq']
  · rw [← e₁, hq'] at hp'
    subst hp'
    tauto

/-- Pairings with the same fitting lines agree. -/
theorem Pairing.ext_fit {n : ℕ} {m m' : ℕ → ℕ} (hm : Pairing n m) (hm' : Pairing n m')
    (h : ∀ L : List (TangleEnd ℕ), Fit n m L → Fit n m' L) : ∀ x < n, m x = m' x :=
  fun x hx => hm.eq_of_forall_fit hx (hm'.lt x hx) fun L hL => (h L hL).2 x hx

/-- The pairing below a piece. -/
theorem Pairing.opMate {n : ℕ} {m : ℕ → ℕ} (hm : Pairing n m) {x : Op} (hx : x.Ok n) :
    Pairing (x.width n) (x.mate m) := by
  cases x with
  | cross i o => exact hm.crossM hx
  | cap i => exact hm.capM hx
  | cup i => exact hm.cupM hx
  | ring i k => exact hm

/-- A line fits below a piece when the line above it fits. -/
theorem Op.fit_below {κ : Type u} {x : Op} {n : ℕ} {m : ℕ → ℕ} (hx : x.Ok n) (hm : Pairing n m)
    {l s t r : List (TangleEnd κ)} (hl : l.length = x.pos) (h : x.Shape s t)
    (hT : Fit n m (l ++ (t ++ r))) : Fit (x.width n) (x.mate m) (l ++ (s ++ r)) := by
  cases x with
  | cross i o =>
    obtain ⟨a, b, rfl, rfl⟩ := h
    obtain rfl : l.length = i := hl
    change l.length + 1 < n at hx
    have e : l ++ ([a, b] ++ r) = swapAt (l ++ ([b, a] ++ r)) l.length := by
      simp [swapAt_append]
    have hlen : l.length + 1 < (l ++ ([b, a] ++ r)).length := by simp
    refine ⟨by rw [e, length_swapAt]; exact hT.1, fun y hy => ?_⟩
    rw [e, getElem?_swapAt _ _ _ hlen, getElem?_swapAt _ _ _ hlen]
    simpa [Op.mate, crossM] using hT.2 _ (swap_lt hx hy)
  | cap i =>
    obtain ⟨rfl, a, rfl⟩ := h
    obtain rfl : l.length = i := hl
    change l.length ≤ n at hx
    have e : l ++ ([a, a.flip] ++ r) = insert2 (l ++ r) l.length a a.flip := by
      simp [insert2_append]
    simp only [List.nil_append] at hT
    have hlen : l.length ≤ (l ++ r).length := by simp
    refine ⟨by rw [e, length_insert2 hlen]; exact Nat.add_le_add_right hT.1 2, fun y hy => ?_⟩
    change y < n + 2 at hy
    simp only [e, Op.mate, capM]
    by_cases h₀ : y = l.length
    · rw [if_pos h₀, h₀, getElem?_insert2_left hlen, getElem?_insert2_right hlen]
      rfl
    by_cases h₁ : y = l.length + 1
    · rw [if_neg h₀, if_pos h₁, h₁, getElem?_insert2_left hlen, getElem?_insert2_right hlen]
      simp
    · have hd : del2 l.length y < n := by unfold del2; split_ifs <;> omega
      rw [if_neg h₀, if_neg h₁, getElem?_insert2 hlen]
      conv_rhs => rw [← ins2_del2' h₀ h₁, getElem?_insert2 hlen]
      exact hT.2 _ hd
  | cup i =>
    obtain ⟨rfl, a, rfl⟩ := h
    obtain rfl : l.length = i := hl
    change l.length + 1 < n at hx
    simp only [List.nil_append, List.cons_append] at hT ⊢
    rw [← insert2_append] at hT
    obtain ⟨hTl, hT⟩ := hT
    have hlen : l.length ≤ (l ++ r).length := by simp
    rw [length_insert2 hlen] at hTl
    refine ⟨show n - 2 ≤ (l ++ r).length by omega, fun z hz => ?_⟩
    have hz' := ins2_lt hx hz
    have e₀ := hT _ hz'
    change (l ++ r)[cupM l.length m z]? = _
    rw [← getElem?_insert2 hlen a a.flip, ← getElem?_insert2 hlen a a.flip z]
    rcases cupM_cases hm hx hz with e | ⟨e, -, e'⟩ | ⟨e, -, e'⟩
    · rwa [← e]
    · rw [e, getElem?_insert2_left hlen] at e₀
      rw [← e', hT _ hx, getElem?_insert2_right hlen, ← e₀]
      simp
    · rw [e, getElem?_insert2_right hlen] at e₀
      rw [← e', hT _ (by omega), getElem?_insert2_left hlen, ← e₀]
      rfl
  | ring i k =>
    obtain ⟨rfl, -⟩ := h
    exact hT

/-- A line that fits below a piece comes from a line that fits above it. -/
theorem Op.fit_above {κ : Type u} (c₀ : TangleEnd κ) {x : Op} {n : ℕ} {m : ℕ → ℕ} (hx : x.Ok n)
    (hm : Pairing n m) {L : List (TangleEnd κ)} (hL : Fit (x.width n) (x.mate m) L) :
    ∃ l s t r, L = l ++ (s ++ r) ∧ l.length = x.pos ∧ x.Shape s t ∧ Fit n m (l ++ (t ++ r)) := by
  have two : ∀ {i : ℕ}, i + 1 < L.length → ∃ l a b r, L = l ++ a :: b :: r ∧ l.length = i :=
    fun {i} hi => by
      obtain ⟨l, r, e, e'⟩ := exists_split (L := L) (p := i) (a := L[i]'(by omega)) (by simp)
      cases r with
      | nil => rw [e] at hi; simp at hi; omega
      | cons b r => exact ⟨l, _, b, r, e, e'⟩
  cases x with
  | cross i o =>
    obtain ⟨l, a, b, r, rfl, rfl⟩ := two (show i + 1 < L.length from lt_of_lt_of_le hx hL.1)
    refine ⟨l, [a, b], [b, a], r, rfl, rfl, ⟨a, b, rfl, rfl⟩, ?_⟩
    have := Fit.swapAt (show l.length + 1 < n from hx) hL
    rwa [swapAt_append] at this
  | cap i =>
    have hl : n + 2 ≤ L.length := hL.1
    change i ≤ n at hx
    obtain ⟨l, a, b, r, rfl, rfl⟩ := two (show i + 1 < L.length by omega)
    obtain rfl : b = a.flip := by simpa using Fit.capEnds hx hL
    refine ⟨l, [a, a.flip], [], r, rfl, rfl, ⟨rfl, a, rfl⟩, ?_⟩
    have := Fit.erase2 hx hL
    rwa [erase2_append] at this
  | cup i =>
    change i + 1 < n at hx
    change Fit (n - 2) (cupM i m) L at hL
    have hl := hL.1
    have hiL : i ≤ L.length := by omega
    refine Exists.elim (?_ : ∃ a, Fit n m (insert2 L i a a.flip)) fun a ha => ?_
    swap
    · refine ⟨L.take i, [], [a, a.flip], L.drop i, by simp, by simp [Op.pos, hiL],
        ⟨rfl, a, rfl⟩, ?_⟩
      simpa [insert2] using ha
    by_cases hc : m i = i + 1
    · exact ⟨c₀, Fit.insert2_close hm hx hc hL c₀⟩
    have hi' : i < n := by omega
    have hmi := hm.ne i hi'
    have hz := del2_lt hx (hm.lt i hi') hmi hc
    obtain ⟨c, hc₀⟩ : ∃ c, L[del2 i (m i)]? = some c :=
      ⟨_, List.getElem?_eq_getElem (show del2 i (m i) < L.length by omega)⟩
    have hc₁ : (insert2 L i c.flip c.flip.flip)[m (i + 1)]? = some c.flip := by
      rcases cupM_cases hm hx hz with e | ⟨-, -, e⟩ | ⟨-, e, e'⟩
      · rw [ins2_del2' hmi hc, hm.inv i hi'] at e
        exact absurd e.symm (ins2_ne' i _).1
      · rw [e, getElem?_insert2 hiL, hL.2 _ hz, hc₀]
        rfl
      · rw [ins2_del2' hmi hc] at e
        have e₂ := hm.inv (i + 1) hx
        rw [e, hm.inv i hi'] at e₂
        omega
    refine ⟨c.flip, by rw [length_insert2 hiL]; omega, fun y hy => ?_⟩
    by_cases h₀ : y = i
    · subst h₀
      conv_lhs => rw [← ins2_del2' hmi hc, getElem?_insert2 hiL, hc₀]
      rw [getElem?_insert2_left hiL]
      simp
    by_cases h₁ : y = i + 1
    · subst h₁
      rw [hc₁, getElem?_insert2_right hiL]
      simp
    obtain ⟨z, hz', rfl⟩ : ∃ z < n - 2, y = ins2 i z :=
      ⟨del2 i y, del2_lt hx hy h₀ h₁, (ins2_del2' h₀ h₁).symm⟩
    rcases cupM_cases hm hx hz' with e | ⟨e, e', -⟩ | ⟨e, e', -⟩
    · rw [e, getElem?_insert2 hiL, getElem?_insert2 hiL]
      exact hL.2 z hz'
    · rw [e, getElem?_insert2_left hiL, getElem?_insert2 hiL, ← del2_ins2' i z, ← e', hc₀]
      rfl
    · rw [e, getElem?_insert2_right hiL, ← e', hc₁]
      rfl
  | ring i k =>
    have hl : n ≤ L.length := hL.1
    change i + k ≤ n at hx
    have e : L = L.take i ++ ((L.drop i).take k ++ L.drop (i + k)) := by
      rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
    exact ⟨_, _, _, _, e, by simp [Op.pos]; omega, ⟨rfl, by simp; omega⟩, e ▸ hL⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The generator of a piece in given colours. -/
def Op.Reads (h : 𝟭 C ⟶ 𝟭 C) : Op → Generator C (Box C) → Prop
  | .cross _ o, G => ∃ a b, G = .crossing a b o
  | .cap _, G => ∃ a, G = .cap a
  | .cup _, G => ∃ a, G = .cup a
  | .ring _ k, G => ∃ s : List (TangleEnd C), s.length = k ∧
      G = .coupon (show Box C s s from h.app _)

variable {h : 𝟭 C ⟶ 𝟭 C}

theorem Op.Reads.at' {x : Op} {G : Generator C (Box C)} (hG : x.Reads h G) (p : ℕ) :
    (x.at' p).Reads h G := by cases x <;> exact hG

theorem Op.Reads.shape {x : Op} {G : Generator C (Box C)} (hG : x.Reads h G) :
    x.Shape G.src G.tgt := by
  cases x with
  | cross i o => obtain ⟨a, b, rfl⟩ := hG; exact ⟨a, b, rfl, rfl⟩
  | cap i => obtain ⟨a, rfl⟩ := hG; exact ⟨rfl, a, rfl⟩
  | cup i => obtain ⟨a, rfl⟩ := hG; exact ⟨rfl, a, rfl⟩
  | ring i k => obtain ⟨s, hs, rfl⟩ := hG; exact ⟨rfl, hs⟩

/-- Ends of the shape of a piece are those of a generator of it. -/
theorem Op.exists_reads {x : Op} {s t : List (TangleEnd C)} (hs : x.Shape s t) :
    ∃ G : Generator C (Box C), x.Reads h G ∧ G.src = s ∧ G.tgt = t := by
  cases x with
  | cross i o => obtain ⟨a, b, rfl, rfl⟩ := hs; exact ⟨_, ⟨a, b, rfl⟩, rfl, rfl⟩
  | cap i => obtain ⟨rfl, a, rfl⟩ := hs; exact ⟨_, ⟨a, rfl⟩, rfl, rfl⟩
  | cup i => obtain ⟨rfl, a, rfl⟩ := hs; exact ⟨_, ⟨a, rfl⟩, rfl, rfl⟩
  | ring i k => obtain ⟨rfl, hk⟩ := hs; exact ⟨_, ⟨s, hk, rfl⟩, rfl, rfl⟩

variable [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F}

theorem mate_step (x : Op) (s : St C) : (step j α h x s).m = x.mate s.m := by cases x <;> rfl

omit [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C] in
/-- A line that fits below a piece is the bottom of a slice of it with a fitting top. -/
theorem Op.exists_slice {x : Op} {n : ℕ} {m : ℕ → ℕ} (hx : x.Ok n) (hm : Pairing n m)
    {L : List (TangleEnd C)} (hL : Fit (x.width n) (x.mate m) L) :
    ∃ (l : List (TangleEnd C)) (G : Generator C (Box C)) (r : List (TangleEnd C)),
      L = l ++ (G.src ++ r) ∧ l.length = x.pos ∧ x.Reads h G ∧ Fit n m (l ++ (G.tgt ++ r)) := by
  obtain ⟨l, s, t, r, rfl, hl, hs, hT⟩ := Op.fit_above noEnd hx hm hL
  obtain ⟨G, hG, rfl, rfl⟩ := Op.exists_reads (h := h) hs
  exact ⟨l, G, r, rfl, hl, hG, hT⟩

/-- Below a piece that closes nothing the family is pulled back along its slice. -/
theorem Op.val_eq_pullW {x : Op} {s : St C} (hp : Pairing s.n s.m) (hx : x.Ok s.n)
    (hc : ¬ x.Closes s.m) {l r : List (TangleEnd C)} {G : Generator C (Box C)}
    (hG : x.Reads h G) (hl : l.length = x.pos) (hT : Fit s.n s.m (l ++ (G.tgt ++ r))) :
    (step j α h x s).val (l ++ (G.src ++ r)) = pullW [⟨l, G, r⟩] s.val (l ++ (G.src ++ r)) := by
  cases x with
  | cross i o =>
    obtain ⟨a, b, rfl⟩ := hG
    obtain rfl : l.length = i := hl
    show pre (crossS (l ++ a :: b :: r) l.length o) s.val _ = _
    rw [crossS_append]
    rfl
  | cap i =>
    obtain ⟨a, rfl⟩ := hG
    obtain rfl : l.length = i := hl
    show pre (capS (l ++ a :: a.flip :: r) l.length) s.val _ = _
    rw [capS_append]
    rfl
  | cup i =>
    obtain ⟨a, rfl⟩ := hG
    obtain rfl : l.length = i := hl
    change l.length + 1 < s.n at hx
    change ¬ s.m l.length = l.length + 1 at hc
    change Fit s.n s.m (l ++ a :: a.flip :: r) at hT
    show (if s.m l.length = l.length + 1 then closeV j α l.length true s.val
      else fun L => pre (cupS L l.length (joinEnd l.length s.m L)) s.val L) (l ++ r) = _
    rw [if_neg hc]
    show pre (cupS (l ++ r) l.length (joinEnd l.length s.m (l ++ r))) s.val _ = _
    have e := hT.2 l.length (by omega)
    rw [← insert2_append, getElem?_insert2_left (by simp)] at e
    conv_lhs at e =>
      rw [← ins2_del2' (hp.ne _ (by omega)) hc, getElem?_insert2 (by simp)]
    rw [joinEnd, endAt_of_getElem? (a := a.flip) e, TangleEnd.flip_flip, cupS_append]
    rfl
  | ring i k =>
    obtain ⟨t, ht, rfl⟩ := hG
    obtain rfl : l.length = i := hl
    subst ht
    show pre (ringS h (l ++ (t ++ r)) l.length t.length) s.val _ = _
    rw [ringS_append]
    simp [natS, Slice.whisker, Generator.src]

end Kirby.KL
