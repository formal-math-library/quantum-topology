import Canon.GaussDiagram.Based
import Canon.Lemmas.WKnot.GaussDiagram

/-!
# The word of a based Gauss diagram

A circle with a basepoint, cut open at the basepoint, is a long line. So a Gauss diagram on a
circle with a basepoint is the same as a Gauss diagram on a long line.

## Main definitions and results

* `ComplementaryLemmas.GaussWord.cutOpen`: the Gauss diagram on the line.
* `ComplementaryLemmas.GaussWord.bijective_cutOpen`.
-/

open List WKnot

namespace ComplementaryLemmas.GaussWord

variable (D : BasedGaussDiagram)

/-- The end of an arrow at a point of the circle. The arrow is named by its tail. -/
def letter (i : Fin (2 * D.arrows)) :
    (Fin (2 * D.arrows) × ℤˣ) ⊕ (Fin (2 * D.arrows) × ℤˣ) :=
  if D.isHead i then .inr (D.partner i, D.sign i) else .inl (i, D.sign i)

/-- The Gauss diagram on a long line. -/
def cutOpen : LongGaussDiagram := .ofWord (ofFn (letter D))

variable {D}

theorem letter_eq_inl {i : Fin (2 * D.arrows)} {a : Fin (2 * D.arrows) × ℤˣ} :
    letter D i = .inl a ↔ D.isHead i = false ∧ (i, D.sign i) = a := by
  unfold letter
  split <;> simp_all

theorem letter_eq_inr {i : Fin (2 * D.arrows)} {a : Fin (2 * D.arrows) × ℤˣ} :
    letter D i = .inr a ↔ D.isHead i = true ∧ (D.partner i, D.sign i) = a := by
  unfold letter
  split <;> simp_all

theorem letter_partner (i : Fin (2 * D.arrows)) : letter D (D.partner i) = (letter D i).swap := by
  unfold letter
  rw [D.isHead_partner, D.partner_partner, D.sign_partner]
  cases D.isHead i <;> rfl

theorem letter_injective : Function.Injective (letter D) := by
  intro i j h
  cases hi : letter D i with
  | inl a =>
    exact congrArg Prod.fst ((letter_eq_inl.1 hi).2.trans (letter_eq_inl.1 (h ▸ hi)).2.symm)
  | inr a =>
    have h' := congrArg Prod.fst
      ((letter_eq_inr.1 hi).2.trans (letter_eq_inr.1 (h ▸ hi)).2.symm)
    rw [← D.partner_partner i, ← D.partner_partner j]
    exact congrArg D.partner h'

theorem valid_letters : Valid (ofFn (letter D)) := by
  have h := nodup_ofFn.2 (letter_injective (D := D))
  refine ⟨h.filterMap fun x y a hx hy => ?_, (perm_ext_iff_of_nodup
    (h.filterMap fun x y a hx hy => ?_) (h.filterMap fun x y a hx hy => ?_)).2 fun a => ?_⟩
  any_goals cases x <;> cases y <;> simp_all
  refine (mem_heads.trans ?_).trans mem_tails.symm
  rw [mem_ofFn, mem_ofFn]
  constructor
  all_goals
    rintro ⟨i, hi⟩
    exact ⟨D.partner i, by rw [letter_partner, hi]; rfl⟩

theorem word_cutOpen : (cutOpen D).word = renumberSigned (ofFn (letter D)) :=
  LongGaussDiagram.word_ofWord valid_letters

theorem map_swap {α β : Type*} (f : α → β) (x : α ⊕ α) :
    Sum.map f f x.swap = (Sum.map f f x).swap := by
  cases x <;> rfl

/-- Different based Gauss diagrams give different Gauss diagrams on the line. -/
theorem cutOpen_injective : Function.Injective cutOpen := by
  intro D D' h
  have hw := congrArg LongGaussDiagram.word h
  rw [word_cutOpen, word_cutOpen, renumberSigned_eq_map, renumberSigned_eq_map, map_ofFn,
    map_ofFn] at hw
  have hi := renumberSigned_injOn (valid_letters (D := D'))
  obtain ⟨n, p, b, s, h1, h2, h3⟩ := D
  obtain ⟨n', p', b', s', h1', h2', h3'⟩ := D'
  obtain rfl : n = n' := by simpa using congrArg length hw
  have hx := fun i => congrFun (ofFn_injective hw) i
  have hb : b = b' := funext fun i => by
    simpa [letter, apply_ite] using congrArg Sum.isRight (hx i)
  have hs : s = s' := funext fun i => by
    simpa [letter, apply_ite] using congrArg (fun x => (arrowOf x).2) (hx i)
  have hp : p = p' := funext fun i => by
    have hl := letter_partner (D := ⟨n, p, b, s, h1, h2, h3⟩) i
    have hl' := letter_partner (D := ⟨n, p', b', s', h1', h2', h3'⟩) i
    refine letter_injective (Eq.trans ?_ hl'.symm)
    refine map_letter_injOn hi (mem_ofFn.2 ⟨_, rfl⟩) (mem_ofFn.2 ⟨_, hl'⟩) ?_
    exact (hx (p i)).symm.trans ((congrArg (Sum.map _ _) hl).trans ((map_swap _ _).trans
      ((congrArg Sum.swap (hx i)).trans (map_swap _ _).symm)))
  subst hb hs hp
  rfl

/-- Every Gauss diagram on the line is obtained. -/
theorem cutOpen_surjective : Function.Surjective cutOpen := by
  intro G
  have hv := G.valid_word
  obtain ⟨n, x, hx⟩ : ∃ n, ∃ x : Fin (2 * n) → (ℕ × ℤˣ) ⊕ (ℕ × ℤˣ), ofFn x = G.word := by
    have h := (perm_tails_heads G.word).length_eq
    rw [length_append, length_map, length_map, hv.2.length_eq, ← two_mul] at h
    exact ⟨_, fun i => G.word.get (i.cast h.symm), (ofFn_congr h _).symm.trans (ofFn_get _)⟩
  have hx' := hx ▸ hv
  have hi := nodup_ofFn.1 hx'.nodup
  have hp (i) : ∃ j, x j = (x i).swap := by
    refine mem_ofFn.1 ?_
    have := (mem_ofFn (f := x)).2 ⟨i, rfl⟩
    revert this
    cases x i with
    | inl a => exact hx'.inr_mem_iff.2
    | inr a => exact hx'.inr_mem_iff.1
  choose p hp using hp
  let D : BasedGaussDiagram :=
    { arrows := n
      partner := p
      isHead i := (x i).isRight
      sign i := (arrowOf (x i)).2
      partner_partner i := hi (by rw [hp, hp, Sum.swap_swap])
      isHead_partner i := by rw [hp]; cases x i <;> rfl
      sign_partner i := by rw [hp]; cases x i <;> rfl }
  let f (a : Fin (2 * n) × ℤˣ) : ℕ × ℤˣ := ((arrowOf (x a.1)).1, a.2)
  have hf : (ofFn (letter D)).map (Sum.map f f) = G.word := by
    rw [← hx, map_ofFn]
    congr 1
    ext1 i
    change Sum.map f f (letter D i) = x i
    cases hxi : x i with
    | inl a => simp [letter, D, f, hxi, arrowOf]
    | inr a => simp [letter, D, f, hxi, hp, arrowOf]
  refine ⟨D, ?_⟩
  rw [cutOpen, ← LongGaussDiagram.ofWord_map f (fun _ => rfl) _ ?_, hf,
    LongGaussDiagram.ofWord_word]
  intro a ha b hb hab
  rw [valid_letters.mem_arrows_iff, WKnot.mem_tails, mem_ofFn] at ha hb
  obtain ⟨i, ha⟩ := ha
  obtain ⟨j, hb⟩ := hb
  obtain ⟨hi', rfl⟩ := letter_eq_inl.1 ha
  obtain ⟨hj', rfl⟩ := letter_eq_inl.1 hb
  have hij : arrowOf (x i) = arrowOf (x j) := hab
  have : i = j := hi (by
    change (x i).isRight = false at hi'
    change (x j).isRight = false at hj'
    revert hi' hj' hij
    cases x i <;> cases x j <;> simp [arrowOf])
  rw [this]

/-- A Gauss diagram on a circle with a basepoint is the same as one on a long line. -/
theorem bijective_cutOpen : Function.Bijective cutOpen := ⟨cutOpen_injective, cutOpen_surjective⟩

end ComplementaryLemmas.GaussWord
