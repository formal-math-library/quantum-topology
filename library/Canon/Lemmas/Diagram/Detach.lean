/-
Cutting a pair out of a pairing: basic lemmas.
-/
import Canon.Diagram.Reidemeister

/-!
# Cutting a pair out of a pairing

A pairing of a type is an involution without fixed points.  The operation `Diagram.detach e a b`
makes `a` and `b` partners of each other and joins their former partners.  This file proves that
the result is again a pairing, computes its values, and treats two successive cuts.
-/

namespace Diagram

variable {α : Type*} [DecidableEq α]

/-- Cutting a pair out of an involution gives an involution. -/
theorem detach_detach {e : α → α} (h : ∀ x, e (e x) = x) (a b x : α) :
    detach e a b (detach e a b x) = x := by
  simp [detach, h (Equiv.swap a (e b) x)]

/-- Cutting a pair out of a map without fixed points gives a map without fixed points. -/
theorem detach_ne {e : α → α} (h : ∀ x, e x ≠ x) (a b x : α) : detach e a b x ≠ x := by
  intro hx
  apply h (Equiv.swap a (e b) x)
  have := congrArg (Equiv.swap a (e b)) hx
  simpa [detach] using this

/-- After the pair `a`, `b` is cut out, the partner of `b` is `a`. -/
theorem detach_right {e : α → α} (h : ∀ x, e x ≠ x) {a b : α} (hab : a ≠ b) :
    detach e a b b = a := by
  have h1 : Equiv.swap a (e b) b = b :=
    Equiv.swap_apply_of_ne_of_ne (Ne.symm hab) (Ne.symm (h b))
  simp [detach, h1]

/-- After the pair `a`, `b` is cut out, the partner of `a` is `b`. -/
theorem detach_left {e : α → α} (h2 : ∀ x, e (e x) = x) (h : ∀ x, e x ≠ x) {a b : α}
    (hab : a ≠ b) : detach e a b a = b := by
  have := detach_detach h2 a b b
  rwa [detach_right h hab] at this

/-- The former partners of `a` and `b` are partners after the pair `a`, `b` is cut out. -/
theorem detach_partner {e : α → α} (h2 : ∀ x, e (e x) = x) (h : ∀ x, e x ≠ x) {a b : α}
    (hab : a ≠ b) : detach e a b (e a) = e b := by
  have h1 : Equiv.swap a (e b) (e a) = e a := by
    apply Equiv.swap_apply_of_ne_of_ne (h a)
    intro hh
    apply hab
    rw [← h2 a, hh, h2]
  simp [detach, h1, h2]

/-- A pair that does not meet `a` and `b` stays a pair when `a`, `b` is cut out. -/
theorem detach_of_pair {e : α → α} (h2 : ∀ x, e (e x) = x) {a b g g' : α} (hg : e g = g')
    (h1 : g ≠ a) (h1' : g' ≠ a) (h3 : g ≠ b) (h4 : g' ≠ b) : detach e a b g = g' := by
  have hg' : e g' = g := by rw [← hg, h2]
  have a1 : Equiv.swap a (e b) g = g := by
    apply Equiv.swap_apply_of_ne_of_ne h1
    intro hh
    apply h4
    rw [← hg, hh, h2]
  have a2 : Equiv.swap a (e b) g' = g' := by
    apply Equiv.swap_apply_of_ne_of_ne h1'
    intro hh
    apply h3
    rw [← hg', hh, h2]
  simp [detach, a1, hg, a2]

/-- After two disjoint pairs are cut out of a pairing one after the other, only the four points
of these pairs have a partner among these four points. -/
theorem detach_detach_mem {e : α → α} (h2 : ∀ x, e (e x) = x) (h : ∀ x, e x ≠ x)
    {a b c d : α} (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) {x : α}
    (hx : detach (detach e a b) c d x = a ∨ detach (detach e a b) c d x = b ∨
      detach (detach e a b) c d x = c ∨ detach (detach e a b) c d x = d) :
    x = a ∨ x = b ∨ x = c ∨ x = d := by
  have i1 : ∀ x, detach e a b (detach e a b x) = x := detach_detach h2 a b
  have f1 : ∀ x, detach e a b x ≠ x := detach_ne h a b
  have i2 := detach_detach i1 c d
  have a1 : detach e a b a = b := detach_left h2 h hab
  have a1' : detach e a b b = a := detach_right h hab
  have b2 : detach (detach e a b) c d c = d := detach_left i1 f1 hcd
  have b2' : detach (detach e a b) c d d = c := detach_right f1 hcd
  have b1 : detach (detach e a b) c d a = b := detach_of_pair i1 a1 hac hbc had hbd
  have b1' : detach (detach e a b) c d b = a := detach_of_pair i1 a1' hbc hac hbd had
  rcases hx with hx | hx | hx | hx
  · right; left; rw [← i2 x, hx, b1]
  · left; rw [← i2 x, hx, b1']
  · right; right; right; rw [← i2 x, hx, b2]
  · right; right; left; rw [← i2 x, hx, b2']

end Diagram
