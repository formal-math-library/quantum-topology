/-
The check of the equations and gradings of listed tables for two words of a window.
-/
import Canon.Lemmas.BorderedKnot.Duality.DD.FastEq
import Canon.Lemmas.BorderedKnot.Duality.DD.WordModel

/-!
# Checking listed tables

Lists of terms for the five tables of two words of a window give a certificate of their equations
when a fast check in the window succeeds.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `BorderedKnot.DDWindow.wordTable`: the table of a list of terms between two words.
* `BorderedKnot.DDWindow.checkEquations`, `BorderedKnot.DDWindow.checkGradings`: the checks.

## Main results

* `BorderedKnot.DDWindow.isCertificate_wordTable`: the certificate.
-/

namespace BorderedKnot.DDWindow

variable {w : ℕ} {up : List Bool} {st st' : List Cross}

/-- The table of a list of terms from `sG` to `sH`, for the directions `up` above; `st` gives
those below. -/
def wordTable (w : ℕ) (up : List Bool) (st sG sH : List Cross) (L : List Entry) : Tab :=
  selectTab w (upBelowAll w st up) (up.map fun b => !b) (gensOf w sG) (gensOf w sH) L

/-- The five equations of listed tables, checked fast. -/
noncomputable def checkEquations (w : ℕ) (up : List Bool) (st st' : List Cross)
    (f a b c e : List Entry) : Bool :=
  let upA := upBelowAll w st up
  let upB := up.map fun b => !b
  let G := gensOf w st
  let H := gensOf w st'
  let T := Kernel.selectTab w upA upB
  Kernel.certifies w upA upB G H (Kernel.crossTab w up st) (Kernel.crossTab w up st')
    (T G H f) (T G G a) (T G H b) (T H G c) (T H H e)

/-- The degrees of listed tables, checked fast. -/
noncomputable def checkGradings (w : ℕ) (up : List Bool) (st st' : List Cross)
    (f a b c e : List Entry) : Bool :=
  let T := Kernel.selectTab w (upBelowAll w st up) (up.map fun b => !b)
  let G := gensOf w st
  let H := gensOf w st'
  isGradedTab w up st st' 1 0 (-1) G H (T G H f) && isGradedTab w up st st 1 1 1 G G (T G G a) &&
    isGradedTab w up st st' 1 0 1 G H (T G H b) && isGradedTab w up st' st 0 1 1 H G (T H G c) &&
    isGradedTab w up st' st' 0 0 1 H H (T H H e)

/-- Listed tables that pass the check of the equations are a certificate. -/
theorem isCertificate_wordTable {f a b c e : List Entry}
    (hA : upBelowAll w st' up = upBelowAll w st up)
    (h : checkEquations w up st st' f a b c e = true) :
    IsCertificate w (upBelowAll w st up) (up.map fun b => !b) (gensOf w st) (gensOf w st')
      (crossTab w up st) (crossTab w up st') (wordTable w up st st st' f)
      (wordTable w up st st st a) (wordTable w up st st st' b) (wordTable w up st st' st c)
      (wordTable w up st st' st' e) := by
  simp only [checkEquations, Kernel.crossTab_eq, Kernel.selectTab_eq] at h
  exact isCertificate_of_certifies h (isTab_crossTab up st) (hA ▸ isTab_crossTab up st')
    ⟨isTab_selectTab .., isFreeTab_selectTab ..⟩ ⟨isTab_selectTab .., isFreeTab_selectTab ..⟩
    ⟨isTab_selectTab .., isFreeTab_selectTab ..⟩ ⟨isTab_selectTab .., isFreeTab_selectTab ..⟩
    ⟨isTab_selectTab .., isFreeTab_selectTab ..⟩

/-- The degrees of listed tables that pass the check. -/
theorem isGradedTab_wordTable {f a b c e : List Entry}
    (h : checkGradings w up st st' f a b c e = true) :
    isGradedTab w up st st' 1 0 (-1) (gensOf w st) (gensOf w st')
        (wordTable w up st st st' f) = true ∧
      isGradedTab w up st st 1 1 1 (gensOf w st) (gensOf w st)
        (wordTable w up st st st a) = true ∧
      isGradedTab w up st st' 1 0 1 (gensOf w st) (gensOf w st')
        (wordTable w up st st st' b) = true ∧
      isGradedTab w up st' st 0 1 1 (gensOf w st') (gensOf w st)
        (wordTable w up st st' st c) = true ∧
      isGradedTab w up st' st' 0 0 1 (gensOf w st') (gensOf w st')
        (wordTable w up st st' st' e) = true := by
  simpa only [checkGradings, wordTable, Kernel.selectTab_eq, Bool.and_eq_true, and_assoc] using h

end BorderedKnot.DDWindow
