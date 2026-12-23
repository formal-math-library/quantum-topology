/-
Twice the value of a triply periodic domain at a point.
-/
import Canon.HeegaardFloer.TwoHandleTriple
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.ChernPairing

/-!
# Values of triply periodic domains

Twice the value at a point off the circles is an even linear function on the triply periodic domains
of a triple-diagram.  So it has the properties of the first Chern class of a `Spin^c` structure when
the intersection form is zero.

## Main definitions and results

* `FloerAnalysis.twiceValue`: twice the value at a point.
* `FloerAnalysis.twiceValue_properties`: its properties.
-/

open Set

noncomputable section

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b c : Fin d → Circle → S} {z q : S} {P : S → ℤ}

open Classical in
/-- Twice the value at the point `q` of a triply periodic domain, and zero for other functions. -/
def twiceValue (a b c : Fin d → Circle → S) (z q : S) (P : S → ℤ) : ℤ :=
  if IsTriplyPeriodicDomain a b c z P then 2 * P q else 0

theorem twiceValue_apply (hP : IsTriplyPeriodicDomain a b c z P) :
    twiceValue a b c z q P = 2 * P q :=
  if_pos hP

/-- **Twice the value** is additive and depends on the values off the circles alone, and it is even,
like the intersection numbers where the second and the third family do not meet in homology. -/
theorem twiceValue_properties (h : ∀ i j, algebraicIntersection (b i) (c j) = 0)
    (hq : q ∈ offTriple a b c) :
    (∀ P, ¬ IsTriplyPeriodicDomain a b c z P → twiceValue a b c z q P = 0) ∧
      (∀ P Q, IsTriplyPeriodicDomain a b c z P → IsTriplyPeriodicDomain a b c z Q →
        twiceValue a b c z q (P + Q) = twiceValue a b c z q P + twiceValue a b c z q Q) ∧
      (∀ P Q, IsTriplyPeriodicDomain a b c z P → IsTriplyPeriodicDomain a b c z Q →
        EqOn P Q (offTriple a b c) → twiceValue a b c z q P = twiceValue a b c z q Q) ∧
      ∀ P r, HasIntersectionPairing a b c z P P r → Even (twiceValue a b c z q P - r) := by
  refine ⟨fun P hP => if_neg hP, fun P Q hP hQ => ?_, fun P Q hP hQ e => ?_, ?_⟩
  · rw [twiceValue_apply hP, twiceValue_apply hQ, twiceValue_apply (hP.add hQ), Pi.add_apply,
      mul_add]
  · rw [twiceValue_apply hP, twiceValue_apply hQ, e hq]
  · rintro P _ ⟨ja, jb, jc, -, -, -, hP, -, rfl⟩
    simp [twiceValue_apply ⟨ja, jb, jc, hP⟩, h]

end FloerAnalysis
