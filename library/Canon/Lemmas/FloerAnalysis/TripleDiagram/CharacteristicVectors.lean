/-
Characteristic vectors of the four-manifold of a triple-diagram.
-/
import Canon.FloerAnalysis.Naturality.TriangleStep.Admissible
import Canon.Lemmas.FloerAnalysis.TripleDiagram.PeriodicValues

/-!
# Characteristic vectors

A characteristic vector of the four-manifold of a triple-diagram is an additive function, and its
opposite is the first Chern class of the conjugate `Spin^c` structure.

## Main definitions

* `FloerAnalysis.CharacteristicVector.ofPairing`: additive even functions, when the second and the
  third family do not meet in homology.
* `FloerAnalysis.CharacteristicVector.twiceAt`: for these, twice the value at a point.
* `FloerAnalysis.CharacteristicVector.neg`: the opposite vector.

## Main results

* `FloerAnalysis.CharacteristicVector.map_zero`, `map_neg`: additivity.
-/

open Set HeegaardFloer

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b c : Fin d → Circle → S} {z : S}

/-- The domain zero is triply periodic. -/
theorem isTriplyPeriodicDomain_zero : IsTriplyPeriodicDomain a b c z 0 :=
  ⟨0, 0, 0, fun _ _ _ _ => rfl, rfl, fun _ _ _ => .of_forall fun _ => sub_self _,
    fun _ _ _ => .of_forall fun _ => sub_self _, fun _ _ _ => .of_forall fun _ => sub_self _⟩

namespace CharacteristicVector

variable (K : CharacteristicVector a b c z)

/-- The value of the domain zero. -/
theorem map_zero : K 0 = 0 := by
  simpa using K.map_add 0 0 isTriplyPeriodicDomain_zero isTriplyPeriodicDomain_zero

/-- The value of an opposite domain. -/
theorem map_neg {P : S → ℤ} (hP : IsTriplyPeriodicDomain a b c z P) : K (-P) = -K P := by
  have h := K.map_add P (-P) hP hP.neg
  rw [add_neg_cancel, K.map_zero] at h
  omega

/-- **The opposite vector**, which is the first Chern class of the conjugate structure. -/
def neg : CharacteristicVector a b c z where
  toFun P := -K P
  eq_zero P hP := by rw [K.eq_zero P hP, neg_zero]
  map_add P Q hP hQ := by rw [K.map_add P Q hP hQ, neg_add]
  congr P Q hP hQ h := by rw [K.congr P Q hP hQ h]
  even_sub P q h := by
    rw [Int.even_sub, even_neg]
    exact Int.even_sub.1 (K.even_sub P q h)

/-- Additive functions with even values, where the second and the third family do not meet in
homology. -/
def ofPairing (h : ∀ i j, algebraicIntersection (b i) (c j) = 0) (k : (S → ℤ) → ℤ)
    (h0 : ∀ P, ¬ IsTriplyPeriodicDomain a b c z P → k P = 0)
    (hadd : ∀ P Q, IsTriplyPeriodicDomain a b c z P → IsTriplyPeriodicDomain a b c z Q →
      k (P + Q) = k P + k Q)
    (hcongr : ∀ P Q, IsTriplyPeriodicDomain a b c z P → IsTriplyPeriodicDomain a b c z Q →
      EqOn P Q (offTriple a b c) → k P = k Q)
    (heven : ∀ P, IsTriplyPeriodicDomain a b c z P → Even (k P)) :
    CharacteristicVector a b c z where
  toFun := k
  eq_zero := h0
  map_add := hadd
  congr := hcongr
  even_sub := by
    rintro P _ ⟨ja, jb, jc, -, -, -, hP, -, rfl⟩
    simpa [h] using heven P ⟨ja, jb, jc, hP⟩

/-- Twice the value at a point off the circles, where the second and the third family do not meet in
homology. -/
noncomputable def twiceAt (h : ∀ i j, algebraicIntersection (b i) (c j) = 0) {q : S}
    (hq : q ∈ offTriple a b c) : CharacteristicVector a b c z where
  toFun := twiceValue a b c z q
  eq_zero := (twiceValue_properties h hq).1
  map_add := (twiceValue_properties h hq).2.1
  congr := (twiceValue_properties h hq).2.2.1
  even_sub := (twiceValue_properties h hq).2.2.2

/-- Its values. -/
theorem twiceAt_apply (h : ∀ i j, algebraicIntersection (b i) (c j) = 0) {q : S}
    (hq : q ∈ offTriple a b c) {P : S → ℤ} (hP : IsTriplyPeriodicDomain a b c z P) :
    twiceAt (z := z) h hq P = 2 * P q :=
  twiceValue_apply hP

end CharacteristicVector

end FloerAnalysis
