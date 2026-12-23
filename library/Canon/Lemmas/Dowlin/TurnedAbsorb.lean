/-
Absorbing a block at its chosen diagonal keeps a grid graded turned.
-/
import Canon.Lemmas.Dowlin.GridEval
import Canon.Lemmas.Dowlin.TurnedGrading

/-!
# Absorbing a block of a graded turned grid

Absorbing a block at the choice of the given degrees (`Dowlin.BlockGrid.absorb`) keeps a grid
graded turned, with the same degrees and constant (`Dowlin.BlockGrid.IsGradedTurned.absorb`),
and keeps the weights at which all blocks are evaluated
(`Dowlin.BlockGrid.halfWeight_absorb`).
-/

open Finset Function Grid MvPolynomial

attribute [local instance] MvPolynomial.invertibleTwo

namespace Dowlin

namespace BlockGrid

section Value

variable {A : Type} [CommRing A] [Invertible (2 : A)] {n k : ℕ} (G : BlockGrid A n k)

/-- The weights with every block evaluated at half the slope of the other choice. -/
def halfWeight (c : Fin k → Bool) : Fin n × Fin n → A :=
  G.weightAt (RingHom.id A) G.mid c fun i => ⅟2 * G.slope i (!c i)

/-- Without blocks these are the weights. -/
theorem halfWeight_zero (G : BlockGrid A n 0) (c : Fin 0 → Bool) : G.halfWeight c = G.weight := by
  simp [halfWeight, weightAt]

/-- Absorbing a block keeps the evaluated weights. -/
theorem halfWeight_absorb (G : BlockGrid A n (k + 1)) (j : Fin (k + 1)) (c : Fin (k + 1) → Bool) :
    (G.absorb j (c j)).halfWeight (c ∘ j.succAbove) = G.halfWeight c := by
  funext x
  simp only [halfWeight, weightAt, Pi.mul_apply, Finset.prod_apply, comp_apply, RingHom.id_apply,
    Fin.prod_univ_succAbove _ j, absorb_point, mid_absorb, slope_absorb]
  simp only [absorb, Pi.mul_apply]
  ring

end Value

namespace IsGradedTurned

variable {σ : Type} {n k : ℕ} {G : BlockGrid (MvPolynomial σ ℚ) n (k + 1)}
  {o : Fin (k + 1) → Bool} {d : Fin n × Fin n → ℕ}
  {g : (Fin (k + 1) → Bool) → Equiv.Perm (Fin n) → ℤ} {e : ℤ}
  (h : G.IsGradedTurned o d g e) (j : Fin (k + 1))

include h

/-- The degrees of a choice after absorbing a block at its given diagonal. -/
theorem turnDegree_absorb (c : Fin k → Bool) :
    (G.absorb j (o j)).turnDegree d c = G.turnDegree d (j.insertNth (o j) c) := by
  funext p
  by_cases hp : (G.absorb j (o j)).InBlock p
  · obtain ⟨i, h1, h2⟩ := hp
    rw [(G.absorb j (o j)).turnDegree_of_mem d h1 h2 c, G.turnDegree_of_mem d (j := j.succAbove i)
      h1 h2, Fin.insertNth_apply_succAbove]
    rfl
  · rw [(G.absorb j (o j)).turnDegree_of_notInBlock d hp]
    by_cases hB : G.InBlock p
    · obtain ⟨t, ht⟩ := hB
      obtain rfl : t = j := by
        by_contra hne
        obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hne
        exact hp ⟨i, ht⟩
      have ho := congrFun h.orient p
      rw [G.turnDegree_of_mem d ht.1 ht.2] at ho
      rw [G.turnDegree_of_mem d ht.1 ht.2, Fin.insertNth_apply_same]
      exact ho.symm
    · rw [G.turnDegree_of_notInBlock d hB]

/-- **Absorbing a block at its given diagonal keeps a grid graded turned.** -/
theorem absorb : (G.absorb j (o j)).IsGradedTurned (o ∘ j.succAbove) d
    (fun c => g (j.insertNth (o j) c)) e where
  turned := ⟨h.turned.crossingless, isInterior_absorb j (o j) h.turned.interior,
    fun i => h.turned.turn (j.succAbove i)⟩
  orient := by
    have hins : (j.insertNth (o j) (o ∘ j.succAbove) : Fin (k + 1) → Bool) = o :=
      Fin.insertNth_self_removeNth j o
    rw [h.turnDegree_absorb j, hins, h.orient]
  homogeneous p hp := by
    show (G.weight p * cornerWeight (G.point j)
      (choiceValues (o j) (G.mid j) (⅟2 * G.slope j (!(o j)))) p).IsHomogeneous (d p)
    by_cases hB : G.InBlock p
    · obtain ⟨t, ht⟩ := hB
      obtain rfl : t = j := by
        by_contra hne
        obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hne
        exact hp ⟨i, ht⟩
      rw [G.weight_eq_one t ht.1 ht.2, one_mul, ← congrFun h.orient p,
        G.turnDegree_of_mem d ht.1 ht.2]
      have hm := h.isHomogeneous_mid t
      have hs : ∀ v, (⅟2 * G.slope t v).IsHomogeneous 1 := fun v => by
        rw [invOf_two_eq_C]
        simpa using (isHomogeneous_C σ _).mul (h.isHomogeneous_slope t v)
      have hc := predCircle_ne G.two_le (G.point t).1
      have hr := predCircle_ne G.two_le (G.point t).2
      obtain ⟨p1, p2⟩ := p
      obtain ⟨h1, h2⟩ := ht
      simp only [pointCols, pointRows, mem_insert, mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> cases o t <;>
        simp [diagonalPair, cornerWeight, choiceValues, Prod.ext_iff, hc, hr, hc.symm,
          hr.symm] <;>
        first
          | exact isHomogeneous_one σ ℚ
          | exact hm.add (hs _)
          | exact hm.sub (hs _)
    · rw [cornerWeight_eq_one _ (not_and_or.1 fun ht => hB ⟨j, ht⟩), mul_one]
      exact h.homogeneous p hB
  grading c x := by rw [h.turnDegree_absorb j, h.grading]

end IsGradedTurned

end BlockGrid

end Dowlin
