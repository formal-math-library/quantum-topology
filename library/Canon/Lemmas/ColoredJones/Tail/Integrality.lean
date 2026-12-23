/-
The series of a weight of the coloured vertex sum is a polynomial.
-/
import Canon.Lemmas.ColoredJones.Tail.VertexSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin

/-!
# The weights of the coloured vertex sum are polynomials

The series of a weight is written with one factor for every dart and one for every crossing.  An
orientation of the diagram moves one factor of every arc to its other end, and this leaves at
each crossing a product of two Gaussian binomials and a `q`-Pochhammer symbol: a crossing absorbs
the binomials of the arcs that enter it.

## Main results

* `Diagram.PD.exists_coe_qPochhammerSelf_quot`: Gaussian binomials are polynomials.
* `Diagram.PD.exists_coe_eq_vertexSeries`: the series of a weight is a polynomial.
-/

open Finset PowerSeries

namespace Diagram

namespace PD

/-- The next `q`-Pochhammer symbol. -/
theorem qPochhammerSelf_X_succ (n : ℕ) :
    qPochhammerSelf (X : PowerSeries ℤ) (n + 1) = qPochhammerSelf X n * (1 - X ^ (n + 1)) :=
  prod_Icc_succ_top (Nat.le_add_left 1 n) _

/-- The `q`-Pochhammer symbol is a polynomial. -/
theorem qPochhammerSelf_X_mem_range (n : ℕ) :
    qPochhammerSelf (X : PowerSeries ℤ) n ∈
      (Polynomial.coeToPowerSeries.ringHom (R := ℤ)).range :=
  ⟨qPochhammerSelf Polynomial.X n, by simp [qPochhammerSelf, map_prod]⟩

/-- Gaussian binomials are polynomials. -/
theorem exists_coe_qPochhammerSelf_quot (a b : ℕ) :
    qPochhammerSelf (X : PowerSeries ℤ) (a + b) * invOfUnit (qPochhammerSelf X a) 1 *
        invOfUnit (qPochhammerSelf X b) 1 ∈
      (Polynomial.coeToPowerSeries.ringHom (R := ℤ)).range := by
  have h0 : invOfUnit (qPochhammerSelf (X : PowerSeries ℤ) 0) 1 = 1 := by
    simpa [qPochhammerSelf] using qPochhammerSelf_X_mul_invOfUnit 0
  induction h : a + b generalizing a b with
  | zero =>
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    rw [qPochhammerSelf_X_mul_invOfUnit, one_mul, h0]
    exact one_mem _
  | succ n ih =>
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha
      obtain rfl : b = n + 1 := by omega
      rw [h0, mul_one, qPochhammerSelf_X_mul_invOfUnit]
      exact one_mem _
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb
      obtain rfl : a = n + 1 := by omega
      rw [h0, mul_one, qPochhammerSelf_X_mul_invOfUnit]
      exact one_mem _
    obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    have h1 := ih a (b + 1) (by omega)
    have h2 := ih (a + 1) b (by omega)
    have hinv : ∀ m : ℕ, invOfUnit (qPochhammerSelf (X : PowerSeries ℤ) m) 1 =
        invOfUnit (qPochhammerSelf X (m + 1)) 1 * (1 - X ^ (m + 1)) := by
      intro m
      calc invOfUnit (qPochhammerSelf (X : PowerSeries ℤ) m) 1
          = invOfUnit (qPochhammerSelf X m) 1 *
              (qPochhammerSelf X (m + 1) * invOfUnit (qPochhammerSelf X (m + 1)) 1) := by
            rw [qPochhammerSelf_X_mul_invOfUnit, mul_one]
        _ = (qPochhammerSelf X m * invOfUnit (qPochhammerSelf X m) 1) *
              (invOfUnit (qPochhammerSelf X (m + 1)) 1 * (1 - X ^ (m + 1))) := by
            rw [qPochhammerSelf_X_succ]; ring
        _ = _ := by rw [qPochhammerSelf_X_mul_invOfUnit, one_mul]
    have hkey : qPochhammerSelf (X : PowerSeries ℤ) (n + 1) *
          invOfUnit (qPochhammerSelf X (a + 1)) 1 * invOfUnit (qPochhammerSelf X (b + 1)) 1 =
        qPochhammerSelf X n * invOfUnit (qPochhammerSelf X a) 1 *
            invOfUnit (qPochhammerSelf X (b + 1)) 1 +
          X ^ (a + 1) * (qPochhammerSelf X n * invOfUnit (qPochhammerSelf X (a + 1)) 1 *
            invOfUnit (qPochhammerSelf X b) 1) := by
      rw [hinv a, hinv b, qPochhammerSelf_X_succ, show n + 1 = (a + 1) + (b + 1) by omega,
        pow_add]
      ring
    rw [hkey]
    have hX : (X : PowerSeries ℤ) ∈ (Polynomial.coeToPowerSeries.ringHom (R := ℤ)).range :=
      ⟨Polynomial.X, Polynomial.coe_X⟩
    exact add_mem h1 (mul_mem (pow_mem hX _) h2)

variable (D : PD)

/-- The factor of a dart after one factor of each arc has been moved along the orientation. -/
noncomputable def orientedFactor (o : D.Orientation) (N : ℕ) (m : D.Dart → ℕ) (d : D.Dart) :
    PowerSeries ℤ :=
  if D.isOver d then
    if o.out d then invOfUnit (qPochhammerSelf X (m d)) 1 else qPochhammerSelf X (N - m d)
  else if o.out d then invOfUnit (qPochhammerSelf X (N - m d)) 1 else qPochhammerSelf X (m d)

/-- The series of a weight is the product of the oriented factors. -/
theorem vertexSeries_eq_prod_orientedFactor (o : D.Orientation) {N : ℕ} {m : D.Dart → ℕ}
    (hm : ∀ d, m d + m (D.edge d) = N) :
    D.vertexSeries N m = ∏ c, ((∏ i : ZMod 4, D.orientedFactor o N m (c, i)) *
      invOfUnit (qPochhammerSelf X (D.underSum m c - N)) 1) := by
  classical
  let C : D.Dart → PowerSeries ℤ := fun d =>
    if o.out d then qPochhammerSelf X (m d) else invOfUnit (qPochhammerSelf X (N - m d)) 1
  have hA : ∀ d, (if D.isOver d = false then
      qPochhammerSelf X (m d) * invOfUnit (qPochhammerSelf X (N - m d)) 1 else 1) =
      D.orientedFactor o N m d * C d := by
    intro d
    have e1 := qPochhammerSelf_X_mul_invOfUnit (m d)
    have e2 := qPochhammerSelf_X_mul_invOfUnit (N - m d)
    simp only [orientedFactor, C]
    cases D.isOver d <;> cases o.out d <;> simp [mul_comm] <;> simp_all
  have hC : ∏ d, C d = 1 := by
    simp only [C]
    rw [prod_ite]
    have hin : ∏ d ∈ univ.filter (fun d => ¬ o.out d = true),
        invOfUnit (qPochhammerSelf (X : PowerSeries ℤ) (N - m d)) 1 =
        ∏ d ∈ univ.filter (fun d => o.out d = true),
          invOfUnit (qPochhammerSelf (X : PowerSeries ℤ) (m d)) 1 := by
      refine prod_nbij' D.edge D.edge ?_ ?_ (fun d _ => D.edge_edge d)
        (fun d _ => D.edge_edge d) (fun d _ => ?_)
      · intro d hd
        simp_all [o.out_edge]
      · intro d hd
        simp_all [o.out_edge]
      · have := hm d
        rw [show N - m d = m (D.edge d) by omega]
    rw [hin, ← prod_mul_distrib]
    exact prod_eq_one fun d _ => qPochhammerSelf_X_mul_invOfUnit _
  rw [vertexSeries, underDarts, prod_filter, prod_congr rfl fun d _ => hA d, prod_mul_distrib, hC,
    mul_one, Fintype.prod_prod_type, prod_mul_distrib]

/-- At each crossing some dart is under and enters it. -/
theorem exists_under_entering (o : D.Orientation) (c : D.Crossing) :
    ∃ i : ZMod 4, D.isOver (c, i) = false ∧ o.out (c, i) = false := by
  have key : ∀ f g : ZMod 4 → Bool, (∀ j, f (j + 1) = !f j) → (∀ j, g (j + 2) = !g j) →
      ∃ i, f i = false ∧ g i = false := by decide
  exact key (fun j => D.isOver (c, j)) (fun j => o.out (c, j)) (D.isOver_rot c)
    fun j => o.out_opp (c, j)

/-- **The series of a weight of the vertex sum is a polynomial**, for an oriented diagram. -/
theorem exists_coe_eq_vertexSeries (o : D.Orientation) {N : ℕ} {m : D.Dart → ℕ}
    (hm : m ∈ D.vertexStates N) : ∃ p : Polynomial ℤ, (p : PowerSeries ℤ) = D.vertexSeries N m := by
  obtain ⟨hedge, hsum, hunder⟩ := D.mem_vertexStates.1 hm
  suffices h : D.vertexSeries N m ∈ (Polynomial.coeToPowerSeries.ringHom (R := ℤ)).range from h
  rw [D.vertexSeries_eq_prod_orientedFactor o hedge]
  refine Subring.prod_mem _ fun c _ => ?_
  obtain ⟨i, hi, hi'⟩ := D.exists_under_entering o c
  have hle : ∀ j, m (c, j) ≤ N := fun j => by have := hedge (c, j); omega
  have h1 : D.isOver (c, i + 1) = true := by simp [D.isOver_rot, hi]
  have h2 : D.isOver (c, i + 2) = false := by
    rw [show i + 2 = i + 1 + 1 by ring, D.isOver_rot, h1]; rfl
  have h3 : D.isOver (c, i + 3) = true := by
    rw [show i + 3 = i + 2 + 1 by ring, D.isOver_rot, h2]; rfl
  have h2' : o.out (c, i + 2) = true := by
    have := o.out_opp (c, i); simpa [opp, hi'] using this
  have hsplit : ∀ {M : Type} [AddCommMonoid M] (f : ZMod 4 → M),
      ∑ j, f j = f i + f (i + 1) + f (i + 2) + f (i + 3) := by
    intro M _ f
    rw [← Equiv.sum_comp (Equiv.addLeft i) f]
    simp only [Equiv.coe_addLeft]
    exact (Fin.sum_univ_four fun j : ZMod 4 => f (i + j)).trans
      (congrArg (fun z => f z + f (i + 1) + f (i + 2) + f (i + 3)) (add_zero i))
  have hU : D.underSum m c = m (c, i) + m (c, i + 2) := by
    rw [underSum, hsplit]; simp [hi, h1, h2, h3]
  have hT := hsum c
  rw [hsplit] at hT
  have hk := hunder c
  have hprod : ∏ j, D.orientedFactor o N m (c, j) =
      D.orientedFactor o N m (c, i) * D.orientedFactor o N m (c, i + 1) *
        D.orientedFactor o N m (c, i + 2) * D.orientedFactor o N m (c, i + 3) := by
    rw [← Equiv.prod_comp (Equiv.addLeft i) (fun j => D.orientedFactor o N m (c, j))]
    simp only [Equiv.coe_addLeft]
    exact (Fin.prod_univ_four fun j : ZMod 4 => D.orientedFactor o N m (c, i + j)).trans
      (congrArg (fun z => D.orientedFactor o N m (c, z) * D.orientedFactor o N m (c, i + 1) *
        D.orientedFactor o N m (c, i + 2) * D.orientedFactor o N m (c, i + 3)) (add_zero i))
  rw [hprod, hU]
  rw [hU] at hk
  -- `u`, `v`: the entering and leaving over dart; `k`: the transfer
  obtain ⟨u, v, huv, huo, hvo, hou, hov⟩ : ∃ u v : ZMod 4,
      m (c, u) + m (c, v) = m (c, i + 1) + m (c, i + 3) ∧
      D.isOver (c, u) = true ∧ D.isOver (c, v) = true ∧
      o.out (c, u) = false ∧ o.out (c, v) = true ∧ (D.orientedFactor o N m (c, i + 1) *
        D.orientedFactor o N m (c, i + 3) =
        D.orientedFactor o N m (c, u) * D.orientedFactor o N m (c, v)) := by
    have e := o.out_opp (c, i + 1)
    rw [show D.opp (c, i + 1) = (c, i + 3) by simp [opp]; ring] at e
    cases ho : o.out (c, i + 1)
    · exact ⟨i + 1, i + 3, rfl, h1, h3, ho, by simp [e, ho], rfl⟩
    · exact ⟨i + 3, i + 1, add_comm _ _, h3, h1, by simp [e, ho], ho, mul_comm _ _⟩
  obtain ⟨k, hk'⟩ : ∃ k, m (c, i) + m (c, i + 2) - N = k := ⟨_, rfl⟩
  rw [show D.orientedFactor o N m (c, i) * D.orientedFactor o N m (c, i + 1) *
      D.orientedFactor o N m (c, i + 2) * D.orientedFactor o N m (c, i + 3) =
      D.orientedFactor o N m (c, i) * D.orientedFactor o N m (c, i + 2) *
        (D.orientedFactor o N m (c, i + 1) * D.orientedFactor o N m (c, i + 3)) by ring,
    hov.2, hk']
  simp only [orientedFactor, hi, hi', h2, h2', huo, hvo, hou, hov.1, Bool.false_eq_true,
    ↓reduceIte]
  have := hle i; have := hle (i + 2); have := hle u; have := hle v
  have hP := exists_coe_qPochhammerSelf_quot k (N - m (c, i + 2))
  have hQ := exists_coe_qPochhammerSelf_quot k (m (c, v))
  rw [show k + (N - m (c, i + 2)) = m (c, i) by omega] at hP
  rw [show k + m (c, v) = N - m (c, u) by omega] at hQ
  convert mul_mem (mul_mem hP hQ) (qPochhammerSelf_X_mem_range k) using 1
  have e := qPochhammerSelf_X_mul_invOfUnit k
  linear_combination (-(qPochhammerSelf (X : PowerSeries ℤ) (m (c, i)) *
    invOfUnit (qPochhammerSelf X (N - m (c, i + 2))) 1 *
    (qPochhammerSelf X (N - m (c, u)) * invOfUnit (qPochhammerSelf X (m (c, v))) 1) *
    invOfUnit (qPochhammerSelf X k) 1)) * e

end PD

end Diagram
