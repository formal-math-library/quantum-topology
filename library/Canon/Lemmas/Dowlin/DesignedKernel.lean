/-
The kernel of the signed arc map of the designed grid into the algebra of the circles of a state.
-/
import Canon.Lemmas.Dowlin.CircleAlgebra
import Canon.Lemmas.Dowlin.DesignedArcs
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The kernel of the designed grid in the algebra of the circles

In the variables of the circles of a state two columns of the designed grid that follow one
another have images that agree up to the signs of their strands.  These relations already span
the kernel, because the circles are exactly the classes of following columns.  So an ideal in the
variables of the columns that contains the relation of every join and the differences of the
squares contains the preimage of the ideal of the squares of the circles.

* `Grid.BraidGrid.circleAlgHom`: the signed arc map followed by the circles of a state.
* `Grid.BraidGrid.circleAlgHom_surjective`.
* `Grid.BraidGrid.comap_squareIdeal_le_of_smoothingJoin`: the kernel in terms of joins.
* `Grid.BraidGrid.comap_squareIdeal_le`: the same in terms of the rows and the blocks.
-/

open MvPolynomial Function Dowlin Relation

namespace Grid

namespace BraidGrid

variable {m : ℕ} (w v : List (Fin (m - 1) × Bool))

/-- The variables of the columns in the variables of the circles of a state. -/
noncomputable def circleAlgHom (s : (Braid.closureDiagram v).State) :
    MvPolynomial (Fin (size w)) ℚ →ₐ[ℚ] MvPolynomial ((Braid.closureDiagram v).Circle s) ℚ :=
  (rename ((Braid.closureDiagram v).circleOf s)).comp (arcsMap w v)

/-- The image of the variable of a column. -/
theorem circleAlgHom_X (s : (Braid.closureDiagram v).State) (i : Fin (size w)) :
    circleAlgHom w v s (X i) =
      C (colSign w i) * X ((Braid.closureDiagram v).circleOf s (colArc w v i)) := by
  simp [circleAlgHom, arcsMap_X]

/-- Every polynomial in the circles comes from the columns. -/
theorem circleAlgHom_surjective (hv : v.length = w.length)
    (s : (Braid.closureDiagram v).State) : Surjective (circleAlgHom w v s) :=
  (rename_surjective _ ((Braid.closureDiagram v).circleOf_surjective s)).comp
    (arcsMap_surjective w v hv)

variable (hv : v.length = w.length)
  (hpos : ∀ t : Fin w.length, ((v.get (t.cast hv.symm)).1 : ℕ) = pos w t)
  (s : (Braid.closureDiagram v).State)

include hpos

/-- **The kernel in terms of joins.**  An ideal containing the signed difference of every two
columns following one another, and the differences of the squares of the columns, contains the
preimage of the ideal of the squares of the circles. -/
theorem comap_squareIdeal_le_of_smoothingJoin {I : Ideal (MvPolynomial (Fin (size w)) ℚ)}
    (hjoin : ∀ a c, (diagram w (crossings w)).SmoothingJoin (colW w) (colE w)
      (smoothingChoice w v hv s) a c → X a - C (colSign w a * colSign w c) * X c ∈ I)
    (hsq : ∀ a c : Fin (size w), X a ^ 2 - X c ^ 2 ∈ I) :
    (squareIdeal ℚ ((Braid.closureDiagram v).Circle s)).comap (circleAlgHom w v s) ≤ I := by
  have hgen : ∀ a c, EqvGen ((diagram w (crossings w)).SmoothingJoin (colW w) (colE w)
      (smoothingChoice w v hv s)) a c →
      X a - C (colSign w a * colSign w c) * X c ∈ I := by
    intro a c h
    induction h with
    | rel a c h => exact hjoin a c h
    | refl a => simp [colSign_mul_self]
    | symm a c _ ih =>
      have : X c - C (colSign w c * colSign w a) * X a =
          -C (colSign w c * colSign w a) * (X a - C (colSign w a * colSign w c) * X c) := by
        rw [neg_mul, mul_sub, ← mul_assoc, ← C_mul,
          show colSign w c * colSign w a * (colSign w a * colSign w c) = 1 by
            rw [mul_mul_mul_comm, mul_comm (colSign w a) (colSign w c), mul_mul_mul_comm,
              colSign_mul_self, colSign_mul_self, mul_one],
          C_1, one_mul]
        ring
      rw [this]
      exact I.mul_mem_left _ ih
    | trans a b c _ _ ih₁ ih₂ =>
      have : X a - C (colSign w a * colSign w c) * X c =
          (X a - C (colSign w a * colSign w b) * X b) +
            C (colSign w a * colSign w b) * (X b - C (colSign w b * colSign w c) * X c) := by
        rw [mul_sub, ← mul_assoc, ← C_mul,
          show colSign w a * colSign w b * (colSign w b * colSign w c) =
            colSign w a * colSign w c by
              rw [mul_assoc, ← mul_assoc (colSign w b), colSign_mul_self, one_mul]]
        ring
      rw [this]
      exact I.add_mem ih₁ (I.mul_mem_left _ ih₂)
  have hcol : ∀ q : (Braid.closureDiagram v).Circle s, ∃ i : Fin (size w), (Braid.closureDiagram v).circleOf s (colArc w v i) = q := by
    intro q
    obtain ⟨e, rfl⟩ := (Braid.closureDiagram v).circleOf_surjective s q
    obtain ⟨i, rfl⟩ := colArc_surjective w v hv e
    exact ⟨i, rfl⟩
  choose rep hrep using hcol
  let θ : MvPolynomial ((Braid.closureDiagram v).Circle s) ℚ →ₐ[ℚ] MvPolynomial (Fin (size w)) ℚ :=
    aeval fun q => C (colSign w (rep q)) * X (rep q)
  have hθ : (Ideal.Quotient.mkₐ ℚ I).comp (θ.comp (circleAlgHom w v s)) =
      Ideal.Quotient.mkₐ ℚ I := by
    refine algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, circleAlgHom_X, map_mul θ,
      show ∀ r, θ (C r) = C r from aeval_C _, show θ (X _) = _ from aeval_X _ _,
      Ideal.Quotient.mkₐ_eq_mk, ← mul_assoc, ← C_mul, eq_comm, Ideal.Quotient.eq]
    exact hgen _ _ ((eqvGen_smoothingJoin_iff w v hv hpos s _ _).2 (hrep _).symm)
  have hθI : squareIdeal ℚ ((Braid.closureDiagram v).Circle s) ≤ I.comap θ := by
    rw [squareIdeal, Ideal.span_le]
    rintro _ ⟨⟨p, q⟩, rfl⟩
    have hC : ∀ i, C (colSign w i) ^ 2 = (1 : MvPolynomial (Fin (size w)) ℚ) := fun i => by
      rw [← map_pow, sq, colSign_mul_self, C_1]
    simpa [θ, mul_pow, hC] using hsq (rep p) (rep q)
  intro f hf
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have h := AlgHom.congr_fun hθ f
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at h
  rw [← h, Ideal.Quotient.eq_zero_iff_mem]
  exact hθI hf

/-- **The kernel in terms of rows and blocks.**  It is enough that the ideal contains the
differences across the rows outside the blocks and across the oriented blocks, the two sums at
every block against the orientation, and the differences of the squares. -/
theorem comap_squareIdeal_le {I : Ideal (MvPolynomial (Fin (size w)) ℚ)}
    (hout : ∀ a c, (∀ t, c ≠ colW w t ∧ c ≠ colE w t) →
      (diagram w (crossings w)).O a = (diagram w (crossings w)).X c → X a - X c ∈ I)
    (hor : ∀ t e, smoothingChoice w v hv s t = true →
      X (colIdx w (.step t (side w t (!(sgn w t ^^ e))))) - X (colIdx w (.exit t e)) ∈ I)
    (hin : ∀ t, smoothingChoice w v hv s t = false →
      X (colIdx w (.step t (lo w t))) + X (colIdx w (.step t (hi w t))) ∈ I)
    (hgo : ∀ t, smoothingChoice w v hv s t = false → X (colW w t) + X (colE w t) ∈ I)
    (hsq : ∀ a c : Fin (size w), X a ^ 2 - X c ^ 2 ∈ I) :
    (squareIdeal ℚ ((Braid.closureDiagram v).Circle s)).comap (circleAlgHom w v s) ≤ I := by
  refine comap_squareIdeal_le_of_smoothingJoin w v hv hpos s (fun a c h => ?_) hsq
  have hopp : ∀ a c : Fin (size w),
      ((position w ((colIdx w).symm a)).val + 1 = (position w ((colIdx w).symm c)).val ∨
        (position w ((colIdx w).symm c)).val + 1 = (position w ((colIdx w).symm a)).val) →
      colSign w a * colSign w c = -1 := by
    rintro a c (h | h) <;>
      simp [colSign, ← h, pow_succ, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩]
  cases h with
  | outside hc h =>
    have hp : position w ((colIdx w).symm a) = position w ((colIdx w).symm c) :=
      (smoothingJoin_position w (r := fun _ => true) (.outside hc h)).resolve_right
        fun ⟨_, ht, _⟩ => by simp at ht
    rw [show colSign w a = colSign w c by rw [colSign, colSign, hp], colSign_mul_self, C_1,
      one_mul]
    exact hout a c hc h
  | @orientedW t a hr h =>
    obtain rfl := eq_colO_rowX w h
    have he := hor t false hr
    rw [colE, (colIdx w).symm_apply_apply, colO_rowX_exit, colW, colSign_colIdx, colSign_colIdx,
      position_exit]
    rw [Bool.xor_false] at he ⊢
    rw [Bool.xor_true]
    simpa [position, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩] using he
  | @orientedE t a hr h =>
    obtain rfl := eq_colO_rowX w h
    have he := hor t true hr
    rw [colW, (colIdx w).symm_apply_apply, colO_rowX_exit, colE, colSign_colIdx, colSign_colIdx,
      position_exit]
    rw [Bool.xor_true] at he ⊢
    rw [Bool.xor_false]
    simpa [position, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩] using he
  | @incoming t a b hr ha hb =>
    obtain rfl := eq_colO_rowX w ha
    obtain rfl := eq_colO_rowX w hb
    rw [hopp _ _ ?_, map_neg, C_1, neg_one_mul, sub_neg_eq_add]
    · simp only [colE, colW, OrderIso.symm_apply_apply, colO_rowX_exit]
      have hi' := hin t hr
      cases sgn w t <;> simp [side] at hi' ⊢ <;> first | exact hi' | (rw [add_comm]; exact hi')
    · simp only [colE, colW, OrderIso.symm_apply_apply, colO_rowX_exit]
      cases sgn w t <;> simp [position, side, lo, hi]
  | @outgoing t hr =>
    rw [hopp _ _ ?_, map_neg, C_1, neg_one_mul, sub_neg_eq_add]
    · exact hgo t hr
    · rw [colE, colW, (colIdx w).symm_apply_apply, (colIdx w).symm_apply_apply, position_exit,
        position_exit]
      cases sgn w t <;> simp [side, lo, hi]

end BraidGrid

end Grid
