import Canon.Lemmas.StrandChord.GlueBead
import Canon.Lemmas.StrandChord.GlueChord
import Canon.Lemmas.StrandChord.SlicedPlat.Slide

/-!
# The hexagon relations as identities of levels

On three strands `0`, `1`, `2` the products of levels that occur when the strand `0` passes a
maximum or a minimum formed by `1` and `2` are the element `R` with the second strand doubled,
and those of a curl are that element times one associator and one element `R`.

## Main results

* `FiniteTypeFoundations.slide_over`, `slide_under`: a strand passes a pair.
* `FiniteTypeFoundations.curl_right`, `curl_left`: a strand crosses itself.
* `FiniteTypeFoundations.capGlue_rMatrix`: the bead of `R`.
-/

noncomputable section

namespace FiniteTypeFoundations

open StrandChord
open StrandChord.CompletedChordAlgebra (pull glue rMatrix permute)

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}

/-- The element `R` of the strand `0` with the pair of the strands `1` and `2`. -/
def pairTwist (R : Type*) [CommRing R] [Algebra ℚ R] (pos : Bool) :
    CompletedChordAlgebra R (Fin 3) :=
  pull R ![some 0, some 1, some 1]
    (if pos then rMatrix R (0 : Fin 2) 1 else (rMatrix R (0 : Fin 2) 1)⁻¹).val

/-- The inverse of an associator as a unit. -/
theorem inverse_eq_unit (h : IsAssociator R Φ) : Ring.inverse Φ = (h.unit⁻¹).val :=
  Ring.inverse_unit h.unit

/-- An associator with its strands in the opposite order is its inverse. -/
theorem pullU_skew (h : IsAssociator R Φ) :
    pullU R ![some 2, some 1, some 0] h.unit = h.unit⁻¹ := by
  refine Units.ext ?_
  show pull R ![some 2, some 1, some 0] Φ = permute R (Equiv.swap 0 2) Φ
  exact congrArg (fun f => pull R f Φ) (by decide)

theorem pullU_pair_zero_one :
    pullU R ![some 0, some 1, none] (rMatrix R (0 : Fin 2) 1) = rMatrix R (0 : Fin 3) 1 :=
  pullU_rMatrix_of_filter R _ (by decide) (by decide) (by decide)

theorem pullU_pair_zero_two :
    pullU R ![some 0, none, some 1] (rMatrix R (0 : Fin 2) 1) = rMatrix R (0 : Fin 3) 2 :=
  pullU_rMatrix_of_filter R _ (by decide) (by decide) (by decide)

/-- The two hexagon relations between units. -/
theorem hexagons (h : IsAssociator R Φ) :
    pullU R ![some 2, some 0, some 1] h.unit *
        pullU R ![some 0, some 1, some 1] (rMatrix R (0 : Fin 2) 1) * h.unit =
      rMatrix R (0 : Fin 3) 2 * pullU R ![some 1, some 0, some 2] h.unit *
        rMatrix R (0 : Fin 3) 1 ∧
    h.unit * rMatrix R (0 : Fin 3) 1 * (pullU R ![some 1, some 0, some 2] h.unit)⁻¹ *
        rMatrix R (0 : Fin 3) 2 * pullU R ![some 2, some 0, some 1] h.unit =
      pullU R ![some 0, some 1, some 1] (rMatrix R (0 : Fin 2) 1) := by
  have h1 := h.isBraidingPair.hexagon
  have h2 := h.isBraidingPair.hexagon_second (pullU_skew h)
  rw [pullU_pair_zero_one, pullU_pair_zero_two] at h1 h2
  exact ⟨h1, h2⟩

/-- The levels of the strand `0` passing over the pair of the strands `1` and `2`. -/
theorem slide_over (h : IsAssociator R Φ) :
    pull R ![some 2, some 0, some 1] (Ring.inverse Φ) * ((rMatrix R (0 : Fin 3) 2).val *
        (pull R ![some 1, some 0, some 2] Φ * ((rMatrix R (0 : Fin 3) 1).val * Ring.inverse Φ))) =
      pairTwist R true := by
  have e := (hexagons h).1
  have : (pullU R ![some 2, some 0, some 1] h.unit)⁻¹ * (rMatrix R (0 : Fin 3) 2 *
      (pullU R ![some 1, some 0, some 2] h.unit * (rMatrix R (0 : Fin 3) 1 * h.unit⁻¹))) =
      pullU R ![some 0, some 1, some 1] (rMatrix R (0 : Fin 2) 1) := by
    rw [← mul_assoc (rMatrix R (0 : Fin 3) 2), ← mul_assoc _ (rMatrix R (0 : Fin 3) 1), ← e]
    group
  rw [← map_inv] at this
  rw [inverse_eq_unit h]
  exact congrArg Units.val this

/-- The levels of the strand `0` passing under the pair of the strands `1` and `2`. -/
theorem slide_under (h : IsAssociator R Φ) :
    Φ * ((rMatrix R (0 : Fin 3) 1).val * (pull R ![some 1, some 0, some 2] (Ring.inverse Φ) *
        ((rMatrix R (0 : Fin 3) 2).val * pull R ![some 2, some 0, some 1] Φ))) =
      pairTwist R true := by
  have e := (hexagons h).2
  simp only [mul_assoc] at e
  rw [← map_inv] at e
  rw [inverse_eq_unit h]
  exact congrArg Units.val e

/-- The levels of a curl to the right. -/
theorem curl_right (h : IsAssociator R Φ) (pos : Bool) :
    Φ * ((if pos then rMatrix R (0 : Fin 3) 1 else (rMatrix R (0 : Fin 3) 1)⁻¹).val *
        pull R ![some 1, some 0, some 2] (Ring.inverse Φ)) =
      pairTwist R pos * (pull R ![some 2, some 0, some 1] (Ring.inverse Φ) *
        (if pos then (rMatrix R (0 : Fin 3) 2)⁻¹ else rMatrix R (0 : Fin 3) 2).val) := by
  have main : h.unit * ((if pos then rMatrix R (0 : Fin 3) 1 else (rMatrix R (0 : Fin 3) 1)⁻¹) *
      (pullU R ![some 1, some 0, some 2] h.unit)⁻¹) =
      pullU R ![some 0, some 1, some 1]
          (if pos then rMatrix R (0 : Fin 2) 1 else (rMatrix R (0 : Fin 2) 1)⁻¹) *
        ((pullU R ![some 2, some 0, some 1] h.unit)⁻¹ *
          (if pos then (rMatrix R (0 : Fin 3) 2)⁻¹ else rMatrix R (0 : Fin 3) 2)) := by
    obtain ⟨e1, e2⟩ := hexagons h
    cases pos
    · simp only [Bool.false_eq_true, if_false, map_inv]
      have := congrArg (fun x => (rMatrix R (0 : Fin 3) 2)⁻¹ * x) e1
      simp only [mul_assoc, inv_mul_cancel_left] at this
      apply inv_injective
      simp only [mul_inv_rev, inv_inv]
      calc pullU R ![some 1, some 0, some 2] h.unit * rMatrix R (0 : Fin 3) 1 * h.unit⁻¹
        _ = (rMatrix R (0 : Fin 3) 2)⁻¹ * pullU R ![some 2, some 0, some 1] h.unit *
            pullU R ![some 0, some 1, some 1] (rMatrix R (0 : Fin 2) 1) := by
          rw [← this]; group
        _ = _ := by group
    · simp only [if_true]
      rw [← e2]
      group
  rw [← map_inv, ← map_inv] at main
  rw [inverse_eq_unit h]
  exact congrArg Units.val main

/-- The levels of a curl to the left. -/
theorem curl_left (h : IsAssociator R Φ) (pos : Bool) :
    pull R ![some 2, some 0, some 1] (Ring.inverse Φ) *
        ((if pos then rMatrix R (0 : Fin 3) 2 else (rMatrix R (0 : Fin 3) 2)⁻¹).val *
          pull R ![some 1, some 0, some 2] Φ) =
      pairTwist R pos *
        (Φ * (if pos then (rMatrix R (0 : Fin 3) 1)⁻¹ else rMatrix R (0 : Fin 3) 1).val) := by
  have main : (pullU R ![some 2, some 0, some 1] h.unit)⁻¹ *
        ((if pos then rMatrix R (0 : Fin 3) 2 else (rMatrix R (0 : Fin 3) 2)⁻¹) *
          pullU R ![some 1, some 0, some 2] h.unit) =
      pullU R ![some 0, some 1, some 1]
          (if pos then rMatrix R (0 : Fin 2) 1 else (rMatrix R (0 : Fin 2) 1)⁻¹) *
        (h.unit * (if pos then (rMatrix R (0 : Fin 3) 1)⁻¹ else rMatrix R (0 : Fin 3) 1)) := by
    obtain ⟨e1, e2⟩ := hexagons h
    cases pos
    · simp only [Bool.false_eq_true, if_false, map_inv]
      rw [← e2]
      group
    · simp only [if_true]
      have : rMatrix R (0 : Fin 3) 2 * pullU R ![some 1, some 0, some 2] h.unit =
          pullU R ![some 2, some 0, some 1] h.unit *
            pullU R ![some 0, some 1, some 1] (rMatrix R (0 : Fin 2) 1) * h.unit *
            (rMatrix R (0 : Fin 3) 1)⁻¹ := by
        rw [e1]; group
      rw [this]
      group
  rw [← map_inv] at main
  rw [inverse_eq_unit h]
  exact congrArg Units.val main

/-- The pair twist with the pair deleted is `1`. -/
theorem pull_rMatrix_delete (pos : Bool) {ι : Type*} [DecidableEq ι] [Fintype ι]
    (f : ι → Option (Fin 2)) (hf : ∀ c, f c ≠ some 1) :
    pull R f (if pos then rMatrix R (0 : Fin 2) 1 else (rMatrix R (0 : Fin 2) 1)⁻¹).val = 1 := by
  have e := CompletedChordAlgebra.pullU_rMatrix_eq_one R f (i := (0 : Fin 2)) (j := 1) (Or.inr hf)
  cases pos
  · rw [if_neg Bool.false_ne_true]
    have e' : pullU R f (rMatrix R (0 : Fin 2) 1)⁻¹ = 1 := by rw [map_inv, e, inv_one]
    exact congrArg Units.val e'
  · rw [if_pos rfl]
    exact congrArg Units.val e

/-- The bead of `R` and of its inverse. -/
theorem capGlue_rMatrix (pos : Bool) :
    CompletedChordAlgebra.capGlue R
        (if pos then rMatrix R (0 : Fin 2) 1 else (rMatrix R (0 : Fin 2) 1)⁻¹).val =
      (if pos then (rMatrix R (0 : Fin 1) 0)⁻¹ else rMatrix R (0 : Fin 1) 0).val := by
  have hp : Function.Injective ![((0 : Fin 1), 0), (0, 1)] := by decide
  have hc : Diagram.IsCap ![((0 : Fin 1), 0), (0, 1)] ![false, true] (0 : Fin 2) 1 :=
    ⟨rfl, by decide, rfl, rfl, by decide⟩
  have hu : ∀ a : Fin 2, a ≠ 0 → (![((0 : Fin 1), 0), (0, 1)] a).1 = 0 → 0 <
      (![((0 : Fin 1), 0), (0, 1)] a).2 := by decide
  unfold CompletedChordAlgebra.capGlue
  cases pos
  · rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true,
      ← mul_one ((rMatrix R (0 : Fin 2) 1)⁻¹).val,
      CompletedChordAlgebra.glue_rMatrix_inv_mul_of_isCap_of_first R hp hc hu,
      CompletedChordAlgebra.glue_one hp, mul_one]
    rfl
  · rw [if_pos rfl, if_pos rfl, ← mul_one (rMatrix R (0 : Fin 2) 1).val,
      CompletedChordAlgebra.glue_rMatrix_mul_of_isCap_of_first R hp hc hu,
      CompletedChordAlgebra.glue_one hp, mul_one]
    rfl

end FiniteTypeFoundations

end
