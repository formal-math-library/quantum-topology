/-
Relations among the axioms of an associator.
-/
import Canon.Lemmas.StrandChord.AssociatorIdentities

/-!
# The axioms of an associator: two exercises

The source of the definition of an associator adds two exercises on its axioms.

## Main results

* `Checks.Associators.delete_eq_one_of_pentagon`: if deleting the middle strand gives `1`, then the
  pentagon relation implies that deleting the first and deleting the last strand give `1`.
* `Checks.Associators.hexagon_iff`: for an element with skew symmetry the hexagon relation is
  equivalent to the relation `Φ e^{-a/2} Φ^{312} e^{-c/2} Φ^{231} e^{-b/2} = e^{-(a+b+c)/2}`, where
  `a`, `b` and `c` are the chords between the strands `1` and `2`, `2` and `3`, `1` and `3`.
-/

open StrandChord StrandChord.CompletedChordAlgebra

namespace Checks.Associators

variable (R : Type*) [CommRing R]

/-- Let deleting the middle strand send `Φ` to `1`, and let `Φ` satisfy the pentagon relation. Then
deleting the first strand and deleting the last strand send `Φ` to `1`, too. -/
theorem delete_eq_one_of_pentagon {Φ : CompletedChordAlgebra R (Fin 3)} (h : delete R 1 Φ = 1)
    (hp : addStrand R 0 Φ * double R 1 Φ * addStrand R 3 Φ = double R 2 Φ * double R 0 Φ) :
    delete R 0 Φ = 1 ∧ delete R 2 Φ = 1 := by
  have hu : IsUnit Φ := GradedCompletion.isUnit_of_component_zero_eq_one Φ
    (component_zero_eq_one_of_pull_eq_one R _ h)
  have e1 := congrArg (delete R (1 : Fin 4)) hp
  rw [map_mul, map_mul, map_mul, delete_one_addStrand_zero, delete_one_addStrand_three, h, map_one,
    mul_one, delete_one_double_two, h, map_one, one_mul,
    show delete R (1 : Fin 4) (double R 1 Φ) = Φ from delete_castSucc_double R 1 Φ,
    show delete R (1 : Fin 4) (double R 0 Φ) = Φ from delete_succ_double R 0 Φ] at e1
  have e2 := congrArg (delete R (2 : Fin 4)) hp
  rw [map_mul, map_mul, map_mul, delete_two_addStrand_zero, delete_two_addStrand_three, h, map_one,
    one_mul, delete_two_double_zero, h, map_one, mul_one,
    show delete R (2 : Fin 4) (double R 1 Φ) = Φ from delete_succ_double R 1 Φ,
    show delete R (2 : Fin 4) (double R 2 Φ) = Φ from delete_castSucc_double R 2 Φ] at e2
  constructor
  · rw [← delete_addStrand R 0 (delete R 0 Φ), hu.mul_right_cancel (e1.trans (one_mul Φ).symm),
      map_one]
  · rw [← delete_addStrand R 2 (delete R 2 Φ), hu.mul_left_cancel (e2.trans (mul_one Φ).symm),
      map_one]

variable {R} [Algebra ℚ R]

/-- For an element `Φ` with skew symmetry the hexagon relation is equivalent to the relation
`Φ R₁₂⁻¹ Φ^{312} R₁₃⁻¹ Φ^{231} R₂₃⁻¹ = exp(-(u₁₂ + u₂₃ + u₁₃) / 2)`. -/
theorem hexagon_iff {Φ : CompletedChordAlgebra R (Fin 3)}
    (h : Φ * permute R (Equiv.swap 0 2) Φ = 1) (h' : permute R (Equiv.swap 0 2) Φ * Φ = 1) :
    permute R (finRotate 3) Φ * double R 1 (rMatrix R (0 : Fin 2) 1).val * Φ =
        (rMatrix R (0 : Fin 3) 2).val * permute R (Equiv.swap 0 1) Φ *
          (rMatrix R (0 : Fin 3) 1).val ↔
      Φ * (rMatrix R (0 : Fin 3) 1)⁻¹.val * permute R (finRotate 3).symm Φ *
          (rMatrix R (0 : Fin 3) 2)⁻¹.val * permute R (finRotate 3) Φ *
          (rMatrix R (1 : Fin 3) 2)⁻¹.val =
        GradedCompletion.exp
          (-(halfChord R (0 : Fin 3) 1 + halfChord R 1 2 + halfChord R 0 2)) := by
  let x : (CompletedChordAlgebra R (Fin 3))ˣ := ⟨Φ, permute R (Equiv.swap 0 2) Φ, h, h'⟩
  let p (σ : Equiv.Perm (Fin 3)) := pullU R (fun a => some (σ.symm a)) x
  let d := pullU R ![some 0, some 1, some 1] (rMatrix R (0 : Fin 2) 1)
  let t := tripleTwist R (1 : Fin 3) 2 0
  have hd : double R (1 : Fin 2) (rMatrix R (0 : Fin 2) 1).val = d.val :=
    congrArg (fun f => pull R f (rMatrix R (0 : Fin 2) 1).val) (by decide)
  have ht : t = rMatrix R 1 2 * d :=
    tripleTwist_eq_mul (by decide) (by decide) (by decide) _ (by decide) (by decide)
  have hskew : p (Equiv.swap 0 1) = (p (finRotate 3).symm)⁻¹ := by
    have e : x⁻¹ = p (Equiv.swap 0 2) := Units.ext rfl
    rw [← map_inv, e]
    exact (pullU_pullU_eq R _ _ _ (by decide) x).symm
  have htval : GradedCompletion.exp
      (-(halfChord R (0 : Fin 3) 1 + halfChord R 1 2 + halfChord R 0 2)) = t⁻¹.val := by
    refine congrArg (fun z => GradedCompletion.exp (-z)) ?_
    rw [halfChord_comm R 1 0, halfChord_comm R 2 0]
    abel
  rw [hd, htval]
  have key : p (finRotate 3) * d * x = rMatrix R 0 2 * p (Equiv.swap 0 1) * rMatrix R 0 1 ↔
      x * (rMatrix R 0 1)⁻¹ * p (finRotate 3).symm * (rMatrix R 0 2)⁻¹ * p (finRotate 3) *
        (rMatrix R 1 2)⁻¹ = t⁻¹ := by
    rw [hskew, ht]
    constructor
    · intro e
      calc _ = x * (rMatrix R 0 2 * (p (finRotate 3).symm)⁻¹ * rMatrix R 0 1)⁻¹ *
            (p (finRotate 3) * (rMatrix R 1 2)⁻¹) := by group
        _ = _ := by rw [← e]; group
    · intro e
      calc _ = p (finRotate 3) * (rMatrix R 1 2)⁻¹ * (rMatrix R 1 2 * d) * x := by group
        _ = _ := by rw [← inv_inv (rMatrix R 1 2 * d), ← e]; group
  exact ⟨fun e => congrArg Units.val (key.mp (Units.ext e)),
    fun e => congrArg Units.val (key.mpr (Units.ext e))⟩

end Checks.Associators
