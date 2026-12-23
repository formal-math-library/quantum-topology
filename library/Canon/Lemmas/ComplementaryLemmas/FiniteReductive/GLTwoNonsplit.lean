import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.GLTwoBlock
import Canon.RepresentationTheory.FiniteReductive.DeligneLusztig.Torus

/-!
# The nonsplit torus of `GL₂` over the field with two elements

The centraliser of an element of order three of the finite group is a maximal torus that is stable
under Frobenius.
-/

noncomputable section

open HopfAlgebra HopfPoint Matrix ComplementaryLemmas.GLTwoProjection
open scoped MatrixGroups

namespace ComplementaryLemmas.GLTwoFrobenius

open GLTwoBlock

variable (k : Type) [Field k]

/-- The Frobenius endomorphism is bijective on the points over an algebraically closed field. -/
theorem pointsEnd_bijective [IsAlgClosed k] (p f : ℕ) [Fact p.Prime] [CharP k p] :
    Function.Bijective (pointsEnd (frobenius k p f) k) := by
  let e := RingEquiv.ofBijective _ (bijective_iterateFrobenius k p f)
  let m : GL (Fin 2) k ≃ GL (Fin 2) k := (Units.mapEquiv e.mapMatrix.toMulEquiv).toEquiv
  have h : pointsEnd (frobenius k p f) k ∘ pointsEquiv k k = pointsEquiv k k ∘ m :=
    funext fun g => (pointsEnd_pointsEquiv p f g).trans (congrArg _ (Units.ext rfl))
  refine (Function.Bijective.of_comp_iff _ (pointsEquiv k k).bijective).1 ?_
  rw [h]
  exact (pointsEquiv k k).bijective.comp m.bijective

variable [CharP k 2]

/-- The matrices that commute with the element of order three. -/
theorem mul_companion_iff (g : Points k (GLTwo k) k) :
    g * point k companion = point k companion * g ↔
      toMatrix g 0 1 = toMatrix g 1 0 ∧ toMatrix g 1 1 = toMatrix g 0 0 + toMatrix g 1 0 := by
  have h : toMatrix (point k companion) = !![0, 1; 1, 1] := by
    rw [toMatrix_point]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [← toMatrix_injective.eq_iff, map_mul, map_mul, h]
  constructor
  · intro e
    have e0 := congrFun (congrFun e 0) 0
    have e1 := congrFun (congrFun e 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at e0 e1
    exact ⟨e0, by rw [← e1, e0]⟩
  · rintro ⟨e0, e1⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, e0, e1]

/-- The centraliser of an element of order three, with a Borel subgroup. -/
def nonsplitTorus [IsAlgClosed k] : FrobeniusTorus (frobenius k 2 1) where
  cocharacter := nonsplit (exists_root k).choose_spec
  comm a ha b hb := by
    rw [mem_dynamicLevi_nonsplit_iff, mul_companion_iff] at ha hb
    refine toMatrix_injective ?_
    rw [map_mul, map_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, ha.1, ha.2, hb.1, hb.2] <;> ring
  map_torus := by
    have hF := pointsEnd_bijective k 2 1
    have hc : pointsEnd (frobenius k 2 1) k (point k companion) = point k companion :=
      (fixedEquiv k companion).2
    ext g
    obtain ⟨g, rfl⟩ := hF.2 g
    rw [Subgroup.mem_map_iff_mem hF.1, mem_dynamicLevi_nonsplit_iff, mem_dynamicLevi_nonsplit_iff]
    conv_rhs => rw [← hc, ← map_mul, ← map_mul, hF.1.eq_iff]

theorem mem_nonsplitTorus_iff [IsAlgClosed k] (g : Points k (GLTwo k) k) :
    g ∈ (nonsplitTorus k).torus ↔ g * point k companion = point k companion * g :=
  mem_dynamicLevi_nonsplit_iff (exists_root k).choose_spec g

end ComplementaryLemmas.GLTwoFrobenius
