/-
Two levels that agree on the overlap as one glued increment.
-/
import Canon.Lemmas.BorderedFloer.Strips.Gluing.EndDerivative

/-!
# Levels that agree on the overlap

Two increments that are one section on the overlap of the weights differ from the pregluing plus
a glued increment only by insertions that are cut off where the other weight lives and vanish on
the overlap.  Such an insertion does not change the weighted equation of a level.

## Main definitions

* `BorderedFloer.Strips.Gluing.overlapDefect`: the inserted section of the first level.

## Main results

* `BorderedFloer.Strips.Gluing.fst_add_glue_sub`: the first level of the glued increment.
* `BorderedFloer.Strips.Gluing.cut_overlapDefect`: the inserted section vanishes on the overlap.
* `BorderedFloer.Strips.Gluing.glue_sub_of_overlap`: the glued increment, on both levels.
* `BorderedFloer.Strips.Gluing.IsEndInsertion.mul_apply_inn`: the weighted equation is unchanged.
-/

noncomputable section

namespace BorderedFloer.Strips.Gluing

variable {A : Type*} [CommRing A] [Algebra ℝ A] {W V X Z X₁ X₂ : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
  {ρ : A →ₐ[ℝ] W →L[ℝ] W} {σ : A →ₐ[ℝ] V →L[ℝ] V} {U U₁ U₂ : Ideal A} {φ χ₁ χ₂ : A}
  (e₁ : End ρ U₁ X₁) (e₂ : End ρ U₂ X₂)

variable (χ₁) in
/-- The section by which gluing moves the first of two increments. -/
def overlapDefect (x : X₁ × X₂) : W :=
  ρ χ₁ (e₂.out x.2) - e₁.out x.1

/-- The first level at `P` plus the gluing of `y - P` is `y` moved by an insertion cut off where
the weight of the second lives. -/
theorem fst_add_glue_sub (y P : X₁ × X₂) :
    P.1 + (glue φ χ₁ χ₂ e₁ e₂ (y - P)).1 =
      y.1 + e₁.inn (ρ (1 - φ) (overlapDefect χ₁ e₁ e₂ (y - P))) := by
  rw [glue_apply, overlapDefect, (ρ (1 - φ)).map_sub, e₁.inn.map_sub, ← mul_apply_eq_comp,
    ← map_mul, mul_comm (1 - φ) χ₁]
  show P.1 + (e₁.mul φ (y - P).1 + _) = _
  rw [End.mul_apply, Prod.fst_sub]
  abel

/-- **The defect vanishes on the overlap**, when the two increments are one section there and
`P` is their pregluing. -/
theorem cut_overlapDefect (h : IsSplit U₁ U₂ φ χ₁ χ₂) {c₁ c₂ : W} {y : X₁ × X₂}
    (hy : ρ (φ * (1 - φ)) (c₁ + e₁.out y.1) = ρ (φ * (1 - φ)) (c₂ + e₂.out y.2)) :
    ρ φ (ρ (1 - φ) (overlapDefect χ₁ e₁ e₂ (y - pregluing χ₁ χ₂ e₁ e₂ c₁ c₂))) = 0 := by
  obtain ⟨-, -, k₁, -⟩ := h.overlap
  have hz₁ := cut_fst_pregluing e₁ e₂ h c₁ c₂ (0 : X₁ × X₂)
  have hz₂ := cut_fst_pregluing e₂ e₁ h.symm c₂ c₁ (0 : X₂ × X₁)
  rw [show (1 - φ) * (1 - (1 - φ)) = φ * (1 - φ) by ring] at hz₂
  simp only [Prod.fst_zero, add_zero, map_zero] at hz₁ hz₂
  rw [← mul_apply_eq_comp, ← map_mul, overlapDefect, map_sub, ← mul_apply_eq_comp, ← map_mul, k₁,
    ← map_sub, Prod.snd_sub, Prod.fst_sub, map_sub e₂.out, map_sub e₁.out]
  have hsnd : (pregluing χ₁ χ₂ e₁ e₂ c₁ c₂).2 = (pregluing χ₂ χ₁ e₂ e₁ c₂ c₁).1 := rfl
  rw [hsnd, map_sub, map_sub, map_sub]
  rw [map_add] at hz₁ hz₂ hy
  rw [map_add] at hy
  rw [eq_neg_of_add_eq_zero_right hz₁, eq_neg_of_add_eq_zero_right hz₂, sub_eq_zero, sub_neg_eq_add,
    sub_neg_eq_add, add_comm, ← hy, add_comm]

/-- **The glued increment** of two increments that are one section on the overlap. -/
theorem glue_sub_of_overlap (h : IsSplit U₁ U₂ φ χ₁ χ₂) {c₁ c₂ : W} {y P : X₁ × X₂}
    (hP : P = pregluing χ₁ χ₂ e₁ e₂ c₁ c₂)
    (hy : ρ (φ * (1 - φ)) (c₁ + e₁.out y.1) = ρ (φ * (1 - φ)) (c₂ + e₂.out y.2)) :
    glue φ χ₁ χ₂ e₁ e₂ (y - P) ∈ gluedSpace φ χ₁ χ₂ e₁ e₂ ∧
      (P.1 + (glue φ χ₁ χ₂ e₁ e₂ (y - P)).1 =
          y.1 + e₁.inn (ρ (1 - φ) (overlapDefect χ₁ e₁ e₂ (y - P))) ∧
        ρ φ (ρ (1 - φ) (overlapDefect χ₁ e₁ e₂ (y - P))) = 0) ∧
      (P.2 + (glue φ χ₁ χ₂ e₁ e₂ (y - P)).2 =
          y.2 + e₂.inn (ρ (1 - (1 - φ)) (overlapDefect χ₂ e₂ e₁ (y - P).swap)) ∧
        ρ (1 - φ) (ρ (1 - (1 - φ)) (overlapDefect χ₂ e₂ e₁ (y - P).swap)) = 0) := by
  subst hP
  refine ⟨(mem_gluedSpace e₁ e₂).2 (glue_glue e₁ e₂ h _),
    ⟨fst_add_glue_sub e₁ e₂ _ _, cut_overlapDefect e₁ e₂ h hy⟩, ?_, ?_⟩
  · have := fst_add_glue_sub (φ := 1 - φ) (χ₁ := χ₂) (χ₂ := χ₁) e₂ e₁ y.swap
      (pregluing χ₁ χ₂ e₁ e₂ c₁ c₂).swap
    rwa [← Prod.swap_sub, glue_swap] at this
  · have hy' : ρ ((1 - φ) * (1 - (1 - φ))) (c₂ + e₂.out y.swap.1) =
        ρ ((1 - φ) * (1 - (1 - φ))) (c₁ + e₁.out y.swap.2) := by
      rw [show (1 - φ) * (1 - (1 - φ)) = φ * (1 - φ) by ring]
      exact hy.symm
    exact cut_overlapDefect e₂ e₁ h.symm (y := y.swap) hy'

/-- Such an insertion does not change the weighted section either. -/
theorem End.mul_add_inn_eq (e : End ρ U X) (hφ : 1 - φ ∈ U) {w : W}
    (hw : ρ φ (ρ (1 - φ) w) = 0) (y : X) :
    e.mul φ (y + e.inn (ρ (1 - φ) w)) = e.mul φ y := by
  rw [map_add, e.mul_inn hφ hφ, map_mul, mul_apply_eq_comp, hw, map_zero, add_zero]

/-- **The weighted equation is unchanged** by an insertion cut off by `1 - φ` that vanishes on
the overlap. -/
theorem IsEndInsertion.mul_apply_inn {e : End ρ U X} {f : End σ U Z} {E : W → V} {D : Set W}
    {O : Set X} {N : X → Z} {c : W} (hins : IsEndInsertion e f E D O N c)
    (hloc : IsLocalEquation ρ σ E D) {χ : A} (hφ : 1 - φ ∈ U) (hχ : χ ∈ U)
    (hχφ : χ * (1 - φ) = 1 - φ) {w : W} (hw : ρ φ (ρ (1 - φ) w) = 0) (hc : c ∈ D)
    (hD : c + ρ (1 - φ) w ∈ D) (hO : e.inn (ρ (1 - φ) w) ∈ O) :
    f.mul φ (N (e.inn (ρ (1 - φ) w))) = f.mul φ (N 0) := by
  rw [hins _ hφ _ hD hO, map_add, add_eq_left]
  obtain ⟨v, hv⟩ : ∃ v, E (c + ρ (1 - φ) w) - E c = v := ⟨_, rfl⟩
  have h₁ : σ φ v = 0 := by
    rw [← hv, map_sub, sub_eq_zero]
    exact hloc _ _ hD _ hc (by rw [map_add, hw, add_zero])
  have h₂ : σ (1 - χ) v = 0 := by
    rw [← hv, map_sub, sub_eq_zero]
    refine hloc _ _ hD _ hc ?_
    rw [map_add, ← mul_apply_eq_comp, ← map_mul,
      show (1 - χ) * (1 - φ) = 0 by linear_combination -hχφ, map_zero, zero_apply, add_zero]
  rw [map_sub, map_one, sub_apply, one_apply_eq_self, sub_eq_zero] at h₂
  rw [hv, h₂, f.mul_inn hφ hχ, mul_comm, map_mul, mul_apply_eq_comp, h₁, map_zero, map_zero]

end BorderedFloer.Strips.Gluing
