import Canon.CobordismSingularities.Proofs.Excision.Product.Equation

/-!
# Splits of coordinate spaces by colours

Colours of the coordinates of `ℝ^α × ℝ^γ` split it into the pieces of one colour, and the sum of
the products of the coordinates is the sum of these forms on the pieces.

## Main definitions

* `CobordismSingularities.Product.ColourPiece`, `colourIncl`, `colourProj`.
* `CobordismSingularities.Product.dotForm`: the sum of the products of the coordinates.

## Main results

* `CobordismSingularities.Product.isSplitting_colour`, `dotForm_eq_sum`, `dotForm_self_pos`.
-/

noncomputable section

namespace CobordismSingularities.Product

variable {ι α γ : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype γ]
  (c : α → ι) (c' : γ → ι)

/-- The vectors of one colour. -/
abbrev ColourPiece (a : ι) : Type :=
  ({q : α // c q = a} → ℝ) × ({d : γ // c' d = a} → ℝ)

/-- The inclusion of the vectors of one colour. -/
def colourIncl (a : ι) : ColourPiece c c' a →L[ℝ] (α → ℝ) × (γ → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ (fun q ↦ if h : c q = a then x.1 ⟨q, h⟩ else 0,
        fun d ↦ if h : c' d = a then x.2 ⟨d, h⟩ else 0)
      map_add' := fun x y ↦ by ext q <;> simp <;> split <;> simp
      map_smul' := fun b x ↦ by ext q <;> simp }

/-- The projection to the vectors of one colour. -/
def colourProj (a : ι) : (α → ℝ) × (γ → ℝ) →L[ℝ] ColourPiece c c' a :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ (fun q ↦ x.1 q.1, fun d ↦ x.2 d.1)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

variable {c c'}

omit [Fintype ι] in
/-- The coordinates of an included vector. -/
theorem colourIncl_apply (a : ι) (x : ColourPiece c c' a) :
    colourIncl c c' a x = (fun q ↦ if h : c q = a then x.1 ⟨q, h⟩ else 0,
      fun d ↦ if h : c' d = a then x.2 ⟨d, h⟩ else 0) :=
  rfl

omit [Fintype ι] [DecidableEq ι] in
/-- The coordinates of a projected vector. -/
theorem colourProj_apply (a : ι) (x : (α → ℝ) × (γ → ℝ)) :
    colourProj c c' a x = (fun q ↦ x.1 q.1, fun d ↦ x.2 d.1) :=
  rfl

/-- Colours split the space. -/
theorem isSplitting_colour : IsSplitting (colourIncl c c') (colourProj c c') where
  sum_eq x := by
    refine Prod.ext (funext fun q ↦ ?_) (funext fun d ↦ ?_)
    · rw [Prod.fst_sum, Finset.sum_apply, Finset.sum_eq_single (c q)]
      · simp [colourIncl_apply, colourProj_apply]
      · exact fun a _ ha ↦ by simp [colourIncl_apply, Ne.symm ha]
      · simp
    · rw [Prod.snd_sum, Finset.sum_apply, Finset.sum_eq_single (c' d)]
      · simp [colourIncl_apply, colourProj_apply]
      · exact fun a _ ha ↦ by simp [colourIncl_apply, Ne.symm ha]
      · simp
  proj_incl a y := by
    refine Prod.ext (funext fun q ↦ ?_) (funext fun d ↦ ?_)
    · simp [colourIncl_apply, colourProj_apply, q.2]
    · simp [colourIncl_apply, colourProj_apply, d.2]
  proj_incl_of_ne a b hab y := by
    refine Prod.ext (funext fun q ↦ ?_) (funext fun d ↦ ?_)
    · simp [colourIncl_apply, colourProj_apply, q.2, hab]
    · simp [colourIncl_apply, colourProj_apply, d.2, hab]
  norm_incl_le a := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul, colourIncl_apply]
    refine norm_prod_le_iff.2 ⟨(pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun q ↦ ?_,
      (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun d ↦ ?_⟩
    · by_cases h : c q = a
      · simpa [h] using (norm_le_pi_norm x.1 ⟨q, h⟩).trans (norm_fst_le x)
      · simp [h]
    · by_cases h : c' d = a
      · simpa [h] using (norm_le_pi_norm x.2 ⟨d, h⟩).trans (norm_snd_le x)
      · simp [h]
  norm_proj_le a := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul, colourProj_apply]
    exact norm_prod_le_iff.2
      ⟨(pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun q ↦
        (norm_le_pi_norm x.1 q).trans (norm_fst_le x),
      (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun d ↦
        (norm_le_pi_norm x.2 d).trans (norm_snd_le x)⟩

variable (α γ) in
/-- The sum of the products of the coordinates. -/
def dotForm : (α → ℝ) × (γ → ℝ) →L[ℝ] (α → ℝ) × (γ → ℝ) →L[ℝ] ℝ :=
  (∑ q : α, (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : α ↦ ℝ) q).comp
      (ContinuousLinearMap.fst ℝ (α → ℝ) (γ → ℝ))).smulRight
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : α ↦ ℝ) q).comp
          (ContinuousLinearMap.fst ℝ (α → ℝ) (γ → ℝ))))) +
    ∑ d : γ, (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : γ ↦ ℝ) d).comp
      (ContinuousLinearMap.snd ℝ (α → ℝ) (γ → ℝ))).smulRight
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : γ ↦ ℝ) d).comp
          (ContinuousLinearMap.snd ℝ (α → ℝ) (γ → ℝ))))

omit [Fintype ι] [DecidableEq ι] in
/-- The value of the form. -/
theorem dotForm_apply (x y : (α → ℝ) × (γ → ℝ)) :
    dotForm α γ x y = ∑ q, x.1 q * y.1 q + ∑ d, x.2 d * y.2 d := by
  simp [dotForm]

omit [Fintype ι] [DecidableEq ι] in
/-- The form is positive. -/
theorem dotForm_self_pos (x : (α → ℝ) × (γ → ℝ)) (hx : x ≠ 0) : 0 < dotForm α γ x x := by
  rw [dotForm_apply]
  have h₁ := Finset.sum_nonneg fun q (_ : q ∈ Finset.univ) ↦ mul_self_nonneg (x.1 q)
  have h₂ := Finset.sum_nonneg fun d (_ : d ∈ Finset.univ) ↦ mul_self_nonneg (x.2 d)
  refine (add_nonneg h₁ h₂).lt_of_ne fun h ↦ hx ?_
  obtain ⟨ha, hb⟩ := (add_eq_zero_iff_of_nonneg h₁ h₂).1 h.symm
  rw [Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ mul_self_nonneg (x.1 q)] at ha
  rw [Finset.sum_eq_zero_iff_of_nonneg fun d _ ↦ mul_self_nonneg (x.2 d)] at hb
  exact Prod.ext (funext fun q ↦ mul_self_eq_zero.1 (ha q (Finset.mem_univ q)))
    (funext fun d ↦ mul_self_eq_zero.1 (hb d (Finset.mem_univ d)))

/-- The form is the sum of those of the pieces. -/
theorem dotForm_eq_sum (x y : (α → ℝ) × (γ → ℝ)) : dotForm α γ x y =
    ∑ a, dotForm {q : α // c q = a} {d : γ // c' d = a}
      (colourProj c c' a x) (colourProj c c' a y) := by
  simp only [dotForm_apply, colourProj_apply, Finset.sum_add_distrib]
  rw [Fintype.sum_fiberwise c fun q ↦ x.1 q * y.1 q,
    Fintype.sum_fiberwise c' fun d ↦ x.2 d * y.2 d]

end CobordismSingularities.Product
