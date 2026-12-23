/-
Reduced representatives of type D structures over the torus algebra and extendability.
-/
import Canon.Lemmas.BorderedFloer.CurveClassification.Extension

/-!
# Reduced representatives

An arrow with an idempotent coefficient between two different generators can be cancelled.  Hence
every type D structure is homotopy equivalent to a reduced one.  Being extendable amounts to a
contracting homotopy of the matrix on corners, so it passes along homotopy equivalences.

## Main statements

* `BorderedFloer.CurveExistence.exists_isReduced_isHomotopyEquivalent`: reduced representatives.
* `BorderedFloer.CurveExistence.isExtendable_iff_exists_contraction`: extendability on corners.
* `BorderedFloer.CurveExistence.isExtendable_of_isHomotopyEquivalent`: its invariance.
* `BorderedFloer.CurveExistence.exists_isReduced_isExtendable`: the two together.
-/

namespace BorderedFloer.CurveExistence

open Matrix CurveClassification TorusAlgebra

universe u v w

variable {G : Type u} [Fintype G] [DecidableEq G] {G' : Type v} [Fintype G'] [DecidableEq G']
  {G'' : Type w} [Fintype G''] [DecidableEq G''] {N : TypeD G} {N' : TypeD G'} {N'' : TypeD G''}

/-- An idempotent of the torus algebra is idempotent. -/
theorem ι_mul_self (i : ZMod 2) : ι i * ι i = ι i := by
  revert i; decide

omit [Fintype G] [DecidableEq G] [Fintype G'] [DecidableEq G'] in
/-- A matrix over the torus algebra is its own negative. -/
theorem add_self (m : Matrix G G' TorusAlgebra) : m + m = 0 :=
  Matrix.ext fun _ _ => Subtype.ext (Matrix.ext fun _ _ => CharTwo.add_self_eq_zero _)

omit [Fintype G] [DecidableEq G] [Fintype G'] [DecidableEq G'] in
/-- Two matrices with sum zero are equal. -/
theorem eq_of_add_eq_zero {a b : Matrix G G' TorusAlgebra} (h : a + b = 0) : a = b := by
  rw [← add_zero a, ← add_self b, ← add_assoc, h, zero_add]

/-- The identity morphism is a left unit on compatible matrices. -/
theorem idMatrix_mul {f : Matrix G G' TorusAlgebra} (hf : N.IsCompatible N' f) :
    N.idMatrix * f = f := by
  ext1 x y
  rw [TypeD.idMatrix, Matrix.diagonal_mul, ← hf x y, ← mul_assoc, ← mul_assoc, ι_mul_self]

/-- The identity morphism is a right unit on compatible matrices. -/
theorem mul_idMatrix {f : Matrix G G' TorusAlgebra} (hf : N.IsCompatible N' f) :
    f * N'.idMatrix = f := by
  ext1 x y
  rw [TypeD.idMatrix, Matrix.mul_diagonal, ← hf x y, mul_assoc, ι_mul_self]

/-- The zero matrix is compatible. -/
theorem isCompatible_zero : N.IsCompatible N' 0 := fun x y => by simp

/-- Homotopy equivalence is reflexive. -/
theorem isHomotopyEquivalent_refl (N : TypeD G) : N.IsHomotopyEquivalent N := by
  refine ⟨N.idMatrix, N.idMatrix, 0, 0, isCompatible_idMatrix, isCompatible_idMatrix,
    isCompatible_zero, isCompatible_zero, ?_, ?_, ?_, ?_⟩ <;>
    simp [idMatrix_mul isCompatible_δ, mul_idMatrix isCompatible_δ,
      idMatrix_mul (isCompatible_idMatrix (N := N)), add_self]

/-- Homotopy equivalence is symmetric. -/
theorem isHomotopyEquivalent_symm (h : N.IsHomotopyEquivalent N') : N'.IsHomotopyEquivalent N :=
  let ⟨f, g, l, k, hf, hg, hl, hk, h₁, h₂, h₃, h₄⟩ := h
  ⟨g, f, k, l, hg, hf, hk, hl, h₂, h₁, h₄, h₃⟩

omit [DecidableEq G] [DecidableEq G'] in
/-- The composite of two homotopy inverse pairs, one way round. -/
theorem comp_homotopy {d i : Matrix G G TorusAlgebra} {d' : Matrix G' G' TorusAlgebra}
    {f : Matrix G G' TorusAlgebra} {g : Matrix G' G TorusAlgebra} {h : Matrix G G TorusAlgebra}
    {x i' : Matrix G' G' TorusAlgebra} {k : Matrix G' G' TorusAlgebra} (hf : d * f = f * d')
    (hg : d' * g = g * d) (hfi : f * i' = f) (hfg : f * g = i + d * h + h * d)
    (hx : x = i' + d' * k + k * d') :
    f * x * g = i + d * (h + f * k * g) + (h + f * k * g) * d := by
  subst hx
  have e₁ : f * (d' * k) * g = d * (f * k * g) := by
    rw [← Matrix.mul_assoc f, ← hf]; simp only [Matrix.mul_assoc]
  have e₂ : f * (k * d') * g = f * k * g * d := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc k, hg]; simp only [Matrix.mul_assoc]
  rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, hfi, hfg, e₁, e₂,
    Matrix.mul_add, Matrix.add_mul]
  abel

/-- Homotopy equivalence is transitive. -/
theorem isHomotopyEquivalent_trans (h : N.IsHomotopyEquivalent N')
    (h' : N'.IsHomotopyEquivalent N'') : N.IsHomotopyEquivalent N'' := by
  obtain ⟨f, g, l, k, hf, hg, hl, hk, h₁, h₂, h₃, h₄⟩ := h
  obtain ⟨f', g', l', k', hf', hg', hl', hk', h₁', h₂', h₃', h₄'⟩ := h'
  have df := eq_of_add_eq_zero h₁
  have dg := eq_of_add_eq_zero h₂
  have df' := eq_of_add_eq_zero h₁'
  have dg' := eq_of_add_eq_zero h₂'
  refine ⟨f * f', g' * g, l + f * l' * g, k' + g' * k * f',
    isCompatible_mul hf hf', isCompatible_mul hg' hg,
    isCompatible_add hl (isCompatible_mul (isCompatible_mul hf hl') hg),
    isCompatible_add hk' (isCompatible_mul (isCompatible_mul hg' hk) hf'), ?_, ?_, ?_, ?_⟩
  · rw [← Matrix.mul_assoc, df, Matrix.mul_assoc f, df', ← Matrix.mul_assoc f]
    exact add_self _
  · rw [← Matrix.mul_assoc, dg', Matrix.mul_assoc g', dg, ← Matrix.mul_assoc g']
    exact add_self _
  · rw [← Matrix.mul_assoc, Matrix.mul_assoc f]
    exact comp_homotopy df dg (mul_idMatrix hf) h₃ h₃'
  · rw [← Matrix.mul_assoc, Matrix.mul_assoc g']
    exact comp_homotopy dg' df' (mul_idMatrix hg') h₄' h₄

/-- A splitting of the identity up to a homotopy `h` cuts out a homotopy equivalent structure. -/
theorem exists_of_splitting (N : TypeD G) (idem' : G' → ZMod 2) {f : Matrix G G' TorusAlgebra}
    {g : Matrix G' G TorusAlgebra} {h : Matrix G G TorusAlgebra}
    (hf : ∀ u a, ι (N.idem u) * f u a * ι (idem' a) = f u a)
    (hg : ∀ a u, ι (idem' a) * g a u * ι (N.idem u) = g a u) (hh : N.IsCompatible N h)
    (hfg : f * g = N.idMatrix + N.δ * h + h * N.δ)
    (hgf : g * f = Matrix.diagonal fun a => ι (idem' a)) :
    ∃ N' : TypeD G', N'.idem = idem' ∧ N.IsHomotopyEquivalent N' := by
  have hcomm : N.δ * (f * g) = f * g * N.δ := by
    simp only [hfg, Matrix.mul_add, Matrix.add_mul, idMatrix_mul isCompatible_δ,
      mul_idMatrix isCompatible_δ, ← Matrix.mul_assoc, N.δ_mul_δ, Matrix.zero_mul, add_zero]
    rw [Matrix.mul_assoc h, N.δ_mul_δ, Matrix.mul_zero, add_zero]
  have hfgf : f * g * f = f := by
    rw [Matrix.mul_assoc, hgf]
    ext1 u a
    rw [Matrix.mul_diagonal, ← hf u a, mul_assoc, ι_mul_self]
  have hgfg : g * (f * g) = g := by
    rw [← Matrix.mul_assoc, hgf]
    ext1 a u
    rw [Matrix.diagonal_mul, ← hg a u, ← mul_assoc, ← mul_assoc, ι_mul_self]
  have hD : ∀ a b, ι (idem' a) * (g * N.δ * f) a b * ι (idem' b) = (g * N.δ * f) a b := by
    intro a b
    simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
    conv_rhs => rw [← hg a u, ← hf v b]
    conv_lhs => rw [← hg a u, ← hf v b]
    simp only [← mul_assoc, ι_mul_self]
    rw [mul_assoc _ (ι (idem' b)) (ι (idem' b)), ι_mul_self]
  let N' : TypeD G' :=
    { idem := idem'
      δ := g * N.δ * f
      idem_mul_δ_mul_idem := hD
      δ_mul_δ := by
        calc g * N.δ * f * (g * N.δ * f) = g * (N.δ * (f * g)) * N.δ * f := by
              simp only [Matrix.mul_assoc]
          _ = g * (f * g) * (N.δ * N.δ) * f := by rw [hcomm]; simp only [Matrix.mul_assoc]
          _ = 0 := by rw [N.δ_mul_δ, Matrix.mul_zero, Matrix.zero_mul] }
  refine ⟨N', rfl, f, g, h, 0, hf, hg, hh, isCompatible_zero, ?_, ?_, hfg, ?_⟩
  · show N.δ * f + f * (g * N.δ * f) = 0
    rw [show f * (g * N.δ * f) = N.δ * (f * g * f) by
      rw [← Matrix.mul_assoc N.δ, hcomm]; simp only [Matrix.mul_assoc], hfgf, add_self]
  · show g * N.δ * f * g + g * N.δ = 0
    rw [Matrix.mul_assoc (g * N.δ), Matrix.mul_assoc g, hcomm, ← Matrix.mul_assoc g, hgfg,
      add_self]
  · rw [Matrix.mul_zero, Matrix.zero_mul, add_zero, add_zero]
    exact hgf

/-- The generators of a type D structure may be renamed. -/
theorem exists_reindex (N : TypeD G) (φ : G' ≃ G) :
    ∃ N' : TypeD G', N.IsHomotopyEquivalent N' := by
  obtain ⟨N', -, hN'⟩ := exists_of_splitting N (N.idem ∘ φ)
    (f := N.idMatrix.submatrix id φ) (g := N.idMatrix.submatrix φ id) (h := 0)
    (fun u a => by simpa using isCompatible_idMatrix (N := N) u (φ a))
    (fun a u => by simpa using isCompatible_idMatrix (N := N) (φ a) u) isCompatible_zero
    (by rw [Matrix.submatrix_mul_equiv, idMatrix_mul isCompatible_idMatrix]; simp)
    (by
      rw [← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
        idMatrix_mul isCompatible_idMatrix]
      simp [TypeD.idMatrix, Matrix.submatrix_diagonal_equiv, Function.comp_def])
  exact ⟨N', hN'⟩

/-- The coefficient of the idempotent of the first generator in a coefficient. -/
def unitCoeff (N : TypeD G) (x y : G) : ZMod 2 :=
  if N.idem x = 0 then e₀ (N.δ x y) else e₁ (N.δ x y)

/-- The coefficient of an idempotent only joins generators in it. -/
theorem e₀_δ_eq_zero {x y : G} (h : ¬ (N.idem x = 0 ∧ N.idem y = 0)) : e₀ (N.δ x y) = 0 :=
  coe_apply_eq_zero_of_isCompatible (isCompatible_δ (N := N)) (k := 0) (l := 0)
    fun h' => h ⟨h'.1.trans (by decide), h'.2.trans (by decide)⟩

/-- The coefficient of an idempotent only joins generators in it. -/
theorem e₁_δ_eq_zero {x y : G} (h : ¬ (N.idem x = 1 ∧ N.idem y = 1)) : e₁ (N.δ x y) = 0 :=
  coe_apply_eq_zero_of_isCompatible (isCompatible_δ (N := N)) (k := 1) (l := 1)
    fun h' => h ⟨h'.1.trans (by decide), h'.2.trans (by decide)⟩

/-- The idempotent coefficient of a product of structure coefficients. -/
theorem sum_unitCoeff_mul (N : TypeD G) (x z : G) :
    ∑ y, unitCoeff N x y * unitCoeff N y z = 0 := by
  have hz : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a = b := by decide
  rcases eq_or_ne (N.idem x) 0 with hx | hx
  · have h := congrArg (fun a : TorusAlgebra => e₀ a) (congrFun (congrFun N.δ_mul_δ x) z)
    simp only [Matrix.mul_apply, e₀, AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply,
      coe_mul_apply, Fin.sum_univ_four] at h
    refine Eq.trans (Finset.sum_congr rfl fun y _ => ?_) h
    have hlo : ∀ (a : TorusAlgebra) (i j : Fin 4), j < i → a.1 i j = 0 := fun a => a.2.1
    simp only [hlo (N.δ y z) 1 0 (by decide), hlo (N.δ y z) 2 0 (by decide),
      hlo (N.δ y z) 3 0 (by decide), mul_zero, add_zero]
    by_cases hy : N.idem y = 0
    · simp [unitCoeff, hx, hy, e₀]
    · have hxy := e₀_δ_eq_zero (N := N) (x := x) (y := y) fun h' => hy h'.2
      simp only [e₀] at hxy
      simp [unitCoeff, hx, hy, e₀, hxy]
  · have h := congrArg (fun a : TorusAlgebra => e₁ a) (congrFun (congrFun N.δ_mul_δ x) z)
    simp only [Matrix.mul_apply, e₁, AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply,
      coe_mul_apply, Fin.sum_univ_four] at h
    refine Eq.trans (Finset.sum_congr rfl fun y _ => ?_) h
    have hlo : ∀ (a : TorusAlgebra) (i j : Fin 4), j < i → a.1 i j = 0 := fun a => a.2.1
    simp only [hlo (N.δ x y) 1 0 (by decide), hlo (N.δ y z) 2 1 (by decide),
      hlo (N.δ y z) 3 1 (by decide), zero_mul, mul_zero, add_zero, zero_add]
    by_cases hy : N.idem y = 0
    · have hxy := e₁_δ_eq_zero (N := N) (x := x) (y := y) fun h' => one_ne_zero (h'.2 ▸ hy)
      simp only [e₁] at hxy
      simp [unitCoeff, hx, hy, e₁, hxy]
    · simp [unitCoeff, hx, hy, e₁]

/-- A structure that is not reduced has an idempotent arrow between two different generators. -/
theorem exists_unitCoeff_eq_one (h : ¬ N.IsReduced) :
    ∃ x y, x ≠ y ∧ unitCoeff N x y = 1 := by
  have h01 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  obtain ⟨x, y, hxy⟩ : ∃ x y, unitCoeff N x y = 1 := by
    simp only [TypeD.IsReduced, not_forall] at h
    obtain ⟨x, y, hxy⟩ := h
    refine ⟨x, y, h01 _ fun h0 => hxy ?_⟩
    simp only [unitCoeff] at h0
    split_ifs at h0 with hx
    · exact ⟨h0, e₁_δ_eq_zero fun h' => one_ne_zero (h'.1 ▸ hx)⟩
    · exact ⟨e₀_δ_eq_zero fun h' => hx h'.1, h0⟩
  by_contra hne
  simp only [not_exists, not_and] at hne
  obtain rfl : x = y := by
    by_contra h'
    exact hne x y h' hxy
  have := sum_unitCoeff_mul N x x
  rw [Finset.sum_eq_single x (fun z _ hz => by
    rw [(h01 (unitCoeff N x z)).mt (hne x z (Ne.symm hz)) |> not_not.1, zero_mul]) (by simp),
    hxy, mul_one] at this
  exact one_ne_zero this

/-- A coefficient with nonzero idempotent part squares to the idempotent. -/
theorem mul_self_eq_ι {a : TorusAlgebra} {i : ZMod 2} (ha : ι i * a * ι i = a)
    (h : (if i = 0 then e₀ a else e₁ a) = 1) : a * a = ι i := by
  have hz : i = 0 ∨ i = 1 := by clear h ha; revert i; decide
  rcases hz with rfl | rfl <;>
  · have k₀ := congrArg e₀ ha
    have k₁ := (congrArg e₁ ha).symm
    have k₂ := (congrArg r₁ ha).symm
    have k₃ := (congrArg r₂ ha).symm
    have k₄ := (congrArg r₃ ha).symm
    have k₅ := (congrArg r₁₂ ha).symm
    have k₆ := (congrArg r₂₃ ha).symm
    have k₇ := (congrArg r₁₂₃ ha).symm
    simp [mul_def, ι] at h k₀ k₁ k₂ k₃ k₄ k₅ k₆ k₇ ⊢
    ext <;> simp <;> simp_all [CharTwo.add_self_eq_zero] <;> grind

/-- An idempotent arrow between two different generators can be cancelled. -/
theorem exists_cancel {x y : G} (hxy : x ≠ y) (h1 : unitCoeff N x y = 1) :
    ∃ N' : TypeD {z // z ≠ x ∧ z ≠ y}, N.IsHomotopyEquivalent N' := by
  have hi : N.idem y = N.idem x := by
    by_contra hne
    have : ∀ i j : ZMod 2, j ≠ i → ¬ (i = 0 ∧ j = 0) ∧ ¬ (i = 1 ∧ j = 1) := by decide
    rw [unitCoeff, e₀_δ_eq_zero (this _ _ hne).1, e₁_δ_eq_zero (this _ _ hne).2, ite_self] at h1
    exact zero_ne_one h1
  set a := N.δ x y with ha
  have hac : ι (N.idem x) * a * ι (N.idem x) = a := by
    conv_rhs => rw [ha, ← N.idem_mul_δ_mul_idem x y, hi]
  have haa : a * a = ι (N.idem x) := mul_self_eq_ι hac h1
  set h : Matrix G G TorusAlgebra := Matrix.single y x a with hh
  have hc : N.IsCompatible N h := fun u v => by
    by_cases hu : y = u ∧ x = v
    · obtain ⟨rfl, rfl⟩ := hu
      rw [hh, Matrix.single_apply_same, hi, hac]
    · simp [hh, Matrix.single_apply, if_neg hu]
  have hhh : h * h = 0 := Matrix.single_mul_single_of_ne _ _ _ _ hxy _
  have hhdh : h * N.δ * h = h := by
    ext1 u v
    simp only [hh, Matrix.mul_apply, Matrix.single_apply, ite_mul, zero_mul, mul_ite, mul_zero,
      ite_and]
    by_cases hu : y = u <;> by_cases hv : x = v <;> simp [hu, hv, Finset.sum_ite_eq]
    subst hu hv
    rw [← ha, haa, ← hac, ← mul_assoc, ← mul_assoc, ι_mul_self]
  set P := N.idMatrix + N.δ * h + h * N.δ with hP
  have hPc : N.IsCompatible N P := isCompatible_add
    (isCompatible_add isCompatible_idMatrix (isCompatible_mul isCompatible_δ hc))
    (isCompatible_mul hc isCompatible_δ)
  have hPP : P * P = P := by
    have q₁ : N.δ * h * (N.δ * h) = N.δ * h := by
      conv_rhs => rw [← hhdh]
      simp only [Matrix.mul_assoc]
    have q₂ : h * N.δ * (h * N.δ) = h * N.δ := by
      conv_rhs => rw [← hhdh]
      simp only [Matrix.mul_assoc]
    have q₃ : N.δ * h * (h * N.δ) = 0 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc h, hhh, Matrix.zero_mul, Matrix.mul_zero]
    have q₄ : h * N.δ * (N.δ * h) = 0 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc N.δ, N.δ_mul_δ, Matrix.zero_mul, Matrix.mul_zero]
    have r₁ := idMatrix_mul (isCompatible_mul (isCompatible_δ (N := N)) hc)
    have r₂ := idMatrix_mul (isCompatible_mul hc (isCompatible_δ (N := N)))
    have r₃ := mul_idMatrix (isCompatible_mul (isCompatible_δ (N := N)) hc)
    have r₄ := mul_idMatrix (isCompatible_mul hc (isCompatible_δ (N := N)))
    simp only [hP, Matrix.mul_add, Matrix.add_mul, q₁, q₂, q₃, q₄, r₁, r₂, r₃, r₄,
      idMatrix_mul (isCompatible_idMatrix (N := N))]
    have e₁ := add_self (N.δ * h)
    have e₂ := add_self (h * N.δ)
    calc _ = N.idMatrix + N.δ * h + h * N.δ + (N.δ * h + N.δ * h) + (h * N.δ + h * N.δ) := by abel
      _ = _ := by rw [e₁, e₂, add_zero, add_zero]
  have hrow : ∀ v, P x v = 0 := by
    intro v
    simp only [hP, Matrix.add_apply, Matrix.mul_apply, hh, Matrix.single_apply, ite_and, mul_ite,
      mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, if_neg hxy.symm,
      Finset.sum_const_zero, add_zero]
    by_cases hv : x = v
    · subst hv
      simp [TypeD.idMatrix, ← ha, haa]
      exact Subtype.ext (Matrix.ext fun _ _ => CharTwo.add_self_eq_zero _)
    · simp [TypeD.idMatrix, hv]
  have hcol : ∀ u, P u y = 0 := by
    intro u
    simp only [hP, Matrix.add_apply, Matrix.mul_apply, hh, Matrix.single_apply, ite_and, mul_ite,
      mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, if_neg hxy,
      add_zero]
    by_cases hu : y = u
    · subst hu
      simp [TypeD.idMatrix, ← ha, haa, hi]
      exact Subtype.ext (Matrix.ext fun _ _ => CharTwo.add_self_eq_zero _)
    · simp [TypeD.idMatrix, hu, Ne.symm hu]
  have hfg : P.submatrix id (Subtype.val : {z // z ≠ x ∧ z ≠ y} → G) *
      P.submatrix Subtype.val id = P := by
    conv_rhs => rw [← hPP]
    ext1 u v
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id]
    rw [← Finset.sum_subtype (Finset.univ.filter fun z => z ≠ x ∧ z ≠ y) (by simp)
      (fun z => P u z * P z v), Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hzx : z = x
    · simp [hzx, hrow]
    · by_cases hzy : z = y
      · simp [hzy, hcol]
      · simp [hzx, hzy]
  have hgf : P.submatrix (Subtype.val : {z // z ≠ x ∧ z ≠ y} → G) id *
      P.submatrix id Subtype.val = Matrix.diagonal fun z => ι (N.idem z.1) := by
    rw [← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, hPP]
    ext1 b c
    rw [Matrix.submatrix_apply, hP, Matrix.add_apply, Matrix.add_apply]
    simp only [Matrix.mul_apply, hh, Matrix.single_apply, ite_and, mul_ite, mul_zero, ite_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simp [TypeD.idMatrix, Matrix.diagonal_apply, Subtype.val_inj, Ne.symm b.2.2, Ne.symm c.2.1]
  obtain ⟨N', -, hN'⟩ := exists_of_splitting N (fun z : {z // z ≠ x ∧ z ≠ y} => N.idem z.1)
    (f := P.submatrix id Subtype.val) (g := P.submatrix Subtype.val id) (h := h)
    (fun u b => hPc u b.1) (fun b u => hPc b.1 u) hc hfg hgf
  exact ⟨N', hN'⟩

/-- Every type D structure over the torus algebra is homotopy equivalent to a reduced one. -/
theorem exists_isReduced_isHomotopyEquivalent (N : TypeD G) :
    ∃ (n : ℕ) (N' : TypeD (Fin n)), N'.IsReduced ∧ N.IsHomotopyEquivalent N' := by
  suffices ∀ (n : ℕ) (M : TypeD (Fin n)),
      ∃ (m : ℕ) (M' : TypeD (Fin m)), M'.IsReduced ∧ M.IsHomotopyEquivalent M' by
    obtain ⟨N₁, h₁⟩ := exists_reindex N (Fintype.equivFin G).symm
    obtain ⟨m, N₂, hr, h₂⟩ := this _ N₁
    exact ⟨m, N₂, hr, isHomotopyEquivalent_trans h₁ h₂⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro M
    by_cases hr : M.IsReduced
    · exact ⟨n, M, hr, isHomotopyEquivalent_refl M⟩
    · obtain ⟨x, y, hxy, h1⟩ := exists_unitCoeff_eq_one hr
      obtain ⟨M₁, h₁⟩ := exists_cancel hxy h1
      obtain ⟨M₂, h₂⟩ := exists_reindex M₁ (Fintype.equivFin _).symm
      have hlt : Fintype.card {z : Fin n // z ≠ x ∧ z ≠ y} < n := by
        refine (Fintype.card_subtype_lt (x := x) (by simp)).trans_eq ?_
        exact Fintype.card_fin n
      obtain ⟨m, M₃, hr₃, h₃⟩ := ih _ hlt M₂
      exact ⟨m, M₃, hr₃, isHomotopyEquivalent_trans h₁ (isHomotopyEquivalent_trans h₂ h₃)⟩

/-- An entry between idempotents of the extended algebra. -/
theorem coe_extended_ι_mul_mul_ι_apply (i j : ZMod 2) (a : extendedTorusSubalgebra)
    (k l : Fin 4) : (ExtendedTorusAlgebra.ι i * a * ExtendedTorusAlgebra.ι j).1 k l =
      if sideIdem k = i ∧ sideIdem l = j then a.1 k l else 0 := by
  simp only [coe_extended_mul_apply, coe_extended_ι_apply, ite_and, ite_mul, mul_ite, one_mul,
    mul_one, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases h : sideIdem k = i <;> by_cases h' : sideIdem l = j <;> simp [h, h']

/-- A contracting homotopy on corners extends the structure. -/
theorem isExtendable_of_contraction (N : TypeD G) (e : Matrix (Corner N) (Corner N) (ZMod 2))
    (he : cornerMatrix N N N.δ * e + e * cornerMatrix N N N.δ = 1) : N.IsExtendable := by
  have hzero : ∀ x y k l, ¬ (N.idem x = sideIdem k ∧ N.idem y = sideIdem l) →
      cornerEntry e x y k l = 0 := fun x y k l h => dif_neg h
  let D : Matrix G G extendedTorusSubalgebra := fun x y =>
    ExtendedTorusAlgebra.ofTorus (N.δ x y) +
      ExtendedTorusAlgebra.epsPart (Matrix.of (cornerEntry e x y))
  have hD : ∀ x y k l, (D x y).1 k l =
      TrivSqZeroExt.inl ((N.δ x y).1 k l) + TrivSqZeroExt.inr (cornerEntry e x y k l) :=
    fun x y k l => rfl
  have hcompat : ∀ x y, ExtendedTorusAlgebra.ι (N.idem x) * D x y *
      ExtendedTorusAlgebra.ι (N.idem y) = D x y := fun x y => by
    refine Subtype.ext (Matrix.ext fun k l => ?_)
    rw [coe_extended_ι_mul_mul_ι_apply]
    split_ifs with h
    · rfl
    · have h' : ¬ (N.idem x = sideIdem k ∧ N.idem y = sideIdem l) :=
        fun hh => h ⟨hh.1.symm, hh.2.symm⟩
      rw [hD, coe_apply_eq_zero_of_isCompatible isCompatible_δ h', hzero x y k l h']
      simp
  have hsq : D * D = Matrix.diagonal fun x =>
      ExtendedTorusAlgebra.U * ExtendedTorusAlgebra.ι (N.idem x) := by
    refine Matrix.ext fun x z => Subtype.ext (Matrix.ext fun k l => ?_)
    have hU : ((Matrix.diagonal (fun x =>
        ExtendedTorusAlgebra.U * ExtendedTorusAlgebra.ι (N.idem x))) x z).1 k l =
          TrivSqZeroExt.inr (if x = z ∧ k = l ∧ sideIdem k = N.idem x then 1 else 0) := by
      by_cases hxz : x = z
      · subst hxz
        rw [Matrix.diagonal_apply_eq, coe_extended_mul_apply]
        simp only [coe_extended_ι_apply, mul_ite, mul_one, mul_zero, ite_and, Finset.sum_ite_eq',
          Finset.mem_univ, if_true]
        by_cases hkl : k = l
        · subst hkl
          split_ifs <;> simp_all [ExtendedTorusAlgebra.U, ExtendedTorusAlgebra.epsPart]
        · split_ifs <;>
            simp [ExtendedTorusAlgebra.U, ExtendedTorusAlgebra.epsPart, Matrix.one_apply_ne hkl]
      · simp [hxz]
    rw [hU, Matrix.mul_apply]
    simp only [AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply, coe_extended_mul_apply, hD]
    refine TrivSqZeroExt.ext ?_ ?_
    · simp only [TrivSqZeroExt.fst_sum, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add,
        TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
      have h := congrArg (fun a : TorusAlgebra => a.1 k l) (congrFun (congrFun N.δ_mul_δ x) z)
      simp only [Matrix.mul_apply, AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply,
        coe_mul_apply] at h
      exact h
    simp only [TrivSqZeroExt.snd_sum, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add,
      TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
      TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, add_zero, zero_add, smul_eq_mul,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    by_cases hkl : N.idem x = sideIdem k ∧ N.idem z = sideIdem l
    · have h := congrFun (congrFun he ⟨(x, k), hkl.1⟩) ⟨(z, l), hkl.2⟩
      simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib, Matrix.one_apply,
        Subtype.mk.injEq, Prod.mk.injEq] at h
      have hrhs : (if x = z ∧ k = l ∧ sideIdem k = N.idem x then (1 : ZMod 2) else 0) =
          if x = z ∧ k = l then 1 else 0 :=
        if_congr ⟨fun h' => ⟨h'.1, h'.2.1⟩, fun h' => ⟨h'.1, h'.2, hkl.1.symm⟩⟩ rfl rfl
      rw [hrhs, ← h, ← Fintype.sum_prod_type']
      refine Eq.trans ?_ (Finset.sum_subtype (Finset.univ.filter fun r : G × Fin 4 =>
        N.idem r.1 = sideIdem r.2) (by simp) (fun r =>
          (N.δ x r.1).1 k r.2 * cornerEntry e r.1 z r.2 l +
            cornerEntry e x r.1 k r.2 * (N.δ r.1 z).1 r.2 l)) |>.trans
        (Finset.sum_congr rfl fun r _ => ?_)
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun r _ => ?_
        split_ifs with hr
        · ring
        · rw [coe_apply_eq_zero_of_isCompatible isCompatible_δ fun h' => hr h'.2,
            hzero x r.1 k r.2 fun h' => hr h'.2]
          simp
      · simp only [cornerMatrix, cornerEntry]
        rw [dif_pos ⟨r.2, hkl.2⟩, dif_pos ⟨hkl.1, r.2⟩]
    · rw [if_neg fun h' => hkl ⟨h'.2.2.symm, by rw [← h'.1, ← h'.2.1, h'.2.2]⟩]
      refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun m _ => ?_
      by_cases hk : N.idem x = sideIdem k
      · rw [coe_apply_eq_zero_of_isCompatible (isCompatible_δ (N := N)) (x := y) (y := z)
            fun h' => hkl ⟨hk, h'.2⟩, hzero y z m l fun h' => hkl ⟨hk, h'.2⟩]
        simp
      · rw [coe_apply_eq_zero_of_isCompatible (isCompatible_δ (N := N)) (x := x) (y := y)
            fun h' => hk h'.1, hzero x y k m fun h' => hk h'.1]
        simp
  refine ⟨⟨N.idem, D, hcompat, hsq⟩, ?_⟩
  have hδ : D.map ExtendedTorusAlgebra.reduce = N.δ := by
    ext1 x y
    simp [D, Matrix.map, ExtendedTorusAlgebra.reduce_ofTorus, ExtendedTorusAlgebra.reduce_epsPart]
  cases N
  simp only [ExtendedTypeD.underlying] at hδ ⊢
  congr 1

/-- A type D structure is extendable exactly when its matrix on corners has a contraction. -/
theorem isExtendable_iff_exists_contraction (N : TypeD G) :
    N.IsExtendable ↔ ∃ e : Matrix (Corner N) (Corner N) (ZMod 2),
      cornerMatrix N N N.δ * e + e * cornerMatrix N N N.δ = 1 :=
  ⟨exists_contraction_of_isExtendable, fun ⟨e, he⟩ => isExtendable_of_contraction N e he⟩

/-- Extendability passes along homotopy equivalences. -/
theorem isExtendable_of_isHomotopyEquivalent (h : N.IsHomotopyEquivalent N')
    (he : N.IsExtendable) : N'.IsExtendable := by
  obtain ⟨f, g, l, k, hf, hg, -, hk, h₁, h₂, -, h₄⟩ := h
  obtain ⟨e, he⟩ := exists_contraction_of_isExtendable he
  set d := cornerMatrix N N N.δ
  set d' := cornerMatrix N' N' N'.δ
  set F := cornerMatrix N N' f
  set H := cornerMatrix N' N g
  set K := cornerMatrix N' N' k
  have cF : d * F = F * d' := by
    rw [← cornerMatrix_mul isCompatible_δ, ← cornerMatrix_mul hf, eq_of_add_eq_zero h₁]
  have cH : d' * H = H * d := by
    rw [← cornerMatrix_mul isCompatible_δ, ← cornerMatrix_mul hg, eq_of_add_eq_zero h₂]
  have hHF : H * F = 1 + d' * K + K * d' := by
    rw [← cornerMatrix_mul hg, h₄, ← cornerMatrix_idMatrix, ← cornerMatrix_mul isCompatible_δ,
      ← cornerMatrix_mul hk]
    rfl
  refine isExtendable_of_contraction N' (H * e * F + K) ?_
  have e₁ : d' * (H * e * F) + H * e * F * d' = H * F := by
    calc d' * (H * e * F) + H * e * F * d'
        = d' * H * e * F + H * e * (F * d') := by simp only [Matrix.mul_assoc]
      _ = H * (d * e + e * d) * F := by
          rw [cH, ← cF]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = H * F := by rw [he, Matrix.mul_one]
  rw [Matrix.mul_add, Matrix.add_mul, add_add_add_comm, e₁, hHF]
  rw [add_assoc (1 : Matrix (Corner N') (Corner N') (ZMod 2)), add_assoc,
    show d' * K + K * d' + (d' * K + K * d') = 0 from
      Matrix.ext fun a b => (Matrix.add_apply _ _ a b).trans (CharTwo.add_self_eq_zero _), add_zero]

/-- An extendable type D structure is homotopy equivalent to a reduced extendable one. -/
theorem exists_isReduced_isExtendable (N : TypeD G) (he : N.IsExtendable) :
    ∃ (n : ℕ) (N' : TypeD (Fin n)), N'.IsReduced ∧ N'.IsExtendable ∧
      N.IsHomotopyEquivalent N' :=
  let ⟨n, N', hr, h⟩ := exists_isReduced_isHomotopyEquivalent N
  ⟨n, N', hr, isExtendable_of_isHomotopyEquivalent h he, h⟩

end BorderedFloer.CurveExistence
