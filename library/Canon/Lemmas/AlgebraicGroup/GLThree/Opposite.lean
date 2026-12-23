/-
The opposite root subgroup of `GL₃` is determined by the root subgroup.
-/
import Canon.Lemmas.AlgebraicGroup.GLThree.Split

/-!
# The opposite root subgroup of `GL₃` is determined by the root subgroup

Let `r` be a root of `GL₃` over `ℝ` and `x_r(y) = 1 + y E_{ab}` its root subgroup. A
one-parameter family `v` of points of `GL₃` that is additive and matched with `x_r` as the lower
unipotent subgroup of `SL₂` is with the upper one, that is with
`x_r(T) v(-T⁻¹) x_r(T) = r^∨(T) · x_r(1) v(-1) x_r(1)` over the Laurent polynomials in `T`,
is the root subgroup `x_{-r}(y) = 1 + y E_{ba}` of the opposite root: the relation leaves no
choice.
-/

noncomputable section

open HopfAlgebra TensorProduct RootPairingExamples Polynomial

namespace HopfAlgebra.GLThree

/-- A real polynomial `P` with `P(-1/u) = α u² + β u + γ + δ u⁻¹` for all `u ≠ 0` is `γ - δ X`,
and `α = β = 0`. -/
theorem eq_of_eval_neg_inv {P : ℝ[X]} {α β γ δ : ℝ}
    (h : ∀ u : ℝ, u ≠ 0 → P.eval (-u⁻¹) = α * u ^ 2 + β * u + γ + δ * u⁻¹) :
    α = 0 ∧ β = 0 ∧ P = C γ - C δ * X := by
  have hinf : (Set.Ioi (0 : ℝ)).Infinite := Set.Ioi_infinite 0
  have key : ∀ s : ℝ, 0 < s → P.eval s = α * s⁻¹ ^ 2 - β * s⁻¹ + γ - δ * s := by
    intro s hs
    have := h (-s⁻¹) (by simpa using hs.ne')
    simp only [inv_neg, neg_neg, inv_inv] at this
    rw [this]
    ring
  have hα : α = 0 := by
    have hQ : X ^ 2 * P - C α + C β * X - C γ * X ^ 2 + C δ * X ^ 3 = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot _ (hinf.mono fun s hs => ?_)
      have hs0 : s ≠ 0 := (Set.mem_Ioi.mp hs).ne'
      simp only [Set.mem_ofPred_eq, IsRoot.def, eval_sub, eval_add, eval_mul, eval_X, eval_C,
        eval_pow, key s hs]
      field_simp
      ring
    simpa using congrArg (Polynomial.eval 0) hQ
  subst hα
  have hβ : β = 0 := by
    have hQ : X * P + C β - C γ * X + C δ * X ^ 2 = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot _ (hinf.mono fun s hs => ?_)
      have hs0 : s ≠ 0 := (Set.mem_Ioi.mp hs).ne'
      simp only [Set.mem_ofPred_eq, IsRoot.def, eval_sub, eval_add, eval_mul, eval_X, eval_C,
        eval_pow, key s hs]
      field_simp
      ring
    simpa using congrArg (Polynomial.eval 0) hQ
  subst hβ
  refine ⟨rfl, rfl, ?_⟩
  rw [← sub_eq_zero]
  refine Polynomial.eq_zero_of_infinite_isRoot _ (hinf.mono fun s hs => ?_)
  simp only [Set.mem_ofPred_eq, IsRoot.def, eval_sub, eval_mul, eval_X, eval_C, key s hs]
  ring

/-- Three distinct elements of `Fin 3` are all of them. -/
theorem eq_or_eq_or_eq_of_ne : ∀ {a b c : Fin 3}, a ≠ b → a ≠ c → b ≠ c →
    ∀ i : Fin 3, i = a ∨ i = b ∨ i = c := by
  decide

/-- The matrix `P` of polynomials with `P(0) = 1` and
`x_{ab}(u) P(-1/u) x_{ab}(u) = diag(u at a, u⁻¹ at b, 1) · N` for all real `u ≠ 0`, for a constant
matrix `N` and `x_{ab}(u) = 1 + u E_{ab}`, is `1 + X E_{ba}`. -/
theorem eq_elementary_of_matched {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (P : Fin 3 → Fin 3 → ℝ[X]) (N : Fin 3 → Fin 3 → ℝ)
    (h : ∀ u : ℝ, u ≠ 0 → ∀ i j,
      (P i j).eval (-u⁻¹) + (if i = a then u * (P b j).eval (-u⁻¹) else 0) +
        (if j = b then u * ((P i a).eval (-u⁻¹) +
          if i = a then u * (P b a).eval (-u⁻¹) else 0) else 0) =
      (if i = a then u else if i = b then u⁻¹ else 1) * N i j)
    (h0 : ∀ i j, (P i j).eval 0 = if i = j then 1 else 0) (i j : Fin 3) :
    P i j = elementary (b, a) X i j := by
  have hba' := hab.symm
  have hca' := hac.symm
  have hcb' := hbc.symm
  have mba : ∀ u : ℝ, u ≠ 0 → (P b a).eval (-u⁻¹) = u⁻¹ * N b a := fun u hu => by
    simpa [hab, hba'] using h u hu b a
  have mbc : ∀ u : ℝ, u ≠ 0 → (P b c).eval (-u⁻¹) = u⁻¹ * N b c := fun u hu => by
    simpa [hab, hba', hcb'] using h u hu b c
  have mbb : ∀ u : ℝ, u ≠ 0 → (P b b).eval (-u⁻¹) = u⁻¹ * N b b - N b a := fun u hu => by
    have h1 := h u hu b b
    simp only [hba', if_false, if_true, add_zero, mba u hu] at h1
    rw [← h1]
    field_simp
    ring
  have mca : ∀ u : ℝ, u ≠ 0 → (P c a).eval (-u⁻¹) = N c a := fun u hu => by
    simpa [hab, hca', hcb'] using h u hu c a
  have mcc : ∀ u : ℝ, u ≠ 0 → (P c c).eval (-u⁻¹) = N c c := fun u hu => by
    simpa [hca', hcb'] using h u hu c c
  have mcb : ∀ u : ℝ, u ≠ 0 → (P c b).eval (-u⁻¹) = N c b - u * N c a := fun u hu => by
    have h1 := h u hu c b
    simp only [hca', hcb', if_false, if_true, add_zero, mca u hu] at h1
    linear_combination h1
  have maa : ∀ u : ℝ, u ≠ 0 → (P a a).eval (-u⁻¹) = u * N a a - N b a := fun u hu => by
    have h1 := h u hu a a
    simp only [hab, if_false, if_true, add_zero, mba u hu] at h1
    rw [← h1]
    field_simp
    ring
  have mac : ∀ u : ℝ, u ≠ 0 → (P a c).eval (-u⁻¹) = u * N a c - N b c := fun u hu => by
    have h1 := h u hu a c
    simp only [hcb', if_false, if_true, add_zero, mbc u hu] at h1
    rw [← h1]
    field_simp
    ring
  have mab : ∀ u : ℝ, u ≠ 0 →
      (P a b).eval (-u⁻¹) = -N a a * u ^ 2 + (N a b + N b a) * u + -N b b + 0 * u⁻¹ :=
    fun u hu => by
      have h1 := h u hu a b
      simp only [if_true, mba u hu, mbb u hu, maa u hu] at h1
      have h2 : u * u⁻¹ = 1 := mul_inv_cancel₀ hu
      linear_combination h1 - (N b b + u * N b a) * h2
  have pba := eq_of_eval_neg_inv (P := P b a) (α := 0) (β := 0) (γ := 0) (δ := N b a)
    fun u hu => by rw [mba u hu]; ring
  have pbc := eq_of_eval_neg_inv (P := P b c) (α := 0) (β := 0) (γ := 0) (δ := N b c)
    fun u hu => by rw [mbc u hu]; ring
  have pbb := eq_of_eval_neg_inv (P := P b b) (α := 0) (β := 0) (γ := -N b a) (δ := N b b)
    fun u hu => by rw [mbb u hu]; ring
  have pca := eq_of_eval_neg_inv (P := P c a) (α := 0) (β := 0) (γ := N c a) (δ := 0)
    fun u hu => by rw [mca u hu]; ring
  have pcc := eq_of_eval_neg_inv (P := P c c) (α := 0) (β := 0) (γ := N c c) (δ := 0)
    fun u hu => by rw [mcc u hu]; ring
  have pcb := eq_of_eval_neg_inv (P := P c b) (α := 0) (β := -N c a) (γ := N c b) (δ := 0)
    fun u hu => by rw [mcb u hu]; ring
  have paa := eq_of_eval_neg_inv (P := P a a) (α := 0) (β := N a a) (γ := -N b a) (δ := 0)
    fun u hu => by rw [maa u hu]; ring
  have pac := eq_of_eval_neg_inv (P := P a c) (α := 0) (β := N a c) (γ := -N b c) (δ := 0)
    fun u hu => by rw [mac u hu]; ring
  have pab := eq_of_eval_neg_inv (P := P a b) mab
  have e1 : ∀ {p : ℝ[X]} {γ δ : ℝ}, p = C γ - C δ * X → p.eval 0 = γ := fun hp => by
    rw [hp]; simp
  have nba : N b a = -1 := by
    have := e1 paa.2.2
    rw [h0, if_pos rfl] at this
    linarith
  have nbc : N b c = 0 := by
    have := e1 pac.2.2
    rw [h0, if_neg hac] at this
    linarith
  have nbb : N b b = 0 := by
    have := e1 pab.2.2
    rw [h0, if_neg hab] at this
    linarith
  have nca : N c a = 0 := by
    have := e1 pca.2.2
    rw [h0, if_neg hca'] at this
    linarith
  have ncc : N c c = 1 := by
    have := e1 pcc.2.2
    rw [h0, if_pos rfl] at this
    linarith
  have ncb : N c b = 0 := by
    have := e1 pcb.2.2
    rw [h0, if_neg hcb'] at this
    linarith
  have hi := eq_or_eq_or_eq_of_ne hab hac hbc i
  have hj := eq_or_eq_or_eq_of_ne hab hac hbc j
  unfold elementary
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
  · rw [paa.2.2, nba]; simp
  · rw [pab.2.2, nbb]; simp [hab, Prod.ext_iff]
  · rw [pac.2.2, nbc]; simp [hac, hab, Prod.ext_iff]
  · rw [pba.2.2, nba]; simp [hba']
  · rw [pbb.2.2, nba, nbb]; simp
  · rw [pbc.2.2, nbc]; simp [hbc, hca']
  · rw [pca.2.2, nca]; simp [hca', hcb']
  · rw [pcb.2.2, ncb]; simp [hcb']
  · rw [pcc.2.2, ncc]; simp

/-- Evaluation of real Laurent polynomials at a nonzero real number. -/
def evalAt (u : ℝˣ) : LaurentPolynomial ℝ →ₐ[ℝ] ℝ :=
  AddMonoidAlgebra.lift ℝ ℝ ℤ ((Units.coeHom ℝ).comp (zpowersHom ℝˣ u))

/-- The evaluation at `u` sends the variable `T` to `u`. -/
theorem evalAt_universalUnit (u : ℝˣ) :
    evalAt u (universalUnit ℝ : LaurentPolynomial ℝ) = u := by
  change AddMonoidAlgebra.lift ℝ ℝ ℤ ((Units.coeHom ℝ).comp (zpowersHom ℝˣ u))
    (AddMonoidAlgebra.single (1 : ℤ) (1 : ℝ)) = u
  rw [AddMonoidAlgebra.lift_single]
  simp

/-- The evaluation at `u` sends `T ^ z` to `u ^ z`. -/
theorem evalAt_universalUnit_zpow (u : ℝˣ) (z : ℤ) :
    evalAt u ((universalUnit ℝ ^ z : (LaurentPolynomial ℝ)ˣ) : LaurentPolynomial ℝ) =
      ((u ^ z : ℝˣ) : ℝ) := by
  have h : Units.map (evalAt u : LaurentPolynomial ℝ →* ℝ) (universalUnit ℝ) = u :=
    Units.ext (evalAt_universalUnit u)
  conv_rhs => rw [← h, ← map_zpow]
  rfl

/-- The evaluation at `u` sends `T⁻¹` to `u⁻¹`. -/
theorem evalAt_universalUnit_inv (u : ℝˣ) :
    evalAt u ((universalUnit ℝ)⁻¹ : (LaurentPolynomial ℝ)ˣ) = (u : ℝ)⁻¹ := by
  have h := evalAt_universalUnit_zpow u (-1)
  rwa [zpow_neg_one, zpow_neg_one, Units.val_inv_eq_inv_val] at h

/-- A ring homomorphism maps the unitriangular matrix `1 + y E_{ab}` entry by entry. -/
theorem map_elementary {A B F : Type*} [CommRing A] [CommRing B] [FunLike F A B]
    [RingHomClass F A B] (f : F) (ab : Fin 3 × Fin 3) (y : A) (i j : Fin 3) :
    f (elementary ab y i j) = elementary ab (f y) i j := by
  unfold elementary
  split_ifs <;> simp

/-- Left multiplication by the unitriangular matrix `1 + y E_{ab}` adds `y` times the row `b` to
the row `a`. -/
theorem sum_elementary_mul {A : Type*} [CommRing A] {a b : Fin 3} (hab : a ≠ b) (y : A)
    (f : Fin 3 → A) (i : Fin 3) :
    ∑ m, elementary (a, b) y i m * f m = f i + if i = a then y * f b else 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases i <;>
    simp [elementary, Fin.sum_univ_three] at hab ⊢ <;> ring

/-- Right multiplication by the unitriangular matrix `1 + y E_{ab}` adds `y` times the column `a`
to the column `b`. -/
theorem sum_mul_elementary {A : Type*} [CommRing A] {a b : Fin 3} (hab : a ≠ b) (y : A)
    (f : Fin 3 → A) (j : Fin 3) :
    ∑ l, f l * elementary (a, b) y l j = f j + if j = b then y * f a else 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases j <;>
    simp [elementary, Fin.sum_univ_three] at hab ⊢ <;> ring

/-- The coordinates of the coroot of the root `e_a - e_b` of `GL₃`: `1` at `a`, `-1` at `b`. -/
theorem coroot_coord (r : Fin 6) (i : Fin 3) :
    (![(gl3Root r).1, (gl3Root r).2.1, (gl3Root r).2.2] i : ℤ) =
      if i = (pos r).1 then 1 else if i = (pos r).2 then -1 else 0 := by
  revert r i
  decide

/-- The two indices of a root of `GL₃` are distinct, and there is a third one. -/
theorem exists_third (r : Fin 6) :
    ∃ c : Fin 3, (pos r).1 ≠ (pos r).2 ∧ (pos r).1 ≠ c ∧ (pos r).2 ≠ c := by
  revert r
  decide

/-- The matrix of a one-parameter subgroup of `GL₃` at the parameter `0` is the identity. -/
theorem eval_zero_eq_one_of_add (v : GL3 ℝ →ₐ[ℝ] ℝ[X])
    (hadd : rootPoint v (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) =
      rootPoint v (MvPolynomial.X 0) * rootPoint v (MvPolynomial.X 1)) (i j : Fin 3) :
    (v (x i j)).eval 0 = if i = j then 1 else 0 := by
  set w : GL3 ℝ →ₐ[ℝ] ℝ := (Polynomial.aeval (0 : ℝ)).comp v
  set A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => w (x i j)
  have key : A * A = A := by
    ext i j
    have h := congrArg
      (fun p : Points ℝ (GL3 ℝ) (MvPolynomial (Fin 2) ℝ) => p.val.ofConv (x i j)) hadd
    simp only [mul_val, rootPoint_val] at h
    have h2 := congrArg (MvPolynomial.aeval (fun _ : Fin 2 => (0 : ℝ))) h
    simp only [map_add, map_mul, map_sum, ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X,
      add_zero] at h2
    rw [Matrix.mul_apply]
    exact h2.symm
  have hd : w (det3 (x (k := ℝ))) * w dinv = 1 := by rw [← map_mul, det_mul_dinv, map_one]
  rw [map_det3, det3_eq_det] at hd
  have hdet : IsUnit A.det := IsUnit.of_mul_eq_one _ hd
  have hA1 : A = 1 := by
    have h := congrArg (A⁻¹ * ·) key
    rwa [← mul_assoc, Matrix.nonsing_inv_mul _ hdet, one_mul] at h
  have h := congrFun (congrFun hA1 i) j
  rwa [Matrix.one_apply] at h

/-- Uniqueness of the opposite one-parameter subgroup of `GL₃`: a one-parameter family `v` that is
additive and matched with the root subgroup `x_r` of the root `r` is the root subgroup of the
root `-r`, which has the index `gl3.reflectionPerm r r`. -/
theorem rootHom_eq_of_matched (r : Fin 6) (v : GL3 ℝ →ₐ[ℝ] ℝ[X])
    (hadd : rootPoint v (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) =
      rootPoint v (MvPolynomial.X 0) * rootPoint v (MvPolynomial.X 1))
    (hm : rootPoint (rootHomGL3 ℝ r) (universalUnit ℝ : LaurentPolynomial ℝ) *
        rootPoint v (-(↑(universalUnit ℝ)⁻¹ : LaurentPolynomial ℝ)) *
        rootPoint (rootHomGL3 ℝ r) (universalUnit ℝ : LaurentPolynomial ℝ) =
      torusPoint (torusGL3 ℝ : GL3 ℝ →ₐ[ℝ] AddMonoidAlgebra ℝ XG)
          (cocharacterPoint (gl3.coroot' r) (universalUnit ℝ)) *
        (rootPoint (rootHomGL3 ℝ r) (1 : LaurentPolynomial ℝ) *
          rootPoint v (-1 : LaurentPolynomial ℝ) *
          rootPoint (rootHomGL3 ℝ r) (1 : LaurentPolynomial ℝ))) :
    v = rootHomGL3 ℝ (gl3.reflectionPerm r r) := by
  have h0 := eval_zero_eq_one_of_add v hadd
  have e : ∀ (i j : Fin 3) (u : ℝˣ), evalAt u
      ((rootPoint (rootHomGL3 ℝ r) (universalUnit ℝ : LaurentPolynomial ℝ) *
        rootPoint v (-(↑(universalUnit ℝ)⁻¹ : LaurentPolynomial ℝ)) *
        rootPoint (rootHomGL3 ℝ r) (universalUnit ℝ : LaurentPolynomial ℝ)).val.ofConv (x i j)) =
      evalAt u ((torusPoint (torusGL3 ℝ : GL3 ℝ →ₐ[ℝ] AddMonoidAlgebra ℝ XG)
          (cocharacterPoint (gl3.coroot' r) (universalUnit ℝ)) *
        (rootPoint (rootHomGL3 ℝ r) (1 : LaurentPolynomial ℝ) *
          rootPoint v (-1 : LaurentPolynomial ℝ) *
          rootPoint (rootHomGL3 ℝ r) (1 : LaurentPolynomial ℝ))).val.ofConv (x i j)) :=
    fun i j u => by rw [hm]
  simp only [mul_val, rootPoint_rootHomGL3_x, torusPoint_torusGL3_x,
    cocharacterPoint_coroot'_e] at e
  simp only [rootPoint_val, map_sum, map_mul, ← Polynomial.aeval_algHom_apply, map_neg, map_one,
    evalAt_universalUnit_inv, apply_ite (evalAt _), map_zero, evalAt_universalUnit_zpow,
    Polynomial.coe_aeval_eq_eval] at e
  simp only [map_elementary, evalAt_universalUnit, map_one, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, coroot_coord] at e
  obtain ⟨N, hN⟩ : ∃ N : Fin 3 → Fin 3 → ℝ, ∀ i j, N i j = ∑ l,
      (∑ m, elementary (pos r) 1 i m * eval (-1) (v (x m l))) * elementary (pos r) 1 l j :=
    ⟨_, fun _ _ => rfl⟩
  simp only [← hN] at e
  obtain ⟨c, hab, hac, hbc⟩ := exists_third r
  refine algHom_ext fun i j => ?_
  rw [rootHomGL3_x, pos_reflectionPerm_self]
  refine eq_elementary_of_matched hab hac hbc (fun i j => v (x i j)) N (fun u hu i j => ?_) h0 i j
  have h := e i j (Units.mk0 u hu)
  rw [show pos r = ((pos r).1, (pos r).2) from rfl] at h
  simp only [sum_elementary_mul hab, sum_mul_elementary hab, Units.val_mk0] at h
  rw [h]
  congr 1
  split_ifs <;> simp

end HopfAlgebra.GLThree
