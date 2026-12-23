/-
The relations of SL(2, ℤ) for the matrices of SU(N).
-/
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.KnotMatrix

/-!
# The relations of `S` and `T`

The matrices of `SU(N)` conjugate the operators of the torus knots like the automorphisms `σ` and
`τ₋` of the double affine Hecke algebra.  The only matrices that commute with all these operators
are the scalars, so `S` and `T` satisfy the relations of the automorphisms up to scalars.

## Main results

* `DAHA.TypeA.exists_refinedMatrix_relations`: the relations.
-/

noncomputable section

open MvPolynomial Finset

namespace DAHA.TypeA

/-- Two matrices that conjugate the diagonal matrices `D_i` and the `S⁻¹ D_i S` in one way agree up
to a factor, if `S` is the matrix of the values of the `D_i`, up to factors of the rows. -/
theorem exists_smul_of_conj_diagonal {B : Type*} [Fintype B] [DecidableEq B]
    {S U V : (Matrix B B ℂ)ˣ} {a : B → ℂ} {D : B → B → ℂ} (hS : ∀ i j, S.val i j = a i * D j i)
    {o : B} (ho : ∀ i, D o i = 1)
    (h1 : ∀ i, U.val * Matrix.diagonal (D i) * (U⁻¹).val =
      V.val * Matrix.diagonal (D i) * (V⁻¹).val)
    (h2 : ∀ i, U.val * ((S⁻¹).val * Matrix.diagonal (D i) * S.val) * (U⁻¹).val =
      V.val * ((S⁻¹).val * Matrix.diagonal (D i) * S.val) * (V⁻¹).val) :
    ∃ c : ℂ, U.val = c • V.val := by
  have hR : ∀ X : Matrix B B ℂ, U.val * X * (U⁻¹).val = V.val * X * (V⁻¹).val →
      (V⁻¹ * U).val * X = X * (V⁻¹ * U).val := fun X h => by
    have h3 : U.val * X = V.val * X * (V⁻¹).val * U.val := by
      rw [← h, mul_assoc _ (U⁻¹).val, Units.inv_mul, mul_one]
    rw [Units.val_mul, mul_assoc, h3, ← mul_assoc, ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul,
      mul_assoc]
  set R := (V⁻¹ * U).val
  have hne : ∀ i, a i ≠ 0 := fun i h => by
    have := congrFun (congrFun (Units.mul_inv S) i) i
    rw [Matrix.mul_apply, sum_eq_zero fun j _ => by rw [hS, h, zero_mul, zero_mul],
      Matrix.one_apply_eq] at this
    exact zero_ne_one this
  have hsep : ∀ i j, i ≠ j → ∃ l, D l i ≠ D l j := fun i j hij => by
    by_contra! h
    have h3 : ∀ l, (a i)⁻¹ * S.val i l = (a j)⁻¹ * S.val j l := fun l => by
      rw [hS, hS, inv_mul_cancel_left₀ (hne i), inv_mul_cancel_left₀ (hne j), h]
    have h4 : (a i)⁻¹ * (S.val * (S⁻¹).val) i i = (a j)⁻¹ * (S.val * (S⁻¹).val) j i := by
      simp only [Matrix.mul_apply, mul_sum, ← mul_assoc, h3]
    rw [Units.mul_inv, Matrix.one_apply_eq, Matrix.one_apply_ne hij.symm, mul_zero, mul_one] at h4
    exact inv_ne_zero (hne i) h4
  have hdiag : ∀ i j, i ≠ j → R i j = 0 := fun i j hij => by
    obtain ⟨l, hl⟩ := hsep i j hij
    have := congrFun (congrFun (hR _ (h1 l)) i) j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm, ← sub_eq_zero, ← sub_mul] at this
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hl.symm)
  have hO : ∀ i j, ((S⁻¹).val * Matrix.diagonal (D i) * S.val) j o = if j = i then 1 else 0 :=
    fun i j => by
      have : ∀ l, (Matrix.diagonal (D i) * S.val) l o = S.val l i := fun l => by
        rw [Matrix.diagonal_mul, hS, hS, ho, mul_one, mul_comm]
      rw [mul_assoc, Matrix.mul_apply]
      simp only [this]
      rw [← Matrix.mul_apply, Units.inv_mul, Matrix.one_apply]
  have hc : R = R o o • 1 := Matrix.ext fun i j => by
    rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs with hij
    · subst hij
      have := congrFun (congrFun (hR _ (h2 i)) i) o
      rw [Matrix.mul_apply, Matrix.mul_apply, sum_eq_single i, sum_eq_single o] at this
      · rwa [hO, if_pos rfl, mul_one, one_mul, ← mul_one (R o o)] at this
      · exact fun j _ hj => by rw [hdiag j o hj, mul_zero]
      · simp
      · exact fun j _ hj => by rw [hO, if_neg hj, mul_zero]
      · simp
    · rw [hdiag i j hij, mul_zero]
  exact ⟨R o o, by rw [← one_mul U.val, ← Units.mul_inv V, mul_assoc, ← Units.val_mul,
    show (V⁻¹ * U).val = _ from hc, mul_smul_comm, mul_one]⟩

section Operators

variable {n k β : ℕ} {r v z : ℂˣ} {B : Finset YoungDiagram} {M : B → symmetricLaurent ℂ n}

/-- The automorphisms `σ τ₋ σ` and `τ₋⁻¹ σ τ₋⁻¹` are the same. -/
theorem tauWord_sigma_braid (H : ScaledAlgebra n (r ^ 2) 1 v) :
    tauWord n r v sigmaWord (tauWord n r v (FreeGroup.of 1) (tauWord n r v sigmaWord H)) =
      tauWord n r v (FreeGroup.of 1)⁻¹ (tauWord n r v sigmaWord
        (tauWord n r v (FreeGroup.of 1)⁻¹ H)) := by
  have e : tauWord n r v (FreeGroup.of 0) * (tauWord n r v (FreeGroup.of 1))⁻¹ *
      tauWord n r v (FreeGroup.of 0) = (tauWord n r v (FreeGroup.of 1))⁻¹ *
      tauWord n r v (FreeGroup.of 0) * (tauWord n r v (FreeGroup.of 1))⁻¹ :=
    scalarTauWord_braid n (r ^ 2) 1 v r
  have h : tauWord n r v sigmaWord * tauWord n r v (FreeGroup.of 1) * tauWord n r v sigmaWord =
      (tauWord n r v (FreeGroup.of 1))⁻¹ * tauWord n r v sigmaWord *
        (tauWord n r v (FreeGroup.of 1))⁻¹ := by
    simp only [sigmaWord, map_mul, map_inv]
    generalize tauWord n r v (FreeGroup.of 0) = x at e ⊢
    generalize tauWord n r v (FreeGroup.of 1) = y at e ⊢
    calc x * y⁻¹ * x * y * (x * y⁻¹ * x) = y⁻¹ * x * (x * y⁻¹ * x) := by rw [e]; group
      _ = y⁻¹ * (x * y⁻¹ * x) * y⁻¹ := (congrArg (y⁻¹ * x * ·) e).trans (by group)
  rw [map_inv]
  exact DFunLike.congr_fun h H

/-- The fourth power of `σ` fixes the symmetric polynomials in the `X`. -/
theorem tauWord_sigma_four {P : Laurent ℂ n} (hP : ∀ i, simpleSwap i P = P) :
    tauWord n r v sigmaWord (tauWord n r v sigmaWord (tauWord n r v sigmaWord
      (tauWord n r v sigmaWord (ofLaurent P : Algebra n (r ^ 2) v)))) = ofLaurent P := by
  have h : ∀ {f : Laurent ℂ n}, (∀ i, simpleSwap i f = f) → tauWord n r v sigmaWord
      (tauWord n r v sigmaWord (ofLaurent f : Algebra n (r ^ 2) v)) = ofLaurent (invertVars f) :=
    fun {f} hf => by
      rw [← AlgEquiv.mul_apply, ← map_mul, tauWord_eq_scalarTauWord]
      exact scalarTauWord_sigma_sq_ofLaurent (by rw [mul_one, sq]) hf
  rw [h hP, h (simpleSwap_invertVars hP), invertVars_invertVars]

/-- A charged operator determines the one of the states. -/
theorem IsChargedOperator.unique (hL : IsRefinedLevel n k β r v) [NeZero (k + β * (n + 1))]
    (hB : ∀ i : YoungDiagram, i ∈ B ↔ i.colLen 0 ≤ n ∧ i.rowLen 0 ≤ k)
    (hM : ∀ i : B, IsMacdonaldSpecialization r v i (M i : Laurent ℂ n))
    {p : Fin 2 → ℤ} {H : ScaledAlgebra n (r ^ 2) 1 v} {X Y : Module.End ℂ (TorusSpace n r v)}
    {X' Y' : Module.End ℂ (B → ℂ)} (hX : IsChargedOperator z M p H X X')
    (hY : IsChargedOperator z M p H Y Y') : X' = Y' := by
  obtain rfl := actsOnTorusSpace_unique hX.acts hY.acts
  refine LinearMap.ext fun w => sub_eq_zero.1 (funext fun i => ?_)
  have h := (hX.shifts (i.1.card - p 1) w).symm.trans (hY.shifts (i.1.card - p 1) w)
  rw [sub_add_cancel] at h
  have h1 := smul_right_injective _ (Units.ne_zero _) h
  refine apply_eq_zero_of_chargeMap hL hB hM ?_
  rw [map_sub, sub_eq_zero]
  exact h1

section Letters

variable {S T : (Module.End ℂ (TorusSpace n r v))ˣ} {S' T' : (Module.End ℂ (B → ℂ))ˣ} {L : ℕ}
  {c : ℂ} {D : ℂˣ} (hL : IsRefinedLevel n k β r v) [NeZero (k + β * (n + 1))]
  (hB : ∀ i : YoungDiagram, i ∈ B ↔ i.colLen 0 ≤ n ∧ i.rowLen 0 ≤ k)
  (hM : ∀ i : B, IsMacdonaldSpecialization r v i (M i : Laurent ℂ n))
  (hz : IsPrimitiveRoot (z ^ 2) L) (hL0 : (L : ℂ) ≠ 0)
  (hU : ∀ s : ℤ, chargeMap r v M (s + L) = chargeMap r v M s)
  (hS : ∀ (s : ℤ) w, c • S.val (chargeMap r v M s w) =
    ∑ i ∈ range L, ((z ^ (2 * i * s) : ℂˣ) : ℂ) • chargeMap r v M i (S'.val w))
  (hT : ∀ (s : ℤ) w, T.val (chargeMap r v M s w) =
    ((z ^ s ^ 2 * D ^ (-s) : ℂˣ) : ℂ) • chargeMap r v M s (T'.val w))
  (hSact : ∀ H ∈ finiteHeckeCentralizer n r v, ∀ A, ActsOnTorusSpace H A →
    ActsOnTorusSpace (tauWord n r v sigmaWord H) (S.val * A * (S⁻¹).val))
  (hTact : ∀ H ∈ finiteHeckeCentralizer n r v, ∀ A, ActsOnTorusSpace (scaleHom D⁻¹ 1 H) A →
    ActsOnTorusSpace (tauWord n r v (FreeGroup.of 1) H) ((T⁻¹).val * A * T.val))
  {p : Fin 2 → ℤ} {H : ScaledAlgebra n (r ^ 2) 1 v} {X : Module.End ℂ (TorusSpace n r v)}
  {X' : Module.End ℂ (B → ℂ)} (h : IsChargedOperator z M p H X X')

include h hL hB hM hz hL0 hU hS hT hSact hTact in
/-- `S T⁻¹ S` and `T S T` conjugate a charged operator in one way. -/
theorem IsChargedOperator.conj_braid :
    (S' * T'⁻¹ * S').val * X' * ((S' * T'⁻¹ * S')⁻¹).val =
      (T' * S' * T').val * X' * ((T' * S' * T')⁻¹).val := by
  have h1 := ((h.conj_S hz hL0 hU hS hSact).conj_T_inv hT hTact).conj_S hz hL0 hU hS hSact
  have h2 := ((h.conj_T hL hT hTact).conj_S hz hL0 hU hS hSact).conj_T hL hT hTact
  rw [tauWord_sigma_braid] at h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
  rw [show p 1 + -(p 0 + p 1) = -p 0 by ring, show -(p 0 + p 1) = -(p 1 - -p 0) by ring] at h2
  simpa only [Units.val_mul, mul_inv_rev, inv_inv, mul_assoc] using h1.unique hL hB hM h2

include h hL hB hM hz hL0 hU hS hSact in
/-- The fourth power of `S` commutes with a charged operator if that of `σ` fixes its element. -/
theorem IsChargedOperator.conj_pow_four (hH : tauWord n r v sigmaWord (tauWord n r v sigmaWord
      (tauWord n r v sigmaWord (tauWord n r v sigmaWord H))) = H) :
    (S' ^ 4).val * X' * ((S' ^ 4)⁻¹).val = X' := by
  have h1 := (((h.conj_S hz hL0 hU hS hSact).conj_S hz hL0 hU hS hSact).conj_S hz hL0 hU hS
    hSact).conj_S hz hL0 hU hS hSact
  rw [hH] at h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_neg] at h1
  rw [show ![p 0, p 1] = p from funext fun i => by fin_cases i <;> rfl] at h1
  simpa only [pow_succ, pow_zero, one_mul, mul_inv_rev, Units.val_mul, mul_assoc] using
    h1.unique hL hB hM h

end Letters

open Classical in
/-- **The relations of `S` and `T`** for `SU(N)`: the fourth power of `S` is a scalar, and
`S T⁻¹ S` is a multiple of `T S T`. -/
theorem exists_refinedMatrix_relations (hL : IsRefinedLevel n k β r v) (hz : z ^ (n + 1) = r)
    (hζ : IsPrimitiveRoot (z ^ 2) ((n + 1) * (k + β * (n + 1)))) (hn : 1 ≤ n)
    (hB : ∀ i : YoungDiagram, i ∈ B ↔ i.colLen 0 ≤ n ∧ i.rowLen 0 ≤ k)
    (hM : ∀ i : B, IsMacdonaldSpecialization r v i (M i : Laurent ℂ n)) {S T : (Matrix B B ℂ)ˣ}
    (hS : ∀ i j, S.val i j =
      refinedSMatrix hM (Or.inr hz) 1 i j / macdonaldNormRatio n β (r ^ 2) i.1)
    (hT : T.val = refinedTMatrix hM (Or.inr hz) 1) :
    (∃ c : ℂ, (S ^ 4).val = c • 1) ∧ ∃ c : ℂ, (S * T⁻¹ * S).val = c • (T * S * T).val := by
  have : NeZero (k + β * (n + 1)) := ⟨by have := hL.level_pos; omega⟩
  obtain ⟨S₁, T₁, hS₁, hT₁, hSact, hTact⟩ := exists_torus_matrices hL hB hM hz hζ hn hS hT
  set φ : Matrix B B ℂ →* Module.End ℂ (B → ℂ) :=
    (Matrix.toLinAlgEquiv' : Matrix B B ℂ ≃ₐ[ℂ] _).toAlgHom.toMonoidHom
  have hφ : Function.Injective φ := (Matrix.toLinAlgEquiv' : Matrix B B ℂ ≃ₐ[ℂ] _).injective
  have hSrel : ∀ (s : ℤ) w, ((n + 1 : ℕ) : ℂ) • S₁.val (chargeMap r v M s w) =
      ∑ i ∈ range ((n + 1) * (k + β * (n + 1))), ((z ^ (2 * i * s) : ℂˣ) : ℂ) •
        chargeMap r v M i ((Units.map φ S).val w) := fun s w => hS₁ s w
  have hTrel : ∀ (s : ℤ) w, T₁.val (chargeMap r v M s w) =
      ((z ^ s ^ 2 * (r ^ (k + β)) ^ (-s) : ℂˣ) : ℂ) •
        chargeMap r v M s ((Units.map φ T).val w) := fun s w => hT₁ s w
  have hL0 : (((n + 1) * (k + β * (n + 1)) : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (mul_ne_zero n.succ_ne_zero (NeZero.ne _))
  have hU := chargeMap_add hL hB hM
  set o : B := ⟨⊥, (hB ⊥).2
    ⟨colLen_le_of_rowLen_eq_zero (by rw [rowLen_bot]), by rw [rowLen_bot]; exact Nat.zero_le k⟩⟩
  obtain ⟨hMo, -⟩ := vacuum_eq_one hL hB hM (o := o) rfl
  set D : B → B → ℂ := fun i j => valueAtWeight r v z j (M i : Laurent ℂ n)
  have hSD : ∀ i j, S.val i j = valueAtWeight r v z ⊥ (M i : Laurent ℂ n) /
      macdonaldNormRatio n β (r ^ 2) i.1 * D j i := fun i j => by
    rw [hS, refinedSMatrix, Units.val_one, one_mul, mul_div_right_comm]
  have hDo : ∀ i, D o i = 1 := fun i => by
    rw [show D o i = valueAtWeight r v z i (M o : Laurent ℂ n) from rfl, hMo, map_one]
  have hX : ∀ i, ∃ A : Module.End ℂ (TorusSpace n r v),
      IsChargedOperator z M ![0, i.1.card] (ofLaurent (M i : Laurent ℂ n) : Algebra n (r ^ 2) v) A
        (φ ((S⁻¹).val * Matrix.diagonal (D i) * S.val)) := fun i =>
    exists_isChargedOperator hL hB hM hz hζ hS₁ hSact (mem_symmetricLaurent.1 (M i).2)
      (hM i).sum_eq_card fun a b => by
        rw [mul_assoc, Units.mul_inv_cancel_left, Matrix.diagonal_mul]
  have hY : ∀ i, ∃ A : Module.End ℂ (TorusSpace n r v),
      IsChargedOperator z M ![i.1.card, 0] (tauWord n r v sigmaWord
        (ofLaurent (M i : Laurent ℂ n) : Algebra n (r ^ 2) v)) A (φ (Matrix.diagonal (D i))) :=
    fun i => by
      obtain ⟨A, hA⟩ := hX i
      have h := hA.conj_S hζ hL0 hU hSrel hSact
      rw [← map_inv, Units.coe_map, Units.coe_map, ← map_mul, ← map_mul, mul_assoc (S⁻¹).val,
        Units.mul_inv_cancel_left, Units.mul_inv_cancel_right] at h
      exact ⟨_, by simpa using h⟩
  have hσ := fun i => tauWord_sigma_four (r := r) (v := v) (mem_symmetricLaurent.1 (M i).2)
  constructor
  · have h4 : ∀ {p : Fin 2 → ℤ} {H : ScaledAlgebra n (r ^ 2) 1 v}
        {A : Module.End ℂ (TorusSpace n r v)} {X : Matrix B B ℂ},
        IsChargedOperator z M p H A (φ X) → tauWord n r v sigmaWord (tauWord n r v sigmaWord
          (tauWord n r v sigmaWord (tauWord n r v sigmaWord H))) = H →
        (S ^ 4).val * X * ((S ^ 4)⁻¹).val = (1 : (Matrix B B ℂ)ˣ).val * X * (1⁻¹ : _ˣ).val :=
      fun {p H A X} h hH => by
        have h1 := h.conj_pow_four hL hB hM hζ hL0 hU hSrel hSact hH
        simp only [← map_inv, ← map_pow, Units.coe_map, ← map_mul] at h1
        rw [hφ h1, inv_one, Units.val_one, one_mul, mul_one]
    refine exists_smul_of_conj_diagonal (V := 1) hSD hDo (fun i => ?_) fun i => ?_
    · obtain ⟨A, hA⟩ := hY i
      exact h4 hA (congrArg _ (hσ i))
    · obtain ⟨A, hA⟩ := hX i
      exact h4 hA (hσ i)
  · have hb : ∀ {p : Fin 2 → ℤ} {H : ScaledAlgebra n (r ^ 2) 1 v}
        {A : Module.End ℂ (TorusSpace n r v)} {X : Matrix B B ℂ},
        IsChargedOperator z M p H A (φ X) →
        (S * T⁻¹ * S).val * X * ((S * T⁻¹ * S)⁻¹).val =
          (T * S * T).val * X * ((T * S * T)⁻¹).val := fun {p H A X} h => by
      have h1 := h.conj_braid hL hB hM hζ hL0 hU hSrel hTrel hSact hTact
      simp only [← map_inv, ← map_mul, Units.coe_map] at h1
      exact hφ h1
    refine exists_smul_of_conj_diagonal hSD hDo (fun i => ?_) fun i => ?_
    · obtain ⟨A, hA⟩ := hY i
      exact hb hA
    · obtain ⟨A, hA⟩ := hX i
      exact hb hA

end Operators

end DAHA.TypeA

end
