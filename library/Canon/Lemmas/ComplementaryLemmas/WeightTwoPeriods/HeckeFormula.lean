import Canon.Lemmas.ComplementaryLemmas.WeightTwoPeriods.HeckeMatrices
import Canon.NumberTheory.ModularForms.Hecke.Basic
import Canon.NumberTheory.ModularForms.HeckeAlgebra.WeightTwo

/-!
# The Hecke operators of weight two as sums over upper triangular matrices

`CuspForm.gamma0Hecke N n` is a sum of double coset operators. Here it is
`f ↦ ∑ f ∣[2] (a b; 0 d)` over `ad = n`, `(a, N) = 1`, `0 ≤ b < d`.

## Main results

* `ComplementaryLemmas.WeightTwoPeriods.coe_gamma0Hecke`
-/

noncomputable section

open UpperHalfPlane CongruenceSubgroup ConjAct ComplementaryLemmas.HeckeMatrices
open scoped MatrixGroups ModularForm Pointwise

namespace ComplementaryLemmas.WeightTwoPeriods

variable {N n : ℕ}

/-- `f ∣[2] g` depends on `Γ₀(N) g` alone. -/
theorem slash_eq_of_eq_mul (f : CuspForm (Gamma0 N) 2) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N)
    {A B : Matrix (Fin 2) (Fin 2) ℤ} {g h : GL (Fin 2) ℝ}
    (hg : g.val = (Int.castRingHom ℝ).mapMatrix A) (hh : h.val = (Int.castRingHom ℝ).mapMatrix B)
    (hAB : A = γ * B) : ⇑f ∣[(2 : ℤ)] g = ⇑f ∣[(2 : ℤ)] h := by
  have key : g = Matrix.SpecialLinearGroup.mapGL ℝ γ * h := Units.ext (by
    rw [hg, hAB, map_mul, Units.val_mul, hh]; rfl)
  rw [key, SlashAction.slash_mul, SlashInvariantFormClass.slash_action_eq f _
    (Subgroup.mem_map_of_mem _ hγ)]

/-- The real matrix `(a b; 0 d)`. -/
theorem val_heckeMatrix {a d : ℕ} (h : a * d ≠ 0) (b : ℤ) :
    (ModularForm.heckeMatrix a d b).val =
      (Int.castRingHom ℝ).mapMatrix !![(a : ℤ), b; 0, d] := by
  rw [ModularForm.heckeMatrix, dif_neg h, Matrix.GeneralLinearGroup.val_mkOfDetNeZero]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The real matrix `diag(a, d)`. -/
theorem val_map_heckeDiag {a d : ℕ} (h : a * d ≠ 0) :
    ((CuspForm.heckeDiag a d).map (Rat.castHom ℝ)).val =
      (Int.castRingHom ℝ).mapMatrix !![(a : ℤ), 0; 0, d] := by
  rw [CuspForm.heckeDiag, dif_neg h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.val_mkOfDetNeZero]

/-- The cosets over which `f ↦ ∑ f ∣[2] g r⁻¹` is summed. -/
abbrev traceCosets (N : ℕ) (g : GL (Fin 2) ℝ) : Type :=
  (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) ⧸
    (toConjAct g⁻¹ • (Gamma0 N : Subgroup (GL (Fin 2) ℝ))).subgroupOf (Gamma0 N)

/-- The classes of `r` and `s` agree exactly when `Γ₀(N) g r⁻¹ = Γ₀(N) g s⁻¹`. -/
theorem traceCosets_mk_eq_mk_iff {g : GL (Fin 2) ℝ} {r s : (Gamma0 N : Subgroup (GL (Fin 2) ℝ))} :
    (QuotientGroup.mk r : traceCosets N g) = QuotientGroup.mk s ↔
      g * r.1⁻¹ * (g * s.1⁻¹)⁻¹ ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) := by
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
    ← map_inv, inv_inv, smul_def]
  simp [mul_assoc]

/-- The coset that belongs to `Γ₀(N) g δ`. -/
def traceCoset (g : GL (Fin 2) ℝ) (δ : Gamma0 N) : traceCosets N g :=
  QuotientGroup.mk (⟨Matrix.SpecialLinearGroup.mapGL ℝ (δ : SL(2, ℤ)),
    Subgroup.mem_map_of_mem _ δ.2⟩ : (Gamma0 N : Subgroup (GL (Fin 2) ℝ)))⁻¹

/-- Every coset belongs to some `Γ₀(N) g δ`. -/
theorem exists_traceCoset_eq {g : GL (Fin 2) ℝ} (q : traceCosets N g) :
    ∃ δ : Gamma0 N, traceCoset g δ = q := by
  obtain ⟨⟨_, γ, hγ, rfl⟩, rfl⟩ := QuotientGroup.mk_surjective q
  refine ⟨⟨γ⁻¹, inv_mem hγ⟩, congrArg QuotientGroup.mk (Subtype.ext ?_)⟩
  change (Matrix.SpecialLinearGroup.mapGL ℝ γ⁻¹)⁻¹ = _
  rw [map_inv, inv_inv]

/-- The cosets of `δ` and `ε` agree exactly when `Γ₀(N) diag(a, d) δ = Γ₀(N) diag(a, d) ε`. -/
theorem traceCoset_eq_iff {a d : ℕ} (h : a * d ≠ 0) {δ ε : Gamma0 N} :
    traceCoset ((CuspForm.heckeDiag a d).map (Rat.castHom ℝ)) δ = traceCoset _ ε ↔
      ∃ κ ∈ Gamma0 N, !![(a : ℤ), 0; 0, d] * ((δ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
        (κ : Matrix (Fin 2) (Fin 2) ℤ) *
          (!![(a : ℤ), 0; 0, d] * ((ε : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) := by
  have hinj : Function.Injective
      ((Int.castRingHom ℝ).mapMatrix : Matrix (Fin 2) (Fin 2) ℤ → Matrix (Fin 2) (Fin 2) ℝ) :=
    Matrix.map_injective Int.cast_injective
  rw [traceCoset, traceCoset, traceCosets_mk_eq_mk_iff, Subgroup.mem_map]
  refine exists_congr fun κ ↦ and_congr_right fun _ ↦ ?_
  rw [Subgroup.coe_inv, inv_inv, Subgroup.coe_inv, inv_inv, eq_mul_inv_iff_mul_eq, eq_comm,
    Units.ext_iff, Units.val_mul, Units.val_mul, Units.val_mul, val_map_heckeDiag h,
    ← hinj.eq_iff, map_mul, map_mul, map_mul]
  rfl

/-- The summand of the coset of `δ` is `f ∣[2] g δ`. -/
theorem quotientFunc_traceCoset (f : CuspForm (Gamma0 N) 2) (g : GL (Fin 2) ℝ) (δ : Gamma0 N) :
    SlashInvariantForm.quotientFunc (CuspForm.translate f g) (traceCoset g δ) =
      ⇑f ∣[(2 : ℤ)] (g * Matrix.SpecialLinearGroup.mapGL ℝ (δ : SL(2, ℤ))) := by
  change (⇑f ∣[(2 : ℤ)] g) ∣[(2 : ℤ)]
    ((Matrix.SpecialLinearGroup.mapGL ℝ (δ : SL(2, ℤ)))⁻¹)⁻¹ = _
  rw [inv_inv, ← SlashAction.slash_mul]

/-- The double coset operator is `f ↦ ∑ f ∣[2] g r⁻¹`. -/
theorem coe_doubleCosetOp [NeZero N] (a d : ℕ) (f : CuspForm (Gamma0 N) 2)
    {_ : Fintype (traceCosets N ((CuspForm.heckeDiag a d).map (Rat.castHom ℝ)))} :
    ⇑(CuspForm.doubleCosetOp N a d f) =
      ∑ q : traceCosets N ((CuspForm.heckeDiag a d).map (Rat.castHom ℝ)),
        SlashInvariantForm.quotientFunc
          (CuspForm.translate f ((CuspForm.heckeDiag a d).map (Rat.castHom ℝ))) q := by
  rw [CuspForm.doubleCosetOp, CuspForm.traceTranslate]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, CuspForm.coe_trace]
  congr!

/-- Equal cosets for two matrices `diag(a, d)` come from equal cosets of `Γ₀(N)`. -/
theorem exists_of_sigma_eq {p q : ℕ × ℕ} {δ ε : Gamma0 N} (hp : p.1 * p.2 ≠ 0)
    (h : (⟨p, traceCoset _ δ⟩ : (p : ℕ × ℕ) ×
      traceCosets N ((CuspForm.heckeDiag p.1 p.2).map (Rat.castHom ℝ))) = ⟨q, traceCoset _ ε⟩) :
    ∃ κ ∈ Gamma0 N, !![(p.1 : ℤ), 0; 0, p.2] * ((δ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      (κ : Matrix (Fin 2) (Fin 2) ℤ) *
        (!![(q.1 : ℤ), 0; 0, q.2] * ((ε : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) := by
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
  exact (traceCoset_eq_iff hp).1 (eq_of_heq h)

/-- `Tₙ f = ∑ f ∣[2] (a b; 0 d)`, as one sum. -/
theorem coe_gamma0Hecke_eq_sum [NeZero N] (n : ℕ) (f : CuspForm (Gamma0 N) 2) :
    ⇑(CuspForm.gamma0Hecke N n f) = ∑ x ∈ heckeIndex N n,
      ⇑f ∣[(2 : ℤ)] ModularForm.heckeMatrix x.1.1 x.1.2 x.2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [CuspForm.gamma0Hecke, heckeIndex, Finset.sum_sigma]
  have hfin (p : ℕ × ℕ) :
      Finite (traceCosets N ((CuspForm.heckeDiag p.1 p.2).map (Rat.castHom ℝ))) := by
    have h := Subgroup.IsArithmetic.conj (Gamma0 N : Subgroup (GL (Fin 2) ℝ))
      (CuspForm.heckeDiag p.1 p.2)⁻¹
    rw [map_inv] at h
    exact Nat.finite_of_card_ne_zero (h.is_commensurable.trans
      (Subgroup.IsArithmetic.is_commensurable
        (𝒢 := (Gamma0 N : Subgroup (GL (Fin 2) ℝ)))).symm).1
  let _ (p : ℕ × ℕ) := Fintype.ofFinite
    (traceCosets N ((CuspForm.heckeDiag p.1 p.2).map (Rat.castHom ℝ)))
  have hsum : ⇑(CuspForm.gamma0Hecke N n f) =
      ∑ p ∈ n.divisorsAntidiagonal with p.1 ∣ p.2 ∧ p.1.Coprime N,
        ⇑(CuspForm.doubleCosetOp N p.1 p.2 f) := by
    rw [CuspForm.gamma0Hecke, LinearMap.sum_apply]
    exact map_sum (FunLike.coeAddMonoidHom (CuspForm (Gamma0 N) 2) ℍ ℂ) _ _
  simp_rw [hsum, coe_doubleCosetOp]
  rw [Finset.sum_sigma']
  symm
  choose! γ hγ δ hδ a d had hdvd hcop hM using
    fun x hx ↦ exists_eq_mul_diag_mul hn (upper_mem_heckeSet (N := N) (n := n) (x := x) hx)
  refine Finset.sum_bij (fun x hx ↦ ⟨(a x, d x), traceCoset _ ⟨δ x, hδ x hx⟩⟩)
    (fun x hx ↦ ?_) (fun x hx y hy hxy ↦ ?_) (fun q hq ↦ ?_) (fun x hx ↦ ?_)
  · exact Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨Nat.mem_divisorsAntidiagonal.2
      ⟨had x hx, hn⟩, hdvd x hx, hcop x hx⟩, Finset.mem_univ _⟩
  · obtain ⟨κ, hκ, h⟩ := exists_of_sigma_eq (by rw [had x hx]; exact hn) hxy
    have hc : ((γ x * κ * (γ y)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
        (γ y : Matrix (Fin 2) (Fin 2) ℤ) = γ x * κ := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel_right,
        Matrix.SpecialLinearGroup.coe_mul]
    refine (upper_unique (γ := γ x * κ * (γ y)⁻¹) hy hx ?_).symm
    rw [hM y hy, mul_assoc (γ y : Matrix (Fin 2) (Fin 2) ℤ), ← mul_assoc, hc, mul_assoc, ← h,
      ← mul_assoc, ← hM x hx]
  · obtain ⟨⟨p, p'⟩, c⟩ := q
    obtain ⟨ε, rfl⟩ := exists_traceCoset_eq c
    simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisorsAntidiagonal,
      Finset.mem_univ, and_true] at hq
    have hε : !![(p : ℤ), 0; 0, p'] * ((ε : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) ∈
        heckeSet N n := by
      rw [← mul_one n]
      refine mul_mem_heckeSet ⟨?_, by simp, ?_⟩ (coe_mem_heckeSet ε.2)
      · rw [Matrix.det_fin_two_of, mul_zero, sub_zero]
        exact_mod_cast hq.1.1
      · simpa using Nat.isCoprime_iff_coprime.2 hq.2.2
    obtain ⟨κ, hκ, x, hx, h⟩ := exists_eq_mul_upper hn hε
    refine ⟨x, hx, ?_⟩
    rw [hM x hx] at h
    obtain rfl : p = a x := diag_unique (γ := (κ * γ x)⁻¹) (δ := ε * (δ x)⁻¹) (d' := d x) hq.2.1
      (hdvd x hx) <| by
        calc (((κ * γ x)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * !![(p : ℤ), 0; 0, p'] *
              ((ε * (δ x)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)
            = (((κ * γ x)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * (!![(p : ℤ), 0; 0, p'] *
              ((ε : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) *
                (((δ x)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := by
              simp only [Matrix.SpecialLinearGroup.coe_mul, mul_assoc]
          _ = (((κ * γ x)⁻¹ * (κ * γ x) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
              !![(a x : ℤ), 0; 0, d x] *
                ((δ x * (δ x)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := by
              rw [h]
              simp only [Matrix.SpecialLinearGroup.coe_mul, mul_assoc]
          _ = !![(a x : ℤ), 0; 0, d x] := by
              rw [inv_mul_cancel, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one, one_mul,
                mul_one]
    obtain rfl : p' = d x := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero
      (left_ne_zero_of_mul ((had x hx).trans_ne hn))) (hq.1.1.trans (had x hx).symm)
    refine Sigma.ext rfl (heq_of_eq ((traceCoset_eq_iff ((had x hx).trans_ne hn)).2
      ⟨(κ * γ x)⁻¹, inv_mem (mul_mem hκ (hγ x hx)), ?_⟩))
    rw [h, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul,
      ← Matrix.SpecialLinearGroup.coe_mul, show (κ * γ x)⁻¹ * κ * γ x = 1 by group,
      Matrix.SpecialLinearGroup.coe_one, one_mul]
  · rw [quotientFunc_traceCoset]
    refine slash_eq_of_eq_mul f (hγ x hx)
      (val_heckeMatrix ((mem_heckeIndex.1 hx).1.1.trans_ne hn) _) ?_
      ((hM x hx).trans (mul_assoc ..))
    rw [Units.val_mul, val_map_heckeDiag ((had x hx).trans_ne hn), map_mul]
    rfl

/-- `Tₙ f = ∑ f ∣[2] (a b; 0 d)` over `ad = n`, `(a, N) = 1`, `0 ≤ b < d`. -/
theorem coe_gamma0Hecke [NeZero N] (n : ℕ) (f : CuspForm (Gamma0 N) 2) :
    ⇑(CuspForm.gamma0Hecke N n f) = ∑ p ∈ n.divisorsAntidiagonal with p.1.Coprime N,
      ∑ b ∈ Finset.range p.2, ⇑f ∣[(2 : ℤ)] ModularForm.heckeMatrix p.1 p.2 b := by
  rw [coe_gamma0Hecke_eq_sum, heckeIndex, Finset.sum_sigma]

end ComplementaryLemmas.WeightTwoPeriods
