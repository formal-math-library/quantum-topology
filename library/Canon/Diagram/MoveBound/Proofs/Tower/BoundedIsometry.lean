/-
Two presentations of a cusped group in one bounded frame.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.CuspPacking
import Canon.Diagram.MoveBound.Proofs.Tower.Holonomy

/-!
# One frame for two presentations

Two presentations of the group of cusp data on at most `K` generators, the second with meridians and
longitudes conjugated by elements of the group, have bounded holonomies in one frame of a cusp after
the second is conjugated by one element of the group: the two normalised frames differ by a
translation, and a lattice element moves it near zero.

## Main results

* `LowDimensionalTopology.Tower.isCuspData_conj`: the cusp data at conjugate cusps.
* `LowDimensionalTopology.Tower.exists_bounded_isometry`
-/

noncomputable section

open Canon Canon.UpperHalfSpace3
open scoped MatrixGroups

namespace LowDimensionalTopology.Tower

variable {ι : Type*} {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {g : ι → SL(2, ℂ)}
  {h : ι → ℝ} {m l : ι → Γ} {τ : ι → ℂ}

/-- **Conjugate cusps.**  Moving each cusp by an element of the group keeps cusp data. -/
theorem isCuspData_conj (hD : IsCuspData Γ g h m l τ) (δ : ι → Γ) (D : ι → SL(2, ℂ))
    (hδ : ∀ i, toIsometryEquiv (D i) = (δ i).1) :
    IsCuspData Γ (fun i => D i * g i) h (fun i => δ i * m i * (δ i)⁻¹)
      (fun i => δ i * l i * (δ i)⁻¹) τ := by
  have hsmul : ∀ i (q : UpperHalfSpace3), (D i * g i) • q = δ i • g i • q := fun i q => by
    rw [mul_smul]
    exact congrArg (fun e : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3 => e (g i • q)) (hδ i)
  have hinv : ∀ i (q : UpperHalfSpace3), (D i * g i)⁻¹ • q = (g i)⁻¹ • (δ i)⁻¹ • q := fun i q => by
    rw [inv_smul_eq_iff, hsmul, smul_inv_smul, smul_inv_smul]
  refine ⟨hD.properlyDiscontinuous, hD.eq_one_of_smul_eq, hD.height_pos, hD.tau_im_ne_zero,
    fun i p => ?_, fun i p => ?_, fun i j γ p hi hj => ?_, ?_⟩
  · rw [hsmul, hsmul, mul_smul, mul_smul, inv_smul_smul, hD.meridian_smul]
  · rw [hsmul, hsmul, mul_smul, mul_smul, inv_smul_smul, hD.longitude_smul]
  · rw [hinv] at hi hj
    rw [show (δ j)⁻¹ • γ • p = ((δ j)⁻¹ * γ * δ i) • (δ i)⁻¹ • p by
      rw [mul_smul, mul_smul, smul_inv_smul]] at hj
    obtain ⟨rfl, a, b, hab⟩ := hD.eq_of_height_le i j _ _ hi hj
    refine ⟨rfl, a, b, ?_⟩
    simp only [← MulAut.conj_apply, ← map_zpow (MulAut.conj (δ i)), ← map_mul (MulAut.conj (δ i))]
    rw [MulAut.conj_apply, ← hab]
    group
  · obtain ⟨C, hC, hcov⟩ := hD.exists_isCompact
    refine ⟨C, hC, fun p => ?_⟩
    obtain ⟨γ, hγ | ⟨i, hi⟩⟩ := hcov p
    · exact ⟨γ, Or.inl hγ⟩
    · refine ⟨δ i * γ, Or.inr ⟨i, ?_⟩⟩
      rwa [hinv, mul_smul, inv_smul_smul]

/-- The entries of a product of two by two matrices. -/
theorem norm_mul_apply_le {X Y : SL(2, ℂ)} {x y : ℝ} (hX : ∀ c d, ‖X c d‖ ≤ x)
    (hY : ∀ c d, ‖Y c d‖ ≤ y) (c d : Fin 2) : ‖(X * Y) c d‖ ≤ 2 * x * y := by
  have hx : 0 ≤ x := (norm_nonneg _).trans (hX 0 0)
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have h0 := mul_le_mul (hX c 0) (hY 0 d) (norm_nonneg _) hx
  have h1 := mul_le_mul (hX c 1) (hY 1 d) (norm_nonneg _) hx
  linarith

/-- The entries of a translation. -/
theorem norm_translationMatrix_apply_le {v : ℂ} {x : ℝ} (hv : 1 + ‖v‖ ≤ x) (c d : Fin 2) :
    ‖translationMatrix v c d‖ ≤ x := by
  have := norm_nonneg v
  rw [translationMatrix_coe]
  fin_cases c <;> fin_cases d <;> simp <;> linarith

/-- A vector can be moved near zero by the lattice. -/
theorem exists_norm_sub_lattice_le {t : ℂ} (ht : t.im ≠ 0) (z : ℂ) :
    ∃ p q : ℤ, ‖z - (p + q * t)‖ ≤ 1 + ‖t‖ := by
  refine ⟨round (z - (round (z.im / t.im) : ℤ) * t).re, round (z.im / t.im), ?_⟩
  refine (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ ?_)
  · rw [Complex.sub_re, Complex.add_re, Complex.intCast_re,
      show z.re - ((round (z - (round (z.im / t.im) : ℤ) * t).re : ℝ) +
          ((round (z.im / t.im) : ℤ) * t : ℂ).re) =
        (z - (round (z.im / t.im) : ℤ) * t).re - round (z - (round (z.im / t.im) : ℤ) * t).re by
        rw [Complex.sub_re]; ring]
    exact (abs_sub_round _).trans (by norm_num)
  · rw [Complex.sub_im, Complex.add_im, Complex.intCast_im, zero_add, Complex.mul_im,
      Complex.intCast_im, zero_mul, add_zero, Complex.intCast_re,
      show z.im - (round (z.im / t.im) : ℝ) * t.im =
        (z.im / t.im - round (z.im / t.im)) * t.im by field_simp, abs_mul]
    exact (mul_le_mul ((abs_sub_round _).trans (by norm_num : (1 : ℝ) / 2 ≤ 1))
      (Complex.abs_im_le_norm t) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- The bound of two products with translations of length at most the bound of one. -/
theorem isometry_bound (K : ℕ) :
    36 * Diagram.iteratedExp 4 (K + 9) ^ 3 ≤ Diagram.iteratedExp 5 (K + 9) := by
  rw [iteratedExp_succ 4 (K + 9), iteratedExp_succ 3 (K + 9)]
  have h : 5 ≤ Diagram.iteratedExp 3 (K + 9) :=
    le_trans (by omega) (self_le_iteratedExp 3 (K + 9))
  generalize Diagram.iteratedExp 3 (K + 9) = X at h ⊢
  calc 36 * (2 ^ X) ^ 3 ≤ 2 ^ 6 * (2 ^ X) ^ 3 := Nat.mul_le_mul_right _ (by norm_num)
    _ = 2 ^ (6 + X * 3) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ (2 ^ X) := by
      refine Nat.pow_le_pow_right two_pos ?_
      obtain ⟨k, rfl⟩ : ∃ k, X = k + 5 := ⟨X - 5, by omega⟩
      have : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
      rw [pow_add 2 k 5]
      omega

/-- **One frame for two presentations.** -/
theorem exists_bounded_isometry [Finite ι] (hD : IsCuspData Γ g h m l τ)
    (hor : ∀ γ : Γ, ∃ A : SL(2, ℂ), toIsometryEquiv A = γ.1) {n n' K : ℕ}
    (φ : FreeGroup (Fin n) →* Γ) (hφ : Function.Surjective φ) (R : Set (FreeGroup (Fin n)))
    (hR : φ.ker = Subgroup.normalClosure R) (hn : n ≤ K) (hRK : ∀ r ∈ R, r.toWord.length ≤ K)
    (μ ν : ι → FreeGroup (Fin n)) (hμ : ∀ i, φ (μ i) = m i) (hν : ∀ i, φ (ν i) = l i)
    (hμK : ∀ i, (μ i).toWord.length ≤ K) (hνK : ∀ i, (ν i).toWord.length ≤ K)
    (φ' : FreeGroup (Fin n') →* Γ) (hφ' : Function.Surjective φ') (R' : Set (FreeGroup (Fin n')))
    (hR' : φ'.ker = Subgroup.normalClosure R') (hn' : n' ≤ K)
    (hRK' : ∀ r ∈ R', r.toWord.length ≤ K) (δ : ι → Γ) (μ' ν' : ι → FreeGroup (Fin n'))
    (hμ' : ∀ i, φ' (μ' i) = δ i * m i * (δ i)⁻¹) (hν' : ∀ i, φ' (ν' i) = δ i * l i * (δ i)⁻¹)
    (hμK' : ∀ i, (μ' i).toWord.length ≤ K) (hνK' : ∀ i, (ν' i).toWord.length ≤ K) (i₀ : ι) :
    ∃ (a : SL(2, ℂ)) (γ : Γ) (w w' : ι → ℂ), a = g i₀ * translationMatrix (w i₀) ∧
      (∀ j, ∃ A : SL(2, ℂ), toIsometryEquiv (a * A * a⁻¹) = (φ (FreeGroup.of j)).1 ∧
        ∀ x y, ‖A x y‖ ≤ Diagram.iteratedExp 5 (K + 9)) ∧
      (∀ j, ∃ A : SL(2, ℂ), toIsometryEquiv (a * A * a⁻¹) = (γ * φ' (FreeGroup.of j) * γ⁻¹).1 ∧
        ∀ x y, ‖A x y‖ ≤ Diagram.iteratedExp 5 (K + 9)) ∧
      ∀ i, (∀ x y, ‖(a⁻¹ * g i * translationMatrix (w i)) x y‖ ≤
          Diagram.iteratedExp 5 (K + 9)) ∧
        (∃ b : SL(2, ℂ), toIsometryEquiv (a * b) =
            (γ * δ i).1 * toIsometryEquiv (g i * translationMatrix (w' i)) ∧
          ∀ x y, ‖b x y‖ ≤ Diagram.iteratedExp 5 (K + 9)) ∧
        ‖τ i‖ ≤ Diagram.iteratedExp 5 (K + 9) ∧
        |(τ i).im|⁻¹ ≤ Diagram.iteratedExp 5 (K + 9) := by
  choose D hDδ using fun i => hor (δ i)
  obtain ⟨a, w, ha, hA, hcusp⟩ :=
    exists_bounded_holonomy hD hor φ hφ R hR hn hRK μ ν hμ hν hμK hνK i₀
  obtain ⟨a', w', ha', hA', hcusp'⟩ := exists_bounded_holonomy (isCuspData_conj hD δ D hDδ) hor
    φ' hφ' R' hR' hn' hRK' μ' ν' hμ' hν' hμK' hνK' i₀
  obtain ⟨p, q, hv⟩ := exists_norm_sub_lattice_le (hD.tau_im_ne_zero i₀) (w' i₀ - w i₀)
  set v : ℂ := w' i₀ - w i₀ - (p + q * τ i₀) with hvdef
  set G := g i₀ * translationMatrix ((-p : ℤ) + (-q : ℤ) * τ i₀) * (g i₀)⁻¹ * (D i₀)⁻¹ with hG
  set γ : Γ := m i₀ ^ (-p) * l i₀ ^ (-q) * (δ i₀)⁻¹ with hγ
  have hGγ : toIsometryEquiv G = γ.1 := by
    rw [hG, toIsometryEquiv.map_mul, toIsometryEquiv_conj_translation hD, toIsometryEquiv.map_inv,
      hDδ, hγ, Subgroup.coe_mul _ (m i₀ ^ (-p) * l i₀ ^ (-q)), Subgroup.coe_inv]
  have hGa : G * a' = a * translationMatrix v := by
    have hT : translationMatrix ((-p : ℤ) + (-q : ℤ) * τ i₀) * translationMatrix (w' i₀) =
        translationMatrix (w i₀) * translationMatrix v := by
      rw [← translationMatrix_add, ← translationMatrix_add, hvdef]
      push_cast
      congr 1
      ring
    rw [ha, ha', mul_assoc (g i₀), ← hT, hG]
    group
  set Z : ℕ := Diagram.iteratedExp 4 (K + 9) with hZdef
  have hZ : (36 : ℝ) * (Z : ℝ) ^ 3 ≤ Diagram.iteratedExp 5 (K + 9) := by
    exact_mod_cast isometry_bound K
  have hZ1 : (1 : ℝ) ≤ Z := by
    have : 1 ≤ Z := le_trans (by omega) (self_le_iteratedExp 4 (K + 9))
    exact_mod_cast this
  have hv' : 1 + ‖v‖ ≤ 3 * (Z : ℝ) := by
    have := (hcusp i₀).2.1
    linarith [hv]
  have hvn : 1 + ‖-v‖ ≤ 3 * (Z : ℝ) := by rwa [norm_neg]
  have hle : ∀ {r : ℝ}, r ≤ Z → r ≤ Diagram.iteratedExp 5 (K + 9) := fun {r} hr => by
    nlinarith [mul_le_mul hZ1 hZ1 zero_le_one (zero_le_one.trans hZ1)]
  refine ⟨a, γ, w, w', ha, fun j => ?_, fun j => ?_, fun i =>
    ⟨fun x y => hle ((hcusp i).1 x y), ?_, hle (hcusp i).2.1, hle (hcusp i).2.2⟩⟩
  · obtain ⟨A, hA1, hA2⟩ := hA j
    exact ⟨A, hA1, fun x y => hle (hA2 x y)⟩
  · obtain ⟨A, hA1, hA2⟩ := hA' j
    refine ⟨translationMatrix v * A * translationMatrix (-v), ?_, fun x y => ?_⟩
    · have hTinv : translationMatrix (-v) = (translationMatrix v)⁻¹ := by
        refine eq_inv_of_mul_eq_one_left ?_
        rw [← translationMatrix_add, neg_add_cancel]
        ext x y
        fin_cases x <;> fin_cases y <;> simp [translationMatrix_coe]
      rw [show a * (translationMatrix v * A * translationMatrix (-v)) * a⁻¹ =
          (a * translationMatrix v) * A * (a * translationMatrix v)⁻¹ by rw [hTinv]; group,
        ← hGa, show G * a' * A * (G * a')⁻¹ = G * (a' * A * a'⁻¹) * G⁻¹ by group,
        toIsometryEquiv.map_mul, toIsometryEquiv.map_mul, toIsometryEquiv.map_inv, hGγ, hA1,
        hγ]
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    · refine (norm_mul_apply_le (norm_mul_apply_le (norm_translationMatrix_apply_le hv') hA2)
        (norm_translationMatrix_apply_le hvn) x y).trans (le_trans (le_of_eq ?_) hZ)
      ring
  · obtain ⟨hb, -, -⟩ := hcusp' i
    refine ⟨translationMatrix v * (a'⁻¹ * (D i * g i) * translationMatrix (w' i)), ?_,
      fun x y => ?_⟩
    · rw [show a * (translationMatrix v * (a'⁻¹ * (D i * g i) * translationMatrix (w' i))) =
          (a * translationMatrix v) * a'⁻¹ * D i * (g i * translationMatrix (w' i)) by group,
        ← hGa, mul_inv_cancel_right, toIsometryEquiv.map_mul, toIsometryEquiv.map_mul G, hGγ, hDδ,
        hγ]
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    · refine (norm_mul_apply_le (norm_translationMatrix_apply_le hv') hb x y).trans
        (le_trans ?_ hZ)
      nlinarith [mul_le_mul hZ1 hZ1 zero_le_one (zero_le_one.trans hZ1)]

end LowDimensionalTopology.Tower

end
