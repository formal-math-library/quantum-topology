/-
Satake's theorem for GL₂ of the p-adic numbers.
-/
import Canon.Lemmas.ComplementaryLemmas.Satake.Coefficients
import Canon.Lemmas.ComplementaryLemmas.Satake.PadicMatrices

/-!
# Satake's theorem for `GL₂(ℚ_p)`

The group `GL₂(ℚ_p)` with its subgroup `GL₂(ℤ_p)` and the dual group `GL₂(ℂ)`.  The coefficients of
the Satake transform at `(i, j)` and `(j, i)` agree, by a change of variables in the unipotent
radical and the Cartan decomposition.  A spherical function with support in the matrices with
entries in `pᵇ ℤ_p` has coefficients only at `(i, j)` with `b ≤ i, j`, and the one at `(b, j)` is a
multiple of the value at `diag(pᵇ, pʲ)`; so the transform is injective, and every symmetric sum of
characters is a transform.

## Main results

* `ComplementaryLemmas.SatakeDatum.glTwo`: the datum.
* `ComplementaryLemmas.SatakeDatum.isDual_glTwo`: Satake's theorem.
-/

open Matrix
open Matrix.GeneralLinearGroup (upperRightHom)
open scoped Matrix.Norms.Elementwise

noncomputable section

namespace ComplementaryLemmas.SatakeDatum

open PadicMatrices

variable {p : ℕ} [Fact p.Prime]

/-- The diagonal matrix with the values of a character of `ℤ²` at the two unit vectors. -/
def glTwoTorus : (Multiplicative (ℤ × ℤ) →* ℂˣ) →* GL (Fin 2) ℂ :=
  diagTwo.comp ((MonoidHom.eval (.ofAdd (1, 0))).prod (MonoidHom.eval (.ofAdd (0, 1))))

/-- A character of `ℤ²` is determined by its values at the two unit vectors. -/
theorem character_apply (t : Multiplicative (ℤ × ℤ) →* ℂˣ) (i j : ℤ) :
    t (.ofAdd (i, j)) = t (.ofAdd (1, 0)) ^ i * t (.ofAdd (0, 1)) ^ j := by
  rw [← map_zpow t, ← map_zpow t, ← map_mul t, ← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add]
  simp

variable (p) in
/-- `GL₂(ℚ_p)` with its subgroup `GL₂(ℤ_p)`, the Borel subgroup of the upper triangular matrices and
the dual group `GL₂(ℂ)`. -/
abbrev glTwo : SatakeDatum (padicGLTwo p) (1 : MulAut (GL (Fin 2) ℂ)) where
  isCompact_K := isCompact_padicGLTwo p
  isOpen_K := isOpen_padicGLTwo p
  X := ℤ × ℤ
  frob := AddEquiv.refl _
  A := ⊤
  mem_A _ := iff_of_true trivial rfl
  N := glTwoUnipotent p
  value := glTwoValue p
  conj_mem μ := by
    rintro _ ⟨x, rfl⟩
    exact ⟨_, (conj_upperRightHom _ _).symm⟩
  position := glTwoPosition
  position_mul μ _ hn _ hk := glTwoPosition_mul μ hn hk
  exists_eq_mul := exists_eq_glTwoValue_mul
  torus := glTwoTorus
  torus_injective t t' h := by
    have h' := diagTwo_injective h
    refine MonoidHom.ext fun μ ↦ ?_
    rw [← ofAdd_toAdd μ, character_apply t, character_apply t']
    exact congrArg₂ (· ^ μ.toAdd.1 * · ^ μ.toAdd.2) (congrArg Prod.fst h') (congrArg Prod.snd h')
  torus_frob _ := rfl

variable {f : GL (Fin 2) ℚ_[p] → ℂ} (hf : f ∈ (padicGLTwo p).sphericalHeckeAlgebra ℂ)

include hf in
/-- A spherical function depends only on the largest absolute value of an entry and on that of the
determinant. -/
theorem apply_eq_of_norm_eq {g h : GL (Fin 2) ℚ_[p]} (hn : ‖g.val‖ = ‖h.val‖)
    (hd : ‖g.val.det‖ = ‖h.val.det‖) : f g = f h := by
  obtain ⟨k, hk, k', hk', rfl⟩ := exists_eq_mul_mul hn hd
  rw [hf.2.2 _ hk', hf.2.1 _ hk]

/-- The cocharacter with the two weights exchanged. -/
def swapWeight : Equiv.Perm (Multiplicative (⊤ : AddSubgroup (ℤ × ℤ))) where
  toFun μ := .ofAdd ⟨μ.toAdd.1.swap, trivial⟩
  invFun μ := .ofAdd ⟨μ.toAdd.1.swap, trivial⟩

variable (p) in
/-- The moduli of `μ` and of `μ` with the weights exchanged are inverse to each other. -/
theorem modulus_swapWeight (μ : Multiplicative (⊤ : AddSubgroup (ℤ × ℤ))) :
    (glTwo p).modulus μ * (glTwo p).modulus (swapWeight μ) = 1 := by
  rw [← (glTwo p).modulus_mul]
  have h : (MulAut.conj ((glTwo p).value (μ * swapWeight μ))).toMonoidHom = MonoidHom.id _ := by
    refine MonoidHom.ext fun g ↦ ?_
    refine mul_inv_eq_iff_eq_mul.2 (GeneralLinearGroup.ext fun i j ↦ ?_)
    have e : (glTwo p).value (μ * swapWeight μ) = diagTwo (padicUniformizer p ^ (μ.toAdd.1.1 +
        μ.toAdd.1.2), padicUniformizer p ^ (μ.toAdd.1.1 + μ.toAdd.1.2)) :=
      congrArg diagTwo (Prod.ext rfl (congrArg (padicUniformizer p ^ ·) (add_comm _ _)))
    rw [e]
    fin_cases i <;> fin_cases j <;> simp [diagTwo, mul_apply, Fin.sum_univ_two, mul_comm]
  rw [modulus, h, Subgroup.map_id, Subgroup.relIndex_self, Nat.cast_one, div_one]

/-- The unipotent matrices in `GL₂(ℤ_p)`. -/
theorem upperRightHom_mem_iff {x : ℚ_[p]} :
    upperRightHom x ∈ padicGLTwo p ↔ ‖x‖ ≤ 1 := by
  rw [mem_padicGLTwo, norm_le_iff zero_le_one]
  simp [Fin.forall_fin_two, det_fin_two]

/-- Exchanging the diagonal entries of an upper triangular matrix does not change the largest
absolute value of an entry. -/
theorem norm_upper_swap (a b c : ℚ_[p]) : ‖!![a, b; 0, c]‖ = ‖!![c, b; 0, a]‖ := by
  have h (a b c : ℚ_[p]) : ‖!![a, b; 0, c]‖ ≤ ‖!![c, b; 0, a]‖ := by
    have h' := (norm_le_iff (norm_nonneg _)).1 (le_refl ‖!![c, b; 0, a]‖)
    refine (norm_le_iff (norm_nonneg _)).2 fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    exacts [h' 1 1, h' 0 1, h' 1 0, h' 0 0]
  exact le_antisymm (h _ _ _) (h _ _ _)

/-- The product of a diagonal and a unipotent matrix. -/
theorem diagTwo_mul_upperRightHom {F : Type*} [Field F] (x : Fˣ × Fˣ) (y : F) :
    (diagTwo x * upperRightHom y).val = !![(x.1 : F), x.1 * y; 0, (x.2 : F)] := by
  simp [diagTwo]

include hf in
/-- The coefficients of the Satake transform are symmetric. -/
theorem coefficient_swapWeight (μ : Multiplicative (⊤ : AddSubgroup (ℤ × ℤ))) :
    (glTwo p).coefficient f (swapWeight μ) = (glTwo p).coefficient f μ := by
  have key (μ : Multiplicative (⊤ : AddSubgroup (ℤ × ℤ))) (h : μ.toAdd.1.2 ≤ μ.toAdd.1.1) :
      (glTwo p).coefficient f (swapWeight μ) = (glTwo p).coefficient f μ := by
    have hμ : (padicGLTwo p ⊓ (glTwo p).N).map (MulAut.conj ((glTwo p).value μ)).toMonoidHom ≤
        padicGLTwo p ⊓ (glTwo p).N := by
      rintro _ ⟨_, ⟨hx, x, rfl⟩, rfl⟩
      refine ⟨?_, (glTwo p).conj_mem μ _ ⟨x, rfl⟩⟩
      have h₁ : ‖x.toAdd‖ ≤ 1 := upperRightHom_mem_iff.1 hx
      change diagTwo _ * upperRightHom x.toAdd * (diagTwo _)⁻¹ ∈ padicGLTwo p
      rw [conj_upperRightHom, upperRightHom_mem_iff, ← zpow_neg, norm_mul, norm_mul,
        norm_uniformizer_zpow, norm_uniformizer_zpow, mul_right_comm]
      refine mul_le_one₀ ?_ (norm_nonneg _) h₁
      rw [← zpow_add₀ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)]
      refine zpow_le_one_of_nonpos₀ (Nat.one_le_cast.2 (Fact.out : p.Prime).one_le) ?_
      linarith
    have e (n) (hn : n ∈ (glTwo p).N) : f ((glTwo p).value μ * n) =
        f ((glTwo p).value (swapWeight μ) * ((glTwo p).value μ * n * ((glTwo p).value μ)⁻¹)) := by
      obtain ⟨x, rfl⟩ := hn
      refine apply_eq_of_norm_eq hf ?_ ?_
      · change ‖(diagTwo _ * upperRightHom x.toAdd).val‖ =
          ‖(diagTwo _ * (diagTwo _ * upperRightHom x.toAdd * (diagTwo _)⁻¹)).val‖
        rw [conj_upperRightHom, diagTwo_mul_upperRightHom, diagTwo_mul_upperRightHom,
          norm_upper_swap]
        refine congrArg (fun z ↦ ‖!![_, z; 0, _]‖) ?_
        have h₀ (a b : ℚ_[p]ˣ) (y : ℚ_[p]) : (b : ℚ_[p]) * (a * y * (b⁻¹ : ℚ_[p]ˣ)) = a * y := by
          rw [mul_left_comm, Units.mul_inv, mul_one]
        exact (h₀ _ _ _).symm
      · have h₁ := norm_det_glTwoValue (p := p) μ
        have h₂ := norm_det_glTwoValue (p := p) (swapWeight μ)
        have h₃ : ((upperRightHom (R := ℚ_[p])).toMonoidHom x).val.det = 1 := by
          simp [det_fin_two]
        have h₄ : ((glTwo p).value μ * (upperRightHom (R := ℚ_[p])).toMonoidHom x *
            ((glTwo p).value μ)⁻¹).val.det = 1 := by
          rw [Units.val_mul, Units.val_mul, det_units_conj, h₃]
        rw [Units.val_mul, Units.val_mul _ (_ * _), det_mul, det_mul, h₃, h₄, mul_one, mul_one]
        refine h₁.trans (Eq.trans ?_ h₂.symm)
        rw [add_comm]
        rfl
    have h := (glTwo p).modulus_mul_finsum hμ (ψ := fun n ↦ f ((glTwo p).value (swapWeight μ) * n))
      (fun n k hk ↦ by rw [← mul_assoc, hf.2.2 k hk]) (finite_support_value_mul hf _)
    rw [finsum_congr fun n : (glTwo p).N ⧸ (padicGLTwo p).subgroupOf (glTwo p).N ↦
      (e n.out n.out.2).symm] at h
    have hs : (Real.sqrt ((glTwo p).modulus (swapWeight μ)) * (glTwo p).modulus μ : ℂ) =
        Real.sqrt ((glTwo p).modulus μ) := by
      have hp := ((glTwo p).modulus_pos μ).le
      rw [← Complex.ofReal_mul]
      refine congrArg _ ?_
      conv_lhs => rw [← Real.mul_self_sqrt hp]
      rw [← mul_assoc, ← Real.sqrt_mul ((glTwo p).modulus_pos _).le, mul_comm ((glTwo p).modulus _),
        modulus_swapWeight, Real.sqrt_one, one_mul]
    refine (congrArg (_ * ·) h.symm).trans ?_
    rw [← mul_assoc, hs]
    rfl
  obtain h | h := le_total μ.toAdd.1.2 μ.toAdd.1.1
  · exact key μ h
  · exact (key (swapWeight μ) h).symm

include hf in
/-- The coefficient at `(i, j)` of a spherical function that vanishes at the matrices with an entry
of absolute value larger than `p⁻ⁱ`. -/
theorem coefficient_eq_of_forall {μ : Multiplicative (⊤ : AddSubgroup (ℤ × ℤ))}
    (h : ∀ g : GL (Fin 2) ℚ_[p], (p : ℝ) ^ (-μ.toAdd.1.1) < ‖g.val‖ → f g = 0) :
    (glTwo p).coefficient f μ = Real.sqrt ((glTwo p).modulus μ) * f ((glTwo p).value μ) := by
  refine congrArg (_ * ·) ?_
  refine (finsum_eq_single _ (QuotientGroup.mk 1) fun n hn ↦ ?_).trans ?_
  · obtain ⟨x, hx⟩ := n.out.2
    have h₁ : 1 < ‖x.toAdd‖ := by
      by_contra! h₁
      refine hn ?_
      rw [← QuotientGroup.out_eq' n, eq_comm, QuotientGroup.eq, inv_one, one_mul,
        Subgroup.mem_subgroupOf, ← hx]
      exact upperRightHom_mem_iff.2 h₁
    refine h _ ?_
    rw [← hx]
    change _ < ‖(diagTwo _ * upperRightHom x.toAdd).val‖
    rw [diagTwo_mul_upperRightHom]
    refine lt_of_lt_of_le ?_ (norm_entry_le_entrywise_sup_norm _ (i := 0) (j := 1))
    refine lt_of_lt_of_eq ?_ (norm_mul ((padicUniformizer p ^ μ.toAdd.1.1 : ℚ_[p]ˣ) : ℚ_[p])
      x.toAdd).symm
    rw [norm_uniformizer_zpow]
    exact lt_mul_of_one_lt_right (zpow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _) h₁
  · obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul ((padicGLTwo p).subgroupOf (glTwo p).N) 1
    rw [hk, one_mul]
    exact hf.2.2 _ k.2 _

/-- The largest absolute value of an entry is a power of `p`. -/
theorem exists_norm_eq_zpow (g : GL (Fin 2) ℚ_[p]) : ∃ b : ℤ, ‖g.val‖ = (p : ℝ) ^ (-b) := by
  obtain ⟨-, -, -, -, x, -, hx⟩ := exists_eq_diagTwo g
  exact ⟨_, hx.symm.trans (Padic.norm_eq_zpow_neg_valuation x.2.ne_zero)⟩

/-- The largest absolute value of an entry of `diag(pⁱ, pʲ)` for `i ≤ j`. -/
theorem norm_glTwoValue {μ : Multiplicative (⊤ : AddSubgroup (ℤ × ℤ))}
    (h : μ.toAdd.1.1 ≤ μ.toAdd.1.2) : ‖(glTwoValue p μ).val‖ = (p : ℝ) ^ (-μ.toAdd.1.1) := by
  have hp : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have e : (glTwoValue p μ).val = !![((padicUniformizer p ^ μ.toAdd.1.1 : ℚ_[p]ˣ) : ℚ_[p]), 0; 0,
    ((padicUniformizer p ^ μ.toAdd.1.2 : ℚ_[p]ˣ) : ℚ_[p])] := rfl
  rw [e]
  refine le_antisymm ((norm_le_iff (by positivity)).2 fun i j ↦ ?_) ?_
  · fin_cases i <;> fin_cases j
    · exact (norm_uniformizer_zpow _).le
    · exact norm_zero.trans_le (by positivity)
    · exact norm_zero.trans_le (by positivity)
    · exact (norm_uniformizer_zpow _).trans_le (zpow_le_zpow_right₀ hp.le (neg_le_neg h))
  · exact (norm_uniformizer_zpow _).symm.trans_le
      (norm_entry_le_entrywise_sup_norm (glTwoValue p μ).val (i := 0) (j := 0))

include hf in
/-- A spherical function with the Satake transform zero is zero. -/
theorem eq_zero_of_satake_eq_zero (h : ∀ t, (glTwo p).satake f t = 0) : f = 0 := by
  have hp : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  by_contra hne
  obtain ⟨g, hg⟩ := Function.ne_iff.1 hne
  have hout (g : GL (Fin 2) ℚ_[p]) : ∃ k ∈ padicGLTwo p,
      (QuotientGroup.mk g : GL (Fin 2) ℚ_[p] ⧸ padicGLTwo p).out = g * k := by
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (padicGLTwo p) g
    exact ⟨k, k.2, hk⟩
  obtain ⟨y, hy, hmax⟩ := Set.exists_max_image _
    (fun y : GL (Fin 2) ℚ_[p] ⧸ padicGLTwo p ↦ ‖y.out.val‖)
    (finite_support_out (isOpen_padicGLTwo p) hf.1.1) ⟨QuotientGroup.mk g, by
      obtain ⟨k, hk, e⟩ := hout g
      rw [Function.mem_support, e, hf.2.2 k hk]
      exact hg⟩
  obtain ⟨b, hb⟩ := exists_norm_eq_zpow y.out
  have hs := Padic.norm_eq_zpow_neg_valuation (GeneralLinearGroup.det_ne_zero y.out)
  set s := y.out.val.det.valuation
  have hbs : b ≤ s - b := by
    have h' := norm_detTwo_le y.out.val
    rw [hs, hb, ← zpow_add₀ (zero_lt_one.trans hp).ne', zpow_le_zpow_iff_right₀ hp] at h'
    linarith
  let μ : Multiplicative (⊤ : AddSubgroup (ℤ × ℤ)) := .ofAdd ⟨(b, s - b), trivial⟩
  have hμ : f (glTwoValue p μ) = f y.out := by
    refine apply_eq_of_norm_eq hf ((norm_glTwoValue (μ := μ) hbs).trans hb.symm) ?_
    rw [norm_det_glTwoValue, hs]
    exact congrArg (fun n : ℤ ↦ (p : ℝ) ^ (-n)) (add_sub_cancel b s)
  have hc := coefficient_eq_of_forall hf (μ := μ) fun g hg ↦ by
    by_contra h'
    obtain ⟨k, hk, e⟩ := hout g
    have hle := hmax (QuotientGroup.mk g) (by rwa [Function.mem_support, e, hf.2.2 k hk])
    rw [e, norm_mul_right_of_mem hk, hb] at hle
    exact hg.not_ge hle
  rw [coefficient_eq_zero hf h, Pi.zero_apply, zero_eq_mul, Complex.ofReal_eq_zero,
    Real.sqrt_eq_zero'] at hc
  exact hc.elim (((glTwo p).modulus_pos μ).not_ge) fun h' ↦ hy (hμ.symm.trans h')

/-- The character of `ℤ²` with the two weights exchanged. -/
def swapCharacter (t : Multiplicative (ℤ × ℤ) →* ℂˣ) : Multiplicative (ℤ × ℤ) →* ℂˣ :=
  t.comp (AddMonoidHom.toMultiplicative (AddEquiv.prodComm (M := ℤ) (N := ℤ)).toAddMonoidHom)

/-- Two diagonal matrices are conjugate in `GL₂(ℂ)` exactly if they agree up to the order of their
entries. -/
theorem isConjugate_glTwo_iff {t t' : Multiplicative (ℤ × ℤ) →* ℂˣ} :
    (glTwo p).IsConjugate t t' ↔ t' = t ∨ t' = swapCharacter t := by
  have hswap : glTwoTorus (swapCharacter t) = diagTwo (t (.ofAdd (0, 1)), t (.ofAdd (1, 0))) := rfl
  have ht (t : Multiplicative (ℤ × ℤ) →* ℂˣ) :
      glTwoTorus t = diagTwo (t (.ofAdd (1, 0)), t (.ofAdd (0, 1))) := rfl
  constructor
  · rintro ⟨g, hg⟩
    have hg' : g * glTwoTorus t * g⁻¹ = glTwoTorus t' := hg
    have h₁ := congrArg (fun m : GL (Fin 2) ℂ ↦ m.val.trace) hg'
    have h₂ := congrArg (fun m : GL (Fin 2) ℂ ↦ m.val.det) hg'
    simp only [Units.val_mul, trace_units_conj, det_units_conj, ht, det_diagTwo] at h₁ h₂
    simp only [diagTwo, MonoidHom.coe_mk, OneHom.coe_mk, trace_fin_two_of] at h₁
    set a : ℂˣ := t (.ofAdd (1, 0))
    set b : ℂˣ := t (.ofAdd (0, 1))
    set a' : ℂˣ := t' (.ofAdd (1, 0)) with ha'
    set b' : ℂˣ := t' (.ofAdd (0, 1)) with hb'
    have h : ((a' : ℂ) - a) * (a' - b) = 0 := by linear_combination (-(a' : ℂ)) * h₁ + h₂
    obtain h | h := mul_eq_zero.1 h
    · have h₀ : a' = a := Units.ext (sub_eq_zero.1 h)
      have h₃ : b' = b := Units.ext (by rw [h₀] at h₁; linear_combination -h₁)
      exact .inl ((glTwo p).torus_injective (congrArg diagTwo (Prod.ext h₀ h₃)))
    · have h₀ : a' = b := Units.ext (sub_eq_zero.1 h)
      have h₃ : b' = a := Units.ext (by rw [h₀] at h₁; linear_combination -h₁)
      exact .inr ((glTwo p).torus_injective (congrArg diagTwo (Prod.ext h₀ h₃)))
  · rintro (rfl | rfl)
    · exact ⟨1, by simp⟩
    · let w : GL (Fin 2) ℂ :=
        GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp [det_fin_two])
      refine ⟨w, mul_inv_eq_iff_eq_mul.2 (GeneralLinearGroup.ext fun i j ↦ ?_)⟩
      change (w * glTwoTorus t).val i j = (glTwoTorus (swapCharacter t) * w).val i j
      rw [hswap, ht]
      fin_cases i <;> fin_cases j <;>
        simp [w, diagTwo, GeneralLinearGroup.mkOfDetNeZero, mul_apply, Fin.sum_univ_two]

include hf in
/-- The Satake transform is invariant under the exchange of the two weights. -/
theorem satake_swapCharacter (t : Multiplicative (ℤ × ℤ) →* ℂˣ) :
    (glTwo p).satake f (swapCharacter t) = (glTwo p).satake f t := by
  rw [satake_eq_finsum_coefficient hf, satake_eq_finsum_coefficient hf,
    ← finsum_comp_equiv swapWeight]
  exact finsum_congr fun μ ↦ by rw [coefficient_swapWeight hf]; rfl

section DoubleCoset

variable (p) in
/-- The characteristic function of the double coset of `diag(pⁱ, pʲ)`. -/
def doubleCosetFunction (μ : Multiplicative (⊤ : AddSubgroup (ℤ × ℤ))) : GL (Fin 2) ℚ_[p] → ℂ :=
  (DoubleCoset.doubleCoset (glTwoValue p μ) (padicGLTwo p) (padicGLTwo p)).indicator 1

variable (p) in
/-- The characteristic function of a double coset is spherical. -/
theorem doubleCosetFunction_mem (μ : Multiplicative (⊤ : AddSubgroup (ℤ × ℤ))) :
    doubleCosetFunction p μ ∈ (padicGLTwo p).sphericalHeckeAlgebra ℂ :=
  indicator_doubleCoset_mem (isCompact_padicGLTwo p) (isOpen_padicGLTwo p) _

variable {μ : Multiplicative (⊤ : AddSubgroup (ℤ × ℤ))} (hμ : μ.toAdd.1.1 ≤ μ.toAdd.1.2)

include hμ

/-- The largest absolute value of an entry and that of the determinant on a double coset. -/
theorem norm_eq_of_doubleCosetFunction_ne_zero {g : GL (Fin 2) ℚ_[p]}
    (hg : doubleCosetFunction p μ g ≠ 0) : ‖g.val‖ = (p : ℝ) ^ (-μ.toAdd.1.1) ∧
      ‖g.val.det‖ = (p : ℝ) ^ (-(μ.toAdd.1.1 + μ.toAdd.1.2)) := by
  obtain ⟨k, hk, k', hk', rfl⟩ := DoubleCoset.mem_doubleCoset.1 (Set.mem_of_indicator_ne_zero hg)
  rw [norm_mul_right_of_mem hk', norm_mul_left_of_mem hk]
  refine ⟨norm_glTwoValue hμ, ?_⟩
  rw [Units.val_mul, Units.val_mul, det_mul, det_mul, norm_mul, norm_mul, norm_det_glTwoValue,
    (mem_padicGLTwo.1 hk).2, (mem_padicGLTwo.1 hk').2, one_mul, mul_one]

/-- The Satake transform of the double coset of `diag(pⁱ, pʲ)` with `i ≤ j` has coefficients only
at `(i + r, j - r)` for `0 ≤ r ≤ j - i`. -/
theorem le_of_coefficient_doubleCosetFunction_ne_zero
    {ν : Multiplicative (⊤ : AddSubgroup (ℤ × ℤ))}
    (hν : (glTwo p).coefficient (doubleCosetFunction p μ) ν ≠ 0) :
    μ.toAdd.1.1 ≤ ν.toAdd.1.1 ∧ μ.toAdd.1.1 ≤ ν.toAdd.1.2 ∧
      ν.toAdd.1.1 + ν.toAdd.1.2 = μ.toAdd.1.1 + μ.toAdd.1.2 := by
  have hp : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := exists_of_coefficient_ne_zero hν
  obtain ⟨h₁, h₂⟩ := norm_eq_of_doubleCosetFunction_ne_zero hμ hx
  have e : ((glTwo p).value ν * (upperRightHom (R := ℚ_[p])).toMonoidHom x).val =
      _ := diagTwo_mul_upperRightHom _ x.toAdd
  rw [e] at h₁ h₂
  have h₃ := (norm_le_iff (by positivity)).1 h₁.le
  have h (n : ℤ) (hn : ‖((padicUniformizer p ^ n : ℚ_[p]ˣ) : ℚ_[p])‖ ≤
      (p : ℝ) ^ (-μ.toAdd.1.1)) : μ.toAdd.1.1 ≤ n := by
    rwa [norm_uniformizer_zpow, zpow_le_zpow_iff_right₀ hp, neg_le_neg_iff] at hn
  refine ⟨h _ (h₃ 0 0), h _ (h₃ 1 1), ?_⟩
  rw [det_fin_two_of, mul_zero, sub_zero, ← Units.val_mul, ← zpow_add, norm_uniformizer_zpow,
    zpow_right_inj₀ (zero_lt_one.trans hp) hp.ne', neg_inj] at h₂
  exact h₂

/-- The coefficient at `(i, j)` of the double coset of `diag(pⁱ, pʲ)` with `i ≤ j`. -/
theorem coefficient_doubleCosetFunction_self :
    (glTwo p).coefficient (doubleCosetFunction p μ) μ = Real.sqrt ((glTwo p).modulus μ) := by
  rw [coefficient_eq_of_forall (doubleCosetFunction_mem p μ) fun g hg ↦ by_contra fun h ↦
    hg.ne' (norm_eq_of_doubleCosetFunction_ne_zero hμ h).1]
  refine (congrArg (_ * ·) ?_).trans (mul_one _)
  exact Set.indicator_of_mem (DoubleCoset.mem_doubleCoset_self _ _ _) _

end DoubleCoset

/-- The sum of a character of `T̂ = (ℂˣ)²` and the one with the two factors exchanged. -/
def orbitSum (μ : ℤ × ℤ) (t : Multiplicative (ℤ × ℤ) →* ℂˣ) : ℂ :=
  t (.ofAdd μ) + swapCharacter t (.ofAdd μ)

/-- The orbit sums are symmetric. -/
theorem orbitSum_swap (μ : ℤ × ℤ) : orbitSum μ.swap = orbitSum μ :=
  funext fun _ ↦ add_comm _ _

variable (p) in
/-- Every orbit sum is a Satake transform. -/
theorem orbitSum_mem (μ : ℤ × ℤ) : orbitSum μ ∈ (glTwo p).satakeImage := by
  induction h : (μ.1 - μ.2).natAbs using Nat.strong_induction_on generalizing μ with
  | _ n ih =>
  subst h
  wlog hμ : μ.1 ≤ μ.2 generalizing μ
  · rw [← orbitSum_swap]
    refine this μ.swap (fun m hm ν hν ↦ ih m ?_ ν hν) (le_of_not_ge hμ)
    simp only [Prod.fst_swap, Prod.snd_swap] at hm
    omega
  let ν₀ : Multiplicative (⊤ : AddSubgroup (ℤ × ℤ)) := .ofAdd ⟨μ, trivial⟩
  let f := doubleCosetFunction p ν₀
  have hf := doubleCosetFunction_mem p ν₀
  have h₀ : (glTwo p).coefficient f ν₀ ≠ 0 := by
    rw [coefficient_doubleCosetFunction_self (μ := ν₀) hμ, Complex.ofReal_ne_zero]
    exact (Real.sqrt_pos.2 ((glTwo p).modulus_pos _)).ne'
  have hsum : ∑ ν ∈ (finite_support_coefficient hf).toFinset,
      (glTwo p).coefficient f ν • orbitSum ν.toAdd.1 ∈ (glTwo p).satakeImage := by
    have hs (t : Multiplicative (ℤ × ℤ) →* ℂˣ) : (glTwo p).satake f t =
        ∑ ν ∈ (finite_support_coefficient hf).toFinset,
          (glTwo p).coefficient f ν * t (.ofAdd ν.toAdd.1) := by
      rw [satake_eq_finsum_coefficient hf, finsum_eq_sum_of_support_subset]
      rw [Set.Finite.coe_toFinset]
      exact fun ν hν ↦ left_ne_zero_of_mul hν
    have hf' : (glTwo p).satake f ∈ (glTwo p).satakeImage := ⟨f, hf, rfl⟩
    convert (glTwo p).satakeImage.add_mem hf' hf' using 1
    funext t
    rw [Pi.add_apply]
    nth_rw 2 [← satake_swapCharacter hf]
    rw [hs, hs, ← Finset.sum_add_distrib, Finset.sum_apply]
    exact Finset.sum_congr rfl fun ν _ ↦ mul_add _ _ _
  classical
  rw [← Finset.sum_filter_add_sum_filter_not _ fun ν ↦ ν = ν₀ ∨ ν = swapWeight ν₀,
    Submodule.add_mem_iff_left _ (Submodule.sum_mem _ fun ν hν ↦ Submodule.smul_mem _ _ ?_),
    Finset.sum_congr rfl (g := fun _ ↦ (glTwo p).coefficient f ν₀ • orbitSum μ), Finset.sum_const,
    ← Nat.cast_smul_eq_nsmul ℂ, Submodule.smul_mem_iff _ ?_, Submodule.smul_mem_iff _ h₀] at hsum
  · exact hsum
  · rw [Nat.cast_ne_zero, Finset.card_ne_zero]
    exact ⟨ν₀, Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 h₀, .inl rfl⟩⟩
  · intro ν hν
    obtain rfl | rfl := (Finset.mem_filter.1 hν).2
    · rfl
    · rw [coefficient_swapWeight hf]
      exact congrArg _ (orbitSum_swap μ)
  · obtain ⟨hν, hne⟩ := Finset.mem_filter.1 hν
    obtain ⟨h₁, h₂, h₃⟩ : μ.1 ≤ ν.toAdd.1.1 ∧ μ.1 ≤ ν.toAdd.1.2 ∧
        ν.toAdd.1.1 + ν.toAdd.1.2 = μ.1 + μ.2 :=
      le_of_coefficient_doubleCosetFunction_ne_zero (μ := ν₀) hμ ((Set.Finite.mem_toFinset _).1 hν)
    refine ih _ ?_ _ rfl
    have hne₁ : ν.toAdd.1.1 ≠ μ.1 := fun e ↦ hne (.inl (Multiplicative.toAdd.injective
      (Subtype.ext (Prod.ext e (by show _ = μ.2; omega)))))
    have hne₂ : ν.toAdd.1.2 ≠ μ.1 := fun e ↦ hne (.inr (Multiplicative.toAdd.injective
      (Subtype.ext (Prod.ext (by show _ = μ.2; omega) e))))
    omega

variable (p) in
/-- **Satake's theorem for `GL₂(ℚ_p)`**. -/
theorem isDual_glTwo : (glTwo p).IsDual where
  satake_congr f hf t t' h := by
    obtain rfl | rfl := isConjugate_glTwo_iff.1 h
    · rfl
    · exact (satake_swapCharacter hf t).symm
  satake_injective f hf h := eq_zero_of_satake_eq_zero hf h
  satake_surjective c hc := by
    let h (t : Multiplicative (ℤ × ℤ) →* ℂˣ) : ℂ := c.sum fun μ a ↦ a * t (.ofAdd μ.1)
    have hh : (2 : ℂ) • h = ∑ μ ∈ c.support, c μ • orbitSum μ.1 := by
      funext t
      have hs : h t = h (swapCharacter t) := hc _ _ (isConjugate_glTwo_iff.2 (.inr rfl))
      rw [two_smul, Pi.add_apply]
      nth_rw 2 [hs]
      rw [Finset.sum_apply]
      exact Finset.sum_add_distrib.symm.trans (Finset.sum_congr rfl fun μ _ ↦ (mul_add _ _ _).symm)
    have hm : h ∈ (glTwo p).satakeImage := by
      rw [← Submodule.smul_mem_iff _ (two_ne_zero (α := ℂ)), hh]
      exact Submodule.sum_mem _ fun μ _ ↦ Submodule.smul_mem _ _ (orbitSum_mem p _)
    obtain ⟨f, hf, e⟩ := hm
    exact ⟨f, hf, congrFun e⟩

end ComplementaryLemmas.SatakeDatum

end
