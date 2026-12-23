/-
The group GL₂ of the p-adic numbers: the Cartan and the Iwasawa decomposition.
-/
import Canon.Lemmas.ComplementaryLemmas.Satake.PadicUnits
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo

/-!
# Two by two matrices over the `p`-adic numbers

The compact open subgroup `GL₂(ℤ_p)` of `GL₂(ℚ_p)`.  Its double cosets are told apart by the largest
absolute value of an entry and by the absolute value of the determinant, and every matrix is the
product of an upper triangular unipotent one, of `diag(pⁱ, pʲ)` and of a matrix in `GL₂(ℤ_p)`.

## Main definitions

* `ComplementaryLemmas.padicGLTwo`: the subgroup `GL₂(ℤ_p)`.
* `ComplementaryLemmas.PadicMatrices.diagTwo`: the diagonal matrices.
* `ComplementaryLemmas.PadicMatrices.glTwoValue`: the matrices `diag(pⁱ, pʲ)`.
* `ComplementaryLemmas.PadicMatrices.glTwoPosition`: the pair `(i, j)` of the decomposition.

## Main results

* `ComplementaryLemmas.isCompact_padicGLTwo`, `ComplementaryLemmas.isOpen_padicGLTwo`
* `ComplementaryLemmas.PadicMatrices.exists_eq_mul_mul`: the Cartan decomposition.
* `ComplementaryLemmas.PadicMatrices.exists_eq_glTwoValue_mul`: the Iwasawa decomposition.
-/

open Matrix
open Matrix.GeneralLinearGroup (upperRightHom)
open scoped Matrix.Norms.Elementwise

noncomputable section

namespace ComplementaryLemmas

variable {p : ℕ} [Fact p.Prime]

variable (p) in
/-- The compact subgroup `GL₂(ℤ_p)` of `GL₂(ℚ_p)`. -/
def padicGLTwo : Subgroup (GL (Fin 2) ℚ_[p]) :=
  (Matrix.GeneralLinearGroup.map (PadicInt.Coe.ringHom (p := p))).range

/-- The matrices in `GL₂(ℤ_p)` are those with entries in `ℤ_p` and determinant in `ℤ_pˣ`. -/
theorem mem_padicGLTwo {g : GL (Fin 2) ℚ_[p]} :
    g ∈ padicGLTwo p ↔ ‖g.val‖ ≤ 1 ∧ ‖g.val.det‖ = 1 := by
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨(norm_le_iff zero_le_one).2 fun i j ↦ (k.val i j).2, ?_⟩
    have h := PadicInt.norm_units (GeneralLinearGroup.det k)
    rw [PadicInt.norm_def] at h
    exact (congrArg _ (RingHom.map_det (PadicInt.Coe.ringHom (p := p)) k.val).symm).trans h
  · rintro ⟨h, hd⟩
    have h' := (norm_le_iff zero_le_one).1 h
    let A : Matrix (Fin 2) (Fin 2) ℤ_[p] := .of fun i j ↦ ⟨g.val i j, h' i j⟩
    have hA : ((A.det : ℤ_[p]) : ℚ_[p]) = g.val.det :=
      RingHom.map_det (PadicInt.Coe.ringHom (p := p)) A
    refine ⟨GeneralLinearGroup.mk'' A (PadicInt.isUnit_iff.2 ?_),
      GeneralLinearGroup.ext fun i j ↦ rfl⟩
    rw [PadicInt.norm_def, hA, hd]

variable (p) in
/-- `GL₂(ℤ_p)` is compact. -/
theorem isCompact_padicGLTwo : IsCompact (padicGLTwo p : Set (GL (Fin 2) ℚ_[p])) := by
  have : CompactSpace (Matrix (Fin 2) (Fin 2) ℤ_[p]) :=
    inferInstanceAs (CompactSpace (Fin 2 → Fin 2 → ℤ_[p]))
  have h : Continuous (RingHom.mapMatrix (m := Fin 2) (PadicInt.Coe.ringHom (p := p))) :=
    continuous_id.matrix_map continuous_subtype_val
  exact isCompact_range (Continuous.units_map
    (RingHom.mapMatrix (m := Fin 2) (PadicInt.Coe.ringHom (p := p))).toMonoidHom h)

variable (p) in
/-- `GL₂(ℤ_p)` is open. -/
theorem isOpen_padicGLTwo : IsOpen (padicGLTwo p : Set (GL (Fin 2) ℚ_[p])) := by
  have e : (padicGLTwo p : Set (GL (Fin 2) ℚ_[p])) =
      (⋂ i, ⋂ j, (fun g : GL (Fin 2) ℚ_[p] ↦ g.val i j) ⁻¹' Metric.closedBall 0 1) ∩
        (fun g : GL (Fin 2) ℚ_[p] ↦ g.val.det) ⁻¹' Metric.sphere 0 1 := by
    ext g
    simp only [SetLike.mem_coe, mem_padicGLTwo, norm_le_iff zero_le_one, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_preimage, mem_closedBall_zero_iff, mem_sphere_zero_iff_norm]
  rw [e]
  refine (isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
    (IsUltrametricDist.isOpen_closedBall _ one_ne_zero).preimage ?_).inter
      ((IsUltrametricDist.isOpen_sphere _ one_ne_zero).preimage ?_)
  · exact Units.continuous_val.matrix_elem i j
  · exact Units.continuous_val.matrix_det

namespace PadicMatrices

/-! ### The Cartan decomposition -/

section Norm

variable {F : Type*} [NormedField F] [IsUltrametricDist F] (A B : Matrix (Fin 2) (Fin 2) F)

/-- The largest absolute value of an entry is submultiplicative. -/
theorem norm_matrixTwo_mul_le : ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  refine (norm_le_iff (by positivity)).2 fun i j ↦ ?_
  rw [mul_apply, Fin.sum_univ_two]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;>
  · rw [norm_mul]
    exact mul_le_mul (norm_entry_le_entrywise_sup_norm A) (norm_entry_le_entrywise_sup_norm B)
      (norm_nonneg _) (norm_nonneg _)

/-- The absolute value of the determinant. -/
theorem norm_detTwo_le : ‖A.det‖ ≤ ‖A‖ * ‖A‖ := by
  rw [det_fin_two, sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul (norm_entry_le_entrywise_sup_norm A) (norm_entry_le_entrywise_sup_norm A)
      (norm_nonneg _) (norm_nonneg _)
  · rw [norm_neg, norm_mul]
    exact mul_le_mul (norm_entry_le_entrywise_sup_norm A) (norm_entry_le_entrywise_sup_norm A)
      (norm_nonneg _) (norm_nonneg _)

end Norm

/-- Multiplication by `GL₂(ℤ_p)` from the left does not change the largest absolute value. -/
theorem norm_mul_left_of_mem {k : GL (Fin 2) ℚ_[p]} (hk : k ∈ padicGLTwo p)
    (g : GL (Fin 2) ℚ_[p]) : ‖(k * g).val‖ = ‖g.val‖ := by
  have h {k : GL (Fin 2) ℚ_[p]} (hk : k ∈ padicGLTwo p) (g : GL (Fin 2) ℚ_[p]) :
      ‖(k * g).val‖ ≤ ‖g.val‖ :=
    (norm_matrixTwo_mul_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (mem_padicGLTwo.1 hk).1)
  refine le_antisymm (h hk g) ?_
  have := h (inv_mem hk) (k * g)
  rwa [inv_mul_cancel_left] at this

/-- Multiplication by `GL₂(ℤ_p)` from the right does not change the largest absolute value. -/
theorem norm_mul_right_of_mem {k : GL (Fin 2) ℚ_[p]} (hk : k ∈ padicGLTwo p)
    (g : GL (Fin 2) ℚ_[p]) : ‖(g * k).val‖ = ‖g.val‖ := by
  have h {k : GL (Fin 2) ℚ_[p]} (hk : k ∈ padicGLTwo p) (g : GL (Fin 2) ℚ_[p]) :
      ‖(g * k).val‖ ≤ ‖g.val‖ :=
    (norm_matrixTwo_mul_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (mem_padicGLTwo.1 hk).1)
  refine le_antisymm (h hk g) ?_
  have := h (inv_mem hk) (g * k)
  rwa [mul_inv_cancel_right] at this

/-- The diagonal matrices. -/
def diagTwo {F : Type*} [Field F] : Fˣ × Fˣ →* GL (Fin 2) F where
  toFun x := ⟨!![x.1, 0; 0, x.2], !![x.1⁻¹, 0; 0, x.2⁻¹], by simp [one_fin_two],
    by simp [one_fin_two]⟩
  map_one' := by simp [Units.ext_iff, one_fin_two]
  map_mul' x y := by simp [Units.ext_iff]

/-- A matrix with entries in `ℤ_p` and determinant in `ℤ_pˣ` lies in `GL₂(ℤ_p)`. -/
theorem exists_mem_padicGLTwo {A : Matrix (Fin 2) (Fin 2) ℚ_[p]} (h : ∀ i j, ‖A i j‖ ≤ 1)
    (hd : ‖A.det‖ = 1) : ∃ k ∈ padicGLTwo p, k.val = A :=
  ⟨GeneralLinearGroup.mkOfDetNeZero A fun h0 ↦ by simp [h0] at hd,
    mem_padicGLTwo.2 ⟨(norm_le_iff zero_le_one).2 h, hd⟩, rfl⟩

/-- Every entry can be moved to the last place by `GL₂(ℤ_p)` on both sides. -/
theorem exists_mul_mul_apply_one_one (g : GL (Fin 2) ℚ_[p]) (i j : Fin 2) :
    ∃ k ∈ padicGLTwo p, ∃ k' ∈ padicGLTwo p, (k * g * k').val 1 1 = g.val i j := by
  obtain ⟨w, hw, e⟩ := exists_mem_padicGLTwo (p := p) (A := !![0, 1; 1, 0])
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp) (by simp [det_fin_two])
  refine ⟨if i = 1 then 1 else w, by split_ifs; exacts [one_mem _, hw],
    if j = 1 then 1 else w, by split_ifs; exacts [one_mem _, hw], ?_⟩
  fin_cases i <;> fin_cases j <;> simp [e, mul_apply, Fin.sum_univ_two, vecMul, dotProduct]

/-- Every matrix is, up to `GL₂(ℤ_p)` on both sides, a diagonal matrix whose last entry has the
largest absolute value. -/
theorem exists_eq_diagTwo (g : GL (Fin 2) ℚ_[p]) : ∃ k ∈ padicGLTwo p, ∃ k' ∈ padicGLTwo p, ∃ x,
    k * g * k' = diagTwo x ∧ ‖(x.2 : ℚ_[p])‖ = ‖g.val‖ := by
  obtain ⟨⟨i, j⟩, hij⟩ := Finite.exists_max fun x : Fin 2 × Fin 2 ↦ ‖g.val x.1 x.2‖
  have e : ‖g.val i j‖ = ‖g.val‖ := le_antisymm (norm_entry_le_entrywise_sup_norm _)
    ((norm_le_iff (norm_nonneg _)).2 fun i' j' ↦ hij (i', j'))
  obtain ⟨k, hk, k', hk', h⟩ := exists_mul_mul_apply_one_one g i j
  set m := k * g * k' with hm
  have hn : ‖m.val 1 1‖ = ‖m.val‖ := by
    rw [h, e, hm, norm_mul_right_of_mem hk', norm_mul_left_of_mem hk]
  have h0 : m.val 1 1 ≠ 0 := by
    rw [← norm_ne_zero_iff, hn, norm_ne_zero_iff]
    exact m.ne_zero
  have hle (i j) : ‖-(m.val i j / m.val 1 1)‖ ≤ 1 := by
    rw [norm_neg, norm_div, hn]
    exact div_le_one_of_le₀ (norm_entry_le_entrywise_sup_norm _) (norm_nonneg _)
  obtain ⟨u, hu, eu⟩ := exists_mem_padicGLTwo (p := p)
    (A := !![1, -(m.val 0 1 / m.val 1 1); 0, 1])
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [-norm_neg, -norm_div, hle])
    (by simp [det_fin_two])
  obtain ⟨l, hl, el⟩ := exists_mem_padicGLTwo (p := p)
    (A := !![1, 0; -(m.val 1 0 / m.val 1 1), 1])
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [-norm_neg, -norm_div, hle])
    (by simp [det_fin_two])
  have hdet : m.val.det ≠ 0 := GeneralLinearGroup.det_ne_zero m
  refine ⟨u * k, mul_mem hu hk, k' * l, mul_mem hk' hl,
    (Units.mk0 (m.val.det / m.val 1 1) (div_ne_zero hdet h0), Units.mk0 _ h0), ?_, ?_⟩
  · have e' : u * k * g * (k' * l) = u * m * l := by rw [hm]; group
    rw [e']
    refine Units.ext ?_
    rw [Units.val_mul, Units.val_mul, eu, el]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mul_apply, Fin.sum_univ_two, diagTwo, det_fin_two, vecMul, dotProduct] <;>
      field_simp <;> ring
  · rw [Units.val_mk0, h, e]

/-- The determinant of a diagonal matrix. -/
theorem det_diagTwo {F : Type*} [Field F] (x : Fˣ × Fˣ) : (diagTwo x).val.det = x.1 * x.2 := by
  simp [diagTwo, det_fin_two]

/-- The diagonal matrices with entries in `ℤ_pˣ` lie in `GL₂(ℤ_p)`. -/
theorem diagTwo_mem {x : ℚ_[p]ˣ × ℚ_[p]ˣ} (h₁ : ‖(x.1 : ℚ_[p])‖ = 1)
    (h₂ : ‖(x.2 : ℚ_[p])‖ = 1) : diagTwo x ∈ padicGLTwo p :=
  mem_padicGLTwo.2 ⟨(norm_le_iff zero_le_one).2 fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [diagTwo, h₁, h₂],
      by rw [det_diagTwo, norm_mul, h₁, h₂, one_mul]⟩

/-- **The Cartan decomposition**: two matrices with the same largest absolute value of an entry and
the same absolute value of the determinant lie in one double coset of `GL₂(ℤ_p)`. -/
theorem exists_eq_mul_mul {g h : GL (Fin 2) ℚ_[p]} (hn : ‖g.val‖ = ‖h.val‖)
    (hd : ‖g.val.det‖ = ‖h.val.det‖) :
    ∃ k ∈ padicGLTwo p, ∃ k' ∈ padicGLTwo p, h = k * g * k' := by
  have hdet {k g k' : GL (Fin 2) ℚ_[p]} (hk : k ∈ padicGLTwo p) (hk' : k' ∈ padicGLTwo p) :
      ‖(k * g * k').val.det‖ = ‖g.val.det‖ := by
    rw [Units.val_mul, Units.val_mul, det_mul, det_mul, norm_mul, norm_mul, (mem_padicGLTwo.1 hk).2,
      (mem_padicGLTwo.1 hk').2, one_mul, mul_one]
  obtain ⟨k₁, h₁, k₂, h₂, x, ex, hx₁⟩ := exists_eq_diagTwo g
  obtain ⟨k₃, h₃, k₄, h₄, y, ey, hy₁⟩ := exists_eq_diagTwo h
  have e₂ : ‖(x.2 : ℚ_[p])‖ = ‖(y.2 : ℚ_[p])‖ := by rw [hx₁, hy₁, hn]
  have e₁ : ‖(x.1 : ℚ_[p])‖ = ‖(y.1 : ℚ_[p])‖ := by
    have e := hdet (g := g) h₁ h₂
    have e' := hdet (g := h) h₃ h₄
    rw [ex, det_diagTwo, norm_mul] at e
    rw [ey, det_diagTwo, norm_mul, ← hd, ← e, e₂] at e'
    exact (mul_right_cancel₀ (norm_ne_zero_iff.2 y.2.ne_zero) e').symm
  have hz {a b : ℚ_[p]ˣ} (hab : ‖(a : ℚ_[p])‖ = ‖(b : ℚ_[p])‖) :
      ‖((b * a⁻¹ : ℚ_[p]ˣ) : ℚ_[p])‖ = 1 := by
    rw [Units.val_mul, norm_mul, ← hab, ← norm_mul, Units.mul_inv, norm_one]
  refine ⟨k₃⁻¹ * diagTwo (y * x⁻¹) * k₁, mul_mem (mul_mem (inv_mem h₃)
    (diagTwo_mem (hz e₁) (hz e₂))) h₁, k₂ * k₄⁻¹,
    mul_mem h₂ (inv_mem h₄), ?_⟩
  have e : h = k₃⁻¹ * diagTwo y * k₄⁻¹ := by rw [← ey]; group
  rw [e, show y = y * x⁻¹ * x by rw [inv_mul_cancel_right], map_mul, ← ex]
  group

/-! ### The Iwasawa decomposition -/

variable (p) in
/-- The cocharacter `(i, j)` of `GL₂` has the value `diag(pⁱ, pʲ)` at `p`. -/
def glTwoValue : Multiplicative (⊤ : AddSubgroup (ℤ × ℤ)) →* GL (Fin 2) ℚ_[p] where
  toFun μ := diagTwo (padicUniformizer p ^ μ.toAdd.1.1, padicUniformizer p ^ μ.toAdd.1.2)
  map_one' := map_one diagTwo
  map_mul' μ ν := by
    rw [← map_mul]
    exact congrArg diagTwo (Prod.ext (zpow_add _ _ _) (zpow_add _ _ _))

/-- An entry of the last row with the larger absolute value. -/
def lastEntry (A : Matrix (Fin 2) (Fin 2) ℚ_[p]) : ℚ_[p] :=
  if ‖A 1 0‖ ≤ ‖A 1 1‖ then A 1 1 else A 1 0

/-- The absolute value of the last entry. -/
theorem norm_lastEntry (A : Matrix (Fin 2) (Fin 2) ℚ_[p]) :
    ‖lastEntry A‖ = max ‖A 1 0‖ ‖A 1 1‖ := by
  rw [lastEntry]
  split_ifs with h
  · exact (max_eq_right h).symm
  · exact (max_eq_left (not_le.1 h).le).symm

/-- The last row of an invertible matrix is not zero. -/
theorem lastEntry_ne_zero (g : GL (Fin 2) ℚ_[p]) : lastEntry g.val ≠ 0 := fun h ↦ by
  have h' := norm_lastEntry g.val
  rw [h, norm_zero] at h'
  have h₀ : g.val 1 0 = 0 := norm_le_zero_iff.1 ((le_max_left _ _).trans h'.ge)
  have h₁ : g.val 1 1 = 0 := norm_le_zero_iff.1 ((le_max_right _ _).trans h'.ge)
  refine GeneralLinearGroup.det_ne_zero g ?_
  rw [det_fin_two, h₀, h₁, mul_zero, mul_zero, sub_zero]

/-- The position of a matrix in the Iwasawa decomposition. -/
def glTwoPosition (g : GL (Fin 2) ℚ_[p]) : Multiplicative (⊤ : AddSubgroup (ℤ × ℤ)) :=
  .ofAdd ⟨(g.val.det.valuation - (lastEntry g.val).valuation, (lastEntry g.val).valuation), trivial⟩

variable (p) in
/-- The upper triangular unipotent matrices. -/
def glTwoUnipotent : Subgroup (GL (Fin 2) ℚ_[p]) :=
  (upperRightHom (R := ℚ_[p])).toMonoidHom.range

/-- The absolute value of a power of `p`. -/
theorem norm_uniformizer_zpow (n : ℤ) :
    ‖((padicUniformizer p ^ n : ℚ_[p]ˣ) : ℚ_[p])‖ = (p : ℝ) ^ (-n) := by
  rw [Units.val_zpow_eq_zpow_val, padicUniformizer, Units.val_mk0, norm_zpow, Padic.norm_p,
    inv_zpow', ]

/-- Numbers of the same absolute value have the same order. -/
theorem valuation_eq_iff {x : ℚ_[p]} (hx : x ≠ 0) {n : ℤ} :
    x.valuation = n ↔ ‖x‖ = (p : ℝ) ^ (-n) := by
  have hp : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  rw [Padic.norm_eq_zpow_neg_valuation hx, zpow_right_inj₀ (zero_lt_one.trans hp) hp.ne', neg_inj]

/-- The position of a matrix with given absolute values of the determinant and of the last row. -/
theorem glTwoPosition_eq {g : GL (Fin 2) ℚ_[p]} {μ : Multiplicative (⊤ : AddSubgroup (ℤ × ℤ))}
    (h₁ : ‖g.val.det‖ = (p : ℝ) ^ (-(μ.toAdd.1.1 + μ.toAdd.1.2)))
    (h₂ : ‖lastEntry g.val‖ = (p : ℝ) ^ (-μ.toAdd.1.2)) : glTwoPosition g = μ := by
  refine Multiplicative.toAdd.injective (Subtype.ext (Prod.ext ?_ ?_))
  · change g.val.det.valuation - (lastEntry g.val).valuation = μ.toAdd.1.1
    rw [(valuation_eq_iff (GeneralLinearGroup.det_ne_zero g)).2 h₁,
      (valuation_eq_iff (lastEntry_ne_zero g)).2 h₂, add_sub_cancel_right]
  · exact (valuation_eq_iff (lastEntry_ne_zero g)).2 h₂

/-- The last row is unchanged by the unipotent matrices. -/
theorem upperRightHom_mul_apply_one (x : ℚ_[p]) (g : GL (Fin 2) ℚ_[p]) (j : Fin 2) :
    (upperRightHom x * g).val 1 j = g.val 1 j := by
  simp [mul_apply, Fin.sum_univ_two]

/-- The absolute value of the last row of a matrix in `GL₂(ℤ_p)` is one. -/
theorem norm_lastEntry_of_mem {k : GL (Fin 2) ℚ_[p]} (hk : k ∈ padicGLTwo p) :
    ‖lastEntry k.val‖ = 1 := by
  obtain ⟨h, hd⟩ := mem_padicGLTwo.1 hk
  have h' := (norm_le_iff zero_le_one).1 h
  rw [norm_lastEntry]
  refine le_antisymm (max_le (h' 1 0) (h' 1 1)) ?_
  rw [← hd, det_fin_two, sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
  rw [norm_neg, norm_mul, norm_mul, max_comm]
  exact max_le_max (mul_le_of_le_one_left (norm_nonneg _) (h' 0 1))
    (mul_le_of_le_one_left (norm_nonneg _) (h' 0 0))

/-- The determinant of `μ(p)`. -/
theorem norm_det_glTwoValue (μ : Multiplicative (⊤ : AddSubgroup (ℤ × ℤ))) :
    ‖(glTwoValue p μ).val.det‖ = (p : ℝ) ^ (-(μ.toAdd.1.1 + μ.toAdd.1.2)) := by
  change ‖(diagTwo _).val.det‖ = _
  rw [det_diagTwo, ← Units.val_mul, ← zpow_add, norm_uniformizer_zpow]

/-- The position of `n μ(p) k`. -/
theorem glTwoPosition_mul (μ : Multiplicative (⊤ : AddSubgroup (ℤ × ℤ))) {n k : GL (Fin 2) ℚ_[p]}
    (hn : n ∈ glTwoUnipotent p) (hk : k ∈ padicGLTwo p) :
    glTwoPosition (n * glTwoValue p μ * k) = μ := by
  obtain ⟨x, rfl⟩ := hn
  refine glTwoPosition_eq ?_ ?_
  · rw [Units.val_mul, Units.val_mul, det_mul, det_mul, norm_mul, norm_mul, norm_det_glTwoValue,
      (mem_padicGLTwo.1 hk).2, mul_one]
    refine mul_eq_right₀ (zpow_ne_zero _ ?_) |>.2 ?_
    · exact Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    · change ‖(upperRightHom x.toAdd).val.det‖ = 1
      simp [det_fin_two]
  · have h (j : Fin 2) : ‖((upperRightHom x.toAdd) * glTwoValue p μ * k).val 1 j‖ =
        (p : ℝ) ^ (-μ.toAdd.1.2) * ‖k.val 1 j‖ := by
      rw [mul_assoc, upperRightHom_mul_apply_one, ← norm_uniformizer_zpow, ← norm_mul]
      congr 1
      simp [glTwoValue, diagTwo, mul_apply, Fin.sum_univ_two]
    rw [norm_lastEntry]
    refine (congrArg₂ max (h 0) (h 1)).trans ?_
    rw [← mul_max_of_nonneg _ _ (zpow_nonneg (Nat.cast_nonneg _) _), ← norm_lastEntry,
      norm_lastEntry_of_mem hk, mul_one]

/-- A multiple of the last row can be subtracted from the first so that the entries become as small
as possible. -/
theorem exists_norm_sub_mul_le (A : Matrix (Fin 2) (Fin 2) ℚ_[p]) (h : lastEntry A ≠ 0) :
    ∃ x, ∀ j, ‖A 0 j - x * A 1 j‖ ≤ ‖A.det‖ / ‖lastEntry A‖ := by
  rw [lastEntry] at h ⊢
  split_ifs at h ⊢ with hA
  · refine ⟨A 0 1 / A 1 1, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · rw [← norm_div, det_fin_two, sub_div, mul_div_cancel_right₀ _ h, mul_comm_div, mul_div_assoc]
    · rw [div_mul_cancel₀ _ h, sub_self, norm_zero]
      positivity
  · refine ⟨A 0 0 / A 1 0, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · rw [div_mul_cancel₀ _ h, sub_self, norm_zero]
      positivity
    · rw [← norm_div, det_fin_two, sub_div, mul_div_cancel_right₀ _ h, norm_sub_rev, mul_comm_div,
        mul_div_assoc]

/-- Multiplication by a diagonal matrix scales the rows. -/
theorem diagTwo_mul_apply {F : Type*} [Field F] (x : Fˣ × Fˣ) (g : GL (Fin 2) F) (j : Fin 2) :
    (diagTwo x * g).val 0 j = x.1 * g.val 0 j ∧ (diagTwo x * g).val 1 j = x.2 * g.val 1 j := by
  simp [diagTwo, mul_apply, Fin.sum_univ_two]

/-- **The Iwasawa decomposition** of `GL₂(ℚ_p)`. -/
theorem exists_eq_glTwoValue_mul (g : GL (Fin 2) ℚ_[p]) : ∃ n ∈ glTwoUnipotent p,
    ∃ k ∈ padicGLTwo p, g = n * glTwoValue p (glTwoPosition g) * k := by
  set μ := glTwoPosition g
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h₂ : ‖lastEntry g.val‖ = (p : ℝ) ^ (-μ.toAdd.1.2) :=
    (valuation_eq_iff (lastEntry_ne_zero g)).1 rfl
  have h₁ : ‖g.val.det‖ = (p : ℝ) ^ (-(μ.toAdd.1.1 + μ.toAdd.1.2)) :=
    (valuation_eq_iff (GeneralLinearGroup.det_ne_zero g)).1 (sub_add_cancel _ _).symm
  obtain ⟨x, hx⟩ := exists_norm_sub_mul_le g.val (lastEntry_ne_zero g)
  have e : (glTwoValue p μ)⁻¹ = diagTwo (padicUniformizer p ^ (-μ.toAdd.1.1),
      padicUniformizer p ^ (-μ.toAdd.1.2)) := (map_inv (glTwoValue p) μ).symm
  refine ⟨upperRightHom x, ⟨.ofAdd x, rfl⟩,
    (glTwoValue p μ)⁻¹ * (upperRightHom (-x) * g), mem_padicGLTwo.2 ⟨?_, ?_⟩, ?_⟩
  · rw [e]
    refine (norm_le_iff zero_le_one).2 (Fin.forall_fin_two.2 ⟨fun j ↦ ?_, fun j ↦ ?_⟩)
    · have h0 : (upperRightHom (-x) * g).val 0 j = g.val 0 j - x * g.val 1 j := by
        simp [mul_apply, Fin.sum_univ_two, sub_eq_add_neg]
      rw [(diagTwo_mul_apply _ _ j).1, norm_mul, norm_uniformizer_zpow, h0]
      refine (mul_le_mul_of_nonneg_left (hx j) (by positivity)).trans_eq ?_
      rw [h₁, h₂, ← zpow_sub₀ hp.ne', ← zpow_add₀ hp.ne']
      simp
    · rw [(diagTwo_mul_apply _ _ j).2, norm_mul, norm_uniformizer_zpow, upperRightHom_mul_apply_one]
      have h : ‖g.val 1 j‖ ≤ ‖lastEntry g.val‖ := by
        rw [norm_lastEntry]
        fin_cases j
        exacts [le_max_left _ _, le_max_right _ _]
      refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
      rw [h₂, ← zpow_add₀ hp.ne']
      simp
  · have hu : (upperRightHom (-x) : GL (Fin 2) ℚ_[p]).val.det = 1 := by
      simp [det_fin_two]
    rw [Units.val_mul, Units.val_mul, det_mul, det_mul, hu, one_mul, norm_mul, ← map_inv,
      norm_det_glTwoValue, h₁, ← zpow_add₀ hp.ne']
    refine (congrArg _ ?_).trans (zpow_zero _)
    simp only [toAdd_inv, AddSubgroup.coe_neg, Prod.fst_neg, Prod.snd_neg]
    ring
  · rw [AddChar.map_neg_eq_inv]
    group

/-- The values of the cocharacters normalise the unipotent matrices. -/
theorem conj_upperRightHom {F : Type*} [Field F] (x : Fˣ × Fˣ) (y : F) :
    diagTwo x * upperRightHom y * (diagTwo x)⁻¹ =
      upperRightHom (x.1 * y * (x.2⁻¹ : Fˣ)) := by
  rw [mul_inv_eq_iff_eq_mul]
  refine GeneralLinearGroup.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [diagTwo, mul_apply, Fin.sum_univ_two]

/-- The diagonal matrices determine their entries. -/
theorem diagTwo_injective {F : Type*} [Field F] : Function.Injective (diagTwo (F := F)) :=
  fun x y h ↦ by
    have h₀ := congr($h 0 0)
    have h₁ := congr($h 1 1)
    exact Prod.ext (Units.ext (by simpa [diagTwo] using h₀))
      (Units.ext (by simpa [diagTwo] using h₁))

end PadicMatrices

end ComplementaryLemmas

end
