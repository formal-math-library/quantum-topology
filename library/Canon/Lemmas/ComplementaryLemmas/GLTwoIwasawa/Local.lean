import Canon.RepresentationTheory.Smooth.Admissible
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import Mathlib.MeasureTheory.Measure.Haar.DistribChar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.Algebra.Star.Unitary

/-!
# Maximal compact subgroups of `GL₂` of a local field

The content of a unit of `ℝ` and of `ℂ`, and a criterion for a compact subgroup `K` of `GL₂(k)`, `k`
a normed field, to be a maximal compact subgroup: every matrix is the product of an upper triangular
one and one of `K`, and `K` contains every upper triangular matrix with diagonal entries of norm `1`
that lies in a compact subgroup containing `K`. The orthogonal group of the real plane is an example.
-/

open MeasureTheory Matrix Matrix.GeneralLinearGroup
open scoped NNReal Pointwise

namespace ComplementaryLemmas.GLTwoIwasawa

section Content

/-- The content of a unit of `ℝ` is its absolute value. -/
theorem distribHaarChar_real (u : ℝˣ) : distribHaarChar ℝ u = ‖(u : ℝ)‖₊ := by
  have hs : u • Set.Icc (0 : ℝ) 1 = (u : ℝ) • Set.Icc (0 : ℝ) 1 := by
    ext; simp [Set.mem_smul_set, Units.smul_def]
  refine distribHaarChar_eq_of_measure_smul_eq_mul (μ := volume) (s := Set.Icc (0 : ℝ) 1)
    (by simp [Real.volume_Icc]) (by simp [Real.volume_Icc]) ?_
  rw [hs, Measure.addHaar_smul, Module.finrank_self, pow_one, ← Real.norm_eq_abs, ofReal_norm]
  rfl

/-- The content of a unit of `ℂ` is the square of its absolute value. -/
theorem distribHaarChar_complex (u : ℂˣ) : distribHaarChar ℂ u = ‖(u : ℂ)‖₊ ^ 2 := by
  have hs : u • Metric.closedBall (0 : ℂ) 1 = (u : ℂ) • Metric.closedBall (0 : ℂ) 1 := by
    ext; simp only [Set.mem_smul_set, Units.smul_def]
  refine distribHaarChar_eq_of_measure_smul_eq_mul (μ := volume) (s := Metric.closedBall (0 : ℂ) 1)
    (Metric.measure_closedBall_pos _ _ one_pos).ne' measure_closedBall_lt_top.ne ?_
  rw [hs, smul_closedBall _ _ zero_le_one, smul_zero, Complex.volume_closedBall,
    Complex.volume_closedBall, mul_one, ENNReal.ofReal_one, one_pow, one_mul, ENNReal.coe_pow,
    ofReal_norm, enorm_eq_nnnorm]

/-- Units of the same norm have the same content: they carry the unit ball to the same ball. -/
theorem distribHaarChar_eq_of_norm_eq {k : Type*} [NormedField k] [ProperSpace k] {a b : kˣ}
    (h : ‖(a : k)‖ = ‖(b : k)‖) : distribHaarChar k a = distribHaarChar k b := by
  borelize k
  have hs : ∀ c : kˣ, c • Metric.closedBall (0 : k) 1 = Metric.closedBall 0 ‖(c : k)‖ := fun c => by
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem, Units.smul_def, mem_closedBall_zero_iff,
      mem_closedBall_zero_iff, smul_eq_mul, Units.val_inv_eq_inv_val, norm_mul, norm_inv,
      inv_mul_le_one₀ (norm_pos_iff.2 c.ne_zero)]
  refine distribHaarChar_eq_of_measure_smul_eq_mul (μ := Measure.addHaar)
    (s := Metric.closedBall (0 : k) 1) (Metric.measure_closedBall_pos _ _ one_pos).ne'
    measure_closedBall_lt_top.ne ?_
  rw [distribHaarChar_mul, hs, hs, h]

end Content

section Criterion

variable {k : Type*} [NormedField k]

/-- A number whose powers are bounded has norm at most `1`. -/
theorem norm_le_one_of_norm_pow_le {a : k} {C : ℝ} (h : ∀ n : ℕ, ‖a ^ n‖ ≤ C) : ‖a‖ ≤ 1 := by
  by_contra ha
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C (not_le.1 ha)
  exact (hn.trans_le ((norm_pow a n).symm.le.trans (h n))).false

/-- The entries of the elements of a compact subset of `GL₂(k)` are bounded. -/
theorem exists_norm_entry_le {L : Set (GL (Fin 2) k)} (hL : IsCompact L) (i j : Fin 2) :
    ∃ C : ℝ, ∀ g ∈ L, ‖(g : Matrix (Fin 2) (Fin 2) k) i j‖ ≤ C := by
  have hv : Continuous fun g : GL (Fin 2) k => (g : Matrix (Fin 2) (Fin 2) k) :=
    Units.continuous_val
  obtain ⟨C, hC⟩ := (hL.image (hv.matrix_elem i j).norm).bddAbove
  exact ⟨C, fun g hg => hC ⟨g, hg, rfl⟩⟩

/-- The powers of an upper triangular matrix. -/
theorem pow_upperTriangular {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R)
    (h0 : M 1 0 = 0) (n : ℕ) :
    (M ^ n) 1 0 = 0 ∧ (M ^ n) 0 0 = M 0 0 ^ n ∧ (M ^ n) 1 1 = M 1 1 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    simp only [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, h0, h1, h2, h3, mul_zero, zero_mul,
      add_zero, zero_add, and_self]

/-- An upper triangular element of a compact subgroup of `GL₂(k)` has diagonal entries of norm at
most `1`. -/
theorem norm_diag_le_one {L : Subgroup (GL (Fin 2) k)} (hL : IsCompact (L : Set (GL (Fin 2) k)))
    {b : GL (Fin 2) k} (hb : b ∈ L) (h0 : (b : Matrix (Fin 2) (Fin 2) k) 1 0 = 0) :
    ‖(b : Matrix (Fin 2) (Fin 2) k) 0 0‖ ≤ 1 ∧ ‖(b : Matrix (Fin 2) (Fin 2) k) 1 1‖ ≤ 1 := by
  obtain ⟨C, hC⟩ := exists_norm_entry_le hL 0 0
  obtain ⟨D, hD⟩ := exists_norm_entry_le hL 1 1
  refine ⟨norm_le_one_of_norm_pow_le (C := C) fun n => ?_,
    norm_le_one_of_norm_pow_le (C := D) fun n => ?_⟩
  · rw [← (pow_upperTriangular _ h0 n).2.1, ← Units.val_pow_eq_pow_val]
    exact hC _ (L.pow_mem hb n)
  · rw [← (pow_upperTriangular _ h0 n).2.2, ← Units.val_pow_eq_pow_val]
    exact hD _ (L.pow_mem hb n)

/-- The inverse of an upper triangular matrix is upper triangular, with the inverse diagonal. -/
theorem inv_upperTriangular {b : GL (Fin 2) k} (h0 : (b : Matrix (Fin 2) (Fin 2) k) 1 0 = 0) :
    ((b⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) 1 0 = 0 ∧
      (b : Matrix (Fin 2) (Fin 2) k) 0 0 * ((b⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) 0 0 =
        1 ∧
      (b : Matrix (Fin 2) (Fin 2) k) 1 1 * ((b⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) 1 1 =
        1 := by
  have h : (b : Matrix (Fin 2) (Fin 2) k) * ((b⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) = 1 :=
    b.mul_inv
  have h10 := congrFun (congrFun h 1) 0
  have h11 := congrFun (congrFun h 1) 1
  have h00 := congrFun (congrFun h 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, h0, zero_mul, zero_add, Matrix.one_apply_eq, ne_eq,
    one_ne_zero, not_false_eq_true, Matrix.one_apply_ne] at h10 h11 h00
  have h1 := left_ne_zero_of_mul (h11.trans_ne one_ne_zero)
  have h2 := (mul_eq_zero.1 h10).resolve_left h1
  rw [h2, mul_zero, add_zero] at h00
  exact ⟨h2, h00, h11⟩

/-- A compact subgroup `K` of `GL₂(k)` is a maximal compact subgroup if every matrix is the product
of an upper triangular one and one of `K`, and `K` contains every upper triangular matrix with
diagonal entries of norm `1` that lies in a compact subgroup containing `K`. -/
theorem isMaximalCompact_of_upperTriangular {K : Subgroup (GL (Fin 2) k)}
    (hK : IsCompact (K : Set (GL (Fin 2) k)))
    (hI : ∀ g : GL (Fin 2) k, ∃ b : GL (Fin 2) k, (b : Matrix (Fin 2) (Fin 2) k) 1 0 = 0 ∧
      ∃ κ ∈ K, g = b * κ)
    (hB : ∀ L : Subgroup (GL (Fin 2) k), IsCompact (L : Set (GL (Fin 2) k)) → K ≤ L →
      ∀ b ∈ L, (b : Matrix (Fin 2) (Fin 2) k) 1 0 = 0 → ‖(b : Matrix (Fin 2) (Fin 2) k) 0 0‖ = 1 →
        ‖(b : Matrix (Fin 2) (Fin 2) k) 1 1‖ = 1 → b ∈ K) :
    K.IsMaximalCompact := by
  refine ⟨hK, fun L hL hKL => le_antisymm (fun g hg => ?_) hKL⟩
  obtain ⟨b, h0, κ, hκ, rfl⟩ := hI g
  have hb : b ∈ L := by
    have := L.mul_mem hg (L.inv_mem (hKL hκ))
    rwa [mul_inv_cancel_right] at this
  obtain ⟨h0', h1, h2⟩ := inv_upperTriangular h0
  have hle := norm_diag_le_one hL hb h0
  have hge := norm_diag_le_one hL (L.inv_mem hb) h0'
  have key : ∀ {x y : k}, x * y = 1 → ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x‖ = 1 := fun {x y} h hx hy => by
    have h' := congrArg norm h
    rw [norm_mul, norm_one] at h'
    nlinarith [norm_nonneg x, norm_nonneg y]
  exact K.mul_mem (hB L hL hKL b hb h0 (key h1 hle.1 hge.1) (key h2 hle.2 hge.2)) hκ

end Criterion

section Compact

/-- A closed group of units whose elements lie in a compact submonoid is compact. -/
theorem isCompact_of_isClosed_of_mem {M : Type*} [Monoid M] [TopologicalSpace M] [T1Space M]
    [ContinuousMul M] {S : Submonoid M} (hS : IsCompact (S : Set M)) {K : Subgroup Mˣ}
    (hK : IsClosed (K : Set Mˣ)) (h : ∀ g ∈ K, (g : M) ∈ S) : IsCompact (K : Set Mˣ) :=
  (Submonoid.units_isCompact hS).of_isClosed_subset hK fun g hg =>
    ⟨h g hg, h g⁻¹ (K.inv_mem hg)⟩

/-- The unitary `2 × 2` matrices form a compact set. -/
theorem isCompact_unitary (𝕜 : Type*) [RCLike 𝕜] :
    IsCompact (unitary (Matrix (Fin 2) (Fin 2) 𝕜) : Set (Matrix (Fin 2) (Fin 2) 𝕜)) := by
  have h : IsCompact (show Set (Matrix (Fin 2) (Fin 2) 𝕜) from
      Set.univ.pi fun _ => Set.univ.pi fun _ => Metric.closedBall (0 : 𝕜) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  exact h.of_isClosed_subset isClosed_unitary fun U hU i _ j _ => by
    simpa using entry_norm_bound_of_unitary hU i j

/-- The group `U(2)` inside `GL₂` (`O(2)` over the reals) is compact. -/
theorem isCompact_range_toUnits (𝕜 : Type*) [RCLike 𝕜] :
    IsCompact ((Unitary.toUnits : unitary (Matrix (Fin 2) (Fin 2) 𝕜) →* GL (Fin 2) 𝕜).range :
      Set (GL (Fin 2) 𝕜)) := by
  have h : ((Unitary.toUnits : unitary (Matrix (Fin 2) (Fin 2) 𝕜) →* GL (Fin 2) 𝕜).range :
      Set (GL (Fin 2) 𝕜)) = (unitary (Matrix (Fin 2) (Fin 2) 𝕜)).units := by
    ext g
    refine ⟨?_, fun hg => ⟨⟨g, hg.1⟩, Units.ext rfl⟩⟩
    rintro ⟨u, rfl⟩
    exact ⟨u.2, (u⁻¹).2⟩
  rw [h]
  exact Submonoid.units_isCompact (isCompact_unitary 𝕜)

end Compact

section Orthogonal

/-- Every invertible real matrix is the product of an upper triangular and an orthogonal one. -/
theorem exists_upperTriangular_mul_orthogonal (g : GL (Fin 2) ℝ) :
    ∃ b : GL (Fin 2) ℝ, (b : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 ∧
      ∃ κ ∈ (Unitary.toUnits : unitary (Matrix (Fin 2) (Fin 2) ℝ) →* GL (Fin 2) ℝ).range,
        g = b * κ := by
  set c := (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 with hc
  set d := (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 with hd
  have hdet : (g : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
  rw [Matrix.det_fin_two, ← hc, ← hd] at hdet
  have h : 0 < c ^ 2 + d ^ 2 := by
    rcases eq_or_ne c 0 with h0 | h0
    · have : d ≠ 0 := fun h1 => hdet (by rw [h0, h1, mul_zero, mul_zero, sub_zero])
      positivity
    · positivity
  have hr : √(c ^ 2 + d ^ 2) ≠ 0 := (Real.sqrt_pos.2 h).ne'
  have hr2 : √(c ^ 2 + d ^ 2) ^ 2 = c ^ 2 + d ^ 2 := Real.sq_sqrt h.le
  let u : unitary (Matrix (Fin 2) (Fin 2) ℝ) :=
    ⟨!![d / √(c ^ 2 + d ^ 2), -c / √(c ^ 2 + d ^ 2); c / √(c ^ 2 + d ^ 2), d / √(c ^ 2 + d ^ 2)], by
      rw [Unitary.mem_iff]
      constructor <;>
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose] <;>
          field_simp <;> (try simp only [hr2]) <;> ring⟩
  refine ⟨g * (Unitary.toUnits u)⁻¹, ?_, Unitary.toUnits u, ⟨u, rfl⟩,
    (inv_mul_cancel_right _ _).symm⟩
  have hu : (((Unitary.toUnits u)⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      (u : Matrix (Fin 2) (Fin 2) ℝ)ᴴ := rfl
  rw [Units.val_mul, hu, Matrix.mul_apply, Fin.sum_univ_two, ← hc, ← hd]
  simp [u]
  field_simp
  ring

/-- `O(2)` is a maximal compact subgroup of `GL₂(ℝ)`. -/
theorem isMaximalCompact_orthogonal :
    (Unitary.toUnits : unitary (Matrix (Fin 2) (Fin 2) ℝ) →*
      GL (Fin 2) ℝ).range.IsMaximalCompact := by
  refine isMaximalCompact_of_upperTriangular (isCompact_range_toUnits ℝ)
    exists_upperTriangular_mul_orthogonal fun L hL hKL b hb h0 h1 h2 => ?_
  set a₁ := (b : Matrix (Fin 2) (Fin 2) ℝ) 0 0 with ha₁
  set a₂ := (b : Matrix (Fin 2) (Fin 2) ℝ) 1 1 with ha₂
  set x := (b : Matrix (Fin 2) (Fin 2) ℝ) 0 1 with hx
  have e : ∀ {a : ℝ}, ‖a‖ = 1 → a * a = 1 := fun {a} h => by
    rw [← abs_mul_abs_self, ← Real.norm_eq_abs, h, one_mul]
  let d : unitary (Matrix (Fin 2) (Fin 2) ℝ) := ⟨Matrix.diagonal ![a₁, a₂], by
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
    constructor <;>
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [e h1, e h2]⟩
  have hn : b * Unitary.toUnits d = upperRightHom (x * a₂) := by
    ext i j
    have hdv : ((Unitary.toUnits d : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.diagonal ![a₁, a₂] := rfl
    rw [Units.val_mul, hdv]
    fin_cases i <;> fin_cases j <;>
      simp [upperRightHom, ← ha₁, ← ha₂, ← hx, h0, e h1, e h2]
  have hnL : upperRightHom (x * a₂) ∈ L := hn ▸ L.mul_mem hb (hKL ⟨d, rfl⟩)
  obtain ⟨C, hC⟩ := exists_norm_entry_le hL 0 1
  have hx0 : x * a₂ = 0 := by
    by_contra h
    obtain ⟨n, hn⟩ := exists_nat_gt (C / ‖x * a₂‖)
    rw [div_lt_iff₀ (norm_pos_iff.2 h)] at hn
    have h1 := hC _ (L.pow_mem hnL n)
    rw [← AddChar.map_nsmul_eq_pow, upperRightHom_apply] at h1
    simp at h1
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs] at hn
    linarith
  rw [hx0, AddChar.map_zero_eq_one, mul_eq_one_iff_eq_inv] at hn
  exact ⟨d⁻¹, by rw [map_inv, hn]⟩

end Orthogonal

end ComplementaryLemmas.GLTwoIwasawa
