/-
Tests for flags, positive tuples and positive representations.
-/
import Canon.FockGoncharov.HigherTeichmuller.Positive
import Canon.FockGoncharov.HigherTeichmuller.Flag.Sanity
import Canon.FockGoncharov.HigherTeichmuller.Hitchin.Sanity
import Canon.FockGoncharov.HigherTeichmuller.Positive.Witnesses.Bordered
import Canon.FockGoncharov.HigherTeichmuller.Positive.Witnesses.Endpoints
import Canon.FockGoncharov.HigherTeichmuller.Positive.Witnesses.LongestWord
import Canon.Lemmas.FurtherTheory.HitchinProperties
import Canon.Lemmas.GarsideBaxter.Anosov.Endpoints
import Canon.Lemmas.GarsideBaxter.Fuchsian.Cocompact
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Cell.ModelExists
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Dynamics.ArcFrame
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Fuchsian.BoundaryOrder
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Fuchsian.CyclicOrder
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Fuchsian.Endpoints
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Fuchsian.Orientation
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Fuchsian.Reflection
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Holonomy.Closed
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Holonomy.Independence
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Positivity.TupleSymmetry
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Positivity.Veronese
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Reductive.Irreducible
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Reductive.Positive
import Canon.Lemmas.Hyperbolic.FuchsianSurfaceExample
import Canon.Lemmas.FurtherNotions.HyperbolicHolonomy.LevelTwo
import Canon.Skein.Teichmuller.FockGoncharov.Configuration
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Countable.Basic

/-!
# Tests for positive representations
-/

namespace FockGoncharov.PositiveSanity

open scoped MatrixGroups LinearAlgebra.Projectivization
open Matrix

/-- Two matrices give one flag exactly when, for every `j`, the `j`-th column of the second is a
combination of the columns of index at most `j` of the first: a class is the flag of the spans of
the leading columns. -/
theorem flag_eq_iff {m : ℕ} (g h : GL (Fin m) ℝ) :
    (g : RealFlag m) = h ↔ ∀ j, ∃ c : Fin m → ℝ, (∀ i, j < i → c i = 0) ∧
      (g : Matrix (Fin m) (Fin m) ℝ) *ᵥ c = fun i => (h : Matrix (Fin m) (Fin m) ℝ) i j := by
  have hgh : ∀ j, (g : Matrix (Fin m) (Fin m) ℝ) *ᵥ
      (fun i => ((g⁻¹ * h : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) i j) =
        fun i => (h : Matrix (Fin m) (Fin m) ℝ) i j := by
    intro j
    funext i
    conv_rhs => rw [show h = g * (g⁻¹ * h) by rw [mul_inv_cancel_left], Units.val_mul]
    rfl
  rw [QuotientGroup.eq]
  refine ⟨fun hb j => ⟨_, fun i hi => hb hi, hgh j⟩, fun hc i j hji => ?_⟩
  obtain ⟨c, hc0, hcj⟩ := hc j
  have hinj := Matrix.mulVec_injective_iff_isUnit.2 g.isUnit (hcj.trans (hgh j).symm)
  exact (congrFun hinj i).symm.trans (hc0 i hji)

/-- The stabiliser of the standard flag is the upper triangular group. -/
theorem smul_plusFlag_iff {m : ℕ} (g : GL (Fin m) ℝ) :
    g • plusFlag m = plusFlag m ↔ (g : Matrix (Fin m) (Fin m) ℝ).BlockTriangular id := by
  change ((g * 1 : GL (Fin m) ℝ) : RealFlag m) = ((1 : GL (Fin m) ℝ) : RealFlag m) ↔ _
  rw [mul_one, QuotientGroup.eq, mul_one, Subgroup.inv_mem_iff]
  rfl

/-- The first and the last standard flags differ as soon as `m ≥ 2`. -/
theorem plusFlag_ne_minusFlag {m : ℕ} (hm : 2 ≤ m) : plusFlag m ≠ minusFlag m := by
  rw [plusFlag, minusFlag, Ne, QuotientGroup.eq, inv_one, one_mul]
  intro h
  have := h (i := Fin.rev ⟨0, by omega⟩) (j := ⟨0, by omega⟩) (by
    simp [Fin.lt_def, Fin.val_rev]; omega)
  simp [Matrix.one_apply] at this

/-- A line has one flag only: nothing is remembered of a basis but its spans. -/
theorem flag_one_subsingleton (F G : RealFlag 1) : F = G := by
  induction F using QuotientGroup.induction_on with
  | H g =>
    induction G using QuotientGroup.induction_on with
    | H h => exact QuotientGroup.eq.2 fun i j hij => absurd hij (by fin_cases i; fin_cases j; simp)

/-- Flags are complete: two different flags of `ℝ³` can share their line, and then they are not
in general position, so the pair is not positive. -/
theorem exists_ne_not_isPositiveTuple :
    ∃ F : RealFlag 3, F ≠ plusFlag 3 ∧ ¬ IsPositiveTuple ![plusFlag 3, F] := by
  let p : GL (Fin 3) ℝ := GeneralLinearGroup.mkOfDetNeZero !![1, 0, 0; 0, 0, 1; 0, 1, 0] (by
    simp [det_fin_three])
  refine ⟨p • plusFlag 3, fun h => ?_, ?_⟩
  · have := (smul_plusFlag_iff p).1 h (i := 2) (j := 1) (by decide)
    simp [p, GeneralLinearGroup.mkOfDetNeZero] at this
  · rintro ⟨g, u, -, hg⟩
    have hp := (smul_plusFlag_iff g).1 (by simpa using hg 0)
    have h1 : (g * p) • plusFlag 3 = minusFlag 3 := by simpa [mul_smul] using hg 1
    rw [plusFlag, minusFlag, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, eq_comm,
      QuotientGroup.eq] at h1
    have h00 := h1 (i := 2) (j := 0) (by decide)
    have h10 := h1 (i := 1) (j := 0) (by decide)
    simp [p, GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.one_apply, Fin.rev] at h00 h10
    have hdet := ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
    rw [det_of_isUpperTriangular hp, Fin.prod_univ_three] at hdet
    simp_all

/-- The opposite flag is spanned by the last basis vectors: its stabiliser is the lower triangular
group. -/
theorem smul_minusFlag_iff {m : ℕ} (g : GL (Fin m) ℝ) :
    g • minusFlag m = minusFlag m ↔
      ∀ i j : Fin m, i < j → (g : Matrix (Fin m) (Fin m) ℝ) i j = 0 := by
  unfold minusFlag
  rw [MulAction.Quotient.smul_mk, eq_comm, QuotientGroup.eq]
  change Matrix.BlockTriangular (((1 : Matrix (Fin m) (Fin m) ℝ).submatrix Fin.rev id) *
    ((g : Matrix (Fin m) (Fin m) ℝ) * (1 : Matrix (Fin m) (Fin m) ℝ).submatrix Fin.rev id)) id ↔ _
  have key : ∀ i j : Fin m, ((1 : Matrix (Fin m) (Fin m) ℝ).submatrix Fin.rev id *
      ((g : Matrix (Fin m) (Fin m) ℝ) * (1 : Matrix (Fin m) (Fin m) ℝ).submatrix Fin.rev id)) i j =
        (g : Matrix (Fin m) (Fin m) ℝ) i.rev j.rev := by
    intro i j
    rw [Matrix.mul_apply, Finset.sum_eq_single i.rev (fun k _ hk => by
      simp [Ne.symm hk]) (by simp), Matrix.mul_apply,
      Finset.sum_eq_single j.rev (fun k _ hk => by
      simp [Fin.rev_eq_iff, hk]) (by simp)]
    simp [Matrix.one_apply]
  constructor
  · intro h i j hij
    simpa [key] using h (i := i.rev) (j := j.rev) (by simpa using hij)
  · intro h i j hji
    rw [key]
    exact h _ _ (by simpa using hji)

/-- Matrices with proportional first columns give one flag of the plane. -/
theorem flag_two_eq {g h : GL (Fin 2) ℝ} (c : ℝ)
    (hc : ∀ i, (h : Matrix (Fin 2) (Fin 2) ℝ) i 0 = c * (g : Matrix (Fin 2) (Fin 2) ℝ) i 0) :
    (g : RealFlag 2) = h := by
  refine (flag_eq_iff g h).2 fun j => ?_
  fin_cases j
  · refine ⟨![c, 0], fun i hi => ?_, funext fun i => ?_⟩
    · fin_cases i <;> simp_all
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hc i, mul_comm]
  · refine ⟨((g⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
      fun i => (h : Matrix (Fin 2) (Fin 2) ℝ) i 1, fun i hi => ?_, ?_⟩
    · exact absurd hi (by fin_cases i <;> simp)
    · rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
      rfl

/-- Two by two: totally positive unitriangular means a positive corner entry. -/
theorem isTotallyPositiveUnipotent_unipotent (t : ℝ) :
    IsTotallyPositiveUnipotent (HitchinSanity.unipotent t) ↔ 0 < t := by
  constructor
  · rintro ⟨-, -, h⟩
    have := h 1 ![0] ![1] (by intro a b hab; fin_cases a; fin_cases b; simp at hab)
      (by intro a b hab; fin_cases a; fin_cases b; simp at hab)
      ⟨!![1, 1; 0, 1], by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all,
        by rw [det_fin_one]; simp⟩
    rw [det_fin_one] at this
    simpa [HitchinSanity.unipotent] using this
  · intro ht
    refine ⟨fun i => by fin_cases i <;> simp [HitchinSanity.unipotent], ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [HitchinSanity.unipotent]
    intro k r c hr hc ⟨B, hB, hd⟩
    have hk : k ≤ 2 := by simpa using Fintype.card_le_of_injective r hr.injective
    interval_cases k
    · simp
    · rw [det_fin_one] at hd ⊢
      simp only [submatrix_apply] at hd ⊢
      by_cases h10 : r 0 = 1 ∧ c 0 = 0
      · exact absurd (hB (by rw [h10.1, h10.2]; decide)) hd
      · generalize r 0 = a at *
        generalize c 0 = b at *
        fin_cases a <;> fin_cases b <;> simp_all [HitchinSanity.unipotent]
    · obtain ⟨hr0, hr1⟩ : r 0 = 0 ∧ r 1 = 1 := by
        have := hr (show (0 : Fin 2) < 1 by decide)
        constructor <;> omega
      obtain ⟨hc0, hc1⟩ : c 0 = 0 ∧ c 1 = 1 := by
        have := hc (show (0 : Fin 2) < 1 by decide)
        constructor <;> omega
      simp [det_fin_two, hr0, hr1, hc0, hc1, HitchinSanity.unipotent]

/-- The criterion for `3 × 3` unitriangular matrices: the minor `a c - b` of
`(1 a b; 0 1 c; 0 0 1)` is positive. -/
theorem isTotallyPositiveUnipotent_three {u : GL (Fin 3) ℝ} (h : IsTotallyPositiveUnipotent u) :
    0 < (u : Matrix (Fin 3) (Fin 3) ℝ) 0 1 * (u : Matrix (Fin 3) (Fin 3) ℝ) 1 2 -
      (u : Matrix (Fin 3) (Fin 3) ℝ) 0 2 := by
  have := h.2.2 2 ![0, 1] ![1, 2] (Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i; decide)
    (Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i; decide)
    ⟨!![1, 1, 0; 0, 1, 1; 0, 0, 1], by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all,
      by rw [det_fin_two]; simp⟩
  rw [det_fin_two] at this
  simpa [h.1 1] using this

/-- A non-example: the identity of the plane is unitriangular but not totally positive. -/
theorem not_isTotallyPositiveUnipotent_one :
    ¬ IsTotallyPositiveUnipotent (1 : GL (Fin 2) ℝ) := by
  rintro ⟨-, -, h⟩
  have := h 1 ![0] ![1] (Subsingleton.strictMono _) (Subsingleton.strictMono _)
    ⟨!![1, 1; 0, 1], by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all,
      by rw [det_fin_one]; simp⟩
  rw [det_fin_one] at this
  simp at this

/-- A non-example: `∞, 0, 0` is not a positive triple. -/
theorem not_isPositiveTuple_repeated :
    ¬ IsPositiveTuple ![plusFlag 2, minusFlag 2, minusFlag 2] := by
  rintro ⟨g, u, hu, hg⟩
  have h1 : g • minusFlag 2 = minusFlag 2 := by simpa using hg 1
  have h2 : g • minusFlag 2 = u 0 • minusFlag 2 := by simpa using hg 2
  have h := (smul_minusFlag_iff (u 0)).1 (h2.symm.trans h1) 0 1 (by decide)
  have hpos := (hu 0).2.2 1 ![0] ![1] (Subsingleton.strictMono _) (Subsingleton.strictMono _)
    ⟨!![1, 1; 0, 1], by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all,
      by rw [det_fin_one]; simp⟩
  rw [det_fin_one] at hpos
  simp [h] at hpos

/-- A translate of a positive tuple is positive. -/
theorem isPositiveTuple_smul {m n : ℕ} {F : Fin n → RealFlag m} (g : GL (Fin m) ℝ)
    (h : IsPositiveTuple F) : IsPositiveTuple fun k => g • F k := by
  obtain ⟨a, u, hu, ha⟩ := h
  exact ⟨a * g⁻¹, u, hu, fun k => by rw [mul_smul, inv_smul_smul, ha k]⟩

/-- A tuple whose first two flags coincide is not positive. -/
theorem not_isPositiveTuple_of_eq {m n : ℕ} (hm : 2 ≤ m) {F : Fin (n + 2) → RealFlag m}
    (h : F 0 = F 1) : ¬ IsPositiveTuple F := by
  rintro ⟨g, u, -, hg⟩
  refine plusFlag_ne_minusFlag hm ?_
  have h0 := hg 0
  have h1 := hg 1
  rw [← h] at h1
  rw [h0] at h1
  simpa using h1

/-- A real example: `∞, 0, 1` is a positive triple of the projective line. -/
theorem isPositiveTuple_triple :
    IsPositiveTuple ![plusFlag 2, minusFlag 2, HitchinSanity.unipotent 1 • minusFlag 2] :=
  ⟨1, fun _ => HitchinSanity.unipotent 1, fun _ =>
    (isTotallyPositiveUnipotent_unipotent 1).2 one_pos, fun k => by fin_cases k <;> simp⟩

/-- A non-example: `∞, 0, 2, 1` is not a positive quadruple, being out of order. -/
theorem not_isPositiveTuple_out_of_order :
    ¬ IsPositiveTuple ![plusFlag 2, minusFlag 2, HitchinSanity.unipotent 2 • minusFlag 2,
      HitchinSanity.unipotent 1 • minusFlag 2] := by
  rintro ⟨g, u, hu, hg⟩
  have hp := (smul_plusFlag_iff g).1 (by simpa using hg 0)
  have hm := (smul_minusFlag_iff g).1 (by simpa using hg 1)
  obtain ⟨a, ha⟩ : ∃ a, u 0 = HitchinSanity.unipotent a := by
    refine ⟨(u 0 : Matrix (Fin 2) (Fin 2) ℝ) 0 1, Units.ext (Matrix.ext fun i j => ?_)⟩
    fin_cases i <;> fin_cases j
    exacts [(hu 0).1 0, rfl, (hu 0).2.1 (by decide), (hu 0).1 1]
  obtain ⟨b, hb⟩ : ∃ b, u 1 = HitchinSanity.unipotent b := by
    refine ⟨(u 1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1, Units.ext (Matrix.ext fun i j => ?_)⟩
    fin_cases i <;> fin_cases j
    exacts [(hu 1).1 0, rfl, (hu 1).2.1 (by decide), (hu 1).1 1]
  have hb0 := hu 1
  rw [hb, isTotallyPositiveUnipotent_unipotent] at hb0
  have ha0 := hu 0
  rw [ha, isTotallyPositiveUnipotent_unipotent] at ha0
  have key : ∀ s t : ℝ, ∀ P : GL (Fin 2) ℝ, P = HitchinSanity.unipotent t →
      g • HitchinSanity.unipotent s • minusFlag 2 = P • minusFlag 2 →
        (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * s = t * (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 := by
    rintro s t P rfl h
    have h' : ((HitchinSanity.unipotent t)⁻¹ * g * HitchinSanity.unipotent s) • minusFlag 2 =
        minusFlag 2 := by rw [mul_smul, mul_smul, h, inv_smul_smul]
    have h01 := (smul_minusFlag_iff _).1 h' 0 1 (by decide)
    rw [Units.val_mul, Units.val_mul, show (((HitchinSanity.unipotent t)⁻¹ : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) = !![1, -t; 0, 1] from rfl] at h01
    simp [HitchinSanity.unipotent, Matrix.mul_apply, Fin.sum_univ_two, hm 0 1 (by decide),
      Matrix.vecMul, dotProduct] at h01
    rw [hp (show id (0 : Fin 2) < id 1 by decide)] at h01
    linarith
  have e1 := key 2 a _ ha (by simpa using hg 2)
  have e2 := key 1 (a + b) (u 0 * u 1) (by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ha, hb, HitchinSanity.unipotent, Matrix.mul_apply, Fin.sum_univ_two, add_comm])
    (by simpa [List.range_succ] using hg 3)
  have h11 : (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ≠ 0 := by
    intro hz
    have := ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
    simp [det_fin_two, hz, hm 0 1 (by decide)] at this
  have : a + 2 * b = 0 := by
    apply mul_right_cancel₀ h11
    linear_combination 2 * e2.symm - e1.symm
  linarith

/-- The line of `v` as a flag of the plane. -/
noncomputable def lineFlag (v : Fin 2 → ℝ) (hv : v ≠ 0) : RealFlag 2 :=
  QuotientGroup.mk (GeneralLinearGroup.mkOfDetNeZero !![v 0, -v 1; v 1, v 0] (by
    rw [det_fin_two_of]
    intro h
    refine hv (funext fun i => ?_)
    fin_cases i <;> simp <;>
      nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1)]))

/-- The identification of the projective line with the flags of the plane. -/
noncomputable def lineToFlag : ℙ ℝ (Fin 2 → ℝ) → RealFlag 2 :=
  Projectivization.lift (fun v => lineFlag v.1 v.2) fun a b t h =>
    flag_two_eq t⁻¹ fun i => by
      have ht : t ≠ 0 := fun ht => a.2 (by simp [h, ht])
      fin_cases i <;> simp [GeneralLinearGroup.mkOfDetNeZero, h, ht]

theorem lineToFlag_mk (v : Fin 2 → ℝ) (hv : v ≠ 0) :
    lineToFlag (Projectivization.mk ℝ v hv) = lineFlag v hv :=
  rfl

/-- The flags of the plane are the lines of the plane: the real flag variety of `PGL₂` is the
projective line. -/
theorem lineToFlag_bijective : Function.Bijective lineToFlag := by
  constructor
  · intro x y h
    induction x using Projectivization.ind with
    | h v hv =>
      induction y using Projectivization.ind with
      | h w hw =>
        rw [lineToFlag_mk, lineToFlag_mk, lineFlag, lineFlag, flag_eq_iff] at h
        obtain ⟨c, hc, he⟩ := h 0
        refine ((Projectivization.mk_eq_mk_iff' ℝ w v hw hv).2 ⟨c 0, funext fun i => ?_⟩).symm
        have hi := congrFun he i
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, GeneralLinearGroup.mkOfDetNeZero,
          hc 1 (by decide)] at hi
        fin_cases i <;> simp_all [mul_comm]
  · intro F
    induction F using QuotientGroup.induction_on with
    | H g =>
      have hv : (fun i => (g : Matrix (Fin 2) (Fin 2) ℝ) i 0) ≠ 0 := fun h =>
        ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
          (Matrix.det_eq_zero_of_column_eq_zero 0 fun i => congrFun h i)
      refine ⟨Projectivization.mk ℝ _ hv, ?_⟩
      rw [lineToFlag_mk, lineFlag]
      exact (flag_two_eq 1 fun i => by
        fin_cases i <;> simp [GeneralLinearGroup.mkOfDetNeZero]).symm

/-- The real flag variety of `PGL₂` is a circle: every flag of the plane is the flag of the point
at exactly one angle of `[0, π)`. -/
theorem existsUnique_lineToFlag_circlePoint (F : RealFlag 2) :
    ∃! θ : ℝ, θ ∈ Set.Ico 0 Real.pi ∧ lineToFlag (circlePoint θ) = F := by
  obtain ⟨x, rfl⟩ := lineToFlag_bijective.2 F
  suffices h : ∃! θ : ℝ, θ ∈ Set.Ico 0 Real.pi ∧ circlePoint θ = x by
    simpa only [lineToFlag_bijective.1.eq_iff] using h
  induction x using Projectivization.ind with
  | h v hv =>
    let z : ℂ := ⟨v 1, v 0⟩
    have hz : z ≠ 0 := fun h => hv (funext fun i => by
      fin_cases i
      · exact congrArg Complex.im h
      · exact congrArg Complex.re h)
    have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
    set k : ℤ := ⌊Complex.arg z / Real.pi⌋ with hk
    refine ⟨Complex.arg z - k * Real.pi, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · have := Int.floor_le (Complex.arg z / Real.pi)
      rw [← hk, le_div_iff₀ Real.pi_pos] at this
      linarith
    · have := Int.lt_floor_add_one (Complex.arg z / Real.pi)
      rw [← hk, div_lt_iff₀ Real.pi_pos] at this
      linarith
    · refine (Projectivization.mk_eq_mk_iff' ℝ _ _ _ hv).2 ⟨(-1) ^ k / ‖z‖, funext fun i => ?_⟩
      fin_cases i <;>
        simp [z, Real.sin_sub_int_mul_pi, Real.cos_sub_int_mul_pi, Complex.sin_arg,
          Complex.cos_arg hz, div_mul_eq_mul_div, mul_div_assoc]
    · rintro θ ⟨hθ, he⟩
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ hv).1 he
      have h0 : c * v 0 = Real.sin θ := congrFun hc 0
      have h1 : c * v 1 = Real.cos θ := congrFun hc 1
      have hs : Real.sin (θ - Complex.arg z) = 0 := by
        rw [Real.sin_sub, Complex.sin_arg, Complex.cos_arg hz, ← h0, ← h1]
        simp [z]
        ring
      obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hs
      have hθ' : θ = Complex.arg z + n * Real.pi := by linarith
      suffices n = -k by rw [hθ', this]; push_cast; ring
      have hl : (-n : ℝ) ≤ Complex.arg z / Real.pi := by
        rw [le_div_iff₀ Real.pi_pos]; linarith [hθ.1]
      have hu : Complex.arg z / Real.pi < -n + 1 := by
        rw [div_lt_iff₀ Real.pi_pos]; linarith [hθ.2]
      have : k = -n := Int.floor_eq_iff.2 ⟨by push_cast; exact hl, by push_cast; exact hu⟩
      omega

/-- The flag of a point of the circle, through any matrix with that first column up to scale. -/
theorem lineToFlag_circlePoint (θ c : ℝ) (g : GL (Fin 2) ℝ)
    (h0 : (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = c * Real.sin θ)
    (h1 : (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = c * Real.cos θ) :
    lineToFlag (circlePoint θ) = (g : RealFlag 2) := by
  rw [circlePoint, lineToFlag_mk]
  exact flag_two_eq c fun i => by
    fin_cases i <;> simp [GeneralLinearGroup.mkOfDetNeZero, h0, h1]

/-- Points of the line in positive order give a positive tuple of flags of the plane. -/
theorem isPositiveTuple_lineToFlag_of_isInPositiveOrder {n : ℕ}
    (x : Fin (n + 2) → ℙ ℝ (Fin 2 → ℝ)) (hx : IsInPositiveOrder x) :
    IsPositiveTuple (lineToFlag ∘ x) := by
  obtain ⟨θ, hθ, hspan, hx⟩ := hx
  set δ := -θ 0 - Real.pi / 2 with hδ
  have hrange : ∀ i : Fin (n + 2), i ≠ 0 → θ i + δ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    intro i hi
    have h1 := hθ (Fin.pos_iff_ne_zero.2 hi)
    have h2 := hspan 0 i
    constructor <;> simp only [hδ] <;> linarith
  set z : ℕ → ℝ := fun k =>
    if h : k < n + 2 then Real.tan (θ ⟨k, h⟩ + δ) - Real.tan (θ 1 + δ) else (k : ℝ) with hz
  set u : ℕ → GL (Fin 2) ℝ := fun j =>
    if j + 2 < n + 2 then HitchinSanity.unipotent (z (j + 2) - z (j + 1))
    else HitchinSanity.unipotent 1
  let R : GL (Fin 2) ℝ := GeneralLinearGroup.mkOfDetNeZero
    !![Real.cos δ - Real.tan (θ 1 + δ) * -Real.sin δ,
       Real.sin δ - Real.tan (θ 1 + δ) * Real.cos δ; -Real.sin δ, Real.cos δ] (by
      rw [det_fin_two_of]
      nlinarith [Real.sin_sq_add_cos_sq δ])
  refine ⟨R, u, fun j => ?_, fun k => ?_⟩
  · simp only [u]
    split_ifs with h
    · rw [isTotallyPositiveUnipotent_unipotent, sub_pos]
      simp only [hz, dif_pos h, dif_pos (show j + 1 < n + 2 by omega), sub_lt_sub_iff_right]
      exact Real.tan_lt_tan_of_lt_of_lt_pi_div_two (hrange _ (by simp)).1 (hrange _ (by simp)).2
        (by linarith [hθ (show (⟨j + 1, by omega⟩ : Fin (n + 2)) < ⟨j + 2, h⟩ by
          simp [Fin.lt_def])])
    · exact (isTotallyPositiveUnipotent_unipotent 1).2 one_pos
  · rw [Function.comp_apply, hx k]
    have hprod : ∀ j : ℕ, j + 1 < n + 2 →
        ((List.range j).map u).prod = HitchinSanity.unipotent (z (j + 1)) := by
      intro j
      induction j with
      | zero =>
        intro h
        refine Units.ext (Matrix.ext fun a b => ?_)
        fin_cases a <;> fin_cases b <;> simp [HitchinSanity.unipotent, hz, show (⟨1, h⟩ :
          Fin (n + 2)) = 1 from rfl]
      | succ j ih =>
        intro h
        rw [List.range_succ, List.map_append, List.prod_append, ih (by omega)]
        refine Units.ext (Matrix.ext fun a b => ?_)
        fin_cases a <;> fin_cases b <;>
          simp [u, show j < n by omega, HitchinSanity.unipotent, Matrix.mul_apply,
            Fin.sum_univ_two]
    let G : GL (Fin 2) ℝ := GeneralLinearGroup.mkOfDetNeZero
      !![Real.sin (θ k), -Real.cos (θ k); Real.cos (θ k), Real.sin (θ k)] (by
        rw [det_fin_two_of]
        nlinarith [Real.sin_sq_add_cos_sq (θ k)])
    rw [lineToFlag_circlePoint (θ k) 1 G (by simp [G, GeneralLinearGroup.mkOfDetNeZero])
      (by simp [G, GeneralLinearGroup.mkOfDetNeZero]), MulAction.Quotient.smul_mk]
    split_ifs with hk
    · obtain rfl : k = 0 := Fin.ext hk
      refine flag_two_eq (-1) fun i => ?_
      fin_cases i <;>
        simp [G, R, hδ, GeneralLinearGroup.mkOfDetNeZero, Real.sin_sub, Real.cos_sub,
          Matrix.mul_apply, Fin.sum_univ_two] <;>
        linarith [Real.sin_sq_add_cos_sq (θ 0)]
    · rw [hprod _ (by omega), minusFlag, MulAction.Quotient.smul_mk]
      have hk' : k ≠ 0 := fun h => hk (by simp [h])
      have hcos := (Real.cos_pos_of_mem_Ioo (hrange k hk')).ne'
      refine (flag_two_eq (Real.cos (θ k + δ)) fun i => ?_).symm
      have hzk : z ((k : ℕ) - 1 + 1) = Real.tan (θ k + δ) - Real.tan (θ 1 + δ) := by
        rw [show (k : ℕ) - 1 + 1 = k by omega]
        simp [hz, k.isLt]
      rw [hzk]
      have hs := Real.sin_add (θ k) δ
      have hc := Real.cos_add (θ k) δ
      fin_cases i <;>
        simp [G, R, GeneralLinearGroup.mkOfDetNeZero, HitchinSanity.unipotent, Matrix.mul_apply,
          Fin.sum_univ_two, Matrix.one_apply]
      · rw [mul_sub, mul_comm (Real.cos (θ k + δ)) (Real.tan (θ k + δ)),
          Real.tan_mul_cos hcos, hs, hc]
        ring
      · rw [hc]
        ring


/-- Cyclically ordered points of the line, in either sense, give a positive tuple of flags of the
plane. -/
theorem isPositiveTuple_lineToFlag {n : ℕ} (x : Fin (n + 2) → ℙ ℝ (Fin 2 → ℝ))
    (hx : IsCyclicallyOrdered x) : IsPositiveTuple (lineToFlag ∘ x) := by
  rcases hx with hx | hx
  · exact isPositiveTuple_lineToFlag_of_isInPositiveOrder x hx
  · simpa [Function.comp_def] using GarsideBaxter.HigherTeichmuller.IsPositiveTuple.reverse
      (isPositiveTuple_lineToFlag_of_isInPositiveOrder _ hx)
theorem sl_smul_mk (M : SL(2, ℝ)) (v : Fin 2 → ℝ) (hv : v ≠ 0)
    (hMv : (M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v ≠ 0) :
    M • Projectivization.mk ℝ v hv =
      Projectivization.mk ℝ ((M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) hMv :=
  rfl

theorem sl_mulVec_ne_zero (M : SL(2, ℝ)) {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    (M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v ≠ 0 := fun h =>
  hv (Matrix.eq_zero_of_mulVec_eq_zero (by rw [M.2]; exact one_ne_zero) h)

/-- Three points in the positive sense. -/
theorem isCyclicallyOrdered_three :
    IsCyclicallyOrdered ![circlePoint 0, circlePoint (Real.pi / 4), circlePoint (Real.pi / 2)] :=
  .inl ⟨![0, Real.pi / 4, Real.pi / 2],
    Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i <;> simp <;> linarith [Real.pi_pos],
    fun i j => by fin_cases i <;> fin_cases j <;> simp <;> linarith [Real.pi_pos],
    fun i => by fin_cases i <;> rfl⟩

/-- In positive order no point is repeated. -/
theorem ne_of_isInPositiveOrder {n : ℕ} {x : Fin n → ℙ ℝ (Fin 2 → ℝ)} (hx : IsInPositiveOrder x)
    {i j : Fin n} (hij : i < j) : x i ≠ x j := by
  intro h
  obtain ⟨θ, hθ, hspan, hx⟩ := hx
  rw [hx, hx, circlePoint, circlePoint, Projectivization.mk_eq_mk_iff'] at h
  obtain ⟨c, hc⟩ := h
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  simp at h0 h1
  have hsub : Real.sin (θ j - θ i) = 0 := by rw [Real.sin_sub, ← h0, ← h1]; ring
  have hpos := Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 (hθ hij))
    (by linarith [hspan i j] : θ j - θ i < Real.pi)
  linarith

/-- A non-example: a tuple with a repeated point is not cyclically ordered. -/
theorem not_isCyclicallyOrdered_of_eq {n : ℕ} {x : Fin n → ℙ ℝ (Fin 2 → ℝ)} {i j : Fin n}
    (hij : i < j) (h : x i = x j) : ¬ IsCyclicallyOrdered x := by
  rintro (hx | hx)
  · exact ne_of_isInPositiveOrder hx hij h
  · exact ne_of_isInPositiveOrder hx (Fin.rev_lt_rev.2 hij)
      (by simpa [Function.comp_def] using h.symm)

/-- As on p. 128, an order compatible with either orientation counts: a tuple is cyclically
ordered exactly when its reversal is. -/
theorem isCyclicallyOrdered_comp_rev {n : ℕ} (x : Fin n → ℙ ℝ (Fin 2 → ℝ)) :
    IsCyclicallyOrdered (x ∘ Fin.rev) ↔ IsCyclicallyOrdered x := by
  have h : (x ∘ Fin.rev) ∘ Fin.rev = x := funext fun i => by simp
  rw [IsCyclicallyOrdered, IsCyclicallyOrdered, h]
  exact or_comm

/-- Each orientation is met: the reversed triple is cyclically ordered, though not in positive
order. -/
theorem isCyclicallyOrdered_reversed :
    IsCyclicallyOrdered ![circlePoint (Real.pi / 2), circlePoint (Real.pi / 4), circlePoint 0] := by
  have h : ![circlePoint (Real.pi / 2), circlePoint (Real.pi / 4), circlePoint 0] =
      ![circlePoint 0, circlePoint (Real.pi / 4), circlePoint (Real.pi / 2)] ∘ Fin.rev :=
    funext fun i => by fin_cases i <;> rfl
  rw [h, isCyclicallyOrdered_comp_rev]
  exact isCyclicallyOrdered_three

/-- The boundary orientation has a sense: the reversed triple is not in positive order. -/
theorem not_isInPositiveOrder_reversed :
    ¬ IsInPositiveOrder
      ![circlePoint (Real.pi / 2), circlePoint (Real.pi / 4), circlePoint 0] := by
  rintro ⟨θ, hθ, hspan, hx⟩
  have key : ∀ i j, i < j → 0 < Real.sin (θ j - θ i) := fun i j hij =>
    Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 (hθ hij)) (by linarith [hspan i j])
  have e : ∀ i φ, ![circlePoint (Real.pi / 2), circlePoint (Real.pi / 4), circlePoint 0] i =
      circlePoint φ → ∃ c : ℝ, c ≠ 0 ∧ Real.sin (θ i) = c * Real.sin φ ∧
        Real.cos (θ i) = c * Real.cos φ := by
    intro i φ hi
    rw [hx i, circlePoint, circlePoint, Projectivization.mk_eq_mk_iff'] at hi
    obtain ⟨c, hc⟩ := hi
    refine ⟨c, ?_, by simpa using (congrFun hc 0).symm, by simpa using (congrFun hc 1).symm⟩
    rintro rfl
    have := congrArg (fun v : Fin 2 → ℝ => v 0 ^ 2 + v 1 ^ 2) hc
    simp [Real.sin_sq_add_cos_sq] at this
  obtain ⟨a, -, sa, ca⟩ := e 0 (Real.pi / 2) rfl
  obtain ⟨b, -, sb, cb⟩ := e 1 (Real.pi / 4) rfl
  obtain ⟨c, -, sc, cc⟩ := e 2 0 rfl
  have h01 := key 0 1 (by decide)
  have h12 := key 1 2 (by decide)
  have h02 := key 0 2 (by decide)
  rw [Real.sin_sub, sa, ca, sb, cb] at h01
  rw [Real.sin_sub, sb, cb, sc, cc] at h12
  rw [Real.sin_sub, sa, ca, sc, cc] at h02
  simp [Real.cos_pi_div_four, Real.sin_pi_div_four] at h01 h12 h02
  have h2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  nlinarith [mul_pos (mul_pos (neg_pos.2 h01) (neg_pos.2 h12)) (neg_pos.2 h02),
    mul_nonneg (sq_nonneg (a * b * c)) (sq_nonneg (Real.sqrt 2))]

/-- Three distinct points are always cyclically ordered. -/
theorem isCyclicallyOrdered_of_injective {x : Fin 3 → ℙ ℝ (Fin 2 → ℝ)}
    (hx : Function.Injective x) : IsCyclicallyOrdered x := by
  have e : x = ![x 0, x 1, x 2] := funext fun i => by fin_cases i <;> rfl
  rcases GarsideBaxter.HigherTeichmuller.isInPositiveOrder_three
    (hx.ne (by decide : (0 : Fin 3) ≠ 1))
      (hx.ne (by decide : (0 : Fin 3) ≠ 2)) (hx.ne (by decide : (1 : Fin 3) ≠ 2)) with h | h
  · exact .inl (by rw [e]; exact h)
  · refine .inr ?_
    convert GarsideBaxter.Anosov.isInPositiveOrder_cons_last h using 1
    funext i
    fin_cases i <;> rfl

/-- A non-example with distinct points: four points are not cyclically ordered when the chords
from the first to the second and from the third to the fourth cross, as for `0, π/2, π/4, 3π/4`. -/
theorem not_isCyclicallyOrdered_crossed :
    ¬ IsCyclicallyOrdered ![circlePoint 0, circlePoint (Real.pi / 2), circlePoint (Real.pi / 4),
      circlePoint (3 * Real.pi / 4)] := by
  open GarsideBaxter.Anosov in
  set v : Fin 4 → Fin 2 → ℝ := ![![0, 1], ![1, 0], ![1, 1], ![1, -1]] with hv
  have hline : ∀ (i : Fin 4), ∃ c : ℝ,
      ∀ (w : Fin 2 → ℝ) (hw : w ≠ 0), ![circlePoint 0, circlePoint (Real.pi / 2),
        circlePoint (Real.pi / 4), circlePoint (3 * Real.pi / 4)] i = Projectivization.mk ℝ w hw →
      ∃ a : ℝ, w = (a * c) • v i := by
    intro i
    have h34 : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 ∧
        Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
      rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub, Real.cos_pi_sub]
      simp
    refine ⟨![1, 1, Real.sqrt 2 / 2, Real.sqrt 2 / 2] i, fun w hw h => ?_⟩
    fin_cases i <;> rw [circlePoint] at * <;>
      obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).1 h.symm <;>
      refine ⟨a, ?_⟩ <;> rw [← ha] <;> funext k <;>
      fin_cases k <;> simp [v, h34.1, h34.2]
  have hbad : ∀ y : Fin 4 → Fin 4, (y = id ∨ y = Fin.rev) → ¬ IsInPositiveOrder
      (![circlePoint 0, circlePoint (Real.pi / 2), circlePoint (Real.pi / 4),
        circlePoint (3 * Real.pi / 4)] ∘ y) := by
    intro y hy h
    obtain ⟨w, hw, hdet⟩ := (isInPositiveOrder_iff _).1 h
    have hb : ∀ i, ∃ a : ℝ, w i = a • v (y i) := fun i => by
      obtain ⟨c, hc⟩ := hline (y i)
      obtain ⟨hne, he⟩ := hw i
      obtain ⟨a, ha⟩ := hc _ hne he
      exact ⟨a * c, ha⟩
    choose a ha using hb
    have h01 := hdet 0 1 (by decide)
    have h02 := hdet 0 2 (by decide)
    have h12 := hdet 1 2 (by decide)
    rcases hy with rfl | rfl
    · simp [ha, crossValue, v] at h01 h02 h12
      nlinarith [mul_pos h01 h02, mul_nonneg (sq_nonneg (a 0)) (neg_nonneg.2 h12.le)]
    · have h03 := hdet 0 3 (by decide)
      have h13 := hdet 1 3 (by decide)
      simp [ha, crossValue, v, Fin.rev] at h01 h03 h13
      nlinarith [mul_pos_of_neg_of_neg h03 h13, mul_nonneg (sq_nonneg (a 3)) (neg_nonneg.2 h01.le)]
  rintro (h | h)
  exacts [hbad id (.inl rfl) h, hbad Fin.rev (.inr rfl) h]

/-- The trivial homomorphism has no attracting fixed point. -/
theorem geodesicEndpoints_one {Γ : Type*} [Group Γ] :
    geodesicEndpoints (1 : Γ →* PSL(2, ℝ)) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun x => ?_
  rintro ⟨γ, -, M, lam, v, hv, hM, hlam, hMv, -⟩
  obtain ⟨r, hr, hz⟩ :=
    Matrix.SpecialLinearGroup.mem_center_iff.1 ((QuotientGroup.eq_one_iff M).1 hM)
  rw [← hz, Matrix.scalar_apply] at hMv
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  have := congrFun hMv i
  simp [Matrix.mulVec_diagonal] at this
  rcases this with rfl | h
  · simp [sq_eq_one_iff] at hr
    rcases hr with rfl | rfl <;> simp at hlam
  · exact hi h

/-- The attracting fixed point of a matrix with an eigenvalue above `1`. -/
theorem mem_geodesicEndpoints {Γ : Type*} [Group Γ] (ρ₀ : Γ →* PSL(2, ℝ)) (γ : Γ) (hγ : γ ≠ 1)
    (M : SL(2, ℝ)) (hM : (M : PSL(2, ℝ)) = ρ₀ γ) (lam : ℝ) (hlam : 1 < |lam|) (v : Fin 2 → ℝ)
    (hv : v ≠ 0) (hMv : (M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v = lam • v) :
    Projectivization.mk ℝ v hv ∈ geodesicEndpoints ρ₀ :=
  ⟨γ, hγ, M, lam, v, hv, hM, hlam, hMv, rfl⟩

/-- For a lift `M` with `M v = c v`, the eigenvalue satisfies `c² + 1 = tr M · c`. -/
theorem sq_add_one_eq_trace_mul (M : SL(2, ℝ)) {c : ℝ} {v : Fin 2 → ℝ} (hv : v ≠ 0)
    (h : (M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v = c • v) :
    c ^ 2 + 1 = (M : Matrix (Fin 2) (Fin 2) ℝ).trace * c := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  have hd : (M : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (M : Matrix (Fin 2) (Fin 2) ℝ) 1 1 -
      (M : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * (M : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 1 := by
    rw [← det_fin_two]
    exact M.2
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  rw [Matrix.trace_fin_two]
  apply mul_right_cancel₀ (show v i ≠ 0 from hi)
  fin_cases i
  · simp only [Fin.zero_eta]
    linear_combination ((M : Matrix (Fin 2) (Fin 2) ℝ) 1 1 - c) * h0 -
      (M : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * h1 - v 0 * hd
  · simp only [Fin.mk_one]
    linear_combination ((M : Matrix (Fin 2) (Fin 2) ℝ) 0 0 - c) * h1 -
      (M : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * h0 - v 1 * hd

/-- `G_∞` consists of the ends of the axes, the points fixed by hyperbolic deck transformations:
elements of trace of absolute value above `2`, so both ends of each axis belong to it. -/
theorem mem_geodesicEndpoints_iff_axis {Γ : Type*} [Group Γ] (ρ₀ : Γ →* PSL(2, ℝ))
    (x : ℙ ℝ (Fin 2 → ℝ)) :
    x ∈ geodesicEndpoints ρ₀ ↔ ∃ (γ : Γ) (M : SL(2, ℝ)), (M : PSL(2, ℝ)) = ρ₀ γ ∧
      2 < |(M : Matrix (Fin 2) (Fin 2) ℝ).trace| ∧ M • x = x := by
  constructor
  · rintro ⟨γ, -, M, lam, v, hv, hM, hlam, hMv, rfl⟩
    refine ⟨γ, M, hM, ?_, ?_⟩
    · have h := congrArg abs (sq_add_one_eq_trace_mul M hv hMv)
      rw [abs_mul, abs_of_pos (show (0 : ℝ) < lam ^ 2 + 1 by positivity), ← sq_abs] at h
      nlinarith [mul_self_pos.2 (sub_ne_zero.2 hlam.ne')]
    · rw [sl_smul_mk M v hv (sl_mulVec_ne_zero M hv), Projectivization.mk_eq_mk_iff']
      exact ⟨lam, hMv.symm⟩
  · rintro ⟨γ, M, hM, htr, hfix⟩
    have hγ : γ ≠ 1 := by
      rintro rfl
      rw [map_one] at hM
      obtain ⟨r, hr, hz⟩ :=
        Matrix.SpecialLinearGroup.mem_center_iff.1 ((QuotientGroup.eq_one_iff M).1 hM)
      rcases (sq_eq_one_iff (a := r)).1 (by simpa using hr) with rfl | rfl <;>
        simp [← hz] at htr
    induction x using Projectivization.ind with
    | h v hv =>
      rw [sl_smul_mk M v hv (sl_mulVec_ne_zero M hv), Projectivization.mk_eq_mk_iff'] at hfix
      obtain ⟨c, hc⟩ := hfix
      have he := sq_add_one_eq_trace_mul M hv hc.symm
      have hc0 : c ≠ 0 := by
        rintro rfl
        simp at he
      have h1 : |c| ≠ 1 := by
        intro h1
        have h := congrArg abs he
        rw [abs_mul, abs_of_pos (show (0 : ℝ) < c ^ 2 + 1 by positivity), ← sq_abs, h1] at h
        linarith
      rcases h1.lt_or_gt with hlt | hgt
      · refine ⟨γ⁻¹, inv_ne_one.2 hγ, M⁻¹, c⁻¹, v, hv, ?_, ?_, ?_, rfl⟩
        · rw [map_inv, ← hM]
          rfl
        · rw [abs_inv]
          exact (one_lt_inv₀ (abs_pos.2 hc0)).2 hlt
        · rw [eq_inv_smul_iff₀ hc0, ← Matrix.mulVec_smul, hc, Matrix.mulVec_mulVec,
            show ((M⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * (M : Matrix (Fin 2) (Fin 2) ℝ) =
              1 from congrArg Subtype.val (inv_mul_cancel M), Matrix.one_mulVec]
      · exact ⟨γ, hγ, M, c, v, hv, hM, hgt, hc.symm, rfl⟩

/-- `G_∞` is invariant under the deck transformations. -/
theorem smul_mem_geodesicEndpoints {Γ : Type*} [Group Γ] (ρ₀ : Γ →* PSL(2, ℝ)) (δ : Γ)
    (N : SL(2, ℝ)) (hN : (N : PSL(2, ℝ)) = ρ₀ δ) {x : ℙ ℝ (Fin 2 → ℝ)}
    (hx : x ∈ geodesicEndpoints ρ₀) : N • x ∈ geodesicEndpoints ρ₀ := by
  obtain ⟨γ, hγ, M, lam, v, hv, hM, hlam, hMv, rfl⟩ := hx
  rw [sl_smul_mk N v hv (sl_mulVec_ne_zero N hv)]
  refine ⟨δ * γ * δ⁻¹, fun h => hγ (conj_eq_one_iff.1 h), N * M * N⁻¹, lam, _,
    sl_mulVec_ne_zero N hv, ?_, hlam, ?_, rfl⟩
  · rw [map_mul, map_mul, map_inv, ← hN, ← hM]
    rfl
  · rw [Matrix.mulVec_mulVec, show ((N * M * N⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *
        (N : Matrix (Fin 2) (Fin 2) ℝ) = (N : Matrix (Fin 2) (Fin 2) ℝ) *
          (M : Matrix (Fin 2) (Fin 2) ℝ) from
        congrArg Subtype.val (inv_mul_cancel_right (N * M) N),
      ← Matrix.mulVec_mulVec, hMv, Matrix.mulVec_smul]

/-- Moving the first point to the end keeps a tuple in positive order. -/
theorem isInPositiveOrder_shift {n : ℕ} {x : Fin (n + 1) → ℙ ℝ (Fin 2 → ℝ)}
    (hx : IsInPositiveOrder x) : IsInPositiveOrder fun i => x (i + 1) := by
  obtain ⟨θ, hθ, hspan, hx⟩ := hx
  refine ⟨fun i => if i = Fin.last n then θ 0 + Real.pi else θ (i + 1), fun i j hij => ?_,
    fun i j => ?_, fun i => ?_⟩
  · have hi : i ≠ Fin.last n := (hij.trans_le (Fin.le_last j)).ne
    simp only [if_neg hi]
    split_ifs with hj
    · linarith [hspan 0 (i + 1)]
    · refine hθ ?_
      rw [Fin.lt_def, Fin.val_add_one, Fin.val_add_one, if_neg hi, if_neg hj]
      omega
  · dsimp only
    split_ifs with hi hj hj
    · linarith [Real.pi_pos]
    · have h : θ 0 < θ (i + 1) := hθ (by rw [Fin.lt_def, Fin.val_add_one, if_neg hj]; simp)
      linarith
    · linarith [hspan 0 (j + 1), Real.pi_pos]
    · exact hspan _ _
  · dsimp only
    split_ifs with hi
    · subst hi
      rw [Fin.last_add_one, hx, circlePoint, circlePoint, Projectivization.mk_eq_mk_iff']
      exact ⟨-1, by ext k; fin_cases k <;> simp⟩
    · exact hx _

/-- The order is cyclic: moving the first point to the end keeps a tuple cyclically ordered. -/
theorem isCyclicallyOrdered_shift {n : ℕ} {x : Fin (n + 1) → ℙ ℝ (Fin 2 → ℝ)}
    (hx : IsCyclicallyOrdered x) : IsCyclicallyOrdered fun i => x (i + 1) := by
  rcases hx with hx | hx
  · exact .inl (isInPositiveOrder_shift hx)
  · refine .inr ?_
    convert GarsideBaxter.Anosov.isInPositiveOrder_cons_last hx using 1
    funext i
    cases i using Fin.cases with
    | zero => simp [Fin.last_add_one]
    | succ j => simp [Fin.rev_succ, Fin.rev_castSucc, Fin.coeSucc_eq_succ]

/-- The repelling point of `diag (2, 1/2)` is not attracting for it. -/
theorem repelling_not_attracting (lam : ℝ) (hlam : 1 < |lam|) :
    (!![2, 0; 0, 2⁻¹] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![0, 1] ≠ lam • ![0, 1] := by
  intro h
  have := congrFun h 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this
  subst this
  norm_num at hlam

/-- For a countable group, as a surface group, `G_∞` is countable. -/
theorem geodesicEndpoints_countable {Γ : Type*} [Group Γ] [Countable Γ]
    (ρ₀ : Γ →* PSL(2, ℝ)) : (geodesicEndpoints ρ₀).Countable := by
  let fix : Γ → Set (ℙ ℝ (Fin 2 → ℝ)) := fun γ => {x | ∃ (M : SL(2, ℝ)) (lam : ℝ) (v : Fin 2 → ℝ)
    (hv : v ≠ 0), (M : PSL(2, ℝ)) = ρ₀ γ ∧ 1 < |lam| ∧
      (M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v = lam • v ∧ Projectivization.mk ℝ v hv = x}
  refine Set.Countable.mono (fun x ⟨γ, _, h⟩ => Set.mem_iUnion.2 ⟨γ, h⟩)
    (Set.countable_iUnion fun γ => Set.Subsingleton.countable ?_ : (⋃ γ, fix γ).Countable)
  rintro _ ⟨M, lam, v, hv, hM, hlam, hMv, rfl⟩ _ ⟨N, mu, w, hw, hN, hmu, hNw, rfl⟩
  obtain ⟨r, hr, hz⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1
    (QuotientGroup.eq.1 (hN.trans hM.symm))
  have hMw : (M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w = (mu * r) • w := by
    rw [show (M : Matrix (Fin 2) (Fin 2) ℝ) =
      (N : Matrix (Fin 2) (Fin 2) ℝ) * ((N⁻¹ * M : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) from
        congrArg Subtype.val (mul_inv_cancel_left N M).symm, ← Matrix.mulVec_mulVec, ← hz]
    rw [show Matrix.scalar (Fin 2) r *ᵥ w = r • w by ext i; simp [Matrix.mulVec_diagonal],
      Matrix.mulVec_smul, hNw, smul_smul, mul_comm]
  have hmur : 1 < |mu * r| := by
    rcases (sq_eq_one_iff (a := r)).1 (by simpa using hr) with rfl | rfl <;> simpa using hmu
  by_contra hne
  rw [Projectivization.mk_eq_mk_iff'] at hne
  push Not at hne
  have hli : LinearIndependent ℝ ![v, w] := by
    refine linearIndependent_fin2.2 ⟨hw, fun a ha => hne a ha.symm.symm⟩
  have hdet : (M : Matrix (Fin 2) (Fin 2) ℝ).det = lam * (mu * r) := by
    have hP : IsUnit (Matrix.of fun i j => ![v, w] j i : Matrix (Fin 2) (Fin 2) ℝ) :=
      Matrix.linearIndependent_cols_iff_isUnit.1 hli
    have hmul : (M : Matrix (Fin 2) (Fin 2) ℝ) * (Matrix.of fun i j => ![v, w] j i) =
        (Matrix.of fun i j => ![v, w] j i) * Matrix.diagonal ![lam, mu * r] := by
      ext i j
      rw [Matrix.mul_diagonal]
      fin_cases j
      · simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using congrFun hMv i
      · simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using congrFun hMw i
    have := congrArg Matrix.det hmul
    rw [det_mul, det_mul, det_diagonal, Fin.prod_univ_two, mul_comm] at this
    exact mul_left_cancel₀ ((Matrix.isUnit_iff_isUnit_det _).1 hP).ne_zero (by simpa using this)
  rw [M.2] at hdet
  have := abs_mul lam (mu * r)
  rw [← hdet, abs_one] at this
  nlinarith

/-- The flag variety `SL_(n+1)(ℝ) / B⁺` of the library mapped to the flags of `ℝ^(n+1)`. -/
noncomputable def ofFlagVariety (n : ℕ) :
    Matrix.SpecialLinearGroup.FlagVariety n ℝ → RealFlag (n + 1) :=
  Quotient.map' SpecialLinearGroup.toGL fun a b h => by
    rw [QuotientGroup.leftRel_apply] at h ⊢
    rw [← map_inv, ← map_mul]
    exact h

theorem ofFlagVariety_mk (n : ℕ) (a : SL(n + 1, ℝ)) :
    ofFlagVariety n (QuotientGroup.mk a) = (SpecialLinearGroup.toGL a : RealFlag (n + 1)) :=
  rfl

/-- The two models of the flag space are in bijection, compatibly with the actions. -/
theorem ofFlagVariety_bijective_equivariant (n : ℕ) :
    Function.Bijective (ofFlagVariety n) ∧
      ∀ (a : SL(n + 1, ℝ)) (x : Matrix.SpecialLinearGroup.FlagVariety n ℝ),
        ofFlagVariety n (a • x) = SpecialLinearGroup.toGL a • ofFlagVariety n x := by
  refine ⟨⟨fun x y h => ?_, fun y => ?_⟩, fun a x => ?_⟩
  · induction x using QuotientGroup.induction_on with
    | H a =>
      induction y using QuotientGroup.induction_on with
      | H b =>
        rw [ofFlagVariety_mk, ofFlagVariety_mk, QuotientGroup.eq, ← map_inv, ← map_mul] at h
        exact QuotientGroup.eq.2 h
  · induction y using QuotientGroup.induction_on with
    | H g =>
      have hd : (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).det ≠ 0 :=
        ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
      set d : Fin (n + 1) → ℝ :=
        Function.update 1 0 (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).det⁻¹ with hd'
      refine ⟨QuotientGroup.mk ⟨(g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) * Matrix.diagonal d, by
        rw [det_mul, det_diagonal, Fin.prod_univ_succ]
        simp [hd', hd]⟩, ?_⟩
      refine (ofFlagVariety_mk n _).trans ?_
      symm
      refine QuotientGroup.eq.2 ?_
      change (((g⁻¹ : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *
        ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) * Matrix.diagonal d)).BlockTriangular id
      rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
      exact blockTriangular_diagonal d
  · induction x using QuotientGroup.induction_on with
    | H b => rw [MulAction.Quotient.smul_mk, ofFlagVariety_mk, ofFlagVariety_mk,
        MulAction.Quotient.smul_mk, smul_eq_mul, smul_eq_mul, map_mul]

theorem ofFlagVariety_flagMinus :
    ofFlagVariety 1 (Matrix.SpecialLinearGroup.flagMinus 1 ℝ) = minusFlag 2 := by
  rw [Matrix.SpecialLinearGroup.flagMinus, ofFlagVariety_mk, minusFlag,
    show Matrix.SpecialLinearGroup.longestWord 1 = [0] by decide, List.map_singleton,
    List.prod_singleton]
  refine (flag_two_eq 1 fun i => ?_).symm
  show (Matrix.transvection (1 : Fin 2) 0 (1 : ℝ) * Matrix.transvection 0 1 (-1) *
    Matrix.transvection 1 0 1 : Matrix (Fin 2) (Fin 2) ℝ) i 0 = 1 * (1 : Matrix (Fin 2) (Fin 2) ℝ) i.rev 0
  fin_cases i <;>
    simp [Matrix.transvection, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply,
      Matrix.one_apply]

/-- For the plane, a positive configuration of the library's flag variety gives a positive
tuple. -/
theorem isPositiveTuple_of_isPositiveConfiguration {k : ℕ}
    (x : Fin k → Matrix.SpecialLinearGroup.FlagVariety 1 ℝ)
    (h : Matrix.SpecialLinearGroup.IsPositiveConfiguration 1
      (MulAction.configurationSpace.mk x)) :
    IsPositiveTuple (ofFlagVariety 1 ∘ x) := by
  obtain ⟨u, hu, he⟩ := h
  obtain ⟨a, ha⟩ := Quotient.exact he
  have hequiv := (ofFlagVariety_bijective_equivariant 1).2
  refine ⟨SpecialLinearGroup.toGL a, fun j => SpecialLinearGroup.toGL (u j),
    fun j => hu j, fun i => ?_⟩
  have hxi : a • x i = Matrix.SpecialLinearGroup.positiveFlagTuple 1 u i := congrFun ha i
  rw [Function.comp_apply, ← hequiv, hxi, Matrix.SpecialLinearGroup.positiveFlagTuple]
  split_ifs with hi
  · rw [Matrix.SpecialLinearGroup.flagPlus, ofFlagVariety_mk, map_one]
    rfl
  · rw [hequiv, ofFlagVariety_flagMinus, map_list_prod, List.map_map]
    rfl

/-- The order of the flags matters only through the cyclic order: a cyclic shift and the reversal
of a positive tuple are positive. -/
theorem isPositiveTuple_shift_reverse {m n : ℕ} {F : Fin n → RealFlag m} (h : IsPositiveTuple F) :
    IsPositiveTuple (F ∘ finRotate n) ∧ IsPositiveTuple (F ∘ Fin.rev) :=
  ⟨GarsideBaxter.HigherTeichmuller.IsPositiveTuple.rotate h,
    GarsideBaxter.HigherTeichmuller.IsPositiveTuple.reverse h⟩

/-- A subconfiguration of a positive configuration is positive. -/
theorem isPositiveTuple_subtuple {m n l : ℕ} {F : Fin n → RealFlag m} (h : IsPositiveTuple F)
    {f : Fin l → Fin n} (hf : StrictMono f) : IsPositiveTuple (F ∘ f) :=
  GarsideBaxter.HigherTeichmuller.IsPositiveTuple.comp_strictMono h hf

/-- An entry above the diagonal of a totally positive unitriangular matrix is positive. -/
theorem entry_pos_of_isTotallyPositiveUnipotent {m : ℕ} {u : GL (Fin m) ℝ}
    (h : IsTotallyPositiveUnipotent u) {i j : Fin m} (hij : i ≤ j) :
    0 < (u : Matrix (Fin m) (Fin m) ℝ) i j := by
  have := h.2.2 1 ![i] ![j] (Subsingleton.strictMono _) (Subsingleton.strictMono _)
    ⟨Matrix.of fun a b => if a ≤ b then 1 else 0, fun a b hba => if_neg (not_le.2 hba),
      by rw [det_fin_one]; simp [hij]⟩
  rw [det_fin_one] at this
  simpa using this

/-- The criterion of the source for `3 × 3` matrices: `(1 a b; 0 1 c; 0 0 1)` is totally positive
exactly when `a`, `b`, `c` and `a c - b` are positive. -/
theorem isTotallyPositiveUnipotent_three_iff (u : GL (Fin 3) ℝ) (a b c : ℝ)
    (hu : (u : Matrix (Fin 3) (Fin 3) ℝ) = !![1, a, b; 0, 1, c; 0, 0, 1]) :
    IsTotallyPositiveUnipotent u ↔ 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < a * c - b := by
  refine ⟨fun h => ⟨?_, ?_, ?_, ?_⟩, fun ⟨ha, hb, hc, hd⟩ =>
    ⟨fun i => by rw [hu]; fin_cases i <;> simp, fun i j hij => ?_, fun k r s hr hs hB => ?_⟩⟩
  · simpa [hu] using entry_pos_of_isTotallyPositiveUnipotent h (show (0 : Fin 3) ≤ 1 by decide)
  · simpa [hu] using entry_pos_of_isTotallyPositiveUnipotent h (show (0 : Fin 3) ≤ 2 by decide)
  · simpa [hu] using entry_pos_of_isTotallyPositiveUnipotent h (show (1 : Fin 3) ≤ 2 by decide)
  · simpa [hu] using isTotallyPositiveUnipotent_three h
  · rw [hu]
    revert hij
    fin_cases i <;> fin_cases j <;> simp
  have hk : k ≤ 3 := by simpa using Fintype.card_le_of_injective r hr.injective
  obtain ⟨B, hBu, hdet⟩ := hB
  have b10 : B 1 0 = 0 := hBu (by decide)
  have b20 : B 2 0 = 0 := hBu (by decide)
  have b21 : B 2 1 = 0 := hBu (by decide)
  rw [hu]
  interval_cases k
  · simp [det_isEmpty]
  · rw [det_fin_one, submatrix_apply] at hdet ⊢
    generalize r 0 = i at hdet ⊢
    generalize s 0 = j at hdet ⊢
    fin_cases i <;> fin_cases j <;> simp_all
  · have hr' : r 0 < r 1 := hr (by decide)
    have hs' : s 0 < s 1 := hs (by decide)
    rw [det_fin_two] at hdet ⊢
    simp only [submatrix_apply] at hdet ⊢
    generalize r 0 = i, r 1 = i', s 0 = j, s 1 = j' at hdet hr' hs' ⊢
    fin_cases i <;> fin_cases i' <;> fin_cases j <;> fin_cases j' <;> simp_all
  · have key : ∀ f : Fin 3 → Fin 3, StrictMono f → f = id := fun f hf => by
      have h01 := hf (show (0 : Fin 3) < 1 by decide)
      have h12 := hf (show (1 : Fin 3) < 2 by decide)
      funext i
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, id] <;> omega
    rw [key r hr, key s hs]
    simp [det_fin_three]

/-- Lemma 9.1 for `m = 3`: the triple ratio of `E⁺, E⁻, u E⁻` with `u = (1 a b; 0 1 c; 0 0 1)` is
`b / (a c - b)`. -/
theorem vertexCoordinate_standardTriple (u : GL (Fin 3) ℝ) (a b c : ℝ)
    (hu : (u : Matrix (Fin 3) (Fin 3) ℝ) = !![1, a, b; 0, 1, c; 0, 0, 1]) :
    vertexCoordinate ![plusFlag 3, minusFlag 3, u • minusFlag 3] ![1, 1, 1] =
      b / (a * c - b) := by
  obtain ⟨r, hr, hmr⟩ : ∃ r : GL (Fin 3) ℝ,
      (r : Matrix (Fin 3) (Fin 3) ℝ) = (1 : Matrix (Fin 3) (Fin 3) ℝ).submatrix Fin.rev id ∧
        minusFlag 3 = (r : RealFlag 3) := ⟨_, rfl, rfl⟩
  have hF : ![plusFlag 3, minusFlag 3, u • minusFlag 3] =
      fun i => ((![1, r, u * r] i : GL (Fin 3) ℝ) : Flag ℝ 3) := by
    funext i
    rw [hmr]
    fin_cases i <;> rfl
  have hr' : (r : Matrix (Fin 3) (Fin 3) ℝ) = !![0, 0, 1; 0, 1, 0; 1, 0, 0] := by
    rw [hr]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply, Fin.rev]
  have hur : ((u * r : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
      !![b, a, 1; c, 1, 0; 1, 0, 0] := by
    rw [Units.val_mul, hu, hr']
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  rw [hF, FlagSanity.vertexCoordinate_tripleRatio]
  simp [FlagSanity.det3, FlagSanity.vec, Matrix.det_fin_three, hur, hr', -Units.val_mul]
  ring_nf

/-- Lemma 9.1: the triple ratio of a positive triple of flags of `ℝ³` is positive. -/
theorem vertexCoordinate_pos_of_isPositiveTuple {F : Fin 3 → RealFlag 3} (h : IsPositiveTuple F) :
    0 < vertexCoordinate F ![1, 1, 1] := by
  obtain ⟨g, u, hu, hg⟩ := h
  have hG : (fun i => ProjGenLinGroup.mk g • F i) =
      ![plusFlag 3, minusFlag 3, u 0 • minusFlag 3] := by
    funext i
    show g • F i = _
    have := hg i
    fin_cases i <;> simpa using this
  have hinv : vertexCoordinate F ![1, 1, 1] =
      vertexCoordinate ![plusFlag 3, minusFlag 3, u 0 • minusFlag 3] ![1, 1, 1] := by
    choose f hf using fun i => QuotientGroup.mk_surjective (F i)
    rw [← hG, ← funext hf]
    exact (FlagSanity.vertexCoordinate_smul g f _).symm
  obtain ⟨a, b, c, he⟩ : ∃ a b c, (u 0 : Matrix (Fin 3) (Fin 3) ℝ) =
      !![1, a, b; 0, 1, c; 0, 0, 1] := by
    refine ⟨(u 0 : Matrix (Fin 3) (Fin 3) ℝ) 0 1, (u 0 : Matrix (Fin 3) (Fin 3) ℝ) 0 2,
      (u 0 : Matrix (Fin 3) (Fin 3) ℝ) 1 2, Matrix.ext fun i j => ?_⟩
    fin_cases i <;> fin_cases j
    exacts [(hu 0).1 0, rfl, rfl, (hu 0).2.1 (by decide), (hu 0).1 1, rfl,
      (hu 0).2.1 (by decide), (hu 0).2.1 (by decide), (hu 0).1 2]
  have hb := entry_pos_of_isTotallyPositiveUnipotent (hu 0) (show (0 : Fin 3) ≤ 2 by decide)
  have hd := isTotallyPositiveUnipotent_three (hu 0)
  rw [hinv, vertexCoordinate_standardTriple _ a b c he]
  simp [he] at hb hd
  exact div_pos hb (by linarith)

/-- A positive triple in rank three, the source's picture of a curve osculated by flags: the flags
of `∞, 0, 1` on the conic, with the totally positive matrix `(1 1 1; 0 1 2; 0 0 1)`. -/
theorem isPositiveTuple_conic (u : GL (Fin 3) ℝ)
    (hu : (u : Matrix (Fin 3) (Fin 3) ℝ) = !![1, 1, 1; 0, 1, 2; 0, 0, 1]) :
    IsPositiveTuple ![plusFlag 3, minusFlag 3, u • minusFlag 3] := by
  have he : u = principalHom 3 (GarsideBaxter.HigherTeichmuller.shear 1) :=
    Units.ext (hu.trans (PrincipalHomSanity.principalHom_three_unipotent _ rfl).symm)
  refine ⟨1, fun _ => u, fun _ => he ▸
    GarsideBaxter.HigherTeichmuller.isTotallyPositiveUnipotent_principalHom_shear one_pos,
    fun k => ?_⟩
  fin_cases k <;> simp

/-- A non-example in rank three with positive entries: for `(1 1 3; 0 1 1; 0 0 1)` the minor
`a c - b` is negative and so is the triple ratio. -/
theorem not_isPositiveTuple_rank_three (u : GL (Fin 3) ℝ)
    (hu : (u : Matrix (Fin 3) (Fin 3) ℝ) = !![1, 1, 3; 0, 1, 1; 0, 0, 1]) :
    ¬ IsPositiveTuple ![plusFlag 3, minusFlag 3, u • minusFlag 3] := by
  intro h
  have := vertexCoordinate_pos_of_isPositiveTuple h
  rw [vertexCoordinate_standardTriple u 1 3 1 hu] at this
  norm_num at this

/-- The positive part of the torus is all that is left free: two normalisations of one positive
triple differ by a diagonal matrix with entries of one sign, by conjugation with which they are
related. -/
theorem isPositiveTuple_unique {m : ℕ} {F : Fin 3 → RealFlag m} {g g' u u' : GL (Fin m) ℝ}
    (hu : IsTotallyPositiveUnipotent u) (hu' : IsTotallyPositiveUnipotent u')
    (h : g • F 0 = plusFlag m ∧ g • F 1 = minusFlag m ∧ g • F 2 = u • minusFlag m)
    (h' : g' • F 0 = plusFlag m ∧ g' • F 1 = minusFlag m ∧ g' • F 2 = u' • minusFlag m) :
    (g' * g⁻¹ : GL (Fin m) ℝ).val.IsDiag ∧
      (∀ i j, 0 < (g' * g⁻¹ : GL (Fin m) ℝ).val i i * (g' * g⁻¹ : GL (Fin m) ℝ).val j j) ∧
      u' = g' * g⁻¹ * u * (g' * g⁻¹)⁻¹ := by
  obtain ⟨k, rfl⟩ : ∃ k, g' = k * g := ⟨g' * g⁻¹, (inv_mul_cancel_right _ _).symm⟩
  simp only [mul_inv_cancel_right, mul_smul, h.1, h.2.1, h.2.2] at h' ⊢
  have hup := (smul_plusFlag_iff k).1 h'.1
  have hlo := (smul_minusFlag_iff k).1 h'.2.1
  have hdiag : k.val.IsDiag := fun i j hij => by
    rcases lt_or_gt_of_ne hij with hl | hl
    · exact hlo i j hl
    · exact hup hl
  set v := k * u * k⁻¹ with hv
  have hkm : k⁻¹ • minusFlag m = minusFlag m := inv_smul_eq_iff.2 h'.2.1.symm
  have hfix : (u'⁻¹ * v) • minusFlag m = minusFlag m := by
    rw [mul_smul, hv, mul_smul, mul_smul, hkm, h'.2.2, inv_smul_smul]
  have hentry : ∀ i j, v.val i j = k.val i i * u.val i j * (k⁻¹).val j j := fun i j => by
    have hki : (k⁻¹).val.IsDiag := by
      intro a b hab
      rw [Matrix.coe_units_inv, ← hdiag.diagonal_diag, Matrix.inv_diagonal]
      exact Matrix.diagonal_apply_ne _ hab
    rw [hv, Units.val_mul, Units.val_mul, ← hki.diagonal_diag, Matrix.mul_diagonal,
      ← hdiag.diagonal_diag, Matrix.diagonal_mul]
    simp
  have hkk : ∀ i, k.val i i * (k⁻¹).val i i = 1 := fun i => by
    have := congrFun (congrFun k.mul_inv i) i
    rwa [Matrix.mul_apply, Finset.sum_eq_single i (fun a _ ha => by rw [hdiag ha.symm, zero_mul])
      (by simp), Matrix.one_apply_eq] at this
  have hv1 : ∀ i, v.val i i = 1 := fun i => by rw [hentry, hu.1, mul_one, hkk]
  have hv2 : v.val.BlockTriangular id := fun i j hji => by
    rw [hentry, hu.2.1 hji, mul_zero, zero_mul]
  have hinvup : (u'⁻¹).val.BlockTriangular id := by
    rw [Matrix.coe_units_inv]
    have := u'.invertible
    exact blockTriangular_inv_of_blockTriangular hu'.2.1
  have hw : (u'⁻¹ * v : GL (Fin m) ℝ).val.IsDiag := fun i j hij => by
    rcases lt_or_gt_of_ne hij with hl | hl
    · exact (smul_minusFlag_iff _).1 hfix i j hl
    · rw [Units.val_mul]; exact (hinvup.mul hv2) hl
  have hv' : v = u' := by
    have hone : (u'⁻¹ * v : GL (Fin m) ℝ) = 1 := by
      refine Units.ext (Matrix.ext fun i j => ?_)
      by_cases hij : i = j
      · subst hij
        have hm0 : u'.val * (u'⁻¹ * v : GL (Fin m) ℝ).val = v.val := by
          rw [← Units.val_mul, mul_inv_cancel_left]
        have hm := congrFun (congrFun hm0 i) i
        rw [Matrix.mul_apply, Finset.sum_eq_single i
          (fun a _ ha => by rw [hw ha, mul_zero]) (by simp), hu'.1, one_mul, hv1] at hm
        simpa using hm
      · simpa [hij] using hw hij
    rw [← mul_inv_cancel_left u' v, hone, mul_one]
  refine ⟨hdiag, fun i j => ?_, hv'.symm⟩
  have key : ∀ a b : Fin m, a ≤ b → 0 < k.val a a * k.val b b := fun a b hab => by
    have hpos := entry_pos_of_isTotallyPositiveUnipotent hu' hab
    rw [← hv', hentry] at hpos
    have hp := entry_pos_of_isTotallyPositiveUnipotent hu hab
    have : 0 < k.val a a * (k⁻¹).val b b := by nlinarith
    have hb : k.val b b ≠ 0 := fun h0 => by simpa [h0] using hkk b
    nlinarith [hkk b, mul_pos this (mul_self_pos.2 hb)]
  rcases le_total i j with hij | hij
  · exact key i j hij
  · rw [mul_comm]; exact key j i hij

/-- The matrices of a positive tuple of any length are defined up to the positive part of the
torus: two normalisations differ by a diagonal matrix with entries of one sign, conjugation with
which carries every `u i` to `u' i`. -/
theorem isPositiveTuple_unique_all {m n : ℕ} {F : Fin (n + 3) → RealFlag m} {g g' : GL (Fin m) ℝ}
    {u u' : ℕ → GL (Fin m) ℝ} (hu : ∀ i, IsTotallyPositiveUnipotent (u i))
    (hu' : ∀ i, IsTotallyPositiveUnipotent (u' i))
    (h : ∀ k : Fin (n + 3), g • F k =
      if (k : ℕ) = 0 then plusFlag m else ((List.range (k - 1)).map u).prod • minusFlag m)
    (h' : ∀ k : Fin (n + 3), g' • F k =
      if (k : ℕ) = 0 then plusFlag m else ((List.range (k - 1)).map u').prod • minusFlag m) :
    (g' * g⁻¹ : GL (Fin m) ℝ).val.IsDiag ∧
      (∀ i j, 0 < (g' * g⁻¹ : GL (Fin m) ℝ).val i i * (g' * g⁻¹ : GL (Fin m) ℝ).val j j) ∧
      ∀ i ≤ n, u' i = g' * g⁻¹ * u i * (g' * g⁻¹)⁻¹ := by
  set D := g' * g⁻¹ with hD
  have hDF : ∀ k, D • g • F k = g' • F k := fun k => by rw [hD, mul_smul, inv_smul_smul]
  have h0 : D • plusFlag m = plusFlag m := by simpa [h, h'] using hDF 0
  have h1 : D • minusFlag m = minusFlag m := by simpa [h, h'] using hDF 1
  let z : Fin 3 → Fin (n + 3) := ![0, 1, ⟨2, by omega⟩]
  obtain ⟨hdiag, hsign, -⟩ := isPositiveTuple_unique (F := F ∘ z) (hu 0) (hu' 0)
    (g := g) (g' := g') ⟨by simpa [z] using h 0, by simpa [z] using h 1,
      by simpa [z] using h ⟨2, by omega⟩⟩
    ⟨by simpa [z] using h' 0, by simpa [z] using h' 1, by simpa [z] using h' ⟨2, by omega⟩⟩
  refine ⟨hdiag, hsign, fun i hi => ?_⟩
  have key : ∀ j ≤ n + 1, ((List.range j).map u').prod = D * ((List.range j).map u).prod * D⁻¹ ∧
      ∀ i < j, u' i = D * u i * D⁻¹ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      obtain ⟨hp, hlt⟩ := ih (by omega)
      have hk := hDF ⟨j + 2, by omega⟩
      rw [h, h'] at hk
      simp only [Nat.add_one_sub_one, List.range_succ, List.map_append, List.map_cons,
        List.map_nil, List.prod_append, List.prod_cons, List.prod_nil, mul_one,
        Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, if_false] at hk
      rw [hp, ← mul_smul, ← mul_assoc] at hk
      simp only [mul_smul] at hk
      have hj' : u' j • minusFlag m = D • u j • minusFlag m := by
        have hk' := congrArg (fun x => D • ((List.range j).map u).prod⁻¹ • D⁻¹ • x) hk
        simp only [inv_smul_smul, smul_inv_smul] at hk'
        exact hk'.symm
      have hc := (isPositiveTuple_unique (F := ![plusFlag m, minusFlag m, u j • minusFlag m])
        (g := 1) (g' := D) (hu j) (hu' j) ⟨by simp, by simp, by simp⟩
        ⟨by simpa using h0, by simpa using h1, by simpa using hj'.symm⟩).2.2
      rw [inv_one, mul_one] at hc
      refine ⟨?_, fun i hi => ?_⟩
      · simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.prod_append,
          List.prod_cons, List.prod_nil, mul_one, hp, hc]
        group
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        exacts [hlt i hi, hc]
  exact (key (n + 1) le_rfl).2 i (by omega)

/-- The converse for `PGL₂`: a tuple of points of the line whose flags form a positive tuple is
cyclically ordered. -/
theorem isCyclicallyOrdered_of_isPositiveTuple {n : ℕ} (x : Fin (n + 2) → ℙ ℝ (Fin 2 → ℝ))
    (h : IsPositiveTuple (lineToFlag ∘ x)) :
    IsCyclicallyOrdered x := by
  unfold IsCyclicallyOrdered
  open GarsideBaxter.Anosov in
  obtain ⟨g, u, hu, hg⟩ := h
  set t : ℕ → ℝ := fun j => ∑ i ∈ Finset.range j, (u i).val 0 1 with ht
  have hprod : ∀ j, (((List.range j).map u).prod).val = !![1, t j; 0, 1] := fun j => by
    induction j with
    | zero => simp [ht, Matrix.one_fin_two]
    | succ j ih =>
      have hu1 : (u j).val 1 0 = 0 := (hu j).2.1 (by decide)
      rw [List.prod_range_succ, Units.val_mul, ih]
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hu1, (hu j).1, ht, Finset.sum_range_succ,
          add_comm]
  have hmono : StrictMono t := strictMono_nat_of_lt_succ fun j => by
    simp only [ht, Finset.sum_range_succ]
    linarith [entry_pos_of_isTotallyPositiveUnipotent (hu j) (show (0 : Fin 2) ≤ 1 by decide)]
  let w : Fin (n + 2) → Fin 2 → ℝ := Fin.cons ![-1, 0] fun j => ![t j, 1]
  have hw : ∀ i, w i ≠ 0 := fun i h0 => by
    cases i using Fin.cases <;> simp [w] at h0
  have hsmul : ∀ y, lineToFlag (g • y) = g • lineToFlag y := fun y => by
    induction y using Projectivization.ind with
    | h v hv =>
      have hgv : g.val *ᵥ v ≠ 0 := fun h0 => hv (Matrix.eq_zero_of_mulVec_eq_zero g.det_ne_zero h0)
      show lineToFlag (Projectivization.mk ℝ (g.val *ᵥ v) hgv) = g • lineToFlag _
      rw [lineToFlag_mk, lineToFlag_mk, lineFlag, lineFlag, MulAction.Quotient.smul_mk]
      refine flag_two_eq 1 fun i => ?_
      fin_cases i <;>
        simp [GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mulVec,
          dotProduct]
  have hgx : ∀ i, g • x i = Projectivization.mk ℝ (w i) (hw i) := fun i => by
    refine lineToFlag_bijective.1 ((hsmul _).trans ((hg i).trans ?_))
    rw [lineToFlag_mk, lineFlag]
    cases i using Fin.cases with
    | zero =>
      refine flag_two_eq (-1) fun a => ?_
      fin_cases a <;> simp [w, GeneralLinearGroup.mkOfDetNeZero]
    | succ k =>
      rw [if_neg (by simp), minusFlag, MulAction.Quotient.smul_mk]
      refine flag_two_eq 1 fun a => ?_
      fin_cases a <;>
        simp [w, hprod, GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.one_apply, Fin.rev]
  have hord : IsInPositiveOrder fun i => g • x i := by
    refine (isInPositiveOrder_iff _).2 ⟨w, fun i => ⟨hw i, hgx i⟩, fun i j hij => ?_⟩
    cases j using Fin.cases with
    | zero => exact absurd hij (Fin.not_lt_zero _)
    | succ k =>
      cases i using Fin.cases with
      | zero => simp [w, crossValue]
      | succ l =>
        have := hmono (Fin.lt_def.1 (Fin.succ_lt_succ_iff.1 hij))
        simp only [w, crossValue, Fin.cons_succ, Matrix.cons_val_zero, Matrix.cons_val_one,
          mul_one, one_mul]
        linarith
  rcases (g⁻¹).det_ne_zero.lt_or_gt with hd | hd
  · right
    have := GarsideBaxter.HigherTeichmuller.isInPositiveOrder_comp_rev_of_det_neg hord hd
    simp only [inv_smul_smul] at this
    exact this
  · left
    obtain ⟨w', hw', hdet⟩ := (isInPositiveOrder_iff _).1 hord
    refine (isInPositiveOrder_iff _).2
      ⟨fun i => (g⁻¹).val *ᵥ w' i, fun i => ?_, fun i j hij => ?_⟩
    · obtain ⟨hne, he⟩ := hw' i
      refine ⟨fun h0 => hne (Matrix.eq_zero_of_mulVec_eq_zero (g⁻¹).det_ne_zero h0), ?_⟩
      conv_lhs => rw [← inv_smul_smul g (x i), he]
      rfl
    · rw [crossValue_mulVec]
      exact mul_neg_of_pos_of_neg hd (hdet i j hij)

/-- The cyclic hyperbolic group has the two ends `∞` and `0` of its axis as `G_∞`, so its
geodesic is the only lift of a closed one. -/
theorem geodesicEndpoints_hyperbolicCyclic :
    geodesicEndpoints HitchinSanity.hyperbolicCyclic =
      {circlePoint (Real.pi / 2), circlePoint 0} := by
  set a : ℝˣ := Units.mk0 2 two_ne_zero with ha
  have hval : ∀ k : ℤ, (HitchinSanity.diagInv (a ^ k) : PSL(2, ℝ)) =
      HitchinSanity.hyperbolicCyclic (Multiplicative.ofAdd k) := fun k => by
    simp [HitchinSanity.hyperbolicCyclic, HitchinSanity.diagInvHom_apply, ha]
  have hpos : (1 : Multiplicative ℤ) ≠ Multiplicative.ofAdd 1 := by decide
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨γ, -, M, lam, v, hv, hM, hlam, hMv, rfl⟩
    obtain ⟨k, hM⟩ : ∃ k : ℤ, (M : PSL(2, ℝ)) = (HitchinSanity.diagInv (a ^ k) : PSL(2, ℝ)) :=
      ⟨γ.toAdd, hM.trans (hval γ.toAdd).symm⟩
    obtain ⟨r, hr, hz⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 (QuotientGroup.eq.1 hM.symm)
    have hM' : M.1 = (HitchinSanity.diagInv (a ^ k)).1 * Matrix.scalar (Fin 2) r := by
      rw [hz, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel_left]
    by_cases h1 : v 1 = 0
    · left
      refine (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨v 0, funext fun i => ?_⟩
      fin_cases i <;> simp [h1]
    by_cases h0 : v 0 = 0
    · right
      refine (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨v 1, funext fun i => ?_⟩
      fin_cases i <;> simp [h0]
    exfalso
    rw [hM'] at hMv
    have e0 := congrFun hMv 0
    have e1 := congrFun hMv 1
    simp [HitchinSanity.diagInv, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply,
      h0, h1] at e0 e1
    have hp : ((a : ℝ) ^ k) ≠ 0 := zpow_ne_zero _ a.ne_zero
    have hl : lam * lam = r * r := by
      calc lam * lam = ((a : ℝ) ^ k * r) * (((a : ℝ) ^ k)⁻¹ * r) := by rw [e0, e1]
        _ = r * r := by field_simp
    have hr1 : r * r = 1 := by simpa [sq] using hr
    nlinarith [abs_mul_abs_self lam]
  · rintro (rfl | rfl)
    · refine mem_geodesicEndpoints _ _ hpos.symm (HitchinSanity.diagInv (a ^ (1 : ℤ))) (hval 1) 2
        (by norm_num) _ _ (funext fun i => ?_)
      fin_cases i <;>
        simp [ha, HitchinSanity.diagInv, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · refine mem_geodesicEndpoints _ (Multiplicative.ofAdd (-1)) (by decide)
        (HitchinSanity.diagInv (a ^ (-1 : ℤ))) (hval _) 2 (by norm_num) _ _ (funext fun i => ?_)
      fin_cases i <;>
        simp [ha, HitchinSanity.diagInv, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Both ends of each axis belong to `G_∞`: every point has a different one fixed by the same
deck transformation, attracting for its inverse. -/
theorem exists_opposite_endpoint {Γ : Type*} [Group Γ] (ρ₀ : Γ →* PSL(2, ℝ))
    {x : ℙ ℝ (Fin 2 → ℝ)} (hx : x ∈ geodesicEndpoints ρ₀) :
    ∃ y ∈ geodesicEndpoints ρ₀, y ≠ x ∧ ∃ (γ : Γ) (M : SL(2, ℝ)),
      γ ≠ 1 ∧ (M : PSL(2, ℝ)) = ρ₀ γ ∧ M • x = x ∧ M • y = y := by
  open GarsideBaxter.HigherTeichmuller in
  obtain ⟨γ, hγ, hA⟩ := mem_geodesicEndpoints_iff.1 hx
  obtain ⟨M, hM⟩ := QuotientGroup.mk_surjective (ρ₀ γ)
  obtain ⟨P, l, hl, rfl, hD⟩ := hA.exists_frame hM
  have hB := isAttracting_frameZero hl hM hD
  refine ⟨_, mem_geodesicEndpoints_iff.2 ⟨γ⁻¹, inv_ne_one.2 hγ, hB⟩,
    (hA.ne hB).symm, γ, M, hγ, hM, hA.smul_eq hM, ?_⟩
  have h := hB.smul_eq (N := M⁻¹) (by rw [map_inv, ← hM]; rfl)
  exact (inv_smul_eq_iff.1 h).symm

/-- For a cocompact holonomy, as that of a closed surface, `G_∞` is dense: an endpoint has its
affine coordinate in every interval. -/
theorem geodesicEndpoints_dense {Γ : Type*} [Group Γ] (ρ₀ : Γ →* PSL(2, ℝ)) {C : Set SL(2, ℝ)}
    (hC : IsCompact C)
    (hcov : ∀ e : SL(2, ℝ), ∃ (γ : Γ) (M : SL(2, ℝ)), (M : PSL(2, ℝ)) = ρ₀ γ ∧ M⁻¹ * e ∈ C)
    {lo hi : ℝ} (h : lo < hi) :
    ∃ (v : Fin 2 → ℝ) (hv : v ≠ 0), Projectivization.mk ℝ v hv ∈ geodesicEndpoints ρ₀ ∧
      v 1 ≠ 0 ∧ v 0 / v 1 ∈ Set.Ioo lo hi := by
  simpa using GarsideBaxter.Anosov.exists_endpoint_slope hC hcov 1 h

/-- For `PGL₂` cyclic order and positivity agree. -/
theorem isPositiveTuple_lineToFlag_iff {n : ℕ} (x : Fin (n + 2) → ℙ ℝ (Fin 2 → ℝ)) :
    IsPositiveTuple (lineToFlag ∘ x) ↔ IsCyclicallyOrdered x :=
  ⟨isCyclicallyOrdered_of_isPositiveTuple x, isPositiveTuple_lineToFlag x⟩

/-- Neither orientation is preferred: a reflection of the line carries cyclically ordered tuples
to cyclically ordered ones. -/
theorem isCyclicallyOrdered_reflect {n : ℕ} {x : Fin n → ℙ ℝ (Fin 2 → ℝ)}
    (hx : IsCyclicallyOrdered x) (A : GL (Fin 2) ℝ) (hA : A.val.det < 0) :
    IsCyclicallyOrdered fun i => A • x i := by
  rcases hx with hx | hx
  · exact .inr (GarsideBaxter.HigherTeichmuller.isInPositiveOrder_comp_rev_of_det_neg hx hA)
  · refine .inl ?_
    simpa using GarsideBaxter.HigherTeichmuller.isInPositiveOrder_comp_rev_of_det_neg hx hA


/-! ### Closed surfaces with a hyperbolic structure -/

section ClosedSurface

open GarsideBaxter.HigherTeichmuller

universe u

variable {S : Type u} [TopologicalSpace S] {g : ℕ}

/-- The group of a closed surface of genus at least two has no torsion and unique roots. -/
theorem isMulTorsionFree_closedSurfaceGroup (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g)
    (x₀ : S) {ρ₀ : FundamentalGroup S x₀ →* PSL(2, ℝ)} (h₀ : IsDiscreteFaithful ρ₀) :
    IsMulTorsionFree (FundamentalGroup S x₀) := by
  obtain ⟨e⟩ := nonempty_fundamentalGroup_mulEquiv_surfaceGroup hS x₀
  refine Hyperbolic.FuchsianSurface.isMulTorsionFree_of_injective ρ₀ h₀.1 fun x n hn hx => ?_
  exact (map_eq_one_iff e e.injective).1
    (Surface.eq_one_of_pow_eq_one_surfaceRelator hg hn (by rw [← map_pow, hx, map_one]))

/-- A discrete faithful representation of the group of a closed surface is the holonomy of a
closed hyperbolic surface: a compact set of frames meets every orbit. -/
theorem isCocompactRep_of_isDiscreteFaithful (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g)
    (x₀ : S) {ρ₀ : FundamentalGroup S x₀ →* PSL(2, ℝ)} (h₀ : IsDiscreteFaithful ρ₀) :
    IsCocompactRep ρ₀ := by
  have := isMulTorsionFree_closedSurfaceGroup hS hg x₀ h₀
  obtain ⟨C, hC, hcov⟩ :=
    GarsideBaxter.Fuchsian.exists_isCompact_cover_of_surface hS (by omega) x₀ ρ₀ h₀.1 h₀.2
  refine ⟨C, hC, fun e => ?_⟩
  obtain ⟨γ, M, c, hc, hM, rfl⟩ := hcov e
  exact ⟨γ, M, hM, by rwa [inv_mul_cancel_left]⟩

/-- On a closed hyperbolic surface every loop that is not contractible has a closed geodesic, so
all `γ ≠ 1` have an axis and give two different points of `G_∞`, fixed by `γ`. -/
theorem exists_axis_of_closedSurface (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g) (x₀ : S)
    {ρ₀ : FundamentalGroup S x₀ →* PSL(2, ℝ)} (h₀ : IsDiscreteFaithful ρ₀)
    {γ : FundamentalGroup S x₀} (hγ : γ ≠ 1) :
    ∃ (M : SL(2, ℝ)) (a b : ℙ ℝ (Fin 2 → ℝ)), (M : PSL(2, ℝ)) = ρ₀ γ ∧
      a ∈ geodesicEndpoints ρ₀ ∧ b ∈ geodesicEndpoints ρ₀ ∧ a ≠ b ∧ M • a = a ∧ M • b = b := by
  obtain ⟨C, hC, hcov⟩ := isCocompactRep_of_isDiscreteFaithful hS hg x₀ h₀
  have := isMulTorsionFree_closedSurfaceGroup hS hg x₀ h₀
  obtain ⟨M, a, b, -, hM, ha, hb, -, hMa, hMb, -⟩ :=
    exists_axis_of_ne_one h₀ hC hcov (fun _ h => (isOfFinOrder_iff_eq_one _).1 h) hγ
  exact ⟨M, a, b, hM, mem_geodesicEndpoints_iff.2 ⟨γ, hγ, ha⟩,
    mem_geodesicEndpoints_iff.2 ⟨γ⁻¹, inv_ne_one.2 hγ, hb⟩, ha.ne hb, hMa, hMb⟩

/-- For every hyperbolic structure of a closed surface `G_∞` is infinite, so that cyclically
ordered tuples of every length exist and the condition on `Ψ` is never vacuous. -/
theorem geodesicEndpoints_infinite (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g) (x₀ : S)
    {ρ₀ : FundamentalGroup S x₀ →* PSL(2, ℝ)} (h₀ : IsDiscreteFaithful ρ₀) :
    (geodesicEndpoints ρ₀).Infinite := by
  obtain ⟨C, hC, hcov⟩ := isCocompactRep_of_isDiscreteFaithful hS hg x₀ h₀
  choose v hv hmem hv1 hlo using fun n : ℕ =>
    geodesicEndpoints_dense ρ₀ hC hcov (lo := 2 * (n : ℝ)) (hi := 2 * n + 1) (lt_add_one _)
  refine Set.infinite_of_injective_forall_mem (f := fun n => Projectivization.mk ℝ (v n) (hv n))
    (fun i j hij => ?_) hmem
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).1 hij
  have hslope : v i 0 / v i 1 = v j 0 / v j 1 := by
    have hc0 : c ≠ 0 := fun h => hv i (by rw [← hc, h, zero_smul])
    rw [← congrFun hc 0, ← congrFun hc 1, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul, mul_div_mul_left _ _ hc0]
  have hi := hlo i
  have hj := hlo j
  rw [hslope] at hi
  rw [Set.mem_Ioo] at hi hj
  rcases lt_trichotomy i j with h | h | h
  · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    linarith
  · exact h
  · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
    linarith

/-- The cyclic set `G_∞(S)` of the surface group does not depend on the hyperbolic structure: a
bijection of the absolute carries one to the other, equivariantly and keeping cyclic order. -/
theorem exists_equivariant_geodesicEndpoints (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g)
    (x₀ : S) {ρ₀ ρ₁ : FundamentalGroup S x₀ →* PSL(2, ℝ)} (h₀ : IsDiscreteFaithful ρ₀)
    (h₁ : IsDiscreteFaithful ρ₁) :
    ∃ h : ℙ ℝ (Fin 2 → ℝ) ≃ ℙ ℝ (Fin 2 → ℝ),
      h '' geodesicEndpoints ρ₀ = geodesicEndpoints ρ₁ ∧
      (∀ (γ : FundamentalGroup S x₀) (M N : SL(2, ℝ)), (M : PSL(2, ℝ)) = ρ₀ γ →
        (N : PSL(2, ℝ)) = ρ₁ γ → ∀ x, h (M • x) = N • h x) ∧
      ∀ (n : ℕ) (x : Fin n → ℙ ℝ (Fin 2 → ℝ)), IsCyclicallyOrdered x →
        IsCyclicallyOrdered (h ∘ x) := by
  obtain ⟨h, -, -, hequiv, -, hG, hord⟩ := exists_boundaryHomeomorphism h₀
    (isCocompactRep_of_isDiscreteFaithful hS hg x₀ h₀) h₁
    (isCocompactRep_of_isDiscreteFaithful hS hg x₀ h₁)
  refine ⟨h, hG, hequiv, fun n x hx => ?_⟩
  rcases hord with ho | ho <;> rcases hx with hx | hx
  · exact .inl (ho n x hx)
  · exact .inr (ho n _ hx)
  · exact .inr (ho n x hx)
  · refine .inl ?_
    simpa [Function.comp_def] using ho n _ hx

end ClosedSurface

/-! ### The Farey set and the library's cusps -/

section FareySet

open FurtherNotions

theorem toGL_smul_symm_eq_iff (M : SL(2, ℝ)) (x : ℙ ℝ (Fin 2 → ℝ)) :
    SpecialLinearGroup.toGL M • (OnePoint.equivProjectivization ℝ).symm x =
      (OnePoint.equivProjectivization ℝ).symm x ↔ M • x = x := by
  rw [← (OnePoint.equivProjectivization ℝ).injective.eq_iff, OnePoint.equivProjectivization_smul,
    Equiv.apply_symm_apply]
  rfl

/-- The Farey set is Mathlib's set of cusps of the group of deck transformations. -/
theorem mem_fareySet_iff_isCusp {Γ : Type*} [Group Γ] (ρ₀ : Γ →* PSL(2, ℝ)) (x : ℙ ℝ (Fin 2 → ℝ)) :
    x ∈ fareySet ρ₀ ↔ IsCusp ((OnePoint.equivProjectivization ℝ).symm x)
      ((ρ₀.range.comap (QuotientGroup.mk' _)).map SpecialLinearGroup.toGL) := by
  constructor
  · rintro ⟨γ, M, hM, hp, hx⟩
    exact ⟨_, ⟨M, ⟨γ, hM.symm⟩, rfl⟩, hp, (toGL_smul_symm_eq_iff M x).2 hx⟩
  · rintro ⟨-, ⟨M, ⟨γ, hM⟩, rfl⟩, hp, hx⟩
    exact ⟨γ, M, hM.symm, hp, (toGL_smul_symm_eq_iff M x).1 hx⟩

/-- The eigenvalues of an element of `SL₂(ℝ)`. -/
theorem charpoly_of_mulVec {M : SL(2, ℝ)} {lam : ℝ} {v : Fin 2 → ℝ} (hv : v ≠ 0)
    (h : (M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v = lam • v) :
    lam ^ 2 + 1 = lam * (M : Matrix (Fin 2) (Fin 2) ℝ).trace := by
  have hdet : ((M : Matrix (Fin 2) (Fin 2) ℝ) - lam • 1).det = 0 :=
    exists_mulVec_eq_zero_iff.1 ⟨v, hv, by
      rw [sub_mulVec, smul_mulVec, one_mulVec, h, sub_self]⟩
  have hd := M.2
  rw [det_fin_two] at hd hdet
  simp at hdet
  rw [trace_fin_two]
  linear_combination hdet - hd

/-- The cyclic set `G_∞(S)` of the definition is the library's set of the cusps and of the fixed
points of hyperbolic elements. -/
theorem mem_cyclicSet_iff {Γ : Type*} [Group Γ] (ρ₀ : Γ →* PSL(2, ℝ)) (x : ℙ ℝ (Fin 2 → ℝ)) :
    x ∈ fareySet ρ₀ ∪ geodesicEndpoints ρ₀ ↔
      (OnePoint.equivProjectivization ℝ).symm x ∈ ((ρ₀.range.comap (QuotientGroup.mk' _)).map
        SpecialLinearGroup.toGL).extendedFareySet := by
  have hdisc : ∀ {M : SL(2, ℝ)} {lam : ℝ} {v : Fin 2 → ℝ}, v ≠ 0 →
      (M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v = lam • v →
        lam ^ 2 * (M : Matrix (Fin 2) (Fin 2) ℝ).discr = (lam ^ 2 - 1) ^ 2 :=
      fun {M lam _} hv h => by
    rw [discr_fin_two, M.det_coe]
    linear_combination
      -(lam ^ 2 + 1 + lam * (M : Matrix (Fin 2) (Fin 2) ℝ).trace) * charpoly_of_mulVec hv h
  refine or_congr (mem_fareySet_iff_isCusp ρ₀ x) ⟨?_, ?_⟩
  · rintro ⟨γ, -, M, lam, v, hv, hM, hlam, hMv, rfl⟩
    refine ⟨_, ⟨M, ⟨γ, hM.symm⟩, rfl⟩, by simp, ?_, (toGL_smul_symm_eq_iff M _).2 ?_⟩
    · have h1 : 1 < lam ^ 2 := (one_lt_sq_iff_one_lt_abs lam).2 hlam
      exact pos_of_mul_pos_right (hdisc hv hMv ▸ pow_pos (sub_pos.2 h1) 2) (sq_nonneg lam)
    · rw [GarsideBaxter.Anosov.smul_mk_eq, Projectivization.mk_eq_mk_iff']
      exact ⟨lam, hMv.symm⟩
  · rintro ⟨-, ⟨M, ⟨γ, hM⟩, rfl⟩, -, hp, hx⟩
    have hx := (toGL_smul_symm_eq_iff M x).1 hx
    induction x using Projectivization.ind with
    | h v hv =>
      rw [GarsideBaxter.Anosov.smul_mk_eq, Projectivization.mk_eq_mk_iff'] at hx
      obtain ⟨lam, hlam⟩ := hx
      have hd := hdisc hv hlam.symm
      have h0 : lam ≠ 0 := by
        rintro rfl
        simpa using charpoly_of_mulVec hv hlam.symm
      have h1 : lam ^ 2 ≠ 1 := fun h => by
        rw [h, one_mul, sub_self, zero_pow two_ne_zero] at hd
        exact hp.ne' hd
      have hγ : γ ≠ 1 := by
        rintro rfl
        rw [map_one] at hM
        obtain ⟨r, hr, hz⟩ :=
          Matrix.SpecialLinearGroup.mem_center_iff.1 ((QuotientGroup.eq_one_iff M).1 hM.symm)
        refine h1 ?_
        rw [← hz, scalar_apply, ← smul_one_eq_diagonal, smul_mulVec, one_mulVec] at hlam
        rw [smul_left_injective ℝ hv hlam]
        simpa using hr
      rcases lt_or_gt_of_ne h1 with h | h
      · refine ⟨γ⁻¹, inv_ne_one.2 hγ, M⁻¹, lam⁻¹, v, hv, ?_, ?_, ?_, rfl⟩
        · rw [map_inv, hM]
          rfl
        · rw [abs_inv]
          exact (one_lt_inv₀ (abs_pos.2 h0)).2 ((sq_lt_one_iff_abs_lt_one lam).1 h)
        · have : ((M⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (lam • v) = v := by
            rw [hlam, mulVec_mulVec]
            exact (congrArg (fun N : SL(2, ℝ) => (N : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v)
              (inv_mul_cancel M)).trans (one_mulVec v)
          rw [mulVec_smul] at this
          rw [← this, smul_smul, inv_mul_cancel₀ h0, one_smul, this]
      · exact ⟨γ, hγ, M, lam, v, hv, hM.symm, (one_lt_sq_iff_one_lt_abs lam).1 h, hlam.symm, rfl⟩

end FareySet

/-! ### The library's other notions of order, flags and positive maps -/

section Copies

open FurtherNotions

/-- The order of points of the absolute is the library's circular order of `ℝ ∪ {∞}`. -/
theorem isInPositiveOrder_iff_sbtw {n : ℕ} (x : Fin n → OnePoint ℝ) :
    IsInPositiveOrder (OnePoint.equivProjectivization ℝ ∘ x) ↔
      Function.Injective x ∧ ∀ i j k, i < j → j < k → sbtw (x i) (x j) (x k) :=
  GarsideBaxter.HigherTeichmuller.isInPositiveOrder_iff_sbtw x

/-- The opposite flags of the two models correspond. -/
theorem ofFlagVariety_flagMinus_eq (n : ℕ) :
    ofFlagVariety n (Matrix.SpecialLinearGroup.flagMinus n ℝ) = minusFlag (n + 1) := by
  rw [Matrix.SpecialLinearGroup.flagMinus, ofFlagVariety_mk, minusFlag]
  refine (QuotientGroup.eq.2 ?_).symm
  intro i j hij
  obtain ⟨ε, h⟩ := FurtherNotions.exists_longestWord_mulVec (K := ℝ) j
  have h1 := congrFun h i.rev
  have hij' : j ≠ i := ne_of_lt hij
  rw [mulVec_single_one, Pi.smul_apply, Pi.single_eq_of_ne (by simpa using hij'.symm),
    smul_zero] at h1
  show ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).submatrix Fin.rev id * _ : Matrix _ _ ℝ) i j = 0
  rw [Matrix.mul_apply, Finset.sum_eq_single i.rev (fun k _ hk => ?_) (by simp)]
  · simpa [Matrix.one_apply] using h1
  · simp [Ne.symm hk]

/-- The correspondence is compatible with the action of `GL_(n+1)(ℝ)`. -/
theorem ofFlagVariety_smul (n : ℕ) (g : GL (Fin (n + 1)) ℝ)
    (x : Matrix.SpecialLinearGroup.FlagVariety n ℝ) :
    ofFlagVariety n (g • x) = g • ofFlagVariety n x := by
  induction x using QuotientGroup.induction_on with
  | H a =>
    rw [ofFlagVariety_mk, MulAction.Quotient.smul_mk]
    refine (QuotientGroup.eq.2 ?_).symm
    have h : ((g • SpecialLinearGroup.toGL a)⁻¹ *
        SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.glFlagRep n ℝ g a) : GL _ ℝ).val =
        Matrix.SpecialLinearGroup.flagTwistDiag n ℝ (GeneralLinearGroup.det g)⁻¹ := by
      have : (SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.glFlagRep n ℝ g a)).val =
          (g * SpecialLinearGroup.toGL a).val *
            Matrix.SpecialLinearGroup.flagTwistDiag n ℝ (GeneralLinearGroup.det g)⁻¹ := rfl
      rw [Units.val_mul, this, smul_eq_mul, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    exact (congrArg (fun M : Matrix _ _ ℝ => M.BlockTriangular id) h).mpr
      (blockTriangular_diagonal _)

/-- In every rank the positive tuples are the positive configurations of the library's flag variety,
up to the action of `GL_(n+1)(ℝ)`. -/
theorem isPositiveTuple_iff_isAdjointPositiveConfiguration {n k : ℕ}
    (x : Fin k → Matrix.SpecialLinearGroup.FlagVariety n ℝ) :
    IsPositiveTuple (ofFlagVariety n ∘ x) ↔
      Matrix.SpecialLinearGroup.IsAdjointPositiveConfiguration n
        (MulAction.configurationSpace.mk x) := by
  obtain ⟨hbij, hequiv⟩ := ofFlagVariety_bijective_equivariant n
  have hplus : ofFlagVariety n (Matrix.SpecialLinearGroup.flagPlus n ℝ) = plusFlag (n + 1) := by
    rw [Matrix.SpecialLinearGroup.flagPlus, ofFlagVariety_mk, map_one]
    rfl
  have htuple : ∀ (u : ℕ → SL(n + 1, ℝ)) (i : Fin k),
      ofFlagVariety n (Matrix.SpecialLinearGroup.positiveFlagTuple n u i) =
        if (i : ℕ) = 0 then plusFlag (n + 1) else
          ((List.range (i - 1)).map fun j => SpecialLinearGroup.toGL (u j)).prod •
            minusFlag (n + 1) := fun u i => by
    rw [Matrix.SpecialLinearGroup.positiveFlagTuple]
    split_ifs
    · exact hplus
    · rw [hequiv, ofFlagVariety_flagMinus_eq, map_list_prod, List.map_map]
      rfl
  constructor
  · rintro ⟨g, u, hu, hF⟩
    have hdet : ∀ j, (u j).val.det = 1 := fun j => by
      rw [det_of_isUpperTriangular (hu j).2.1]
      exact Finset.prod_eq_one fun i _ => (hu j).1 i
    let v : ℕ → SL(n + 1, ℝ) := fun j => ⟨(u j).val, hdet j⟩
    have hv : (fun j => SpecialLinearGroup.toGL (v j)) = u := funext fun j => Units.ext rfl
    refine ⟨v, hu, Quotient.sound ⟨g, funext fun i => hbij.1 ?_⟩⟩
    refine (ofFlagVariety_smul n g (x i)).trans ((hF i).trans ?_)
    rw [htuple, hv]
  · rintro ⟨u, hu, he⟩
    obtain ⟨g, hg⟩ := Quotient.exact he
    refine ⟨g, fun j => SpecialLinearGroup.toGL (u j), fun j => hu j, fun i => ?_⟩
    have hi : g • x i = Matrix.SpecialLinearGroup.positiveFlagTuple n u i := congrFun hg i
    rw [Function.comp_apply, ← ofFlagVariety_smul, hi, htuple]

variable {S : Type*} [TopologicalSpace S] {x₀ : S}

/-- The group of the deck transformations of a holonomy, as matrices. -/
def deckMatrices {Γ : Type*} [Group Γ] (ρ₀ : Γ →* PSL(2, ℝ)) : Subgroup (GL (Fin 2) ℝ) :=
  (ρ₀.range.comap (QuotientGroup.mk' _)).map SpecialLinearGroup.toGL

/-- The definition in the library's other notions: a positive equivariant map is an equivariant
positive map to the flag variety from the cusps and the fixed points of the hyperbolic deck
transformations, a subset of the circularly ordered `ℝ ∪ {∞}`. -/
theorem exists_isPositiveMap_iff_isAdjointPositiveMap {Γ : Type*} [Group Γ] {n : ℕ}
    (ρ₀ : Γ →* PSL(2, ℝ)) (ρ : Γ →* RealPGL (n + 1)) :
    (∃ Ψ, IsPositiveEquivariantMap ρ₀ ρ Ψ) ↔
      ∃ ψ : (deckMatrices ρ₀).extendedFareySet → Matrix.SpecialLinearGroup.FlagVariety n ℝ,
        Matrix.SpecialLinearGroup.IsAdjointPositiveMap n ψ ∧
        ∀ (γ : Γ) (M : SL(2, ℝ)) (g : deckMatrices ρ₀) (A : GL (Fin (n + 1)) ℝ),
          (M : PSL(2, ℝ)) = ρ₀ γ → g = SpecialLinearGroup.toGL M → (A : RealPGL (n + 1)) = ρ γ →
            ∀ c, ψ (g • c) = A • ψ c := by
  let e := OnePoint.equivProjectivization ℝ
  have hbij := (ofFlagVariety_bijective_equivariant n).1
  have hmem : ∀ c : (deckMatrices ρ₀).extendedFareySet, e c ∈ fareySet ρ₀ ∪ geodesicEndpoints ρ₀ :=
    fun c => (mem_cyclicSet_iff ρ₀ _).2 (by rw [Equiv.symm_apply_apply]; exact c.2)
  constructor
  · rintro ⟨Ψ, hΨ, hpos⟩
    choose ψ hψ using fun c : (deckMatrices ρ₀).extendedFareySet => hbij.2 (Ψ (e c))
    refine ⟨ψ, fun k x hx hord => ?_, fun γ M g A hM hg hA c => hbij.1 ?_⟩
    · rw [← isPositiveTuple_iff_isAdjointPositiveConfiguration]
      convert hpos k (fun i => e (x i)) (fun i => hmem _) ((isInPositiveOrder_iff_sbtw _).2
        ⟨Subtype.val_injective.comp hx, hord⟩) using 1
      exact funext fun i => hψ _
    · rw [hψ, ofFlagVariety_smul, hψ, ← hΨ γ M A hM hA _ (hmem c)]
      refine congrArg Ψ ?_
      refine (OnePoint.equivProjectivization_smul _).trans ?_
      rw [hg]
      rfl
  · rintro ⟨ψ, hpos, hψ⟩
    classical
    let Ψ : ℙ ℝ (Fin 2 → ℝ) → RealFlag (n + 1) := fun x =>
      if h : e.symm x ∈ (deckMatrices ρ₀).extendedFareySet then ofFlagVariety n (ψ ⟨e.symm x, h⟩)
      else plusFlag _
    have hΨ : ∀ x (h : x ∈ fareySet ρ₀ ∪ geodesicEndpoints ρ₀),
        Ψ x = ofFlagVariety n (ψ ⟨e.symm x, (mem_cyclicSet_iff ρ₀ x).1 h⟩) := fun x h =>
      dif_pos ((mem_cyclicSet_iff ρ₀ x).1 h)
    refine ⟨Ψ, fun γ M A hM hA x hx => ?_, fun k x hx hord => ?_⟩
    · let g : deckMatrices ρ₀ := ⟨SpecialLinearGroup.toGL M, ⟨M, ⟨γ, hM.symm⟩, rfl⟩⟩
      have hg : g • e.symm x = e.symm (M • x) := e.injective <| by
        refine (OnePoint.equivProjectivization_smul _).trans ?_
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        rfl
      have hMx : M • x ∈ fareySet ρ₀ ∪ geodesicEndpoints ρ₀ := by
        rw [mem_cyclicSet_iff, ← hg]
        exact (deckMatrices ρ₀).extendedFareySet.smul_mem g ((mem_cyclicSet_iff ρ₀ x).1 hx)
      rw [hΨ _ hx, hΨ _ hMx, ← ofFlagVariety_smul, ← hψ γ M g A hM rfl hA]
      exact congrArg (fun c => ofFlagVariety n (ψ c)) (Subtype.ext hg.symm)
    · have h := (isInPositiveOrder_iff_sbtw fun i => e.symm (x i)).1 (by
        convert hord using 1
        exact funext fun i => e.apply_symm_apply (x i))
      convert (isPositiveTuple_iff_isAdjointPositiveConfiguration _).2
        (hpos k (fun i => ⟨e.symm (x i), (mem_cyclicSet_iff ρ₀ _).1 (hx i)⟩)
          (fun i j hij => h.1 (congrArg Subtype.val hij)) h.2) using 1
      exact funext fun i => hΨ _ (hx i)

end Copies

/-! ### Positive representations -/

section Representations

open FurtherNotions GarsideBaxter.HigherTeichmuller

variable {S : Type*} [TopologicalSpace S] {x₀ : S} {m : ℕ}

/-- A configuration of at most one flag is positive. -/
theorem isPositiveTuple_of_le_one {n : ℕ} (hn : n ≤ 1) (F : Fin n → RealFlag m) :
    IsPositiveTuple F := by
  have hu := fun _ : ℕ => isTotallyPositiveUnipotent_principalHom_shear (m := m) one_pos
  interval_cases n
  · exact ⟨1, _, hu, fun k => k.elim0⟩
  · obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (F 0)
    refine ⟨g⁻¹, _, hu, fun k => ?_⟩
    rw [Subsingleton.elim k 0, ← hg]
    exact congrArg QuotientGroup.mk (inv_mul_cancel g)

/-- Scalar matrices fix every flag. -/
theorem scalar_smul_flag (s : ℝˣ) (F : RealFlag m) :
    GeneralLinearGroup.scalar (Fin m) s • F = F := by
  induction F using QuotientGroup.induction_on with
  | H g =>
    refine QuotientGroup.eq.2 ?_
    dsimp only
    have hc : GeneralLinearGroup.scalar (Fin m) s * g = g * GeneralLinearGroup.scalar (Fin m) s :=
      (Subgroup.mem_center_iff.1
        (GeneralLinearGroup.center_eq_range_scalar (n := Fin m) (R := ℝ) ▸ ⟨s, rfl⟩) g).symm
    rw [smul_eq_mul, hc, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    exact inv_mem (show GeneralLinearGroup.scalar (Fin m) s ∈
      _root_.HigherTeichmuller.borelUpper m ℝ from blockTriangular_diagonal _)

/-- The principal example in every rank: the osculating flags of the Veronese curve make a positive
equivariant map for the principal image of any homomorphism to `PSL₂(ℝ)`. -/
theorem isPositiveMap_veroneseFlag (m : ℕ) {Γ : Type*} [Group Γ] (ρ₀ : Γ →* PSL(2, ℝ)) :
    IsPositiveEquivariantMap ρ₀ (fuchsianLift m (pslToPGL.comp ρ₀)) veroneseFlag := by
  refine ⟨fun γ M A hM hA x _ => ?_, fun n x _ hx => ?_⟩
  · have hA' : (A : RealPGL m) = (principalHom m (SpecialLinearGroup.toGL M) : RealPGL m) := by
      rw [hA]
      show principalPGL m (pslToPGL (ρ₀ γ)) = _
      rw [← hM]
      rfl
    obtain ⟨s, hs⟩ := ProjGenLinGroup.mk_eq_mk_iff.1 hA'
    rw [veroneseFlag_smul, ← hs, mul_smul, scalar_smul_flag]
  · rcases le_or_gt 2 n with hn | hn
    · exact isPositiveTuple_veroneseFlag hn hx
    · exact isPositiveTuple_of_le_one (by omega) _

/-- A homomorphism to `PSL₂(ℝ)` has a positive equivariant map to the flags of the plane. -/
theorem exists_isPositiveEquivariantMap {Γ : Type*} [Group Γ] (ρ₀ : Γ →* PSL(2, ℝ)) :
    ∃ Ψ, IsPositiveEquivariantMap ρ₀ (pslToPGL.comp ρ₀) Ψ := by
  have h := isPositiveMap_veroneseFlag 2 ρ₀
  rw [HitchinSanity.fuchsianLift_two] at h
  exact ⟨_, h⟩

/-- Two distinct points are always in positive order. -/
theorem isInPositiveOrder_two {a b : ℙ ℝ (Fin 2 → ℝ)} (hab : a ≠ b) :
    IsInPositiveOrder ![a, b] := by
  let e := OnePoint.equivProjectivization ℝ
  have h := (isInPositiveOrder_iff_sbtw ![e.symm a, e.symm b]).2 ⟨fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm], fun i j k hij hjk => by omega⟩
  convert h using 1
  ext i
  fin_cases i <;> simp [e]

/-- A positive equivariant map has different flags at different points. -/
theorem isPositiveMap_injOn {Γ : Type*} [Group Γ] (hm : 2 ≤ m) {ρ₀ : Γ →* PSL(2, ℝ)}
    {ρ : Γ →* RealPGL m} {Ψ : ℙ ℝ (Fin 2 → ℝ) → RealFlag m} (h : IsPositiveEquivariantMap ρ₀ ρ Ψ) :
    Set.InjOn Ψ (fareySet ρ₀ ∪ geodesicEndpoints ρ₀) := fun a ha b hb hab => by
  by_contra hne
  refine not_isPositiveTuple_of_eq (n := 0) hm (F := Ψ ∘ ![a, b]) hab
    (h.2 2 _ (fun i => ?_) (isInPositiveOrder_two hne))
  fin_cases i <;> assumption

/-- A non-example: no constant map is positive, as soon as there are two endpoints. -/
theorem not_isPositiveMap_const {Γ : Type*} [Group Γ] (hm : 2 ≤ m) {ρ₀ : Γ →* PSL(2, ℝ)}
    (h₀ : (geodesicEndpoints ρ₀).Nontrivial) (ρ : Γ →* RealPGL m) (F : RealFlag m) :
    ¬ IsPositiveEquivariantMap ρ₀ ρ fun _ => F := fun h => by
  obtain ⟨x, hx, y, hy, hxy⟩ := h₀
  exact hxy (isPositiveMap_injOn hm h (.inr hx) (.inr hy) rfl)

/-- The sense of the circle does not matter, as the source says after Theorem 1.2: the tuples may
be taken in the order of the opposite cyclic structure. -/
theorem isPositiveMap_iff_opposite {Γ : Type*} [Group Γ] (ρ₀ : Γ →* PSL(2, ℝ)) (ρ : Γ →* RealPGL m)
    (Ψ : ℙ ℝ (Fin 2 → ℝ) → RealFlag m) :
    IsPositiveEquivariantMap ρ₀ ρ Ψ ↔
      (∀ (γ : Γ) (M : SL(2, ℝ)) (A : GL (Fin m) ℝ), (M : PSL(2, ℝ)) = ρ₀ γ →
        (A : RealPGL m) = ρ γ → ∀ x ∈ fareySet ρ₀ ∪ geodesicEndpoints ρ₀, Ψ (M • x) = A • Ψ x) ∧
      ∀ (n : ℕ) (x : Fin n → ℙ ℝ (Fin 2 → ℝ)), (∀ i, x i ∈ fareySet ρ₀ ∪ geodesicEndpoints ρ₀) →
        IsInPositiveOrder (x ∘ Fin.rev) → IsPositiveTuple (Ψ ∘ x) := by
  refine and_congr_right fun _ => ⟨fun h n x hx ho => ?_, fun h n x hx ho => ?_⟩
  · simpa [Function.comp_def] using
      GarsideBaxter.HigherTeichmuller.IsPositiveTuple.reverse (h n _ (fun i => hx i.rev) ho)
  · have := GarsideBaxter.HigherTeichmuller.IsPositiveTuple.reverse
      (h n (x ∘ Fin.rev) (fun i => hx i.rev) (by simpa [Function.comp_def] using ho))
    simpa [Function.comp_def] using this

/-- A translate of a positive equivariant map is one for the conjugate homomorphism. -/
theorem isPositiveMap_conjugate {Γ : Type*} [Group Γ] {ρ₀ : Γ →* PSL(2, ℝ)} {ρ ρ' : Γ →* RealPGL m}
    {Ψ : ℙ ℝ (Fin 2 → ℝ) → RealFlag m} (h : IsPositiveEquivariantMap ρ₀ ρ Ψ) (A : GL (Fin m) ℝ)
    (hA : ∀ γ, ρ' γ = (A : RealPGL m) * ρ γ * (A : RealPGL m)⁻¹) :
    IsPositiveEquivariantMap ρ₀ ρ' fun x => A • Ψ x := by
  refine ⟨fun γ M B hM hB x hx => ?_, fun n x hx ho => IsPositiveTuple.smul (h.2 n x hx ho) A⟩
  show A • Ψ (M • x) = B • A • Ψ x
  rw [h.1 γ M (A⁻¹ * B * A) hM (by
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hB, hA]
    group) x hx, smul_smul, smul_smul]
  congr 1
  group

/-- The principal example: for every hyperbolic structure of a surface, closed or with boundary, the
principal image of its holonomy is a positive representation. -/
theorem isPositiveRep_principal (m : ℕ) {ρ₀ : FundamentalGroup S x₀ →* PSL(2, ℝ)}
    (h₀ : IsHyperbolicHolonomy ρ₀) :
    FockGoncharov.IsPositiveRep (fuchsianLift m (pslToPGL.comp ρ₀)) :=
  ⟨ρ₀, h₀, _, isPositiveMap_veroneseFlag m ρ₀⟩

/-- A hyperbolic structure is a positive representation into `PGL₂(ℝ)`. -/
theorem isPositiveRep_fuchsian {ρ₀ : FundamentalGroup S x₀ →* PSL(2, ℝ)}
    (h₀ : IsHyperbolicHolonomy ρ₀) : FockGoncharov.IsPositiveRep (pslToPGL.comp ρ₀) := by
  simpa only [HitchinSanity.fuchsianLift_two] using isPositiveRep_principal 2 h₀

/-- Positive representations are closed under conjugation, so they have a moduli space of
classes. -/
theorem isPositiveRep_conjugate {ρ ρ' : FundamentalGroup S x₀ →* RealPGL m}
    (hρ : FockGoncharov.IsPositiveRep ρ)
    (A : GL (Fin m) ℝ) (h : ∀ γ, ρ' γ = (A : RealPGL m) * ρ γ * (A : RealPGL m)⁻¹) :
    FockGoncharov.IsPositiveRep ρ' := by
  obtain ⟨ρ₀, h₀, Ψ, hΨ⟩ := hρ
  exact ⟨ρ₀, h₀, _, isPositiveMap_conjugate hΨ A h⟩

/-- The kernel of a positive representation acts trivially on the hyperbolic plane: an element
that moves an endpoint would give two points with one flag. -/
theorem map_eq_one_of_isPositiveRep (hm : 2 ≤ m) {ρ : FundamentalGroup S x₀ →* RealPGL m}
    (hρ : FockGoncharov.IsPositiveRep ρ) :
    ∃ ρ₀ : FundamentalGroup S x₀ →* PSL(2, ℝ), IsHyperbolicHolonomy ρ₀ ∧
      ∀ γ, ρ γ = 1 → ρ₀ γ = 1 := by
  obtain ⟨ρ₀, h₀, Ψ, hΨ, hpos⟩ := hρ
  refine ⟨ρ₀, h₀, fun γ hγ => by_contra fun hne => ?_⟩
  obtain ⟨M, hM⟩ := QuotientGroup.mk_surjective (ρ₀ γ)
  have hinf := h₀.infinite_geodesicEndpoints
  have hsm := fun {x} => GarsideBaxter.Anosov.smul_mem_endpoints (ρ₀ := ρ₀) hM (x := x)
  obtain ⟨x, hx, hMx⟩ : ∃ x ∈ geodesicEndpoints ρ₀, M • x ≠ x := by
    by_contra! h
    obtain ⟨a, ha⟩ := hinf.nonempty
    obtain ⟨b, hb, hab⟩ := hinf.exists_notMem_finite (Set.finite_singleton a)
    obtain ⟨c, hc, hac⟩ := hinf.exists_notMem_finite (Set.toFinite {a, b})
    simp only [Set.mem_singleton_iff, Set.mem_insert_iff, not_or] at hab hac
    rcases eq_one_or_eq_neg_one_of_smul_eq (Ne.symm hab) (Ne.symm hac.1) (Ne.symm hac.2) (h a ha)
      (h b hb) (h c hc) with rfl | rfl
    · exact hne (hM.symm.trans (QuotientGroup.mk_one _))
    · exact hne (hM.symm.trans coe_neg_one)
  obtain ⟨y, hy, hxy⟩ := hinf.exists_notMem_finite (Set.toFinite {x, M • x})
  simp only [Set.mem_singleton_iff, Set.mem_insert_iff, not_or] at hxy
  have he : Ψ (M • x) = Ψ x := by
    rw [hΨ γ M 1 hM (hγ ▸ QuotientGroup.mk_one _) x (.inr hx), one_smul]
  have hmem : ∀ z ∈ ({x, M • x, y} : Set (ℙ ℝ (Fin 2 → ℝ))),
      z ∈ fareySet ρ₀ ∪ geodesicEndpoints ρ₀ := by
    rintro z (rfl | rfl | rfl)
    exacts [.inr hx, .inr (hsm hx), .inr hy]
  rcases isInPositiveOrder_three hMx.symm (Ne.symm hxy.1) (Ne.symm hxy.2) with h | h
  · exact not_isPositiveTuple_of_eq (n := 1) hm (F := Ψ ∘ ![x, M • x, y]) (by simp [he])
      (hpos 3 _ (fun i => hmem _ (by fin_cases i <;> simp)) h)
  · exact not_isPositiveTuple_of_eq (n := 1) hm (F := Ψ ∘ ![M • x, x, y]) (by simp [he])
      (hpos 3 _ (fun i => hmem _ (by fin_cases i <;> simp)) h)

/-- A non-example: on no surface is the trivial homomorphism to `PGL_m(ℝ)`, `m ≥ 2`, positive. -/
theorem not_isPositiveRep_one (hm : 2 ≤ m) :
    ¬ FockGoncharov.IsPositiveRep (1 : FundamentalGroup S x₀ →* RealPGL m) := by
  intro h
  obtain ⟨ρ₀, h₀, hρ₀⟩ := map_eq_one_of_isPositiveRep hm h
  obtain rfl : ρ₀ = 1 := MonoidHom.ext fun γ => hρ₀ γ rfl
  exact h₀.infinite_geodesicEndpoints.nonempty.ne_empty geodesicEndpoints_one

/-- A surface with commutative fundamental group, such as a disc, a sphere, an annulus or a torus,
has no hyperbolic structure of finite area, so no homomorphism of its group is positive. -/
theorem not_isPositiveRep_of_comm (hcomm : ∀ γ δ : FundamentalGroup S x₀, Commute γ δ)
    (ρ : FundamentalGroup S x₀ →* RealPGL m) : ¬ FockGoncharov.IsPositiveRep ρ := by
  rintro ⟨ρ₀, h₀, -⟩
  obtain ⟨p, hp, hdeck⟩ := h₀.exists_deckGroup
  obtain ⟨M, hM, N, hN, hMN⟩ := exists_mul_ne_mul hp
  obtain ⟨γ, hγ⟩ := hdeck M hM
  obtain ⟨δ, hδ⟩ := hdeck N hN
  refine hMN ?_
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, ← hγ, ← hδ, ← map_mul, ← map_mul, (hcomm γ δ).eq]

/-- The Farey set and the endpoints depend only on the image of the group. -/
theorem endpoints_comp_mulEquiv {Γ Γ' : Type*} [Group Γ] [Group Γ'] (ρ₀ : Γ →* PSL(2, ℝ))
    (e : Γ' ≃* Γ) : fareySet (ρ₀.comp e.toMonoidHom) = fareySet ρ₀ ∧
      geodesicEndpoints (ρ₀.comp e.toMonoidHom) = geodesicEndpoints ρ₀ := by
  refine ⟨Set.ext fun x => e.surjective.exists (p := fun γ => ∃ M : SL(2, ℝ),
    (M : PSL(2, ℝ)) = ρ₀ γ ∧ (M : Matrix (Fin 2) (Fin 2) ℝ).IsParabolic ∧ M • x = x).symm,
    Set.ext fun x => ?_⟩
  simp only [mem_geodesicEndpoints_iff]
  rw [e.surjective.exists]
  exact exists_congr fun γ => and_congr (map_ne_one_iff e e.injective).symm Iff.rfl

/-- Positivity does not depend on the base point. -/
theorem isPositiveRep_basePoint {x₁ : S} (b : Path x₁ x₀) {ρ : FundamentalGroup S x₀ →* RealPGL m}
    (hρ : FockGoncharov.IsPositiveRep ρ) :
    FockGoncharov.IsPositiveRep
      (ρ.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath b).toMonoidHom) := by
  obtain ⟨ρ₀, ⟨p, z₀, a, hp, hval⟩, Ψ, hΨ, hpos⟩ := hρ
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPath b
  have hE : fareySet (ρ₀.comp e.toMonoidHom) ∪ geodesicEndpoints (ρ₀.comp e.toMonoidHom) =
      fareySet ρ₀ ∪ geodesicEndpoints ρ₀ := by
    rw [(endpoints_comp_mulEquiv ρ₀ e).1, (endpoints_comp_mulEquiv ρ₀ e).2]
  refine ⟨ρ₀.comp e.toMonoidHom, ⟨p, z₀, b.trans a, hp, fun M c l hM hl => ?_⟩, Ψ,
    fun γ M A hM hA x hx => hΨ (e γ) M A hM hA x (hE ▸ hx), fun n x hx ho =>
      hpos n x (fun i => hE ▸ hx i) ho⟩
  rw [← hval M c l hM hl, ← fundamentalGroupMulEquivOfPath_tail b]
  refine congrArg (fun q => ρ₀ (e (FundamentalGroup.fromPath q))) ?_
  simp only [Path.Homotopic.Quotient.mk_trans, Path.trans_symm, Path.Homotopic.Quotient.trans_assoc]

/-! ### Compact surfaces with a hyperbolic structure -/

variable {g k : ℕ}

/-- Every compact surface of negative Euler characteristic, closed or with boundary, has a
hyperbolic structure. -/
theorem exists_hyperbolicStructure (hS : Surface.IsOfType S g k 0) (h : 2 < 2 * g + k) (x₀ : S) :
    ∃ ρ₀ : FundamentalGroup S x₀ →* PSL(2, ℝ), IsHyperbolicHolonomy ρ₀ := by
  rcases k.eq_zero_or_pos with rfl | hk
  · exact exists_isHyperbolicHolonomy hS (by omega) x₀
  · exact exists_isHyperbolicHolonomy_of_boundary hS hk h x₀

/-- The holonomy of a hyperbolic structure of a compact surface is discrete and faithful. -/
theorem isDiscreteFaithful_holonomy (hS : Surface.IsOfType S g k 0)
    {ρ₀ : FundamentalGroup S x₀ →* PSL(2, ℝ)} (h₀ : IsHyperbolicHolonomy ρ₀) :
    IsDiscreteFaithful ρ₀ := by
  have := hS.compactSpace
  exact h₀.isDiscreteFaithful hS.isTopologicalManifold

/-- Positivity is a property of the surface alone: the cyclic set `G_∞(S)` may be read through any
hyperbolic structure, with the same positive representations. -/
theorem isPositiveRep_iff_of_hyperbolicStructure (hS : Surface.IsOfType S g k 0)
    {ρ₀ : FundamentalGroup S x₀ →* PSL(2, ℝ)} (h₀ : IsHyperbolicHolonomy ρ₀)
    (ρ : FundamentalGroup S x₀ →* RealPGL m) :
    FockGoncharov.IsPositiveRep ρ ↔ ∃ Ψ, IsPositiveEquivariantMap ρ₀ ρ Ψ := by
  have := hS.compactSpace
  exact isPositiveRep_iff_of_isHyperbolicHolonomy hS.isTopologicalManifold h₀

/-- A positive representation of the group of a compact surface is faithful. -/
theorem isPositiveRep_injective (hS : Surface.IsOfType S g k 0) (hm : 2 ≤ m)
    {ρ : FundamentalGroup S x₀ →* RealPGL m} (hρ : FockGoncharov.IsPositiveRep ρ) :
    Function.Injective ρ := by
  obtain ⟨ρ₀, h₀, hker⟩ := map_eq_one_of_isPositiveRep hm hρ
  exact (injective_iff_map_eq_one ρ).2 fun γ hγ =>
    (injective_iff_map_eq_one ρ₀).1 (isDiscreteFaithful_holonomy hS h₀).1 γ (hker γ hγ)

/-- The source's setting: every compact surface of negative Euler characteristic, with or without
boundary, has positive representations in every rank. -/
theorem exists_isPositiveRep (hS : Surface.IsOfType S g k 0) (h : 2 < 2 * g + k) (x₀ : S) (m : ℕ) :
    ∃ ρ : FundamentalGroup S x₀ →* RealPGL m, FockGoncharov.IsPositiveRep ρ := by
  obtain ⟨ρ₀, h₀⟩ := exists_hyperbolicStructure hS h x₀
  exact ⟨_, isPositiveRep_principal m h₀⟩

/-- On a closed surface the Farey set is empty, so that `G_∞` is the set of endpoints. -/
theorem fareySet_closedSurface (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g)
    {ρ₀ : FundamentalGroup S x₀ →* PSL(2, ℝ)} (h₀ : IsHyperbolicHolonomy ρ₀) : fareySet ρ₀ = ∅ :=
  fareySet_eq_empty hS (by omega) (isDiscreteFaithful_holonomy hS h₀)

/-- As (1.18) says, a positive representation of a closed surface group is one configuration of
flags on `G_∞(S)`: it determines its positive equivariant map there. -/
theorem isPositiveMap_unique (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g)
    {ρ₀ : FundamentalGroup S x₀ →* PSL(2, ℝ)} (h₀ : IsDiscreteFaithful ρ₀)
    {ρ : FundamentalGroup S x₀ →* RealPGL m} {Ψ Ψ' : ℙ ℝ (Fin 2 → ℝ) → RealFlag m}
    (hΨ : IsPositiveEquivariantMap ρ₀ ρ Ψ) (hΨ' : IsPositiveEquivariantMap ρ₀ ρ Ψ') :
    Set.EqOn Ψ Ψ' (geodesicEndpoints ρ₀) := by
  obtain ⟨C, hC, hcov⟩ := isCocompactRep_of_isDiscreteFaithful hS hg x₀ h₀
  exact eqOn_geodesicEndpoints hC hcov (fun γ M A hM hA x hx => hΨ.1 γ M A hM hA x (.inr hx))
    (fun n x _ hx => hΨ.2 n x fun i => .inr (hx i))
    (fun γ M A hM hA x hx => hΨ'.1 γ M A hM hA x (.inr hx))
    fun n x _ hx => hΨ'.2 n x fun i => .inr (hx i)

/-- The definition on a closed surface: the cyclic set may be read through any discrete faithful
representation, without cusps, and the tuples may be taken in both senses of the circle. -/
theorem isPositiveRep_iff_of_isDiscreteFaithful (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g)
    {ρ₀ : FundamentalGroup S x₀ →* PSL(2, ℝ)} (h₀ : IsDiscreteFaithful ρ₀)
    (ρ : FundamentalGroup S x₀ →* RealPGL m) :
    FockGoncharov.IsPositiveRep ρ ↔ ∃ Ψ : ℙ ℝ (Fin 2 → ℝ) → RealFlag m,
      (∀ (γ : FundamentalGroup S x₀) (M : SL(2, ℝ)) (A : GL (Fin m) ℝ), (M : PSL(2, ℝ)) = ρ₀ γ →
        (A : RealPGL m) = ρ γ → ∀ x ∈ geodesicEndpoints ρ₀, Ψ (M • x) = A • Ψ x) ∧
      ∀ (n : ℕ) (x : Fin n → ℙ ℝ (Fin 2 → ℝ)), 3 ≤ n → (∀ i, x i ∈ geodesicEndpoints ρ₀) →
        IsCyclicallyOrdered x → IsPositiveTuple (Ψ ∘ x) :=
  isPositiveRep_iff_of_isOfType hS hg x₀ h₀ ρ

/-- On a closed surface a positive representation is discrete and faithful. -/
theorem isDiscreteFaithful_of_isPositiveRep (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g)
    (hm : 2 ≤ m) {ρ : FundamentalGroup S x₀ →* RealPGL m} (hρ : FockGoncharov.IsPositiveRep ρ) :
    IsDiscreteFaithful ρ := by
  obtain ⟨ρ₀, h₀⟩ := FurtherTheory.exists_isDiscreteFaithful_of_surface hS hg x₀
  exact FurtherTheory.isDiscreteFaithful_of_isPositiveRep_of_surface hS hg hm h₀
    ((isPositiveRep_iff_of_isOfType hS hg x₀ h₀ ρ).1 hρ)

/-- For `m = 2` the positive representations of a closed surface are its Teichmüller space: the
discrete faithful ones. -/
theorem isPositiveRep_two_iff (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g)
    (ρ : FundamentalGroup S x₀ →* RealPGL 2) :
    FockGoncharov.IsPositiveRep ρ ↔ IsDiscreteFaithful ρ := by
  refine ⟨isDiscreteFaithful_of_isPositiveRep hS hg le_rfl, fun h => ?_⟩
  obtain ⟨ρ₁, rfl, h₁⟩ := FurtherTheory.exists_pslToPGL_comp_eq_of_surface hS hg x₀ ρ h
  refine (isPositiveRep_iff_of_isOfType hS hg x₀ h₁ _).2 ?_
  simpa only [HitchinSanity.fuchsianLift_two] using isPositiveRep_fuchsianLift 2 ρ₁

/-- A positive representation of a closed surface sends every `γ ≠ 1` to the class of a matrix with
distinct positive eigenvalues. -/
theorem exists_diagonal_of_isPositiveRep (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g)
    {ρ : FundamentalGroup S x₀ →* RealPGL m} (hρ : FockGoncharov.IsPositiveRep ρ)
    {γ : FundamentalGroup S x₀} (hγ : γ ≠ 1) :
    ∃ (G D : GL (Fin m) ℝ) (d : Fin m → ℝ), (∀ i, 0 < d i) ∧ StrictAnti d ∧ D.val = diagonal d ∧
      ρ γ = ((G * D * G⁻¹ : GL (Fin m) ℝ) : RealPGL m) := by
  obtain ⟨ρ₀, h₀⟩ := FurtherTheory.exists_isDiscreteFaithful_of_surface hS hg x₀
  exact FurtherTheory.exists_diagonal_of_isPositiveRep_of_surface hS hg h₀
    ((isPositiveRep_iff_of_isOfType hS hg x₀ h₀ ρ).1 hρ) hγ

open FareySet.Modular Hyperbolic.Pleated Surface.PointPush in
/-- The source's example of a Farey set: for the sphere with three punctures, with the hyperbolic
structure of level two, the Farey set is the set `P¹(ℚ)` of the rational points. -/
theorem fareySet_levelTwo :
    ∃ ρ₀ : FundamentalGroup twicePuncturedPlane planeBasePoint →* PSL(2, ℝ),
      IsHyperbolicHolonomy ρ₀ ∧ ∀ (v : Fin 2 → ℝ) (hv : v ≠ 0),
        Projectivization.mk ℝ v hv ∈ fareySet ρ₀ ↔
          ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ v 0 * b = v 1 * a := by
  obtain ⟨ρ₀, hval, hr⟩ := exists_levelTwo UpperHalfPlane.I
  refine ⟨ρ₀, ⟨levelTwoProj, UpperHalfPlane.I, .refl _, isFiniteAreaUniformization_levelTwoProj,
    hval⟩, fun v hv => ⟨?_, ?_⟩⟩
  · rintro ⟨γ, M, hM, hpar, hfix⟩
    obtain ⟨g, -, hg⟩ := (hr (ρ₀ γ)).1 ⟨γ, rfl⟩
    obtain ⟨σ, hσ, hent⟩ : ∃ σ : ℝ, σ ≠ 0 ∧
        ∀ i j, (M : Matrix (Fin 2) (Fin 2) ℝ) i j = σ * g i j := by
      rcases eq_or_eq_neg_of_coe_eq (hg.trans hM.symm) with h | h
      · exact ⟨1, one_ne_zero, fun i j => by rw [h]; simp⟩
      · exact ⟨-1, by norm_num, fun i j => by rw [h]; simp⟩
    rw [GarsideBaxter.Anosov.smul_mk_eq, Projectivization.mk_eq_mk_iff'] at hfix
    obtain ⟨t, ht⟩ := hfix
    have h0 := congrFun ht 0
    have h1 := congrFun ht 1
    simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Fin.sum_univ_two, hent] at h0 h1
    have hd := hpar.2
    rw [discr_fin_two, trace_fin_two, det_fin_two, hent, hent, hent, hent] at hd
    have hQ : (g 1 0 : ℝ) * v 0 ^ 2 + (g 1 1 - g 0 0) * (v 0 * v 1) - g 0 1 * v 1 ^ 2 = 0 := by
      apply mul_left_cancel₀ hσ
      linear_combination v 1 * h0 - v 0 * h1
    have hd' : ((g 1 1 : ℝ) - g 0 0) ^ 2 + 4 * g 1 0 * g 0 1 = 0 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hσ)
      linear_combination hd
    by_cases hc : g 1 0 = 0
    · refine ⟨1, 0, .inl one_ne_zero, ?_⟩
      have hdiag : (g 1 1 : ℝ) - g 0 0 = 0 := by simpa [hc] using hd'
      have h01 : (g 0 1 : ℝ) ≠ 0 := fun h => hpar.1 ⟨σ * g 0 0, by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [hent, hc, h, sub_eq_zero.1 hdiag]⟩
      have hv1 : v 1 = 0 := by simpa [hc, hdiag, h01] using hQ
      simp [hv1]
    · refine ⟨g 0 0 - g 1 1, 2 * g 1 0, .inr (by simpa using hc), ?_⟩
      have hsq : (2 * (g 1 0 : ℝ) * v 0 + (g 1 1 - g 0 0) * v 1) ^ 2 = 0 := by
        linear_combination 4 * (g 1 0 : ℝ) * hQ + v 1 ^ 2 * hd'
      have := pow_eq_zero_iff (two_ne_zero) |>.1 hsq
      push_cast
      linarith
  · rintro ⟨a, b, hab, hv'⟩
    let g : SL(2, ℤ) := ⟨!![1 - 4 * a * b, 4 * a ^ 2; -4 * b ^ 2, 1 + 4 * a * b], by
      rw [det_fin_two_of]
      ring⟩
    obtain ⟨γ, hγ⟩ := (hr _).2 ⟨g, ⟨⟨-(a * b), by simp [g]; ring⟩, ⟨2 * a ^ 2, by simp [g]; ring⟩,
      ⟨-2 * b ^ 2, by simp [g]; ring⟩, ⟨a * b, by simp [g]; ring⟩⟩, rfl⟩
    have h00 : (g 0 0 : ℝ) = 1 - 4 * a * b := by simp [g]
    have h01 : (g 0 1 : ℝ) = 4 * a ^ 2 := by simp [g]
    have h10 : (g 1 0 : ℝ) = -4 * b ^ 2 := by simp [g]
    have h11 : (g 1 1 : ℝ) = 1 + 4 * a * b := by simp [g]
    have hent : ∀ i j,
        (SpecialLinearGroup.map (Int.castRingHom ℝ) g : Matrix (Fin 2) (Fin 2) ℝ) i j = g i j :=
      fun i j => by simp
    refine ⟨γ, _, hγ.symm, ⟨?_, ?_⟩, ?_⟩
    · rintro ⟨r, hr⟩
      have h1 := (hent 0 1).symm.trans (congrFun (congrFun hr 0) 1).symm
      have h2 := (hent 1 0).symm.trans (congrFun (congrFun hr 1) 0).symm
      rw [h01] at h1
      rw [h10] at h2
      simp at h1 h2
      tauto
    · rw [discr_fin_two, trace_fin_two, det_fin_two, hent, hent, hent, hent, h00, h01, h10, h11]
      ring
    · rw [GarsideBaxter.Anosov.smul_mk_eq, Projectivization.mk_eq_mk_iff']
      refine ⟨1, funext fun i => ?_⟩
      rw [one_smul, mulVec, dotProduct, Fin.sum_univ_two, hent, hent]
      fin_cases i
      · show v 0 = (g 0 0 : ℝ) * v 0 + g 0 1 * v 1
        rw [h00, h01]
        linear_combination 4 * (a : ℝ) * hv'
      · show v 1 = (g 1 0 : ℝ) * v 0 + g 1 1 * v 1
        rw [h10, h11]
        linear_combination 4 * (b : ℝ) * hv'

end Representations

end FockGoncharov.PositiveSanity
