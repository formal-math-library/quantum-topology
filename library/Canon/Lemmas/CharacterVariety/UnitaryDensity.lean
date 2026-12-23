/-
Density of the unitary representations of a free group among its representations in SL₂(ℂ).
-/
import Canon.CharacterVariety.InvariantRing
import Canon.Lemmas.CharacterVariety.CoordinateRings
import Canon.Lemmas.CharacterVariety.SL2
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Unitary representations of a free group are dense

A regular function on the set of representations of a free group in `SL₂(ℂ)` which vanishes
at all representations with values in `SU(2)` is zero.  So the restriction of functions to the
unitary representations is injective on the regular functions, and the trace-function
algebras `T(Γ, SL₂(ℂ))` and `T(Γ, SU(2))` of a free group `Γ` are isomorphic by restriction.

The proof is the unitarian trick.  A regular function is a differentiable function of the
parameter along every holomorphic family of representations, and a differentiable function on
the complex line which vanishes at the real numbers is zero.  The tuples of matrices at which
all such functions vanish therefore contain the tuples of unitary matrices, are closed under
products, and contain a holomorphic family of tuples as soon as they contain its real points.
They contain the diagonal matrices `diag(exp(iz), exp(-iz))`, which are unitary for real `z`,
the real upper unipotent matrices, which are products of two rotations and a diagonal matrix,
hence all upper unipotent matrices, and then every matrix by the Iwasawa decomposition.

## Main results

* `Matrix.specialUnitaryGroup.toSpecialLinearGroup`: the inclusion of `SU(n)` in `SL(n)`.
* `CharacterVariety.exists_eq_unitary_mul_diag_mul_upper`: the Iwasawa decomposition of
  `SL₂(ℂ)`.
* `CharacterVariety.eq_zero_of_forall_unitary_eq_zero`,
  `CharacterVariety.eq_zero_of_forall_unitary_eq_zero_of_isFreeGroup`: density of the unitary
  representations of a free group.
* `CharacterVariety.unitaryRestriction`: restriction of functions to unitary representations;
  `CharacterVariety.map_unitaryRestriction_traceAlgebra`: it maps `T(Γ, SL₂(ℂ))` onto
  `T(Γ, SU(2))`, for every group `Γ`.
* `CharacterVariety.traceAlgebraUnitaryEquiv`: the isomorphism `T(Γ, SL₂(ℂ)) ≃ T(Γ, SU(2))`
  for a free group `Γ`.
-/

open Matrix

namespace Matrix.specialUnitaryGroup

variable {n : Type*} [Fintype n] [DecidableEq n] {α : Type*} [CommRing α] [StarRing α]

/-- The inclusion of the special unitary group in the special linear group. -/
def toSpecialLinearGroup : specialUnitaryGroup n α →* SpecialLinearGroup n α where
  toFun g := ⟨g.1, (mem_specialUnitaryGroup_iff.mp g.2).2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The inclusion does not change the matrix. -/
@[simp]
theorem coe_toSpecialLinearGroup (g : specialUnitaryGroup n α) :
    (toSpecialLinearGroup g : Matrix n n α) = g.1 :=
  rfl

end Matrix.specialUnitaryGroup

namespace CharacterVariety

open Complex

/-- A function on the complex line which is differentiable and vanishes at the real numbers
vanishes everywhere. -/
theorem eq_zero_of_differentiable_of_forall_real {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (h : ∀ x : ℝ, F x = 0) (z : ℂ) : F z = 0 := by
  have hfreq : ∃ᶠ w in nhdsWithin (0 : ℂ) {0}ᶜ, F w = (fun _ => (0 : ℂ)) w := by
    refine (mem_closure_ne_iff_frequently_within (s := {w | F w = 0})).1 ?_
    have ht : Filter.Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) Filter.atTop
        (nhds 0) := by
      have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have h2 := (Complex.continuous_ofReal.tendsto 0).comp h1
      rw [Complex.ofReal_zero] at h2
      exact h2
    refine mem_closure_of_tendsto ht (Filter.Eventually.of_forall fun n => ?_)
    refine ⟨h _, ?_⟩
    rw [Set.mem_singleton_iff, Complex.ofReal_eq_zero]
    positivity
  have key := AnalyticOnNhd.eq_of_frequently_eq
    (Complex.analyticOnNhd_univ_iff_differentiable.2 hF) analyticOnNhd_const hfreq
  exact congrFun key z


variable {ι : Type*}

/-- A family of tuples of matrices of `SL₂(ℂ)`, depending on a complex parameter, is
holomorphic when every matrix entry is a differentiable function of the parameter. -/
def IsHolomorphicFamily (g : ℂ → ι → SpecialLinearGroup (Fin 2) ℂ) : Prop :=
  ∀ i a b, Differentiable ℂ fun z => (g z i).1 a b

/-- Along a holomorphic family of representations of a free group, the matrix entries of the
image of every element are differentiable functions of the parameter. -/
theorem IsHolomorphicFamily.differentiable_lift {g : ℂ → ι → SpecialLinearGroup (Fin 2) ℂ}
    (hg : IsHolomorphicFamily g) (w : FreeGroup ι) (a b : Fin 2) :
    Differentiable ℂ fun z => (FreeGroup.lift (g z) w).1 a b := by
  induction w using FreeGroup.induction_on generalizing a b with
  | C1 => simp only [map_one]; exact differentiable_const _
  | of i => simpa only [FreeGroup.lift_apply_of] using hg i a b
  | inv_of i ih =>
    simp only [map_inv, SpecialLinearGroup.coe_inv, adjugate_fin_two]
    fin_cases a <;> fin_cases b
    · simpa using ih 1 1
    · simpa using (ih 0 1).neg
    · simpa using (ih 1 0).neg
    · simpa using ih 0 0
  | mul x y hx hy =>
    simp only [map_mul, SpecialLinearGroup.coe_mul, mul_apply, Fin.sum_univ_two]
    exact ((hx a 0).mul (hy 0 b)).add ((hx a 1).mul (hy 1 b))

/-- A regular function on the representations of a free group is differentiable along every
holomorphic family of representations. -/
theorem IsHolomorphicFamily.differentiable_of_mem_coordinateRing
    {g : ℂ → ι → SpecialLinearGroup (Fin 2) ℂ} (hg : IsHolomorphicFamily g)
    {f : (FreeGroup ι →* SpecialLinearGroup (Fin 2) ℂ) → ℂ}
    (hf : f ∈ coordinateRing (FreeGroup ι)) :
    Differentiable ℂ fun z => f (FreeGroup.lift (g z)) := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨⟨w, a, b⟩, rfl⟩ := hf
    exact hg.differentiable_lift w a b
  | algebraMap c => exact differentiable_const _
  | add f₁ f₂ _ _ h₁ h₂ => exact h₁.add h₂
  | mul f₁ f₂ _ _ h₁ h₂ => exact h₁.mul h₂

/-- A complex function of tuples of matrices of `SL₂(ℂ)` is holomorphic along families when it
is a differentiable function of the parameter along every holomorphic family of tuples. -/
def IsHolomorphicAlong (φ : (ι → SpecialLinearGroup (Fin 2) ℂ) → ℂ) : Prop :=
  ∀ g : ℂ → ι → SpecialLinearGroup (Fin 2) ℂ, IsHolomorphicFamily g →
    Differentiable ℂ fun z => φ (g z)

variable (ι) in
/-- The tuples of matrices of `SL₂(ℂ)` at which every function that is holomorphic along
families and vanishes at the tuples of unitary matrices vanishes. -/
def unitaryClosure : Set (ι → SpecialLinearGroup (Fin 2) ℂ) :=
  {g | ∀ φ : (ι → SpecialLinearGroup (Fin 2) ℂ) → ℂ, IsHolomorphicAlong φ →
    (∀ u : ι → specialUnitaryGroup (Fin 2) ℂ,
      φ (fun i => specialUnitaryGroup.toSpecialLinearGroup (u i)) = 0) → φ g = 0}

/-- Multiplying a holomorphic family on the left by a fixed tuple gives a holomorphic
family. -/
theorem IsHolomorphicFamily.const_mul (h : ι → SpecialLinearGroup (Fin 2) ℂ)
    {g : ℂ → ι → SpecialLinearGroup (Fin 2) ℂ} (hg : IsHolomorphicFamily g) :
    IsHolomorphicFamily fun z i => h i * g z i := by
  intro i a b
  simp only [SpecialLinearGroup.coe_mul, mul_apply, Fin.sum_univ_two]
  exact ((hg i 0 b).const_mul _).add ((hg i 1 b).const_mul _)

/-- Multiplying a holomorphic family on the right by a fixed tuple gives a holomorphic
family. -/
theorem IsHolomorphicFamily.mul_const (h : ι → SpecialLinearGroup (Fin 2) ℂ)
    {g : ℂ → ι → SpecialLinearGroup (Fin 2) ℂ} (hg : IsHolomorphicFamily g) :
    IsHolomorphicFamily fun z i => g z i * h i := by
  intro i a b
  simp only [SpecialLinearGroup.coe_mul, mul_apply, Fin.sum_univ_two]
  exact ((hg i a 0).mul_const _).add ((hg i a 1).mul_const _)

/-- The tuples of unitary matrices lie in the closure. -/
theorem unitary_mem_unitaryClosure (u : ι → specialUnitaryGroup (Fin 2) ℂ) :
    (fun i => specialUnitaryGroup.toSpecialLinearGroup (u i)) ∈ unitaryClosure ι :=
  fun _ _ h => h u

/-- The product of a tuple of unitary matrices and a tuple of the closure lies in the
closure. -/
theorem unitary_mul_mem_unitaryClosure (u : ι → specialUnitaryGroup (Fin 2) ℂ)
    {h : ι → SpecialLinearGroup (Fin 2) ℂ} (hh : h ∈ unitaryClosure ι) :
    (fun i => specialUnitaryGroup.toSpecialLinearGroup (u i) * h i) ∈ unitaryClosure ι := by
  intro φ hφ h0
  refine hh (fun g => φ fun i => specialUnitaryGroup.toSpecialLinearGroup (u i) * g i)
    (fun g hg => hφ _ (hg.const_mul _)) fun u' => ?_
  have := h0 fun i => u i * u' i
  simpa only [map_mul] using this

/-- The product of two tuples of the closure lies in the closure. -/
theorem mul_mem_unitaryClosure {g h : ι → SpecialLinearGroup (Fin 2) ℂ}
    (hg : g ∈ unitaryClosure ι) (hh : h ∈ unitaryClosure ι) :
    (fun i => g i * h i) ∈ unitaryClosure ι := by
  intro φ hφ h0
  exact hg (fun g => φ fun i => g i * h i) (fun g hg => hφ _ (hg.mul_const _))
    fun u => unitary_mul_mem_unitaryClosure u hh φ hφ h0

/-- A holomorphic family of tuples which lies in the closure at the real parameters lies in
the closure at all parameters. -/
theorem IsHolomorphicFamily.mem_unitaryClosure {g : ℂ → ι → SpecialLinearGroup (Fin 2) ℂ}
    (hg : IsHolomorphicFamily g) (h : ∀ x : ℝ, g x ∈ unitaryClosure ι) (z : ℂ) :
    g z ∈ unitaryClosure ι := by
  intro φ hφ h0
  exact eq_zero_of_differentiable_of_forall_real (hφ g hg) (fun x => h x φ hφ h0) z

/-- The element of `SU(2)` with first column `(a, b)`. -/
def unitaryOfPair (a b : ℂ) (h : a * starRingEnd ℂ a + b * starRingEnd ℂ b = 1) :
    specialUnitaryGroup (Fin 2) ℂ :=
  ⟨!![a, -starRingEnd ℂ b; b, starRingEnd ℂ a], by
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, star_apply]
      all_goals first | linear_combination h | ring1
    · rw [det_fin_two_of]
      linear_combination h⟩

/-- The matrix underlying `unitaryOfPair`. -/
theorem coe_unitaryOfPair (a b : ℂ) (h : a * starRingEnd ℂ a + b * starRingEnd ℂ b = 1) :
    (unitaryOfPair a b h).1 = !![a, -starRingEnd ℂ b; b, starRingEnd ℂ a] :=
  rfl

/-- Tuples of diagonal matrices lie in the closure: the family
`z ↦ diag(exp(i(x + zy)), exp(-i(x + zy)))` is holomorphic and unitary for real `z`. -/
theorem diag_mem_unitaryClosure (s t : ι → ℂ) (h : ∀ i, s i * t i = 1) :
    (fun i => sl2Diag (s i) (t i) (h i)) ∈ unitaryClosure ι := by
  have hs : ∀ i, s i ≠ 0 := fun i hi => by simpa [hi] using h i
  set w : ι → ℂ := fun i => -I * Complex.log (s i) with hw
  have hexp : ∀ i, Complex.exp (I * w i) = s i := fun i => by
    rw [hw, ← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul, Complex.exp_log (hs i)]
  have hinv : ∀ ζ : ℂ, Complex.exp (I * ζ) * Complex.exp (-(I * ζ)) = 1 := fun ζ => by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  let g : ℂ → ι → SpecialLinearGroup (Fin 2) ℂ := fun z i =>
    sl2Diag (Complex.exp (I * ((w i).re + z * (w i).im)))
      (Complex.exp (-(I * ((w i).re + z * (w i).im)))) (hinv _)
  have hg : IsHolomorphicFamily g := by
    intro i a b
    fin_cases a <;> fin_cases b <;> simp only [g, coe_sl2Diag] <;> simp <;> fun_prop
  have hreal : ∀ x : ℝ, g x ∈ unitaryClosure ι := by
    intro x
    have hu : ∀ θ : ℝ, Complex.exp (I * θ) * starRingEnd ℂ (Complex.exp (I * θ)) +
        (0 : ℂ) * starRingEnd ℂ 0 = 1 := fun θ => by
      rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
      simp
    have : g x = fun i => specialUnitaryGroup.toSpecialLinearGroup
        (unitaryOfPair (Complex.exp (I * ((w i).re + x * (w i).im : ℝ))) 0 (hu _)) := by
      funext i
      apply Subtype.ext
      simp only [g, coe_sl2Diag, specialUnitaryGroup.coe_toSpecialLinearGroup,
        coe_unitaryOfPair]
      rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
      push_cast
      simp
    rw [this]
    exact unitary_mem_unitaryClosure _
  have hI : g I = fun i => sl2Diag (s i) (t i) (h i) := by
    funext i
    apply Subtype.ext
    have h1 : ((w i).re : ℂ) + I * (w i).im = w i := by
      rw [mul_comm]
      exact Complex.re_add_im (w i)
    have h2 : t i = (s i)⁻¹ := eq_inv_of_mul_eq_one_right (h i)
    simp only [g, coe_sl2Diag, h1, hexp, Complex.exp_neg, h2]
  rw [← hI]
  exact hg.mem_unitaryClosure hreal I

/-- Every real number is `c / s - s / c` for a point `(c, s)` of the unit circle in the open
first quadrant. -/
theorem exists_pos_sq_add_sq_eq_one_div_sub_div (x : ℝ) :
    ∃ c s : ℝ, 0 < c ∧ 0 < s ∧ c ^ 2 + s ^ 2 = 1 ∧ c / s - s / c = x := by
  have hq : 0 < Real.sqrt (x ^ 2 + 4) := Real.sqrt_pos.2 (by positivity)
  have hq2 : Real.sqrt (x ^ 2 + 4) ^ 2 = x ^ 2 + 4 := Real.sq_sqrt (by positivity)
  set q := Real.sqrt (x ^ 2 + 4) with hqdef
  have hτ : 0 < (x + q) / 2 := by
    have : -x < q := by
      by_contra hcon
      rw [not_lt] at hcon
      nlinarith
    linarith
  set τ := (x + q) / 2 with hτdef
  have hτ2 : τ ^ 2 - x * τ - 1 = 0 := by
    rw [hτdef]
    nlinarith
  have hr : 0 < Real.sqrt (1 + τ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hr2 : Real.sqrt (1 + τ ^ 2) ^ 2 = 1 + τ ^ 2 := Real.sq_sqrt (by positivity)
  set r := Real.sqrt (1 + τ ^ 2) with hrdef
  refine ⟨τ / r, 1 / r, div_pos hτ hr, div_pos one_pos hr, ?_, ?_⟩
  · field_simp
    nlinarith
  · field_simp
    nlinarith

/-- The singular value decomposition of a real upper unipotent matrix. -/
theorem unitary_mul_diag_mul_unitary_eq_upper (c s : ℝ) (hc : 0 < c) (hs : 0 < s)
    (hcs : c ^ 2 + s ^ 2 = 1) :
    ∃ (u v : specialUnitaryGroup (Fin 2) ℂ) (a b : ℂ) (hab : a * b = 1),
      sl2Upper ((c / s - s / c : ℝ) : ℂ) =
        specialUnitaryGroup.toSpecialLinearGroup u * sl2Diag a b hab *
          specialUnitaryGroup.toSpecialLinearGroup v := by
  have hcs' : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  refine ⟨unitaryOfPair c s (by simp only [Complex.conj_ofReal]; linear_combination hcs'),
    unitaryOfPair s (-c) (by simp only [map_neg, Complex.conj_ofReal]; linear_combination hcs'),
    c / s, s / c, by field_simp, ?_⟩
  apply Subtype.ext
  simp only [SpecialLinearGroup.coe_mul, specialUnitaryGroup.coe_toSpecialLinearGroup,
    coe_unitaryOfPair, coe_sl2Diag, coe_sl2Upper, map_neg, Complex.conj_ofReal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp
  · linear_combination -hcs'
  · linear_combination (-(c : ℂ) ^ 2 + (s : ℂ) ^ 2) * hcs'
  · ring
  · linear_combination -hcs'

/-- Tuples of real upper unipotent matrices lie in the closure. -/
theorem upper_real_mem_unitaryClosure (t : ι → ℝ) :
    (fun i => sl2Upper ((t i : ℝ) : ℂ)) ∈ unitaryClosure ι := by
  choose c s hc hs hcs ht using fun i => exists_pos_sq_add_sq_eq_one_div_sub_div (t i)
  choose u v a b hab huv using fun i =>
    unitary_mul_diag_mul_unitary_eq_upper (c i) (s i) (hc i) (hs i) (hcs i)
  have : (fun i => sl2Upper ((t i : ℝ) : ℂ)) = fun i =>
      specialUnitaryGroup.toSpecialLinearGroup (u i) * sl2Diag (a i) (b i) (hab i) *
        specialUnitaryGroup.toSpecialLinearGroup (v i) := by
    funext i
    rw [← huv i, ht i]
  rw [this]
  exact mul_mem_unitaryClosure
    (mul_mem_unitaryClosure (unitary_mem_unitaryClosure u) (diag_mem_unitaryClosure a b hab))
    (unitary_mem_unitaryClosure v)

/-- Tuples of upper unipotent matrices lie in the closure: the family
`z ↦ [[1, x + zy], [0, 1]]` is holomorphic and real for real `z`. -/
theorem upper_mem_unitaryClosure (t : ι → ℂ) :
    (fun i => sl2Upper (t i)) ∈ unitaryClosure ι := by
  let g : ℂ → ι → SpecialLinearGroup (Fin 2) ℂ := fun z i =>
    sl2Upper ((t i).re + z * (t i).im)
  have hg : IsHolomorphicFamily g := by
    intro i a b
    fin_cases a <;> fin_cases b <;> simp only [g, coe_sl2Upper] <;> simp
  have hreal : ∀ x : ℝ, g x ∈ unitaryClosure ι := by
    intro x
    have : g x = fun i => sl2Upper (((t i).re + x * (t i).im : ℝ) : ℂ) := by
      funext i
      simp only [g]
      push_cast
      rfl
    rw [this]
    exact upper_real_mem_unitaryClosure _
  have hI : g I = fun i => sl2Upper (t i) := by
    funext i
    have h1 : ((t i).re : ℂ) + I * (t i).im = t i := by
      rw [mul_comm]
      exact Complex.re_add_im (t i)
    simp only [g, h1]
  rw [← hI]
  exact hg.mem_unitaryClosure hreal I

/-- The Iwasawa decomposition of `SL₂(ℂ)`: every matrix is the product of a unitary matrix, a
diagonal matrix and an upper unipotent matrix. -/
theorem exists_eq_unitary_mul_diag_mul_upper (A : SpecialLinearGroup (Fin 2) ℂ) :
    ∃ (u : specialUnitaryGroup (Fin 2) ℂ) (a b : ℂ) (hab : a * b = 1) (t : ℂ),
      A = specialUnitaryGroup.toSpecialLinearGroup u * sl2Diag a b hab * sl2Upper t := by
  have hdet := sl2_det_eq A
  set p := A.1 0 0 with hp
  set q := A.1 0 1 with hq
  set r := A.1 1 0 with hr
  set s := A.1 1 1 with hs
  have hN : 0 < Complex.normSq p + Complex.normSq r := by
    rcases eq_or_ne p 0 with h0 | h0
    · have hr0 : r ≠ 0 := by
        rintro h1
        rw [h0, h1] at hdet
        simp at hdet
      have := Complex.normSq_pos.2 hr0
      have := Complex.normSq_nonneg p
      linarith
    · have := Complex.normSq_pos.2 h0
      have := Complex.normSq_nonneg r
      linarith
  set n : ℝ := Real.sqrt (Complex.normSq p + Complex.normSq r) with hn
  have hnpos : 0 < n := Real.sqrt_pos.2 hN
  have hn2 : (n : ℂ) ^ 2 = p * starRingEnd ℂ p + r * starRingEnd ℂ r := by
    rw [Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_pow, hn, Real.sq_sqrt hN.le]
    push_cast
    rfl
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hnpos.ne'
  refine ⟨unitaryOfPair (p / n) (r / n) ?_, n, 1 / n, by field_simp,
    (starRingEnd ℂ p * q + starRingEnd ℂ r * s) / (n : ℂ) ^ 2, ?_⟩
  · simp only [map_div₀, Complex.conj_ofReal]
    field_simp
    linear_combination -hn2
  · apply Subtype.ext
    simp only [SpecialLinearGroup.coe_mul, specialUnitaryGroup.coe_toSpecialLinearGroup,
      coe_unitaryOfPair, coe_sl2Diag, coe_sl2Upper, map_div₀, Complex.conj_ofReal]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp
    · rfl
    · linear_combination q * hn2 - starRingEnd ℂ r * hdet
    · rfl
    · linear_combination s * hn2 + starRingEnd ℂ p * hdet

/-- Every tuple of matrices of `SL₂(ℂ)` lies in the closure of the unitary tuples. -/
theorem mem_unitaryClosure (g : ι → SpecialLinearGroup (Fin 2) ℂ) : g ∈ unitaryClosure ι := by
  choose u a b hab t hg using fun i => exists_eq_unitary_mul_diag_mul_upper (g i)
  have : g = fun i => specialUnitaryGroup.toSpecialLinearGroup (u i) *
      sl2Diag (a i) (b i) (hab i) * sl2Upper (t i) := funext hg
  rw [this]
  exact mul_mem_unitaryClosure
    (mul_mem_unitaryClosure (unitary_mem_unitaryClosure u) (diag_mem_unitaryClosure a b hab))
    (upper_mem_unitaryClosure t)

/-- **Density of the unitary representations of a free group.**  A regular function on the
set of representations of a free group in `SL₂(ℂ)` which vanishes at the representations with
values in `SU(2)` vanishes everywhere. -/
theorem eq_zero_of_forall_unitary_eq_zero
    {f : (FreeGroup ι →* SpecialLinearGroup (Fin 2) ℂ) → ℂ}
    (hf : f ∈ coordinateRing (FreeGroup ι))
    (h : ∀ ρ : FreeGroup ι →* specialUnitaryGroup (Fin 2) ℂ,
      f (specialUnitaryGroup.toSpecialLinearGroup.comp ρ) = 0) : f = 0 := by
  funext ρ
  have hρ : FreeGroup.lift (fun i => ρ (FreeGroup.of i)) = ρ :=
    FreeGroup.ext_hom _ _ fun i => by simp
  have key := mem_unitaryClosure (fun i => ρ (FreeGroup.of i)) (fun g => f (FreeGroup.lift g))
    (fun g hg => hg.differentiable_of_mem_coordinateRing hf) fun u => ?_
  · rw [hρ] at key
    exact key
  · have hu : FreeGroup.lift (fun i => specialUnitaryGroup.toSpecialLinearGroup (u i)) =
        specialUnitaryGroup.toSpecialLinearGroup.comp (FreeGroup.lift u) :=
      FreeGroup.ext_hom _ _ fun i => by simp
    rw [hu]
    exact h _

variable {Γ Γ' : Type*} [Group Γ] [Group Γ']

/-- The pull-back of a regular function on the representations of a group along a
homomorphism of groups is a regular function. -/
theorem comp_mem_coordinateRing (e : Γ' →* Γ)
    {f : (Γ' →* SpecialLinearGroup (Fin 2) ℂ) → ℂ} (hf : f ∈ coordinateRing Γ') :
    (fun ρ : Γ →* SpecialLinearGroup (Fin 2) ℂ => f (ρ.comp e)) ∈ coordinateRing Γ := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨⟨w, a, b⟩, rfl⟩ := hf
    exact entry_mem_coordinateRing (e w) a b
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add f₁ f₂ _ _ h₁ h₂ => exact add_mem h₁ h₂
  | mul f₁ f₂ _ _ h₁ h₂ => exact mul_mem h₁ h₂

/-- **Density of the unitary representations of a free group.**  A regular function on the
set of representations of a free group in `SL₂(ℂ)` which vanishes at the representations with
values in `SU(2)` vanishes everywhere. -/
theorem eq_zero_of_forall_unitary_eq_zero_of_isFreeGroup [IsFreeGroup Γ]
    {f : (Γ →* SpecialLinearGroup (Fin 2) ℂ) → ℂ} (hf : f ∈ coordinateRing Γ)
    (h : ∀ ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ,
      f (specialUnitaryGroup.toSpecialLinearGroup.comp ρ) = 0) : f = 0 := by
  let e : Γ ≃* FreeGroup (IsFreeGroup.Generators Γ) := IsFreeGroup.toFreeGroup Γ
  have key := eq_zero_of_forall_unitary_eq_zero
    (comp_mem_coordinateRing e.toMonoidHom hf) fun ρ => h (ρ.comp e.toMonoidHom)
  funext ρ
  have hρ : (ρ.comp e.symm.toMonoidHom).comp e.toMonoidHom = ρ := by
    ext γ
    simp
  have := congrFun key (ρ.comp e.symm.toMonoidHom)
  rw [hρ] at this
  exact this

variable (Γ) in
/-- Restriction of the complex functions on the set of representations in `SL₂(ℂ)` to the
representations with values in `SU(2)`. -/
def unitaryRestriction :
    ((Γ →* SpecialLinearGroup (Fin 2) ℂ) → ℂ) →ₐ[ℂ]
      ((Γ →* specialUnitaryGroup (Fin 2) ℂ) → ℂ) :=
  AlgHom.pi fun ρ => Pi.evalAlgHom ℂ _ (specialUnitaryGroup.toSpecialLinearGroup.comp ρ)

/-- The value of a restricted function at a unitary representation. -/
@[simp]
theorem unitaryRestriction_apply (f : (Γ →* SpecialLinearGroup (Fin 2) ℂ) → ℂ)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    unitaryRestriction Γ f ρ = f (specialUnitaryGroup.toSpecialLinearGroup.comp ρ) :=
  rfl

variable (Γ) in
/-- Restriction to the unitary representations carries the trace-function algebra of
`SL₂(ℂ)` onto the trace-function algebra of `SU(2)`. -/
theorem map_unitaryRestriction_traceAlgebra :
    (traceAlgebra (SpecialLinearGroup.coeMonoidHom (ι := Fin 2) (R := ℂ)) Γ).map
        (unitaryRestriction Γ) =
      traceAlgebra (specialUnitaryGroup (Fin 2) ℂ).subtype Γ := by
  rw [traceAlgebra, AlgHom.map_adjoin, ← Set.range_comp]
  rfl

variable (Γ) in
/-- For a free group, restriction to the unitary representations is injective on the ring of
regular functions on the representations in `SL₂(ℂ)`. -/
theorem injOn_unitaryRestriction_coordinateRing [IsFreeGroup Γ] :
    Set.InjOn (unitaryRestriction Γ) (coordinateRing Γ) := by
  intro f hf g hg hfg
  have h := eq_zero_of_forall_unitary_eq_zero_of_isFreeGroup (sub_mem hf hg) fun ρ => by
    have := congrFun hfg ρ
    simp only [unitaryRestriction_apply] at this
    simp [this]
  exact sub_eq_zero.1 h

variable (Γ) in
/-- For a free group, restriction to the unitary representations is injective on the
trace-function algebra of `SL₂(ℂ)`. -/
theorem injOn_unitaryRestriction_traceAlgebra [IsFreeGroup Γ] :
    Set.InjOn (unitaryRestriction Γ)
      (traceAlgebra (SpecialLinearGroup.coeMonoidHom (ι := Fin 2) (R := ℂ)) Γ) :=
  (injOn_unitaryRestriction_coordinateRing Γ).mono fun _ hf =>
    (traceAlgebra_le_invariantRing hf).1

variable (Γ) in
/-- For a free group `Γ`, the trace-function algebras of `SL₂(ℂ)` and of `SU(2)` are
isomorphic: restriction to the unitary representations is an isomorphism of algebras
`T(Γ, SL₂(ℂ)) ≃ T(Γ, SU(2))`. -/
noncomputable def traceAlgebraUnitaryEquiv [IsFreeGroup Γ] :
    traceAlgebra (SpecialLinearGroup.coeMonoidHom (ι := Fin 2) (R := ℂ)) Γ ≃ₐ[ℂ]
      traceAlgebra (specialUnitaryGroup (Fin 2) ℂ).subtype Γ :=
  AlgEquiv.ofBijective
    (((unitaryRestriction Γ).comp (Subalgebra.val _)).codRestrict _ fun f => by
      rw [← map_unitaryRestriction_traceAlgebra]
      exact ⟨f.1, f.2, rfl⟩)
    ⟨fun f g hfg => Subtype.ext
        (injOn_unitaryRestriction_traceAlgebra Γ f.2 g.2 (congrArg Subtype.val hfg)),
      fun g => by
        have hg : (g : (Γ →* specialUnitaryGroup (Fin 2) ℂ) → ℂ) ∈
            (traceAlgebra (SpecialLinearGroup.coeMonoidHom (ι := Fin 2) (R := ℂ)) Γ).map
              (unitaryRestriction Γ) :=
          (map_unitaryRestriction_traceAlgebra Γ).symm ▸ g.2
        obtain ⟨f, hf, hfg⟩ := hg
        exact ⟨⟨f, hf⟩, Subtype.ext hfg⟩⟩

/-- The isomorphism `T(Γ, SL₂(ℂ)) ≃ T(Γ, SU(2))` sends the trace function of `γ` to the trace
function of `γ`. -/
theorem traceAlgebraUnitaryEquiv_traceFun [IsFreeGroup Γ] (γ : Γ) :
    (traceAlgebraUnitaryEquiv Γ
        ⟨traceFun (SpecialLinearGroup.coeMonoidHom (ι := Fin 2) (R := ℂ)) γ,
          traceFun_mem_traceAlgebra _ γ⟩ : (Γ →* specialUnitaryGroup (Fin 2) ℂ) → ℂ) =
      traceFun (specialUnitaryGroup (Fin 2) ℂ).subtype γ :=
  rfl

end CharacterVariety
