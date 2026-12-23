/-
Half-densities on a line and its dual, given by power series in the coordinate.
-/
import Canon.FieldTheory.BVBFV.BVPushforward.Witnesses.LineFunction
import Canon.FieldTheory.BVBFV.BVPushforward.Witnesses.QuadraticFibre
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.RingTheory.LaurentSeries

/-!
# Half-densities on a line and its dual

On a line with coordinate `x` of degree zero and its dual, a power series `φ` gives the half-density
`√(dx dξ) φ(x)`.  The quadratic weights `exp (i a x² / 2ħ)` are such series.
-/

noncomputable section

namespace BVBFV.BVPushforwardSanity

open Module Filter PowerSeries
open OddSymplecticSanity (pair form standard)
open GaussianPushforwardSanity (zeroLine)
open Supplements.QuadraticFibre (Zero zeroMap)

/-! ### Vectors of the pair -/

/-- A vector of the pair in degree zero or minus one is a multiple of the unit vector. -/
theorem exists_eq_const {g : ℤ} (x : pair g) (hg : g = 0 ∨ g = -1) : ∃ c : ℝ, x = fun _ => c := by
  have h1 : OddSymplecticSanity.dim g = 1 := if_pos hg
  have : Subsingleton (Fin (OddSymplecticSanity.dim g)) := by rw [h1]; infer_instance
  exact ⟨x ⟨0, by omega⟩, funext fun i => congrArg x (Subsingleton.elim _ _)⟩

/-- The pairing of two constant vectors. -/
theorem form_const {g h : ℤ} (hgh : g + h = -1) (hg : g = 0 ∨ g = -1) (c d : ℝ) :
    form g h (fun _ => c) (fun _ => d) = c * d := by
  have h1 : OddSymplecticSanity.dim g = 1 := if_pos hg
  have h2 : OddSymplecticSanity.dim h = 1 := if_pos (by omega)
  simp [form, hgh, h1, h2]

/-- The determinant of a multiple of the standard basis. -/
theorem det_standard_const {g : ℤ} (hg : g = 0 ∨ g = -1)
    {v : Basis (Fin (finrank ℝ (pair g))) ℝ (pair g)} {c : ℝ} (hv : ∀ i, v i = fun _ => c) :
    (standard g).det v = c := by
  have h1 : OddSymplecticSanity.dim g = 1 := if_pos hg
  have hf : finrank ℝ (pair g) = 1 := (finrank_fin_fun ℝ).trans h1
  let : Unique (Fin (finrank ℝ (pair g))) := by rw [hf]; infer_instance
  have e : v default = c • standard g default := by
    rw [hv, Supplements.QuadraticFibre.standard_apply]
    funext j
    simp
  rw [Basis.det_apply, Matrix.det_unique, Basis.toMatrix_apply, e, map_smul, Finsupp.smul_apply,
    Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]

/-- The unit vector of the line and a vector of degree minus one, with a basis made of both. -/
theorem lineFrame {d : ℝ} {v : GradedBasis pair}
    (hv : ∀ k i, v k i = fun _ => if k = -1 then d else 1) (u : GradedBasis Zero) :
    (∀ k, Submodule.span ℝ {x : pair k | ∃ _ : Fin 1, (⟨0, fun _ => 1⟩ : Σ g, pair g) = ⟨k, x⟩} =
      zeroLine k) ∧
    ∀ k x, x ∈ Set.range (v k) ↔ (∃ i, x = zeroMap k (u k i)) ∨
      (∃ _ : Fin 1, (⟨0, fun _ => 1⟩ : Σ g, pair g) = ⟨k, x⟩) ∨
        ∃ _ : Fin 1, (⟨-1, fun _ => d⟩ : Σ g, pair g) = ⟨k, x⟩ := by
  refine ⟨fun k => ?_, fun k x => ?_⟩
  · by_cases hk : k = 0
    · subst hk
      refine le_antisymm le_top fun x _ => ?_
      obtain ⟨c, rfl⟩ := exists_eq_const x (Or.inl rfl)
      rw [show (fun _ => c : pair 0) = c • (fun _ => 1 : pair 0) from
        funext fun _ => (mul_one c).symm]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    · rw [zeroLine, if_neg hk, Submodule.span_eq_bot]
      rintro x ⟨r, hr⟩
      exact absurd (congrArg Sigma.fst hr).symm hk
  · constructor
    · rintro ⟨i, rfl⟩
      rw [hv]
      by_cases hk : k = 0
      · subst hk
        exact Or.inr (Or.inl ⟨0, rfl⟩)
      · by_cases hk' : k = -1
        · subst hk'
          exact Or.inr (Or.inr ⟨0, rfl⟩)
        · exact (Fin.cast ((finrank_fin_fun ℝ).trans (if_neg (not_or.2 ⟨hk, hk'⟩))) i).elim0
    · rintro (⟨i, -⟩ | ⟨r, hr⟩ | ⟨r, hr⟩)
      · exact (Fin.cast Module.finrank_zero_of_subsingleton i).elim0
      all_goals
        obtain ⟨rfl, hx⟩ := Sigma.mk.inj_iff.1 hr
        obtain rfl := eq_of_heq hx
        exact ⟨⟨0, by rw [finrank_fin_fun]; exact Nat.one_pos⟩, hv _ _⟩

/-! ### The coordinate -/

/-- The coordinate of degree zero on the pair. -/
def height {B : GradedSpace.{0}} : ((GradedSpace.ofDegrees pair).prod B).Point → ℝ
  | ⟨Sum.inl g, v⟩ => if g.down = 0 then ∑ i, (show pair g.down from v) i else 0
  | ⟨Sum.inr _, _⟩ => 0

/-- The coordinate on the line. -/
def lineHeight {W : GradedSpace.{0}} {deg : Fin 1 → ℤ} : (W.prod (lineSpace deg)).Point → ℝ
  | ⟨Sum.inl _, _⟩ => 0
  | ⟨Sum.inr _, t⟩ => (show ℝ from t)

section Coordinate

variable {B W : GradedSpace.{0}}

/-- The coordinate has degree zero. -/
theorem degree_of_height_ne (x : ((GradedSpace.ofDegrees pair).prod B).Point) (hx : height x ≠ 0) :
    ((GradedSpace.ofDegrees pair).prod B).degree x.1 = 0 := by
  obtain ⟨⟨g⟩ | i, v⟩ := x
  · by_contra hg
    exact hx (if_neg hg)
  · exact absurd rfl hx

/-- The coordinate is linear. -/
theorem height_linear : (∀ i v w, height (B := B) ⟨i, v + w⟩ = height ⟨i, v⟩ + height ⟨i, w⟩) ∧
    ∀ i (c : ℝ) v, height (B := B) ⟨i, c • v⟩ = c * height ⟨i, v⟩ := by
  refine ⟨fun i v w => ?_, fun i c v => ?_⟩
  · match i with
    | Sum.inl ⟨g⟩ =>
      by_cases hg : g = 0
      · simp only [height, hg, if_true]
        exact Finset.sum_add_distrib
      · simp [height, hg]
    | Sum.inr _ => exact (add_zero _).symm
  · match i with
    | Sum.inl ⟨g⟩ =>
      by_cases hg : g = 0
      · simp only [height, hg, if_true]
        exact (Finset.mul_sum _ _ _).symm
      · simp [height, hg]
    | Sum.inr _ => exact (mul_zero _).symm

/-- The coordinate on the line has the degree of the line. -/
theorem degree_of_lineHeight_ne {deg : Fin 1 → ℤ} (hd : deg 0 = 0)
    (x : (W.prod (lineSpace deg)).Point) (hx : lineHeight x ≠ 0) :
    (W.prod (lineSpace deg)).degree x.1 = 0 := by
  obtain ⟨i | r, v⟩ := x
  · exact absurd rfl hx
  · exact (congrArg deg (Subsingleton.elim (α := Fin 1) r 0)).trans hd

/-- The coordinate on the line is linear. -/
theorem lineHeight_linear {deg : Fin 1 → ℤ} :
    (∀ i v w, lineHeight (W := W) (deg := deg) ⟨i, v + w⟩ = lineHeight ⟨i, v⟩ + lineHeight ⟨i, w⟩) ∧
    ∀ i (c : ℝ) v, lineHeight (W := W) (deg := deg) ⟨i, c • v⟩ = c * lineHeight ⟨i, v⟩ := by
  refine ⟨?_, ?_⟩ <;> rintro (i | r)
  · exact fun _ _ => (add_zero _).symm
  · exact fun _ _ => rfl
  · exact fun _ _ => (mul_zero _).symm
  · exact fun _ _ => rfl

end Coordinate

section Restriction

variable {V V₀ : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  [∀ g, AddCommGroup (V₀ g)] [∀ g, Module ℝ (V₀ g)] {B : GradedSpace.{0}}

/-- The image of a point of `V₀ × B` times the lines of the vectors `e r` in `V × B`. -/
def fibrePoint (Φ : ∀ g, V₀ g →ₗ[ℝ] V g) {m : ℕ} (e : Fin m → Σ g, V g) :
    (((GradedSpace.ofDegrees V₀).prod B).prod (lineSpace fun r => (e r).1)).Point →
      ((GradedSpace.ofDegrees V).prod B).Point
  | ⟨Sum.inl (Sum.inl g), x⟩ => ⟨Sum.inl g, Φ g.down x⟩
  | ⟨Sum.inl (Sum.inr i), x⟩ => ⟨Sum.inr i, x⟩
  | ⟨Sum.inr r, t⟩ => ⟨Sum.inl ⟨(e r).1⟩, (show ℝ from t) • (e r).2⟩

/-- The coordinate of the image of a point in a frame. -/
theorem height_fibrePoint (c : ℝ) {e : Fin 1 → Σ g, pair g} (he : ∀ r, e r = ⟨0, fun _ => c⟩)
    (x : (((GradedSpace.ofDegrees Zero).prod B).prod (lineSpace fun r => (e r).1)).Point) :
    height (fibrePoint zeroMap e x) = c * lineHeight x := by
  obtain rfl := funext he
  match x with
  | ⟨Sum.inl (Sum.inl ⟨g⟩), x⟩ =>
    refine Eq.trans ?_ (mul_zero c).symm
    by_cases hg : g = 0
    · exact (if_pos hg).trans (Finset.sum_eq_zero fun _ _ => rfl)
    · exact if_neg hg
  | ⟨Sum.inl (Sum.inr i), x⟩ => exact (mul_zero c).symm
  | ⟨Sum.inr r, t⟩ =>
    show (if (0 : ℤ) = 0 then ∑ _ : Fin 1, (show ℝ from t) * c else 0) = c * (show ℝ from t)
    rw [if_pos rfl, Fin.sum_univ_one]
    exact mul_comm (show ℝ from t) c

end Restriction

/-! ### Exponential series -/

section Series

variable {K : Type*} [Field K] [Algebra ℂ K]

/-- The series `exp (κ x² / 2)`. -/
def weightSeries (κ : K) : PowerSeries K :=
  mk fun n => if Even n then (κ / 2) ^ (n / 2) / ((n / 2).factorial : K) else 0

/-- The characteristic is zero. -/
theorem charZero (K : Type*) [Field K] [Algebra ℂ K] : CharZero K :=
  charZero_of_injective_algebraMap (algebraMap ℂ K).injective

/-- The derivative of the weight. -/
theorem derivative_weightSeries (κ : K) :
    derivative K (weightSeries κ) = C κ * X * weightSeries κ := by
  have := charZero K
  ext n
  rw [coeff_derivative, mul_assoc, coeff_C_mul, weightSeries]
  obtain _ | n := n
  · simp
  rw [coeff_succ_X_mul, coeff_mk, coeff_mk]
  by_cases hn : Even n
  · obtain ⟨j, rfl⟩ := hn
    have h1 : (j + j + 1 + 1) / 2 = j + 1 := by omega
    have h2 : (j + j) / 2 = j := by omega
    have h3 : ((j.factorial : ℕ) : K) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
    have h4 : ((j : K) + 1) ≠ 0 := by exact_mod_cast j.succ_ne_zero
    rw [if_pos ⟨j + 1, by omega⟩, if_pos ⟨j, rfl⟩, h1, h2, Nat.factorial_succ]
    push_cast
    field_simp
    ring
  · rw [if_neg hn, if_neg (by rwa [Nat.even_add_one, Nat.even_add_one, not_not]), zero_mul,
      mul_zero]

omit [Algebra ℂ K] in
/-- The weight in another coordinate. -/
theorem rescale_weightSeries (κ c : K) :
    rescale c (weightSeries κ) = weightSeries (c ^ 2 * κ) := by
  ext n
  rw [coeff_rescale, weightSeries, weightSeries, coeff_mk, coeff_mk]
  by_cases hn : Even n
  · obtain ⟨j, rfl⟩ := hn
    have h2 : (j + j) / 2 = j := by omega
    rw [if_pos ⟨j, rfl⟩, if_pos ⟨j, rfl⟩, h2, ← two_mul, pow_mul]
    ring
  · rw [if_neg hn, if_neg hn, mul_zero]

/-- A constant factor of a function of a coordinate. -/
theorem ofCoordinate_C_mul {W : GradedSpace.{0}} (h : W.Point → ℝ) (a : K) (φ : PowerSeries K)
    (l : List W.Point) : ofCoordinate h (C a * φ) l = a * ofCoordinate h φ l := by
  simp only [ofCoordinate, coeff_C_mul, Algebra.smul_def]
  ring

/-- The weight is invertible. -/
theorem weightSeries_neg_mul (κ : K) : weightSeries (-κ) * weightSeries κ = 1 := by
  have := charZero K
  refine PowerSeries.derivative.ext ?_ (by simp [weightSeries])
  rw [Derivation.leibniz, derivative_weightSeries, derivative_weightSeries, smul_eq_mul,
    smul_eq_mul, map_neg, PowerSeries.derivative_one]
  ring

/-- Weights multiply. -/
theorem weightSeries_add (κ κ' : K) : weightSeries (κ + κ') = weightSeries κ * weightSeries κ' := by
  have := charZero K
  have h : weightSeries (κ + κ') * (weightSeries (-κ) * weightSeries (-κ')) = 1 := by
    refine PowerSeries.derivative.ext ?_ (by simp [weightSeries])
    rw [Derivation.leibniz, Derivation.leibniz, derivative_weightSeries, derivative_weightSeries,
      derivative_weightSeries, PowerSeries.derivative_one]
    simp only [smul_eq_mul, map_neg, map_add]
    ring
  calc weightSeries (κ + κ') = weightSeries (κ + κ') * ((weightSeries (-κ) * weightSeries κ) *
      (weightSeries (-κ') * weightSeries κ')) := by
        rw [weightSeries_neg_mul, weightSeries_neg_mul, mul_one, mul_one]
    _ = _ := by linear_combination (weightSeries κ * weightSeries κ') * h

/-- The exponential of one quadratic function as that of another times a factor. -/
theorem weightSeries_split (a a' : ℝ) (s : K) :
    weightSeries (algebraMap ℂ K (a * Complex.I) * (s ^ 2)⁻¹) =
      weightSeries (algebraMap ℂ K (a' * Complex.I) * (s ^ 2)⁻¹) *
        weightSeries (algebraMap ℂ K ((a - a' : ℝ) * Complex.I) * (s ^ 2)⁻¹) := by
  rw [← weightSeries_add, ← add_mul, ← map_add, ← add_mul, ← Complex.ofReal_add, add_sub_cancel]

/-- The series `exp (κ x³ / 6)`. -/
def cubicSeries (κ : K) : PowerSeries K :=
  PowerSeries.mk fun n => if 3 ∣ n then (κ / 6) ^ (n / 3) / ((n / 3).factorial : K) else 0

/-- Its derivative. -/
theorem derivative_cubicSeries (κ : K) : PowerSeries.derivative K (cubicSeries κ) =
    PowerSeries.C (κ / 2) * PowerSeries.X ^ 2 * cubicSeries κ := by
  have := charZero K
  ext n
  rw [PowerSeries.coeff_derivative, mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul', cubicSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  by_cases hn : 3 ∣ n + 1
  · obtain ⟨j, hj⟩ := hn
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    obtain rfl : n = 3 * j + 2 := by omega
    have h1 : (3 * j + 2 + 1) / 3 = j + 1 := by omega
    have h2 : (3 * j + 2 - 2) / 3 = j := by omega
    have h3 : ((j.factorial : ℕ) : K) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
    have h4 : ((j : K) + 1) ≠ 0 := by exact_mod_cast j.succ_ne_zero
    rw [if_pos ⟨j + 1, by omega⟩, if_pos (by omega), if_pos ⟨j, by omega⟩, h1, h2,
      Nat.factorial_succ]
    push_cast
    field_simp
    ring
  · rw [if_neg hn, zero_mul]
    split_ifs with h1 h2
    · omega
    · simp
    · simp

/-- Contractions of a function on the line with a multiple of its coordinate vector. -/
theorem iterate_contraction_line {deg : Fin 1 → ℤ} {W : GradedSpace.{0}} {c : K}
    {p : (W.prod (lineSpace deg)).Point} (hp : lineHeight p = 1)
    {T : (List (W.prod (lineSpace deg)).Point → K) → List (W.prod (lineSpace deg)).Point → K}
    (hT : ∀ g l, T g l = c * g (p :: p :: l)) (ψ : PowerSeries K) (k : ℕ) :
    T^[k] (ofCoordinate lineHeight ψ) =
      ofCoordinate lineHeight (C (c ^ k) * (derivative K)^[2 * k] ψ) := by
  have e : ∀ (φ : PowerSeries K) (l : List (W.prod (lineSpace deg)).Point),
      ofCoordinate lineHeight φ (p :: l) = ofCoordinate lineHeight (derivative K φ) l := by
    intro φ l
    have h := congrFun (insertion_ofCoordinate lineHeight φ p) l
    rwa [insertion, hp, map_one, one_smul] at h
  have hD : ∀ (a : K) (φ : PowerSeries K), derivative K (C a * φ) = C a * derivative K φ :=
    fun a φ => by rw [Derivation.leibniz, derivative_C, smul_zero, add_zero, smul_eq_mul]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    funext l
    rw [hT, e, e, hD, hD, ofCoordinate_C_mul, ofCoordinate_C_mul, pow_succ', mul_assoc,
      show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Function.iterate_succ_apply',
      Function.iterate_succ_apply']

end Series

/-! ### Half-densities -/

section Line

variable {K : Type*} [Field K] [Algebra ℂ K] {B : GradedSpace.{0}}

/-- The half-density `√(dx dξ) φ(x)` for a power series `φ`. -/
def lineDensity (φ : PowerSeries K) (v : GradedBasis pair) :
    List ((GradedSpace.ofDegrees pair).prod B).Point → K :=
  (|berezinian standard v| ^ (1 / 2 : ℝ)) • ofCoordinate height φ

/-- It is a formal function. -/
theorem lineDensity_mem (φ : PowerSeries K) (v : GradedBasis pair) :
    lineDensity (B := B) φ v ∈ formalFunctions _ K := by
  have h := Submodule.smul_mem _ (algebraMap ℝ K (|berezinian standard v| ^ (1 / 2 : ℝ)))
    (ofCoordinate_mem (degree_of_height_ne (B := B)) height_linear.1 height_linear.2 φ)
  rwa [algebraMap_smul] at h

/-- It is a half-density. -/
theorem isHalfDensity_lineDensity (φ : PowerSeries K) : IsHalfDensity (lineDensity (B := B) φ) := by
  intro v w
  rw [lineDensity, lineDensity, smul_smul]
  exact congrArg (· • _) (OddSymplecticSanity.isHalfDensity_sqrt v w)

/-- **The restriction of a half-density to the line**, in the coordinate of the vector `c`. -/
theorem comap_lineDensity {c : ℝ} {A : GradedLinearMap
      (((GradedSpace.ofDegrees Zero).prod B).prod (lineSpace fun _ : Fin 1 => 0))
      ((GradedSpace.ofDegrees pair).prod B) 0}
    (hA : ∀ x (g : ((GradedSpace.ofDegrees pair).prod B).Point → K), (∀ i, g ⟨i, 0⟩ = 0) →
      A.sumImage x g = g (fibrePoint zeroMap (fun _ : Fin 1 => ⟨0, fun _ => c⟩) x))
    (φ : PowerSeries K) (v : GradedBasis pair) : A.comap (lineDensity (B := B) φ v) =
      ofCoordinate lineHeight (C (algebraMap ℝ K (|berezinian standard v| ^ (1 / 2 : ℝ))) *
        rescale (algebraMap ℝ K c) φ) := by
  funext l
  rw [comap_eq_of_sumImage hA (lineDensity_mem φ v), lineDensity, ofCoordinate_C_mul]
  have h2 : ((l.map (fibrePoint zeroMap fun _ : Fin 1 => ⟨0, fun _ => c⟩)).map height).prod =
      c ^ l.length * (l.map lineHeight).prod := by
    induction l with
    | nil => simp
    | cons x l ih =>
      rw [List.map_cons, List.map_cons, List.prod_cons, ih, height_fibrePoint c fun _ => rfl,
        List.map_cons, List.prod_cons, List.length_cons, pow_succ']
      ring
  rw [Pi.smul_apply, Algebra.smul_def, ofCoordinate, ofCoordinate, h2, List.length_map,
    coeff_rescale, Algebra.smul_def, Algebra.smul_def, map_mul, map_pow]
  ring

/-- The Gaussian weight on the line. -/
theorem exponential_lineQuadratic {W : GradedSpace.{0}} {deg : Fin 1 → ℤ} (hd : deg 0 = 0)
    (q : Matrix (Fin 1) (Fin 1) ℝ) (z : K) (h0 : lineQuadratic deg q Complex.I W [] • z = 0) :
    exponential (fun l => lineQuadratic deg q Complex.I W l • z) h0 =
      ofCoordinate lineHeight (weightSeries (algebraMap ℂ K (q 0 0 * Complex.I) * z)) := by
  have := charZero K
  set κ : K := algebraMap ℂ K (q 0 0 * Complex.I) * z with hκ
  have h1 : (fun l => lineQuadratic deg q Complex.I W l • z) =
      ofCoordinate lineHeight (PowerSeries.monomial 2 (κ / 2)) := by
    funext l
    by_cases hl : l.length = 2
    · obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 hl
      rw [ofCoordinate, hl, PowerSeries.coeff_monomial_same, List.map_cons, List.map_cons,
        List.map_nil, List.prod_cons, List.prod_cons, List.prod_nil, mul_one]
      match x, y with
      | ⟨Sum.inl _, _⟩, _ =>
        exact (zero_smul ℂ _).trans ((congrArg (· • _) (zero_mul _)).trans (zero_smul ℝ _)).symm
      | ⟨Sum.inr _, _⟩, ⟨Sum.inl _, _⟩ =>
        exact (zero_smul ℂ _).trans ((congrArg (· • _) (mul_zero _)).trans (zero_smul ℝ _)).symm
      | ⟨Sum.inr r, x⟩, ⟨Sum.inr t, y⟩ =>
        obtain rfl : r = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        obtain rfl : t = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        have h2 : ∀ x y : ℝ, (Complex.I * ((x * y * q 0 0 : ℝ) : ℂ)) • z =
            (x * y) • ((2 : ℕ).factorial * (κ / 2)) := fun x y => by
          rw [show (((2 : ℕ).factorial : ℕ) : K) = 2 by norm_num, mul_div_cancel₀ _ two_ne_zero, hκ,
            Algebra.smul_def, Algebra.smul_def,
            show algebraMap ℝ K (x * y) = algebraMap ℂ K ((x * y : ℝ) : ℂ) from rfl, ← mul_assoc,
            ← map_mul]
          congr 2
          push_cast
          ring
        exact h2 x y
    · rw [lineQuadratic_of_length_ne _ l hl, zero_smul, ofCoordinate, PowerSeries.coeff_monomial,
        if_neg hl, mul_zero, smul_zero]
  rw [exponential_eq_exp, h1]
  refine exp_ofCoordinate (degree_of_lineHeight_ne hd) (by simp [weightSeries]) ?_
  rw [derivative_weightSeries]
  congr 1
  ext n
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_monomial,
    PowerSeries.coeff_X]
  by_cases hn : n = 1
  · subst hn
    norm_num
  · rw [if_neg hn, if_neg (by omega), mul_zero, zero_mul]

/-- The Gaussian weight times a function on the line. -/
theorem exponential_mul_ofCoordinate {W : GradedSpace.{0}} {deg : Fin 1 → ℤ} (hd : deg 0 = 0)
    (q : Matrix (Fin 1) (Fin 1) ℝ) (z : K) (h0 : lineQuadratic deg q Complex.I W [] • z = 0)
    (ψ : PowerSeries K) :
    mul (exponential (fun l => lineQuadratic deg q Complex.I W l • z) h0)
        (ofCoordinate lineHeight ψ) =
      ofCoordinate lineHeight (weightSeries (algebraMap ℂ K (q 0 0 * Complex.I) * z) * ψ) := by
  rw [exponential_lineQuadratic hd, mul_ofCoordinate (degree_of_lineHeight_ne hd)]

/-- A factor beside the weight is determined by the product. -/
theorem eq_of_exponential_mul_eq {W : GradedSpace.{0}} {deg : Fin 1 → ℤ} (hd : deg 0 = 0)
    {q : Matrix (Fin 1) (Fin 1) ℝ} {z : K} {h0 : lineQuadratic deg q Complex.I W [] • z = 0}
    {g g' : List (W.prod (lineSpace deg)).Point → K}
    (h : mul (exponential (fun l => lineQuadratic deg q Complex.I W l • z) h0) g =
      mul (exponential (fun l => lineQuadratic deg q Complex.I W l • z) h0) g') : g = g' := by
  have h1 : ofCoordinate (lineHeight (W := W) (deg := deg)) (1 : PowerSeries K) = one := by
    funext l
    obtain _ | ⟨x, l⟩ := l
    · simp [ofCoordinate, one]
    · simp [ofCoordinate, one, PowerSeries.coeff_one]
  rw [exponential_lineQuadratic hd] at h
  have h2 := congrArg (mul (ofCoordinate lineHeight
    (weightSeries (-(algebraMap ℂ K (q 0 0 * Complex.I) * z))))) h
  rwa [← mul_assoc', ← mul_assoc', mul_ofCoordinate (degree_of_lineHeight_ne hd),
    weightSeries_neg_mul, h1, one_mul', one_mul'] at h2

end Line

/-! ### Convergent series -/

/-- A power series is the sum of its monomials in the field of Laurent series. -/
theorem hasSum_monomials (F : PowerSeries ℂ) :
    HasSum (fun n : ℕ => HahnSeries.single (n : ℤ) (PowerSeries.coeff n F))
      (F : LaurentSeries ℂ) := by
  rw [HasSum, tendsto_def]
  intro U hU
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds.1 hU
  obtain ⟨N, hN⟩ : ∃ N : ℕ, WithZero.exp (-(N : ℤ)) <
      MonoidWithZeroHom.ValueGroup₀.embedding γ.1 := by
    have h0 : MonoidWithZeroHom.ValueGroup₀.embedding γ.1 ≠ 0 := by simp
    obtain ⟨N, hN⟩ := exists_nat_gt (-WithZero.log (MonoidWithZeroHom.ValueGroup₀.embedding γ.1))
    refine ⟨N, ?_⟩
    rw [← WithZero.exp_log h0, WithZero.exp_lt_exp]
    omega
  rw [SummationFilter.unconditional_filter, mem_atTop_sets]
  refine ⟨Finset.range N, fun S hS => hγ ?_⟩
  rw [Set.mem_ofPred_eq, Valuation.restrict_lt_iff_lt_embedding]
  refine lt_of_le_of_lt ((LaurentSeries.valuation_le_iff_coeff_lt_eq_zero ℂ).2 fun i hi => ?_) hN
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum, PowerSeries.coeff_coe]
  split_ifs with h
  · rw [sub_zero]
    exact Finset.sum_eq_zero fun n _ => HahnSeries.coeff_single_of_ne (by omega)
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 h)
    rw [Finset.sum_eq_single_of_mem j (hS (Finset.mem_range.2 (by omega)))
      fun n _ hn => HahnSeries.coeff_single_of_ne (by omega), HahnSeries.coeff_single_same]
    simp

/-- The terms of a convergent series of Laurent series vanish in each order from some term on. -/
theorem eventually_coeff_eq_zero {f : ℕ → LaurentSeries ℂ} (h : Summable f) (d : ℤ) :
    ∀ᶠ k in atTop, (f k).coeff d = 0 := by
  let _ : UniformSpace ℂ := ⊥
  have h1 := ((LaurentSeries.uniformContinuous_coeff (K := ℂ) d).continuous.tendsto 0).comp
    h.tendsto_atTop_zero
  have : DiscreteTopology ℂ := ⟨rfl⟩
  rw [nhds_discrete] at h1
  exact tendsto_pure.1 h1

/-- The binomial series of exponent `-1/2`. -/
theorem hasSum_centralBinom {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k : ℕ => k.centralBinom * (-x / 4) ^ k) (√(1 + x))⁻¹ := by
  have hc (k : ℕ) : Ring.choose (-(1 / 2) : ℝ) k = k.centralBinom * (-1 / 4) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := Ring.choose_smul_choose (-(1 / 2) : ℝ) k.le_succ
      have h2 : ((k + 1 : ℕ) * (k + 1).centralBinom : ℝ) = (2 * (2 * k + 1) : ℕ) * k.centralBinom :=
        mod_cast k.succ_mul_centralBinom_succ
      rw [Nat.succ_eq_add_one, Nat.choose_succ_self_right, Nat.add_sub_cancel_left,
        Ring.choose_one_right, ih, nsmul_eq_mul] at h1
      refine mul_left_cancel₀ (Nat.cast_ne_zero.2 k.succ_ne_zero) (h1.trans ?_)
      rw [← mul_assoc, h2, pow_succ]
      push_cast
      ring
  have h := Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := -(1 / 2)) |>.hasSum (y := x) (by
    simpa [enorm_eq_nnnorm, ← NNReal.coe_lt_coe] using hx)
  have h0 : 0 ≤ 1 + x := by linarith [neg_lt_of_abs_lt hx]
  rw [zero_add, Real.rpow_neg h0, ← Real.sqrt_eq_rpow] at h
  refine h.congr_fun fun k => ?_
  rw [binomialSeries_apply, hc, smul_eq_mul, List.ofFn_const, List.prod_replicate, mul_assoc,
    ← mul_pow]
  ring

end BVBFV.BVPushforwardSanity
