/-
A hyperelliptic curve of every genus, as a compactified double cover of the line.
-/
import Canon.Geometry.Manifold.RiemannSurface
import Canon.Surface.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# A hyperelliptic model of every genus

For `g ≥ 0` fix the `2 g + 2` real numbers `a = 2 e / (1 + e²)`, `e` running over the numbers at
which the standard surface of genus `g` meets the first axis.  The curve `Y² = -∏ (p - a q)` in
the weighted plane with coordinates `(p : q : Y)` of weights `(1, 1, g + 1)` is a Riemann surface.
It is realised in `ℂ × ℝ × ℝ × ℂ × ℂ`, with its two affine pieces `y² = f(x)` and `v² = h(u)`,
`u = 1/x`, `v = y / x^(g+1)`.

## Main results

* `FloerAnalysis.Diag.Hyperelliptic.Curve`: the curve, with its Riemann surface structure.
* `FloerAnalysis.Diag.Hyperelliptic.mdifferentiableOn_coords`: the affine coordinates are
  holomorphic on their piece.
* `FloerAnalysis.Diag.Hyperelliptic.coords_of_ne`: the change between the two pieces.
* `FloerAnalysis.Diag.Hyperelliptic.deriv_fst_coords_ne_zero`: where the second coordinate does
  not vanish, the first one is a local coordinate.
-/

open Set Topology Filter
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FloerAnalysis.Diag.Hyperelliptic

variable {g : ℕ}

/-- The points at which the standard surface meets the first axis, paired by circle. -/
def axisPoint (g : ℕ) : Fin 2 × Option (Fin g) → ℝ
  | (s, none) => if s = 0 then -1 else 1
  | (s, some i) => -1 + (2 * (i : ℝ) + 1) / g + (if s = 0 then -1 else 1) * (1 / (3 * (g : ℝ)))

/-- The roots of the hyperelliptic polynomial. -/
def root (g : ℕ) (j : Fin 2 × Option (Fin g)) : ℝ :=
  2 * axisPoint g j / (1 + axisPoint g j ^ 2)

/-- The axis points are distinct. -/
theorem axisPoint_injective (g : ℕ) : Function.Injective (axisPoint g) := by
  have hb : ∀ (s : Fin 2) (i : Fin g), |axisPoint g (s, some i)| < 1 := by
    intro s i
    have hg : (0 : ℝ) < g := Nat.cast_pos.2 (Fin.pos i)
    have hi : (i : ℝ) + 1 ≤ g := by exact_mod_cast i.2
    have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
    have e : axisPoint g (s, some i) =
        (6 * (i : ℝ) + 3 + (if s = 0 then -1 else 1)) / (3 * g) - 1 := by
      simp only [axisPoint]; field_simp; ring_nf
    rw [e, abs_lt]
    have h0 : (0 : ℝ) < (6 * (i : ℝ) + 3 + (if s = 0 then -1 else 1)) / (3 * g) := by
      apply div_pos _ (by positivity)
      split_ifs <;> linarith
    have h2 : (6 * (i : ℝ) + 3 + (if s = 0 then -1 else 1)) / (3 * g) < 2 := by
      rw [div_lt_iff₀ (by positivity)]
      split_ifs <;> linarith
    exact ⟨by linarith, by linarith⟩
  rintro ⟨s, _ | i⟩ ⟨t, _ | j⟩ h
  · fin_cases s <;> fin_cases t <;> first | rfl | norm_num [axisPoint] at h
  · have := hb t j; rw [← h] at this
    fin_cases s <;> norm_num [axisPoint] at this
  · have := hb s i; rw [h] at this
    fin_cases t <;> norm_num [axisPoint] at this
  · have hg : (0 : ℝ) < g := Nat.cast_pos.2 (Fin.pos i)
    simp only [axisPoint] at h
    have h' : (6 * ((i : ℝ) - j)) =
        (if t = 0 then -1 else 1) - (if s = 0 then -1 else 1) := by
      field_simp at h; linarith
    have hij : i = j := by
      rcases lt_trichotomy (i : ℕ) j with hlt | heq | hgt
      · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hlt
        split_ifs at h' <;> linarith
      · exact Fin.ext heq
      · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast hgt
        split_ifs at h' <;> linarith
    subst hij
    fin_cases s <;> fin_cases t <;> first | rfl | norm_num at h'

/-- The axis points lie in `[-1, 1]`. -/
theorem abs_axisPoint_le_one (j : Fin 2 × Option (Fin g)) : |axisPoint g j| ≤ 1 := by
  rcases j with ⟨s, _ | i⟩
  · fin_cases s <;> norm_num [axisPoint]
  · have hg : (0 : ℝ) < g := Nat.cast_pos.2 (Fin.pos i)
    have hi : (i : ℝ) + 1 ≤ g := by exact_mod_cast i.2
    have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
    have e : axisPoint g (s, some i) =
        (6 * (i : ℝ) + 3 + (if s = 0 then -1 else 1)) / (3 * g) - 1 := by
      simp only [axisPoint]; field_simp; ring_nf
    rw [e, abs_le]
    have h0 : (0 : ℝ) ≤ (6 * (i : ℝ) + 3 + (if s = 0 then -1 else 1)) / (3 * g) := by
      apply div_nonneg _ (by positivity)
      split_ifs <;> linarith
    have h2 : (6 * (i : ℝ) + 3 + (if s = 0 then -1 else 1)) / (3 * g) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      split_ifs <;> linarith
    exact ⟨by linarith, by linarith⟩

/-- The roots are distinct. -/
theorem root_injective (g : ℕ) : Function.Injective (root g) := by
  intro i j h
  refine axisPoint_injective g ?_
  have hi := abs_le.1 (abs_axisPoint_le_one i)
  have hj := abs_le.1 (abs_axisPoint_le_one j)
  simp only [root] at h
  set x := axisPoint g i
  set y := axisPoint g j
  rw [div_eq_div_iff (by positivity) (by positivity)] at h
  have h' : (x - y) * (1 - x * y) = 0 := by linarith
  rcases mul_eq_zero.1 h' with h1 | h1
  · linarith
  · nlinarith [sq_nonneg (x - y)]

/-- The binary form `-∏ (p - a q)` of the curve. -/
def form (g : ℕ) (p q : ℂ) : ℂ := -∏ j, (p - (root g j : ℂ) * q)

/-- The form is homogeneous of degree `2 g + 2`. -/
theorem form_mul (l p q : ℂ) : form g (l * p) (l * q) = l ^ (2 * (g + 1)) * form g p q := by
  have : ∀ j, l * p - (root g j : ℂ) * (l * q) = l * (p - (root g j : ℂ) * q) := fun j => by ring
  simp only [form, this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
  ring

/-- The form commutes with conjugation. -/
theorem form_conj (p q : ℂ) : form g (conj p) (conj q) = conj (form g p q) := by
  simp [form, map_prod]

/-- The space in which the curve is realised. -/
abbrev Ambient : Type := ℂ × ℝ × ℝ × ℂ × ℂ

/-- The point of the ambient space with weighted coordinates `(p : q : Y)`. -/
def enc (g : ℕ) (p q Y : ℂ) : Ambient :=
  (p * conj q / (Complex.normSq p + Complex.normSq q : ℝ),
    Complex.normSq q / (Complex.normSq p + Complex.normSq q),
    Complex.normSq p / (Complex.normSq p + Complex.normSq q),
    Y * conj q ^ (g + 1) / ((Complex.normSq p + Complex.normSq q : ℝ) : ℂ) ^ (g + 1),
    Y * conj p ^ (g + 1) / ((Complex.normSq p + Complex.normSq q : ℝ) : ℂ) ^ (g + 1))

/-- A non-zero pair has a positive sum of squares. -/
theorem normSq_add_pos {p q : ℂ} (h : p ≠ 0 ∨ q ≠ 0) :
    0 < Complex.normSq p + Complex.normSq q := by
  rcases h with h | h
  · linarith [Complex.normSq_pos.2 h, Complex.normSq_nonneg q]
  · linarith [Complex.normSq_pos.2 h, Complex.normSq_nonneg p]

/-- Scaling the weighted coordinates does not move the point. -/
theorem enc_mul {l : ℂ} (hl : l ≠ 0) (p q Y : ℂ) :
    enc g (l * p) (l * q) (l ^ (g + 1) * Y) = enc g p q Y := by
  have hl' : Complex.normSq l ≠ 0 := (Complex.normSq_pos.2 hl).ne'
  have e : Complex.normSq (l * p) + Complex.normSq (l * q) =
      Complex.normSq l * (Complex.normSq p + Complex.normSq q) := by
    rw [Complex.normSq_mul, Complex.normSq_mul]; ring
  have hc : (Complex.normSq l : ℂ) = l * conj l := (Complex.mul_conj l).symm
  have hcl : conj l ≠ 0 := (map_ne_zero _).2 hl
  simp only [enc, e, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Complex.ofReal_mul, hc, map_mul,
      show l * p * (conj l * conj q) = l * conj l * (p * conj q) by ring,
      mul_div_mul_left _ _ (mul_ne_zero hl hcl)]
  · rw [Complex.normSq_mul, mul_div_mul_left _ _ hl']
  · rw [Complex.normSq_mul, mul_div_mul_left _ _ hl']
  · rw [Complex.ofReal_mul, hc, map_mul, mul_pow, mul_pow, mul_pow,
      show l ^ (g + 1) * Y * (conj l ^ (g + 1) * conj q ^ (g + 1)) =
        l ^ (g + 1) * conj l ^ (g + 1) * (Y * conj q ^ (g + 1)) by ring,
      mul_div_mul_left _ _ (mul_ne_zero (pow_ne_zero _ hl) (pow_ne_zero _ hcl))]
  · rw [Complex.ofReal_mul, hc, map_mul, mul_pow, mul_pow, mul_pow,
      show l ^ (g + 1) * Y * (conj l ^ (g + 1) * conj p ^ (g + 1)) =
        l ^ (g + 1) * conj l ^ (g + 1) * (Y * conj p ^ (g + 1)) by ring,
      mul_div_mul_left _ _ (mul_ne_zero (pow_ne_zero _ hl) (pow_ne_zero _ hcl))]

/-- The curve as a subset of the ambient space. -/
def carrier (g : ℕ) : Set Ambient :=
  {r | ∃ p q Y, (p ≠ 0 ∨ q ≠ 0) ∧ Y ^ 2 = form g p q ∧ enc g p q Y = r}

/-- The hyperelliptic curve of genus `g`. -/
def Curve (g : ℕ) : Type := ↥(carrier g)

instance : TopologicalSpace (Curve g) := inferInstanceAs (TopologicalSpace ↥(carrier g))

instance : T2Space (Curve g) := inferInstanceAs (T2Space ↥(carrier g))

/-- The ambient point of a point of the curve. -/
def val (r : Curve g) : Ambient := Subtype.val r

/-- The ambient point depends continuously. -/
theorem continuous_val : Continuous (val (g := g)) := continuous_subtype_val

/-- The ambient point determines the point. -/
theorem val_injective : Function.Injective (val (g := g)) := Subtype.val_injective

/-- The affine coordinates on the two pieces: `(x, y)` on the first and `(u, v)` on the second. -/
def coords (k : Bool) (r : Curve g) : ℂ × ℂ :=
  bif k then
    (conj (val r).1 / ((val r).2.2.1 : ℂ), (val r).2.2.2.2 / ((val r).2.2.1 : ℂ) ^ (g + 1))
  else ((val r).1 / ((val r).2.1 : ℂ), (val r).2.2.2.1 / ((val r).2.1 : ℂ) ^ (g + 1))

/-- The two affine pieces: `false` is `q ≠ 0`, the finite points; `true` is `p ≠ 0`. -/
def piece (k : Bool) : Set (Curve g) :=
  {r | (bif k then (val r).2.2.1 else (val r).2.1) ≠ 0}

/-- The polynomial of a piece. -/
def poly (g : ℕ) (k : Bool) (x : ℂ) : ℂ := bif k then form g 1 x else form g x 1

/-- The ambient point with given affine coordinates. -/
def param (g : ℕ) (k : Bool) (c : ℂ × ℂ) : Ambient :=
  bif k then enc g 1 c.1 c.2 else enc g c.1 1 c.2

/-- A piece is open. -/
theorem isOpen_piece (k : Bool) : IsOpen (piece (g := g) k) := by
  have := continuous_val (g := g)
  cases k
  · exact isOpen_ne_fun (f := fun r : Curve g => (val r).2.1) (by fun_prop) continuous_const
  · exact isOpen_ne_fun (f := fun r : Curve g => (val r).2.2.1) (by fun_prop) continuous_const

/-- The coordinates are continuous on their piece. -/
theorem continuousOn_coords (k : Bool) : ContinuousOn (coords k) (piece (g := g) k) := by
  have hv := continuous_val (g := g)
  cases k <;>
  · unfold coords
    simp only [cond_true, cond_false]
    refine ContinuousOn.prodMk (ContinuousOn.div₀ (by fun_prop) (by fun_prop) fun r hr => ?_)
      (ContinuousOn.div₀ (by fun_prop) (by fun_prop) fun r hr => pow_ne_zero _ ?_) <;>
    exact Complex.ofReal_ne_zero.2 hr

/-- The coordinates read from weighted coordinates. -/
theorem coords_of_eq_enc {r : Curve g} {p q Y : ℂ} (h : p ≠ 0 ∨ q ≠ 0)
    (hr : val r = enc g p q Y) :
    (r ∈ piece false ↔ q ≠ 0) ∧ (r ∈ piece true ↔ p ≠ 0) ∧
      (q ≠ 0 → coords false r = (p / q, Y / q ^ (g + 1))) ∧
      (p ≠ 0 → coords true r = (q / p, Y / p ^ (g + 1))) := by
  have hN : Complex.normSq p + Complex.normSq q ≠ 0 := (normSq_add_pos h).ne'
  have hNc : ((Complex.normSq p + Complex.normSq q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hN
  refine ⟨?_, ?_, fun hq => ?_, fun hp => ?_⟩
  · simp [piece, hr, enc, hN]
  · simp [piece, hr, enc, hN]
  · have hqc : conj q ≠ 0 := (map_ne_zero _).2 hq
    simp only [coords, cond_false, hr, enc, Complex.ofReal_div, ← Complex.mul_conj]
    refine Prod.ext ?_ ?_ <;> simp only [div_pow, mul_pow] <;> field_simp
  · have hpc : conj p ≠ 0 := (map_ne_zero _).2 hp
    simp only [coords, cond_true, hr, enc, Complex.ofReal_div, ← Complex.mul_conj, map_div₀,
      map_mul, Complex.conj_conj, Complex.conj_ofReal]
    refine Prod.ext ?_ ?_ <;> simp only [div_pow, mul_pow] <;> field_simp

/-- Every point has weighted coordinates. -/
theorem exists_enc (r : Curve g) :
    ∃ p q Y, (p ≠ 0 ∨ q ≠ 0) ∧ Y ^ 2 = form g p q ∧ val r = enc g p q Y := by
  obtain ⟨p, q, Y, h, hY, hr⟩ := r.2
  exact ⟨p, q, Y, h, hY, hr.symm⟩

/-- On a piece the equation holds and the coordinates determine the point. -/
theorem coords_spec {k : Bool} {r : Curve g} (h : r ∈ piece k) :
    (coords k r).2 ^ 2 = poly g k (coords k r).1 ∧ param g k (coords k r) = val r := by
  obtain ⟨p, q, Y, hpq, hY, hr⟩ := exists_enc r
  obtain ⟨hf, ht, hcf, hct⟩ := coords_of_eq_enc hpq hr
  cases k
  · have hq := hf.1 h
    rw [hcf hq, hr]
    constructor
    · simp only [poly, cond_false]
      rw [div_pow, hY, div_eq_iff (by simp [hq]), ← pow_mul, mul_comm (g + 1) 2,
        mul_comm, ← form_mul, mul_one, mul_div_cancel₀ _ hq]
    · simp only [param, cond_false]
      conv_rhs => rw [← mul_div_cancel₀ p hq, ← mul_div_cancel₀ Y (pow_ne_zero (g + 1) hq)]
      rw [← enc_mul hq (p / q) 1, mul_one]
  · have hp := ht.1 h
    rw [hct hp, hr]
    constructor
    · simp only [poly, cond_true]
      rw [div_pow, hY, div_eq_iff (by simp [hp]), ← pow_mul, mul_comm (g + 1) 2,
        mul_comm, ← form_mul, mul_one, mul_div_cancel₀ _ hp]
    · simp only [param, cond_true]
      conv_rhs => rw [← mul_div_cancel₀ q hp, ← mul_div_cancel₀ Y (pow_ne_zero (g + 1) hp)]
      rw [← enc_mul hp 1 (q / p), mul_one]

/-- Every solution of the equation of a piece is the coordinates of a point. -/
theorem exists_point {k : Bool} {c : ℂ × ℂ} (h : c.2 ^ 2 = poly g k c.1) :
    ∃ r : Curve g, val r = param g k c ∧ r ∈ piece k ∧ coords k r = c := by
  cases k
  · refine ⟨⟨enc g c.1 1 c.2, c.1, 1, c.2, Or.inr one_ne_zero, h, rfl⟩, rfl, ?_⟩
    obtain ⟨hf, -, hcf, -⟩ := coords_of_eq_enc
      (r := (⟨enc g c.1 1 c.2, c.1, 1, c.2, Or.inr one_ne_zero, h, rfl⟩ : Curve g))
      (Or.inr one_ne_zero) rfl
    exact ⟨hf.2 one_ne_zero, by simp [hcf one_ne_zero]⟩
  · refine ⟨⟨enc g 1 c.1 c.2, 1, c.1, c.2, Or.inl one_ne_zero, h, rfl⟩, rfl, ?_⟩
    obtain ⟨-, ht, -, hct⟩ := coords_of_eq_enc
      (r := (⟨enc g 1 c.1 c.2, 1, c.1, c.2, Or.inl one_ne_zero, h, rfl⟩ : Curve g))
      (Or.inl one_ne_zero) rfl
    exact ⟨ht.2 one_ne_zero, by simp [hct one_ne_zero]⟩

/-- The two pieces cover the curve. -/
theorem exists_mem_piece (r : Curve g) : ∃ k, r ∈ piece k := by
  obtain ⟨p, q, Y, hpq, -, hr⟩ := exists_enc r
  obtain ⟨hf, ht, -, -⟩ := coords_of_eq_enc hpq hr
  rcases hpq with hp | hq
  · exact ⟨true, ht.2 hp⟩
  · exact ⟨false, hf.2 hq⟩

/-- The change of coordinates between the pieces. -/
theorem coords_of_ne {k k' : Bool} (hk : k ≠ k') {r : Curve g} (h : r ∈ piece k)
    (h' : r ∈ piece k') :
    (coords k r).1 ≠ 0 ∧
      coords k' r = ((coords k r).1⁻¹, (coords k r).2 / (coords k r).1 ^ (g + 1)) := by
  obtain ⟨p, q, Y, hpq, -, hr⟩ := exists_enc r
  obtain ⟨hf, ht, hcf, hct⟩ := coords_of_eq_enc hpq hr
  cases k <;> cases k' <;> try exact absurd rfl hk
  · have hq := hf.1 h
    have hp := ht.1 h'
    rw [hcf hq, hct hp]
    refine ⟨div_ne_zero hp hq, Prod.ext ?_ ?_⟩ <;> simp only
    · rw [inv_div]
    · rw [div_pow]; field_simp
  · have hq := hf.1 h'
    have hp := ht.1 h
    rw [hcf hq, hct hp]
    refine ⟨div_ne_zero hq hp, Prod.ext ?_ ?_⟩ <;> simp only
    · rw [inv_div]
    · rw [div_pow]; field_simp

/-- The parametrisations are continuous. -/
theorem continuous_param (g : ℕ) (k : Bool) : Continuous (param g k) := by
  have hN : ∀ c : ℂ, Complex.normSq c + Complex.normSq 1 ≠ 0 ∧
      Complex.normSq 1 + Complex.normSq c ≠ 0 := fun c =>
    ⟨(normSq_add_pos (Or.inr one_ne_zero)).ne', (normSq_add_pos (Or.inl one_ne_zero)).ne'⟩
  cases k <;>
  · unfold param enc
    simp only [cond_true, cond_false]
    refine Continuous.prodMk (Continuous.div₀ (by fun_prop) (by fun_prop) fun c => ?_)
      (Continuous.prodMk (Continuous.div₀ (by fun_prop) (by fun_prop) fun c => ?_)
        (Continuous.prodMk (Continuous.div₀ (by fun_prop) (by fun_prop) fun c => ?_)
          (Continuous.prodMk (Continuous.div₀ (by fun_prop) (by fun_prop) fun c => ?_)
            (Continuous.div₀ (by fun_prop) (by fun_prop) fun c => ?_)))) <;>
    first
      | exact (hN c.1).1
      | exact (hN c.1).2
      | exact Complex.ofReal_ne_zero.2 (hN c.1).1
      | exact Complex.ofReal_ne_zero.2 (hN c.1).2
      | exact pow_ne_zero _ (Complex.ofReal_ne_zero.2 (hN c.1).1)
      | exact pow_ne_zero _ (Complex.ofReal_ne_zero.2 (hN c.1).2)

/-- The polynomials of the pieces are differentiable. -/
theorem differentiable_poly (g : ℕ) (k : Bool) : Differentiable ℂ (poly g k) := by
  cases k <;> unfold poly form <;> simp only [cond_true, cond_false] <;> fun_prop

/-- The polynomials of the pieces have simple roots. -/
theorem deriv_poly_ne_zero {k : Bool} {x : ℂ} (h : poly g k x = 0) :
    deriv (poly g k) x ≠ 0 := by
  obtain ⟨l, l', hl, hpoly, hinj⟩ : ∃ (l : Fin 2 × Option (Fin g) → ℂ → ℂ)
      (l' : Fin 2 × Option (Fin g) → ℂ), (∀ j z, HasDerivAt (l j) (l' j) z) ∧
      poly g k = (fun z => -∏ j, l j z) ∧
      ∀ i j z, l i z = 0 → (l' i ≠ 0 ∧ (l j z = 0 → i = j)) := by
    cases k
    · refine ⟨fun j z => z - (root g j : ℂ) * 1, fun _ => 1,
        fun j z => (hasDerivAt_id z).sub_const _, rfl,
        fun i j z hi => ⟨one_ne_zero, fun hj => ?_⟩⟩
      refine root_injective g (Complex.ofReal_injective ?_)
      simp only [mul_one, sub_eq_zero] at hi hj
      exact hi.symm.trans hj
    · refine ⟨fun j z => 1 - (root g j : ℂ) * z, fun j => -(root g j : ℂ),
        fun j z => by simpa using ((hasDerivAt_id z).const_mul (root g j : ℂ)).const_sub 1, rfl,
        fun i j z hi => ⟨?_, fun hj => ?_⟩⟩
      · intro h0; simp [neg_eq_zero.1 h0] at hi
      · refine root_injective g (Complex.ofReal_injective (mul_right_cancel₀ (b := z) ?_ ?_))
        · intro hz; simp [hz] at hi
        · simp only [sub_eq_zero] at hi hj
          exact hi.symm.trans hj
  rw [hpoly] at h ⊢
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 (neg_eq_zero.1 h)
  have hrest : ∏ j ∈ Finset.univ.erase i, l j x ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j hj hjx =>
      (Finset.mem_erase.1 hj).1 ((hinj i j x hi).2 hjx).symm
  have hd : DifferentiableAt ℂ (fun z => ∏ j ∈ Finset.univ.erase i, l j z) x :=
    DifferentiableAt.fun_finsetProd fun j _ => (hl j x).differentiableAt
  have hfun : (fun z => -∏ j, l j z) = fun z => -(l i z * ∏ j ∈ Finset.univ.erase i, l j z) := by
    funext z; rw [Finset.mul_prod_erase _ (fun j => l j z) (Finset.mem_univ i)]
  rw [hfun, (((hl i x).fun_mul hd.hasDerivAt).fun_neg).deriv, hi, zero_mul, add_zero, neg_ne_zero]
  exact mul_ne_zero (hinj i i x hi).1 hrest

/-- A chart is compatible when it is an affine coordinate of one piece and the coordinates of
that piece are holomorphic in it. -/
def IsCompatibleChart (e : OpenPartialHomeomorph (Curve g) ℂ) : Prop :=
  ∃ k, e.source ⊆ piece k ∧
    ((∀ r ∈ e.source, e r = (coords k r).1) ∨ ∀ r ∈ e.source, e r = (coords k r).2) ∧
    DifferentiableOn ℂ (fun z => coords k (e.symm z)) e.target

open Classical in
/-- A local inverse of a coordinate gives a compatible chart. -/
theorem exists_compatible_of_section {k : Bool} {r₀ : Curve g} (hr₀ : r₀ ∈ piece k)
    (c : ℂ × ℂ → ℂ) (hc : (∀ p, c p = p.1) ∨ ∀ p, c p = p.2) (N : Set (ℂ × ℂ)) (T : Set ℂ)
    (σ : ℂ → ℂ × ℂ) (hN : IsOpen N) (hT : IsOpen T) (hN₀ : coords k r₀ ∈ N)
    (hσ : DifferentiableOn ℂ σ T)
    (hσmem : ∀ z ∈ T, σ z ∈ N ∧ (σ z).2 ^ 2 = poly g k (σ z).1 ∧ c (σ z) = z)
    (huniq : ∀ p ∈ N, p.2 ^ 2 = poly g k p.1 → c p ∈ T ∧ σ (c p) = p) :
    ∃ e : OpenPartialHomeomorph (Curve g) ℂ, IsCompatibleChart e ∧ r₀ ∈ e.source := by
  let sec : ℂ → Curve g := fun z =>
    if h : z ∈ T then (exists_point (hσmem z h).2.1).choose else r₀
  have hsec : ∀ z ∈ T, val (sec z) = param g k (σ z) ∧ sec z ∈ piece k ∧
      coords k (sec z) = σ z := fun z hz => by
    simp only [sec, dif_pos hz]
    exact (exists_point (hσmem z hz).2.1).choose_spec
  have hcc : Continuous c := by
    rcases hc with h | h <;> rw [show c = _ from funext h] <;> fun_prop
  let e : OpenPartialHomeomorph (Curve g) ℂ :=
    { toFun := fun r => c (coords k r)
      invFun := sec
      source := piece k ∩ coords k ⁻¹' N
      target := T
      map_source' := fun r hr => (huniq _ hr.2 (coords_spec hr.1).1).1
      map_target' := fun z hz =>
        ⟨(hsec z hz).2.1, by rw [mem_preimage, (hsec z hz).2.2]; exact (hσmem z hz).1⟩
      left_inv' := fun r hr => by
        obtain ⟨h1, h2⟩ := huniq _ hr.2 (coords_spec hr.1).1
        exact val_injective ((hsec _ h1).1.trans (by rw [h2]; exact (coords_spec hr.1).2))
      right_inv' := fun z hz => by
        rw [(hsec z hz).2.2]; exact (hσmem z hz).2.2
      open_source := (continuousOn_coords k).isOpen_inter_preimage (isOpen_piece k) hN
      open_target := hT
      continuousOn_toFun :=
        hcc.comp_continuousOn ((continuousOn_coords k).mono inter_subset_left)
      continuousOn_invFun := by
        refine (IsInducing.subtypeVal (t := carrier g)).continuousOn_iff.2 ?_
        exact ((continuous_param g k).comp_continuousOn hσ.continuousOn).congr
          fun z hz => (hsec z hz).1 }
  refine ⟨e, ⟨k, inter_subset_left, ?_, ?_⟩, hr₀, hN₀⟩
  · exact hc.imp (fun h r _ => h _) (fun h r _ => h _)
  · exact hσ.congr fun z hz => (hsec z hz).2.2

/-- Every point has a compatible chart. -/
theorem exists_compatibleChart (r₀ : Curve g) :
    ∃ e : OpenPartialHomeomorph (Curve g) ℂ, IsCompatibleChart e ∧ r₀ ∈ e.source := by
  obtain ⟨k, hk⟩ := exists_mem_piece r₀
  obtain ⟨x₀, y₀, hxy⟩ : ∃ x y, coords k r₀ = (x, y) := ⟨_, _, rfl⟩
  have heq : y₀ ^ 2 = poly g k x₀ := by
    have := (coords_spec hk).1
    rwa [hxy] at this
  by_cases hy : y₀ = 0
  · -- at a branch point the second coordinate is a chart
    have hx : poly g k x₀ = 0 := by rw [← heq, hy]; simp
    have hs : HasStrictDerivAt (poly g k) (deriv (poly g k) x₀) x₀ :=
      (Differentiable.analyticAt (differentiable_poly g k) x₀).hasStrictDerivAt
    let F := (hs.hasStrictFDerivAt_equiv (deriv_poly_ne_zero hx)).toOpenPartialHomeomorph
    have hF : (F : ℂ → ℂ) = poly g k := rfl
    let U := F.source ∩ {x | deriv (poly g k) x ≠ 0}
    have hdc : Continuous (deriv (poly g k)) :=
      ((differentiable_poly g k).contDiff (n := 1)).continuous_deriv le_rfl
    have hU : IsOpen U := F.open_source.inter (isOpen_ne_fun hdc continuous_const)
    let V := F.target ∩ F.symm ⁻¹' U
    have hV : IsOpen V := F.isOpen_inter_preimage_symm hU
    refine exists_compatible_of_section hk Prod.snd (Or.inr fun _ => rfl) (U ×ˢ univ)
      ((fun z : ℂ => z ^ 2) ⁻¹' V) (fun z => (F.symm (z ^ 2), z)) (hU.prod isOpen_univ)
      (hV.preimage (by fun_prop)) ?_ ?_ ?_ ?_
    · rw [hxy]
      exact ⟨⟨(hs.hasStrictFDerivAt_equiv (deriv_poly_ne_zero hx)).mem_toOpenPartialHomeomorph_source,
        deriv_poly_ne_zero hx⟩, mem_univ _⟩
    · intro z hz
      refine DifferentiableAt.differentiableWithinAt ?_
      refine DifferentiableAt.prodMk ?_ differentiableAt_id
      have h1 : HasDerivAt F.symm (deriv (poly g k) (F.symm (z ^ 2)))⁻¹ (z ^ 2) :=
        F.hasDerivAt_symm hz.1 hz.2.2 (by
          rw [hF]; exact (differentiable_poly g k _).hasDerivAt)
      exact h1.differentiableAt.comp z (differentiableAt_id.pow 2)
    · intro z hz
      refine ⟨⟨hz.2, mem_univ _⟩, ?_, rfl⟩
      have := F.right_inv hz.1
      rw [hF] at this
      exact this.symm
    · rintro ⟨x, y⟩ ⟨hxU, -⟩ hy2
      simp only at hy2 ⊢
      have h1 : F x = y ^ 2 := hy2.symm
      have h2 : F.symm (y ^ 2) = x := h1 ▸ F.left_inv hxU.1
      exact ⟨⟨show y ^ 2 ∈ F.target by rw [← h1]; exact F.map_source hxU.1,
        by rw [mem_preimage, h2]; exact hxU⟩, by rw [h2]⟩
  · -- elsewhere the first coordinate is a chart
    let U : Set ℂ := {x | poly g k x / y₀ ^ 2 ∈ Complex.slitPlane}
    have hcpoly := (differentiable_poly g k).continuous
    have hU : IsOpen U := Complex.isOpen_slitPlane.preimage (by fun_prop)
    let s : ℂ → ℂ := fun x => y₀ * (poly g k x / y₀ ^ 2) ^ (1 / 2 : ℂ)
    have hs2 : ∀ x, s x ^ 2 = poly g k x := fun x => by
      simp only [s, mul_pow]
      rw [show (1 / 2 : ℂ) = ((2 : ℕ) : ℂ)⁻¹ by norm_num, Complex.cpow_nat_inv_pow _ two_ne_zero]
      field_simp
    have hsd : ∀ x ∈ U, DifferentiableAt ℂ s x := fun x hx =>
      (((differentiable_poly g k x).div_const _).cpow_const hx).const_mul y₀
    have hs0 : ∀ x ∈ U, s x ≠ 0 := fun x hx h0 => by
      have h1 := hs2 x
      rw [h0, zero_pow two_ne_zero] at h1
      have h2 : poly g k x / y₀ ^ 2 ∈ Complex.slitPlane := hx
      rw [← h1, zero_div] at h2
      exact Complex.zero_notMem_slitPlane h2
    have hsc : ContinuousOn s U := fun x hx => (hsd x hx).continuousAt.continuousWithinAt
    let N : Set (ℂ × ℂ) := (U ×ˢ univ) ∩ (fun p : ℂ × ℂ => (p.2 / s p.1).re) ⁻¹' Ioi 0
    have hN : IsOpen N := by
      refine ContinuousOn.isOpen_inter_preimage ?_ (hU.prod isOpen_univ) isOpen_Ioi
      exact Complex.continuous_re.comp_continuousOn (continuous_snd.continuousOn.div₀
        (hsc.comp continuous_fst.continuousOn fun p hp => hp.1) fun p hp => hs0 _ hp.1)
    refine exists_compatible_of_section hk Prod.fst (Or.inl fun _ => rfl) N U (fun x => (x, s x))
      hN hU ?_ ?_ ?_ ?_
    · rw [hxy]
      have hone : poly g k x₀ / y₀ ^ 2 = 1 := by rw [← heq]; exact div_self (pow_ne_zero 2 hy)
      refine ⟨⟨?_, mem_univ _⟩, ?_⟩
      · show poly g k x₀ / y₀ ^ 2 ∈ Complex.slitPlane
        rw [hone]; exact Complex.one_mem_slitPlane
      · simp [s, hone, hy]
    · exact fun x hx => ((differentiableAt_id).prodMk (hsd x hx)).differentiableWithinAt
    · intro x hx
      refine ⟨⟨⟨hx, mem_univ _⟩, ?_⟩, hs2 x, rfl⟩
      simp [hs0 x hx]
    · rintro ⟨x, y⟩ ⟨⟨hxU, -⟩, hpos⟩ hy2
      simp only [mem_preimage, mem_Ioi] at hpos hy2 ⊢
      refine ⟨hxU, Prod.ext rfl ?_⟩
      have h2 : y ^ 2 = s x ^ 2 := by rw [hs2 x]; exact hy2
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h3 | h3
      · exact h3.symm
      · rw [h3, neg_div, div_self (hs0 x hxU)] at hpos
        norm_num at hpos

/-- The atlas of compatible charts. -/
instance chartedSpace : ChartedSpace ℂ (Curve g) where
  atlas := {e | IsCompatibleChart e}
  chartAt r := (exists_compatibleChart r).choose
  mem_chart_source r := (exists_compatibleChart r).choose_spec.2
  chart_mem_atlas r := (exists_compatibleChart r).choose_spec.1

/-- In a compatible chart the coordinates of both pieces are holomorphic. -/
theorem differentiableOn_coords_symm {e : OpenPartialHomeomorph (Curve g) ℂ}
    (he : IsCompatibleChart e) (k' : Bool) :
    DifferentiableOn ℂ (fun z => coords k' (e.symm z)) (e.target ∩ e.symm ⁻¹' piece k') := by
  obtain ⟨k, hsub, -, hd⟩ := he
  by_cases hk : k = k'
  · subst hk; exact hd.mono inter_subset_left
  intro z hz
  have hz0 : (coords k (e.symm z)).1 ≠ 0 := (coords_of_ne hk (hsub (e.map_target hz.1)) hz.2).1
  have hd1 := (hd.mono inter_subset_left).fst z hz
  have hd2 := (hd.mono inter_subset_left).snd z hz
  refine DifferentiableWithinAt.congr ((hd1.inv hz0).prodMk
    (hd2.div (hd1.pow (g + 1)) (pow_ne_zero _ hz0))) (fun w hw => ?_) ?_
  · exact (coords_of_ne hk (hsub (e.map_target hw.1)) hw.2).2
  · exact (coords_of_ne hk (hsub (e.map_target hz.1)) hz.2).2

/-- The changes of compatible charts are holomorphic. -/
theorem differentiableOn_transition {e e' : OpenPartialHomeomorph (Curve g) ℂ}
    (he : IsCompatibleChart e) (he' : IsCompatibleChart e') :
    DifferentiableOn ℂ (e.symm ≫ₕ e') (e.symm ≫ₕ e').source := by
  obtain ⟨k', hsub', hc', -⟩ := he'
  have hd := (differentiableOn_coords_symm he k').mono
    (s := (e.symm ≫ₕ e').source) fun z hz => ⟨hz.1, hsub' hz.2⟩
  rcases hc' with h | h
  · exact hd.fst.congr fun z hz => h _ hz.2
  · exact hd.snd.congr fun z hz => h _ hz.2

instance isManifold : IsManifold 𝓘(ℂ) ω (Curve g) := by
  refine isManifold_of_contDiffOn _ _ _ fun e e' he he' => ?_
  simpa using (differentiableOn_transition he he').contDiffOn (e.symm ≫ₕ e').open_source

instance riemannSurface : RiemannSurface (Curve g) where
  toIsManifold := isManifold
  toT2Space := inferInstance

/-- The first affine polynomial is one of the second after inversion. -/
theorem poly_true_eq {z : ℂ} (hz : z ≠ 0) :
    poly g true z = z ^ (2 * (g + 1)) * poly g false z⁻¹ := by
  simp only [poly, cond_true, cond_false]
  rw [← form_mul, mul_inv_cancel₀ hz, mul_one]

/-- The affine polynomials are polynomial functions. -/
theorem exists_polynomial (g : ℕ) (k : Bool) :
    ∃ P : Polynomial ℂ, ∀ z, poly g k z = P.eval z := by
  cases k
  · exact ⟨-∏ j, (Polynomial.X - Polynomial.C (root g j : ℂ)), fun z => by
      simp [poly, form, Polynomial.eval_prod]⟩
  · exact ⟨-∏ j, (1 - Polynomial.C (root g j : ℂ) * Polynomial.X), fun z => by
      simp [poly, form, Polynomial.eval_prod]⟩

/-- The pair of coordinates of a piece has non-zero derivative in every chart. -/
theorem deriv_coords_ne_zero {e : OpenPartialHomeomorph (Curve g) ℂ} (he : IsCompatibleChart e)
    {k : Bool} {z : ℂ} (hz : z ∈ e.target) (hk : e.symm z ∈ piece k) :
    deriv (fun w => coords k (e.symm w)) z ≠ 0 := by
  intro h0
  obtain ⟨k₀, hsub, hc, -⟩ := id he
  set F : ℂ → ℂ × ℂ := fun w => coords k (e.symm w)
  have hopen : IsOpen (e.target ∩ e.symm ⁻¹' piece k) :=
    e.isOpen_inter_preimage_symm (isOpen_piece k)
  have hF : HasDerivAt F 0 z := h0 ▸ ((differentiableOn_coords_symm he k z ⟨hz, hk⟩).differentiableAt
    (hopen.mem_nhds ⟨hz, hk⟩)).hasDerivAt
  obtain ⟨G, hG, hGe⟩ : ∃ G : ℂ × ℂ → ℂ, DifferentiableAt ℂ G (F z) ∧
      ∀ w ∈ e.target, e.symm w ∈ piece k → G (F w) = w := by
    rcases Decidable.em (k = k₀) with rfl | hne
    · rcases hc with h | h
      · exact ⟨Prod.fst, differentiableAt_fst, fun w hw _ =>
          (h _ (e.map_target hw)).symm.trans (e.right_inv hw)⟩
      · exact ⟨Prod.snd, differentiableAt_snd, fun w hw _ =>
          (h _ (e.map_target hw)).symm.trans (e.right_inv hw)⟩
    · have h1 := (coords_of_ne hne hk (hsub (e.map_target hz))).1
      have hglue : ∀ w ∈ e.target, e.symm w ∈ piece k →
          coords k₀ (e.symm w) = ((F w).1⁻¹, (F w).2 / (F w).1 ^ (g + 1)) := fun w hw hwk =>
        (coords_of_ne hne hwk (hsub (e.map_target hw))).2
      rcases hc with h | h
      · refine ⟨fun p => p.1⁻¹, differentiableAt_fst.inv h1, fun w hw hwk => ?_⟩
        exact ((congrArg Prod.fst (hglue w hw hwk)).symm.trans
          (h _ (e.map_target hw)).symm).trans (e.right_inv hw)
      · refine ⟨fun p => p.2 / p.1 ^ (g + 1),
          by fun_prop (disch := exact pow_ne_zero (g + 1) h1),
          fun w hw hwk => ?_⟩
        exact ((congrArg Prod.snd (hglue w hw hwk)).symm.trans
          (h _ (e.map_target hw)).symm).trans (e.right_inv hw)
  have hcomp : HasDerivAt (fun w => G (F w)) 0 z := by
    have := hG.hasFDerivAt.comp_hasDerivAt z hF
    simpa [Function.comp_def] using this
  have hid : HasDerivAt (fun w => G (F w)) 1 z := by
    refine (hasDerivAt_id z).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds ⟨hz, hk⟩] with w hw
    exact hGe w hw.1 hw.2
  exact zero_ne_one (hcomp.unique hid)

/-- Where the second coordinate of a piece does not vanish, the derivative of the first one in
every chart is non-zero. -/
theorem deriv_fst_coords_ne_zero {e : OpenPartialHomeomorph (Curve g) ℂ}
    (he : IsCompatibleChart e) {k : Bool} {z : ℂ} (hz : z ∈ e.target)
    (hk : e.symm z ∈ piece k) (hy : (coords k (e.symm z)).2 ≠ 0) :
    deriv (fun w => (coords k (e.symm w)).1) z ≠ 0 := by
  intro h0
  set F : ℂ → ℂ × ℂ := fun w => coords k (e.symm w)
  have hopen : IsOpen (e.target ∩ e.symm ⁻¹' piece k) :=
    e.isOpen_inter_preimage_symm (isOpen_piece k)
  have hF : DifferentiableAt ℂ F z :=
    (differentiableOn_coords_symm he k z ⟨hz, hk⟩).differentiableAt (hopen.mem_nhds ⟨hz, hk⟩)
  have h1 : HasDerivAt (fun w => (F w).1) 0 z := h0 ▸ hF.fst.hasDerivAt
  have h2 := hF.snd.hasDerivAt
  have h3 : HasDerivAt (fun w => (F w).2 ^ 2) 0 z := by
    have h4 := (differentiable_poly g k (F z).1).hasDerivAt.comp z h1
    rw [mul_zero] at h4
    refine h4.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds ⟨hz, hk⟩] with w hw
    exact (coords_spec hw.2).1
  have h5 := (h2.fun_pow 2).unique h3
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_eq_zero,
    OfNat.ofNat_ne_zero, false_or] at h5
  refine deriv_coords_ne_zero he hz hk ?_
  refine HasDerivAt.deriv ?_
  have h6 := h1.prodMk ((h5.resolve_left hy) ▸ h2)
  exact h6

/-- The affine coordinates are holomorphic on their piece. -/
theorem mdifferentiableOn_coords (k : Bool) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, ℂ × ℂ) (coords k) (piece (g := g) k) := by
  intro r hr
  refine MDifferentiableAt.mdifferentiableWithinAt ?_
  rw [mdifferentiableAt_iff_source_of_mem_source (mem_chart_source ℂ r)]
  have hd := differentiableOn_coords_symm (chart_mem_atlas ℂ r) k
  have hopen : IsOpen ((chartAt ℂ r).target ∩ (chartAt ℂ r).symm ⁻¹' piece k) :=
    (chartAt ℂ r).isOpen_inter_preimage_symm (isOpen_piece k)
  have hmem : chartAt ℂ r r ∈ (chartAt ℂ r).target ∩ (chartAt ℂ r).symm ⁻¹' piece k :=
    ⟨mem_chart_target ℂ r, by simpa using hr⟩
  have h1 := (hd _ hmem).differentiableAt (hopen.mem_nhds hmem)
  simpa [mdifferentiableWithinAt_iff_differentiableWithinAt, Function.comp_def] using
    h1.differentiableWithinAt

end FloerAnalysis.Diag.Hyperelliptic

end
