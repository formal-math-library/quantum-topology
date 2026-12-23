/-
A solution with a Nahm pole whose linearisation is not smooth at the boundary.
-/
import Canon.Gauge.NahmPole.Linearisation
import Canon.Lemmas.Checks.KapustinWittenForms
import Canon.Lemmas.Gauge.NahmPole.LocalModel.Values
import Canon.Lemmas.Gauge.NahmPole.PrincipalCasimir
import Canon.Lemmas.StatementNotions.NahmPole.ChargeOneKnot
import Canon.Lemmas.StatementNotions.NahmPole.PolyhomogeneityCounterexample

/-!
# The Nahm pole turned by a square root

Let `t` be an `su(2)` triple with members `t₁, t₂, t₃`, here `t 0`, `t 1`, `t 2`.  On the half space
with the flat metric `exp (2 √y t₃)` is smooth for `y > 0` and tends to one at `y = 0`.  This gauge
transformation turns the Nahm pole of `t` into the connection `y^(-1/2) t₃ dy` and the pole of the
triple turned about `t₃` by the angle `2 √y`.  The new fields still solve the equations and differ
from the pole by terms of size `y^(-1/2)`.  In the term of order zero of `y L` there is now the
summand `√y [t₃, ·]`, which is not differentiable at `y = 0`.

## Main results

* `KapustinWitten.RootPole.isSolution_rootFields`, `KapustinWitten.RootPole.isNahmPole_rootFields`:
  the fields solve the equations and have the Nahm pole of the triple.
* `KapustinWitten.RootPole.not_exists_smooth`: `y L` has no term of order zero of class `C¹` up to
  the boundary.
-/

open Set Filter KapustinWitten.HalfSpace KapustinWitten.StatementNotions
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace KapustinWitten.RootPole

section Algebra

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] (t : Fin 3 → 𝔸)

/-- The triple turned about its last member by the angle `a`. -/
def turn (a : ℝ) : Fin 3 → 𝔸 :=
  ![Real.cos a • t 0 - Real.sin a • t 1, Real.sin a • t 0 + Real.cos a • t 1, t 2]

/-- The connection `y^(-1/2) t₃ dy`, with `t₃` the last member `t 2` of the triple. -/
def connection (z : Coord) : Fin 4 → 𝔸 :=
  ![0, 0, 0, (√(z 3))⁻¹ • t 2]

/-- The pole of the triple turned by the angle `2 √y`. -/
def higgs (z : Coord) : Fin 4 → 𝔸 :=
  ![(z 3)⁻¹ • turn t (2 * √(z 3)) 0, (z 3)⁻¹ • turn t (2 * √(z 3)) 1,
    (z 3)⁻¹ • turn t (2 * √(z 3)) 2, 0]

variable {t}

/-- Turning keeps the relations of the triple. -/
theorem turn_relations (h01 : t 0 * t 1 - t 1 * t 0 = t 2) (h12 : t 1 * t 2 - t 2 * t 1 = t 0)
    (h20 : t 2 * t 0 - t 0 * t 2 = t 1) (a : ℝ) :
    turn t a 0 * turn t a 1 - turn t a 1 * turn t a 0 = turn t a 2 ∧
      turn t a 1 * turn t a 2 - turn t a 2 * turn t a 1 = turn t a 0 ∧
      turn t a 2 * turn t a 0 - turn t a 0 * turn t a 2 = turn t a 1 := by
  have h10 : t 1 * t 0 = t 0 * t 1 - t 2 := by rw [← h01]; abel
  have h21 : t 2 * t 1 = t 1 * t 2 - t 0 := by rw [← h12]; abel
  have h02 : t 0 * t 2 = t 2 * t 0 - t 1 := by rw [← h20]; abel
  simp only [turn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_add, add_mul,
    mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add, smul_sub, h10, h21, h02]
  refine ⟨?_, by module, by module⟩
  match_scalars <;> linarith [Real.sin_sq_add_cos_sq a]

/-- The derivatives of the first two members of the turned triple, for a variable angle. -/
theorem hasDerivAt_turn {a : ℝ → ℝ} {a' y : ℝ} (h : HasDerivAt a a' y) :
    HasDerivAt (fun s => turn t (a s) 0) (-(a' • turn t (a y) 1)) y ∧
      HasDerivAt (fun s => turn t (a s) 1) (a' • turn t (a y) 0) y := by
  constructor
  · refine ((h.cos.smul_const (t 0)).sub (h.sin.smul_const (t 1))).congr_deriv ?_
    simp only [turn, Matrix.cons_val_one, Matrix.cons_val_zero]
    module
  · refine ((h.sin.smul_const (t 0)).add (h.cos.smul_const (t 1))).congr_deriv ?_
    simp only [turn, Matrix.cons_val_zero]
    module

/-- **The fields solve the equations.** -/
theorem jetEquations_eq_zero (h01 : t 0 * t 1 - t 1 * t 0 = t 2)
    (h12 : t 1 * t 2 - t 2 * t 1 = t 0) (h20 : t 2 * t 0 - t 0 * t 2 = t 1) {z : Coord}
    (hz : 0 < z 3) : jetEquations 1 0 (jet (connection t) z) (jet (higgs t) z) = 0 := by
  obtain ⟨r01, r12, r20⟩ := turn_relations h01 h12 h20 (2 * √(z 3))
  have hs : HasDerivAt (fun y => 2 * √y) (√(z 3))⁻¹ (z 3) :=
    ((Real.hasDerivAt_sqrt hz.ne').const_mul 2).congr_deriv (by field_simp)
  have hr : HasDerivAt (fun y => (√y)⁻¹) (deriv (fun y => (√y)⁻¹) (z 3)) (z 3) :=
    ((Real.hasDerivAt_sqrt hz.ne').inv (Real.sqrt_pos.2 hz).ne').differentiableAt.hasDerivAt
  obtain ⟨d0, d1⟩ := hasDerivAt_turn (t := t) hs
  have hi := hasDerivAt_inv hz.ne'
  refine Eq.trans ?_ (rotated_pole_equations r01 r12 r20 (z 3) (√(z 3))⁻¹
    (deriv (fun y => (√y)⁻¹) (z 3)) hz.ne').1
  congr 1
  · refine (jet_of_height (z := z) (F := fun ν y => ![(0 : 𝔸), 0, 0, (√y)⁻¹ • t 2] ν)
      (F' := ![(0 : 𝔸), 0, 0, deriv (fun y => (√y)⁻¹) (z 3) • t 2]) fun ν => ?_).trans
        (Prod.ext (funext fun ν => ?_)
          (congrArg (fun v : Fin 4 → 𝔸 => (Pi.single 3 v : Fin 4 → Fin 4 → 𝔸))
            (funext fun ν => ?_)))
    · fin_cases ν
      · exact hasDerivAt_const _ _
      · exact hasDerivAt_const _ _
      · exact hasDerivAt_const _ _
      · exact hr.smul_const _
    · fin_cases ν <;> simp [turn]
    · fin_cases ν <;> simp [turn]
  · refine (jet_of_height (z := z) (F := fun ν y => ![y⁻¹ • turn t (2 * √y) 0,
      y⁻¹ • turn t (2 * √y) 1, y⁻¹ • turn t (2 * √y) 2, 0] ν) fun ν => ?_).trans rfl
    fin_cases ν
    · exact (hi.smul d0).congr_deriv (by simp [sq]; module)
    · exact (hi.smul d1).congr_deriv (by simp [sq]; module)
    · exact (hi.smul_const _).congr_deriv (by simp [sq, turn])
    · exact hasDerivAt_const _ _

/-- The connection is smooth above the boundary. -/
theorem contDiffOn_connection (t : Fin 3 → 𝔸) : ContDiffOn ℝ ∞ (connection t) {z | 0 < z 3} := by
  refine contDiffOn_pi.2 fun ν => ?_
  fin_cases ν
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact (((contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffOn.sqrt fun z hz => ne_of_gt hz).inv
      fun z hz => (Real.sqrt_pos.2 hz).ne').smul contDiffOn_const

/-- The one-form is smooth above the boundary. -/
theorem contDiffOn_higgs (t : Fin 3 → 𝔸) : ContDiffOn ℝ ∞ (higgs t) {z | 0 < z 3} := by
  have h3 : ContDiffOn ℝ ∞ (fun z : Coord => z 3) {z | 0 < z 3} :=
    (contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffOn
  have hi := h3.inv fun z hz => ne_of_gt hz
  have ha : ContDiffOn ℝ ∞ (fun z : Coord => 2 * √(z 3)) {z | 0 < z 3} :=
    contDiffOn_const.mul (h3.sqrt fun z hz => ne_of_gt hz)
  refine contDiffOn_pi.2 fun ν => ?_
  fin_cases ν
  · exact hi.smul ((ha.cos.smul contDiffOn_const).sub (ha.sin.smul contDiffOn_const))
  · exact hi.smul ((ha.sin.smul contDiffOn_const).add (ha.cos.smul contDiffOn_const))
  · exact hi.smul contDiffOn_const
  · exact contDiffOn_const

/-- The values of the fields are combinations of the triple. -/
theorem connection_mem_and_higgs_mem {S : Submodule ℝ 𝔸} (ht : ∀ a, t a ∈ S) (z : Coord)
    (ν : Fin 4) : connection t z ν ∈ S ∧ higgs t z ν ∈ S := by
  have hs : ∀ (r : ℝ) a, r • t a ∈ S := fun r a => S.smul_mem r (ht a)
  constructor
  · fin_cases ν
    exacts [S.zero_mem, S.zero_mem, S.zero_mem, hs _ 2]
  · fin_cases ν
    exacts [S.smul_mem _ (S.sub_mem (hs _ 0) (hs _ 1)), S.smul_mem _ (S.add_mem (hs _ 0) (hs _ 1)),
      hs _ 2, S.zero_mem]

/-- They differ from the pole of the triple by terms of size `y^(-1/2)`. -/
theorem norm_le (t : Fin 3 → 𝔸) {z : Coord} (hz : 0 < z 3) (ν : Fin 4) :
    ‖connection t z ν‖ ≤ 4 * (‖t 0‖ + ‖t 1‖ + ‖t 2‖) * (√(z 3))⁻¹ ∧
      ‖higgs t z ν - (z 3)⁻¹ • ![t 0, t 1, t 2, 0] ν‖ ≤
        4 * (‖t 0‖ + ‖t 1‖ + ‖t 2‖) * (√(z 3))⁻¹ := by
  have hs := Real.sqrt_pos.2 hz
  have hy : (z 3)⁻¹ * √(z 3) = (√(z 3))⁻¹ := by
    rw [← Real.sqrt_div_self, div_eq_inv_mul]
  have hc : |Real.cos (2 * √(z 3)) - 1| ≤ 2 * √(z 3) := by
    have := Real.abs_cos_sub_cos_le (2 * √(z 3)) 0
    rwa [Real.cos_zero, sub_zero, abs_of_pos (by positivity : 0 < 2 * √(z 3))] at this
  have hn : |Real.sin (2 * √(z 3))| ≤ 2 * √(z 3) :=
    Real.abs_sin_le_abs.trans (abs_of_pos (by positivity)).le
  have key : ∀ (a b : ℝ) (u v : 𝔸), |a| ≤ 2 * √(z 3) → |b| ≤ 2 * √(z 3) →
      ‖(z 3)⁻¹ • (a • u + b • v)‖ ≤ 2 * (‖u‖ + ‖v‖) * (√(z 3))⁻¹ := fun a b u v ha hb => by
    have h : ‖a • u + b • v‖ ≤ 2 * √(z 3) * (‖u‖ + ‖v‖) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, mul_add, Real.norm_eq_abs, Real.norm_eq_abs]
      gcongr
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hz.le), ← hy]
    exact (mul_le_mul_of_nonneg_left h (inv_nonneg.2 hz.le)).trans (le_of_eq (by ring))
  have n0 := norm_nonneg (t 0)
  have n1 := norm_nonneg (t 1)
  have n2 := norm_nonneg (t 2)
  have hr : 0 < (√(z 3))⁻¹ := inv_pos.2 hs
  have hle : 2 * (‖t 0‖ + ‖t 1‖) * (√(z 3))⁻¹ ≤ 4 * (‖t 0‖ + ‖t 1‖ + ‖t 2‖) * (√(z 3))⁻¹ := by
    gcongr ?_ * _
    linarith
  have h0 : 0 ≤ 4 * (‖t 0‖ + ‖t 1‖ + ‖t 2‖) * (√(z 3))⁻¹ := by positivity
  obtain rfl | rfl | rfl | rfl : ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 := by fin_cases ν <;> simp
  · refine ⟨by simpa [connection] using h0, ?_⟩
    rw [show higgs t z 0 - (z 3)⁻¹ • ![t 0, t 1, t 2, 0] 0 = (z 3)⁻¹ •
      ((Real.cos (2 * √(z 3)) - 1) • t 0 + (-Real.sin (2 * √(z 3))) • t 1) by
        simp [higgs, turn]; module]
    exact (key _ _ _ _ hc (by rwa [abs_neg])).trans hle
  · refine ⟨by simpa [connection] using h0, ?_⟩
    rw [show higgs t z 1 - (z 3)⁻¹ • ![t 0, t 1, t 2, 0] 1 = (z 3)⁻¹ •
      (Real.sin (2 * √(z 3)) • t 0 + (Real.cos (2 * √(z 3)) - 1) • t 1) by
        simp [higgs, turn]; module]
    exact (key _ _ _ _ hn hc).trans hle
  · refine ⟨by simpa [connection] using h0, by simpa [higgs, turn] using h0⟩
  · refine ⟨?_, by simpa [higgs] using h0⟩
    rw [show connection t z 3 = (√(z 3))⁻¹ • t 2 from rfl, norm_smul, Real.norm_of_nonneg hr.le,
      mul_comm]
    gcongr
    linarith

end Algebra

section Fields

open KnotModelOne (halfFields components_halfFields)
open scoped ComplexOrder Matrix Matrix.Norms.Frobenius

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}
  {t : Fin 3 → Matrix n n ℂ} (hG : Gauge.IsCompactSimpleUnitaryGroup G)
  (ht : Gauge.IsPrincipalTriple G t)

/-- The fields on the half space, for a compact simple group and a principal triple. -/
def rootFields : Fields (bundle G) :=
  halfFields (connection t) (higgs t) (contDiffOn_connection t) (contDiffOn_higgs t)
    (fun _ hX => (Gauge.mem_span_lieAlgebra_iff hG.isClosed).1 hX)
    (fun z ν => (connection_mem_and_higgs_mem (fun a => Submodule.subset_span (ht.1 a)) z ν).1)
    fun z ν => (connection_mem_and_higgs_mem (fun a => Submodule.subset_span (ht.1 a)) z ν).2

/-- Their components in the standard chart. -/
theorem components_rootFields {z : Coord} (hz : 0 < z 3) (i : (bundle G).ι) :
    (rootFields hG ht).connectionIn chart i z = connection t z ∧
      (rootFields hG ht).higgsIn chart i z = higgs t z :=
  components_halfFields hz i

/-- **They solve the Kapustin–Witten equations.** -/
theorem isSolution_rootFields : IsSolution metric HalfSpace.orientation (rootFields hG ht) := by
  refine Checks.KapustinWittenForms.isSolution_of_exists_chart fun i x _ => ?_
  have hx := coords_mem_domain (mem_source_chart (x : Half))
  have hp := param_coords (mem_source_chart (x : Half))
  have hpos : 0 < coords chart x 3 :=
    (param_mem_interior_iff chart_mem_maximalAtlas hx).1 (by rw [hp]; exact x.2)
  refine ⟨chart, coords chart x, isOrientedChart_chart, ⟨hx, hpos⟩, hp.symm, trivial, ?_⟩
  have hev : ∀ᶠ w : Coord in 𝓝 (coords chart x), 0 < w 3 :=
    (isOpen_lt continuous_const (continuous_apply 3)).mem_nhds hpos
  have hj : ∀ {f g : Coord → Fin 4 → Matrix n n ℂ}, f =ᶠ[𝓝 (coords chart x)] g →
      jet f (coords chart x) = jet g (coords chart x) := fun h =>
    Prod.ext h.self_of_nhds (funext₂ fun μ ν => congrArg (fun L : Coord →L[ℝ] Matrix n n ℂ =>
      L (Pi.single μ 1)) (Filter.EventuallyEq.fderiv_eq (h.mono fun v hv => congrFun hv ν)))
  show jetEquations _ _ _ _ = 0
  rw [hj (hev.mono fun w hw => (components_rootFields hG ht hw i).1),
    hj (hev.mono fun w hw => (components_rootFields hG ht hw i).2), gram_chart hpos.le,
    divCoeff_chart hpos.le]
  exact jetEquations_eq_zero ht.2.1.1 ht.2.1.2.1 ht.2.1.2.2 hpos

include hG ht in
/-- Under a principal triple only eigenvalues of at least two occur, so spin `1/2` does not. -/
theorem eq_zero_of_casimir_eq {X : Matrix n n ℂ} {c : ℝ} (hc : c < 2)
    (hX : X ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    (hs : ∑ a, (t a * (t a * X - X * t a) - (t a * X - X * t a) * t a) = -c • X) : X = 0 := by
  have h := Gauge.two_mul_re_trace_le_casimir hG ht hX
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum, hs, mul_smul_comm,
    Matrix.trace_smul, Complex.smul_re, smul_eq_mul] at h
  obtain ⟨h0, h1⟩ := Complex.le_def.1 (Matrix.posSemidef_conjTranspose_mul_self X).trace_nonneg
  have h0' : 0 ≤ (Xᴴ * X).trace.re := h0
  refine Matrix.trace_conjTranspose_mul_self_eq_zero_iff.1 (Complex.ext ?_ h1.symm)
  show (Xᴴ * X).trace.re = 0
  nlinarith

include hG ht in
/-- The members of a principal triple are not zero. -/
theorem triple_one_ne_zero : t 1 ≠ 0 := fun h1 => by
  obtain ⟨h01, h12, -⟩ := ht.2.1
  have h2 : t 2 = 0 := by rw [← h01, h1, mul_zero, zero_mul, sub_zero]
  have h0 : t 0 = 0 := by rw [← h12, h1, mul_zero, zero_mul, sub_zero]
  obtain ⟨X, hX, Y, -, hXY⟩ := hG.exists_mul_ne_mul
  refine hXY ?_
  rw [eq_zero_of_casimir_eq hG ht two_pos (Submodule.subset_span hX)
    (by simp [Fin.sum_univ_three, h0, h1, h2]), zero_mul, mul_zero]

/-- The fields differ from the pole by terms of size `y^(-1/2)`. -/
theorem norm_rootFields_le {z : Coord} (hz : 0 < z 3) (i : (bundle G).ι) (μ : Fin 4) :
    ‖(rootFields hG ht).connectionIn chart i z μ‖ ≤
        4 * (‖t 0‖ + ‖t 1‖ + ‖t 2‖) * z 3 ^ (1 / 2 - 1 : ℝ) ∧
      ‖(rootFields hG ht).higgsIn chart i z μ -
          (z 3)⁻¹ • (Fin.snoc t 0 : Fin 4 → Matrix n n ℂ) μ‖ ≤
        4 * (‖t 0‖ + ‖t 1‖ + ‖t 2‖) * z 3 ^ (1 / 2 - 1 : ℝ) := by
  have hroot : z 3 ^ (1 / 2 - 1 : ℝ) = (√(z 3))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hz.le]
    norm_num
  have h4 : (Fin.snoc t 0 : Fin 4 → Matrix n n ℂ) = ![t 0, t 1, t 2, 0] := by
    funext ν
    fin_cases ν <;> rfl
  rw [(components_rootFields hG ht hz i).1, (components_rootFields hG ht hz i).2, h4, hroot]
  exact norm_le t hz μ

/-- **They have the Nahm pole of the triple.** -/
theorem isNahmPole_rootFields :
    IsNahmPole metric HalfSpace.orientation t (rootFields hG ht) := by
  refine ⟨⟨fun a => Submodule.subset_span (ht.1 a), ht.2.1⟩, 1 / 2, one_half_pos,
    fun ⟨X, hX, h0, hs⟩ => absurd (eq_zero_of_casimir_eq hG ht (by norm_num) hX hs) h0,
    fun x _ => ⟨chart, PUnit.unit, 1, 1, fun _ => 1, 4 * (‖t 0‖ + ‖t 1‖ + ‖t 2‖),
    ⟨mem_source_chart x, isOrientedChart_chart, isProductChart_chart, subset_univ _⟩,
    ⟨contDiffOn_const, contDiffOn_const, fun z _ => ⟨G.one_mem, G.one_mem, by simp, by simp⟩⟩,
    ⟨fun _ _ => contDiffOn_const, fun z hz => ⟨by simp, ?_⟩⟩, fun z _ hpos μ => ?_,
    fun ℓ _ z₀ _ _ => ⟨fun a => ?_, ?_⟩⟩⟩
  · ext a b
    simp [gram_chart (mem_domain_chart.1 hz), Matrix.one_apply]
  · have h3 : (fun b => ∑ a, (1 : Matrix (Fin 3) (Fin 3) ℝ) a b • t a) = t := by
      funext b
      simp [Matrix.one_apply]
    simp only [h3, Pi.one_apply, one_mul, mul_one, fderiv_one, Pi.zero_apply, zero_apply, add_zero]
    exact norm_rootFields_le hG ht hpos PUnit.unit μ
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [(components_rootFields hG ht hz.2 PUnit.unit).1]
    fin_cases a <;> simp [connection]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [(components_rootFields hG ht hz.2 PUnit.unit).2]
    simp [higgs]

/-- On a constant pair `a = Y dx⁰`, `ϕ = 0` the component of `y L` on `dy ∧ dx⁰` is `√y [t₃, Y]`. -/
theorem scaledLinearization_rootFields {z : Coord} (hz : 0 < z 3) (i : (bundle G).ι)
    {v : fieldValues G} {Y : Matrix n n ℂ}
    (hv : (v : (Fin 4 → Matrix n n ℂ) × (Fin 4 → Matrix n n ℂ)) = (Pi.single 0 Y, 0)) :
    (scaledLinearization metric (rootFields hG ht) chart i (fun _ => v) z).1 3 0 =
      √(z 3) • (t 2 * Y - Y * t 2) := by
  obtain ⟨h1, h2⟩ := components_rootFields hG ht hz i
  have hr : z 3 * (√(z 3))⁻¹ = √(z 3) := by rw [← div_eq_mul_inv, Real.div_sqrt]
  simp only [scaledLinearization, if_pos hz, linearization, h1, h2, hv, gram_chart hz.le,
    fderiv_fun_const]
  simp only [jetLinearization, Prod.smul_fst, Pi.smul_apply]
  rw [starTwo_swap 1 _ 0 3, (starTwo_one_values fun μ ν => by abel).1]
  simp [connection, smul_smul, hr, smul_sub]

/-- On some constant pair the value of `y L` has no derivative at the boundary in the direction of
the normal coordinate. -/
theorem exists_not_differentiableWithinAt (i : (bundle G).ι) :
    ∃ v : fieldValues G, ∀ f : ℝ → Target (Matrix n n ℂ),
      (∀ᶠ s in 𝓝[>] (0 : ℝ), f s = scaledLinearization metric (rootFields hG ht) chart i
        (fun _ => v) (Pi.single 3 s)) → ¬ DifferentiableWithinAt ℝ f (Ioi 0) 0 := by
  obtain ⟨v, hv⟩ : ∃ v : fieldValues G,
      (v : (Fin 4 → Matrix n n ℂ) × (Fin 4 → Matrix n n ℂ)) = (Pi.single 0 (t 0), 0) :=
    ⟨⟨_, fun κ => ⟨by
      by_cases h : κ = 0
      · simpa [h] using Submodule.subset_span (ht.1 0)
      · simp [h], zero_mem _⟩⟩, rfl⟩
  refine ⟨v, fun f hf hd => triple_one_ne_zero hG ht ?_⟩
  let Λ : Target (Matrix n n ℂ) →L[ℝ] Matrix n n ℂ := ContinuousLinearMap.proj 0 ∘L
    ContinuousLinearMap.proj 3 ∘L ContinuousLinearMap.fst ℝ _ _
  have hd' := (Λ.differentiableAt.comp_differentiableWithinAt (0 : ℝ) hd).hasDerivWithinAt
  have hval : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s ∧ (Λ ∘ f) s = √s • t 1 := by
    filter_upwards [hf, self_mem_nhdsWithin] with s hs h
    have e := scaledLinearization_rootFields hG ht (z := Pi.single 3 s) (by simpa using h) i hv
    rw [Pi.single_eq_same, ht.2.1.2.2] at e
    exact ⟨h, (congrArg (fun w : Target (Matrix n n ℂ) => w.1 3 0) hs).trans e⟩
  have hroot : Tendsto (fun s : ℝ => √s) (𝓝[>] 0) (𝓝 0) :=
    (Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero).mono_left nhdsWithin_le_nhds
  have hf0 : (Λ ∘ f) 0 = 0 := tendsto_nhds_unique hd'.continuousWithinAt.tendsto
    (Tendsto.congr' (hval.mono fun s hs => hs.2.symm) (zero_smul ℝ (t 1) ▸ hroot.smul_const (t 1)))
  have hs := hroot.smul ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hd')
  rw [zero_smul] at hs
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hs
  filter_upwards [hval] with s ⟨h, e⟩
  rw [slope_def_module, hf0, sub_zero, sub_zero, e, smul_smul, smul_smul, mul_right_comm,
    Real.mul_self_sqrt h.le, mul_inv_cancel₀ h.ne', one_smul]

/-- **The term of order zero is not smooth at the boundary**: in the standard chart `y L` is not the
expression of an elliptic uniformly degenerate operator with a term of order zero of class `C¹` up
to `y = 0`. -/
theorem not_exists_smooth (i : (bundle G).ι) :
    ¬ ∃ L : (Coord → fieldValues G) → Coord → equationValues G,
      IsEllipticUniformlyDegenerateOn chart L 1 ∧
      ∀ u : Coord → fieldValues G, ∀ z ∈ domain chart, 0 < z 3 → DifferentiableAt ℝ u z →
        (L u z : Target (Matrix n n ℂ)) =
          scaledLinearization metric (rootFields hG ht) chart i u z := by
  rintro ⟨L, ⟨-, a, b, -, hb, -, heq, -⟩, hL'⟩
  obtain ⟨v, hv⟩ := exists_not_differentiableWithinAt hG ht i
  have hc : MapsTo (fun s : ℝ => (Pi.single 3 s : Coord)) (Ici 0) (domain chart) := fun s hs =>
    mem_domain_chart.2 (by simpa using hs)
  refine hv (fun s => (b (Pi.single 3 s) v : equationValues G)) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    have hz : 0 < (Pi.single 3 s : Coord) 3 := by simpa using hs
    have e := heq (fun _ => v) _ (hc hs.le) hz (differentiableAt_const v)
    simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, smul_zero, map_zero,
      Finset.sum_const_zero, zero_add] at e
    rw [← e, hL' _ _ (hc hs.le) hz (differentiableAt_const v)]
  · have h := ((hb.differentiableOn one_ne_zero).comp (s := Ici 0)
      (ContinuousLinearMap.single ℝ (fun _ : Fin 4 => ℝ) 3).differentiable.differentiableOn hc) 0
        self_mem_Ici
    exact ((equationValues G).subtypeL.differentiableAt.comp_differentiableWithinAt (0 : ℝ)
      (h.clm_apply (differentiableWithinAt_const v))).mono Ioi_subset_Ici_self

end Fields

end KapustinWitten.RootPole

end
