/-
Tests of the operators of ends.
-/
import Canon.FloerApplications.TaubesIsomorphism.EndOperator
import Canon.EmbeddedContact.Index.Sanity
import Canon.FloerApplications.TaubesIsomorphism.NormalOperator.Sanity
import Canon.Lemmas.FloerApplications.Taubes.CanonicalFraming
import Canon.Lemmas.FloerApplications.Taubes.CarriedToComplex
import Canon.Lemmas.FloerApplications.Taubes.EllipticDeformation
import Canon.Lemmas.FloerApplications.Taubes.FlatTube
import Canon.Lemmas.FloerApplications.Taubes.ScalarFraming
import Canon.Lemmas.GaugeAnalysis.CanonicalFraming.Main
import Canon.Lemmas.GaugeAnalysis.CanonicalFraming.NegativeHyperbolic
import Canon.Lemmas.GaugeAnalysis.CanonicalFraming.PotentialNonexamples
import Canon.Lemmas.GaugeAnalysis.CanonicalFraming.ShearFlow
import Canon.Lemmas.InstantonFloer.RelSignNegRow
import Canon.Lemmas.InstantonFloer.TransportUnique

/-!
# Tests of the operators of ends

The operator `∂ₛ + i ∂ₜ + c` multiplies the Fourier mode `exp (μ s + 2π i n t)` by
`μ - 2π n + c`.  At the core of the elliptic tube the potential is the rotation speed, a scalar,
and at the axis of the saddle it anticommutes with `i`, so that its complex linear part is zero.
In the operator of the end the linearised side is `s ≥ 0`.  At a nondegenerate cover of the
core it is bijective and the empty border is canonical; on the flat tube, where `S` is zero, it is
still bijective, while a degenerate scalar has no canonical framing; the potential `c z + a z̄`
deforms to `c`.  Any two canonical framings of one potential, along whatever deformations, have
relative sign one.  Constants are no admitted fields, as they do not decay forward; a constant
switched off for `s ≥ 0` is one, and backward exponential growth is excluded, as are fields with a
kink or of another period.  A potential that is not symmetric, periodic and smooth has no canonical
framing.  The potential of a negative hyperbolic cover, with two negative real eigenvalues of the time-one
map, deforms as well.  For a flow that does not commute with its derivative the order in `Φ' Φ⁻¹` is seen.
-/

noncomputable section

namespace FarFloer.Taubes.EndOperatorSanity

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Manifold3 EmbeddedContact

/-- The scalar potential `c`. -/
abbrev scalar (c : ℝ) : ℂ →L[ℝ] ℂ := (c : ℂ) • ContinuousLinearMap.id ℝ ℂ

theorem mulI_apply (z : ℂ) : mulI z = Complex.I * z := rfl

theorem complexPart_apply (L : ℂ →L[ℝ] ℂ) (z : ℂ) :
    complexPart L z = (1 / 2 : ℝ) • (L z - Complex.I * L (Complex.I * z)) := rfl

/-- A complex linear map is its own complex part. -/
theorem complexPart_of_commutes {L : ℂ →L[ℝ] ℂ}
    (h : ∀ z, L (Complex.I * z) = Complex.I * L z) : complexPart L = L := by
  ext z
  rw [complexPart_apply, h, ← mul_assoc, Complex.I_mul_I, Complex.real_smul]
  push_cast
  ring

theorem complexPart_scalar (c : ℝ) : complexPart (scalar c) = scalar c :=
  complexPart_of_commutes fun z => by
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    ring

/-- An antilinear map has no complex part. -/
theorem complexPart_conj : complexPart Complex.conjCLE.toContinuousLinearMap = 0 := by
  ext z
  rw [complexPart_apply]
  simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_mul, Complex.conj_I]
  rw [← mul_assoc, mul_neg, Complex.I_mul_I]
  simp

/-- The mode `exp (μ s + 2π i n t)` is multiplied by `μ - 2π n + c`. -/
theorem cylinderOperator_mode (μ c : ℝ) (n : ℤ) (s t : ℝ) :
    cylinderOperator (fun _ _ => scalar c)
        (fun s t => Complex.exp ((μ * s : ℝ) + (2 * Real.pi * n * t : ℝ) * Complex.I)) s t =
      ((μ - 2 * Real.pi * n + c : ℝ) : ℂ) *
        Complex.exp ((μ * s : ℝ) + (2 * Real.pi * n * t : ℝ) * Complex.I) := by
  have hs : HasDerivAt
      (fun s' : ℝ => Complex.exp ((μ * s' : ℝ) + (2 * Real.pi * n * t : ℝ) * Complex.I))
      (Complex.exp ((μ * s : ℝ) + (2 * Real.pi * n * t : ℝ) * Complex.I) * μ) s := by
    simpa using ((((hasDerivAt_id s).const_mul μ).ofReal_comp).add_const
      ((2 * Real.pi * n * t : ℝ) * Complex.I : ℂ)).cexp
  have ht : HasDerivAt
      (fun t' : ℝ => Complex.exp ((μ * s : ℝ) + (2 * Real.pi * n * t' : ℝ) * Complex.I))
      (Complex.exp ((μ * s : ℝ) + (2 * Real.pi * n * t : ℝ) * Complex.I) *
        (((2 * Real.pi * n : ℝ) : ℂ) * Complex.I)) t := by
    simpa using (((((hasDerivAt_id t).const_mul (2 * Real.pi * n)).ofReal_comp).mul_const
      Complex.I).const_add ((μ * s : ℝ) : ℂ)).cexp
  simp only [cylinderOperator, hs.deriv, ht.deriv, smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul]
  push_cast
  linear_combination (2 * (Real.pi : ℂ) * n *
    Complex.exp (μ * s + 2 * Real.pi * n * t * Complex.I)) * Complex.I_mul_I

theorem switchedPotential_of_nonneg (S S₀ : ℝ → ℂ →L[ℝ] ℂ) {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    switchedPotential S S₀ s t = S t := by
  rw [switchedPotential, Real.smoothTransition.zero_of_nonpos (neg_nonpos.2 hs)]
  module

theorem switchedPotential_of_le (S S₀ : ℝ → ℂ →L[ℝ] ℂ) {s : ℝ} (hs : s ≤ -1) (t : ℝ) :
    switchedPotential S S₀ s t = S₀ t := by
  rw [switchedPotential, Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ -s)]
  module

/-- A constant that is switched off for `s ≥ 0` is an admitted field. -/
theorem switched_mem_cylinderFields (a : ℂ) :
    (fun s _ => (Real.smoothTransition (-s) : ℂ) * a) ∈ cylinderFields := by
  have hle : ∀ s : ℝ, ‖(Real.smoothTransition (-s) : ℂ) * a‖ ≤ ‖a‖ := fun s => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg a) (Real.smoothTransition.le_one _)
  refine ⟨?_, fun s t => rfl, ⟨1, one_pos, 0, fun s hs t => ?_⟩, fun η hη => ⟨‖a‖, fun s hs t => ?_⟩⟩
  · exact (Complex.ofRealCLM.contDiff.comp
      (Real.smoothTransition.contDiff.comp contDiff_fst.neg)).mul contDiff_const
  · simp [Real.smoothTransition.zero_of_nonpos (neg_nonpos.2 hs)]
  · exact (hle s).trans (le_mul_of_one_le_right (norm_nonneg a)
      (Real.one_le_exp (by nlinarith [mul_nonpos_iff.2 (Or.inl ⟨hη.le, hs⟩)])))

/-- A non-zero constant does not decay forward. -/
theorem const_notMem_cylinderFields {a : ℂ} (ha : a ≠ 0) :
    (fun _ _ => a) ∉ cylinderFields := by
  rintro ⟨-, -, ⟨δ, hδ, C, hC⟩, -⟩
  have h : Tendsto (fun s : ℝ => C * Real.exp (-δ * s)) atTop (𝓝 0) := by
    simpa [neg_mul] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hδ)).const_mul C
  exact ha (norm_le_zero_iff.1 (ge_of_tendsto h
    (eventually_atTop.2 ⟨0, fun s hs => hC s hs 0⟩)))

/-- Exponential growth backward is excluded, however fast the forward decay. -/
theorem exp_notMem_cylinderFields : (fun s _ => (Real.exp (-s) : ℂ)) ∉ cylinderFields := by
  rintro ⟨-, -, -, h⟩
  obtain ⟨C, hC⟩ := h (1 / 2) one_half_pos
  have hb : ∀ s : ℝ, 0 ≤ s → Real.exp ((1 / 2) * s) ≤ C := fun s hs => by
    have h1 := hC (-s) (by linarith) 0
    simp only [neg_neg, Complex.norm_real] at h1
    rw [Real.norm_of_nonneg (Real.exp_pos _).le,
      show Real.exp s = Real.exp ((1 / 2) * s) * Real.exp (-(1 / 2) * -s) by
        rw [← Real.exp_add]; ring_nf] at h1
    exact le_of_mul_le_mul_right h1 (Real.exp_pos _)
  have h2 := hb (2 * |C|) (by positivity)
  have h3 := Real.add_one_le_exp ((1 / 2) * (2 * |C|))
  linarith [le_abs_self C]

/-- A scalar potential is nondegenerate exactly off the integer multiples of `2π`. -/
theorem isNondegeneratePotential_scalar_iff (c : ℝ) :
    IsNondegeneratePotential (fun _ => scalar c) ↔ ∀ n : ℤ, c ≠ 2 * Real.pi * n := by
  constructor
  · intro h n hn
    have h1 := congrFun (h (fun t => Complex.exp ((c * t : ℝ) * Complex.I)) ?_ ?_ ?_) 0
    · simp at h1
    · exact fun t => ((((hasDerivAt_id t).const_mul c).ofReal_comp).mul_const
        Complex.I).cexp.differentiableAt
    · intro t
      have e : Complex.exp (((c * (t + 1) : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((c * t : ℝ) : ℂ) * Complex.I) *
            Complex.exp (n * (2 * Real.pi * Complex.I)) := by
        rw [← Complex.exp_add, hn]; push_cast; ring_nf
      simpa [Complex.exp_int_mul_two_pi_mul_I] using e
    · intro t
      have hd : HasDerivAt (fun t : ℝ => Complex.exp ((c * t : ℝ) * Complex.I))
          (Complex.exp ((c * t : ℝ) * Complex.I) * ((c : ℂ) * Complex.I)) t := by
        simpa using ((((hasDerivAt_id t).const_mul c).ofReal_comp).mul_const Complex.I).cexp
      simp only [hd.deriv, smul_apply, ContinuousLinearMap.id_apply,
        smul_eq_mul]
      linear_combination (Complex.exp ((c * t : ℝ) * Complex.I) * c) * Complex.I_mul_I
  · exact fun hc => isNondegeneratePotential_const hc

/-- Exponential growth backward is excluded also for a field that vanishes forward. -/
theorem switched_exp_notMem_cylinderFields :
    (fun s _ => ((Real.smoothTransition (-s) * Real.exp (-s) : ℝ) : ℂ)) ∉ cylinderFields := by
  rintro ⟨-, -, -, h⟩
  obtain ⟨C, hC⟩ := h (1 / 2) one_half_pos
  have hb : ∀ s : ℝ, 1 ≤ s → Real.exp ((1 / 2) * s) ≤ C := fun s hs => by
    have h1 := hC (-s) (by linarith) 0
    simp only [neg_neg, Complex.norm_real, Real.smoothTransition.one_of_one_le hs, one_mul] at h1
    rw [Real.norm_of_nonneg (Real.exp_pos _).le,
      show Real.exp s = Real.exp ((1 / 2) * s) * Real.exp (-(1 / 2) * -s) by
        rw [← Real.exp_add]; ring_nf] at h1
    exact le_of_mul_le_mul_right h1 (Real.exp_pos _)
  have h2 := hb (2 * |C| + 1) (by linarith [abs_nonneg C])
  have h3 := Real.add_one_le_exp ((1 / 2) * (2 * |C| + 1))
  linarith [le_abs_self C]

/-- A nondegenerate scalar has a canonical framing. -/
theorem exists_isCanonicalFraming_scalar {c : ℝ} (hc : ∀ n : ℤ, c ≠ 2 * Real.pi * n) :
    ∃ b, IsCanonicalFraming (fun _ => scalar c) b :=
  ⟨_, isCanonicalFraming_emptyBorder hc⟩

section ConstantFamily

open NullMap SingularInstanton

/-- Along the identity of the zero space exactly the borders oriented like the empty one are
carried to a complex framing. -/
theorem isCarriedToComplex_null_iff (b : Border Null Null) :
    IsCarriedToComplex (fun _ => (id : Null → Null)) id id ((⊤ : Submodule ℝ Null) : Set Null)
        ((⊤ : Submodule ℝ Null) : Set Null) univ b ↔
      relSign (id : Null → Null) ((⊤ : Submodule ℝ Null) : Set Null) (⊤ : Submodule ℝ Null) univ
        b empty = 1 :=
  isCarriedToComplex_const_iff isLinearMap_zero (fun _ _ => trivial) (fun _ _ => rfl) bijOn_id
    isComplexFraming_empty ⟨rfl, rfl⟩ b

/-- The empty border is carried to a complex framing. -/
theorem isCarriedToComplex_empty :
    IsCarriedToComplex (fun _ => (id : Null → Null)) id id ((⊤ : Submodule ℝ Null) : Set Null)
      ((⊤ : Submodule ℝ Null) : Set Null) univ empty :=
  (isCarriedToComplex_null_iff empty).2 (relSign_self isFraming_empty trivial trivial rfl)

/-- Non-example: a framing of the other orientation is not. -/
theorem not_isCarriedToComplex_reversedUnit :
    ¬ IsCarriedToComplex (fun _ => (id : Null → Null)) id id ((⊤ : Submodule ℝ Null) : Set Null)
      ((⊤ : Submodule ℝ Null) : Set Null) univ reversedUnit := fun h => by
  absurd relSign_reversedUnit_empty.symm.trans ((isCarriedToComplex_null_iff reversedUnit).1 h)
  decide

/-- The choice of the complex framing is harmless: a border carried along a deformation is a
canonical framing, and it is carried with the sign one to every complex framing of its index at
the end of the deformation. -/
theorem isCanonicalFraming_and_transportSign {P : ℝ → ℝ → ℂ →L[ℝ] ℂ} {S : ℝ → ℂ →L[ℝ] ℂ}
    {b : Border CylinderField CylinderField} (hP : IsEllipticDeformation P S)
    (h : IsCarriedToComplex (fun r => cylinderOperator (switchedPotential (P r) fun t => complexPart (S t))) rotateField rotateField cylinderFields cylinderFields
      cylinderForms b) :
    IsCanonicalFraming S b ∧ ∀ c : Border CylinderField CylinderField,
      c.IsComplexFraming (cylinderOperator (switchedPotential (P 1) fun t => complexPart (S t)))
          rotateField rotateField cylinderFields cylinderFields cylinderForms →
        b.n + c.m = c.n + b.m →
          TransportSign (fun r => cylinderOperator (switchedPotential (P r) fun t => complexPart (S t))) cylinderFields cylinderFields cylinderForms b c 1 :=
  ⟨⟨P, hP, h⟩, fun _ hc hidx => IsEllipticDeformation.transportSign hP h hc hidx⟩

/-- Along one deformation the canonical orientation is unique: two borders of one index carried
along it are canonical framings of relative sign one. -/
theorem isCanonicalFraming_and_relSign_eq_one {P : ℝ → ℝ → ℂ →L[ℝ] ℂ} {S : ℝ → ℂ →L[ℝ] ℂ}
    {b b' : Border CylinderField CylinderField} (hP : IsEllipticDeformation P S)
    (h : IsCarriedToComplex (fun r => cylinderOperator (switchedPotential (P r) fun t => complexPart (S t))) rotateField rotateField cylinderFields cylinderFields
      cylinderForms b)
    (h' : IsCarriedToComplex (fun r => cylinderOperator (switchedPotential (P r) fun t => complexPart (S t))) rotateField rotateField cylinderFields cylinderFields
      cylinderForms b')
    (hidx : b.n + b'.m = b'.n + b.m) :
    IsCanonicalFraming S b ∧ IsCanonicalFraming S b' ∧
      relSign (cylinderOperator (switchedPotential S fun t => complexPart (S t)))
        cylinderFields cylinderFields cylinderForms b b' = 1 :=
  ⟨⟨P, hP, h⟩, ⟨P, hP, h'⟩, IsEllipticDeformation.relSign_eq_one hP h h' hidx⟩

/-- **The choice of the deformation is harmless**: any two canonical framings of one potential,
carried along whatever deformations to whatever complex framings, have relative sign one. -/
theorem relSign_eq_one_of_canonical {S : ℝ → ℂ →L[ℝ] ℂ} {b b' : Border CylinderField CylinderField}
    (h : IsCanonicalFraming S b) (h' : IsCanonicalFraming S b') :
    relSign (cylinderOperator (switchedPotential S fun t => complexPart (S t)))
      cylinderFields cylinderFields cylinderForms b b' = 1 :=
  GaugeAnalysis.relSign_eq_one_of_isCanonicalFraming h h'

end ConstantFamily

section Stretched

open SingularInstanton

/-- The potential `z ↦ c z + a z̄`, which is complex linear only for `a = 0`. -/
abbrev stretched (c a : ℝ) : ℂ →L[ℝ] ℂ :=
  scalar c + a • Complex.conjCLE.toContinuousLinearMap

theorem stretched_apply (c a : ℝ) (z : ℂ) :
    stretched c a z = (c : ℂ) * z + (a : ℂ) * (starRingEnd ℂ) z := by
  simp

/-- The complex part of `c z + a z̄` is `c`, so for `a ≠ 0` it is not complex linear. -/
theorem complexPart_stretched (c a : ℝ) : complexPart (stretched c a) = scalar c := by
  ext z
  rw [complexPart_apply, stretched_apply, stretched_apply, map_mul, Complex.conj_I,
    Complex.real_smul]
  simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  push_cast
  linear_combination ((1 / 2 : ℂ) * ((a : ℂ) * (starRingEnd ℂ) z - (c : ℂ) * z)) * Complex.I_mul_I

/-- For `|b| < c < 2π` the potential `c z + b z̄` is nondegenerate: in the coordinates
`√(c + b) x + i √(c - b) y` it is the scalar `√(c² - b²)`. -/
theorem isNondegeneratePotential_stretched {c b : ℝ} (hb : |b| < c) (hc : c < 2 * Real.pi) :
    IsNondegeneratePotential fun _ => stretched c b := by
  intro ξ hd hp he
  have hb' := abs_lt.1 hb
  set p := Real.sqrt (c + b)
  set q := Real.sqrt (c - b)
  have hp2 : p ^ 2 = c + b := Real.sq_sqrt (by linarith)
  have hq2 : q ^ 2 = c - b := Real.sq_sqrt (by linarith)
  have hp0 : 0 < p := Real.sqrt_pos.2 (by linarith)
  have hq0 : 0 < q := Real.sqrt_pos.2 (by linarith)
  let L : ℂ →L[ℝ] ℂ :=
    Complex.reCLM.smulRight (p : ℂ) + Complex.imCLM.smulRight ((q : ℂ) * Complex.I)
  have hω : ∀ n : ℤ, p * q ≠ 2 * Real.pi * n := fun n hn => by
    have h1 : 0 < p * q := mul_pos hp0 hq0
    have h2 : p * q ≤ c := by nlinarith [sq_nonneg (p - q)]
    rcases le_or_gt n 0 with h | h
    · have : (n : ℝ) ≤ 0 := Int.cast_nonpos.2 h
      nlinarith [Real.two_pi_pos]
    · have : (1 : ℝ) ≤ n := by exact_mod_cast h
      nlinarith [Real.two_pi_pos]
  have hz : ∀ t, HasDerivAt (fun t => L (ξ t)) (L (deriv ξ t)) t := fun t =>
    L.hasFDerivAt.comp_hasDerivAt t (hd t).hasDerivAt
  have h0 := (isNondegeneratePotential_scalar_iff _).2 hω (fun t => L (ξ t))
    (fun t => (hz t).differentiableAt) (fun t => by simp only [hp t]) fun t => by
      have h := he t
      rw [(hz t).deriv]
      rw [stretched_apply] at h
      have hr := congrArg Complex.re h
      have hi := congrArg Complex.im h
      simp at hr hi
      apply Complex.ext <;> simp [L]
      · linear_combination q * hr + (q * (ξ t).re) * hp2
      · linear_combination p * hi + (p * (ξ t).im) * hq2
  funext t
  have h1 := congrFun h0 t
  have hr := congrArg Complex.re h1
  have hi := congrArg Complex.im h1
  simp [L, hp0.ne', hq0.ne'] at hr hi
  exact Complex.ext hr hi

/-- The potential `c z + a z̄` of an elliptic orbit, complex linear only for `a = 0`, deforms to
the scalar `c` through nondegenerate potentials. -/
theorem isEllipticDeformation_stretched {c a : ℝ} (ha : |a| < c) (hc : c < 2 * Real.pi) :
    IsEllipticDeformation (fun r _ => stretched c ((1 - r) * a)) fun _ => stretched c a := by
  refine ⟨by simp, by fun_prop, fun r hr => ⟨contDiff_const, fun _ => rfl, fun t v w => ?_,
    isNondegeneratePotential_stretched ?_ hc⟩, fun t v => ?_⟩
  · simp [Complex.inner]
    ring
  · rw [abs_mul, abs_of_nonneg (by linarith [hr.2] : 0 ≤ 1 - r)]
    exact (mul_le_of_le_one_left (abs_nonneg a) (by linarith [hr.1])).trans_lt ha
  · simp
    ring

/-- So a border carried along that deformation to a complex framing, the backward side keeping the
scalar `c`, is a canonical framing of the potential `c z + a z̄`. -/
theorem isCanonicalFraming_stretched {c a : ℝ} (ha : |a| < c) (hc : c < 2 * Real.pi)
    {b : Border CylinderField CylinderField}
    (h : IsCarriedToComplex
      (fun r => cylinderOperator (switchedPotential (fun _ => stretched c ((1 - r) * a))
        fun _ => scalar c))
      rotateField rotateField cylinderFields cylinderFields cylinderForms b) :
    IsCanonicalFraming (fun _ => stretched c a) b :=
  ⟨_, isEllipticDeformation_stretched ha hc, by simp only [complexPart_stretched]; exact h⟩

/-- The complex border with one unknown, one equation and the matrix `1`, on the cylinder. -/
def unitBorder : Border CylinderField CylinderField :=
  Border.ofComplex (fun f s t => Complex.I * f s t) 1 1 0 0 1

theorem isFraming_unitBorder (c : ℝ) :
    unitBorder.IsFraming (cylinderOperator fun _ _ => scalar c) cylinderFields cylinderFields
      cylinderForms := by
  have hψ : ∀ j, unitBorder.ψ j = 0 := fun j => by
    simp [unitBorder, Border.ofComplex, Border.ψ]
    exact fun _ => rfl
  have hM : unitBorder.M = (1 : Matrix (Fin (1 * 2)) (Fin (1 * 2)) ℝ) := Matrix.ext fun i j => by
    fin_cases i <;> fin_cases j <;>
      simp [unitBorder, Border.ofComplex, Border.M, Fin.divNat, Fin.modNat, Matrix.one_apply] <;> rfl
  have hQ : ∀ u, unitBorder.Q u = 0 := fun u => funext fun i => by
    simp [unitBorder, Border.ofComplex, Border.Q]; exact ite_self _
  refine ⟨fun j => by rw [hψ]; exact cylinderSubmodule.zero_mem,
    fun i => ⟨0, 0, 0, funext fun u => by simp [hQ]⟩, fun u _ v _ => by simp [hQ],
    fun r u _ => by simp [hQ], fun f hf y => ?_⟩
  obtain ⟨u, ⟨hu, hu'⟩, huniq⟩ := existsUnique_cylinderFields c hf
  refine ⟨(u, y), ⟨hu, Prod.ext ?_ ?_⟩, fun x hx => ?_⟩
  · simp [Border.extend, hψ, hu']
  · simp [Border.extend, hQ, hM]
    exact Matrix.one_mulVec y
  · have h1 := congrArg Prod.fst hx.2
    have h2 := congrArg Prod.snd hx.2
    simp [Border.extend, hψ, hQ, hM] at h1 h2
    exact Prod.ext (huniq x.1 ⟨hx.1, h1⟩) ((Matrix.one_mulVec _).symm.trans h2)

/-- Non-example: for a nondegenerate scalar the empty border is canonical, and along the same
constant deformation the unit border with an equation reversed is not carried to a complex
framing. -/
theorem isCanonicalFraming_and_not_reversed {c : ℝ} (hc : ∀ n : ℤ, c ≠ 2 * Real.pi * n) :
    IsCanonicalFraming (fun _ => scalar c) emptyBorder ∧
      ¬ IsCarriedToComplex
        (fun _ => cylinderOperator (switchedPotential (fun _ => scalar c)
          fun _ => complexPart (scalar c)))
        rotateField rotateField cylinderFields cylinderFields cylinderForms
        (unitBorder.negRow ⟨0, Nat.two_pos⟩) := by
  refine ⟨isCanonicalFraming_emptyBorder hc, fun h => ?_⟩
  rw [switchedPotential_scalar] at h
  obtain ⟨⟨E, hE, hlin⟩, -⟩ := isLinearOn_scalar c
  obtain rfl : E = cylinderSubmodule := SetLike.coe_injective hE
  have hcomm : ∀ u ∈ cylinderSubmodule, cylinderOperator (fun _ _ => scalar c) (rotateField u) =
      rotateField (cylinderOperator (fun _ _ => scalar c) u) := fun u _ =>
    funext₂ fun s t => cylinderOperator_rotateField u fun z => by simp; ring
  have he : IsCarriedToComplex (fun _ => cylinderOperator fun _ _ => scalar c) rotateField
      rotateField (cylinderSubmodule : Set CylinderField) cylinderSubmodule cylinderForms
      emptyBorder :=
    ⟨emptyBorder, isComplexFraming_emptyBorder c, transportSign_emptyBorder c⟩
  have h1 := IsCarriedToComplex.relSign_eq_one (fun _ _ => hlin) (fun _ => rotateField_mem) hcomm
    (fun _ => rotateField_mem) rotateField_rotateField h he rfl
  have hu : unitBorder.IsComplexFraming (cylinderOperator fun _ _ => scalar c) rotateField
      rotateField (cylinderSubmodule : Set CylinderField) cylinderSubmodule cylinderForms :=
    ⟨1, 1, 0, 0, 1, rfl, fun _ _ i => by simp, isFraming_unitBorder c⟩
  have h2 := relSign_eq_one_of_isComplexFraming hlin (fun _ => rotateField_mem) hcomm
    (fun _ => rotateField_mem) rotateField_rotateField hu (isComplexFraming_emptyBorder c) rfl
  rw [relSign_negRow_left ?_ cylinderSubmodule.zero_mem
    (fun a ha b hb => cylinderSubmodule.sub_mem ha hb), h2] at h1
  · norm_num at h1
  · rintro q ⟨s, t, w, rfl⟩
    exact ⟨s, t, -w, rfl⟩

end Stretched

section Orbit

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
  (J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x)
  (ψ : (x : M) → TangentSpace (𝓡 3) x) (φ : ℝ → M → M) (x : M)

/-- Where the linearised flow `Φ` is invertible the operator takes the constant `Φ v` after time
zero to `-i Φ' v`: this is the equation `Φ' = i S Φ`. -/
theorem endOperator_flow {τ s t : ℝ}
    (h : (EmbeddedContact.framedFlow α J ψ φ x (τ * t)).IsInvertible) (hs : 0 ≤ s) (v : ℂ) :
    endOperator α J ψ φ x τ (fun _ _ => EmbeddedContact.framedFlow α J ψ φ x (τ * t) v) s t =
      -(Complex.I * deriv (fun t' => EmbeddedContact.framedFlow α J ψ φ x (τ * t')) t v) := by
  simp [endOperator, cylinderOperator, switchedPotential_of_nonneg _ _ hs, asymptoticPotential,
    h.inverse_apply_self, mulI]

/-- Before time `-1` the operator of any end is complex linear. -/
theorem endOperator_rotateField {τ s : ℝ} (hs : s ≤ -1) (f : CylinderField) (t : ℝ) :
    endOperator α J ψ φ x τ (rotateField f) s t =
      Complex.I * endOperator α J ψ φ x τ f s t :=
  cylinderOperator_rotateField f fun z => by
    rw [switchedPotential_of_le _ _ hs, complexPart_commutes]

end Orbit

section Tube

open EmbeddedContact.EllipticTube

/-- At the `τ`-long trajectory of the core of the elliptic tube the potential is `τ c`. -/
theorem asymptoticPotential_core (c τ t : ℝ) :
    asymptoticPotential (EllipticTube.form c) (structureMap c) (fun p => frameU c p.1) (flow c)
      corePoint τ t = scalar (τ * c) := by
  have hF : (fun t' : ℝ => framedFlow (EllipticTube.form c) (structureMap c)
      (fun p => frameU c p.1) (flow c) corePoint (τ * t')) =
      fun t' => Complex.exp ((c * (τ * t') : ℝ) * Complex.I) • ContinuousLinearMap.id ℝ ℂ :=
    funext fun t' => IndexTests.framedFlow_core c (τ * t')
  have hd : HasDerivAt
      (fun t' : ℝ => Complex.exp ((c * (τ * t') : ℝ) * Complex.I) • ContinuousLinearMap.id ℝ ℂ)
      ((Complex.exp ((c * (τ * t) : ℝ) * Complex.I) * ((c * τ : ℝ) * Complex.I)) •
        ContinuousLinearMap.id ℝ ℂ) t := by
    have h : HasDerivAt (fun t' : ℝ => Complex.exp ((c * (τ * t') : ℝ) * Complex.I))
        (Complex.exp ((c * (τ * t) : ℝ) * Complex.I) * ((c * τ : ℝ) * Complex.I)) t := by
      simpa [mul_assoc] using
        ((((hasDerivAt_id t).const_mul τ).const_mul c).ofReal_comp.mul_const Complex.I).cexp
    exact h.smul_const (ContinuousLinearMap.id ℝ ℂ)
  have hinv : (Complex.exp ((c * (τ * t) : ℝ) * Complex.I) •
      ContinuousLinearMap.id ℝ ℂ).inverse =
      Complex.exp (-((c * (τ * t) : ℝ) * Complex.I)) • ContinuousLinearMap.id ℝ ℂ :=
    ContinuousLinearMap.inverse_eq
      (by ext z; simp [← mul_assoc, ← Complex.exp_add]) (by ext z; simp [← mul_assoc, ← Complex.exp_add])
  unfold asymptoticPotential
  rw [hF, hd.deriv, IndexTests.framedFlow_core, hinv]
  ext z
  simp only [neg_apply, ContinuousLinearMap.comp_apply, mulI_apply,
    smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  have he : Complex.exp ((c * (τ * t) : ℝ) * Complex.I) *
      Complex.exp (-((c * (τ * t) : ℝ) * Complex.I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  push_cast at he ⊢
  linear_combination (-(c : ℂ) * τ * Complex.I * Complex.I * z) * he +
    (-(c : ℂ) * τ * z) * Complex.I_mul_I

/-- So the operator of the end at the core is `∂ₛ + i ∂ₜ + τ c`. -/
theorem endOperator_core (c τ : ℝ) :
    endOperator (EllipticTube.form c) (structureMap c) (fun p => frameU c p.1) (flow c)
      corePoint τ = cylinderOperator fun _ _ => scalar (τ * c) := by
  unfold endOperator
  congr 1
  funext s t
  simp only [switchedPotential, asymptoticPotential_core, complexPart_scalar]
  module

/-- At the axis of the saddle the potential is `z ↦ -τ σ i z̄` for the speed `σ`. -/
theorem asymptoticPotential_axis (σ a τ t : ℝ) (z : ℂ) :
    asymptoticPotential (SaddleTube.saddleForm σ) (SaddleStructure.structureMap σ)
      (SaddleStructure.field σ) (SaddleTube.flow σ) (SaddleTube.axis a) τ t z =
      -((τ * σ : ℝ) : ℂ) * Complex.I * (starRingEnd ℂ) z := by
  let A : ℝ → ℂ →L[ℝ] ℂ := fun v => Complex.reCLM.smulRight ((Real.exp (σ * v) : ℝ) : ℂ) +
    Complex.imCLM.smulRight (((Real.exp (-(σ * v)) : ℝ) : ℂ) * Complex.I)
  have hA : framedFlow (SaddleTube.saddleForm σ) (SaddleStructure.structureMap σ)
      (SaddleStructure.field σ) (SaddleTube.flow σ) (SaddleTube.axis a) = A := by
    rw [IndexTests.framedFlow_saddle]
    funext v
    ext w
    rw [IndexTests.saddlePath_apply]
    apply Complex.ext <;> simp [A] <;> ring
  have hd : HasDerivAt (fun t' => A (τ * t'))
      (Complex.reCLM.smulRight ((Real.exp (σ * (τ * t)) * (σ * τ) : ℝ) : ℂ) +
        Complex.imCLM.smulRight
          (((Real.exp (-(σ * (τ * t))) * -(σ * τ) : ℝ) : ℂ) * Complex.I)) t := by
    refine HasDerivAt.add ?_ ?_
    · refine (ContinuousLinearMap.smulRightL ℝ ℂ ℂ Complex.reCLM).hasFDerivAt.comp_hasDerivAt t ?_
      simpa using (((hasDerivAt_id t).const_mul τ).const_mul σ).exp.ofReal_comp
    · refine (ContinuousLinearMap.smulRightL ℝ ℂ ℂ Complex.imCLM).hasFDerivAt.comp_hasDerivAt t ?_
      simpa using ((((hasDerivAt_id t).const_mul τ).const_mul σ).neg.exp.ofReal_comp).mul_const
        Complex.I
  have hinv : (A (τ * t)).inverse = A (-(τ * t)) :=
    ContinuousLinearMap.inverse_eq
      (by ext w; apply Complex.ext <;> simp [A, -Complex.ofReal_exp, mul_assoc, ← Real.exp_add])
      (by ext w; apply Complex.ext <;> simp [A, -Complex.ofReal_exp, mul_assoc, ← Real.exp_add])
  unfold asymptoticPotential
  rw [hA, hd.deriv, hinv]
  have he : Real.exp (σ * (τ * t)) * Real.exp (-(σ * (τ * t))) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  apply Complex.ext <;> simp [A, mulI_apply, -Complex.ofReal_exp]
  · linear_combination (σ * τ * z.im) * he
  · linear_combination (σ * τ * z.re) * he

/-- Non-example: the potential at a hyperbolic orbit has no complex part. -/
theorem complexPart_axis (σ a τ t : ℝ) :
    complexPart (asymptoticPotential (SaddleTube.saddleForm σ) (SaddleStructure.structureMap σ)
      (SaddleStructure.field σ) (SaddleTube.flow σ) (SaddleTube.axis a) τ t) = 0 := by
  ext z
  rw [complexPart_apply, asymptoticPotential_axis, asymptoticPotential_axis, map_mul,
    Complex.conj_I, zero_apply, Complex.real_smul]
  linear_combination (((1 / 2 : ℝ) : ℂ) * ((τ * σ : ℝ) : ℂ) * Complex.I * (starRingEnd ℂ) z) *
    (-Complex.I_mul_I)

/-- At the axis the operator of the end takes the constant `1` to `-τ σ i` after time zero and
to zero before time `-1`, where it is complex linear. -/
theorem endOperator_axis_one (σ a τ s t : ℝ) :
    (0 ≤ s → endOperator (SaddleTube.saddleForm σ) (SaddleStructure.structureMap σ)
        (SaddleStructure.field σ) (SaddleTube.flow σ) (SaddleTube.axis a) τ (fun _ _ => 1) s t =
      -((τ * σ : ℝ) : ℂ) * Complex.I) ∧
    (s ≤ -1 → endOperator (SaddleTube.saddleForm σ) (SaddleStructure.structureMap σ)
        (SaddleStructure.field σ) (SaddleTube.flow σ) (SaddleTube.axis a) τ (fun _ _ => 1) s t =
      0) := by
  unfold endOperator
  constructor <;> intro hs <;> simp only [cylinderOperator, deriv_const]
  · rw [switchedPotential_of_nonneg _ _ hs, asymptoticPotential_axis]
    simp
  · rw [switchedPotential_of_le _ _ hs, complexPart_axis]
    simp

/-- At a nondegenerate cover of the core the end operator is bijective and the empty border is a
canonical framing of it. -/
theorem endOperator_core_bijective {c : ℝ} {k : ℕ} (hc : ∀ n : ℤ, (k : ℝ) * c ≠ n) :
    (∀ f ∈ cylinderFields, ∃! u, u ∈ cylinderFields ∧
      endOperator (EllipticTube.form c) (structureMap c) (fun p => frameU c p.1) (flow c) corePoint
        (k * (2 * Real.pi)) u = f) ∧
    IsCanonicalFraming (asymptoticPotential (EllipticTube.form c) (structureMap c)
      (fun p => frameU c p.1) (flow c) corePoint (k * (2 * Real.pi))) emptyBorder := by
  have h : ∀ n : ℤ, (k : ℝ) * (2 * Real.pi) * c ≠ 2 * Real.pi * n := fun n he =>
    hc n (mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith))
  refine ⟨fun f hf => by rw [endOperator_core]; exact existsUnique_cylinderFields _ hf, ?_⟩
  rw [funext (asymptoticPotential_core c _)]
  exact isCanonicalFraming_emptyBorder h

/-- A canonical framing exists only for a nondegenerate potential. -/
theorem isNondegeneratePotential_of_isCanonicalFraming {S : ℝ → ℂ →L[ℝ] ℂ}
    {b : SingularInstanton.Border CylinderField CylinderField} (h : IsCanonicalFraming S b) :
    IsNondegeneratePotential S := by
  obtain ⟨P, ⟨h0, -, hP, -⟩, -⟩ := h
  exact h0 ▸ (hP 0 ⟨le_rfl, zero_le_one⟩).2.2.2

/-- Non-example: the potential of a degenerate cover has no canonical framing. -/
theorem not_isCanonicalFraming_degenerate (n : ℤ)
    (b : SingularInstanton.Border CylinderField CylinderField) :
    ¬ IsCanonicalFraming (fun _ => scalar (2 * Real.pi * n)) b := fun h =>
  (isNondegeneratePotential_scalar_iff _).1 (isNondegeneratePotential_of_isCanonicalFraming h) n rfl

/-- Where both sides are degenerate, on the flat tube, the end operator is still bijective on the
admitted functions. -/
theorem endOperator_flat_bijective (x : SolidTube) (τ : ℝ) {f : CylinderField}
    (hf : f ∈ cylinderFields) :
    ∃! u, u ∈ cylinderFields ∧
      endOperator (SaddleTube.saddleForm 0) (SaddleStructure.structureMap 0)
        (SaddleStructure.field 0) (SaddleTube.flow 0) x τ u = f := by
  rw [FlatTube.endOperator_flat]
  exact existsUnique_cylinderFields 0 hf

/-- A canonical framing frames the operator of the end. -/
theorem isFraming_of_isCanonicalFraming {S : ℝ → ℂ →L[ℝ] ℂ}
    {b : SingularInstanton.Border CylinderField CylinderField} (h : IsCanonicalFraming S b) :
    b.IsFraming (cylinderOperator (switchedPotential S fun t => complexPart (S t)))
      cylinderFields cylinderFields cylinderForms := by
  obtain ⟨P, ⟨rfl, -⟩, c, -, ⟨-, N, r, g, -, -, -, -, -, hs⟩⟩ := h
  refine (SingularInstanton.isFraming_of_relSign_ne_zero (g := g 0) fun h0 => ?_).1
  simp only at hs
  rw [h0] at hs
  simp at hs

/-- The potential at the axis of the saddle is symmetric. -/
theorem asymptoticPotential_axis_symm (σ a τ t : ℝ) (v w : ℂ) :
    ⟪asymptoticPotential (SaddleTube.saddleForm σ) (SaddleStructure.structureMap σ)
        (SaddleStructure.field σ) (SaddleTube.flow σ) (SaddleTube.axis a) τ t v, w⟫ =
      ⟪v, asymptoticPotential (SaddleTube.saddleForm σ) (SaddleStructure.structureMap σ)
        (SaddleStructure.field σ) (SaddleTube.flow σ) (SaddleTube.axis a) τ t w⟫ := by
  simp only [asymptoticPotential_axis, Complex.inner]
  simp
  ring

/-- A potential with a canonical framing has a monodromy `Φ` with `det (Φ - 1) > 0`, so the orbit
is elliptic or negative hyperbolic. -/
theorem planeDet_pos_of_isCanonicalFraming {S : ℝ → ℂ →L[ℝ] ℂ}
    {b : SingularInstanton.Border CylinderField CylinderField} (h : IsCanonicalFraming S b)
    {F : ℝ → ℂ →L[ℝ] ℂ} (hF0 : F 0 = 1)
    (hF : ∀ t, HasDerivAt F (mulI.comp (S t) * F t) t) :
    0 < ((F 1 - 1) 1).re * ((F 1 - 1) Complex.I).im -
      ((F 1 - 1) 1).im * ((F 1 - 1) Complex.I).re := by
  obtain ⟨P, hP, -⟩ := h
  exact IsEllipticDeformation.planeDet_pos hP hF0 hF

/-- Non-example: the potential at the axis of the saddle, a hyperbolic orbit with positive
eigenvalues, has no elliptic deformation. -/
theorem not_isEllipticDeformation_axis {σ τ : ℝ} (h : τ * σ ≠ 0) (a : ℝ)
    (P : ℝ → ℝ → ℂ →L[ℝ] ℂ) :
    ¬ IsEllipticDeformation P (asymptoticPotential (SaddleTube.saddleForm σ)
      (SaddleStructure.structureMap σ) (SaddleStructure.field σ) (SaddleTube.flow σ)
      (SaddleTube.axis a) τ) := by
  have e : asymptoticPotential (SaddleTube.saddleForm σ) (SaddleStructure.structureMap σ)
      (SaddleStructure.field σ) (SaddleTube.flow σ) (SaddleTube.axis a) τ =
      fun _ => antilinear (τ * σ) := by
    funext t
    ext z
    rw [asymptoticPotential_axis]
    rfl
  exact e ▸ not_isEllipticDeformation_antilinear h P

/-- So it has no canonical framing. -/
theorem not_isCanonicalFraming_axis {σ τ : ℝ} (h : τ * σ ≠ 0) (a : ℝ)
    (b : SingularInstanton.Border CylinderField CylinderField) :
    ¬ IsCanonicalFraming (asymptoticPotential (SaddleTube.saddleForm σ)
      (SaddleStructure.structureMap σ) (SaddleStructure.field σ) (SaddleTube.flow σ)
      (SaddleTube.axis a) τ) b := fun ⟨P, hP, _⟩ => not_isEllipticDeformation_axis h a P hP

/-- Non-example: the antilinear potential `z ↦ -a i z̄` has no elliptic deformation. -/
theorem not_isEllipticDeformation_conj {a : ℝ} (ha : a ≠ 0) (P : ℝ → ℝ → ℂ →L[ℝ] ℂ) :
    ¬ IsEllipticDeformation P fun _ =>
      (-(a : ℂ) * Complex.I) • Complex.conjCLE.toContinuousLinearMap :=
  not_isEllipticDeformation_antilinear ha P

end Tube

section Cylinder

open SaddleCylinder

attribute [local instance] Canon.Models.RiemannSphereOnePoint.sphereChartedSpace

/-- The link with the normal operator: on the cylinder over the axis of the saddle its value on
the vector `∂S`, at `exp (2π x)`, is the end operator after time zero, and that of its complex
linear part the end operator before time `-1`. -/
theorem normalOperator_cylinder {σ : ℝ} {f : ℂ → ℂ} (x : ℝ)
    (hf : DifferentiableAt ℝ f (Real.exp (2 * Real.pi * x) : ℂ)) :
    let g : CylinderField := fun S t => f (Complex.exp ((2 * Real.pi : ℝ) * (S + t * Complex.I)))
    let E := endOperator (SaddleTube.saddleForm σ) (SaddleStructure.structureMap σ)
      (SaddleStructure.field σ) (SaddleTube.flow σ) (SaddleTube.axis 0) 1 g x 0
    let w : ℂ := (Real.exp (2 * Real.pi * x) : ℂ)
    let D := fun b : ℝ => normalOperator (SaddleCylinder.form σ) (str σ) cyl (fun _ _ => b)
      (planeSection f) () (w : OnePoint ℂ) ((2 * Real.pi : ℝ) * w)
    (0 ≤ x → D 0 = (0, (!₂[E.re, E.im, 0] : RadialForm.Space3))) ∧
      (x ≤ -1 → D 1 = (0, (!₂[E.re, E.im, 0] : RadialForm.Space3))) := by
  intro g E w D
  set r := Real.exp (2 * Real.pi * x) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hw : w ≠ 0 := Complex.ofReal_ne_zero.2 hr0.ne'
  set L : ℂ →L[ℝ] ℂ := fderiv ℝ f w with hL
  have hfd : HasFDerivAt f L w := hf.hasFDerivAt
  have he : Complex.exp ((2 * Real.pi : ℝ) * ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) = w := by
    simp [w, Complex.ofReal_exp]
  have hgs : HasDerivAt (fun S => g S 0) ((2 * Real.pi * r) • L 1) x := by
    have h : HasDerivAt
        (fun S : ℝ => Complex.exp ((2 * Real.pi : ℝ) * ((S : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)))
        ((2 * Real.pi * r : ℝ) • (1 : ℂ)) x := by
      refine (((hasDerivAt_id x).ofReal_comp.add_const
        (((0 : ℝ) : ℂ) * Complex.I)).const_mul ((2 * Real.pi : ℝ) : ℂ)).cexp.congr_deriv ?_
      rw [show ((id x : ℝ) : ℂ) = (x : ℂ) from rfl, he]
      simp [w, Complex.real_smul, -Complex.ofReal_exp]
      ring
    have := hfd.comp_hasDerivAt_of_eq x h he.symm
    rwa [map_smul] at this
  have hgt : HasDerivAt (g x) ((2 * Real.pi * r) • L Complex.I) 0 := by
    have h : HasDerivAt
        (fun t : ℝ => Complex.exp ((2 * Real.pi : ℝ) * ((x : ℂ) + (t : ℂ) * Complex.I)))
        ((2 * Real.pi * r : ℝ) • Complex.I) 0 := by
      refine ((((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).const_add
        (x : ℂ)).const_mul ((2 * Real.pi : ℝ) : ℂ)).cexp.congr_deriv ?_
      rw [show ((id (0 : ℝ) : ℝ) : ℂ) = ((0 : ℝ) : ℂ) from rfl, he]
      simp [w, Complex.real_smul, -Complex.ofReal_exp]
      ring
    have := hfd.comp_hasDerivAt_of_eq 0 h he.symm
    rwa [map_smul] at this
  have hg : g x 0 = f w := congrArg f he
  obtain ⟨c, hc⟩ := map_axis (w : OnePoint ℂ)
  have hI : HasFDerivAt (fun z => Complex.I * f z) (Complex.I • L) w := hfd.const_mul Complex.I
  have hz : ((2 * Real.pi : ℝ) : ℂ) * w = (2 * Real.pi * r) • (1 : ℂ) := by
    simp [w, hr, Complex.real_smul, -Complex.ofReal_exp]
  constructor <;> intro hx
  · have hE : E = (2 * Real.pi * r) • L 1 + Complex.I * ((2 * Real.pi * r) • L Complex.I) +
        -((1 * σ : ℝ) : ℂ) * Complex.I * (starRingEnd ℂ) (f w) := by
      simp only [E, endOperator, cylinderOperator, hgs.deriv, hgt.deriv, hg,
        switchedPotential_of_nonneg _ _ hx, asymptoticPotential_axis]
    simp only [D, hz, map_smul, normalOperator, sub_apply, zero_div]
    rw [NormalOperatorSanity.normalEquation_planeSection σ hw hfd,
      NormalOperatorSanity.linearisedEquation_planeSection σ hw hfd, hE]
    refine Prod.ext (by simp) (PiLp.ext fun i => ?_)
    fin_cases i <;> simp [w, div_eq_mul_inv, -Complex.ofReal_exp] <;> field_simp <;> ring
  · have hE : E = (2 * Real.pi * r) • L 1 + Complex.I * ((2 * Real.pi * r) • L Complex.I) := by
      simp only [E, endOperator, cylinderOperator, hgs.deriv, hgt.deriv,
        switchedPotential_of_le _ _ hx, complexPart_axis, zero_apply, add_zero]
    simp only [D, hz, map_smul, normalOperator, sub_apply, smul_apply, add_apply, rotateForm,
      ContinuousLinearMap.comp_apply]
    rw [NormalOperatorSanity.normalEquation_planeSection σ hw hfd,
      NormalOperatorSanity.linearisedEquation_planeSection σ hw hfd,
      NormalOperatorSanity.rotate_planeSection,
      NormalOperatorSanity.normalEquation_planeSection σ hw hI,
      NormalOperatorSanity.linearisedEquation_planeSection σ hw hI, hc,
      NormalOperatorSanity.complexStructure_axis, hE]
    refine Prod.ext (by simp) (PiLp.ext fun i => ?_)
    fin_cases i <;> simp [w, div_eq_mul_inv, -Complex.ofReal_exp] <;> field_simp <;> ring

end Cylinder

/-! ### Order and non-examples -/

section Order

open SingularInstanton

/-- For a shear, which does not commute with its derivative, `Φ' Φ⁻¹` and not `Φ⁻¹ Φ'` enters: at
time one the operator sends the constant `1 + i` to `-i`. -/
theorem endOperator_noncommuting :
    endOperator (RadialForm.radialForm (fun _ => 1) fun _ => 1) (fun _ => GaugeAnalysis.ShearFlow.turn)
      (fun _ => (!₂[1, 0, 0] : RadialForm.Space3)) (fun s => GaugeAnalysis.ShearFlow.shear s)
      (0 : RadialForm.Space3) 1 (fun _ _ => 1 + Complex.I) 0 1 = -Complex.I :=
  GaugeAnalysis.ShearFlow.endOperator_shear

/-- Non-examples: complex linear nondegenerate potentials that fail one of symmetry, periodicity
and smoothness have no canonical framing. -/
theorem not_isCanonicalFraming_irregular (b : Border CylinderField CylinderField) :
    ¬ IsCanonicalFraming (fun _ =>
        ((Real.pi : ℂ) + Complex.I) • ContinuousLinearMap.id ℝ ℂ) b ∧
      ¬ IsCanonicalFraming (fun t => scalar (Real.pi / 2 + t)) b ∧
      ¬ IsCanonicalFraming (fun t => scalar (Real.pi + |Real.sin (Real.pi * t)|)) b :=
  ⟨fun ⟨P, hP, _⟩ => GaugeAnalysis.not_isEllipticDeformation_skew P hP,
    fun ⟨P, hP, _⟩ => GaugeAnalysis.not_isEllipticDeformation_ramp P hP,
    fun ⟨P, hP, _⟩ => GaugeAnalysis.not_isEllipticDeformation_kink P hP⟩

/-- Non-examples: a switched sine of period `2π` and a switched absolute sine are not admitted
fields. -/
theorem irregular_notMem_cylinderFields :
    (fun s t => ((Real.smoothTransition (-s) * Real.sin t : ℝ) : ℂ)) ∉ cylinderFields ∧
      (fun s t => ((Real.smoothTransition (-s) * |Real.sin (Real.pi * t)| : ℝ) : ℂ)) ∉
        cylinderFields :=
  ⟨GaugeAnalysis.sin_notMem_cylinderFields, GaugeAnalysis.kink_notMem_cylinderFields⟩

/-- Elliptic covers are not the only ones: the potential `π z + a exp (2π i t) z̄` has linearised
flow with the two negative real eigenvalues `-exp a` and `-exp (-a)` at time one, as a negative
hyperbolic cover has, and it deforms through nondegenerate potentials to the complex linear `π`;
a border carried along that deformation is a canonical framing of it. -/
theorem isCanonicalFraming_negative_hyperbolic (a : ℝ) :
    let S := GaugeAnalysis.negativeHyperbolicPotential a
    (∃ F : ℝ → ℂ →L[ℝ] ℂ, F 0 = 1 ∧ (∀ t, HasDerivAt F (mulI.comp (S t) * F t) t) ∧
        F 1 (1 + Complex.I) = (-Real.exp a) • (1 + Complex.I) ∧
        F 1 (1 - Complex.I) = (-Real.exp (-a)) • (1 - Complex.I)) ∧
      (∃ P, IsEllipticDeformation P S ∧ ∀ t, P 1 t = scalar Real.pi) ∧
      ∀ b, IsCarriedToComplex
          (fun r => cylinderOperator (switchedPotential
            (GaugeAnalysis.negativeHyperbolicPotential ((1 - r) * a)) fun _ => scalar Real.pi))
          (fun f s t => Complex.I * f s t) (fun f s t => Complex.I * f s t) cylinderFields
          cylinderFields cylinderForms b →
        IsCanonicalFraming S b :=
  ⟨GaugeAnalysis.exists_monodromy_negativeHyperbolic a,
    ⟨_, GaugeAnalysis.isEllipticDeformation_negativeHyperbolic a, fun t => by
      ext z; simp [GaugeAnalysis.negativeHyperbolicPotential_apply]⟩,
    fun _ h => GaugeAnalysis.isCanonicalFraming_negativeHyperbolic a h⟩

end Order

end FarFloer.Taubes.EndOperatorSanity

end
