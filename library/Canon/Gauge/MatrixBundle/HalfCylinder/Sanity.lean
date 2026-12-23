/-
Tests for connections on a half cylinder, anti-self-duality, energy and exponential convergence.
-/
import Canon.Gauge.MatrixBundle.HalfCylinder
import Canon.Gauge.MatrixBundle.Sanity
import Canon.Gauge.GaugeEquivalence.Sanity
import Canon.Lemmas.Gauge.HalfCylinder.GaugeInvariance
import Canon.Lemmas.Gauge.HalfCylinder.TemporalGauge
import Canon.Lemmas.Manifold.FlatTorusVolumeMeasure
import Canon.Lemmas.Manifold.HodgeStarInverse
import Canon.Lemmas.Riemannian.Warped
import Canon.Manifold.HodgeStar.Sanity
import Canon.Manifold.Orientation.Euclidean
import Canon.Riemannian.VolumeMeasure.Sanity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Tests for `Gauge.MatrixBundle.HalfCylinderConnection`

A static connection `ρ` has no electric field, is anti-self-dual exactly when `ρ` is flat, has then
energy zero and converges to `ρ`.  On `ℝ³ × [0, ∞)` the `SU(2)`-connection `J (c t dx₂ + x₀ dx₁)`
is anti-self-dual exactly for `c = -1`, has `|F|² = 2 + 2 c²` and infinite energy; on the flat
three-torus the connection `exp (-t) J dx₀` has energy one.  With `φ` the electric field of a
static connection is `-d_a φ`.  For `SU(n)` exactly one gauge transformation that is the identity
at time zero leads to a connection with `φ = 0`.  Gauge equivalence is an equivalence relation that
preserves anti-self-duality and, for `SU(n)`, the energy; it restricts to gauge equivalence of the
slices, so does not relate a flat slice to a curved one; `exp t` adds one to `φ`, and `cos f + sin
f J` with `f = t (1 + x₀)` carries the trivial connection to `t J dx₀ + (1 + x₀) J dt`.  `exp (-t)`
decays exponentially; constants, `1 / (1 + t²)` and `exp (-t) sin (exp (2 t))` do not with all
derivatives.  The energy density does not depend on the orthonormal frame, and for unitary groups
not on the trivialisation.
-/

noncomputable section

namespace Gauge.HalfCylinderSanity

open Set Bundle Module MeasureTheory Filter MatrixBundle MatrixBundle.HalfCylinderConnection
  MatrixBundleSanity
open scoped Manifold ContDiff Matrix.Norms.L2Operator Topology ENNReal

set_option maxSynthPendingDepth 3

/-- Three-space. -/
abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The flat metric of three-space. -/
abbrev metric3 : ContMDiffRiemannianMetric (𝓡 3) ∞ R3 (fun x : R3 => TangentSpace (𝓡 3) x) :=
  Riemannian.flatMetric R3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

section Static

variable {P : MatrixBundle (𝓡 3) M G}

/-- The connection on the half cylinder that is `ρ` at every time, with `φ = 0`. -/
def static (ρ : P.Connection) : HalfCylinderConnection P where
  spatial _ := ρ
  temporal _ _ _ := 0
  smoothOn_spatial i x₀ := (ρ.smoothOn i x₀).comp contDiff_snd.contDiffOn fun _ hp => hp.2
  smoothOn_temporal _ := contMDiffOn_const
  temporal_mem_lieAlgebra _ _ _ _ _ := ConnectionSanity.zero_mem_lieAlgebra G
  temporal_compatible _ _ _ _ _ _ := by simp

/-- A static connection has no electric field. -/
theorem electricField_static (ρ : P.Connection) (i : P.ι) (t : ℝ) (x : M)
    (v : TangentSpace (𝓡 3) x) : (static ρ).electricField i t x v = 0 := by
  show derivWithin (fun _ : ℝ => ρ.form i x ![v]) (Ici 0) t -
    (NormedSpace.fromTangentSpace (0 : 𝔸) (mfderiv (𝓡 3) 𝓘(ℝ, 𝔸) (fun _ => (0 : 𝔸)) x v) +
      (ρ.form i x ![v] * 0 - 0 * ρ.form i x ![v])) = 0
  rw [derivWithin_fun_const]
  simp [mfderiv_const]

variable (g : ContMDiffRiemannianMetric (𝓡 3) ∞ R3 (fun x : M => TangentSpace (𝓡 3) x))
  (o : Manifold.Orientation (𝓡 3) M)

/-- A static connection is anti-self-dual exactly when it is flat. -/
theorem isAntiSelfDual_static_iff (ρ : P.Connection) :
    (static ρ).IsAntiSelfDual g o ↔ ρ.IsFlat := by
  classical
  constructor
  · intro h i x hx
    let a : (y : M) → TangentSpace (𝓡 3) y [⋀^Fin 2]→L[ℝ] 𝔸 :=
      fun y => if y = x then ρ.curvature i y else 0
    have hax : a x = ρ.curvature i x := if_pos rfl
    have ha : Manifold.hodgeStar g o 1 a = 0 := by
      funext y
      by_cases hy : y = x
      · subst hy
        rw [Manifold.hodgeStar_congr_at g o hax]
        refine ContinuousAlternatingMap.ext fun w => ?_
        have hw : w = ![w 0] := funext fun j => by fin_cases j; rfl
        rw [hw]
        exact neg_eq_zero.1 ((h i 0 le_rfl y hx (w 0)).symm.trans (electricField_static ρ i 0 y _))
      · rw [Manifold.hodgeStar_congr_at g o (η' := 0) (show a y = 0 from if_neg hy), map_zero]
    rw [← hax, Manifold.eq_zero_of_hodgeStar_two_form_eq_zero g o finrank_euclideanSpace_fin ha]
    rfl
  · intro h i t _ x hx v
    refine (electricField_static ρ i t x v).trans ?_
    show (0 : 𝔸) = -Manifold.hodgeStar g o 1 (ρ.curvature i) x ![v]
    rw [Manifold.hodgeStar_congr_at g o (η' := 0) (h i x hx), map_zero]
    exact neg_zero.symm

/-- A static connection converges exponentially to itself. -/
theorem convergesExponentially_static (ρ : P.Connection) :
    (static ρ).ConvergesExponentially ρ :=
  ⟨1, one_pos, fun _ _ _ _ _ _ => ⟨0, fun _ _ _ _ => by simp [static]⟩⟩

/-- Gauge equivalence is reflexive. -/
theorem gaugeEquivalent_refl (A : HalfCylinderConnection P) : A.GaugeEquivalent A := by
  refine ⟨⟨fun _ _ _ => 1, fun _ => contMDiffOn_const, fun _ _ _ _ _ => G.one_mem,
    fun _ _ _ _ _ => isUnit_one, fun _ _ _ _ _ => by simp, fun i j _ _ x hx => ?_⟩, fun i t _ x _ =>
      ⟨fun v => ?_, ?_⟩⟩
  · rw [mul_one, P.transition_mul j i j x ⟨⟨hx.2, hx.1⟩, hx.2⟩, P.transition_self j x hx.2]
  · simp only [Ring.inverse_one, one_mul, mul_one, mfderiv_const]
    exact (add_zero _).symm
  · simp

/-- Only the values at times `t ≥ 0` over the members of the cover count: connections that agree
there are gauge equivalent. -/
theorem gaugeEquivalent_of_eqOn (A A' : HalfCylinderConnection P)
    (h : ∀ i, ∀ t ≥ 0, ∀ x ∈ P.baseSet i,
      (A'.spatial t).form i x = (A.spatial t).form i x ∧ A'.temporal i t x = A.temporal i t x) :
    A.GaugeEquivalent A' := by
  obtain ⟨u, hu⟩ := gaugeEquivalent_refl A
  refine ⟨u, fun i t ht x hx => ⟨fun v => ?_, ?_⟩⟩
  · rw [(h i t ht x hx).1]
    exact (hu i t ht x hx).1 v
  · rw [(h i t ht x hx).2]
    exact (hu i t ht x hx).2

end Static

/-! ### Connections on product bundles -/

variable (hadd : ∀ X ∈ lieAlgebra G, ∀ Y ∈ lieAlgebra G, X + Y ∈ lieAlgebra G)

/-- The connection form `c A + B` on the trivial bundle. -/
def combination (A B : Gauge.Connection (𝓡 3) M G) (c : ℝ) : Gauge.Connection (𝓡 3) M G where
  toFun := c • A.toFun + B.toFun
  smooth' := (A.smooth'.const_smul c).add B.smooth'
  mem_lieAlgebra' x v := hadd _ (ConnectionSanity.smul_mem_lieAlgebra (A.mem_lieAlgebra' x v) c) _
    (B.mem_lieAlgebra' x v)

/-- The connection `h t A + B` on the half cylinder of the product bundle, with `φ = 0`. -/
def moving (A B : Gauge.Connection (𝓡 3) M G) (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) :
    HalfCylinderConnection (product (𝓡 3) M G) where
  spatial t := ofForm (combination hadd A B (h t))
  temporal _ _ _ := 0
  smoothOn_spatial i x₀ :=
    ((hh.comp contDiff_fst).contDiffOn.smul
      (((A.smooth' x₀).mono inter_subset_left).comp contDiff_snd.contDiffOn fun _ hp => hp.2)).add
      (((B.smooth' x₀).mono inter_subset_left).comp contDiff_snd.contDiffOn fun _ hp => hp.2)
  smoothOn_temporal _ := contMDiffOn_const
  temporal_mem_lieAlgebra _ _ _ _ _ := ConnectionSanity.zero_mem_lieAlgebra G
  temporal_compatible _ _ _ _ _ _ := by simp [product]

/-- The electric field of `h t A + B` is `h' A`. -/
theorem electricField_moving (A B : Gauge.Connection (𝓡 3) M G) (h : ℝ → ℝ)
    (hh : ContDiff ℝ ∞ h) {t : ℝ} (ht : 0 ≤ t) (x : M) (v : TangentSpace (𝓡 3) x) :
    (moving hadd A B h hh).electricField PUnit.unit t x v = deriv h t • A x ![v] := by
  have hd : HasDerivWithinAt (fun s => h s • A x ![v] + B x ![v]) (deriv h t • A x ![v]) (Ici 0) t :=
    (((hh.differentiable (by simp)).differentiableAt.hasDerivAt.smul_const _).add_const
      _).hasDerivWithinAt
  show derivWithin (fun s => h s • A x ![v] + B x ![v]) (Ici 0) t -
    (NormedSpace.fromTangentSpace (0 : 𝔸) (mfderiv (𝓡 3) 𝓘(ℝ, 𝔸) (fun _ => (0 : 𝔸)) x v) +
      (_ * 0 - 0 * _)) = _
  rw [hd.derivWithin (uniqueDiffOn_Ici 0 t ht)]
  simp [mfderiv_const]

/-- The curvature of the slice of `h t A + B` at time `t`. -/
theorem curvature_moving (A B : Gauge.Connection (𝓡 3) M G) (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h)
    (t : ℝ) (x : M) (u v : TangentSpace (𝓡 3) x) :
    ((moving hadd A B h hh).spatial t).curvature PUnit.unit x ![u, v] =
      h t • Manifold.extDeriv (𝓡 3) A.toFun x ![u, v] +
        Manifold.extDeriv (𝓡 3) B.toFun x ![u, v] +
        ((h t • A x ![u] + B x ![u]) * (h t • A x ![v] + B x ![v]) -
          (h t • A x ![v] + B x ![v]) * (h t • A x ![u] + B x ![u])) := by
  refine (ConnectionSanity.curvature_apply (combination hadd A B (h t)) x u v).trans ?_
  have hd : Manifold.extDeriv (𝓡 3) (combination hadd A B (h t)).toFun =
      h t • Manifold.extDeriv (𝓡 3) A.toFun + Manifold.extDeriv (𝓡 3) B.toFun := by
    rw [show (combination hadd A B (h t)).toFun = h t • A.toFun + B.toFun from rfl,
      Manifold.extDeriv_add (A.smooth'.const_smul _) B.smooth', Manifold.extDeriv_smul]
  rw [hd]
  rfl

/-- The static connection `a + φ dt` of the product bundle. -/
def withTemporal (A : Gauge.Connection (𝓡 3) M G) (φ : M → 𝔸)
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, 𝔸) ∞ φ) (hG : ∀ x, φ x ∈ lieAlgebra G) :
    HalfCylinderConnection (product (𝓡 3) M G) where
  spatial _ := ofForm A
  temporal _ _ := φ
  smoothOn_spatial i x₀ :=
    ((A.smooth' x₀).mono inter_subset_left).comp contDiff_snd.contDiffOn fun _ hp => hp.2
  smoothOn_temporal _ := (hφ.comp contMDiff_snd).contMDiffOn
  temporal_mem_lieAlgebra _ _ _ x _ := hG x
  temporal_compatible _ _ _ _ _ _ := by simp [product]

/-- The electric field of a static connection with `φ` is `-d_a φ = -(dφ + [a, φ])`. -/
theorem electricField_withTemporal (A : Gauge.Connection (𝓡 3) M G) (φ : M → 𝔸)
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, 𝔸) ∞ φ) (hG : ∀ x, φ x ∈ lieAlgebra G) (t : ℝ) (x : M)
    (v : TangentSpace (𝓡 3) x) :
    (withTemporal A φ hφ hG).electricField PUnit.unit t x v =
      -A.covariantExtDeriv
        (fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 3) y) (Fin 0) (φ y))
        x ![v] := by
  rw [TwistedCohomologySanity.covariantExtDeriv_function A φ x
    ((hφ x).mdifferentiableAt (by simp)) v]
  show derivWithin (fun _ : ℝ => A x ![v]) (Ici 0) t - _ = _
  simp only [derivWithin_fun_const, Pi.zero_apply, zero_sub]
  rfl

/-! ### Gauge transformations -/

/-- Gauge equivalent connections on the half cylinder of a product bundle have gauge equivalent
slices. -/
theorem gaugeEquivalent_slice {A A' : HalfCylinderConnection (product (𝓡 3) M G)}
    (h : A.GaugeEquivalent A') {t : ℝ} (ht : 0 ≤ t) :
    Gauge.GaugeEquivalent (toForm (A.spatial t)) (toForm (A'.spatial t)) := by
  obtain ⟨u, hu⟩ := h
  refine ⟨⟨u.toFun PUnit.unit t, contMDiffOn_univ.1 ((u.smoothOn PUnit.unit).comp
    (contMDiff_const.prodMk contMDiff_id).contMDiffOn fun x _ => ⟨ht, trivial⟩),
    fun x => u.mem _ t ht x trivial, fun x => u.isUnit _ t ht x trivial,
    fun x => u.inverse_mem _ t ht x trivial⟩, fun x v => (hu _ t ht x trivial).1 v⟩

/-- A flat static connection of the product bundle is not gauge equivalent to one that is not
flat. -/
theorem not_gaugeEquivalent_static {n : ℕ}
    {A B : Gauge.Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin n) ℂ)}
    (hA : A.IsFlat) (hB : ¬ B.IsFlat) :
    ¬ (static (ofForm A)).GaugeEquivalent (static (ofForm B)) := fun h =>
  hB ((GaugeEquivalenceSanity.isFlat_iff_of_gaugeEquivalent_specialUnitaryGroup
    (gaugeEquivalent_slice h le_rfl)).1 hA)

/-- A gauge transformation `exp t` adds one to the coefficient of `dt`: the sign and side of
`u⁻¹ ∂u/∂t`. -/
theorem temporal_of_carries_exp (P : MatrixBundle.{0} (𝓡 3) R3 (⊤ : Submonoid ℝ)) (i : P.ι)
    (hi : P.baseSet i = univ) (u : HalfCylinderConnection.GaugeTransformation P) (A A' : HalfCylinderConnection P)
    (hu : ∀ t x, u.toFun i t x = Real.exp t) (h : u.Carries A A') :
    A'.temporal i 0 0 = A.temporal i 0 0 + 1 := by
  have hd : derivWithin (fun s => u.toFun i s 0) (Ici 0) 0 = 1 := by
    rw [funext fun s => hu s 0, (Real.hasDerivAt_exp 0).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Ici 0 0 self_mem_Ici), Real.exp_zero]
  rw [(h i 0 le_rfl 0 (hi ▸ trivial)).2, hd, hu]
  simp

/-! ### The example on three-space -/

/-- The Lie algebra of `SU(2)` is closed under sums. -/
theorem su2_add : ∀ X ∈ lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ),
    ∀ Y ∈ lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ),
      X + Y ∈ lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ) :=
  fun _ hX _ hY => ConnectionSanity.add_mem_lieAlgebra_specialUnitaryGroup hX hY

/-- The diagonal matrix with entries `i`, `-i`. -/
abbrev J : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, -Complex.I]

/-- The connection `J dx₂`. -/
def JdZ : Gauge.Connection (𝓡 3) R3 (Matrix.specialUnitaryGroup (Fin 2) ℂ) :=
  Connection.ofContDiff (fun _ => (EuclideanSpace.proj (2 : Fin 3)).smulRight J) contDiff_const
    fun _ _ => ConnectionSanity.smul_mem_lieAlgebra ConnectionSanity.diag_mem_lieAlgebra _

/-- The connection `x₀ J dx₁`. -/
def xJdY : Gauge.Connection (𝓡 3) R3 (Matrix.specialUnitaryGroup (Fin 2) ℂ) :=
  Connection.ofContDiff
    (fun x => (EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ) x •
      (EuclideanSpace.proj (1 : Fin 3)).smulRight J)
    ((EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).contDiff.smul contDiff_const)
    fun _ _ => ConnectionSanity.smul_mem_lieAlgebra
      (ConnectionSanity.smul_mem_lieAlgebra ConnectionSanity.diag_mem_lieAlgebra _) _

/-- The connection `J (c t dx₂ + x₀ dx₁)`. -/
def example3 (c : ℝ) :
    HalfCylinderConnection (product (𝓡 3) R3 (Matrix.specialUnitaryGroup (Fin 2) ℂ)) :=
  moving su2_add JdZ xJdY (fun t => c * t) (contDiff_const.mul contDiff_id)

/-- Its electric field is `c J dx₂`. -/
theorem electricField_example3 (c : ℝ) {t : ℝ} (ht : 0 ≤ t) (x v : R3) :
    (example3 c).electricField PUnit.unit t x v = (c * v 2) • J := by
  refine (electricField_moving su2_add JdZ xJdY _ _ ht x v).trans ?_
  have hd : deriv (fun s : ℝ => c * s) t = c := by simp
  exact (congrArg (· • _) hd).trans (smul_smul c (v 2) J)

/-- Its curvature on a slice is `J dx₀ ∧ dx₁`. -/
theorem curvature_example3 (c t : ℝ) (x u v : R3) :
    ((example3 c).spatial t).curvature PUnit.unit x ![u, v] = (u 0 * v 1 - v 0 * u 1) • J := by
  refine (ConnectionSanity.curvature_apply_normedSpace
    (combination su2_add JdZ xJdY (c * t)) x u v).trans ?_
  have hf : ∀ a b : R3, fderiv ℝ (fun y : R3 => (c * t) • (a 2 • J) + y 0 • (a 1 • J)) x b =
      b 0 • (a 1 • J) := fun a b => by
    have h1 : HasFDerivAt (fun y : R3 => (c * t) • (a 2 • J) + y 0 • (a 1 • J))
        ((EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).smulRight (a 1 • J)) x :=
      (((EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).hasFDerivAt).smul_const
        (a 1 • J)).const_add _
    rw [h1.fderiv]
    rfl
  show fderiv ℝ (fun y : R3 => (c * t) • (v 2 • J) + y 0 • (v 1 • J)) x u -
      fderiv ℝ (fun y : R3 => (c * t) • (u 2 • J) + y 0 • (u 1 • J)) x v +
      (((c * t) • (u 2 • J) + x 0 • (u 1 • J)) * ((c * t) • (v 2 • J) + x 0 • (v 1 • J)) -
        ((c * t) • (v 2 • J) + x 0 • (v 1 • J)) * ((c * t) • (u 2 • J) + x 0 • (u 1 • J))) = _
  rw [hf v u, hf u v]
  simp only [smul_smul, ← add_smul, smul_mul_smul_comm, ← sub_smul, mul_comm _ (c * t * u 2 + _)]
  simp [mul_comm]

/-- **The sign of anti-self-duality.**  `J (c t dx₂ + x₀ dx₁)` is anti-self-dual exactly for
`c = -1`. -/
theorem isAntiSelfDual_example3_iff (c : ℝ) :
    (example3 c).IsAntiSelfDual metric3 (Manifold.Orientation.euclidean 3) ↔ c = -1 := by
  let b : Basis (Fin 3) ℝ R3 := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hb : ∀ j, b j = EuclideanSpace.single j 1 := fun j => by simp [b]
  have hstar : ∀ (t : ℝ) (x : R3),
      Manifold.hodgeStar metric3 (Manifold.Orientation.euclidean 3) 1
          (((example3 c).spatial t).curvature PUnit.unit) x =
        ContinuousAlternatingMap.ofSubsingleton ℝ R3 (Matrix (Fin 2) (Fin 2) ℂ) (0 : Fin 1)
          ((EuclideanSpace.proj (2 : Fin 3)).smulRight J) := by
    intro t x
    refine ContinuousAlternatingMap.ext_one_form (W := R3) b fun j => ?_
    refine (Manifold.hodgeStar_two_form_apply_basis metric3 (Manifold.Orientation.euclidean 3)
      finrank_euclideanSpace_fin (x := x) b (fun p q => ?_) ?_
      (((example3 c).spatial t).curvature PUnit.unit) j).trans ?_
    · show inner ℝ (b p) (b q) = _
      rw [hb, hb, EuclideanSpace.inner_single_left]
      simp
    · show _root_.Orientation.reindex ℝ R3 _ (_root_.Orientation.reindex ℝ R3 _ _) = _
      simp only [b, Basis.orientation]
      congr 1
    · show ((example3 c).spatial t).curvature PUnit.unit x ![b (j + 1), b (j + 2)] = (b j) 2 • J
      rw [curvature_example3, hb, hb, hb]
      fin_cases j <;> simp
  constructor
  · intro h
    have h1 := h PUnit.unit 0 le_rfl (0 : R3) trivial (EuclideanSpace.single 2 1 : R3)
    rw [electricField_example3 c le_rfl, hstar] at h1
    have h1' : (c * (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : R3) 2) • J =
        -((EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : R3) 2 • J) := h1
    have h2 := congrArg Complex.im (congrFun (congrFun h1' 0) 0)
    simpa [J] using h2
  · rintro rfl i t ht x _ (v : R3)
    obtain rfl : i = PUnit.unit := rfl
    refine (electricField_example3 _ ht x v).trans ?_
    rw [hstar t x]
    show (-1 * v 2) • J = -(v 2 • J)
    rw [neg_one_mul, neg_smul]

/-- The Frobenius square of a real multiple of `J`. -/
theorem sum_sq_smul_J (r : ℝ) : ∑ p, ∑ q, ‖(r • J) p q‖ ^ 2 = 2 * r ^ 2 := by
  simp [J, Fin.sum_univ_two, mul_pow, sq_abs]
  ring

/-- For it `|F|² = 2 c² + 2`: each pair of vectors of the frame is counted once. -/
theorem curvatureNormSq_example3 (c : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : R3) :
    (example3 c).curvatureNormSq metric3 PUnit.unit t x = 2 * c ^ 2 + 2 := by
  let _ : RiemannianBundle (fun x : R3 => TangentSpace (𝓡 3) x) := ⟨metric3.toRiemannianMetric⟩
  have : FiniteDimensional ℝ (TangentSpace (𝓡 3) x) := inferInstanceAs (FiniteDimensional ℝ R3)
  let e := stdOrthonormalBasis ℝ (TangentSpace (𝓡 3) x)
  let w : Fin 3 → TangentSpace (𝓡 3) x := fun j => EuclideanSpace.single j (1 : ℝ)
  let y : Fin (finrank ℝ (TangentSpace (𝓡 3) x)) → Fin 3 → ℝ := fun a j => (show R3 from e a) j
  have hy : ∀ j k, ∑ a, y a j * y a k = if j = k then 1 else 0 := fun j k => by
    have h := e.sum_inner_mul_inner (w j) (w k)
    have hj : ∀ a l, inner ℝ (w l) (e a) = y a l := fun a l => by
      show inner ℝ (EuclideanSpace.single l (1 : ℝ) : R3) (show R3 from e a) = _
      rw [EuclideanSpace.inner_single_left, map_one, one_mul]
    have hk : ∀ a, inner ℝ (e a) (w k) = y a k := fun a =>
      (real_inner_comm _ _).trans (hj a k)
    simp only [hj, hk] at h
    refine h.trans ?_
    show inner ℝ (EuclideanSpace.single j (1 : ℝ) : R3) (EuclideanSpace.single k (1 : ℝ) : R3) = _
    simp [EuclideanSpace.inner_single_left]
  have h1 : ∀ a, ∑ p, ∑ q, ‖(example3 c).electricField PUnit.unit t x (e a) p q‖ ^ 2 =
      2 * c ^ 2 * (y a 2 * y a 2) := fun a => by
    rw [electricField_example3 c ht x (e a), sum_sq_smul_J]
    ring
  have h2 : ∀ a b, ∑ p, ∑ q,
      ‖((example3 c).spatial t).curvature PUnit.unit x ![e a, e b] p q‖ ^ 2 =
      2 * ((y a 0 * y a 0) * (y b 1 * y b 1) + (y a 1 * y a 1) * (y b 0 * y b 0) -
        2 * ((y a 0 * y a 1) * (y b 0 * y b 1))) := fun a b => by
    rw [curvature_example3 c t x (e a) (e b), sum_sq_smul_J]
    ring
  show (∑ a, ∑ p, ∑ q, ‖(example3 c).electricField PUnit.unit t x (e a) p q‖ ^ 2) +
    2⁻¹ * ∑ a, ∑ b, ∑ p, ∑ q,
      ‖((example3 c).spatial t).curvature PUnit.unit x ![e a, e b] p q‖ ^ 2 = _
  simp only [h1, h2, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, hy]
  norm_num

/-- On three-space the energy of this connection is infinite. -/
theorem energy_example3 (c : ℝ) : (example3 c).energy metric3 = ⊤ := by
  refine top_unique ?_
  calc (⊤ : ℝ≥0∞) = ∫⁻ _ in Ici (0 : ℝ), (⊤ : ℝ≥0∞) := by simp
    _ ≤ (example3 c).energy metric3 := by
      refine setLIntegral_mono' measurableSet_Ici fun t ht => ?_
      calc (⊤ : ℝ≥0∞) = ∫⁻ _, ENNReal.ofReal (2 * c ^ 2 + 2) ∂(Riemannian.volumeMeasure metric3) := by
            rw [lintegral_const, Riemannian.VolumeMeasureSanity.flat 3,
              measure_univ_of_isAddLeftInvariant,
              ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
        _ ≤ _ := lintegral_mono fun x => by
            rw [← curvatureNormSq_example3 c ht x]
            exact le_iSup₂_of_le PUnit.unit trivial le_rfl

/-! ### Energy on the torus -/

/-- A static flat connection has energy zero. -/
theorem energy_static {N : ℕ} {G : Submonoid (Matrix (Fin N) (Fin N) ℂ)}
    [Fact (G ≤ Matrix.unitaryGroup (Fin N) ℂ)]
    {P : MatrixBundle (𝓡 3) M G} [MeasurableSpace M] [BorelSpace M]
    (g : ContMDiffRiemannianMetric (𝓡 3) ∞ R3 (fun x : M => TangentSpace (𝓡 3) x))
    {ρ : P.Connection} (hρ : ρ.IsFlat) : (static ρ).energy g = 0 := by
  have h : ∀ t x i, x ∈ P.baseSet i → (static ρ).curvatureNormSq g i t x = 0 := fun t x i hi => by
    have hc : ∀ w, ((static ρ).spatial t).curvature i x w = 0 := fun w => by
      show ρ.curvature i x w = 0
      rw [hρ i x hi]
      rfl
    simp [curvatureNormSq, electricField_static, hc]
  have h2 : ∀ t x, (⨆ i, ⨆ _ : x ∈ P.baseSet i,
      ENNReal.ofReal ((static ρ).curvatureNormSq g i t x)) = 0 := fun t x => by
    simp only [ENNReal.iSup_eq_zero]
    intro i hi
    rw [h t x i hi, ENNReal.ofReal_zero]
  simp [energy, h2]

/-- The connection `exp (-t) J dx₀` on the flat torus. -/
theorem exists_energy_eq_one :
    ∃ A : HalfCylinderConnection
        (product (𝓡 3) (Manifold.FlatTorus 3) (Matrix.specialUnitaryGroup (Fin 2) ℂ)),
      A.energy (Manifold.FlatTorus.metric 3) = 1 := by
  obtain ⟨A₀, hA₀, hflat⟩ := ConnectionSanity.exists_connection_flatTorus_isFlat
  let T : Gauge.Connection (𝓡 3) (Manifold.FlatTorus 3) (Matrix.specialUnitaryGroup (Fin 2) ℂ) :=
    Gauge.Connection.trivial _ _ _
  have hh : ContDiff ℝ ∞ fun t : ℝ => Real.exp (-t) := Real.contDiff_exp.comp contDiff_neg
  refine ⟨moving su2_add A₀ T _ hh, ?_⟩
  set A := moving su2_add A₀ T _ hh
  have hcomm : ∀ q (u v : R3), A₀ q ![u] * A₀ q ![v] = A₀ q ![v] * A₀ q ![u] := fun q u v => by
    rw [hA₀, hA₀, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm]
  have hdA : Manifold.extDeriv (𝓡 3) A₀.toFun = 0 :=
    (ConnectionSanity.isFlat_iff_extDeriv_eq_zero_of_commute A₀ hcomm).1 hflat
  have hdT : Manifold.extDeriv (𝓡 3) T.toFun = 0 :=
    (ConnectionSanity.isFlat_iff_extDeriv_eq_zero_of_commute T fun _ _ _ => by
      simp [T, Gauge.Connection.trivial]).1 ConnectionSanity.isFlat_trivial
  have hval : ∀ t ≥ 0, ∀ q,
      A.curvatureNormSq (Manifold.FlatTorus.metric 3) PUnit.unit t q =
        2 * Real.exp (-2 * t) := by
    intro t ht q
    let _ : RiemannianBundle (fun x : Manifold.FlatTorus 3 => TangentSpace (𝓡 3) x) :=
      ⟨(Manifold.FlatTorus.metric 3).toRiemannianMetric⟩
    have : FiniteDimensional ℝ (TangentSpace (𝓡 3) q) := inferInstanceAs (FiniteDimensional ℝ R3)
    let e := stdOrthonormalBasis ℝ (TangentSpace (𝓡 3) q)
    let w : TangentSpace (𝓡 3) q := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    have hw : ∀ z : TangentSpace (𝓡 3) q, inner ℝ w z = (show R3 from z) 0 := fun z => by
      show (Manifold.FlatTorus.metric 3).inner q w z = _
      exact (Manifold.FlatTorus.metric_inner q w z).trans
        ((EuclideanSpace.inner_single_left _ _ _).trans (by rw [map_one, one_mul]))
    have hsum : ∑ a, (show R3 from e a) 0 * (show R3 from e a) 0 = 1 := by
      have h := e.sum_inner_mul_inner w w
      simp only [real_inner_comm w, hw] at h
      refine h.trans ?_
      show (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : R3) 0 = 1
      simp
    have h1 : ∀ a, ∑ r, ∑ c, ‖A.electricField PUnit.unit t q (e a) r c‖ ^ 2 =
        2 * Real.exp (-2 * t) * ((show R3 from e a) 0 * (show R3 from e a) 0) := fun a => by
      have hd : deriv (fun s : ℝ => Real.exp (-s)) t = -Real.exp (-t) := by
        have hd' : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-t) * -1) t :=
          ((hasDerivAt_id t).neg).exp
        rw [hd'.deriv, mul_neg_one]
      refine (congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ => ∑ r, ∑ c, ‖X r c‖ ^ 2)
        (((electricField_moving su2_add A₀ T _ hh ht q (e a)).trans
          (congrArg₂ (· • ·) hd (hA₀ q (e a)))).trans (smul_smul _ _ _))).trans
        ((sum_sq_smul_J _).trans ?_)
      rw [show -2 * t = -t + -t by ring, Real.exp_add]
      ring
    have h2 : ∀ a b, (A.spatial t).curvature PUnit.unit q ![e a, e b] = 0 := fun a b => by
      rw [curvature_moving su2_add A₀ T _ hh t q (e a) (e b), hdA, hdT]
      simp only [T, Gauge.Connection.trivial]
      show Real.exp (-t) • (0 : Matrix (Fin 2) (Fin 2) ℂ) + 0 +
        ((Real.exp (-t) • A₀ q ![e a] + 0) * (Real.exp (-t) • A₀ q ![e b] + 0) -
          (Real.exp (-t) • A₀ q ![e b] + 0) * (Real.exp (-t) • A₀ q ![e a] + 0)) = 0
      simp only [add_zero, smul_zero, zero_add, smul_mul_smul_comm]
      rw [hcomm q (e a) (e b), sub_self]
    show (∑ a, ∑ r, ∑ c, ‖A.electricField PUnit.unit t q (e a) r c‖ ^ 2) +
      2⁻¹ * ∑ a, ∑ b, ∑ r, ∑ c, ‖(A.spatial t).curvature PUnit.unit q ![e a, e b] r c‖ ^ 2 = _
    simp only [h1, h2, ← Finset.mul_sum, hsum]
    simp
  calc A.energy (Manifold.FlatTorus.metric 3)
      = ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (2 * Real.exp (-2 * t)) := by
        refine setLIntegral_congr_fun measurableSet_Ici fun t ht => ?_
        calc _ = ∫⁻ _, ENNReal.ofReal (2 * Real.exp (-2 * t))
              ∂(Riemannian.volumeMeasure (Manifold.FlatTorus.metric 3)) :=
            lintegral_congr fun q => le_antisymm
              (iSup₂_le fun i _ => (congrArg ENNReal.ofReal (hval t ht q)).le)
              (le_iSup₂_of_le PUnit.unit trivial (congrArg ENNReal.ofReal (hval t ht q)).ge)
          _ = _ := by rw [Manifold.FlatTorus.volumeMeasure_metric, lintegral_const, measure_univ,
              mul_one]
    _ = 1 := by
      rw [← setLIntegral_congr Ioi_ae_eq_Ici, ← ofReal_integral_eq_lintegral_ofReal
        ((integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0).const_mul 2)
        (Eventually.of_forall fun t => by positivity), integral_const_mul,
        integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0]
      norm_num

/-! ### Exponential convergence -/

/-- The connection `h t J dx₂` on three-space. -/
def decaying (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) :
    HalfCylinderConnection (product (𝓡 3) R3 (Matrix.specialUnitaryGroup (Fin 2) ℂ)) :=
  moving su2_add JdZ (Gauge.Connection.trivial _ _ _) h hh

/-- The constant value of the local form `J dx₂`. -/
abbrev L0 : R3 [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ R3 (Matrix (Fin 2) (Fin 2) ℂ) (0 : Fin 1)
    ((EuclideanSpace.proj (2 : Fin 3)).smulRight J)

/-- The deviation of `h t J dx₂` from the trivial connection, read in coordinates. -/
theorem deviation_decaying (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) :
    (fun p : ℝ × R3 =>
      Manifold.formInChartB (𝓡 3) (0 : R3) (((decaying h hh).spatial p.1).form PUnit.unit) p.2 -
        Manifold.formInChartB (𝓡 3) (0 : R3)
          ((ofForm (Gauge.Connection.trivial (𝓡 3) R3
            (Matrix.specialUnitaryGroup (Fin 2) ℂ))).form PUnit.unit) p.2) =
      fun p => h p.1 • L0 := by
  funext p
  rw [Manifold.formInChart_modelSpace, Manifold.formInChart_modelSpace]
  show (h p.1 • L0 + 0) - 0 = _
  rw [add_zero, sub_zero]

/-- On three-space the chart domain of the product bundle is everything. -/
theorem chartDomain_product (x₀ : R3) :
    (product (𝓡 3) R3 (Matrix.specialUnitaryGroup (Fin 2) ℂ)).chartDomain PUnit.unit x₀ = univ := by
  simp [MatrixBundle.chartDomain, product, chartAt_self_eq]

/-- `exp (-t) J dx₂` converges exponentially to the trivial connection. -/
theorem convergesExponentially_exp :
    (decaying (fun t => Real.exp (-t)) (Real.contDiff_exp.comp contDiff_neg)).ConvergesExponentially
      (ofForm (Gauge.Connection.trivial (𝓡 3) R3 (Matrix.specialUnitaryGroup (Fin 2) ℂ))) := by
  refine ⟨1, one_pos, fun i x₀ m K _ hK => ?_⟩
  obtain rfl : i = PUnit.unit := rfl
  have hchart : ∀ f : (x : R3) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ,
      Manifold.formInChartB (𝓡 3) x₀ f = Manifold.formInChartB (𝓡 3) (0 : R3) f := fun f => by
    rw [Manifold.formInChart_modelSpace, Manifold.formInChart_modelSpace]
  set ℓ : ℝ × R3 →L[ℝ] ℝ := -ContinuousLinearMap.fst ℝ ℝ R3
  set T : ℝ →L[ℝ] R3 [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    ContinuousLinearMap.toSpanSingleton ℝ L0
  refine ⟨‖T‖ * ‖ℓ‖ ^ m, fun t ht z hz => ⟨?_, ?_⟩⟩
  · have hd : (fun p : ℝ × R3 =>
        Manifold.formInChartB (𝓡 3) x₀ (((decaying (fun t => Real.exp (-t))
            (Real.contDiff_exp.comp contDiff_neg)).spatial p.1).form PUnit.unit) p.2 -
          Manifold.formInChartB (𝓡 3) x₀ ((ofForm (Gauge.Connection.trivial (𝓡 3) R3
            (Matrix.specialUnitaryGroup (Fin 2) ℂ))).form PUnit.unit) p.2) =
        (T ∘ Real.exp) ∘ ℓ := by
      simp only [hchart]
      exact deviation_decaying _ _
    have hu : UniqueDiffOn ℝ (Ici (0 : ℝ) ×ˢ
        (product (𝓡 3) R3 (Matrix.specialUnitaryGroup (Fin 2) ℂ)).chartDomain PUnit.unit x₀) := by
      rw [chartDomain_product]
      exact (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
    rw [hd, iteratedFDerivWithin_eq_iteratedFDeriv hu
      (((T.contDiff.comp Real.contDiff_exp).comp ℓ.contDiff).contDiffAt.of_le le_top)
        (show (t, z) ∈ _ ×ˢ _ from ⟨ht, hK hz⟩),
      ℓ.iteratedFDeriv_comp_right (T.contDiff.comp Real.contDiff_exp) _ le_top]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [T.iteratedFDeriv_comp_left Real.contDiff_exp.contDiffAt le_top]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    refine (mul_le_mul_of_nonneg_right (T.norm_compContinuousMultilinearMap_le _)
      (by positivity)).trans (le_of_eq ?_)
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp,
      Real.norm_eq_abs, Real.abs_exp]
    simp [ℓ]
  · show ‖iteratedFDerivWithin ℝ m (fun _ : ℝ × R3 => (0 : Matrix (Fin 2) (Fin 2) ℂ)) _ _‖ ≤ _
    simp only [iteratedFDerivWithin_fun_zero, Pi.zero_apply, norm_zero]
    positivity

/-- The bound of exponential convergence, at the origin and at order zero. -/
theorem bound_decaying {h : ℝ → ℝ} {hh : ContDiff ℝ ∞ h}
    (H : (decaying h hh).ConvergesExponentially
      (ofForm (Gauge.Connection.trivial (𝓡 3) R3 (Matrix.specialUnitaryGroup (Fin 2) ℂ)))) :
    ∃ δ > (0 : ℝ), ∃ C, (∀ t ≥ (0 : ℝ), |h t| ≤ C * Real.exp (-δ * t)) ∧
      ∀ t ≥ (0 : ℝ), |deriv h t| ≤ C * Real.exp (-δ * t) := by
  obtain ⟨δ, hδ, H⟩ := H
  have hK : ({0} : Set R3) ⊆ (product (𝓡 3) R3
      (Matrix.specialUnitaryGroup (Fin 2) ℂ)).chartDomain PUnit.unit 0 := by
    rw [chartDomain_product]
    exact subset_univ _
  obtain ⟨C₀, h0⟩ := H PUnit.unit (0 : R3) 0 {0} isCompact_singleton hK
  obtain ⟨C₁, h1⟩ := H PUnit.unit (0 : R3) 1 {0} isCompact_singleton hK
  have hL : L0 ≠ 0 := fun he => by
    have := congrArg Complex.im (congrFun (congrFun (congrArg
      (fun η : R3 [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ =>
        η ![EuclideanSpace.single 2 1]) he) 0) 0)
    simp [L0, J] at this
  have hLp : 0 < ‖L0‖ := norm_pos_iff.2 hL
  refine ⟨δ, hδ, max (C₀ / ‖L0‖) (C₁ / ‖L0‖), fun t ht => ?_, fun t ht => ?_⟩
  · have := (h0 t ht 0 rfl).1
    rw [deviation_decaying, norm_iteratedFDerivWithin_zero, norm_smul, Real.norm_eq_abs] at this
    refine ((le_div_iff₀ hLp).2 this).trans ?_
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)
  · have := (h1 t ht 0 rfl).1
    have hu : UniqueDiffWithinAt ℝ (Ici (0 : ℝ) ×ˢ (univ : Set R3)) (t, 0) :=
      ((uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ) _ ⟨ht, trivial⟩
    rw [deviation_decaying, chartDomain_product, norm_iteratedFDerivWithin_one _ hu] at this
    have hf : HasFDerivAt (fun p : ℝ × R3 => h p.1 • L0)
        ((deriv h t • ContinuousLinearMap.fst ℝ ℝ R3).smulRight L0) (t, 0) :=
      (((hh.differentiable (by simp)).differentiableAt.hasDerivAt).comp_hasFDerivAt (t, (0 : R3))
        hasFDerivAt_fst).smul_const L0
    rw [hf.hasFDerivWithinAt.fderivWithin hu] at this
    have h3 : |deriv h t| * ‖L0‖ ≤ ‖(deriv h t • ContinuousLinearMap.fst ℝ ℝ R3).smulRight L0‖ := by
      simp [norm_smul]
    refine ((le_div_iff₀ hLp).2 (h3.trans this)).trans ?_
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)

/-- No multiple of `exp (-δ t)` is at least a constant one for all large times. -/
theorem false_of_one_le {δ C : ℝ} (hδ : 0 < δ) (f : ℕ → ℝ) (hf : Tendsto f atTop atTop)
    (p : ℕ) (h : ∀ n, 1 ≤ C * ((f n) ^ p * Real.exp (-δ * f n))) : False := by
  have h1 : Tendsto (fun n => C * ((f n) ^ p * Real.exp (-δ * f n))) atTop (𝓝 0) := by
    have h2 : Tendsto (fun x : ℝ => x ^ p * Real.exp (-δ * x)) atTop (𝓝 0) := by
      refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p δ hδ).congr fun x => ?_
      rw [Real.rpow_natCast]
    simpa using (h2.comp hf).const_mul C
  exact absurd (ge_of_tendsto h1 (Eventually.of_forall h)) (by norm_num)

/-- A constant non-zero deviation does not converge exponentially. -/
theorem not_convergesExponentially_const :
    ¬ (decaying (fun _ => 1) contDiff_const).ConvergesExponentially
      (ofForm (Gauge.Connection.trivial (𝓡 3) R3 (Matrix.specialUnitaryGroup (Fin 2) ℂ))) := by
  intro H
  obtain ⟨δ, hδ, C, h, -⟩ := bound_decaying H
  exact false_of_one_le (C := C) hδ (fun n => n) tendsto_natCast_atTop_atTop 0 fun n => by
    simpa using h n n.cast_nonneg

/-- A deviation that decays only like `1 / (1 + t²)` does not converge exponentially. -/
theorem not_convergesExponentially_rational :
    ¬ (decaying (fun t => (1 + t ^ 2)⁻¹) ((contDiff_const.add (contDiff_id.pow 2)).inv
        fun t => ne_of_gt (by positivity : (0 : ℝ) < 1 + t ^ 2))).ConvergesExponentially
      (ofForm (Gauge.Connection.trivial (𝓡 3) R3 (Matrix.specialUnitaryGroup (Fin 2) ℂ))) := by
  intro H
  obtain ⟨δ, hδ, C, h, -⟩ := bound_decaying H
  refine false_of_one_le (C := 2 * C) hδ (fun n => n + 1)
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) 2 fun n => ?_
  have hn := h ((n : ℝ) + 1) (by positivity)
  rw [abs_of_pos (by positivity)] at hn
  have h2 := (inv_le_iff_one_le_mul₀ (by positivity)).1 hn
  have h3 : C * Real.exp (-δ * (n + 1)) * (1 + ((n : ℝ) + 1) ^ 2) ≤
      C * Real.exp (-δ * (n + 1)) * (2 * ((n : ℝ) + 1) ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ (le_trans (by positivity) hn)
    nlinarith [n.cast_nonneg (α := ℝ)]
  refine le_trans (h2.trans h3) (le_of_eq (by ring))

/-- A deviation `exp (-t) sin (exp (2 t))`, which decays exponentially while its derivative does
not, does not converge exponentially with all derivatives. -/
theorem not_convergesExponentially_oscillating :
    ¬ (decaying (fun t => Real.exp (-t) * Real.sin (Real.exp (2 * t)))
        ((Real.contDiff_exp.comp contDiff_neg).mul
          (Real.contDiff_sin.comp (Real.contDiff_exp.comp
            (contDiff_const.mul contDiff_id))))).ConvergesExponentially
      (ofForm (Gauge.Connection.trivial (𝓡 3) R3 (Matrix.specialUnitaryGroup (Fin 2) ℂ))) := by
  intro H
  obtain ⟨δ, hδ, C, -, h⟩ := bound_decaying H
  let f : ℕ → ℝ := fun n => Real.log ((n + 1 : ℕ) * (2 * Real.pi)) / 2
  have hpos : ∀ n : ℕ, (1 : ℝ) ≤ (n + 1 : ℕ) * (2 * Real.pi) := fun n => by
    have h1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_le_succ n.zero_le
    nlinarith [Real.two_le_pi]
  have hf : Tendsto f atTop atTop := by
    refine Tendsto.atTop_div_const two_pos (Real.tendsto_log_atTop.comp ?_)
    exact ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).atTop_mul_const
      Real.two_pi_pos
  refine false_of_one_le (C := C) hδ f hf 0 fun n => ?_
  have hfn : 0 ≤ f n := div_nonneg (Real.log_nonneg (hpos n)) zero_le_two
  have he : Real.exp (2 * f n) = (n + 1 : ℕ) * (2 * Real.pi) := by
    rw [show 2 * f n = Real.log ((n + 1 : ℕ) * (2 * Real.pi)) from mul_div_cancel₀ _ two_ne_zero,
      Real.exp_log (lt_of_lt_of_le one_pos (hpos n))]
  have hsin : Real.sin (Real.exp (2 * f n)) = 0 := by
    rw [he, show ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) = ((2 * (n + 1) : ℕ) : ℝ) * Real.pi by
      push_cast; ring, Real.sin_nat_mul_pi]
  have hcos : Real.cos (Real.exp (2 * f n)) = 1 := by
    rw [he, Real.cos_nat_mul_two_pi]
  have hd : deriv (fun t => Real.exp (-t) * Real.sin (Real.exp (2 * t))) (f n) =
      2 * Real.exp (f n) := by
    have hd' : HasDerivAt (fun t => Real.exp (-t) * Real.sin (Real.exp (2 * t)))
        (Real.exp (-(f n)) * -1 * Real.sin (Real.exp (2 * f n)) +
          Real.exp (-(f n)) * (Real.cos (Real.exp (2 * f n)) * (Real.exp (2 * f n) * (2 * 1))))
        (f n) :=
      ((hasDerivAt_id (f n)).neg.exp).mul (((hasDerivAt_id (f n)).const_mul 2).exp.sin)
    rw [hd'.deriv]
    simp only [hsin, hcos, mul_zero, zero_add, one_mul, mul_one]
    rw [← mul_assoc, ← Real.exp_add]
    ring_nf
  have h2 := h (f n) hfn
  rw [hd, abs_of_pos (by positivity)] at h2
  rw [pow_zero, one_mul]
  exact le_trans (by nlinarith [Real.one_le_exp hfn]) h2

/-! ### Tests on arbitrary bundles over three-space -/

/-- If the slices keep a fixed distance from `ρ`, the connection does not converge to it, even
with `φ = 0`. -/
theorem not_convergesExponentially_spatial (P : MatrixBundle.{0} (𝓡 3) R3 (⊤ : Submonoid ℝ))
    (i : P.ι) (hi : P.baseSet i = univ) (A : HalfCylinderConnection P) (ρ : P.Connection)
    (hA : ∀ t, (A.spatial t).form i = fun _ => ContinuousAlternatingMap.ofSubsingleton ℝ R3 ℝ
      (0 : Fin 1) (EuclideanSpace.proj (0 : Fin 3)))
    (hρ : ρ.form i = 0) (_hφ : A.temporal i = fun _ _ => 0) :
    ¬ A.ConvergesExponentially ρ := by
  rintro ⟨δ, hδ, H⟩
  set L : R3 [⋀^Fin 1]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.ofSubsingleton ℝ R3 ℝ (0 : Fin 1) (EuclideanSpace.proj (0 : Fin 3))
  have hL : 0 < ‖L‖ := norm_pos_iff.2 fun he => by
    have := congrArg (fun η : R3 [⋀^Fin 1]→L[ℝ] ℝ => η ![EuclideanSpace.single 0 1]) he
    simp [L] at this
  obtain ⟨C, hC⟩ := H i (0 : R3) 0 {0} isCompact_singleton
    (by simp [MatrixBundle.chartDomain, hi, chartAt_self_eq])
  refine false_of_one_le (C := C / ‖L‖) hδ (fun n => n) tendsto_natCast_atTop_atTop 0 fun n => ?_
  have h := (hC n n.cast_nonneg 0 rfl).1
  rw [norm_iteratedFDerivWithin_zero] at h
  simp only [Manifold.formInChart_modelSpace] at h
  rw [hA, hρ] at h
  have h' : ‖L - 0‖ ≤ C * Real.exp (-δ * n) := h
  rw [sub_zero] at h'
  rw [pow_zero, one_mul, div_mul_eq_mul_div, le_div_iff₀ hL, one_mul]
  exact h'

/-- If `φ` stays at `1`, the connection does not converge to a connection of the slice, even if
the slices are equal to it. -/
theorem not_convergesExponentially_temporal (P : MatrixBundle.{0} (𝓡 3) R3 (⊤ : Submonoid ℝ))
    (i : P.ι) (hi : P.baseSet i = univ) (A : HalfCylinderConnection P) (ρ : P.Connection)
    (_hA : ∀ t, A.spatial t = ρ) (hφ : A.temporal i = fun _ _ => 1) :
    ¬ A.ConvergesExponentially ρ := by
  rintro ⟨δ, hδ, H⟩
  obtain ⟨C, hC⟩ := H i (0 : R3) 0 {0} isCompact_singleton
    (by simp [MatrixBundle.chartDomain, hi, chartAt_self_eq])
  refine false_of_one_le (C := C) hδ (fun n => n) tendsto_natCast_atTop_atTop 0 fun n => ?_
  have h := (hC n n.cast_nonneg 0 rfl).2
  rw [norm_iteratedFDerivWithin_zero, hφ, norm_one] at h
  simpa using h

/-- The energy density is quadratic: for the real connection `3 t dx₀` it is nine. -/
theorem curvatureNormSq_three_t (P : MatrixBundle.{0} (𝓡 3) R3
      (⊤ : Submonoid (Matrix (Fin 1) (Fin 1) ℝ))) (i : P.ι) (A : HalfCylinderConnection P)
    (hA : ∀ t, (A.spatial t).form i = fun _ => (3 * t) •
      ContinuousAlternatingMap.ofSubsingleton ℝ R3 (Matrix (Fin 1) (Fin 1) ℝ) (0 : Fin 1)
        ((EuclideanSpace.proj (0 : Fin 3)).smulRight 1))
    (hφ : A.temporal i = fun _ _ => 0) : A.curvatureNormSq metric3 i 0 0 = 9 := by
  let _ : RiemannianBundle (fun x : R3 => TangentSpace (𝓡 3) x) := ⟨metric3.toRiemannianMetric⟩
  have : FiniteDimensional ℝ (TangentSpace (𝓡 3) (0 : R3)) :=
    inferInstanceAs (FiniteDimensional ℝ R3)
  let e := stdOrthonormalBasis ℝ (TangentSpace (𝓡 3) (0 : R3))
  let w : TangentSpace (𝓡 3) (0 : R3) := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have hw : ∀ z : TangentSpace (𝓡 3) (0 : R3), inner ℝ w z = (show R3 from z) 0 := fun z => by
    show inner ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : R3) (show R3 from z) = _
    rw [EuclideanSpace.inner_single_left, map_one, one_mul]
  have hsum : ∑ a, (show R3 from e a) 0 * (show R3 from e a) 0 = 1 := by
    have h := e.sum_inner_mul_inner w w
    simp only [real_inner_comm w, hw] at h
    refine h.trans ?_
    show (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : R3) 0 = 1
    simp
  have hel : ∀ v : R3, A.electricField i 0 (0 : R3) v =
      (3 * v 0) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun v => by
    have h1 : derivWithin (fun s => (A.spatial s).form i (0 : R3) ![v]) (Ici 0) 0 =
        (3 * v 0) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      have h2 : (fun s => (A.spatial s).form i (0 : R3) ![v]) =
          fun s => s • ((3 * v 0) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := funext fun s => by
        rw [hA]
        show (3 * s) • (v 0 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) = _
        rw [smul_smul, smul_smul]
        ring_nf
      have hd : HasDerivAt (fun s : ℝ => s • ((3 * v 0) • (1 : Matrix (Fin 1) (Fin 1) ℝ)))
          ((3 * v 0) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const ((3 * v 0) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      rw [h2, hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 0 self_mem_Ici)]
    unfold MatrixBundle.HalfCylinderConnection.electricField
    rw [h1, hφ]
    simp [mfderiv_const]
    rfl
  have hcurv : ∀ u v : R3, (A.spatial 0).curvature i (0 : R3) ![u, v] = 0 := fun u v => by
    have hf : (A.spatial 0).form i = 0 := by
      rw [hA]
      funext x
      simp
      rfl
    show (Manifold.extDeriv (𝓡 3) ((A.spatial 0).form i) +
      Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ _) ((A.spatial 0).form i)
        ((A.spatial 0).form i)) (0 : R3) ![u, v] = 0
    rw [hf, Manifold.wedgeOne_zero_left, add_zero, ← zero_smul ℝ (0 : (x : R3) →
      TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] Matrix (Fin 1) (Fin 1) ℝ), Manifold.extDeriv_smul,
      zero_smul]
    rfl
  show (∑ a, ∑ p, ∑ q, ‖A.electricField i 0 (0 : R3) (e a) p q‖ ^ 2) +
    2⁻¹ * ∑ a, ∑ b, ∑ p, ∑ q, ‖(A.spatial 0).curvature i (0 : R3) ![e a, e b] p q‖ ^ 2 = 9
  have h1 : ∀ a, ∑ p, ∑ q, ‖A.electricField i 0 (0 : R3) (e a) p q‖ ^ 2 =
      9 * ((show R3 from e a) 0 * (show R3 from e a) 0) := fun a => by
    rw [hel (e a)]
    simp [mul_pow]
    ring
  have h2 : ∀ a b, (A.spatial 0).curvature i (0 : R3) ![e a, e b] = 0 := fun a b =>
    hcurv (e a) (e b)
  simp only [h1, h2, ← Finset.mul_sum, hsum]
  simp

/-- The coefficient of `dt` changes by `g⁻¹ φ g`, not by `g φ g⁻¹`: for the shear `g` it carries
`diag (1, 0)` to a matrix with upper right entry `1`. -/
theorem temporal_shear (P : MatrixBundle.{0} (𝓡 3) R3 (⊤ : Submonoid (Matrix (Fin 2) (Fin 2) ℝ)))
    (i j : P.ι) (hi : P.baseSet i = univ) (hj : P.baseSet j = univ)
    (hij : P.transition i j = fun _ => !![1, 1; 0, 1])
    (hji : P.transition j i = fun _ => !![1, -1; 0, 1]) (A : HalfCylinderConnection P)
    (hA : A.temporal i 0 0 = !![1, 0; 0, 0]) : A.temporal j 0 0 0 1 = 1 := by
  rw [A.temporal_compatible i j 0 le_rfl 0 ⟨hi ▸ trivial, hj ▸ trivial⟩, hA, hij, hji]
  simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The real connection `t dx₂ + x₀ dx₁` is not anti-self-dual: the sign of the equation. -/
theorem not_isAntiSelfDual_plus_t (P : MatrixBundle.{0} (𝓡 3) R3 (⊤ : Submonoid ℝ)) (i : P.ι)
    (hi : P.baseSet i = univ) (A : HalfCylinderConnection P)
    (hA : ∀ t, (A.spatial t).form i = fun x : R3 =>
      ContinuousAlternatingMap.ofSubsingleton ℝ R3 ℝ (0 : Fin 1)
        (t • EuclideanSpace.proj (2 : Fin 3) + x 0 • EuclideanSpace.proj (1 : Fin 3)))
    (hφ : A.temporal i = fun _ _ => 0) :
    ¬ A.IsAntiSelfDual metric3 (Manifold.Orientation.euclidean 3) := by
  intro h
  let b : Basis (Fin 3) ℝ R3 := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hb : ∀ j, b j = EuclideanSpace.single j 1 := fun j => by simp [b]
  have hd : ∀ u v : R3, (A.spatial 0).curvature i (0 : R3) ![u, v] = u 0 * v 1 - v 0 * u 1 := by
    intro u v
    show (Manifold.extDeriv (𝓡 3) ((A.spatial 0).form i) +
      Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) ((A.spatial 0).form i)
        ((A.spatial 0).form i)) (0 : R3) ![u, v] = _
    rw [hA]
    refine (congrArg₂ (· + ·) (congrArg (fun η => η (0 : R3) ![u, v])
      (Manifold.extDeriv_self _)) (Manifold.wedgeOne_apply_one (I := 𝓡 3)
        (ContinuousLinearMap.mul ℝ ℝ) _ _ (0 : R3) u v)).trans ?_
    let η : R3 [⋀^Fin 1]→L[ℝ] ℝ := ContinuousAlternatingMap.ofSubsingleton ℝ R3 ℝ (0 : Fin 1)
      (EuclideanSpace.proj (1 : Fin 3))
    have hf : HasFDerivAt (fun x : R3 => ContinuousAlternatingMap.ofSubsingleton ℝ R3 ℝ (0 : Fin 1)
        ((0 : ℝ) • EuclideanSpace.proj (2 : Fin 3) + x 0 • EuclideanSpace.proj (1 : Fin 3)))
        ((EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).smulRight η) 0 := by
      refine (((EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).hasFDerivAt).smul_const η).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x => ?_)
      ext w
      simp [η]
    show _root_.extDeriv _ (0 : R3) ![u, v] + _ = _
    rw [_root_.extDeriv_apply hf.differentiableAt, Fin.sum_univ_two]
    have hk : ∀ c : ℝ, fderiv ℝ (fun x : R3 => x 0 * c) 0 =
        c • (EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ) := fun c =>
      (((EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).hasFDerivAt).mul_const c).fderiv
    simp [Fin.removeNth, hk]
    ring
  have hs : Manifold.hodgeStar metric3 (Manifold.Orientation.euclidean 3) 1
      ((A.spatial 0).curvature i) (0 : R3) ![b 2] = 1 := by
    refine (Manifold.hodgeStar_two_form_apply_basis metric3 (Manifold.Orientation.euclidean 3)
      finrank_euclideanSpace_fin (x := (0 : R3)) b (fun p q => ?_) ?_
      ((A.spatial 0).curvature i) 2).trans ?_
    · show inner ℝ (b p) (b q) = _
      rw [hb, hb, EuclideanSpace.inner_single_left]
      simp
    · show _root_.Orientation.reindex ℝ R3 _ (_root_.Orientation.reindex ℝ R3 _ _) = _
      simp only [b, Basis.orientation]
      congr 1
    · show (A.spatial 0).curvature i (0 : R3) ![b (2 + 1), b (2 + 2)] = 1
      rw [hd, hb, hb]
      simp
  have h1 := h i 0 le_rfl (0 : R3) (hi ▸ trivial) (b 2)
  rw [hs] at h1
  unfold MatrixBundle.HalfCylinderConnection.electricField at h1
  have h2 : (fun s => (A.spatial s).form i (0 : R3) ![b 2]) = fun s : ℝ => s := funext fun s => by
    rw [hA]
    show s * (b 2) 2 + (0 : R3) 0 * (b 2) 1 = s
    simp [hb]
  have h3 : derivWithin (fun s : ℝ => s) (Ici 0) 0 = 1 :=
    (hasDerivWithinAt_id (0 : ℝ) (Ici 0)).derivWithin (uniqueDiffOn_Ici 0 0 self_mem_Ici)
  rw [h2, h3, hφ] at h1
  simp [mfderiv_const] at h1
  have h4 : (1 : ℝ) - 0 = -1 := h1
  norm_num at h4

/-- Each pair of vectors of the frame is counted once: the static connection `x₀ dx₁` has energy
density one. -/
theorem curvatureNormSq_magnetic (P : MatrixBundle.{0} (𝓡 3) R3
      (⊤ : Submonoid (Matrix (Fin 1) (Fin 1) ℝ))) (i : P.ι) (A : HalfCylinderConnection P)
    (hA : ∀ t, (A.spatial t).form i = fun x : R3 =>
      ContinuousAlternatingMap.ofSubsingleton ℝ R3 (Matrix (Fin 1) (Fin 1) ℝ) (0 : Fin 1)
        ((x 0 • EuclideanSpace.proj (1 : Fin 3)).smulRight 1))
    (hφ : A.temporal i = fun _ _ => 0) : A.curvatureNormSq metric3 i 0 0 = 1 := by
  let _ : RiemannianBundle (fun x : R3 => TangentSpace (𝓡 3) x) := ⟨metric3.toRiemannianMetric⟩
  have : FiniteDimensional ℝ (TangentSpace (𝓡 3) (0 : R3)) :=
    inferInstanceAs (FiniteDimensional ℝ R3)
  let e := stdOrthonormalBasis ℝ (TangentSpace (𝓡 3) (0 : R3))
  let w : Fin 3 → TangentSpace (𝓡 3) (0 : R3) := fun j => EuclideanSpace.single j (1 : ℝ)
  let y : Fin (finrank ℝ (TangentSpace (𝓡 3) (0 : R3))) → Fin 3 → ℝ :=
    fun a j => (show R3 from e a) j
  have hy : ∀ j k, ∑ a, y a j * y a k = if j = k then 1 else 0 := fun j k => by
    have h := e.sum_inner_mul_inner (w j) (w k)
    have hj : ∀ a l, inner ℝ (w l) (e a) = y a l := fun a l => by
      show inner ℝ (EuclideanSpace.single l (1 : ℝ) : R3) (show R3 from e a) = _
      rw [EuclideanSpace.inner_single_left, map_one, one_mul]
    have hk : ∀ a, inner ℝ (e a) (w k) = y a k := fun a =>
      (real_inner_comm _ _).trans (hj a k)
    simp only [hj, hk] at h
    refine h.trans ?_
    show inner ℝ (EuclideanSpace.single j (1 : ℝ) : R3) (EuclideanSpace.single k (1 : ℝ) : R3) = _
    simp [EuclideanSpace.inner_single_left]
  let η : R3 [⋀^Fin 1]→L[ℝ] Matrix (Fin 1) (Fin 1) ℝ :=
    ContinuousAlternatingMap.ofSubsingleton ℝ R3 (Matrix (Fin 1) (Fin 1) ℝ) (0 : Fin 1)
      ((EuclideanSpace.proj (1 : Fin 3)).smulRight 1)
  have hd : ∀ u v : R3, (A.spatial 0).curvature i (0 : R3) ![u, v] =
      (u 0 * v 1 - v 0 * u 1) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    intro u v
    show (Manifold.extDeriv (𝓡 3) ((A.spatial 0).form i) +
      Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ _) ((A.spatial 0).form i)
        ((A.spatial 0).form i)) (0 : R3) ![u, v] = _
    rw [hA]
    refine (congrArg₂ (· + ·)
      (congrArg (fun (η₂ : R3 → R3 [⋀^Fin 2]→L[ℝ] Matrix (Fin 1) (Fin 1) ℝ) => η₂ (0 : R3) ![u, v])
        (Manifold.extDeriv_self _)) (Manifold.wedgeOne_apply_one (I := 𝓡 3)
        (ContinuousLinearMap.mul ℝ (Matrix (Fin 1) (Fin 1) ℝ)) _ _ (0 : R3) u v)).trans ?_
    have hf : HasFDerivAt (fun x : R3 => ContinuousAlternatingMap.ofSubsingleton ℝ R3
        (Matrix (Fin 1) (Fin 1) ℝ) (0 : Fin 1)
          ((x 0 • EuclideanSpace.proj (1 : Fin 3)).smulRight 1))
        ((EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).smulRight η) 0 := by
      refine (((EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).hasFDerivAt).smul_const η).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x => ?_)
      ext w
      simp [η]
      ring
    have hk : ∀ c : ℝ, fderiv ℝ (fun x : R3 => (x 0 * c) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 =
        (c • (EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ)).smulRight 1 := fun c =>
      ((((EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).hasFDerivAt).mul_const c).smul_const _).fderiv
    show _root_.extDeriv _ (0 : R3) ![u, v] + _ = _
    rw [_root_.extDeriv_apply hf.differentiableAt, Fin.sum_univ_two]
    simp [Fin.removeNth, hk]
    ext p q
    fin_cases p; fin_cases q
    simp [Matrix.mul_apply]
    ring
  have hel : ∀ v : R3, A.electricField i 0 (0 : R3) v = 0 := fun v => by
    unfold MatrixBundle.HalfCylinderConnection.electricField
    have h0 : (fun s => (A.spatial s).form i (0 : R3) ![v]) =
        fun _ => ((0 : R3) 0 * v 1) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := funext fun s => by
      rw [hA]
      rfl
    rw [h0, derivWithin_fun_const, hφ]
    simp [mfderiv_const]
    rfl
  show (∑ a, ∑ p, ∑ q, ‖A.electricField i 0 (0 : R3) (e a) p q‖ ^ 2) +
    2⁻¹ * ∑ a, ∑ b, ∑ p, ∑ q, ‖(A.spatial 0).curvature i (0 : R3) ![e a, e b] p q‖ ^ 2 = 1
  have h1 : ∀ a, ∑ p, ∑ q, ‖A.electricField i 0 (0 : R3) (e a) p q‖ ^ 2 = 0 := fun a => by
    rw [hel (e a)]
    simp
  have h2 : ∀ a b, ∑ p, ∑ q, ‖(A.spatial 0).curvature i (0 : R3) ![e a, e b] p q‖ ^ 2 =
      (y a 0 * y a 0) * (y b 1 * y b 1) + (y a 1 * y a 1) * (y b 0 * y b 0) -
        2 * ((y a 0 * y a 1) * (y b 0 * y b 1)) := fun a b => by
    rw [hd (e a) (e b)]
    simp [y]
    ring
  simp only [h1, h2, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, hy]
  norm_num

/-- A gauge transformation is smooth: no one has the values `1 + |x₀|`. -/
theorem not_exists_gaugeTransformation_abs (P : MatrixBundle.{0} (𝓡 3) R3 (⊤ : Submonoid ℝ))
    (i : P.ι) (hi : P.baseSet i = univ) :
    ¬ ∃ u : HalfCylinderConnection.GaugeTransformation P,
      ∀ (t : ℝ) (x : R3), u.toFun i t x = 1 + |x 0| := by
  rintro ⟨u, hu⟩
  have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x : R3 => u.toFun i 0 x :=
    contMDiffOn_univ.1 ((u.smoothOn i).comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
      fun x _ => ⟨self_mem_Ici, by simp [hi]⟩)
  simp only [hu] at h1
  have h2 : DifferentiableAt ℝ
      (fun s : ℝ => (1 + |(s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : R3) 0|) - 1) 0 :=
    (((h1.contDiff.differentiable (by simp)).comp
      (differentiable_id.smul_const _)).differentiableAt).sub_const 1
  simp only [add_sub_cancel_left, PiLp.smul_apply, PiLp.single_apply, if_true, smul_eq_mul,
    mul_one] at h2
  exact not_differentiableAt_abs_zero h2

/-! ### The energy density depends neither on the frame nor on the trivialisation -/

section Independence

variable {M : Type*} [TopologicalSpace M] [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {P : MatrixBundle (𝓡 3) M G}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The derivative of a function on a manifold, read in the chart at the point. -/
theorem hasFDerivWithinAt_read {f : M → 𝔸} {x : M} (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, 𝔸) f x) :
    HasFDerivWithinAt (fun z => f ((extChartAt (𝓡 3) x).symm z))
      (show R3 →L[ℝ] 𝔸 from mfderiv (𝓡 3) 𝓘(ℝ, 𝔸) f x) (range (𝓡 3)) (extChartAt (𝓡 3) x x) :=
  hf.hasMFDerivAt.2

/-- The local forms are differentiable in time. -/
theorem differentiableWithinAt_spatial (A : HalfCylinderConnection P) (i : P.ι) {t : ℝ}
    (ht : 0 ≤ t) {x : M} (hx : x ∈ P.baseSet i) :
    DifferentiableWithinAt ℝ (fun s => ((A.spatial s).form i x : R3 [⋀^Fin 1]→L[ℝ] 𝔸))
      (Ici 0) t := by
  have hz : extChartAt (𝓡 3) x x ∈ P.chartDomain i x :=
    ⟨mem_extChartAt_target x, by simpa using hx⟩
  have hc : ContDiffOn ℝ ∞ (fun s => Manifold.formInChartB (𝓡 3) x ((A.spatial s).form i)
      (extChartAt (𝓡 3) x x)) (Ici 0) :=
    (A.smoothOn_spatial i x).comp (contDiff_id.prodMk contDiff_const).contDiffOn
      fun _ hs => ⟨hs, hz⟩
  have hself : ∀ η : (y : M) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] 𝔸,
      Manifold.formInChartB (𝓡 3) x η (extChartAt (𝓡 3) x x) = η x := by
    intro η
    ext w
    rw [Manifold.formInChart_apply, extChartAt_to_inv]
    congr 1
    funext k
    exact tangentCoordChange_self (mem_extChartAt_source x)
  exact ((hc t ht).differentiableWithinAt (by simp)).congr
    (fun s _ => (hself _).symm) (hself _).symm

/-- The time derivative of a local form, evaluated at a vector. -/
theorem hasDerivWithinAt_spatial_apply (A : HalfCylinderConnection P) (i : P.ι) {t : ℝ}
    (ht : 0 ≤ t) {x : M} (hx : x ∈ P.baseSet i) (v : TangentSpace (𝓡 3) x) :
    HasDerivWithinAt (fun s => (A.spatial s).form i x ![v])
      ((derivWithin (fun s => ((A.spatial s).form i x : R3 [⋀^Fin 1]→L[ℝ] 𝔸)) (Ici 0) t)
        ![(show R3 from v)]) (Ici 0) t :=
  (ContinuousAlternatingMap.apply ℝ R3 𝔸 ![(show R3 from v)]).hasFDerivAt.comp_hasDerivWithinAt t
    (differentiableWithinAt_spatial A i ht hx).hasDerivWithinAt

/-- A one-form as a linear map. -/
def toLinear (η : R3 [⋀^Fin 1]→L[ℝ] 𝔸) : R3 →ₗ[ℝ] 𝔸 where
  toFun v := η ![v]
  map_add' u v := η.toAlternatingMap.map_vecCons_add ![] u v
  map_smul' c v := η.toAlternatingMap.map_vecCons_smul ![] c v

/-- The electric field is linear in the vector. -/
theorem electricField_linear (A : HalfCylinderConnection P) (i : P.ι) {t : ℝ} (ht : 0 ≤ t) {x : M}
    (hx : x ∈ P.baseSet i) :
    ∃ L : TangentSpace (𝓡 3) x →ₗ[ℝ] 𝔸, ∀ v, L v = A.electricField i t x v := by
  let D : R3 →ₗ[ℝ] 𝔸 :=
    toLinear (derivWithin (fun s => ((A.spatial s).form i x : R3 [⋀^Fin 1]→L[ℝ] 𝔸)) (Ici 0) t)
  let a : R3 →ₗ[ℝ] 𝔸 := toLinear ((A.spatial t).form i x)
  let φ : 𝔸 := A.temporal i t x
  refine ⟨D - ((show R3 →L[ℝ] 𝔸 from mfderiv (𝓡 3) 𝓘(ℝ, 𝔸) (A.temporal i t) x).toLinearMap +
      ((LinearMap.mulRight ℝ φ).comp a - (LinearMap.mulLeft ℝ φ).comp a)), fun v => ?_⟩
  unfold MatrixBundle.HalfCylinderConnection.electricField
  rw [(hasDerivWithinAt_spatial_apply A i ht hx v).derivWithin
    (uniqueDiffOn_Ici 0 t ht)]
  rfl

/-- **The electric fields in two trivialisations are conjugate.** -/
theorem electricField_eq_conj (A : HalfCylinderConnection P) {i j : P.ι} {t : ℝ} (ht : 0 ≤ t)
    {x : M} (hx : x ∈ P.baseSet i ∩ P.baseSet j) (v : TangentSpace (𝓡 3) x) :
    A.electricField j t x v =
      P.transition j i x * A.electricField i t x v * P.transition i j x := by
  have ho : IsOpen (P.baseSet i ∩ P.baseSet j) :=
    (P.isOpen_baseSet i).inter (P.isOpen_baseSet j)
  have hgg : ∀ y ∈ P.baseSet i ∩ P.baseSet j,
      P.transition i j y * P.transition j i y = 1 := fun y hy => by
    rw [P.transition_mul i j i y ⟨hy, hy.1⟩, P.transition_self i y hy.1]
  have hg'g : P.transition j i x * P.transition i j x = 1 := by
    rw [P.transition_mul j i j x ⟨⟨hx.2, hx.1⟩, hx.2⟩, P.transition_self j x hx.2]
  have hdt : derivWithin (fun s => (A.spatial s).form j x ![v]) (Ici 0) t =
      P.transition j i x * derivWithin (fun s => (A.spatial s).form i x ![v]) (Ici 0) t *
        P.transition i j x := by
    rw [funext fun s => (A.spatial s).compatible i j x hx v]
    have h1 := hasDerivWithinAt_spatial_apply A i ht hx.1 v
    rw [((h1.const_mul (P.transition j i x)).mul_const (P.transition i j x)).add_const
      _ |>.derivWithin (uniqueDiffOn_Ici 0 t ht), h1.derivWithin (uniqueDiffOn_Ici 0 t ht)]
  have hφd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, 𝔸) (A.temporal i t) x :=
    (((A.smoothOn_temporal i).comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
      fun y hy => ⟨ht, hy⟩).contMDiffAt ((P.isOpen_baseSet i).mem_nhds hx.1)).mdifferentiableAt
        (by simp)
  have hφd' : MDifferentiableAt (𝓡 3) 𝓘(ℝ, 𝔸) (A.temporal j t) x :=
    (((A.smoothOn_temporal j).comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
      fun y hy => ⟨ht, hy⟩).contMDiffAt ((P.isOpen_baseSet j).mem_nhds hx.2)).mdifferentiableAt
        (by simp)
  have hgd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, 𝔸) (P.transition i j) x :=
    ((P.contMDiffOn_transition i j).contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp)
  have hgd' : MDifferentiableAt (𝓡 3) 𝓘(ℝ, 𝔸) (P.transition j i) x :=
    ((P.contMDiffOn_transition j i).contMDiffAt
      (((P.isOpen_baseSet j).inter (P.isOpen_baseSet i)).mem_nhds ⟨hx.2, hx.1⟩)).mdifferentiableAt
        (by simp)
  have hG := hasFDerivWithinAt_read hgd
  have hG' := hasFDerivWithinAt_read hgd'
  have hΦ := hasFDerivWithinAt_read hφd
  have hΦ' := hasFDerivWithinAt_read hφd'
  have hz : extChartAt (𝓡 3) x x ∈ range (𝓡 3) := mem_range_self _
  have hu : UniqueDiffWithinAt ℝ (range (𝓡 3)) (extChartAt (𝓡 3) x x) :=
    (𝓡 3).uniqueDiffOn _ hz
  have hev : ∀ᶠ z in 𝓝[range (𝓡 3)] (extChartAt (𝓡 3) x x),
      (extChartAt (𝓡 3) x).symm z ∈ P.baseSet i ∩ P.baseSet j :=
    nhdsWithin_le_nhds ((continuousAt_extChartAt_symm x).preimage_mem_nhds
      (ho.mem_nhds (by simpa using hx)))
  have hxx : (extChartAt (𝓡 3) x).symm (extChartAt (𝓡 3) x x) = x := extChartAt_to_inv x
  have e1 := hu.eq hΦ' (((hG'.mul' hΦ).mul' hG).congr_of_eventuallyEq
    (hev.mono fun z hz => A.temporal_compatible i j t ht _ hz)
    (by simp only [Pi.mul_apply, hxx]; exact A.temporal_compatible i j t ht x hx))
  have e2 := hu.eq (hasFDerivWithinAt_const (1 : 𝔸) (extChartAt (𝓡 3) x x) (range (𝓡 3)))
    ((hG.mul' hG').congr_of_eventuallyEq (hev.mono fun z hz => (hgg _ hz).symm)
      (by simp only [Pi.mul_apply, hxx]; exact (hgg x hx).symm))
  unfold MatrixBundle.HalfCylinderConnection.electricField
  rw [hdt, (A.spatial t).compatible i j x hx v, A.temporal_compatible i j t ht x hx]
  let g : 𝔸 := P.transition i j x
  let g' : 𝔸 := P.transition j i x
  let φ : 𝔸 := A.temporal i t x
  let dφ : 𝔸 := mfderiv (𝓡 3) 𝓘(ℝ, 𝔸) (A.temporal i t) x v
  let dφ' : 𝔸 := mfderiv (𝓡 3) 𝓘(ℝ, 𝔸) (A.temporal j t) x v
  let dg : 𝔸 := mfderiv (𝓡 3) 𝓘(ℝ, 𝔸) (P.transition i j) x v
  let dg' : 𝔸 := mfderiv (𝓡 3) 𝓘(ℝ, 𝔸) (P.transition j i) x v
  have d1 : dφ' = g' * φ * dg + (g' * dφ + dg' * φ) * g := by
    have := congrArg (fun L : R3 →L[ℝ] 𝔸 => L v) e1
    simp only [hxx, Pi.mul_apply] at this
    exact this
  have d2 : (0 : 𝔸) = g * dg' + dg * g' := by
    have := congrArg (fun L : R3 →L[ℝ] 𝔸 => L v) e2
    simp only [hxx] at this
    exact this
  have k : ∀ X : 𝔸, g * (g' * X) = X := fun X => by
    rw [← mul_assoc, hgg x hx, one_mul]
  have k' : ∀ X : 𝔸, g' * (g * X) = X := fun X => by rw [← mul_assoc, hg'g, one_mul]
  have hdg' : dg' = -(g' * (dg * g')) := by
    rw [← k' dg', eq_neg_of_add_eq_zero_left d2.symm, mul_neg]
  generalize derivWithin (fun s => (A.spatial s).form i x ![v]) (Ici 0) t = D
  generalize (A.spatial t).form i x ![v] = a
  show g' * D * g - (dφ' + ((g' * a * g + g' * dg) * (g' * φ * g) -
    g' * φ * g * (g' * a * g + g' * dg))) = g' * (D - (dφ + (a * φ - φ * a))) * g
  rw [d1, hdg']
  simp only [mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_assoc, k]
  abel

/-- A linear functional has the same sum of squares on any two orthonormal bases. -/
theorem sum_sq_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {α β : Type*} [Fintype α] [Fintype β] (e : OrthonormalBasis α ℝ V)
    (e' : OrthonormalBasis β ℝ V) (f : V →ₗ[ℝ] ℝ) :
    ∑ a, f (e a) ^ 2 = ∑ b, f (e' b) ^ 2 := by
  let w : V := (InnerProductSpace.toDual ℝ V).symm f.toContinuousLinearMap
  have hw : ∀ v, f v = inner ℝ w v := fun v =>
    (InnerProductSpace.toDual_symm_apply (x := v) (y := f.toContinuousLinearMap)).symm
  simp only [hw, e.sum_sq_inner_left, e'.sum_sq_inner_left]

/-- A real linear map into `𝕜` has the same sum of squares on any two orthonormal bases. -/
theorem sum_norm_sq_eq {𝕜 : Type*} [RCLike 𝕜] {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {α β : Type*} [Fintype α] [Fintype β]
    (e : OrthonormalBasis α ℝ V) (e' : OrthonormalBasis β ℝ V) (f : V →ₗ[ℝ] 𝕜) :
    ∑ a, ‖f (e a)‖ ^ 2 = ∑ b, ‖f (e' b)‖ ^ 2 := by
  simp only [RCLike.norm_sq_eq_def, ← pow_two, Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) (sum_sq_eq e e' (RCLike.reLm.comp f))
    (sum_sq_eq e e' (RCLike.imLm.comp f))

/-- **The energy density does not depend on the orthonormal frame** (complex matrices). -/
theorem curvatureNormSq_eq_sum {N : ℕ} {GC : Submonoid (Matrix (Fin N) (Fin N) ℂ)}
    {Q : MatrixBundle (𝓡 3) M GC}
    (g : ContMDiffRiemannianMetric (𝓡 3) ∞ R3 (fun x : M => TangentSpace (𝓡 3) x))
    (A : HalfCylinderConnection Q) (i : Q.ι) {t : ℝ} (ht : 0 ≤ t) {x : M} (hx : x ∈ Q.baseSet i) :
    letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
    ∀ {β : Type} [Fintype β] (e : OrthonormalBasis β ℝ (TangentSpace (𝓡 3) x)),
      A.curvatureNormSq g i t x = (∑ a, ∑ p, ∑ q, ‖A.electricField i t x (e a) p q‖ ^ 2) +
        2⁻¹ * ∑ a, ∑ b, ∑ p, ∑ q, ‖(A.spatial t).curvature i x ![e a, e b] p q‖ ^ 2 := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
  intro β _ e'
  have : FiniteDimensional ℝ (TangentSpace (𝓡 3) x) := inferInstanceAs (FiniteDimensional ℝ R3)
  let e := stdOrthonormalBasis ℝ (TangentSpace (𝓡 3) x)
  obtain ⟨L, hL⟩ := electricField_linear A i ht hx
  let entry : Fin N → Fin N → (TangentSpace (𝓡 3) x →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ) →
      TangentSpace (𝓡 3) x →ₗ[ℝ] ℂ := fun p q f =>
    { toFun := fun v => f v p q
      map_add' := fun u v => by simp
      map_smul' := fun c v => by simp }
  let F := (A.spatial t).curvature i x
  let slot : TangentSpace (𝓡 3) x →
      (TangentSpace (𝓡 3) x →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ) := fun u =>
    { toFun := fun v => F ![u, v]
      map_add' := fun v w => by
        have h := (F.curryLeft u).toAlternatingMap.map_vecCons_add ![] v w
        simpa using h
      map_smul' := fun c v => by
        have h := (F.curryLeft u).toAlternatingMap.map_vecCons_smul ![] c v
        simpa using h }
  have hswap : ∀ u v p q, ‖F ![u, v] p q‖ ^ 2 = ‖F ![v, u] p q‖ ^ 2 := fun u v p q => by
    have h : F ![v, u] = -F ![u, v] := by
      refine Eq.trans ?_ (F.toAlternatingMap.map_swap ![u, v] (show (0 : Fin 2) ≠ 1 by decide))
      show F ![v, u] = F (![u, v] ∘ Equiv.swap 0 1)
      congr 1
      funext k
      fin_cases k <;> rfl
    rw [h, Matrix.neg_apply, norm_neg]
  show (∑ a, ∑ p, ∑ q, ‖A.electricField i t x (e a) p q‖ ^ 2) +
    2⁻¹ * ∑ a, ∑ b, ∑ p, ∑ q, ‖F ![e a, e b] p q‖ ^ 2 = _
  congr 1
  · simp only [← hL]
    rw [Finset.sum_comm, Finset.sum_comm (γ := β)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm, Finset.sum_comm (γ := β)]
    exact Finset.sum_congr rfl fun q _ => sum_norm_sq_eq e e' (entry p q L)
  · congr 1
    have step : ∀ {α : Type} [Fintype α] (b : α → TangentSpace (𝓡 3) x),
        ∑ a, ∑ c, ∑ p, ∑ q, ‖F ![b a, e c] p q‖ ^ 2 =
          ∑ a, ∑ c, ∑ p, ∑ q, ‖F ![b a, e' c] p q‖ ^ 2 := fun b => by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm, Finset.sum_comm (γ := β)]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm, Finset.sum_comm (γ := β)]
      exact Finset.sum_congr rfl fun q _ => sum_norm_sq_eq e e' (entry p q (slot (b a)))
    rw [step e, Finset.sum_comm]
    simp only [fun u v p q => hswap (e u) (e' v) p q]
    rw [step e']

variable {𝕜 : Type*} [RCLike 𝕜] {N : ℕ} [NormedAlgebra ℝ (Matrix (Fin N) (Fin N) 𝕜)]
  {GN : Submonoid (Matrix (Fin N) (Fin N) 𝕜)} {Q : MatrixBundle (𝓡 3) M GN}

/-- For a group of unitary matrices the energy density does not depend on the trivialisation. -/
theorem curvatureNormSq_eq_of_mem
    (hG : ∀ u ∈ GN, u ∈ Matrix.unitaryGroup (Fin N) 𝕜)
    (g : ContMDiffRiemannianMetric (𝓡 3) ∞ R3 (fun x : M => TangentSpace (𝓡 3) x))
    (A : HalfCylinderConnection Q) {i j : Q.ι} {t : ℝ} (ht : 0 ≤ t) {x : M}
    (hx : x ∈ Q.baseSet i ∩ Q.baseSet j) :
    A.curvatureNormSq g j t x = A.curvatureNormSq g i t x := by
  have hu := hG _ (Q.transition_mem i j x hx)
  have hstar : Q.transition j i x = (Q.transition i j x).conjTranspose := by
    have h1 : Q.transition j i x * Q.transition i j x = 1 := by
      rw [Q.transition_mul j i j x ⟨⟨hx.2, hx.1⟩, hx.2⟩, Q.transition_self j x hx.2]
    exact left_inv_eq_right_inv h1 (Matrix.mem_unitaryGroup_iff.1 hu)
  have h2 : Q.transition i j x * (Q.transition i j x).conjTranspose = 1 :=
    Matrix.mem_unitaryGroup_iff.1 hu
  have hX : ∀ X : Matrix (Fin N) (Fin N) 𝕜,
      ∑ p, ∑ q, ‖(Q.transition j i x * X * Q.transition i j x) p q‖ ^ 2 =
        ∑ p, ∑ q, ‖X p q‖ ^ 2 := by
    intro X
    have htr : ∀ Y : Matrix (Fin N) (Fin N) 𝕜,
        ((∑ p, ∑ q, ‖Y p q‖ ^ 2 : ℝ) : 𝕜) = (Y.conjTranspose * Y).trace := by
      intro Y
      rw [Finset.sum_comm]
      simp [Matrix.trace, Matrix.mul_apply, RCLike.conj_mul]
    apply RCLike.ofReal_injective (K := 𝕜)
    rw [htr, htr, hstar]
    generalize Q.transition i j x = u at h2
    calc (((u.conjTranspose * X * u).conjTranspose) * (u.conjTranspose * X * u)).trace
        = (u.conjTranspose * (X.conjTranspose * (u * u.conjTranspose) * (X * u))).trace := by
          simp [Matrix.mul_assoc]
      _ = ((X.conjTranspose * (u * u.conjTranspose) * (X * u)) * u.conjTranspose).trace :=
          Matrix.trace_mul_comm _ _
      _ = (X.conjTranspose * X).trace := by
          rw [h2]; simp [Matrix.mul_assoc, h2]
  unfold MatrixBundle.HalfCylinderConnection.curvatureNormSq
  simp only [electricField_eq_conj A ht hx, curvature_eq_conj (A.spatial t) hx, hX]

/-- For a group of unitary matrices the supremum in the energy is the value in any trivialisation
at the point. -/
theorem iSup_curvatureNormSq_eq
    (hG : ∀ u ∈ GN, u ∈ Matrix.unitaryGroup (Fin N) 𝕜)
    (g : ContMDiffRiemannianMetric (𝓡 3) ∞ R3 (fun x : M => TangentSpace (𝓡 3) x))
    (A : HalfCylinderConnection Q) {i : Q.ι} {t : ℝ} (ht : 0 ≤ t) {x : M}
    (hx : x ∈ Q.baseSet i) :
    (⨆ j, ⨆ _ : x ∈ Q.baseSet j, ENNReal.ofReal (A.curvatureNormSq g j t x)) =
      ENNReal.ofReal (A.curvatureNormSq g i t x) :=
  le_antisymm (iSup₂_le fun _ hj => (congrArg _ (curvatureNormSq_eq_of_mem hG g A ht ⟨hx, hj⟩)).le)
    (le_iSup₂ (f := fun j _ => ENNReal.ofReal (A.curvatureNormSq g j t x)) i hx)

end Independence

/-! ### Gauge equivalence as a relation; the Lie algebra and smoothness of `φ` -/

section GaugeGroup

variable {M : Type*} [TopologicalSpace M] [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {P : MatrixBundle (𝓡 3) M G}

/-- The local maps of a gauge transformation are differentiable in time. -/
theorem differentiableWithinAt_gauge (u : HalfCylinderConnection.GaugeTransformation P) (i : P.ι) {t : ℝ} (ht : 0 ≤ t)
    {x : M} (hx : x ∈ P.baseSet i) :
    DifferentiableWithinAt ℝ (fun s => u.toFun i s x) (Ici 0) t :=
  (contMDiffOn_iff_contDiffOn.1 ((u.smoothOn i).comp
    (contMDiff_id.prodMk contMDiff_const).contMDiffOn fun s (hs : s ∈ Ici (0 : ℝ)) =>
      ⟨hs, hx⟩)).differentiableOn (by simp) t ht

/-- Gauge equivalence is transitive. -/
theorem gaugeEquivalent_trans {A B C : HalfCylinderConnection P} (hAB : A.GaugeEquivalent B)
    (hBC : B.GaugeEquivalent C) : A.GaugeEquivalent C := by
  obtain ⟨u, hu⟩ := hAB
  obtain ⟨w, hw⟩ := hBC
  have hg : ∀ i j, ∀ x ∈ P.baseSet i ∩ P.baseSet j, P.transition i j x * P.transition j i x = 1 :=
    fun i j x hx => by rw [P.transition_mul i j i x ⟨hx, hx.1⟩, P.transition_self i x hx.1]
  refine ⟨⟨fun i t x => u.toFun i t x * w.toFun i t x, fun i => ?_,
    fun i t ht x hx => G.mul_mem (u.mem i t ht x hx) (w.mem i t ht x hx),
    fun i t ht x hx => (u.isUnit i t ht x hx).mul (w.isUnit i t ht x hx),
    fun i t ht x hx => ?_, fun i j t ht x hx => ?_⟩, fun i t ht x hx => ⟨fun v => ?_, ?_⟩⟩
  · exact (contDiff_mul (𝕜 := ℝ) (𝔸 := 𝔸)).contMDiff.comp_contMDiffOn
      ((u.smoothOn i).prodMk_space (w.smoothOn i))
  · rw [Ring.inverse_mul (.inl (u.isUnit i t ht x hx))]
    exact G.mul_mem (w.inverse_mem i t ht x hx) (u.inverse_mem i t ht x hx)
  · rw [u.compatible i j t ht x hx, w.compatible i j t ht x hx]
    simp only [mul_assoc]
    rw [← mul_assoc (P.transition i j x) (P.transition j i x), hg i j x hx, one_mul]
  · rw [(hw i t ht x hx).1 v, (hu i t ht x hx).1 v, Ring.inverse_mul (.inl (u.isUnit i t ht x hx)),
      show NormedSpace.fromTangentSpace (u.toFun i t x * w.toFun i t x)
        (mfderiv (𝓡 3) 𝓘(ℝ, 𝔸) (fun y => u.toFun i t y * w.toFun i t y) x v) = _ from
        mvfderiv_mul_apply' (mdifferentiableAt_slice (u.smoothOn i) ht hx)
          (mdifferentiableAt_slice (w.smoothOn i) ht hx) v]
    simp only [mul_add, add_mul, mul_assoc, Ring.inverse_mul_cancel_left _ _ (u.isUnit i t ht x hx),
      mvfderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    abel
  · rw [(hw i t ht x hx).2, (hu i t ht x hx).2, Ring.inverse_mul (.inl (u.isUnit i t ht x hx))]
    show _ = _ + _ * derivWithin (fun s => u.toFun i s x * w.toFun i s x) (Ici 0) t
    rw [derivWithin_fun_mul (differentiableWithinAt_gauge u i ht hx)
      (differentiableWithinAt_gauge w i ht hx)]
    simp only [mul_add, add_mul, mul_assoc, Ring.inverse_mul_cancel_left _ _ (u.isUnit i t ht x hx)]
    abel

/-- Gauge equivalence is symmetric. -/
theorem gaugeEquivalent_symm [CompleteSpace 𝔸] {A B : HalfCylinderConnection P}
    (h : A.GaugeEquivalent B) : B.GaugeEquivalent A := by
  obtain ⟨u, hu⟩ := h
  have hg : ∀ i j, ∀ x ∈ P.baseSet i ∩ P.baseSet j, P.transition i j x * P.transition j i x = 1 :=
    fun i j x hx => by rw [P.transition_mul i j i x ⟨hx, hx.1⟩, P.transition_self i x hx.1]
  let v : P.ι → ℝ → M → 𝔸 := fun i t x => Ring.inverse (u.toFun i t x)
  have hv : ∀ i, ∀ t ≥ (0 : ℝ), ∀ x ∈ P.baseSet i, IsUnit (v i t x) ∧
      Ring.inverse (v i t x) = u.toFun i t x := fun i t ht x hx => by
    obtain ⟨a, ha⟩ := u.isUnit i t ht x hx
    simp only [v, ← ha, Ring.inverse_unit, inv_inv]
    exact ⟨Units.isUnit _, trivial⟩
  have hsm : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, 𝔸) ∞
      (fun p : ℝ × M => v i p.1 p.2) (Ici 0 ×ˢ P.baseSet i) := fun i p hp => by
    obtain ⟨a, ha⟩ := u.isUnit i p.1 hp.1 p.2 hp.2
    exact ((ha ▸ contDiffAt_ringInverse ℝ a).contMDiffAt).comp_contMDiffWithinAt p
      (u.smoothOn i p hp)
  let w : HalfCylinderConnection.GaugeTransformation P :=
    { toFun := v
      smoothOn := hsm
      mem := u.inverse_mem
      isUnit := fun i t ht x hx => (hv i t ht x hx).1
      inverse_mem := fun i t ht x hx => (hv i t ht x hx).2.symm ▸ u.mem i t ht x hx
      compatible := fun i j t ht x hx => by
        have h1 := u.compatible i j t ht x hx
        have hji : IsUnit (P.transition j i x) :=
          ⟨⟨_, _, hg j i x ⟨hx.2, hx.1⟩, hg i j x hx⟩, rfl⟩
        have hij : IsUnit (P.transition i j x) :=
          ⟨⟨_, _, hg i j x hx, hg j i x ⟨hx.2, hx.1⟩⟩, rfl⟩
        show Ring.inverse (u.toFun j t x) = _
        rw [h1, Ring.inverse_mul (.inr hij), Ring.inverse_mul (.inl hji),
          show Ring.inverse (P.transition i j x) = P.transition j i x from
            left_inv_eq_right_inv (Ring.inverse_mul_cancel _ hij) (hg i j x hx),
          show Ring.inverse (P.transition j i x) = P.transition i j x from
            left_inv_eq_right_inv (Ring.inverse_mul_cancel _ hji) (hg j i x ⟨hx.2, hx.1⟩),
          mul_assoc] }
  refine ⟨w, fun i t ht x hx => ⟨fun e => ?_, ?_⟩⟩
  · show _ = Ring.inverse (v i t x) * _ * v i t x + Ring.inverse (v i t x) *
      NormedSpace.fromTangentSpace (v i t x) (mfderiv (𝓡 3) 𝓘(ℝ, 𝔸) (v i t) x e)
    have h0 : (fun y => u.toFun i t y * v i t y) =ᶠ[𝓝 x] fun _ => (1 : 𝔸) :=
      Filter.eventually_of_mem ((P.isOpen_baseSet i).mem_nhds hx) fun y hy =>
        Ring.mul_inverse_cancel _ (u.isUnit i t ht y hy)
    have h1 : mvfderiv (𝓡 3) (u.toFun i t) x e * v i t x +
        u.toFun i t x * mvfderiv (𝓡 3) (v i t) x e = 0 :=
      (mvfderiv_mul_apply' (mdifferentiableAt_slice (u.smoothOn i) ht hx)
        (mdifferentiableAt_slice (hsm i) ht hx) e).symm.trans
          ((mvfderiv_congr_of_eventuallyEq (E := R3) (I := 𝓡 3) h0 mdifferentiableAt_const e).trans
            (show mvfderiv (𝓡 3) (fun _ : M => (1 : 𝔸)) x e = 0 by simp [mvfderiv]))
    rw [add_eq_zero_iff_neg_eq] at h1
    rw [(hv i t ht x hx).2, (hu i t ht x hx).1 e]
    simp only [mvfderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at h1
    simp only [mul_add, add_mul, mul_assoc, v, ← h1,
      Ring.mul_inverse_cancel _ (u.isUnit i t ht x hx), mul_one,
      Ring.mul_inverse_cancel_left _ _ (u.isUnit i t ht x hx)]
    abel
  · show _ = Ring.inverse (v i t x) * _ * v i t x + Ring.inverse (v i t x) *
      derivWithin (fun s => v i s x) (Ici 0) t
    have h1 := (derivWithin_fun_mul (differentiableWithinAt_gauge u i ht hx)
      (differentiableWithinAt_gauge w i ht hx)).symm.trans
        ((derivWithin_congr (fun s (hs : s ∈ Ici (0 : ℝ)) =>
          Ring.mul_inverse_cancel _ (u.isUnit i s hs x hx))
          (Ring.mul_inverse_cancel _ (u.isUnit i t ht x hx))).trans (congrFun (derivWithin_fun_const _ _) t))
    simp only [w, v, Pi.zero_apply] at h1
    rw [add_eq_zero_iff_neg_eq] at h1
    rw [(hv i t ht x hx).2, (hu i t ht x hx).2]
    simp only [mul_add, add_mul, mul_assoc, v, ← h1,
      Ring.mul_inverse_cancel _ (u.isUnit i t ht x hx), mul_one,
      Ring.mul_inverse_cancel_left _ _ (u.isUnit i t ht x hx)]
    abel

/-- Gauge equivalence preserves anti-self-duality. -/
theorem isAntiSelfDual_of_gaugeEquivalent [CompleteSpace 𝔸] {A B : HalfCylinderConnection P}
    (h : A.GaugeEquivalent B) {g : ContMDiffRiemannianMetric (𝓡 3) ∞ R3
      (fun x : M => TangentSpace (𝓡 3) x)} {o : Manifold.Orientation (𝓡 3) M} :
    A.IsAntiSelfDual g o ↔ B.IsAntiSelfDual g o := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨w, hw⟩ := gaugeEquivalent_symm ⟨u, hu⟩
  exact ⟨hu.isAntiSelfDual, hw.isAntiSelfDual⟩

/-- For `SU(n)` gauge equivalent connections have the same energy. -/
theorem energy_eq_of_gaugeEquivalent [MeasurableSpace M] [BorelSpace M] {N : ℕ}
    {Q : MatrixBundle (𝓡 3) M (Matrix.specialUnitaryGroup (Fin N) ℂ)}
    {A B : HalfCylinderConnection Q} (h : A.GaugeEquivalent B)
    (g : ContMDiffRiemannianMetric (𝓡 3) ∞ R3 (fun x : M => TangentSpace (𝓡 3) x)) :
    B.energy g = A.energy g := by
  obtain ⟨u, hu⟩ := h
  exact hu.energy_eq g

/-- **The temporal gauge.**  For the group `SU(n)` there is exactly one gauge transformation that is
the identity at time zero and carries the connection to one without component along `dt`. -/
theorem exists_temporal_eq_zero {n : ℕ} [NeZero n]
    {Q : MatrixBundle.{0} (𝓡 3) M (Matrix.specialUnitaryGroup (Fin n) ℂ)}
    (A : HalfCylinderConnection Q) :
    ∃ u : HalfCylinderConnection.GaugeTransformation Q,
      (∀ i, ∀ x ∈ Q.baseSet i, u.toFun i 0 x = 1) ∧
      (∃ B : HalfCylinderConnection Q, u.Carries A B ∧ ∀ i t x, B.temporal i t x = 0) ∧
      ∀ w : HalfCylinderConnection.GaugeTransformation Q,
        (∀ i, ∀ x ∈ Q.baseSet i, w.toFun i 0 x = 1) →
        (∃ B : HalfCylinderConnection Q, w.Carries A B ∧ ∀ i t x, B.temporal i t x = 0) →
          ∀ i, ∀ t ≥ 0, ∀ x ∈ Q.baseSet i, w.toFun i t x = u.toFun i t x := by
  obtain ⟨u, hu⟩ := A.exists_isTemporalGauge
  refine ⟨hu.gauge, fun i x hx => (hu i x hx).1, ⟨_, hu.carries, fun _ _ _ => rfl⟩,
    fun w hw0 ⟨B, hB, hB0⟩ i t ht x hx => ?_⟩
  have hd : ∀ s, 0 ≤ s → HasDerivWithinAt (fun s => w.toFun i s x)
      (-A.temporal i s x * w.toFun i s x) (Ici 0) s := fun s hs => by
    have h := (hB i s hs x hx).2
    have hw := w.isUnit i s hs x hx
    rw [hB0, mul_assoc, ← mul_add] at h
    have h1 : A.temporal i s x * w.toFun i s x +
        derivWithin (fun s => w.toFun i s x) (Ici 0) s = 0 := by
      have h2 := congrArg (w.toFun i s x * ·) h
      simpa [Ring.mul_inverse_cancel_left _ _ hw] using h2.symm
    rw [neg_mul, ← eq_neg_of_add_eq_zero_right h1]
    exact (differentiableWithinAt_gauge w i hs hx).hasDerivWithinAt
  exact HalfLineEquation.eqOn_Ici (continuousOn_temporal (A := A) i hx).neg hd (hu i x hx).2
    ((hw0 i x hx).trans (hu i x hx).1.symm) ht

end GaugeGroup

/-- The matrices `cos s + sin s J`. -/
abbrev rot (s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := Real.cos s • 1 + Real.sin s • J

/-- The rotation `cos s + sin s J` has derivative itself times `J`. -/
theorem hasDerivAt_rot (s : ℝ) : HasDerivAt rot (rot s * J) s := by
  refine (((Real.hasDerivAt_cos s).smul_const (1 : Matrix (Fin 2) (Fin 2) ℂ)).add
    ((Real.hasDerivAt_sin s).smul_const J)).congr_deriv ?_
  rw [rot, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, GaugeEquivalenceSanity.diag_mul_diag]
  module

/-- The gauge transformation `cos f + sin f J` with `f = t (1 + x₀)` carries the trivial connection
to `t J dx₀ + (1 + x₀) J dt`. -/
theorem exists_gaugeEquivalent_trivial :
    ∃ A : HalfCylinderConnection (product (𝓡 3) R3 (Matrix.specialUnitaryGroup (Fin 2) ℂ)),
      (∀ (t : ℝ) (x v : R3), (A.spatial t).form PUnit.unit x ![v] = (t * v 0) • J) ∧
      (∀ (t : ℝ) (x : R3), A.temporal PUnit.unit t x = (1 + x 0) • J) ∧
      (static (ofForm (Gauge.Connection.trivial (𝓡 3) R3
        (Matrix.specialUnitaryGroup (Fin 2) ℂ)))).GaugeEquivalent A := by
  let dX : Gauge.Connection (𝓡 3) R3 (Matrix.specialUnitaryGroup (Fin 2) ℂ) :=
    Connection.ofContDiff (fun _ => (EuclideanSpace.proj (0 : Fin 3)).smulRight J) contDiff_const
      fun _ _ => ConnectionSanity.smul_mem_lieAlgebra ConnectionSanity.diag_mem_lieAlgebra _
  let A : HalfCylinderConnection (product (𝓡 3) R3 (Matrix.specialUnitaryGroup (Fin 2) ℂ)) :=
    { moving su2_add dX (Gauge.Connection.trivial _ _ _) id contDiff_id with
      temporal := fun _ _ x => (1 + x 0) • J
      smoothOn_temporal := fun _ => (((contDiff_const.add (EuclideanSpace.proj (0 : Fin 3) :
          R3 →L[ℝ] ℝ).contDiff).smul contDiff_const).contMDiff.comp contMDiff_snd).contMDiffOn
      temporal_mem_lieAlgebra := fun _ _ _ _ _ =>
        ConnectionSanity.smul_mem_lieAlgebra ConnectionSanity.diag_mem_lieAlgebra _
      temporal_compatible := fun _ _ _ _ _ _ => by simp [product] }
  let f : ℝ × R3 → ℝ := fun p => p.1 + p.1 * p.2 0
  have hf : ContDiff ℝ ∞ f := contDiff_fst.add (contDiff_fst.mul
    ((EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).contDiff.comp contDiff_snd))
  have hrot : ContDiff ℝ ∞ rot := (Real.contDiff_cos.smul contDiff_const).add
    (Real.contDiff_sin.smul contDiff_const)
  have hmem : ∀ s, rot s ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    GaugeEquivalenceSanity.cos_add_sin_diag_mem_specialUnitaryGroup
  let u : HalfCylinderConnection.GaugeTransformation
      (product (𝓡 3) R3 (Matrix.specialUnitaryGroup (Fin 2) ℂ)) :=
    { toFun := fun _ t x => rot (f (t, x))
      smoothOn := fun _ => by
        refine ((hrot.comp hf).contMDiff.comp ?_).contMDiffOn
        exact contMDiff_fst.prodMk_space contMDiff_snd
      mem := fun _ _ _ _ _ => hmem _
      isUnit := fun _ _ _ _ _ =>
        (Gauge.isUnit_and_inverse_mem_specialUnitaryGroup (hmem _)).1
      inverse_mem := fun _ _ _ _ _ =>
        (Gauge.isUnit_and_inverse_mem_specialUnitaryGroup (hmem _)).2
      compatible := fun _ _ _ _ _ _ => by simp [product] }
  refine ⟨A, fun t x v => ?_, fun _ _ => rfl, u, fun i t ht x hx => ⟨fun (v : R3) => ?_, ?_⟩⟩
  · show t • (v 0 • J) + 0 = _
    rw [add_zero, smul_smul]
  all_goals
    have hU := (Gauge.isUnit_and_inverse_mem_specialUnitaryGroup
      (hmem (f (t, x)))).1
  · have hd : fderiv ℝ (fun y => rot (f (t, y))) x v = (t * v 0) • (rot (f (t, x)) * J) := by
      have h := ((hasDerivAt_rot (f (t, x))).hasFDerivAt.comp x
        (((EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).hasFDerivAt.const_mul t).const_add t))
      exact (DFunLike.congr_fun h.fderiv v).trans (by simp [smul_smul])
    show t • (v 0 • J) + 0 = Ring.inverse (rot (f (t, x))) * 0 * rot (f (t, x)) +
      Ring.inverse (rot (f (t, x))) * NormedSpace.fromTangentSpace (rot (f (t, x)))
        (mfderiv (𝓡 3) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) (fun y => rot (f (t, y))) x v)
    rw [mfderiv_eq_fderiv]
    show _ = _ + _ * fderiv ℝ (fun y => rot (f (t, y))) x v
    rw [hd, mul_smul_comm, Ring.inverse_mul_cancel_left _ _ hU]
    simp [mul_assoc]
  · have hd : HasDerivWithinAt (fun s => rot (f (s, x)))
        ((1 + x 0) • (rot (f (t, x)) * J)) (Ici 0) t :=
      ((hasDerivAt_rot (f (t, x))).scomp t (g₁ := rot) (h := fun s => f (s, x))
        (((hasDerivAt_id t).add ((hasDerivAt_id t).mul_const (x 0))).congr_deriv
          (show 1 + 1 * x 0 = 1 + x 0 by ring))).hasDerivWithinAt
    show (1 + x 0) • J = Ring.inverse (rot (f (t, x))) * 0 * rot (f (t, x)) +
      Ring.inverse (rot (f (t, x))) * derivWithin (fun s => rot (f (s, x))) (Ici 0) t
    rw [hd.derivWithin (uniqueDiffOn_Ici 0 t ht), mul_smul_comm,
      Ring.inverse_mul_cancel_left _ _ hU]
    simp

/-- The coefficient of `dt` has values in the Lie algebra: for `SU(2)` it is never the identity. -/
theorem temporal_ne_one
    (P : MatrixBundle.{0} (𝓡 3) R3 (Matrix.specialUnitaryGroup (Fin 2) ℂ)) (i : P.ι)
    (hi : P.baseSet i = univ) (A : HalfCylinderConnection P) : A.temporal i 0 0 ≠ 1 := by
  intro h
  have h1 := A.temporal_mem_lieAlgebra i 0 le_rfl 0 (hi ▸ trivial)
  rw [h, mem_lieAlgebra_specialUnitaryGroup_iff] at h1
  simp at h1

/-- The coefficient of `dt` is smooth: it is never `|x₀|`. -/
theorem temporal_ne_abs (P : MatrixBundle.{0} (𝓡 3) R3 (⊤ : Submonoid ℝ)) (i : P.ι)
    (hi : P.baseSet i = univ) (A : HalfCylinderConnection P) :
    A.temporal i 0 ≠ fun x => |x 0| := by
  intro h
  have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (A.temporal i 0) :=
    contMDiffOn_univ.1 ((A.smoothOn_temporal i).comp
      (contMDiff_const.prodMk contMDiff_id).contMDiffOn fun x _ => ⟨self_mem_Ici, by simp [hi]⟩)
  rw [h] at h1
  have h2 : DifferentiableAt ℝ
      (fun s : ℝ => |(s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : R3) 0|) 0 :=
    ((h1.contDiff.differentiable (by simp)).comp
      (differentiable_id.smul_const _)).differentiableAt
  simp only [PiLp.smul_apply, PiLp.single_apply, if_true, smul_eq_mul, mul_one] at h2
  exact not_differentiableAt_abs_zero h2

/-- The sign of the bracket in the electric field `∂a/∂t - (dφ + [a, φ])`: for `a = C dx₀` and
`φ = diag (1, 0)`, `C` the nilpotent upper triangular matrix, it is `C` on `e₀`. -/
theorem electricField_commutator
    (P : MatrixBundle.{0} (𝓡 3) R3 (⊤ : Submonoid (Matrix (Fin 2) (Fin 2) ℝ))) (i : P.ι)
    (A : HalfCylinderConnection P)
    (hA : ∀ t, (A.spatial t).form i = fun _ : R3 =>
      ContinuousAlternatingMap.ofSubsingleton ℝ R3 (Matrix (Fin 2) (Fin 2) ℝ) (0 : Fin 1)
        ((EuclideanSpace.proj (0 : Fin 3)).smulRight !![0, 1; 0, 0]))
    (hφ : A.temporal i = fun _ _ => !![1, 0; 0, 0]) :
    A.electricField i 0 (0 : R3) (EuclideanSpace.single 0 1) 0 1 = 1 := by
  unfold MatrixBundle.HalfCylinderConnection.electricField
  have hv : (ContinuousAlternatingMap.ofSubsingleton ℝ R3 (Matrix (Fin 2) (Fin 2) ℝ) (0 : Fin 1)
      ((EuclideanSpace.proj (0 : Fin 3)).smulRight !![0, 1; 0, 0]))
      ![(EuclideanSpace.single 0 1 : R3)] = !![0, 1; 0, 0] := by
    show ((EuclideanSpace.single 0 1 : R3) 0) • (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) = _
    simp
  rw [hφ]
  let C : Matrix (Fin 2) (Fin 2) ℝ := (ContinuousAlternatingMap.ofSubsingleton ℝ R3
      (Matrix (Fin 2) (Fin 2) ℝ) (0 : Fin 1)
      ((EuclideanSpace.proj (0 : Fin 3)).smulRight !![0, 1; 0, 0]))
      ![(EuclideanSpace.single 0 1 : R3)]
  simp only [hA, derivWithin_fun_const, mfderiv_const, Pi.zero_apply]
  show (0 - (0 + (C * !![1, 0; 0, 0] - !![1, 0; 0, 0] * C)) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 1
  rw [show C = !![0, 1; 0, 0] from hv]
  simp

/-- A gauge transformation changes by `g⁻¹ u g`: for the shear `g` it carries `diag (2, 1)` to a
matrix with upper right entry `1`. -/
theorem gaugeTransformation_shear
    (P : MatrixBundle.{0} (𝓡 3) R3 (⊤ : Submonoid (Matrix (Fin 2) (Fin 2) ℝ))) (i j : P.ι)
    (hi : P.baseSet i = univ) (hj : P.baseSet j = univ)
    (hij : P.transition i j = fun _ => !![1, 1; 0, 1])
    (hji : P.transition j i = fun _ => !![1, -1; 0, 1]) (u : HalfCylinderConnection.GaugeTransformation P)
    (hu : u.toFun i 0 0 = !![2, 0; 0, 1]) : u.toFun j 0 0 0 1 = 1 := by
  rw [u.compatible i j 0 le_rfl 0 ⟨hi ▸ trivial, hj ▸ trivial⟩, hu, hij, hji]
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  norm_num

/-- The values of a gauge transformation lie in the group: for `SU(2)` twice the identity is no
value. -/
theorem gaugeTransformation_ne_two
    (P : MatrixBundle.{0} (𝓡 3) R3 (Matrix.specialUnitaryGroup (Fin 2) ℂ)) (i : P.ι)
    (hi : P.baseSet i = univ) (u : HalfCylinderConnection.GaugeTransformation P) :
    u.toFun i 0 0 ≠ (2 : ℂ) • 1 := by
  intro h
  have h1 := (Matrix.mem_specialUnitaryGroup_iff.1 (u.mem i 0 le_rfl 0 (hi ▸ trivial))).2
  rw [h, Matrix.det_smul, Matrix.det_one, Fintype.card_fin] at h1
  norm_num at h1

end Gauge.HalfCylinderSanity

end
