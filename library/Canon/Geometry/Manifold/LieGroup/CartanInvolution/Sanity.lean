import Canon.Geometry.Manifold.LieGroup.CartanInvolution
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.Instances.RealVectorSpace

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AffineGroupScheme LieGroup
open scoped Manifold ContDiff ComplexConjugate BoundedContinuousFunction

noncomputable section

namespace LieGroup.CartanInvolutionSanity

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Degenerate case: the constant map `t ↦ 1` is a one-parameter subgroup of every Lie group.
Catalogue: nt-def-one-parameter-subgroup. -/
theorem isOneParameterSubgroup_one : IsOneParameterSubgroup I (fun _ : ℝ => (1 : G)) :=
  ⟨fun _ _ => (mul_one 1).symm, contMDiff_const⟩

/-- Degenerate case: for the trivial representation every derivative `π(X)φ` is `0`.
Catalogue: nt-def-differentiable-vector. -/
theorem lieDerivative_one (X : E) (φ : V) :
    lieDerivative I (1 : G →* (V →L[ℂ] V)) X φ = 0 := by
  simp [lieDerivative]

/-- Unfolding of `C^{k+1}`. -/
theorem mem_contDiffVectors_succ (π : G →* (V →L[ℂ] V)) (k : ℕ) (φ : V) :
    φ ∈ contDiffVectors I π (k + 1) ↔ φ ∈ contDiffVectors I π k ∧ ∀ X : E,
      ∃ ψ ∈ contDiffVectors I π k, HasDerivAt (fun t : ℝ => π (LieGroup.exp I G (t • X)) φ) ψ 0 :=
  Iff.rfl

/-- Degenerate case (dimension `0`): on a discrete group with `Tgt_e(G) = 0`, `exp ≡ 1`, since a
`C^∞` homomorphism `ℝ → G` is continuous, hence constant at `φ(0) = 1`.
Catalogue: nt-con-exponential-map-of-a-lie-group. -/
theorem exp_eq_one_of_subsingleton [Subsingleton E] [DiscreteTopology G] (v : E) :
    LieGroup.exp I G v = 1 := by
  rw [LieGroup.exp]
  split_ifs with h
  · obtain ⟨hφ, -⟩ := h.choose_spec
    have h0 : h.choose 0 = 1 := by
      have h00 := hφ.1 0 0
      rw [add_zero] at h00
      exact (left_eq_mul.1 h00).symm ▸ rfl
    rw [← h0]
    exact PreconnectedSpace.constant inferInstance hφ.2.continuous
  · rfl

/-- For the trivial representation every vector is `C^k`. -/
theorem contDiffVectors_one (k : ℕ) : contDiffVectors I (1 : G →* (V →L[ℂ] V)) k = ⊤ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    refine eq_top_iff.2 fun φ _ => (mem_contDiffVectors_succ I _ k φ).2 ⟨by simp [ih], ?_⟩
    intro X
    exact ⟨0, zero_mem _, by simpa using hasDerivAt_const (0 : ℝ) φ⟩

/-- Degenerate case: for the trivial representation every vector is smooth, `V^∞ = V`.
Catalogue: nt-def-smooth-vector. -/
theorem smoothVectors_one : smoothVectors I (1 : G →* (V →L[ℂ] V)) = ⊤ := by
  simp [smoothVectors, contDiffVectors_one]

/-- Test, stability half (Getz–Hahn, Lemma 5.3; stated, not proved): for a continuous
representation of a real Lie group on a Hilbert space, `V^∞` is `G`-stable. The proof needs
`exp(t Ad(g⁻¹)X) = g⁻¹ exp(tX) g`, i.e. existence and uniqueness of one-parameter subgroups with
given velocity, which neither Mathlib nor Canon has.
Catalogue: nt-def-smooth-vector. -/
def SmoothVectorsStable [RealLieGroup I G] {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [CompleteSpace W] (π : G →* (W →L[ℂ] W)) : Prop :=
  Continuous (fun p : G × W => π p.1 p.2) →
    ∀ (g : G) {φ : W}, φ ∈ smoothVectors I π → π g φ ∈ smoothVectors I π

end General

/-- The additive group `ℝ`, as `Multiplicative ℝ`, charted by itself. -/
instance : ChartedSpace ℝ (Multiplicative ℝ) := chartedSpaceSelf ℝ

/-- The linear path `t ↦ t v` in `ℝ`. -/
def linearPath (v : ℝ) : ℝ → Multiplicative ℝ := fun t => Multiplicative.ofAdd (t * v)

/-- The velocity of `t ↦ t v` at `0` is `v`. -/
theorem mfderiv_linearPath (v : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (linearPath v) 0 (1 : ℝ) = v := by
  change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t * v) 0 (1 : ℝ) = v
  rw [mfderiv_eq_fderiv, (hasDerivAt_mul_const v).hasFDerivAt.fderiv]
  exact one_smul ℝ v

/-- The linear paths `t ↦ t v` are one-parameter subgroups of `ℝ`.
Catalogue: nt-def-one-parameter-subgroup. -/
theorem isOneParameterSubgroup_linearPath (v : ℝ) :
    IsOneParameterSubgroup 𝓘(ℝ, ℝ) (linearPath v) := by
  refine ⟨fun s t => ?_, ?_⟩
  · simp only [linearPath, add_mul, ofAdd_add]
  · change ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ => t * v)
    rw [contMDiff_iff_contDiff]
    exact contDiff_id.mul contDiff_const

/-- Non-instance: `t ↦ t²` is smooth with value `0` at `0` but is not a homomorphism.
Catalogue: nt-def-one-parameter-subgroup. -/
theorem not_isOneParameterSubgroup_sq :
    ¬ IsOneParameterSubgroup 𝓘(ℝ, ℝ) (fun t : ℝ => Multiplicative.ofAdd (t ^ 2)) := by
  intro h
  have := congrArg Multiplicative.toAdd (h.1 1 1)
  norm_num [toAdd_mul] at this

/-- Every one-parameter subgroup of `ℝ` is linear. -/
theorem eq_linearPath {φ : ℝ → Multiplicative ℝ} (hφ : IsOneParameterSubgroup 𝓘(ℝ, ℝ) φ) :
    φ = linearPath (Multiplicative.toAdd (φ 1)) := by
  let f : ℝ →+ ℝ :=
    { toFun := fun t => Multiplicative.toAdd (φ t)
      map_zero' := by
        have h := congrArg Multiplicative.toAdd (hφ.1 0 0)
        rw [add_zero, toAdd_mul] at h
        linarith
      map_add' := fun s t => by simp only [hφ.1 s t, toAdd_mul] }
  have hf : Continuous f := continuous_toAdd.comp hφ.2.continuous
  funext t
  have h := map_real_smul f hf t 1
  simp only [smul_eq_mul, mul_one] at h
  exact h

/-- A one-parameter subgroup of `ℝ` with velocity `v` takes the value `v` at `1`. -/
theorem apply_one_of_mfderiv {φ : ℝ → Multiplicative ℝ} {v : ℝ}
    (hφ : IsOneParameterSubgroup 𝓘(ℝ, ℝ) φ)
    (hd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ 0 (1 : ℝ) = v) : φ 1 = Multiplicative.ofAdd v := by
  rw [eq_linearPath hφ, mfderiv_linearPath] at hd
  rw [← hd, ofAdd_toAdd]

/-- The exponential map of the additive group `ℝ` is the identity `ℝ = Tgt_0(ℝ) → ℝ`.
Catalogue: nt-con-exponential-map-of-a-lie-group. -/
theorem exp_multiplicative_real (v : ℝ) :
    LieGroup.exp 𝓘(ℝ, ℝ) (Multiplicative ℝ) v = Multiplicative.ofAdd v := by
  have h : ∃ φ : ℝ → Multiplicative ℝ, IsOneParameterSubgroup 𝓘(ℝ, ℝ) φ ∧
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ 0 (1 : ℝ) = v :=
    ⟨linearPath v, isOneParameterSubgroup_linearPath v, mfderiv_linearPath v⟩
  rw [LieGroup.exp, dif_pos h]
  exact apply_one_of_mfderiv h.choose_spec.1 h.choose_spec.2

/-- For the commutative group `ℝ`, `exp` is a homomorphism: `exp(v + w) = exp(v) exp(w)`.
Catalogue: nt-con-exponential-map-of-a-lie-group. -/
theorem exp_add_multiplicative_real (v w : ℝ) :
    LieGroup.exp 𝓘(ℝ, ℝ) (Multiplicative ℝ) (v + w) =
      LieGroup.exp 𝓘(ℝ, ℝ) (Multiplicative ℝ) v * LieGroup.exp 𝓘(ℝ, ℝ) (Multiplicative ℝ) w := by
  simp only [exp_multiplicative_real, ofAdd_add]

/-- The unitary character `t ↦ e^{it}` of `ℝ` on `ℂ`. -/
def unitaryChar : Multiplicative ℝ →* (ℂ →L[ℂ] ℂ) where
  toFun t := Complex.exp (Multiplicative.toAdd t * Complex.I) • ContinuousLinearMap.id ℂ ℂ
  map_one' := by ext; simp
  map_mul' s t := by
    ext
    simp [add_mul, Complex.exp_add]

/-- The orbit derivative of `e^{it}`. -/
theorem hasDerivAt_unitaryChar (X : ℝ) (φ : ℂ) :
    HasDerivAt (fun t : ℝ => unitaryChar (LieGroup.exp 𝓘(ℝ, ℝ) (Multiplicative ℝ) (t • X)) φ)
      (X * Complex.I * φ) 0 := by
  have hfun : (fun t : ℝ => unitaryChar (LieGroup.exp 𝓘(ℝ, ℝ) (Multiplicative ℝ) (t • X)) φ) =
      fun t : ℝ => Complex.exp (↑t * (↑X * Complex.I)) * φ := by
    funext t
    simp [unitaryChar, exp_multiplicative_real, mul_assoc]
  rw [hfun]
  simpa using
    (((hasDerivAt_id ((0 : ℝ) : ℂ)).mul_const ((X : ℂ) * Complex.I)).cexp.mul_const φ).comp_ofReal

/-- For `π(t) = e^{it}`, `Xφ = iXφ`: the derivative is taken at `t = 0` along `exp(tX) = tX`.
Catalogue: nt-def-differentiable-vector. -/
theorem lieDerivative_unitaryChar (X : ℝ) (φ : ℂ) :
    lieDerivative 𝓘(ℝ, ℝ) unitaryChar X φ = X * Complex.I * φ :=
  (hasDerivAt_unitaryChar X φ).deriv

/-- Every vector of the character `e^{it}` is `C^k`, for every `k`.
Catalogue: nt-def-differentiable-vector. -/
theorem contDiffVectors_unitaryChar (k : ℕ) : contDiffVectors 𝓘(ℝ, ℝ) unitaryChar k = ⊤ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    refine eq_top_iff.2 fun φ _ => (mem_contDiffVectors_succ _ _ _ _).2
      ⟨by rw [ih]; exact Submodule.mem_top, fun X =>
        ⟨_, by rw [ih]; exact Submodule.mem_top, hasDerivAt_unitaryChar X φ⟩⟩

/-- Every vector of the character `e^{it}` is smooth: `V^∞ = V`.
Catalogue: nt-def-smooth-vector. -/
theorem smoothVectors_unitaryChar : smoothVectors 𝓘(ℝ, ℝ) unitaryChar = ⊤ := by
  simp [smoothVectors, contDiffVectors_unitaryChar]

/-- Translation `(π(s)f)(x) = f(x + s)` on bounded continuous functions `ℝ → ℂ`. -/
def translation : Multiplicative ℝ →* ((ℝ →ᵇ ℂ) →L[ℂ] (ℝ →ᵇ ℂ)) where
  toFun s := BoundedContinuousFunction.compContinuousCLM (𝕜 := ℂ) (β := ℂ)
    ⟨fun x => x + Multiplicative.toAdd s, continuous_id.add continuous_const⟩
  map_one' := by ext f x; simp
  map_mul' s t := by ext f x; simp [add_assoc]

/-- The tent `x ↦ min(|x|, 1)`, not differentiable at `0`. -/
def tent : ℝ →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x : ℝ => ((min |x| 1 : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp (continuous_abs.min continuous_const)) 1 fun x => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg x) zero_le_one)]
      exact min_le_right _ _

/-- Non-instance: the tent is not a `C^1` vector of translation (its orbit is not differentiable).
Catalogue: nt-def-differentiable-vector. -/
theorem tent_not_mem_contDiffVectors_one : tent ∉ contDiffVectors 𝓘(ℝ, ℝ) translation 1 := by
  let _ : NormedSpace ℝ (ℝ →ᵇ ℂ) := NormedSpace.complexToReal
  intro h
  obtain ⟨ψ, -, hψ⟩ := ((mem_contDiffVectors_succ _ _ _ _).1 h).2 1
  have hd2 := (Complex.reCLM.comp ((BoundedContinuousFunction.evalCLM (β := ℂ) ℂ
    (0 : ℝ)).restrictScalars ℝ)).differentiableAt.comp (0 : ℝ) hψ.differentiableAt
  have hd3 : DifferentiableAt ℝ (fun t : ℝ => min |t| 1) 0 := by
    convert hd2 using 1
    all_goals first
      | rfl
      | (funext t; simp [translation, tent, exp_multiplicative_real])
  have hev : (fun t : ℝ => min |t| 1) =ᶠ[nhds 0] fun t => |t| := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    exact min_eq_left ht.le
  exact not_differentiableAt_abs_zero (hev.differentiableAt_iff.1 hd3)

/-- Non-instance: the tent is not a smooth vector of translation, so `V^∞ ≠ V` there.
Catalogue: nt-def-smooth-vector. -/
theorem tent_not_mem_smoothVectors : tent ∉ smoothVectors 𝓘(ℝ, ℝ) translation := fun h =>
  tent_not_mem_contDiffVectors_one (iInf_le (fun k => contDiffVectors 𝓘(ℝ, ℝ) translation k) 1 h)

end LieGroup.CartanInvolutionSanity

namespace Representation.CartanInvolutionSanity

/-- Degenerate case: every representation is `1`-finite (`v` spans a stable line).
Catalogue: nt-def-h-finite-representation. -/
theorem isLocallyFiniteOn_bot {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) : ρ.IsLocallyFiniteOn ⊥ := fun v =>
  ⟨k ∙ v, inferInstance, Submodule.mem_span_singleton_self v, fun h hh w hw => by
    rw [Subgroup.mem_bot.1 hh, map_one]
    exact hw⟩

/-- A finite-dimensional representation is `H`-finite for every `H`.
Catalogue: nt-def-h-finite-representation. -/
theorem isLocallyFiniteOn_of_finiteDimensional {k G V : Type*} [Field k] [Group G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] (ρ : Representation k G V)
    (H : Subgroup G) : ρ.IsLocallyFiniteOn H := fun _ =>
  ⟨⊤, inferInstance, Submodule.mem_top, fun _ _ _ _ => Submodule.mem_top⟩

/-- The translation representation of `ℤ` on `ℤ →₀ ℚ`. -/
def shift : Representation ℚ (Multiplicative ℤ) (Multiplicative ℤ →₀ ℚ) where
  toFun g := Finsupp.lmapDomain ℚ ℚ (g * ·)
  map_one' := by ext; simp
  map_mul' g h := by ext; simp [mul_assoc]

/-- Non-instance: translation on `ℤ →₀ ℚ` is not `ℤ`-finite (the translates of `δ_0` are
independent).
Catalogue: nt-def-h-finite-representation. -/
theorem not_isLocallyFiniteOn_shift : ¬ shift.IsLocallyFiniteOn ⊤ := by
  intro h
  obtain ⟨W, hW, h1, hst⟩ := h (Finsupp.single 1 1)
  have hmem : ∀ g : Multiplicative ℤ, Finsupp.single g (1 : ℚ) ∈ W := fun g => by
    simpa [shift] using hst g (Subgroup.mem_top g) _ h1
  have hli : LinearIndependent ℚ
      (fun g : Multiplicative ℤ => (⟨Finsupp.single g 1, hmem g⟩ : W)) :=
    LinearIndependent.of_comp W.subtype (Finsupp.linearIndependent_single_one _ _)
  have := hW
  have := hli.finite_of_isNoetherian
  exact not_finite (Multiplicative ℤ)

end Representation.CartanInvolutionSanity

namespace AlgebraicGeometry.AffineGroupScheme.CartanInvolutionSanity

/-- Inversion `t ↦ t⁻¹` of `𝔾_m`. -/
def gmInv : multiplicativeGroup ℝ ⟶ multiplicativeGroup ℝ where
  app R := GrpCat.ofHom (invMonoidHom : (R : Type)ˣ →* (R : Type)ˣ)
  naturality _ _ φ := by
    ext u
    exact (map_inv (Units.map φ.hom.toRingHom.toMonoidHom) u).symm

/-- The trivial endomorphism `t ↦ 1` of `𝔾_m`. -/
def gmTriv : multiplicativeGroup ℝ ⟶ multiplicativeGroup ℝ where
  app _ := GrpCat.ofHom 1
  naturality _ _ φ := by
    ext u
    exact (map_one (Units.map φ.hom.toRingHom.toMonoidHom)).symm

/-- The coordinate `t` of `𝔾_m`, a regular function. -/
def gmCoord : (multiplicativeGroup ℝ ⋙ forget GrpCat) ⟶ forget (CommAlgCat.{0} ℝ) where
  app R := TypeCat.ofHom fun u => Units.val (α := (R : Type)) u
  naturality _ _ _ := rfl

/-- A unit of `ℂ` as a `ℂ`-point of `𝔾_m`. -/
def ofUnits (u : ℂˣ) : valueGroup (multiplicativeGroup ℝ) ℂ := u

/-- The complex number underlying a `ℂ`-point of `𝔾_m`. -/
def pointVal (g : valueGroup (multiplicativeGroup ℝ) ℂ) : ℂ := Units.val (α := ℂ) g

/-- `pointVal` is injective. -/
theorem pointVal_injective : Function.Injective pointVal := fun _ _ h => Units.ext h

/-- The unit `z ↦ z` of `C(U(1), ℂ)`. -/
def circleUnit : (C(Circle, ℂ))ˣ where
  val := ⟨fun z => (z : ℂ), continuous_subtype_val⟩
  inv := ⟨fun z => (z : ℂ)⁻¹, continuous_subtype_val.inv₀ fun z => Circle.coe_ne_zero z⟩
  val_inv := by ext z; exact mul_inv_cancel₀ (Circle.coe_ne_zero z)
  inv_val := by ext z; exact inv_mul_cancel₀ (Circle.coe_ne_zero z)

/-- Membership in `𝔾_m^(θ)(ℝ)`. -/
theorem mem_twistedRealPoints_gm (θ : multiplicativeGroup ℝ ⟶ multiplicativeGroup ℝ)
    (g : valueGroup (multiplicativeGroup ℝ) ℂ) :
    g ∈ twistedRealPoints (multiplicativeGroup ℝ) θ ↔
      starRingEnd ℂ (pointVal g) = pointVal ((θ.app (CommAlgCat.of ℝ ℂ)).hom g) :=
  Units.ext_iff

/-- A regular function of `𝔾_m` is continuous on `U(1)`. -/
theorem coord_circle (η : (multiplicativeGroup ℝ ⋙ forget GrpCat) ⟶ forget (CommAlgCat.{0} ℝ))
    (z : Circle) : η.app (CommAlgCat.of ℝ ℂ) (ofUnits (Circle.toUnits z)) =
      (η.app (CommAlgCat.of ℝ C(Circle, ℂ)) circleUnit : C(Circle, ℂ)) z :=
  ConcreteCategory.congr_hom (η.naturality (CommAlgCat.ofHom (ContinuousMap.evalAlgHom ℝ ℂ z)))
    circleUnit

/-- For `θ(t) = t⁻¹` on `𝔾_m`, `G^(θ)(ℝ) = {t ∈ ℂˣ | t̄ = t⁻¹}` is the circle group `U(1)`.
Catalogue: nt-def-cartan-involution. -/
theorem twistedRealPoints_gmInv :
    (twistedRealPoints (multiplicativeGroup ℝ) gmInv : Set (valueGroup (multiplicativeGroup ℝ) ℂ)) =
      Set.range fun z : Circle => ofUnits (Circle.toUnits z) := by
  ext g
  rw [SetLike.mem_coe, mem_twistedRealPoints_gm]
  have hinv : pointVal ((gmInv.app (CommAlgCat.of ℝ ℂ)).hom g) = (pointVal g)⁻¹ :=
    Units.val_inv_eq_inv_val (show ℂˣ from g)
  rw [hinv]
  constructor
  · intro hu
    have hu' : pointVal g * starRingEnd ℂ (pointVal g) = 1 := by
      rw [hu]
      exact mul_inv_cancel₀ (show ℂˣ from g).ne_zero
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at hu'
    have hn : ‖pointVal g‖ = 1 :=
      (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by exact_mod_cast hu')
    refine ⟨⟨pointVal g, mem_sphere_zero_iff_norm.2 hn⟩, pointVal_injective rfl⟩
  · rintro ⟨z, rfl⟩
    exact ((Circle.coe_inv_eq_conj z).symm.trans (Circle.coe_inv z))

/-- Analogue with the torus `𝔾_m` in place of `SL₂`: `t ↦ t⁻¹` is a Cartan involution of
`𝔾_m`, with compact `G^(θ)(ℝ) = U(1)`.
Catalogue: nt-def-cartan-involution. -/
theorem isCartanInvolution_gmInv : IsCartanInvolution (multiplicativeGroup ℝ) gmInv := by
  refine ⟨?_, ?_⟩
  · ext R u
    simp only [gmInv, NatTrans.comp_app, NatTrans.id_app]
    rfl
  have hset : complexCoordinates (multiplicativeGroup ℝ) ''
      (twistedRealPoints (multiplicativeGroup ℝ) gmInv : Set (valueGroup (multiplicativeGroup ℝ) ℂ)) =
        Set.range (complexCoordinates (multiplicativeGroup ℝ) ∘
          fun z : Circle => ofUnits (Circle.toUnits z)) := by
    rw [Set.range_comp]
    exact congrArg _ twistedRealPoints_gmInv
  rw [hset]
  refine isCompact_range (continuous_pi fun η => ?_)
  have hη : (fun z : Circle =>
      complexCoordinates (multiplicativeGroup ℝ) (ofUnits (Circle.toUnits z)) η) =
        ⇑(η.app (CommAlgCat.of ℝ C(Circle, ℂ)) circleUnit : C(Circle, ℂ)) :=
    funext (coord_circle η)
  exact hη ▸ ContinuousMap.continuous _

/-- Non-instance: the identity of `𝔾_m` is not Cartan, as `𝔾_m^(id)(ℝ) = ℝˣ` is not compact.
Catalogue: nt-def-cartan-involution. -/
theorem not_isCartanInvolution_id : ¬ IsCartanInvolution (multiplicativeGroup ℝ) (𝟙 _) := by
  rintro ⟨-, hK⟩
  obtain ⟨C, hC⟩ := (hK.image (continuous_apply gmCoord)).isBounded.exists_norm_le
  obtain ⟨n, hn⟩ := exists_nat_gt C
  let u := ofUnits (Units.mk0 (((n : ℝ) + 1 : ℝ) : ℂ) (Complex.ofReal_ne_zero.2 (by positivity)))
  have hmem : u ∈ twistedRealPoints (multiplicativeGroup ℝ) (𝟙 _) :=
    (mem_twistedRealPoints_gm _ u).2 (Complex.conj_ofReal _)
  have h := hC (complexCoordinates (multiplicativeGroup ℝ) u gmCoord) ⟨_, ⟨u, hmem, rfl⟩, rfl⟩
  have h' : ‖(((n : ℝ) + 1 : ℝ) : ℂ)‖ ≤ C := h
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at h'
  linarith

/-- Non-instance: `t ↦ 1` has compact `G^(θ)(ℝ) = {1}` but is not an involution.
Catalogue: nt-def-cartan-involution. -/
theorem not_isCartanInvolution_gmTriv : ¬ IsCartanInvolution (multiplicativeGroup ℝ) gmTriv := by
  rintro ⟨h, -⟩
  have h2 := congrArg (fun θ : multiplicativeGroup ℝ ⟶ multiplicativeGroup ℝ =>
    Units.val (α := ℝ) ((θ.app (CommAlgCat.of ℝ ℝ)).hom (Units.mk0 (2 : ℝ) two_ne_zero))) h
  have h3 : (1 : ℝ) = 2 := h2
  norm_num at h3

/-- Test (Milne, Ex. 1.17(a), finite case): if `G(ℂ)` is finite, then `G(ℝ)` is compact and the
identity is a Cartan involution.
Catalogue: nt-def-cartan-involution. -/
theorem isCartanInvolution_id_of_finite (G : CommAlgCat.{0} ℝ ⥤ GrpCat.{0})
    [Finite (valueGroup G ℂ)] : IsCartanInvolution G (𝟙 G) :=
  ⟨Category.id_comp _, ((Set.toFinite _).image _).isCompact⟩

/-- `SL₂` over `ℝ` as a group functor. -/
def sl2 : CommAlgCat.{0} ℝ ⥤ GrpCat.{0} where
  obj R := GrpCat.of (Matrix.SpecialLinearGroup (Fin 2) R)
  map f := GrpCat.ofHom (Matrix.SpecialLinearGroup.map f.hom.toRingHom)
  map_id _ := by ext g i j; rfl
  map_comp _ _ := by ext g i j; rfl

/-- `J = (0 1; -1 0) ∈ SL₂(R)`. -/
def antidiag (R : Type) [CommRing R] : Matrix.SpecialLinearGroup (Fin 2) R :=
  ⟨!![0, 1; -1, 0], by simp [Matrix.det_fin_two]⟩

/-- The matrix of `J`. -/
theorem coe_antidiag (R : Type) [CommRing R] :
    ((antidiag R : Matrix.SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
      !![0, 1; -1, 0] := rfl

/-- Ring maps send `J` to `J`. -/
theorem map_antidiag {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    Matrix.SpecialLinearGroup.map f (antidiag R) = antidiag S := by
  ext i j
  rw [Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply]
  fin_cases i <;> fin_cases j <;> simp [antidiag]

/-- `θ = ad(0 1; -1 0)` on `SL₂`, i.e. `g ↦ (gᵀ)⁻¹`. -/
def sl2Theta : sl2 ⟶ sl2 where
  app R := GrpCat.ofHom (MulAut.conj (antidiag R) :
    Matrix.SpecialLinearGroup (Fin 2) R →* Matrix.SpecialLinearGroup (Fin 2) R)
  naturality R S f := by
    ext g : 2
    change antidiag S * Matrix.SpecialLinearGroup.map f.hom.toRingHom
        (show Matrix.SpecialLinearGroup (Fin 2) R from g) * (antidiag S)⁻¹ =
      Matrix.SpecialLinearGroup.map f.hom.toRingHom
        (antidiag R * (show Matrix.SpecialLinearGroup (Fin 2) R from g) * (antidiag R)⁻¹)
    rw [map_mul, map_mul, map_inv, map_antidiag]

/-- `θ(a b; c d) = (d -c; -b a)`. -/
theorem coe_antidiag_conj {R : Type} [CommRing R] (g : Matrix.SpecialLinearGroup (Fin 2) R) :
    ((antidiag R * g * (antidiag R)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) R) :
      Matrix (Fin 2) (Fin 2) R) = !![g 1 1, -g 1 0; -g 0 1, g 0 0] := by
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, coe_antidiag]
  rw [Matrix.eta_fin_two (g : Matrix (Fin 2) (Fin 2) R)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two_of]

/-- `θ² = 1` on matrices. -/
theorem antidiag_conj_conj {R : Type} [CommRing R] (g : Matrix.SpecialLinearGroup (Fin 2) R) :
    antidiag R * (antidiag R * g * (antidiag R)⁻¹) * (antidiag R)⁻¹ = g := by
  ext i j
  rw [coe_antidiag_conj, coe_antidiag_conj]
  fin_cases i <;> fin_cases j <;> simp

/-- `θ ≫ θ = 1`. -/
theorem sl2Theta_comp : sl2Theta ≫ sl2Theta = 𝟙 sl2 :=
  NatTrans.ext (funext fun R => GrpCat.ext fun g =>
    antidiag_conj_conj (R := R) (show Matrix.SpecialLinearGroup (Fin 2) R from g))

/-- The parameter set `{(a, b) ∈ ℂ² | |a|² + |b|² = 1}` of `SU₂`. -/
def su2Param : Set (ℂ × ℂ) := {p | Complex.normSq p.1 + Complex.normSq p.2 = 1}

/-- The parameter set of `SU₂` is compact. -/
theorem isCompact_su2Param : IsCompact su2Param := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_eq (by fun_prop) continuous_const) ((Metric.isBounded_closedBall (x := 0)
      (r := 1)).subset fun p hp => ?_)
  have h1 : Complex.normSq p.1 ≤ 1 := by
    have := Complex.normSq_nonneg p.2; rw [su2Param, Set.mem_ofPred_eq] at hp; linarith
  have h2 : Complex.normSq p.2 ≤ 1 := by
    have := Complex.normSq_nonneg p.1; rw [su2Param, Set.mem_ofPred_eq] at hp; linarith
  rw [Complex.normSq_eq_norm_sq] at h1 h2
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
  constructor <;> nlinarith [norm_nonneg p.1, norm_nonneg p.2]

/-- `det (a b; -b̄ ā) = |a|² + |b|²`. -/
theorem det_su2 (a b : ℂ) (h : Complex.normSq a + Complex.normSq b = 1) :
    (!![a, b; -conj b, conj a] : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
  rw [Matrix.det_fin_two_of, mul_neg, sub_neg_eq_add, Complex.mul_conj, Complex.mul_conj,
    ← Complex.ofReal_add, h, Complex.ofReal_one]

/-- The point `(a b; -b̄ ā)` of `SL₂(ℂ)`. -/
def su2Point (p : su2Param) : valueGroup sl2 ℂ :=
  (⟨!![p.1.1, p.1.2; -conj p.1.2, conj p.1.1], det_su2 _ _ p.2⟩ :
    Matrix.SpecialLinearGroup (Fin 2) ℂ)

/-- The matrix underlying a `ℂ`-point of `SL₂`. -/
def toSL (g : valueGroup sl2 ℂ) : Matrix.SpecialLinearGroup (Fin 2) ℂ := g

/-- Membership in `SL₂^(θ)(ℝ)`. -/
theorem mem_twistedRealPoints_sl2 (g : valueGroup sl2 ℂ) :
    g ∈ twistedRealPoints sl2 sl2Theta ↔
      ∀ i j, conj (toSL g i j) = ((antidiag ℂ * toSL g * (antidiag ℂ)⁻¹ :
        Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) i j := by
  change Matrix.SpecialLinearGroup.map Complex.conjAe.toRingHom (toSL g) =
    antidiag ℂ * toSL g * (antidiag ℂ)⁻¹ ↔ _
  rw [Matrix.SpecialLinearGroup.ext_iff]
  simp only [Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, Matrix.map_apply]
  rfl

/-- For `θ = ad(0 1; -1 0)` on `SL₂`, `G^(θ)(ℝ) = {(a b; -b̄ ā) | |a|² + |b|² = 1} = SU₂`.
Catalogue: nt-def-cartan-involution. -/
theorem twistedRealPoints_sl2Theta :
    (twistedRealPoints sl2 sl2Theta : Set (valueGroup sl2 ℂ)) = Set.range su2Point := by
  ext g
  rw [SetLike.mem_coe, mem_twistedRealPoints_sl2]
  rw [coe_antidiag_conj]
  set m := toSL g with hm
  constructor
  · intro h
    have h00 := h 0 0
    have h01 := h 0 1
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one] at h00 h01
    have hdet := m.2
    rw [Matrix.det_fin_two] at hdet
    have hp : Complex.normSq (m 0 0) + Complex.normSq (m 0 1) = 1 := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_add, ← Complex.mul_conj, ← Complex.mul_conj, Complex.ofReal_one]
      rw [h00, h01]
      linear_combination hdet
    refine ⟨⟨(m 0 0, m 0 1), hp⟩, ?_⟩
    change toSL (su2Point _) = m
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    have h01' : m 1 0 = -conj (m 0 1) := by rw [h01]; simp
    fin_cases i <;> fin_cases j <;> simp [su2Point, toSL, h00, h01']
  · rintro ⟨p, rfl⟩ i j
    fin_cases i <;> fin_cases j <;> simp [su2Point, toSL, m]

/-- The universal point of `SU₂` over `C(SU₂, ℂ)`. -/
def su2Universal : valueGroup sl2 C(su2Param, ℂ) :=
  (⟨!![⟨fun p => p.1.1, by fun_prop⟩, ⟨fun p => p.1.2, by fun_prop⟩;
      ⟨fun p => -conj p.1.2, by fun_prop⟩, ⟨fun p => conj p.1.1, by fun_prop⟩], by
    rw [Matrix.det_fin_two_of]
    ext p
    simpa using det_su2 p.1.1 p.1.2 p.2⟩ : Matrix.SpecialLinearGroup (Fin 2) C(su2Param, ℂ))

/-- Evaluating the universal point at `p` gives `su2Point p`. -/
theorem sl2_map_su2Universal (p : su2Param) :
    (sl2.map (CommAlgCat.ofHom (ContinuousMap.evalAlgHom ℝ ℂ p))).hom su2Universal =
      su2Point p := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

/-- A regular function of `SL₂` is continuous on `SU₂`. -/
theorem coord_su2 (η : (sl2 ⋙ forget GrpCat) ⟶ forget (CommAlgCat.{0} ℝ)) (p : su2Param) :
    η.app (CommAlgCat.of ℝ ℂ) (su2Point p) =
      (η.app (CommAlgCat.of ℝ C(su2Param, ℂ)) su2Universal : C(su2Param, ℂ)) p := by
  rw [← sl2_map_su2Universal]
  exact ConcreteCategory.congr_hom
    (η.naturality (CommAlgCat.ofHom (ContinuousMap.evalAlgHom ℝ ℂ p))) su2Universal

/-- Test (Milne, Ex. 1.15): `θ = ad(0 1; -1 0)`, `g ↦ (gᵀ)⁻¹`, is a Cartan involution of `SL₂`,
with compact `G^(θ)(ℝ) = SU₂`.
Catalogue: nt-def-cartan-involution. -/
theorem isCartanInvolution_sl2Theta : IsCartanInvolution sl2 sl2Theta := by
  refine ⟨sl2Theta_comp, ?_⟩
  rw [twistedRealPoints_sl2Theta, ← Set.range_comp]
  have : CompactSpace su2Param := isCompact_iff_compactSpace.1 isCompact_su2Param
  refine isCompact_range (continuous_pi fun η => ?_)
  have hη : (fun p : su2Param => complexCoordinates sl2 (su2Point p) η) =
      ⇑(η.app (CommAlgCat.of ℝ C(su2Param, ℂ)) su2Universal : C(su2Param, ℂ)) :=
    funext (coord_su2 η)
  exact hη ▸ ContinuousMap.continuous _

end AlgebraicGeometry.AffineGroupScheme.CartanInvolutionSanity
