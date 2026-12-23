/-
The holomorphic structure of a square root of the canonical bundle.
-/
import Canon.FurtherTheory.LagrangianFloer.SpinLagrangian
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.LinearAlgebra.Determinant

/-!
# The holomorphic structure of a square root of the canonical bundle

A holomorphic structure on a topological complex line bundle over a complex manifold is given by its
holomorphic frames: a maximal set of nowhere vanishing continuous local sections that cover the
manifold and differ by holomorphic functions.  A square root of the canonical bundle has exactly one
holomorphic structure for which the squares of the holomorphic frames are holomorphic forms.  Its
frames are all frames with a holomorphic square.

## Main definitions

* `Checks.CanonicalRoot.IsHolomorphicOn`: the holomorphic forms of top degree.
* `Checks.CanonicalRoot.IsHolomorphicStructure`: the holomorphic structures of a line bundle.

## Main results

* `Checks.CanonicalRoot.existsUnique_isHolomorphicStructure`: there is exactly one such structure.
-/

open Bundle Topology Set
open FurtherTheory.LagrangianFloer
open scoped Manifold ContDiff

noncomputable section

namespace Checks.CanonicalRoot

variable {n : ℕ} {L : Type} [TopologicalSpace L] [ChartedSpace (Coord n) L]

/-- A continuous function is holomorphic where its square is and where it does not vanish. -/
theorem contMDiffAt_of_sq {h : L → ℂ} {x : L} (hc : ContinuousAt h x) (h0 : h x ≠ 0)
    (hs : ContMDiffAt 𝓘(ℂ, Coord n) 𝓘(ℂ, ℂ) ω (fun y => h y ^ 2) x) :
    ContMDiffAt 𝓘(ℂ, Coord n) 𝓘(ℂ, ℂ) ω h x := by
  have hg : ContDiffAt ℂ ω (fun z : ℂ => h x * (z / h x ^ 2) ^ (2⁻¹ : ℂ)) (h x ^ 2) := by
    refine AnalyticAt.contDiffAt (analyticAt_const.mul (AnalyticAt.cpow ?_ analyticAt_const ?_))
    · exact analyticAt_id.div analyticAt_const (pow_ne_zero 2 h0)
    · rw [div_self (pow_ne_zero 2 h0)]
      exact Complex.one_mem_slitPlane
  refine (hg.contMDiffAt.comp (f := fun y => h y ^ 2) x hs).congr_of_eventuallyEq ?_
  have hre : ∀ᶠ y in 𝓝 x, 0 < (h y / h x).re := by
    refine (Complex.continuous_re.continuousAt.comp (hc.div_const (h x))).eventually_const_lt ?_
    simp [div_self h0]
  filter_upwards [hre] with y hy
  rw [Function.comp_apply, ← div_pow, Complex.sq_cpow_two_inv hy, mul_div_cancel₀ _ h0]

variable [IsManifold 𝓘(ℂ, Coord n) ω L]

section Forms

/-- The value of a form of degree `n` on the coordinate vector fields of the chart at `x₀`. -/
def coefficient (x₀ : L) (τ : ∀ x : L, TangentSpace 𝓘(ℂ, Coord n) x [⋀^Fin n]→L[ℂ] ℂ) (x : L) : ℂ :=
  τ x fun i => tangentCoordChange 𝓘(ℂ, Coord n) x₀ x x (Pi.single i 1)

/-- A form of degree `n` on a complex manifold of dimension `n` is holomorphic on a set: its
coefficients in all charts are. -/
def IsHolomorphicOn (τ : ∀ x : L, TangentSpace 𝓘(ℂ, Coord n) x [⋀^Fin n]→L[ℂ] ℂ) (U : Set L) :
    Prop :=
  ∀ x₀, ContMDiffOn 𝓘(ℂ, Coord n) 𝓘(ℂ, ℂ) ω (coefficient x₀ τ) ((chartAt (Coord n) x₀).source ∩ U)

/-- The determinant of the change of coordinates from the chart at `x₁` to the chart at `x₀`. -/
def jacobian (x₀ x₁ x : L) : ℂ :=
  (Matrix.of fun i j => tangentCoordChange 𝓘(ℂ, Coord n) x₁ x₀ x (Pi.single j 1) i).det

/-- The determinant is holomorphic. -/
theorem contMDiffOn_jacobian (x₀ x₁ : L) :
    ContMDiffOn 𝓘(ℂ, Coord n) 𝓘(ℂ, ℂ) ω (jacobian (n := n) x₀ x₁)
      ((chartAt (Coord n) x₁).source ∩ (chartAt (Coord n) x₀).source) := by
  have h₁ : IsManifold 𝓘(ℂ, Coord n) (ω + 1) L := inferInstanceAs (IsManifold 𝓘(ℂ, Coord n) ω L)
  have h₂ := tangentBundleCore.isContMDiff (I := 𝓘(ℂ, Coord n)) (M := L) (n := ω)
  have h₃ := (tangentBundleCore 𝓘(ℂ, Coord n) L).contMDiffOn_coordChange (n := ω) 𝓘(ℂ, Coord n)
    (achart _ x₁) (achart _ x₀)
  have h₄ : ContDiff ℂ ω fun A : Coord n →L[ℂ] Coord n =>
      (Matrix.of fun i j => A (Pi.single j 1) i).det := by
    simp only [Matrix.det_apply', Matrix.of_apply]
    refine ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => ?_)
    exact contDiff_pi.mp (contDiff_id.clm_apply contDiff_const) _
  exact h₄.contMDiff.comp_contMDiffOn h₃

/-- A form of degree `n` on vectors changed by two linear maps. -/
theorem map_comp_single (μ : Coord n [⋀^Fin n]→L[ℂ] ℂ) (A B : Coord n →L[ℂ] Coord n) :
    μ (fun i => B (A (Pi.single i 1))) =
      (Matrix.of fun i j => A (Pi.single j 1) i).det * μ fun i => B (Pi.single i 1) := by
  have h := congrArg (fun ν : Coord n [⋀^Fin n]→ₗ[ℂ] ℂ => ν fun i => A (Pi.single i 1))
    ((μ.toAlternatingMap.compLinearMap (B : Coord n →ₗ[ℂ] Coord n)).eq_smul_basis_det
      (Pi.basisFun ℂ (Fin n)))
  have h' : (Pi.basisFun ℂ (Fin n)).toMatrix (fun i => A (Pi.single i 1)) =
      Matrix.of fun i j => A (Pi.single j 1) i := Matrix.ext fun i j => by
    simp [Module.Basis.toMatrix_apply]
  simp only [AlternatingMap.smul_apply, Module.Basis.det_apply, h'] at h
  rw [mul_comm]
  simpa [Function.comp_def] using h

/-- The coefficients in two charts differ by the determinant. -/
theorem coefficient_eq_jacobian_mul (τ : ∀ x : L, TangentSpace 𝓘(ℂ, Coord n) x [⋀^Fin n]→L[ℂ] ℂ)
    {x₀ x₁ x : L} (h₀ : x ∈ (chartAt (Coord n) x₀).source)
    (h₁ : x ∈ (chartAt (Coord n) x₁).source) :
    coefficient x₁ τ x = jacobian (n := n) x₀ x₁ x * coefficient x₀ τ x := by
  have h : ∀ v, tangentCoordChange 𝓘(ℂ, Coord n) x₁ x x v = tangentCoordChange 𝓘(ℂ, Coord n) x₀ x x
      (tangentCoordChange 𝓘(ℂ, Coord n) x₁ x₀ x v) :=
    fun v => (tangentCoordChange_comp ⟨⟨by simpa using h₁, by simpa using h₀⟩, by simp⟩).symm
  simp only [coefficient, h]
  exact map_comp_single (τ x) _ _

/-- A form that is not zero at a point has a non-zero coefficient there. -/
theorem coefficient_ne_zero {τ : ∀ x : L, TangentSpace 𝓘(ℂ, Coord n) x [⋀^Fin n]→L[ℂ] ℂ}
    {x₀ x : L} (h₀ : x ∈ (chartAt (Coord n) x₀).source) (h : τ x ≠ 0) :
    coefficient x₀ τ x ≠ 0 := by
  intro hc
  have h₁ : coefficient x τ x = 0 := by
    rw [coefficient_eq_jacobian_mul τ h₀ (mem_chart_source _ x), hc, mul_zero]
  refine h (ContinuousAlternatingMap.toAlternatingMap_injective ?_)
  refine ((τ x).toAlternatingMap.map_basis_eq_zero_iff (Pi.basisFun ℂ (Fin n))).mp ?_
  rw [← h₁, coefficient]
  refine congrArg (τ x) (funext fun i => ?_)
  rw [tangentCoordChange_self (by simp)]
  simp

end Forms

section Frames

variable {V : L → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace ℂ V)] [FiberBundle ℂ V]
  [VectorBundle ℂ ℂ V]

/-- A **frame** of a complex line bundle: an open set with a continuous section that vanishes
nowhere on it.  Only the values on the set matter. -/
def IsFrame (f : Set L × ∀ x, V x) : Prop :=
  IsOpen f.1 ∧ ContinuousOn (fun x => TotalSpace.mk' ℂ x (f.2 x)) f.1 ∧ ∀ x ∈ f.1, f.2 x ≠ 0

/-- Two frames differ by a holomorphic function. -/
def HasHolomorphicRatio (f g : Set L × ∀ x, V x) : Prop :=
  ∃ h : L → ℂ, ContMDiffOn 𝓘(ℂ, Coord n) 𝓘(ℂ, ℂ) ω h (f.1 ∩ g.1) ∧
    ∀ x ∈ f.1 ∩ g.1, g.2 x = h x • f.2 x

/-- A **holomorphic structure** on a topological complex line bundle, given by its holomorphic
frames: they cover the manifold, and a frame belongs to them if and only if it differs from each of
them by a holomorphic function. -/
def IsHolomorphicStructure (A : Set (Set L × ∀ x, V x)) : Prop :=
  (∀ x, ∃ f ∈ A, x ∈ f.1) ∧
    ∀ f, f ∈ A ↔ IsFrame f ∧ ∀ g ∈ A, HasHolomorphicRatio (n := n) f g

omit [IsManifold 𝓘(ℂ, Coord n) ω L] [ChartedSpace (Coord n) L] in
/-- Two frames differ by a continuous function. -/
theorem IsFrame.exists_ratio {f g : Set L × ∀ x, V x} (hf : IsFrame f) (hg : IsFrame g) :
    ∃ h : L → ℂ, ContinuousOn h (f.1 ∩ g.1) ∧ ∀ x ∈ f.1 ∩ g.1, g.2 x = h x • f.2 x := by
  have key (x : L) (hx : x ∈ f.1 ∩ g.1) : ∃ c : ℂ, g.2 x = c • f.2 x := by
    let e := (trivializationAt ℂ V x).continuousLinearEquivAt ℂ x
      (mem_baseSet_trivializationAt ℂ V x)
    have h0 : e (f.2 x) ≠ 0 := (map_ne_zero_iff e e.injective).mpr (hf.2.2 x hx.1)
    exact ⟨e (g.2 x) / e (f.2 x), e.injective (by
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h0])⟩
  choose! h hh using key
  refine ⟨h, fun x hx => ContinuousAt.continuousWithinAt ?_, hh⟩
  have hU := (hf.1.inter hg.1).mem_nhds hx
  let e := trivializationAt ℂ V x
  have hcf := ((FiberBundle.continuousAt_totalSpace _ _).mp
    (hf.2.1.continuousAt (hf.1.mem_nhds hx.1))).2
  have hcg := ((FiberBundle.continuousAt_totalSpace _ _).mp
    (hg.2.1.continuousAt (hg.1.mem_nhds hx.2))).2
  have hne : ∀ y ∈ e.baseSet ∩ (f.1 ∩ g.1), (e ⟨y, f.2 y⟩).2 ≠ 0 := fun y hy => by
    have := (map_ne_zero_iff (e.continuousLinearEquivAt ℂ y hy.1)
      (e.continuousLinearEquivAt ℂ y hy.1).injective).mpr (hf.2.2 y hy.2.1)
    simpa using this
  refine (hcg.div hcf (hne x ⟨mem_baseSet_trivializationAt ℂ V x, hx⟩)).congr ?_
  filter_upwards [hU, e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt ℂ V x)] with y hy hye
  have h₁ := congrArg (e.continuousLinearEquivAt ℂ y hye) (hh y hy)
  rw [map_smul] at h₁
  simp only [Trivialization.continuousLinearEquivAt_apply, smul_eq_mul] at h₁
  exact (div_eq_iff (hne y ⟨hye, hy⟩)).mpr h₁

end Frames

section Root

variable (S : CanonicalRoot n L)

/-- The squares of the values of a section of the square root. -/
def squareForm (s : ∀ x, S.fibre x) (x : L) : TangentSpace 𝓘(ℂ, Coord n) x [⋀^Fin n]→L[ℂ] ℂ :=
  S.square x (s x)

variable {S}

/-- The coefficient of the square of a multiple. -/
theorem coefficient_squareForm_smul {s t : ∀ x, S.fibre x} {x : L} {c : ℂ} (h : t x = c • s x)
    (x₀ : L) : coefficient x₀ (squareForm S t) x = c ^ 2 * coefficient x₀ (squareForm S s) x := by
  simp only [coefficient, squareForm, h, S.square_smul]
  rfl

/-- The coefficient of the square of a continuous section is continuous. -/
theorem continuousOn_coefficient {s : ∀ x, S.fibre x} {U : Set L}
    (hs : ContinuousOn (fun x => TotalSpace.mk' ℂ x (s x)) U) (x₀ : L) :
    ContinuousOn (coefficient x₀ (squareForm S s)) ((chartAt (Coord n) x₀).source ∩ U) := by
  have hv (i : Fin n) : ContinuousOn (fun x => (⟨x, tangentCoordChange 𝓘(ℂ, Coord n) x₀ x x
      (Pi.single i 1)⟩ : TangentBundle 𝓘(ℂ, Coord n) L)) (chartAt (Coord n) x₀).source := by
    let e := (tangentBundleCore 𝓘(ℂ, Coord n) L).localTriv (achart _ x₀)
    refine (e.continuousOn_symm.comp (continuousOn_id.prodMk
      (continuousOn_const (c := Pi.single i 1))) fun x hx => ⟨hx, mem_univ _⟩).congr fun x hx => ?_
    exact congrArg (TotalSpace.mk' (Coord n) x)
      ((tangentBundleCore _ L).localTriv_symm_apply (achart _ x₀) hx _).symm
  rw [continuousOn_iff_continuous_domRestrict]
  refine S.continuous_square.comp (f := fun x : ↥((chartAt (Coord n) x₀).source ∩ U) =>
    ⟨(TotalSpace.mk' ℂ x.1 (s x), fun i => ⟨x.1, tangentCoordChange 𝓘(ℂ, Coord n) x₀ x x
      (Pi.single i 1)⟩), fun _ => rfl⟩) (Continuous.subtype_mk (Continuous.prodMk ?_
        (continuous_pi fun i => ?_)) _)
  · exact (hs.mono inter_subset_right).domRestrict
  · exact ((hv i).mono inter_subset_left).domRestrict

/-- Near every point there is a frame with a holomorphic square: one whose square has the
coefficient one in the chart at the point. -/
theorem exists_isFrame_isHolomorphicOn (S : CanonicalRoot n L) (x₀ : L) :
    ∃ f : Set L × ∀ x, S.fibre x, x₀ ∈ f.1 ∧ IsFrame f ∧
      IsHolomorphicOn (squareForm S f.2) f.1 := by
  let e := trivializationAt ℂ S.fibre x₀
  have hsymm : ∀ y ∈ e.baseSet, ∀ z : ℂ, z ≠ 0 → e.symm y z ≠ 0 := fun y hy z hz h => hz (by
    have h₁ := congrArg (e.continuousLinearEquivAt ℂ y hy) h
    rw [map_zero] at h₁
    simpa [hy] using h₁)
  have hlin : ∀ y ∈ e.baseSet, ∀ z : ℂ, e.symm y z = z • e.symm y 1 := fun y hy z => by
    rw [← e.symmL_apply (R := ℂ) hy, ← e.symmL_apply (R := ℂ) hy, ← map_smul, smul_eq_mul, mul_one]
  have hx₀ : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt ℂ S.fibre x₀
  let W := (chartAt (Coord n) x₀).source ∩ e.baseSet
  have hW : IsOpen W := (chartAt (Coord n) x₀).open_source.inter e.open_baseSet
  have hxW : x₀ ∈ W := ⟨mem_chart_source _ x₀, hx₀⟩
  let u := coefficient x₀ (squareForm S fun y => e.symm y 1)
  have hu : ContinuousOn u W := continuousOn_coefficient
    (e.continuousOn_symm.comp (continuousOn_id.prodMk (continuousOn_const (c := (1 : ℂ))))
      fun x hx => ⟨hx, mem_univ _⟩) x₀
  have hu0 : ∀ y ∈ W, u y ≠ 0 := fun y hy =>
    coefficient_ne_zero hy.1 (S.square_ne_zero y _ (hsymm y hy.2 1 one_ne_zero))
  let W' := W ∩ {y | 0 < (u y / u x₀).re}
  have hW' : IsOpen W' := (Complex.continuous_re.comp_continuousOn
    (hu.div_const (u x₀))).isOpen_inter_preimage hW (isOpen_Ioi (a := (0 : ℝ)))
  let r : L → ℂ := fun y => u x₀ ^ (2⁻¹ : ℂ) * (u y / u x₀) ^ (2⁻¹ : ℂ)
  have hr : ContinuousOn r W' := continuousOn_const.mul fun y hy =>
    (((hu y hy.1).mono inter_subset_left).div_const (u x₀)).cpow continuousWithinAt_const
      (Or.inl hy.2)
  have hr2 : ∀ y, r y ^ 2 = u y := fun y => by
    have h (z : ℂ) : (z ^ (2⁻¹ : ℂ)) ^ 2 = z := by
      exact_mod_cast Complex.cpow_nat_inv_pow z two_ne_zero
    rw [mul_pow, h, h, mul_div_cancel₀ _ (hu0 x₀ hxW)]
  have hr0 : ∀ y ∈ W', r y ≠ 0 := fun y hy h => hu0 y hy.1 (by rw [← hr2, h, zero_pow two_ne_zero])
  refine ⟨(W', fun y => e.symm y (r y)⁻¹), ⟨hxW, by simp [div_self (hu0 x₀ hxW)]⟩,
    ⟨hW', e.continuousOn_symm.comp (continuousOn_id.prodMk (hr.inv₀ hr0))
      fun x hx => ⟨hx.1.2, mem_univ _⟩, fun y hy => hsymm y hy.1.2 _ (inv_ne_zero (hr0 y hy))⟩,
    fun x₁ => ?_⟩
  refine ((contMDiffOn_jacobian x₀ x₁).mono fun y hy => ⟨hy.1, hy.2.1.1⟩).congr fun y hy => ?_
  rw [coefficient_eq_jacobian_mul _ hy.2.1.1 hy.1,
    coefficient_squareForm_smul (s := fun y => e.symm y 1) (hlin y hy.2.1.2 (r y)⁻¹), inv_pow, hr2]
  exact (congrArg (jacobian x₀ x₁ y * ·) (inv_mul_cancel₀ (hu0 y hy.2.1))).trans (mul_one _)

/-- Frames with holomorphic squares differ by holomorphic functions. -/
theorem hasHolomorphicRatio_of_squareForm {f g : Set L × ∀ x, S.fibre x} (hf : IsFrame f)
    (hg : IsFrame g) (hf' : IsHolomorphicOn (squareForm S f.2) f.1)
    (hg' : IsHolomorphicOn (squareForm S g.2) g.1) : HasHolomorphicRatio (n := n) f g := by
  obtain ⟨h, hc, hh⟩ := hf.exists_ratio hg
  refine ⟨h, fun x hx => ContMDiffAt.contMDiffWithinAt ?_, hh⟩
  have hU := (hf.1.inter hg.1).mem_nhds hx
  have hs := (chartAt (Coord n) x).open_source.mem_nhds (mem_chart_source _ x)
  have h0 : h x ≠ 0 := fun h0 => hg.2.2 x hx.2 (by rw [hh x hx, h0, zero_smul])
  refine contMDiffAt_of_sq (hc.continuousAt hU) h0 ?_
  have h₁ := (hf' x).contMDiffAt (Filter.inter_mem hs (hf.1.mem_nhds hx.1))
  have h₂ := (hg' x).contMDiffAt (Filter.inter_mem hs (hg.1.mem_nhds hx.2))
  have hne : ∀ y ∈ (chartAt (Coord n) x).source ∩ f.1, coefficient x (squareForm S f.2) y ≠ 0 :=
    fun y hy => coefficient_ne_zero hy.1 (S.square_ne_zero y _ (hf.2.2 y hy.2))
  refine (h₂.div₀ h₁ (hne x ⟨mem_chart_source _ x, hx.1⟩)).congr_of_eventuallyEq ?_
  filter_upwards [hU, hs] with y hy hys
  rw [Pi.div_apply, coefficient_squareForm_smul (hh y hy) x,
    mul_div_cancel_right₀ _ (hne y ⟨hys, hy.1⟩)]

/-- A frame that differs by holomorphic functions from frames with holomorphic squares has a
holomorphic square. -/
theorem isHolomorphicOn_of_hasHolomorphicRatio {f : Set L × ∀ x, S.fibre x} (hf : IsFrame f)
    (h : ∀ x ∈ f.1, ∃ g : Set L × ∀ x, S.fibre x, x ∈ g.1 ∧ IsFrame g ∧
      IsHolomorphicOn (squareForm S g.2) g.1 ∧ HasHolomorphicRatio (n := n) f g) :
    IsHolomorphicOn (squareForm S f.2) f.1 := by
  intro x₀ x hx
  obtain ⟨g, hxg, hg, hg', r, hr, hrr⟩ := h x hx.2
  have hU := (hf.1.inter hg.1).mem_nhds ⟨hx.2, hxg⟩
  have hs := (chartAt (Coord n) x₀).open_source.mem_nhds hx.1
  have h0 : ∀ y ∈ f.1 ∩ g.1, r y ≠ 0 := fun y hy h0 => hg.2.2 y hy.2 (by
    rw [hrr y hy, h0, zero_smul])
  have h₁ := (hg' x₀).contMDiffAt (Filter.inter_mem hs (hg.1.mem_nhds hxg))
  refine ContMDiffAt.contMDiffWithinAt ((h₁.div₀ ((hr.contMDiffAt hU).pow 2)
    (pow_ne_zero 2 (h0 x ⟨hx.2, hxg⟩))).congr_of_eventuallyEq ?_)
  filter_upwards [hU] with y hy
  rw [Pi.div_apply, coefficient_squareForm_smul (hrr y hy) x₀]
  exact (mul_div_cancel_left₀ _ (pow_ne_zero 2 (h0 y hy))).symm

/-- **A square root of the canonical bundle has exactly one holomorphic structure** for which the
squares of holomorphic frames are holomorphic forms. -/
theorem existsUnique_isHolomorphicStructure (S : CanonicalRoot n L) :
    ∃! A : Set (Set L × ∀ x, S.fibre x), @IsHolomorphicStructure n L _ _ S.fibre _ _ _ A ∧
      ∀ f ∈ A, IsHolomorphicOn (squareForm S f.2) f.1 := by
  refine ⟨{f | IsFrame f ∧ IsHolomorphicOn (squareForm S f.2) f.1}, ⟨⟨fun x => ?_, fun f => ?_⟩,
    fun f hf => hf.2⟩, fun B hB => ?_⟩
  · obtain ⟨f, hx, hf⟩ := exists_isFrame_isHolomorphicOn S x
    exact ⟨f, hf, hx⟩
  · refine ⟨fun hf => ⟨hf.1, fun g hg => hasHolomorphicRatio_of_squareForm hf.1 hg.1 hf.2 hg.2⟩,
      fun hf => ⟨hf.1, isHolomorphicOn_of_hasHolomorphicRatio hf.1 fun x _ => ?_⟩⟩
    obtain ⟨g, hx, hg⟩ := exists_isFrame_isHolomorphicOn S x
    exact ⟨g, hx, hg.1, hg.2, hf.2 g hg⟩
  · refine Subset.antisymm (fun f hf => ⟨((hB.1.2 f).mp hf).1, hB.2 f hf⟩) fun f hf =>
      (hB.1.2 f).mpr ⟨hf.1, fun g hg => hasHolomorphicRatio_of_squareForm hf.1
        ((hB.1.2 g).mp hg).1 hf.2 (hB.2 g hg)⟩

end Root

end Checks.CanonicalRoot
