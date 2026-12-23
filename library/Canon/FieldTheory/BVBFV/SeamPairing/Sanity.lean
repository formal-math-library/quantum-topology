import Canon.FieldTheory.BVBFV.SeamPairing
import Canon.FieldTheory.BVBFV.GluedState.Sanity
import Canon.FieldTheory.BVBFV.ConfigurationIntegral.Sanity
import Canon.Lemmas.SharedLemmasB.BVBFV.SeamPairing
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.FibreIntegral.Coordinates
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.SeamPairingUnique
import Canon.Lemmas.FieldTheory.BVBFV.IntervalPropagator
import Canon.Lemmas.FurtherNotions.BVBFV.OuterParts
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.Contractible
import Canon.Lemmas.QuantisationTheory.BVBFV.SegmentGluing.PairingValue
import Canon.Lemmas.FieldTheoryResults.BVBFV.Seam.Restriction

/-!
# Tests for the pairing of composite states along a seam

Two segments, polarised on the left, are glued at a point.  The value of the `𝔹`-field at the seam
contracts with that of the `𝔸`-field to `iħ`, in the order `λ ^ 0`, and to nothing else; constants
contract to their product; the pairing of constants is constant and is not zero; that of the states
of the segments is on one `𝔸`- and one `𝔹`-field `-i/ħ` times the product of their end values.

For every seam the contraction is unique, and the states of two pieces have exactly one pairing,
which does not depend on what they are on the composite fields of the seam.
For one component and a seam of positive dimension contraction and pairing are, at every number `ħ`,
those of abelian BF theory.

The residual variables of the glued state are coordinates on the residual fields of both pieces,
which fibre over those of the glued manifold.  For two segments with one class each they have the
degrees `1` and `-2`, `0` and `-1`.  The composite fields are the pairs of such fields on the pieces
that vanish on the seam; on the glued segment `𝔸` lives at one end and `𝔹` at the other.
-/

noncomputable section

namespace BVBFV.SeamPairingSanity

open scoped Manifold ContDiff
open Module Set Manifold IntervalModel PolarisedManifoldSanity BoundaryGluingSanity GluedStateSanity
open IntervalPropagator (mixedGauge subsingleton_left)

set_option maxSynthPendingDepth 3

local instance (s : Set Ends) : DiscreteTopology (interval s).N :=
  inferInstanceAs (DiscreteTopology Ends)

/-- The left end of a segment. -/
abbrev seg : Set Ends := IntervalPropagator.leftEnd

theorem inr_not_mem_seg (z : EuclideanSpace ℝ (Fin 0)) : (Sum.inr z : Ends) ∉ seg :=
  fun ⟨_, h⟩ => Sum.inl_ne_inr h

/-- Two segments polarised on the left, glued at a point. -/
abbrev segGluing : BoundaryGluing (interval seg) (interval seg) (interval (gluedPart seg seg)) :=
  halves seg seg (inr_not_mem_seg 0) ⟨0, rfl⟩

/-- The mixed segment has no residual coordinates. -/
def bases : ResidualBases mixedGauge where
  rank _ := 0
  basisA p := have := (subsingleton_left (p : ℕ)).1; Basis.empty _
  basisB p := have := (subsingleton_left (0 + 1 - (p : ℕ))).2; Basis.empty _
  duality _ i := i.elim0

/-- The variables of a piece, for one component. -/
abbrev Var : Type := (bases.gaugeData.variables Unit).Point

/-- The variables of the glued segment. -/
abbrev Glued : Type := (gluedVariables bases bases segGluing Unit).Point

/-- The constant series. -/
def const (p : LaurentPolynomial ℂ) : StateRing := PowerSeries.C p

/-- The value at the seam of the one-letter `𝔹`-field of degree zero. -/
def valueB : List Var → StateRing
  | [⟨Sum.inr (false, ⟨[_], _⟩, 0), β⟩] =>
      const (hbarMonomial ((β.1 (Sum.inr 0 : Ends) ![] : ℝ) : ℂ) 0)
  | _ => 0

/-- The value at the seam of the one-letter `𝔸`-field of degree zero. -/
def valueA : List Var → StateRing
  | [⟨Sum.inr (true, ⟨[_], _⟩, 0), α⟩] =>
      const (hbarMonomial ((α.1 (Sum.inl 0 : Ends) ![] : ℝ) : ℂ) 0)
  | _ => 0

theorem valueB_of_length {l : List Var} (h : l.length ≠ 1) : valueB l = 0 := by
  unfold valueB; split
  · exact absurd rfl h
  · rfl

theorem valueA_of_length {l : List Var} (h : l.length ≠ 1) : valueA l = 0 := by
  unfold valueA; split
  · exact absurd rfl h
  · rfl

theorem valueB_seam (β : formsOn (interval seg) (range segGluing.seam₁) 0) :
    valueB [seamVariableB segGluing (c₁ := bases) (ι := Unit) (() : Unit) β] =
      const (hbarMonomial ((β.1 (Sum.inr 0 : Ends) ![] : ℝ) : ℂ) 0) := rfl

theorem valueA_seam (α : formsOn (interval seg) (range segGluing.seam₂) 0) :
    valueA [seamVariableA segGluing (c₂ := bases) (ι := Unit) (() : Unit) α] =
      const (hbarMonomial ((α.1 (Sum.inl 0 : Ends) ![] : ℝ) : ℂ) 0) := rfl

theorem coeff_hbarMonomial (c : ℂ) (a e : ℤ) :
    (hbarMonomial c a).coeff e = if e = a then c else 0 := by
  simp [hbarMonomial, ← LaurentPolynomial.single_eq_C_mul_T, Finsupp.single_apply, eq_comm]

theorem coeff_coeff_const (p : LaurentPolynomial ℂ) (K : ℕ) (e : ℤ) :
    (PowerSeries.coeff K (const p)).coeff e = if K = 0 then p.coeff e else 0 := by
  rw [const, PowerSeries.coeff_C]; split_ifs <;> simp

/-! ### Integrals on the seam point -/

local instance : CompactSpace (EuclideanSpace ℝ (Fin 0)) := ⟨(Set.toFinite _).isCompact⟩

/-- The value of a complex kernel on the only configuration. -/
def valueOf {k : ℕ} (κ : SeamKernel segGluing k) : ℂ :=
  (wedgeValue [(⟨κ.1, κ.2.1 fun _ => (0 : EuclideanSpace ℝ (Fin 0))⟩ : HomForm (PowerVector 0 k))]
      (![] : Fin 0 → PowerVector 0 k) : ℂ) +
    Complex.I * (wedgeValue [(⟨κ.1, κ.2.2 fun _ => (0 : EuclideanSpace ℝ (Fin 0))⟩ :
      HomForm (PowerVector 0 k))] (![] : Fin 0 → PowerVector 0 k) : ℂ)

theorem configurationIntegral_of_two_le {k : ℕ} (hk : 2 ≤ k)
    (F : (Fin 0 → (interval (gluedPart seg seg)).M) → (Fin k → segGluing.S) →
      (Fin (0 * (0 + 1) + k * 0) → ConfigurationVector 0 0 k) → ℂ) :
    configurationIntegral (interval (gluedPart seg seg)).orientation
      segGluing.seamOrientation F = 0 := by
  unfold configurationIntegral
  by_cases hF : IsConfigurationIntegrable (interval (gluedPart seg seg)).orientation
      segGluing.seamOrientation F
  swap
  · exact if_neg hF
  rw [if_pos hF]
  refine finsum_eq_zero_of_forall_eq_zero fun ce => ?_
  have h1 : configurationTarget (n := 0) ce.1 ce.2 = ∅ := by
    refine eq_empty_of_forall_notMem fun u hu => ?_
    have := hu.2.2.2 (a₁ := (⟨0, by omega⟩ : Fin k)) (a₂ := ⟨1, by omega⟩)
      (@Subsingleton.elim (EuclideanSpace ℝ (Fin 0)) _ _ _)
    exact absurd (congrArg Fin.val this) (by simp)
  rw [h1]; simp

theorem frameSign_seam (x : segGluing.S) :
    Manifold.frameSign (segGluing.seamOrientation.toFun x)
      (fun a => (Fin.cast finrank_euclideanSpace_fin a : Fin 0).elim0) = 1 :=
  (congrArg _ (funext fun a => (Fin.cast finrank_euclideanSpace_fin a : Fin 0).elim0)).trans
    (frameSign_point x)

theorem configurationIntegral_one
    (F : (Fin 0 → (interval (gluedPart seg seg)).M) → (Fin 1 → segGluing.S) →
      (Fin (0 * (0 + 1) + 1 * 0) → ConfigurationVector 0 0 1) → ℂ) :
    configurationIntegral (interval (gluedPart seg seg)).orientation
        segGluing.seamOrientation F =
      F Fin.elim0 (fun _ => (0 : EuclideanSpace ℝ (Fin 0)))
        (fun i => (Fin.cast (by simp) i : Fin 0).elim0) := by
  refine (configurationIntegral_point (interval (gluedPart seg seg)).orientation
    segGluing.seamOrientation F).trans ?_
  refine (congrArg (fun r : ℝ => (r : ℂ) * F Fin.elim0 (fun _ => (0 : EuclideanSpace ℝ (Fin 0)))
    (fun i => (Fin.cast (by simp) i : Fin 0).elim0)) (frameSign_seam _)).trans ?_
  simp

/-- The orientation of the glued segment. -/
abbrev segOrientation : Manifold.Orientation (𝓡∂ (0 + 1)) (interval (gluedPart seg seg)).M :=
  (interval (gluedPart seg seg)).orientation

theorem configurationIntegral_zero
    (F : (Fin 0 → (interval (gluedPart seg seg)).M) → (Fin 0 → segGluing.S) →
      (Fin (0 * (0 + 1) + 0 * 0) → ConfigurationVector 0 0 0) → ℂ) :
    configurationIntegral segOrientation segGluing.seamOrientation F =
      F Fin.elim0 Fin.elim0 (fun i => (Fin.cast (by simp) i : Fin 0).elim0) :=
  configurationIntegral_no_points _ _ F

/-- Every form on configurations of the seam point is integrable. -/
theorem isConfigurationIntegrable_seam {k : ℕ}
    (F : (Fin 0 → (interval (gluedPart seg seg)).M) → (Fin k → segGluing.S) →
      (Fin (0 * (0 + 1) + k * 0) → ConfigurationVector 0 0 k) → ℂ) :
    IsConfigurationIntegrable segOrientation segGluing.seamOrientation F := by
  have h : 0 * (0 + 1) + k * 0 = 0 := by simp
  refine ⟨fun x y _ _ _ => ?_, fun c e => ?_⟩
  · have h0 : ∀ w, F x y w = F x y fun _ => 0 := fun w =>
      congrArg (F x y) (funext fun i => absurd h i.pos.ne')
    exact ⟨{ toFun := fun _ => F x y fun _ => 0
             map_update_add' := fun _ i => absurd h i.pos.ne'
             map_update_smul' := fun _ i => absurd h i.pos.ne'
             map_eq_zero_of_eq' := fun _ i => absurd h i.pos.ne' }, fun w => h0 w⟩
  have hconst : configurationIntegrand segOrientation segGluing.seamOrientation F c e =
      fun _ => configurationIntegrand segOrientation segGluing.seamOrientation F c e 0 :=
    funext fun u => congrArg _ (Subsingleton.elim u 0)
  rw [hconst]
  refine MeasureTheory.Integrable.integrableOn ?_
  have : MeasureTheory.IsFiniteMeasure
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 0))) :=
    ⟨isCompact_univ.measure_lt_top⟩
  exact MeasureTheory.integrable_const _

theorem wedgeValue_cons_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : V [⋀^Fin 0]→L[ℝ] ℝ) (l : List (HomForm V)) {N : ℕ} (w : Fin N → V) :
    wedgeValue ((⟨0, a⟩ : HomForm V) :: l) w = a ![] * wedgeValue l w := by
  have hd : degreeSum ((⟨0, a⟩ : HomForm V) :: l) = degreeSum l := Nat.zero_add _
  by_cases h : degreeSum l = N
  · rw [wedgeValue, dif_pos (hd.trans h), wedgeValue, dif_pos h]
    show Manifold.wedgeAt a (wedgeList l) (w ∘ Fin.cast _) = _
    rw [Manifold.WedgeAlgebra.wedgeAt_apply]
    have hG : (fun u : Fin (0 + degreeSum l) → V =>
        a (u ∘ Fin.castAdd (degreeSum l)) * wedgeList l (u ∘ Fin.natAdd 0)) =
        fun u => a ![] * wedgeList l (u ∘ ⇑(finCongr (Nat.zero_add (degreeSum l)).symm)) := by
      funext u
      congr 2
      · exact Subsingleton.elim _ _
      · funext i; simp only [Function.comp_apply]; congr 1; ext; simp
    rw [hG]
    have hs : ∀ (G : (Fin (0 + degreeSum l) → V) → ℝ) v,
        Manifold.WedgeAlgebra.altSum (fun u => a ![] * G u) v =
          a ![] * Manifold.WedgeAlgebra.altSum G v := fun G v => by
      simp [Manifold.WedgeAlgebra.altSum, Finset.mul_sum, mul_left_comm]
    rw [hs, ← Manifold.WedgeAlgebra.altSum_comp_equiv, Manifold.WedgeAlgebra.altSum_map]
    simp only [Nat.factorial_zero, Nat.cast_one, one_mul, smul_eq_mul]
    field_simp
    congr 1
  · rw [wedgeValue, dif_neg (hd ▸ h), wedgeValue, dif_neg h, mul_zero]

/-- The product of two kernels integrates to the product of their values, on no point and on the
seam point. -/
theorem kernelProduct_value {k : ℕ} (κ κ' : SeamKernel segGluing k) {x}
    {w : Fin (0 * (0 + 1) + k * 0) → ConfigurationVector 0 0 k} :
    kernelProduct segGluing κ κ' x (fun _ => (0 : EuclideanSpace ℝ (Fin 0))) w =
      valueOf κ * valueOf κ' := by
  have h0 : 0 * (0 + 1) + k * 0 = 0 := by simp
  obtain ⟨r, a, b⟩ := κ
  rcases eq_or_ne r 0 with rfl | h
  swap
  · have hz : ∀ {N : ℕ} (_ : N = 0) (c : PowerVector 0 k [⋀^Fin r]→L[ℝ] ℝ)
        (l : List (HomForm (PowerVector 0 k))) (v : Fin N → PowerVector 0 k),
        wedgeValue ((⟨r, c⟩ : HomForm (PowerVector 0 k)) :: l) v = 0 := fun hN c l v =>
      dif_neg (by simp only [degreeSum]; omega)
    simp [kernelProduct, kernelIntegrand, valueOf, hz h0]
  have hw : ∀ {N : ℕ} (_ : N = 0) (v : Fin N → PowerVector 0 k) (l : List (HomForm _)),
      wedgeValue l v = wedgeValue l (![] : Fin 0 → PowerVector 0 k) := by
    rintro N rfl v l
    exact congrArg _ (Subsingleton.elim _ _)
  simp only [kernelProduct, kernelIntegrand, List.singleton_append, valueOf, hw h0,
    wedgeValue_cons_zero, show wedgeValue ([] : List (HomForm (PowerVector 0 k)))
      (![] : Fin 0 → PowerVector 0 k) = 1 from rfl, mul_one, Complex.ofReal_mul]
  ring

/-- The values of the fields on the seam point, times the value of the kernel. -/
theorem kernelIntegrand_zero (κ : SeamKernel segGluing 0) {x}
    {w : Fin (0 * (0 + 1) + 0 * 0) → ConfigurationVector 0 0 0}
    (fs : (Fin 0 → segGluing.S) → List (HomForm (PowerVector 0 0))) (hfs : ∀ y, fs y = []) :
    kernelIntegrand segGluing fs κ x Fin.elim0 w = valueOf κ := by
  simp only [kernelIntegrand, hfs, List.nil_append, valueOf]
  congr 2
  all_goals simp [Subsingleton.elim (fun a => (w a).2) (![] : Fin 0 → PowerVector 0 0),
    Subsingleton.elim (Fin.elim0 : Fin 0 → segGluing.S) fun _ => (0 : EuclideanSpace ℝ (Fin 0))]

theorem kernelIntegrand_one (κ : SeamKernel segGluing 1) {x}
    {w : Fin (0 * (0 + 1) + 1 * 0) → ConfigurationVector 0 0 1}
    (η : (z : segGluing.S) → TangentSpace (𝓡 0) z [⋀^Fin 0]→L[ℝ] ℝ) :
    kernelIntegrand segGluing (fun y => List.ofFn fun r : Fin 1 => seamFactor segGluing η r y) κ x
        (fun _ => (0 : EuclideanSpace ℝ (Fin 0))) w =
      (η (0 : EuclideanSpace ℝ (Fin 0)) ![] : ℂ) * valueOf κ := by
  have hw : (fun a => (w a).2) = (fun a : Fin (0 * (0 + 1) + 1 * 0) =>
      (![] : Fin 0 → PowerVector 0 1) (Fin.cast (by simp) a)) :=
    funext fun a => (Fin.cast (by simp) a : Fin 0).elim0
  simp only [kernelIntegrand, List.ofFn_succ, List.ofFn_zero, List.cons_append, List.nil_append,
    seamFactor, valueOf, hw, wedgeValue_cons_zero]
  have e : ∀ ζ : EuclideanSpace ℝ (Fin 0) [⋀^Fin 0]→L[ℝ] ℝ,
      (ζ.compContinuousLinearMap (ContinuousLinearMap.proj (0 : Fin 1)) :
        PowerVector 0 1 [⋀^Fin 0]→L[ℝ] ℝ) ![] = ζ ![] :=
    fun ζ => congrArg ζ (Subsingleton.elim _ _)
  erw [e]
  simp only [show ∀ (N : ℕ) (_ : N = 0) (h : N = 0) (l : List (HomForm (PowerVector 0 1))),
      wedgeValue l (fun a : Fin N => (![] : Fin 0 → PowerVector 0 1) (Fin.cast h a)) =
        wedgeValue l ![] from by rintro N rfl h l; rfl]
  have key : ∀ A B C : ℝ, ((A * B : ℝ) : ℂ) + Complex.I * ((A * C : ℝ) : ℂ) =
      (A : ℂ) * ((B : ℂ) + Complex.I * (C : ℂ)) := fun A B C => by push_cast; ring
  exact key _ _ _

/-- The kernel with a constant complex value. -/
def constKernel (k : ℕ) (c : ℂ) : SeamKernel segGluing k :=
  ⟨0, fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) c.re,
    fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) c.im⟩

theorem valueOf_constKernel (k : ℕ) (c : ℂ) : valueOf (constKernel k c) = c := by
  have h : ∀ a : ℝ, wedgeValue [(⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ (PowerVector 0 k)
      (Fin 0) a⟩ : HomForm (PowerVector 0 k))] (![] : Fin 0 → PowerVector 0 k) = a := fun a =>
    (wedgeValue_cons_zero _ [] ![]).trans (mul_one a)
  simp only [valueOf, constKernel, h]
  rw [mul_comm]; exact Complex.re_add_im c

theorem outside_right : ∀ y : Ends, y ∉ range segGluing.seam₁ →
    Sum.elim (fun _ => (0 : ℝ)) (fun _ => 1) y = 0
  | Sum.inl _, _ => rfl
  | Sum.inr z, h => absurd ⟨z, rfl⟩ h

/-- One at the seam end of the first piece. -/
def rightOne : formsOn (interval seg) (range segGluing.seam₁) 0 :=
  ⟨fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 0) y) (Fin 0)
      (Sum.elim (fun _ => 0) (fun _ => 1) (y : Ends)),
    (isSmoothForm_constOfIsEmpty_iff _).mpr contMDiff_of_discreteTopology,
    fun y hy => ContinuousAlternatingMap.ext fun _ => outside_right y hy⟩

theorem outside_left : ∀ y : Ends, y ∉ range segGluing.seam₂ →
    Sum.elim (fun _ => (1 : ℝ)) (fun _ => 0) y = 0
  | Sum.inl z, h => absurd ⟨z, rfl⟩ h
  | Sum.inr _, _ => rfl

/-- One at the seam end of the second piece. -/
def leftOne : formsOn (interval seg) (range segGluing.seam₂) 0 :=
  ⟨fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 0) y) (Fin 0)
      (Sum.elim (fun _ => 1) (fun _ => 0) (y : Ends)),
    (isSmoothForm_constOfIsEmpty_iff _).mpr contMDiff_of_discreteTopology,
    fun y hy => ContinuousAlternatingMap.ext fun _ => outside_left y hy⟩

theorem pullback_seam {f : segGluing.S → Ends}
    (η : (y : Ends) → TangentSpace (𝓡 0) y [⋀^Fin 0]→L[ℝ] ℝ) :
    (Manifold.pullback (𝓡 0) (𝓡 0) f η) (0 : EuclideanSpace ℝ (Fin 0)) ![] =
      η (f (0 : EuclideanSpace ℝ (Fin 0))) ![] :=
  (pullback_apply ..).trans (congrArg _ (Subsingleton.elim _ _))

/-- On a seam of points every kernel has degree zero at each of them. -/
theorem isBlockHomogeneous_seam {k : ℕ} (κ : SeamKernel segGluing k) {deg : Fin k → ℕ}
    (hd : ∀ r, deg r = 0) : IsBlockHomogeneous segGluing κ deg := fun y c w => by
  simp only [hd, pow_zero, Finset.prod_const_one, one_mul]
  exact ⟨congrArg _ (Subsingleton.elim _ _), congrArg _ (Subsingleton.elim _ _)⟩

/-- Without seam fields a kernel gives the coefficient of the functional. -/
theorem isSeamKernelB_zero (f : List Var → StateRing) (a : List Var) (i : Fin 0 → Unit)
    (q : Fin 0 → Fin (0 + 1)) (K : ℕ) (e : ℤ) (κ : SeamKernel segGluing 0) :
    IsSeamKernelB segGluing f a i q K e κ ↔
      (PowerSeries.coeff K (f a)).coeff e = valueOf κ := by
  constructor
  · intro h
    have h' := (h.2 fun r => r.elim0).2
    rw [configurationIntegral_zero, kernelIntegrand_zero _ _ fun _ => List.ofFn_zero] at h'
    simpa using h'
  · refine fun h => ⟨isBlockHomogeneous_seam κ fun r => by omega,
      fun β => ⟨isConfigurationIntegrable_seam _, ?_⟩⟩
    rw [configurationIntegral_zero, kernelIntegrand_zero _ _ fun _ => List.ofFn_zero]
    simpa using h

theorem isSeamKernelA_zero (f : List Var → StateRing) (a : List Var) (i : Fin 0 → Unit)
    (q : Fin 0 → Fin (0 + 1)) (K : ℕ) (e : ℤ) (κ : SeamKernel segGluing 0) :
    IsSeamKernelA segGluing f a i q K e κ ↔
      (PowerSeries.coeff K (f a)).coeff e = valueOf κ := by
  constructor
  · intro h
    have h' := (h.2 fun r => r.elim0).2
    rw [configurationIntegral_zero, kernelIntegrand_zero _ _ fun _ => List.ofFn_zero] at h'
    simpa using h'
  · refine fun h => ⟨isBlockHomogeneous_seam κ fun r => by omega,
      fun β => ⟨isConfigurationIntegrable_seam _, ?_⟩⟩
    rw [configurationIntegral_zero, kernelIntegrand_zero _ _ fun _ => List.ofFn_zero]
    simpa using h

/-- The kernel of the value at the seam is one in the order `λ ^ 0 ħ ^ 0` and zero elsewhere. -/
theorem isSeamKernelB_valueB (K : ℕ) (e : ℤ) (κ : SeamKernel segGluing 1) :
    IsSeamKernelB segGluing valueB [] (fun _ => ()) (fun _ => 0) K e κ ↔
      valueOf κ = if K = 0 ∧ e = 0 then 1 else 0 := by
  have hL : ∀ β : ∀ _ : Fin 1, formsOn (interval seg) (range segGluing.seam₁) 0,
      (PowerSeries.coeff K (valueB (List.ofFn (fun r =>
        seamVariableB segGluing (c₁ := bases) (() : Unit) (β r)) ++ []))).coeff e =
        (((β 0).1 (Sum.inr 0 : Ends) ![] : ℝ) : ℂ) * if K = 0 ∧ e = 0 then 1 else 0 := fun β => by
    rw [List.ofFn_succ, List.ofFn_zero, List.append_nil, valueB_seam, coeff_coeff_const,
      coeff_hbarMonomial]
    split_ifs <;> simp_all
  constructor
  · intro h
    have h' := (h.2 fun _ => rightOne).2
    rw [configurationIntegral_one] at h'
    refine (Eq.trans ?_ ((hL fun _ => rightOne).symm.trans h').symm).trans ?_
    · erw [kernelIntegrand_one, pullback_seam]
      show valueOf κ = ((1 : ℝ) : ℂ) * valueOf κ
      simp
    · simp [rightOne]
  · refine fun h => ⟨isBlockHomogeneous_seam κ fun r => by omega,
      fun β => ⟨isConfigurationIntegrable_seam _, ?_⟩⟩
    rw [configurationIntegral_one]
    refine (hL β).trans ?_
    erw [kernelIntegrand_one, pullback_seam, h]
    rfl

theorem isSeamKernelA_valueA (K : ℕ) (e : ℤ) (κ : SeamKernel segGluing 1) :
    IsSeamKernelA segGluing valueA [] (fun _ => ()) (fun _ => 0) K e κ ↔
      valueOf κ = if K = 0 ∧ e = 0 then 1 else 0 := by
  have hL : ∀ β : ∀ _ : Fin 1, formsOn (interval seg) (range segGluing.seam₂) 0,
      (PowerSeries.coeff K (valueA (List.ofFn (fun r =>
        seamVariableA segGluing (c₂ := bases) (() : Unit) (β r)) ++ []))).coeff e =
        (((β 0).1 (Sum.inl 0 : Ends) ![] : ℝ) : ℂ) * if K = 0 ∧ e = 0 then 1 else 0 := fun β => by
    rw [List.ofFn_succ, List.ofFn_zero, List.append_nil, valueA_seam, coeff_coeff_const,
      coeff_hbarMonomial]
    split_ifs <;> simp_all
  constructor
  · intro h
    have h' := (h.2 fun _ => leftOne).2
    rw [configurationIntegral_one] at h'
    refine (Eq.trans ?_ ((hL fun _ => leftOne).symm.trans h').symm).trans ?_
    · erw [kernelIntegrand_one, pullback_seam]
      show valueOf κ = ((1 : ℝ) : ℂ) * valueOf κ
      simp
    · simp [leftOne]
  · refine fun h => ⟨isBlockHomogeneous_seam κ fun r => by omega,
      fun β => ⟨isConfigurationIntegrable_seam _, ?_⟩⟩
    rw [configurationIntegral_one]
    refine (hL β).trans ?_
    erw [kernelIntegrand_one, pullback_seam, h]
    rfl

local instance : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))

theorem kernelIntegral_product {k : ℕ} (hk : k ≤ 1) (κ κ' : SeamKernel segGluing k) :
    configurationIntegral segOrientation segGluing.seamOrientation
      (kernelProduct segGluing κ κ') = valueOf κ * valueOf κ' := by
  interval_cases k
  · rw [configurationIntegral_zero,
      Subsingleton.elim (Fin.elim0 : Fin 0 → segGluing.S) fun _ => (0 : EuclideanSpace ℝ (Fin 0))]
    exact kernelProduct_value κ κ'
  · rw [configurationIntegral_one]
    exact kernelProduct_value κ κ'

/-- With one degree at each point the signed sum is a signed product. -/
theorem signedKernelSum_value {k : ℕ} (d : ℤ)
    (κ κ' : (Fin k → Fin (0 + 1)) → SeamKernel segGluing k) {x}
    {w : Fin (0 * (0 + 1) + k * 0) → ConfigurationVector 0 0 k} :
    signedKernelSum segGluing d κ κ' x (fun _ => (0 : EuclideanSpace ℝ (Fin 0))) w =
      contractionSign 0 (fun _ : Fin k => (0 : Fin (0 + 1))) d *
        interleavingSign 0 (fun _ : Fin k => (0 : Fin (0 + 1))) *
        (valueOf (κ fun _ => 0) * valueOf (κ' fun _ => 0)) := by
  refine (Finset.sum_eq_single (fun _ : Fin k => (0 : Fin (0 + 1)))
    (fun q _ hq => absurd (funext fun r => Subsingleton.elim (α := Fin 1) (q r) 0) hq)
    fun h => absurd (Finset.mem_univ _) h).trans ?_
  rw [kernelProduct_value]

theorem signedIntegral {k : ℕ} (hk : k ≤ 1) (d : ℤ)
    (κ κ' : (Fin k → Fin (0 + 1)) → SeamKernel segGluing k) :
    configurationIntegral segOrientation segGluing.seamOrientation
        (signedKernelSum segGluing d κ κ') =
      contractionSign 0 (fun _ : Fin k => (0 : Fin (0 + 1))) d *
        interleavingSign 0 (fun _ : Fin k => (0 : Fin (0 + 1))) *
        (valueOf (κ fun _ => 0) * valueOf (κ' fun _ => 0)) := by
  interval_cases k
  · rw [configurationIntegral_zero,
      Subsingleton.elim (Fin.elim0 : Fin 0 → segGluing.S) fun _ => (0 : EuclideanSpace ℝ (Fin 0))]
    exact signedKernelSum_value d κ κ'
  · rw [configurationIntegral_one]
    exact signedKernelSum_value d κ κ'

theorem interleavingSign_one (q : Fin 1 → Fin (0 + 1)) : interleavingSign 0 q = 1 := by
  simp [interleavingSign]

/-- The terms of the contraction sum: only one field on the seam contributes. -/
theorem contraction_sum {m K : ℕ} (hm : 1 ≤ m)
    (κ₁ κ₂ : ∀ k, (Fin k → Unit) → (Fin k → Fin (0 + 1)) → ℕ → ℤ → SeamKernel segGluing k)
    (hκ : ∀ k ≤ m, ∀ i q, ∀ K' ≤ K, ∀ e,
      IsSeamKernelB segGluing valueB [] i q K' e (κ₁ k i q K' e) ∧
      IsSeamKernelA segGluing valueA [] i q K' e (κ₂ k i q K' e)) (e : ℤ) :
    (∑ k ∈ Finset.range (m + 1), (Complex.I * (-1) ^ (0 + 1)) ^ k / (k.factorial : ℂ) *
      ∑ i : Fin k → Unit, ∑ K' ∈ Finset.range (K + 1), ∑ᶠ e₁ : ℤ,
        configurationIntegral segOrientation segGluing.seamOrientation
          (signedKernelSum segGluing ((bases.gaugeData.variables Unit).listDegree [])
            (fun q => κ₁ k i q K' e₁) fun q => κ₂ k i q (K - K') (e - e₁ - k))) =
      if K = 0 ∧ e = 1 then Complex.I else 0 := by
  have hv : ∀ k ≠ 1, k ≤ m → ∀ (i : Fin k → Unit),
      ∀ K' ∈ Finset.range (K + 1), ∀ e₁,
        configurationIntegral segOrientation segGluing.seamOrientation
          (signedKernelSum segGluing ((bases.gaugeData.variables Unit).listDegree [])
            (fun q => κ₁ k i q K' e₁) fun q => κ₂ k i q (K - K') (e - e₁ - k)) = 0 := by
    intro k hk hkm i K' hK' e₁
    rcases Nat.lt_or_ge k 2 with h | h
    · obtain rfl : k = 0 := by omega
      rw [signedIntegral (by omega),
        ← (isSeamKernelB_zero _ _ i _ K' e₁ _).1
          (hκ 0 hkm i _ K' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hK')) e₁).1,
        valueB_of_length (by simp)]
      simp
    · exact configurationIntegral_of_two_le h _
  rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_range.2 (by omega)) fun k hk hk1 =>
    mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ =>
      Finset.sum_eq_zero fun K' hK' => finsum_eq_zero_of_forall_eq_zero
        (hv k hk1 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) i K' hK'))]
  rw [Fintype.sum_unique]
  have hi : (default : Fin 1 → Unit) = fun _ => () := Subsingleton.elim _ _
  rw [hi, show (bases.gaugeData.variables Unit).listDegree [] = 0 from rfl]
  have h1 : ∀ K' ≤ K, ∀ e₁, valueOf (κ₁ 1 (fun _ => ()) (fun _ => 0) K' e₁) =
      if K' = 0 ∧ e₁ = 0 then 1 else 0 := fun K' hK' e₁ =>
    (isSeamKernelB_valueB K' e₁ _).1 (hκ 1 hm _ _ K' hK' e₁).1
  have h2 : ∀ K' ≤ K, ∀ e₁, valueOf (κ₂ 1 (fun _ => ()) (fun _ => 0) K' e₁) =
      if K' = 0 ∧ e₁ = 0 then 1 else 0 := fun K' hK' e₁ =>
    (isSeamKernelA_valueA K' e₁ _).1 (hκ 1 hm _ _ K' hK' e₁).2
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 (by omega)) fun K' hK' h0 =>
    finsum_eq_zero_of_forall_eq_zero fun e₁ => by
      rw [signedIntegral le_rfl, h1 K' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hK')),
        if_neg fun h => h0 h.1, zero_mul, mul_zero],
    finsum_eq_single _ 0 fun e₁ he => by
      rw [signedIntegral le_rfl, h1 0 (Nat.zero_le K), if_neg fun h => he h.2, zero_mul, mul_zero],
    signedIntegral le_rfl, h1 0 (Nat.zero_le K), h2 (K - 0) (Nat.sub_le K 0),
    contractionSign_one, interleavingSign_one]
  simp only [Nat.sub_zero, sub_zero, and_self, if_true, one_mul, Nat.cast_one, sub_eq_zero]
  split_ifs <;> simp

/-- **The contraction of `𝔹` and `𝔸` at the seam point is `iħ`**, in the order `λ ^ 0`, whatever
kernels are used. -/
theorem isCompositeSeamContraction_values (w : StateRing) :
    IsCompositeSeamContraction segGluing valueB valueA [] [] w ↔
      w = const (hbarMonomial Complex.I 1) := by
  have hw : ∀ K e, (PowerSeries.coeff K (const (hbarMonomial Complex.I 1))).coeff e =
      if K = 0 ∧ e = 1 then Complex.I else 0 := fun K e => by
    rw [coeff_coeff_const, coeff_hbarMonomial]; split_ifs <;> simp_all
  constructor
  · intro h
    refine PowerSeries.ext fun K => ?_
    ext e
    obtain ⟨m, κ₁, κ₂, hvan, hκ, -, he⟩ := h K
    have hm : 1 ≤ m := by
      by_contra hlt
      have h0 := congrArg (fun p : LaurentPolynomial ℂ => p.coeff 0)
        (hvan 1 (by omega) 0 (Nat.zero_le K) (fun _ => ()) (fun _ => 0) fun _ => rightOne)
      rw [List.ofFn_succ, List.ofFn_zero, List.append_nil] at h0
      simp only [valueB_seam] at h0
      rw [coeff_coeff_const, coeff_hbarMonomial] at h0
      simp [rightOne] at h0
    exact (he e).trans ((contraction_sum hm κ₁ κ₂ hκ e).trans (hw K e).symm)
  · rintro rfl K
    let κ : ∀ k, (Fin k → Unit) → (Fin k → Fin (0 + 1)) → ℕ → ℤ → SeamKernel segGluing k :=
      fun k _ _ K' e => constKernel k (if k = 1 ∧ K' = 0 ∧ e = 0 then 1 else 0)
    have hκ : ∀ k ≤ 1, ∀ i q, ∀ K' ≤ K, ∀ e,
        IsSeamKernelB segGluing valueB [] i q K' e (κ k i q K' e) ∧
        IsSeamKernelA segGluing valueA [] i q K' e (κ k i q K' e) := by
      intro k hk i q K' _ e
      interval_cases k
      · refine ⟨(isSeamKernelB_zero _ _ _ _ _ _ _).2 ?_, (isSeamKernelA_zero _ _ _ _ _ _ _).2 ?_⟩
        · rw [valueOf_constKernel, valueB_of_length (by simp)]; simp
        · rw [valueOf_constKernel, valueA_of_length (by simp)]; simp
      · obtain rfl : i = fun _ => () := Subsingleton.elim _ _
        obtain rfl : q = fun _ => 0 := Subsingleton.elim _ _
        refine ⟨(isSeamKernelB_valueB _ _ _).2 ?_, (isSeamKernelA_valueA _ _ _).2 ?_⟩ <;>
          rw [valueOf_constKernel] <;> simp
    refine ⟨1, κ, κ, fun k hk K' _ i q β => ?_, hκ,
      fun k _ i K' _ e e' => isConfigurationIntegrable_seam _,
      fun e => (hw K e).trans (contraction_sum le_rfl κ κ hκ e).symm⟩
    rw [valueB_of_length (by simp; omega)]
    simp

/-- The contraction is not zero. -/
theorem not_isCompositeSeamContraction_zero :
    ¬ IsCompositeSeamContraction segGluing valueB valueA [] [] 0 := fun h => by
  have h0 := congrArg (fun w : StateRing => (PowerSeries.coeff 0 w).coeff 1)
    ((isCompositeSeamContraction_values 0).1 h)
  rw [coeff_coeff_const, coeff_hbarMonomial] at h0
  exact Complex.I_ne_zero (by simpa using h0.symm)

/-! ### Constants -/

/-- The kernels of the constant functional. -/
def oneKernel (a : List Var) :
    ∀ k, (Fin k → Unit) → (Fin k → Fin (0 + 1)) → ℕ → ℤ → SeamKernel segGluing k :=
  fun k _ _ K' e => constKernel k ((PowerSeries.coeff K' ((one : _ → StateRing) a)).coeff e)

theorem isSeamKernels_one (a c : List Var) (i : Fin 0 → Unit) (q : Fin 0 → Fin (0 + 1))
    (K : ℕ) (e : ℤ) :
    IsSeamKernelB segGluing one a i q K e (oneKernel a 0 i q K e) ∧
      IsSeamKernelA segGluing one c i q K e (oneKernel c 0 i q K e) :=
  ⟨(isSeamKernelB_zero _ _ _ _ _ _ _).2 (valueOf_constKernel _ _).symm,
    (isSeamKernelA_zero _ _ _ _ _ _ _).2 (valueOf_constKernel _ _).symm⟩

theorem coeff_laurent_one (e : ℤ) :
    (1 : LaurentPolynomial ℂ).coeff e = if e = 0 then 1 else 0 := by
  simpa [hbarMonomial] using coeff_hbarMonomial 1 0 e

theorem coeff_series_one (K : ℕ) (e : ℤ) :
    (PowerSeries.coeff K (1 : StateRing)).coeff e = if K = 0 ∧ e = 0 then 1 else 0 := by
  rw [PowerSeries.coeff_one]
  by_cases h : K = 0 <;> simp [h, coeff_laurent_one]

theorem signs_zero (q : Fin 0 → Fin (0 + 1)) (d : ℤ) :
    contractionSign 0 q d * interleavingSign 0 q = 1 := by
  simp [contractionSign, interleavingSign]

theorem coeff_one (a : List Var) (K : ℕ) (e : ℤ) :
    (PowerSeries.coeff K ((one : _ → StateRing) a)).coeff e =
      if a.length = 0 ∧ K = 0 ∧ e = 0 then 1 else 0 := by
  by_cases h : a.length = 0
  · simp only [one, h, if_true, true_and]
    exact coeff_series_one K e
  · simp [one, h]

/-- Constants contract to their product. -/
theorem isCompositeSeamContraction_one (a c : List Var) :
    IsCompositeSeamContraction segGluing one one a c
      ((one : _ → StateRing) a * (one : _ → StateRing) c) := by
  intro K
  refine ⟨0, oneKernel a, oneKernel c, fun k hk K' _ i q β => ?_, fun k hk i q K' _ e => ?_,
    fun k _ i K' _ e e' => isConfigurationIntegrable_seam _, fun e => ?_⟩
  · simp [one, Nat.pos_iff_ne_zero.1 hk]
  · obtain rfl : k = 0 := Nat.le_zero.1 hk
    exact isSeamKernels_one a c i q K' e
  · rw [Finset.sum_range_one, Fintype.sum_unique]
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 (by omega)) fun K' _ hK' =>
        finsum_eq_zero_of_forall_eq_zero fun e₁ => by
          rw [signedIntegral zero_le_one, signs_zero, one_mul]
          simp only [oneKernel, valueOf_constKernel, coeff_one]
          rw [if_neg fun h => hK' h.2.1, zero_mul],
      finsum_eq_single _ 0 fun e₁ he => by
        rw [signedIntegral zero_le_one, signs_zero, one_mul]
        simp only [oneKernel, valueOf_constKernel, coeff_one]
        rw [if_neg fun h => he h.2.2, zero_mul]]
    simp only [signedIntegral zero_le_one, signs_zero, one_mul, oneKernel, valueOf_constKernel,
      coeff_one]
    by_cases ha : a.length = 0 <;> by_cases hc : c.length = 0 <;>
      simp only [one, ha, hc, if_true, if_false, mul_one, mul_zero, map_zero] <;>
      by_cases hK : K = 0 <;> simp [hK, coeff_laurent_one]

theorem coeff_laurent_mul (p q : LaurentPolynomial ℂ) (e : ℤ) :
    (p * q).coeff e = ∑ᶠ e₁ : ℤ, p.coeff e₁ * q.coeff (e - e₁) := by
  rw [AddMonoidAlgebra.coeff_mul, finsum_eq_sum_of_support_subset (s := p.coeff.support) _
    fun e₁ h => Finset.mem_coe.2 (Finsupp.mem_support_iff.2 (left_ne_zero_of_mul h))]
  refine Finset.sum_congr rfl fun e₁ _ => (Finset.sum_eq_single (e - e₁)
    (fun e₂ _ h => if_neg fun h' => h (by omega)) fun h => ?_).trans (if_pos (by omega))
  change (if e₁ + (e - e₁) = e then p.coeff e₁ * q.coeff (e - e₁) else 0) = 0
  rw [Finsupp.notMem_support_iff.1 h, mul_zero, ite_self]

/-- **States without seam fields contract to their product**: the orders in the vertices of the two
states add up, and so do the powers of `ħ`. -/
theorem isCompositeSeamContraction_series (p₁ p₂ w : StateRing) :
    IsCompositeSeamContraction segGluing (fun l : List Var => p₁ * one l)
      (fun l : List Var => p₂ * one l) [] [] w ↔ w = p₁ * p₂ := by
  have h : IsCompositeSeamContraction segGluing (fun l : List Var => p₁ * one l)
      (fun l : List Var => p₂ * one l) [] [] (p₁ * p₂) := by
    intro K
    refine ⟨0, fun k _ _ K' e => constKernel k ((PowerSeries.coeff K' p₁).coeff e),
      fun k _ _ K' e => constKernel k ((PowerSeries.coeff K' p₂).coeff e),
      fun k hk K' _ i q β => ?_, fun k hk i q K' _ e => ?_,
      fun k _ i K' _ e e' => isConfigurationIntegrable_seam _, fun e => ?_⟩
    · simp [one, Nat.pos_iff_ne_zero.1 hk]
    · obtain rfl : k = 0 := Nat.le_zero.1 hk
      exact ⟨(isSeamKernelB_zero _ _ _ _ _ _ _).2 (by simp [one, valueOf_constKernel]),
        (isSeamKernelA_zero _ _ _ _ _ _ _).2 (by simp [one, valueOf_constKernel])⟩
    · rw [Finset.sum_range_one, Fintype.sum_unique]
      simp only [signedIntegral zero_le_one, signs_zero, one_mul, valueOf_constKernel]
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp [Finsupp.finsetSum_apply, coeff_laurent_mul]
  exact ⟨fun h' => h'.eq h, fun h' => h' ▸ h⟩

/-- The contraction of constants without fields is one. -/
theorem isCompositeSeamContraction_one_unique {w : StateRing}
    (h : IsCompositeSeamContraction segGluing one one ([] : List Var) ([] : List Var) w) :
    w = 1 := by
  refine PowerSeries.ext fun K => ?_
  ext e
  obtain ⟨m, κ₁, κ₂, -, hκ, -, he⟩ := h K
  refine (he e).trans ?_
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 (by omega)) fun k hk hk0 => ?_]
  · rw [Fintype.sum_unique]
    have h1 := fun i q K' (hK' : K' ≤ K) e₁ =>
      (isSeamKernelB_zero _ _ _ _ _ _ _).1 (hκ 0 (Nat.zero_le m) i q K' hK' e₁).1
    have h2 := fun i q K' (hK' : K' ≤ K) e₁ =>
      (isSeamKernelA_zero _ _ _ _ _ _ _).1 (hκ 0 (Nat.zero_le m) i q K' hK' e₁).2
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 (by omega)) fun K' hK' hne =>
        finsum_eq_zero_of_forall_eq_zero fun e₁ => by
          rw [signedIntegral zero_le_one, signs_zero, one_mul,
            ← h1 _ _ K' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hK')), coeff_one]
          simp [hne],
      finsum_eq_single _ 0 fun e₁ hne => by
        rw [signedIntegral zero_le_one, signs_zero, one_mul, ← h1 _ _ 0 (Nat.zero_le K), coeff_one]
        simp [hne],
      signedIntegral zero_le_one, signs_zero, one_mul, ← h1 _ _ 0 (Nat.zero_le K),
      ← h2 _ _ (K - 0) (Nat.sub_le K 0), coeff_one, coeff_one]
    rw [coeff_series_one]
    by_cases hK : K = 0 <;> simp [hK]
  · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ =>
      Finset.sum_eq_zero fun K' hK' => finsum_eq_zero_of_forall_eq_zero fun e₁ => ?_)
    rcases Nat.lt_or_ge k 2 with h | h
    · obtain rfl : k = 1 := by omega
      obtain rfl : i = fun _ => () := Subsingleton.elim _ _
      have h' := ((hκ 1 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) (fun _ => ()) (fun _ => 0) K'
        (Nat.lt_succ_iff.1 (Finset.mem_range.1 hK')) e₁).1.2 fun _ => rightOne).2
      rw [configurationIntegral_one] at h'
      erw [kernelIntegrand_one, pullback_seam] at h'
      rw [signedIntegral le_rfl]
      refine mul_eq_zero_of_right _ (mul_eq_zero_of_left ?_ _)
      have e0 : ((1 : ℝ) : ℂ) * valueOf (κ₁ 1 (fun _ => ()) (fun _ => 0) K' e₁) = 0 :=
        Eq.trans h'.symm (by simp [one])
      simpa using e0
    · exact configurationIntegral_of_two_le h _

/-! ### The pairing -/

theorem not_mem_glued (z : EuclideanSpace ℝ (Fin 0)) :
    (Sum.inr z : Ends) ∉ gluedPart seg seg := by
  rintro (⟨y, -, h⟩ | ⟨y, hy, h⟩)
  · exact absurd h Sum.inl_ne_inr
  · exact absurd (Sum.inr.inj h ▸ hy) (inr_not_mem_seg z)

theorem mem_glued (z : EuclideanSpace ℝ (Fin 0)) : (Sum.inl z : Ends) ∈ gluedPart seg seg :=
  Or.inl ⟨Sum.inl z, ⟨z, rfl⟩, rfl⟩

theorem pullback_outer {q : ℕ} {v : (y : Ends) → TangentSpace (𝓡 0) y [⋀^Fin q]→L[ℝ] ℝ}
    {β₁ β₂ : (y : Ends) → TangentSpace (𝓡 0) y [⋀^Fin q]→L[ℝ] ℝ}
    (h₁ : ∀ z, (v (Sum.inl z) : EuclideanSpace ℝ (Fin 0) [⋀^Fin q]→L[ℝ] ℝ) = β₁ (Sum.inl z))
    (h₂ : ∀ z, (v (Sum.inr z) : EuclideanSpace ℝ (Fin 0) [⋀^Fin q]→L[ℝ] ℝ) = β₂ (Sum.inr z)) :
    v = Manifold.pullback (𝓡 0) (𝓡 0) segGluing.outer
      (sumForm (P₁ := interval seg) (P₂ := interval seg) β₁ β₂) := by
  funext y
  rcases y with z | z <;> apply DFunLike.ext <;> intro w <;>
    refine Eq.trans ?_ (pullback_apply ..).symm
  · refine (congrArg (fun a : EuclideanSpace ℝ (Fin 0) [⋀^Fin q]→L[ℝ] ℝ => a w) (h₁ z)).trans ?_
    exact congrArg (β₁ (Sum.inl z))
      (funext fun i => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _)
  · refine (congrArg (fun a : EuclideanSpace ℝ (Fin 0) [⋀^Fin q]→L[ℝ] ℝ => a w) (h₂ z)).trans ?_
    exact congrArg (β₂ (Sum.inr z))
      (funext fun i => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _)

/-- A variable of the glued segment restricts to the pieces. -/
theorem exists_restriction (x : Glued) :
    ∃ x₁ x₂, IsVariableRestriction segGluing x x₁ x₂ := by
  obtain ⟨⟨_, _, r | r⟩ | ⟨inA, I, q⟩, v⟩ := x
  · exact (show Fin 0 from r.2).elim0
  · exact (show Fin 0 from r.2).elim0
  · cases inA
    · have hv : ∀ z : EuclideanSpace ℝ (Fin 0), v.1 (Sum.inl z : Ends) = 0 := fun z =>
        v.2.2 _ fun h => h (mem_glued z)
      refine ⟨_, _, ⟨0, isSmoothForm_zero, fun _ _ => rfl⟩,
        ⟨keepRight v.1, isSmoothForm_points _, ?_⟩, rfl, rfl, fun s => ⟨rfl, rfl⟩,
        pullback_outer hv fun _ => rfl⟩
      rintro (z | z) hy
      · rfl
      · exact absurd (inr_not_mem_seg z) hy
    · have hv : ∀ z : EuclideanSpace ℝ (Fin 0), v.1 (Sum.inr z : Ends) = 0 := fun z =>
        v.2.2 _ (not_mem_glued z)
      refine ⟨_, _, ⟨keepLeft v.1, isSmoothForm_points _, ?_⟩,
        ⟨0, isSmoothForm_zero, fun _ _ => rfl⟩, rfl, rfl, fun s => ⟨rfl, rfl⟩,
        pullback_outer (fun _ => rfl) hv⟩
      rintro (z | z) hy
      · exact absurd ⟨z, rfl⟩ hy
      · rfl

open Classical in
/-- **The pairing of constants is constant.** -/
theorem isCompositeSeamPairing_one :
    IsCompositeSeamPairing segGluing (c₁ := bases) (c₂ := bases) (ι := Unit) one one one := by
  choose r₁ r₂ hr using exists_restriction
  refine ⟨⟨fun _ _ _ _ _ => by simp [one], fun _ _ _ _ _ => by simp [one],
    fun _ _ _ _ => by simp [one]⟩, r₁, r₂, hr, fun l => ⟨fun a c =>
      if (∀ x ∈ a, (r₁ x).isSome) ∧ ∀ x ∈ c, (r₂ x).isSome then
        (one : _ → StateRing) (a.filterMap r₁) * (one : _ → StateRing) (c.filterMap r₂) else 0,
    fun s _ h => ?_, fun s _ h => if_neg h, ?_⟩⟩
  · simp only [if_pos h]; exact isCompositeSeamContraction_one _ _
  have hlen : ∀ (l : List Glued), ∀ s ∈ splits StateRing l,
      s.1.length + s.2.1.length = l.length := by
    intro l
    induction l with
    | nil => simp [splits]
    | cons x l ih =>
      simp only [splits, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
      rintro s ⟨t, ht, rfl | rfl⟩ <;> simp <;> have := ih t ht <;> omega
  cases l with
  | nil => simp [splits, one]
  | cons x l =>
    rw [List.sum_eq_zero]
    · simp [one]
    simp only [List.mem_map]
    rintro w ⟨s, hs, rfl⟩
    have hs' := hlen _ s hs
    split_ifs with h
    · obtain ⟨h₁, h₂⟩ := h
      have e₁ : (s.1.filterMap r₁).length = s.1.length :=
        List.filterMap_length_eq_length.2 h₁
      have e₂ : (s.2.1.filterMap r₂).length = s.2.1.length :=
        List.filterMap_length_eq_length.2 h₂
      simp only [one, e₁, e₂]
      split_ifs with ha hc <;> simp_all
    · simp

/-- The zero functional is not the pairing of the constants. -/
theorem not_isCompositeSeamPairing_zero :
    ¬ IsCompositeSeamPairing segGluing (c₁ := bases) (c₂ := bases) (ι := Unit) one one 0 := by
  rintro ⟨-, r₁, r₂, -, h⟩
  obtain ⟨w, hw, -, hsum⟩ := h []
  have h1 := isCompositeSeamContraction_one_unique
    (hw ([], [], 1) (by simp [splits]) ⟨by simp, by simp⟩)
  simp [splits, h1] at hsum

/-- Moving the second field, a one-form, past the first kernel, a one-form on a curve, gives a sign;
in the other order there is none. -/
theorem interleavingSign_values :
    interleavingSign 1 (![0, 1] : Fin 2 → Fin (1 + 1)) = -1 ∧
      interleavingSign 1 (![1, 0] : Fin 2 → Fin (1 + 1)) = 1 := by
  constructor <;> simp [interleavingSign, Fin.sum_univ_two, Finset.sum_filter]

/-- A glued composite field of one letter and degree zero has the degree of its pieces. -/
theorem degree_gluedVariables (hI : [()] ≠ []) :
    (gluedVariables bases bases segGluing Unit).degree (Sum.inr (true, ⟨[()], hI⟩, 0)) = 1 ∧
      (gluedVariables bases bases segGluing Unit).degree (Sum.inr (false, ⟨[()], hI⟩, 0)) = -1 :=
  ⟨rfl, rfl⟩

/-! ### The variables of the glued state -/

section Variables

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} (c₁ : ResidualBases gf₁) (c₂ : ResidualBases gf₂)
  {ι : Type}

/-- **The residual variables of the glued state are coordinates on `V₁ × V₂`:** those of degree `g`
belong to a basis of its part of degree `g`, made of the chosen classes of the pieces. -/
theorem exists_basis_residual (g : ℤ) :
    ∃ e : Basis {x : Bool × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) //
        (gluedVariables c₁ c₂ G Unit).degree (Sum.inl (x.1, (), x.2)) = g} ℝ (PairResidual P₁ P₂ g),
      ∀ x, (⟨g, e x⟩ : Σ g, PairResidual P₁ P₂ g) = pairVector c₁ c₂ x.1 := by
  classical
  have h₁ := isResidualPairing_residualPairing P₁
  have h₂ := isResidualPairing_residualPairing P₂
  have hv : ∀ x : {x : Bool × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) //
      (gluedVariables c₁ c₂ G Unit).degree (Sum.inl (x.1, (), x.2)) = g},
      ∃ v : PairResidual P₁ P₂ g, (⟨g, v⟩ : Σ g, PairResidual P₁ P₂ g) = pairVector c₁ c₂ x.1 := by
    rintro ⟨x, hx⟩
    obtain rfl : (pairVector c₁ c₂ x).1 = g := (pairVector_degree c₁ c₂ () x).symm.trans hx
    exact ⟨_, rfl⟩
  choose v hv using hv
  have hr : ∀ x y, pairRead c₁ c₂ (residualPairing P₁) (residualPairing P₂) x.1 g (v y) =
      if x = y then 1 else 0 := fun x y => by
    have h := pairRead_pairVector (c₁ := c₁) (c₂ := c₂) h₁ h₂ x.1 y.1
    rw [← hv y] at h
    exact h.trans (if_congr Subtype.ext_iff.symm rfl rfl)
  let Λ : ∀ g', PairResidual P₁ P₂ g' →ₗ[ℝ] PairResidual P₁ P₂ g := fun g' =>
    if h : g' = g then h ▸ LinearMap.id else 0
  have hli : LinearIndependent ℝ v := Fintype.linearIndependent_iff.2 fun a ha x => by
    have h := congrArg (pairRead c₁ c₂ (residualPairing P₁) (residualPairing P₂) x.1 g) ha
    simpa [hr] using h
  have hΛ : ∀ w, Λ g w = w := fun w => by simp [Λ]
  refine ⟨Basis.mk hli fun w _ => ?_, fun x => by rw [Basis.mk_apply, hv]⟩
  rw [← hΛ w, sum_pairRead_smul (c₁ := c₁) (c₂ := c₂) h₁ h₂ Λ w]
  refine Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ ?_
  by_cases hy : (pairVector c₁ c₂ y).1 = g
  · exact Submodule.subset_span ⟨⟨y, (pairVector_degree c₁ c₂ () y).trans hy⟩, (hΛ _).symm.trans
      (congrArg (fun z : Σ g, PairResidual P₁ P₂ g => Λ z.1 z.2) (hv _))⟩
  · rw [show Λ (pairVector c₁ c₂ y).1 = 0 from dif_neg hy]
    exact Submodule.zero_mem _

/-- So there are as many residual variables of each degree as dimensions. -/
theorem card_residual (g : ℤ) :
    Nat.card {x : Bool × _ // (gluedVariables c₁ c₂ G Unit).degree (Sum.inl (x.1, (), x.2)) = g} =
      finrank ℝ (PairResidual P₁ P₂ g) :=
  have ⟨e, _⟩ := exists_basis_residual G c₁ c₂ g
  (finrank_eq_nat_card_basis e).symm

/-- When the glued manifold is closed there are no other variables. -/
theorem card_variables [IsEmpty P.N] (g : ℤ) :
    Nat.card {i // Nontrivial ((gluedVariables c₁ c₂ G Unit).space i) ∧
      (gluedVariables c₁ c₂ G Unit).degree i = g} = finrank ℝ (PairResidual P₁ P₂ g) := by
  refine (Nat.card_congr (Equiv.ofBijective (fun x : {x : Bool × _ //
    (gluedVariables c₁ c₂ G Unit).degree (Sum.inl (x.1, (), x.2)) = g} =>
      ⟨Sum.inl (x.1.1, (), x.1.2), inferInstanceAs (Nontrivial ℝ), x.2⟩)
        ⟨fun x y h => ?_, ?_⟩)).symm.trans (card_residual G c₁ c₂ g)
  · have e := Sum.inl.inj (congrArg Subtype.val h)
    exact Subtype.ext (Prod.ext (Prod.mk.inj e).1 (Prod.mk.inj (Prod.mk.inj e).2).2)
  · rintro ⟨⟨b, u, r⟩ | i, h, hg⟩
    · exact ⟨⟨(b, r), hg⟩, rfl⟩
    · obtain ⟨α, β, hne⟩ := h
      exact absurd (Subtype.ext (funext fun y : P.N => isEmptyElim y)) hne

/-- **The fibration over the residual fields of the glued manifold:** `V₁ × V₂`, with the residual
variables of the glued state as coordinates, projects to `V_M` with a compatible identification as
section, and its pairing is that of `V_M` plus that of the fibre. -/
theorem exists_fibration :
    ∃ (Φ : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g)
      (π : ∀ g, PairResidual P₁ P₂ g →ₗ[ℝ] ResidualFields P g),
      IsCompatibleIdentification G (residualPairing P₁) (residualPairing P₂) (residualPairing P) Φ ∧
      (∀ g x, π g (Φ g x) = x) ∧
      (∀ g h v w, pairForm (residualPairing P₁) (residualPairing P₂) g h v w =
        residualPairing P g h (π g v) (π h w) + pairForm (residualPairing P₁) (residualPairing P₂)
          g h (v - Φ g (π g v)) (w - Φ h (π h w))) ∧
      ∀ g, Nat.card {x : Bool × _ //
          (gluedVariables c₁ c₂ G Unit).degree (Sum.inl (x.1, (), x.2)) = g} =
        finrank ℝ (ResidualFields P g) + finrank ℝ (LinearMap.ker (π g)) := by
  obtain ⟨⟨C⟩, ⟨E⟩, h⟩ := exists_inverse_of_extension (G := G)
  obtain ⟨Φ, -, hΦ⟩ := (h C E).2
  obtain ⟨π, ⟨hπ, hf⟩, -⟩ := existsUnique_fibration hΦ
  refine ⟨Φ, π, hΦ, hπ, hf, fun g => ?_⟩
  have := finiteDimensional_residualFields P₁ g
  have := finiteDimensional_residualFields P₂ g
  rw [card_residual, ← LinearMap.finrank_range_add_finrank_ker (π g),
    LinearMap.range_eq_top.2 fun x => ⟨Φ g x, hπ g x⟩, finrank_top]

variable {c₁ c₂}

/-- **Every variable of the glued state has exactly one restriction to the pieces.** -/
theorem existsUnique_restriction (x : (gluedVariables c₁ c₂ G ι).Point) :
    ∃! p : Option _ × Option _, IsVariableRestriction G x p.1 p.2 :=
  ⟨(_, _), FieldTheoryResults.BVBFV.isVariableRestriction_variables G x, fun _ h =>
    have e := h.eq (FieldTheoryResults.BVBFV.isVariableRestriction_variables G x)
    Prod.ext e.1 e.2⟩

/-- **The composite fields of the glued manifold are the pairs of such fields on the pieces that
vanish on the seam.** -/
theorem existsUnique_composite (inA : Bool) (I : {I : List ι // I ≠ []}) (q : ℕ)
    (α₁ : sideForms n P₁.N (bif inA then P₁.aPart else P₁.aPartᶜ) q)
    (α₂ : sideForms n P₂.N (bif inA then P₂.aPart else P₂.aPartᶜ) q)
    (h : ∀ s, α₁.1 (G.seam₁ s) = 0 ∧ α₂.1 (G.seam₂ s) = 0) :
    ∃! α : (gluedVariables c₁ c₂ G ι).space (Sum.inr (inA, I, q)),
      IsVariableRestriction G ⟨Sum.inr (inA, I, q), α⟩ (some ⟨Sum.inr (inA, I, q), α₁⟩)
        (some ⟨Sum.inr (inA, I, q), α₂⟩) := by
  have hp : ∀ y, y ∉ (bif inA then P.aPart else P.aPartᶜ) → sumForm α₁.1 α₂.1 (G.outer y) = 0 := by
    intro y hy
    rcases ho : G.outer y with w | w
    · refine α₁.2.2 w fun hw => hy ?_
      cases inA
      · exact fun hy' => hw (G.outer_aPart_left y w ho hy')
      · rw [Bool.cond_true, G.outer_spec.2.2.2.2, mem_preimage, ho]
        exact Or.inl ⟨w, hw, rfl⟩
    · refine α₂.2.2 w fun hw => hy ?_
      cases inA
      · exact fun hy' => hw (G.outer_aPart_right y w ho hy')
      · rw [Bool.cond_true, G.outer_spec.2.2.2.2, mem_preimage, ho]
        exact Or.inr ⟨w, hw, rfl⟩
  refine ⟨(⟨pullback (𝓡 n) (𝓡 n) G.outer (sumForm α₁.1 α₂.1),
    (FurtherNotions.GluedState.isSmoothForm_sumForm α₁.2.1 α₂.2.1).pullback G.outer_spec.1,
    fun y hy => BoundaryKernel.pullback_eq_zero_apply (hp y hy)⟩ : sideForms n P.N _ q),
    ⟨α₁, α₂, rfl, rfl, h, rfl⟩, ?_⟩
  rintro α ⟨β₁, β₂, h₁, h₂, -, hα⟩
  obtain rfl : α₁ = β₁ := eq_of_heq (Sigma.mk.inj (Option.some.inj h₁)).2
  obtain rfl : α₂ = β₂ := eq_of_heq (Sigma.mk.inj (Option.some.inj h₂)).2
  exact Subtype.ext hα

end Variables

/-- **Example:** a segment without `𝔸`-ends glued to one with two.  The first has one class, a
constant `a`, with coordinates of degrees `1` and `-2`, the second one, a one-form `a`, with
coordinates of degrees `0` and `-1`. -/
theorem degree_residual_mixed {gf₁ : GaugeFixing (interval ∅)} {gf₂ : GaugeFixing (interval univ)}
    (c₁ : ResidualBases gf₁) (c₂ : ResidualBases gf₂) :
    (∃ r, (∀ r' : c₁.gaugeData.Res, r' = r) ∧
      (gluedVariables c₁ c₂ mixed Unit).degree (Sum.inl (true, (), Sum.inl r)) = 1 ∧
      (gluedVariables c₁ c₂ mixed Unit).degree (Sum.inl (false, (), Sum.inl r)) = -2) ∧
    ∃ r, (∀ r' : c₂.gaugeData.Res, r' = r) ∧
      (gluedVariables c₁ c₂ mixed Unit).degree (Sum.inl (true, (), Sum.inr r)) = 0 ∧
      (gluedVariables c₁ c₂ mixed Unit).degree (Sum.inl (false, (), Sum.inr r)) = -1 := by
  have h₁ : ∀ p, c₁.rank p = rankA p := fun p => by
    simpa using (finrank_eq_card_basis (c₁.basisA p)).symm.trans (finrank_eq_card_basis (basisA p))
  have h₂ : c₂.rank 0 = 0 := by
    have : Subsingleton ((interval univ).cohomologyA ((0 : Fin 2) : ℕ)) :=
      IntervalForms.subsingleton_cohomology_zero univ_nonempty
    simpa using (finrank_eq_card_basis (c₂.basisA 0)).symm.trans finrank_zero_of_subsingleton
  have h₃ : c₂.rank 1 = 1 := by
    simpa using (finrank_eq_card_basis (c₂.basisA 1)).symm.trans (finrank_eq_card_basis
      (IntervalPropagator.lineBasis _ IntervalPropagator.bijective_classDt_univ))
  refine ⟨⟨⟨0, Fin.cast (h₁ 0).symm (0 : Fin 1)⟩, ?_, rfl, rfl⟩,
    ⟨⟨1, Fin.cast h₃.symm 0⟩, ?_, rfl, rfl⟩⟩
  · rintro ⟨p, i⟩
    fin_cases p
    · exact congrArg (Sigma.mk 0) (Fin.ext (Nat.lt_one_iff.1 (i.2.trans_eq (h₁ 0))))
    · exact (Fin.cast (h₁ 1) i : Fin 0).elim0
  · rintro ⟨p, i⟩
    fin_cases p
    · exact (Fin.cast h₂ i).elim0
    · exact congrArg (Sigma.mk 1) (Fin.ext (Nat.lt_one_iff.1 (i.2.trans_eq h₃)))

/-- On the glued segment the `𝔸`-fields live at the left end, the `𝔹`-fields at the right end. -/
theorem bijective_endValue (I : {I : List Unit // I ≠ []}) :
    Function.Bijective (fun α : (gluedVariables bases bases segGluing Unit).space
      (Sum.inr (true, I, 0)) => (α.1 (Sum.inl 0 : Ends) ![] : ℝ)) ∧
    Function.Bijective fun β : (gluedVariables bases bases segGluing Unit).space
      (Sum.inr (false, I, 0)) => (β.1 (Sum.inr 0 : Ends) ![] : ℝ) := by
  have hz : ∀ {a b : EuclideanSpace ℝ (Fin 0) [⋀^Fin 0]→L[ℝ] ℝ}, a ![] = b ![] → a = b :=
    fun h => ContinuousAlternatingMap.ext fun v => by rw [Subsingleton.elim v ![], h]
  refine ⟨⟨fun α β h => Subtype.ext (funext ?_), fun c => ⟨⟨keepLeft fun _ =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) c, isSmoothForm_points _, ?_⟩, rfl⟩⟩,
    ⟨fun α β h => Subtype.ext (funext ?_), fun c => ⟨⟨keepRight fun _ =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) c, isSmoothForm_points _, ?_⟩, rfl⟩⟩⟩
  · rintro (z | z)
    · obtain rfl : z = 0 := Subsingleton.elim _ _
      exact hz h
    · exact (α.2.2 _ (not_mem_glued z)).trans (β.2.2 _ (not_mem_glued z)).symm
  · rintro (z | z) hy
    · exact absurd (mem_glued z) hy
    · rfl
  · rintro (z | z)
    · exact (α.2.2 _ fun h => h (mem_glued z)).trans (β.2.2 _ fun h => h (mem_glued z)).symm
    · obtain rfl : z = 0 := Subsingleton.elim _ _
      exact hz h
  · rintro (z | z) hy
    · rfl
    · exact absurd (not_mem_glued z) hy

/-! ### Seams of any dimension -/

section AnySeam

open FieldTheoryResults.BVBFV QuantisationTheory.BVBFV SharedLemmasB

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P}
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {c₁ : ResidualBases gf₁} {c₂ : ResidualBases gf₂}

/-- A form has the sum of its degrees at the points as its degree. -/
theorem degree_of_isBlockHomogeneous {k : ℕ} {κ : SeamKernel G k} {deg : Fin k → ℕ}
    (h : IsBlockHomogeneous G κ deg) (hκ : κ.2 ≠ 0) : κ.1 = ∑ r, deg r := by
  have key (φ : PowerVector n k [⋀^Fin κ.1]→L[ℝ] ℝ) (w : Fin κ.1 → PowerVector n k)
      (hφ : φ w ≠ 0) (hw : φ (fun a r => (2 : ℝ) • w a r) = (∏ r, (2 : ℝ) ^ deg r) * φ w) :
      κ.1 = ∑ r, deg r := by
    have h2 : φ (fun a r => (2 : ℝ) • w a r) = 2 ^ κ.1 * φ w :=
      (φ.toMultilinearMap.map_smul_univ (fun _ => (2 : ℝ)) w).trans (by simp)
    rw [h2, Finset.prod_pow_eq_pow_sum] at hw
    exact pow_right_injective₀ two_pos (by norm_num) (mul_right_cancel₀ hφ hw)
  by_contra hne
  refine hκ (Prod.ext (funext fun y => ContinuousAlternatingMap.ext fun w => ?_)
    (funext fun y => ContinuousAlternatingMap.ext fun w => ?_))
  · exact by_contra fun h0 => hne (key _ w h0 (h y (fun _ => 2) w).1)
  · exact by_contra fun h0 => hne (key _ w h0 (h y (fun _ => 2) w).2)

/-- **The form that gives the dependence on seam fields has the complementary degree.** -/
theorem degree_of_isSeamKernelA {ι : Type} {f : List (c₂.gaugeData.variables ι).Point → StateRing}
    {a : List (c₂.gaugeData.variables ι).Point} {k : ℕ} {i : Fin k → ι} {q : Fin k → Fin (n + 1)}
    {K : ℕ} {e : ℤ} {κ : SeamKernel G k} (h : IsSeamKernelA G f a i q K e κ) (hκ : κ.2 ≠ 0) :
    κ.1 = ∑ r, (q r : ℕ) :=
  degree_of_isBlockHomogeneous h.1 hκ

/-- **The contraction depends neither on the kernels nor on the bound for the seam fields.** -/
theorem isCompositeSeamContraction_unique {ι : Type} [Fintype ι]
    {f₁ : List (c₁.gaugeData.variables ι).Point → StateRing}
    {f₂ : List (c₂.gaugeData.variables ι).Point → StateRing}
    {a : List (c₁.gaugeData.variables ι).Point} {c : List (c₂.gaugeData.variables ι).Point}
    {w w' : StateRing} (h : IsCompositeSeamContraction G f₁ f₂ a c w)
    (h' : IsCompositeSeamContraction G f₁ f₂ a c w') : w = w' :=
  h.eq h'

/-- **The states of two pieces have exactly one pairing along the seam**, for all interactions and
gauge fixings. -/
theorem existsUnique_isCompositeSeamPairing {ι : Type} [Fintype ι] (V₁ : Interaction n P₁.M ι)
    (V₂ : Interaction n P₂.M ι) :
    ∃! F, IsCompositeSeamPairing G
      (feynmanState V₁ c₁.gaugeData P₁.orientation P₁.boundaryOrientation)
      (feynmanState V₂ c₂.gaugeData P₂.orientation P₂.boundaryOrientation) F := by
  obtain ⟨F, hF⟩ := exists_isCompositeSeamPairing_feynmanState G c₁ c₂ V₁ V₂
  exact ⟨F, hF, fun _ h => h.eq hF⟩

/-- **The contraction is that of abelian BF theory:** for one component and a seam of positive
dimension its value at a number `ħ` is the contraction of the values of both functionals. -/
theorem hbarValue_contraction {ħ : ℝ} (hħ : ħ ≠ 0) (hn : 1 ≤ n)
    {F₁ : List (c₁.gaugeData.variables Unit).Point → StateRing}
    {F₂ : List (c₂.gaugeData.variables Unit).Point → StateRing} (h : SeamContractible G F₁ F₂)
    {f₁ : List (stateFields P₁).Point → ℂ} {f₂ : List (stateFields P₂).Point → ℂ}
    (h₁ : IsValueAt hħ F₁ f₁) (h₂ : IsValueAt hħ F₂ f₂)
    {a : List (c₁.gaugeData.variables Unit).Point} {c : List (c₂.gaugeData.variables Unit).Point}
    (ha : ∀ x ∈ a, IsPlain x.1) (hc : ∀ x ∈ c, IsPlain x.1) {z : ℂ} {w : StateRing}
    (hz : IsSeamContraction G ħ f₁ f₂ (a.map (plainField c₁)) (c.map (plainField c₂)) z)
    (hw : IsCompositeSeamContraction G F₁ F₂ a c w) : hbarValue hħ w = z :=
  (eq_hbarValue_of_isSeamContraction G hħ hn h h₁ h₂ ha hc hz hw).symm

/-- **The pairing is that of abelian BF theory:** for one component and a seam of positive dimension
its value at a number `ħ` is the pairing of the values of both functionals. -/
theorem hbarValue_pairing {ħ : ℝ} (hħ : ħ ≠ 0) (hn : 1 ≤ n)
    {F₁ : List (c₁.gaugeData.variables Unit).Point → StateRing}
    {F₂ : List (c₂.gaugeData.variables Unit).Point → StateRing} (h : SeamContractible G F₁ F₂)
    {f₁ : List (stateFields P₁).Point → ℂ} {f₂ : List (stateFields P₂).Point → ℂ}
    (h₁ : f₁ ∈ formalFunctions (stateFields P₁) ℂ)
    (h₂ : f₂ ∈ formalFunctions (stateFields P₂) ℂ) (hf₁ : IsValueAt hħ F₁ f₁)
    (hf₂ : IsValueAt hħ F₂ f₂) {F : List (gluedVariables c₁ c₂ G Unit).Point → StateRing}
    {f : List (gluedFields G).Point → ℂ} (hf : IsSeamPairing G ħ f₁ f₂ f)
    (hF : IsCompositeSeamPairing G F₁ F₂ F) {l : List (gluedVariables c₁ c₂ G Unit).Point}
    (hl : ∀ x ∈ l, IsPlain x.1) : hbarValue hħ (F l) = f (l.map (gluedField G c₁ c₂)) :=
  hbarValue_eq_of_isSeamPairing hħ hn h h₁ h₂ hf₁ hf₂ hf hF hl

/-- The variable is no field of several letters on the image of `j`. -/
def IsPrincipalOn {N S ι ρ : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] {s : Set N} {deg : ρ → ℕ} (j : S → N) :
    (compositeSpace n N ι ρ s deg).Point → Prop
  | ⟨Sum.inl _, _⟩ => True
  | ⟨Sum.inr (inA, I, q), α⟩ => I.1.length = 1 ∨
      ∀ y, (show sideForms n N (bif inA then s else sᶜ) q from α).1 (j y) = 0

theorem isPrincipalOn_restriction {ι : Type} {x : (gluedVariables c₁ c₂ G ι).Point}
    {x₁ : Option (c₁.gaugeData.variables ι).Point} {x₂ : Option (c₂.gaugeData.variables ι).Point}
    (h : IsVariableRestriction G x x₁ x₂) :
    (∀ y ∈ x₁, IsPrincipalOn G.seam₁ y) ∧ ∀ y ∈ x₂, IsPrincipalOn G.seam₂ y := by
  obtain ⟨⟨inA, i, r | r⟩ | ⟨inA, I, q⟩, v⟩ := x
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun y hy => by obtain rfl := Option.some.inj hy; trivial,
      fun y hy => absurd hy (Option.not_mem_none y)⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun y hy => absurd hy (Option.not_mem_none y),
      fun y hy => by obtain rfl := Option.some.inj hy; trivial⟩
  · obtain ⟨α₁, α₂, rfl, rfl, h0, -⟩ := h
    exact ⟨fun y hy => by obtain rfl := Option.some.inj hy; exact Or.inr fun s => (h0 s).1,
      fun y hy => by obtain rfl := Option.some.inj hy; exact Or.inr fun s => (h0 s).2⟩

/-- **Gluing does not see the composite fields of the seam:** functionals that agree wherever the
fields of several letters vanish on the seam have the same pairings. -/
theorem isCompositeSeamPairing_congr {ι : Type} [Fintype ι]
    {F₁ F₁' : List (c₁.gaugeData.variables ι).Point → StateRing}
    {F₂ F₂' : List (c₂.gaugeData.variables ι).Point → StateRing}
    (h₁ : ∀ l, (∀ x ∈ l, IsPrincipalOn G.seam₁ x) → F₁ l = F₁' l)
    (h₂ : ∀ l, (∀ x ∈ l, IsPrincipalOn G.seam₂ x) → F₂ l = F₂' l)
    {F : List (gluedVariables c₁ c₂ G ι).Point → StateRing}
    (hF : IsCompositeSeamPairing G F₁ F₂ F) : IsCompositeSeamPairing G F₁' F₂' F := by
  have key : ∀ {a : List (c₁.gaugeData.variables ι).Point}
      {c : List (c₂.gaugeData.variables ι).Point} {w : StateRing},
      (∀ x ∈ a, IsPrincipalOn G.seam₁ x) → (∀ x ∈ c, IsPrincipalOn G.seam₂ x) →
        IsCompositeSeamContraction G F₁ F₂ a c w → IsCompositeSeamContraction G F₁' F₂' a c w := by
    intro a c w ha hc h K
    have e₁ : ∀ {k : ℕ} (i : Fin k → ι) (q : Fin k → Fin (n + 1))
        (β : ∀ r, formsOn P₁ (range G.seam₁) (q r : ℕ)),
        F₁' (List.ofFn (fun r => seamVariableB G (i r) (β r)) ++ a) =
          F₁ (List.ofFn (fun r => seamVariableB G (i r) (β r)) ++ a) := fun i q β =>
      (h₁ _ fun x hx => (List.mem_append.1 hx).elim (fun hx => by
        obtain ⟨r, rfl⟩ := (List.mem_ofFn' _ _).1 hx
        exact Or.inl rfl) (ha x)).symm
    have e₂ : ∀ {k : ℕ} (i : Fin k → ι) (q : Fin k → Fin (n + 1))
        (α : ∀ r, formsOn P₂ (range G.seam₂) (n - (q r : ℕ))),
        F₂' (List.ofFn (fun r => seamVariableA G (i r) (α r)) ++ c) =
          F₂ (List.ofFn (fun r => seamVariableA G (i r) (α r)) ++ c) := fun i q α =>
      (h₂ _ fun x hx => (List.mem_append.1 hx).elim (fun hx => by
        obtain ⟨r, rfl⟩ := (List.mem_ofFn' _ _).1 hx
        exact Or.inl rfl) (hc x)).symm
    obtain ⟨m, κ₁, κ₂, hm, hκ, hi, hw⟩ := h K
    refine ⟨m, κ₁, κ₂, fun k hk K' hK i q β => ?_, fun k hk i q K' hK e => ⟨⟨(hκ k hk i q K' hK
      e).1.1, fun β => ?_⟩, (hκ k hk i q K' hK e).2.1, fun α => ?_⟩, hi, hw⟩
    · rw [e₁]
      exact hm k hk K' hK i q β
    · rw [e₁]
      exact (hκ k hk i q K' hK e).1.2 β
    · rw [e₂]
      exact (hκ k hk i q K' hK e).2.2 α
  obtain ⟨hf, r₁, r₂, hr, h⟩ := hF
  have hp₁ : ∀ l : List (gluedVariables c₁ c₂ G ι).Point, ∀ y ∈ l.filterMap r₁,
      IsPrincipalOn G.seam₁ y := fun l y hy => by
    obtain ⟨x, -, hx⟩ := List.mem_filterMap.1 hy
    exact (isPrincipalOn_restriction (hr x)).1 y hx
  have hp₂ : ∀ l : List (gluedVariables c₁ c₂ G ι).Point, ∀ y ∈ l.filterMap r₂,
      IsPrincipalOn G.seam₂ y := fun l y hy => by
    obtain ⟨x, -, hx⟩ := List.mem_filterMap.1 hy
    exact (isPrincipalOn_restriction (hr x)).2 y hx
  refine ⟨hf, r₁, r₂, hr, fun l => ?_⟩
  obtain ⟨w, hw, hz⟩ := h l
  exact ⟨w, fun s hs hs' => key (hp₁ _) (hp₂ _) (hw s hs hs'), hz⟩

end AnySeam

/-! ### The states of two segments -/

section TwoSegments

open QuantisationTheory.BVBFV.SegmentGluing

theorem segmentSeries_bases : segmentSeries bases bases = segmentState bases := by
  have := isEmpty_res bases
  funext l
  refine congrArg (segmentState bases) ((List.map_congr_left fun x _ => ?_).trans (List.map_id l))
  obtain ⟨⟨i, j, r⟩ | a, v⟩ := x
  · exact isEmptyElim r
  · rfl

theorem gluedPart_seg : gluedPart seg seg = seg := by
  ext (z | z)
  · exact ⟨fun _ => ⟨z, rfl⟩, fun _ => mem_glued z⟩
  · exact ⟨fun h => (not_mem_glued z h).elim, fun h => (inr_not_mem_seg z h).elim⟩

/-- **Example:** the pairing of the states of two segments without interaction is on one `𝔸`-field
and one `𝔹`-field `-i/ħ` times the product of their values at the left and at the right end. -/
theorem pairing_segments {F : List Glued → StateRing}
    (hF : IsCompositeSeamPairing segGluing (segmentState bases) (segmentState bases) F)
    (α : sideForms 0 (interval (gluedPart seg seg)).N (gluedPart seg seg) 0)
    (β : sideForms 0 (interval (gluedPart seg seg)).N (gluedPart seg seg)ᶜ 0) :
    PowerSeries.coeff 0 (F [⟨Sum.inr (true, ⟨[()], List.cons_ne_nil _ _⟩, 0), α⟩,
        ⟨Sum.inr (false, ⟨[()], List.cons_ne_nil _ _⟩, 0), β⟩]) =
      hbarMonomial (-Complex.I * ((α.1 (Sum.inl 0 : Ends) ![] : ℂ) *
        (β.1 (Sum.inr 0 : Ends) ![] : ℂ))) (-1) := by
  have : Subsingleton segGluing.S := inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))
  rw [← segmentSeries_bases] at hF
  exact coeff_pairing_pair bases bases bases segGluing (y := (0 : EuclideanSpace ℝ (Fin 0)))
    rfl rfl (frameSign_seam _) rfl rfl gluedPart_seg hF α β

end TwoSegments

end BVBFV.SeamPairingSanity

/-! ### Any field shift -/

namespace Supplements.SeamPairing

open BVBFV

section Shift

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} (c₁ : ResidualBases gf₁) (c₂ : ResidualBases gf₂)
  (ι : Type)

/-- The number of letters `𝔸` of a variable less that of its letters `𝔹`. -/
def charge : (gluedVariables c₁ c₂ G ι).Index → ℤ
  | Sum.inl z => if z.1 then 1 else -1
  | Sum.inr c => (if c.1 then 1 else -1) * c.2.1.1.length

/-- The variables of the glued state of `BF` theory with the field shift `k`: the same vector
spaces, the degrees moved by `k - 1` for each letter `𝔸` and by `1 - k` for each letter `𝔹`. -/
def shiftedVariables (k : ℤ) : GradedSpace :=
  { gluedVariables c₁ c₂ G ι with
    degree := fun i => (gluedVariables c₁ c₂ G ι).degree i + (k - 1) * charge G c₁ c₂ ι i }

/-- **Any field shift:** with the degrees moved by `k - 1` for each letter the variables are those
of `BF` theory with the shift `k`, in which `𝔸` has the degree `k` and `𝔹` the degree `d - k - 1`.
The coordinate of a class of degree `p` has the degree `k - p` and its partner the degree
`p - k - 1`; a boundary field of form degree `q` has the degree `k - q` or `d - k - 1 - q`, and the
composite of a word of `m` letters `m` times the degree of a letter less `(m - 1) (d - 1) + q`.
For `k = 1` nothing is moved. -/
theorem degree_shiftedVariables (k : ℤ) :
    (∀ i r, (shiftedVariables G c₁ c₂ ι k).degree (Sum.inl (true, i, r)) =
        k - (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg r : ℕ) ∧
      (shiftedVariables G c₁ c₂ ι k).degree (Sum.inl (false, i, r)) =
        (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg r : ℕ) - k - 1) ∧
    (∀ (I : {I : List ι // I ≠ []}) (q : ℕ),
      (shiftedVariables G c₁ c₂ ι k).degree (Sum.inr (true, I, q)) =
        I.1.length * k - (I.1.length - 1) * n - q ∧
      (shiftedVariables G c₁ c₂ ι k).degree (Sum.inr (false, I, q)) =
        I.1.length * ((n + 1 : ℕ) - k - 1) - (I.1.length - 1) * n - q) ∧
    shiftedVariables G c₁ c₂ ι 1 = gluedVariables c₁ c₂ G ι := by
  refine ⟨fun i r => ⟨?_, ?_⟩, fun I q => ⟨?_, ?_⟩, ?_⟩
  · change 1 - _ + (k - 1) * 1 = _
    ring
  · change _ - 2 + (k - 1) * -1 = _
    ring
  · change compositeDegree n true I.1.length - (q : ℤ) + (k - 1) * (1 * I.1.length) = _
    simp only [compositeDegree, if_true]
    ring
  · change compositeDegree n false I.1.length - (q : ℤ) + (k - 1) * (-1 * I.1.length) = _
    simp only [compositeDegree, Bool.false_eq_true, if_false]
    push_cast
    ring
  · simp [shiftedVariables]

end Shift

end Supplements.SeamPairing

end
