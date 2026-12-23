/-
Tests for the integrals over moduli spaces and for the operators μ on instanton homology.
-/
import Canon.Lemmas.InstantonFloer.Admissible.ConstantTrajectories
import Canon.Lemmas.InstantonFloer.Admissible.IntegralFormulas
import Canon.Lemmas.InstantonFloer.Admissible.MapOperator
import Canon.Lemmas.InstantonFloer.Admissible.OperatorLaws
import Canon.Lemmas.InstantonFloer.Admissible.SignedIntegral
import Canon.Lemmas.InstantonFloer.Admissible.SurfaceValue
import Canon.Lemmas.InstantonFloer.Admissible.TorusClasses
import Canon.Lemmas.InstantonFloer.ClosedModels
import Canon.Lemmas.FurtherNotions.InstantonFloer.PathOrientations
import Canon.Lemmas.FurtherNotions.InstantonFloer.TrajectorySigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.ModuliIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.TorusValue
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.Turn
import Canon.Lemmas.Supplements.InstantonKnot.SurfaceValues
import Canon.Lemmas.Links5.SuturedClosure.DualMap

/-!
# Tests for the operators `μ`

Over open sets of `ℝᵏ` the integral through signed pieces is the Lebesgue integral.  The integral of
a form over a moduli space is unique and linear in the form.  In dimension zero it is the sum of the
values at the points, and in dimension one the sum of the integrals along the trajectories, each
with its sign.

Closed surfaces with two sides are fibres of maps to the circle, and the operator of a surface does
not depend on the map.  On the flat three-torus the operators of surfaces vanish, and that of a
point has the square `4` and the simple eigenvalue `2`.  On the product of a surface of genus two
with the circle the operators of the surface and of a point have the six common eigenvalues of
Muñoz.  The class `1` of degree zero gives the identity, and an automorphism of the homology
multiplies the operators of surfaces by `i`, as they have the degree `-2` modulo eight.

The laws for all data take an oriented frame of the manifold.  Closed connected oriented
three-manifolds have one by `FurtherProofs.SurgeryFrame.nonempty_orientedFrame`.
-/

noncomputable section

namespace InstantonFloer.Admissible

open scoped Manifold ContDiff
open Set Module MeasureTheory
open InstantonWeb
open OrientationData (mem_trajectories_zero_iff)
open FurtherProofs.InstantonKnot.Official (eq_tsum_of_isModuliIntegral eq_of_isFrameSign
  eq_of_isModuliIntegral)

namespace OperatorsSanity

/-! ### Values of the general constructions -/

/-- Value. The integral over a moduli space is one through signed pieces.  Over an open set of `ℝᵏ`
with its standard orientation such an integral of `f` times the volume form is the Lebesgue integral
of `f`, and there is none if `f` is not integrable. -/
theorem isModuliIntegral_open :
    (∀ {k : ℕ} {U : Set (EuclideanSpace ℝ (Fin k))}, IsOpen U →
      ∀ {f : EuclideanSpace ℝ (Fin k) → ℝ} {r : ℝ},
        (IsSignedIntegral U (IsOrientedPiece U)
          (fun p v => f p * (EuclideanSpace.basisFun (Fin k) ℝ).toBasis.det v) r ↔
            IntegrableOn f U ∧ r = ∫ p in U, f p)) ∧
      ∀ {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
        [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {w : Set M} {a : FloerData o w}
        (d : OrientationData a) (x y : a.CriticalClass) {k : ℕ} (Ω : TrajectoryForm a.atlas k)
        (r : ℝ), d.IsModuliIntegral x y Ω r ↔
          IsSignedIntegral (d.trajectories x y k) (d.IsParametrisation x y)
            (fun B v => Ω B v) r :=
  ⟨fun hU => isSignedIntegral_iff hU, fun _ _ _ _ _ _ => .rfl⟩

/-- Value. The operators `μ` are those whose entries are the integrals of the classes.  The operator
with the entries of a matrix is that of the matrix, and the one without entries is zero. -/
theorem mu_entries :
    (∀ {G : Type} [Finite G] (A : Matrix G G ℝ) (x y : G),
      operatorOfEntries (fun x y r => r = A x y) (Finsupp.single x 1) y = A x y) ∧
      (∀ {G : Type}, operatorOfEntries (fun (_ _ : G) _ => False) = 0) ∧
      ∀ {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
        [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
        {w : Set M} {a : FloerData o w} (d : OrientationData a),
        (∀ R, d.mu R = d.inducedMap (operatorOfEntries fun x y =>
          d.IsClassIntegral x y (IsSurfaceClassValue a.metric (d.rep x).bundle o R))) ∧
        d.muPoint = d.inducedMap (operatorOfEntries fun x y =>
          d.IsClassIntegral x y (IsPointClassValue a.metric (d.rep x).bundle o)) := by
  refine ⟨fun {G} _ A x y => ?_, fun {G} => Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_,
    fun d => ⟨fun _ => rfl, rfl⟩⟩
  · classical
    have := Fintype.ofFinite G
    simp [operatorOfEntries, operatorOfMatrix, finsum_eq_sum_of_fintype, Finsupp.single_apply]
  · simp [operatorOfEntries, operatorOfMatrix]

/-! ### Integrals over moduli spaces -/

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {w : Set M} {a : FloerData o w} {d : OrientationData a}
  {x y : a.CriticalClass} {k : ℕ} {Ω Ω' : TrajectoryForm a.atlas k} {r r' : ℝ}

/-- A multiple of a form has the multiple of its integral. -/
theorem isModuliIntegral_smul (h : d.IsModuliIntegral x y Ω r) (c : ℝ) :
    d.IsModuliIntegral x y (fun B => c • Ω B) (c * r) := by
  obtain ⟨V, K, φ, v, σ, h1, h2, h3, h4, rfl⟩ := h
  have e (n) (s) : (σ n s * (c • Ω (φ n s)) (v n s) : ℝ) = c * (σ n s * Ω (φ n s) (v n s)) :=
    mul_left_comm ..
  refine ⟨V, K, φ, v, σ, h1, h2, fun n => ?_, ?_, ?_⟩
  · simp only [e]
    exact Integrable.const_mul (h3 n) c
  · simpa only [e, abs_mul, integral_const_mul] using h4.mul_left |c|
  · simp only [e, integral_const_mul, tsum_mul_left]

/-- Over an empty moduli space the integral is zero. -/
theorem isModuliIntegral_of_eq_empty (h : d.trajectories x y k = ∅) :
    d.IsModuliIntegral x y Ω r ↔ r = 0 :=
  OrientationData.isModuliIntegral_iff_of_eq_empty h

/-- If the trajectories of index one are the translates of one, of the sign `σ`, then the integral
of a one-form is `σ` times its integral along the trajectory. -/
theorem isModuliIntegral_line {B : ℝ → FrameOneForm a.atlas} {σ : ℤ}
    (hB : B ∈ d.trajectories x y 1) (hσ : ∀ c, d.IsTrajectorySign x y (fun t => B (t + c)) σ)
    (hu : ∀ C ∈ d.trajectories x y 1, ∃! c : ℝ, (fun t => B (t + c)) = C)
    {Ω : TrajectoryForm a.atlas 1} (hi : Integrable fun c =>
      Ω (fun t => B (t + c)) fun _ => OrientationData.velocity fun t => B (t + c)) :
    d.IsModuliIntegral x y Ω (σ * ∫ c, Ω (fun t => B (t + c)) fun _ =>
      OrientationData.velocity fun t => B (t + c)) := by
  have h := OrientationData.isModuliIntegral_one (ι := Unit) (B := fun _ => B) (σ := fun _ => σ)
    (fun _ => hB) (fun _ => hσ) (fun C hC => ?_) (fun _ => hi) (hasSum_fintype _).summable
  · rwa [tsum_fintype, Fintype.sum_unique] at h
  · obtain ⟨c, hc, h1⟩ := hu C hC
    exact ⟨((), c), hc, fun p hp => Prod.ext rfl (h1 p.2 hp)⟩

section Closed

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

/-- The integral is unique. -/
theorem isModuliIntegral_unique (h : d.IsModuliIntegral x y Ω r)
    (h' : d.IsModuliIntegral x y Ω r') : r = r' :=
  eq_of_isModuliIntegral (fun _ _ _ _ => rfl) h h'

/-- The integral of a sum is the sum of the integrals. -/
theorem isModuliIntegral_add (h : d.IsModuliIntegral x y Ω r) (h' : d.IsModuliIntegral x y Ω' r') :
    d.IsModuliIntegral x y (fun B => Ω B + Ω' B) (r + r') := by
  obtain ⟨V, K, φ, v, σ, h1, h2, h3, h4, rfl⟩ := h
  obtain ⟨h3', h4', rfl⟩ := eq_tsum_of_isModuliIntegral (fun _ _ _ _ => rfl) h' h1 h2
  have e (n) (s) : (σ n s * (Ω (φ n s) + Ω' (φ n s)) (v n s) : ℝ) =
      σ n s * Ω (φ n s) (v n s) + σ n s * Ω' (φ n s) (v n s) := mul_add ..
  have hs {g : ℕ → EuclideanSpace ℝ (Fin k) → ℝ} (hs : Summable fun n => ∫ s in K n, |g n s|) :
      Summable fun n => ∫ s in K n, g n s :=
    hs.of_norm_bounded fun n => norm_integral_le_integral_norm (g n)
  refine ⟨V, K, φ, v, σ, h1, h2, fun n => ?_, ?_, ?_⟩
  · simp only [e]
    exact Integrable.add (h3 n) (h3' n)
  · simp only [e]
    refine (h4.add h4').of_nonneg_of_le (fun n => integral_nonneg fun s => abs_nonneg _) fun n => ?_
    rw [← integral_add (h3 n).abs (h3' n).abs]
    exact integral_mono (Integrable.add (h3 n) (h3' n)).abs ((h3 n).abs.add (h3' n).abs)
      fun s => abs_add_le _ _
  · simp only [e]
    rw [← (hs h4).tsum_add (hs h4')]
    exact tsum_congr fun n => (integral_add (h3 n) (h3' n)).symm

/-- The moduli space of dimension zero from a generator to itself is one positive point. -/
theorem isModuliIntegral_self {Ω : TrajectoryForm a.atlas 0} :
    d.IsModuliIntegral x x Ω r ↔ r = Ω (fun _ => (d.rep x).form) ![] := by
  have h : d.IsModuliIntegral x x Ω (Ω (fun _ => (d.rep x).form) ![]) := by
    have h := OrientationData.isModuliIntegral_zero (d := d) (x := x) (y := x) (ι := Unit)
      (B := fun _ _ => (d.rep x).form) (σ := fun _ => 1) (Function.injective_of_subsingleton _)
      (Set.ext fun B => by
        rw [mem_trajectories_zero_iff]
        simp)
      (fun _ => OrientationData.isFrameSign_const) (Ω := Ω) (hasSum_fintype _).summable
    rwa [tsum_fintype, Fintype.sum_unique, Int.cast_one, one_mul] at h
  exact ⟨fun h' => isModuliIntegral_unique h' h, fun e => e ▸ h⟩

omit [T2Space M] [CompactSpace M] in
/-- That between two generators is empty. -/
theorem isModuliIntegral_of_ne (hxy : x ≠ y) {Ω : TrajectoryForm a.atlas 0} :
    d.IsModuliIntegral x y Ω r ↔ r = 0 :=
  isModuliIntegral_of_eq_empty (eq_empty_of_forall_notMem fun _ h =>
    hxy (mem_trajectories_zero_iff.1 h).1)

/-- The class of degree zero with the constant value `c` has the integral `c` from a generator to
itself, and the integral zero to any other generator. -/
theorem isClassIntegral_const [DecidableEq a.CriticalClass] {c : ℝ} :
    d.IsClassIntegral x y (k := 0) (fun _ _ f => f = c) r ↔ r = if x = y then c else 0 := by
  have h (Ω : TrajectoryForm a.atlas 0) (hΩ : ∀ B, Ω B ![] = c) :
      d.IsModuliIntegral x y Ω r ↔ r = if x = y then c else 0 := by
    split_ifs with h
    · exact h ▸ isModuliIntegral_self.trans (by rw [hΩ])
    · exact isModuliIntegral_of_ne h
  exact ⟨fun ⟨Ω, hΩ, hr⟩ => (h Ω fun B => hΩ B _ _ rfl).1 hr, fun hr =>
    ⟨fun _ => AlternatingMap.constOfIsEmpty ℝ _ _ c, fun _ _ _ h => h.symm,
      (h _ fun _ => rfl).2 hr⟩⟩

/-- **The cap product with the class `1`** of degree zero is the identity. -/
theorem capOperator_one : d.capOperator (k := 0) (fun _ _ _ f => f = 1) = LinearMap.id := by
  classical
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  have h (y) : (if h : ∃ r, d.IsClassIntegral x y (k := 0) (fun _ _ f => f = 1) r then
      (h.choose : ℂ) else 0) = if x = y then 1 else 0 := by
    rw [dif_pos ⟨_, isClassIntegral_const.2 rfl⟩, isClassIntegral_const.1 (Exists.choose_spec _)]
    split_ifs <;> simp
  simp only [OrientationData.capOperator, operatorOfEntries, operatorOfMatrix, h,
    LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.linearCombination_single, one_smul,
    LinearMap.id_apply]
  rw [finsum_eq_single _ x fun y hy => by simp [hy.symm], if_pos rfl]

end Closed

/-! ### The flat three-torus -/

section Values

variable {a : FloerData (Manifold.FlatTorus.orientation 3) GaugeAnalysis.TwistedTorus.dualCircle}
  (d : OrientationData a)

/-- The values on the flat three-torus, for all data. -/
theorem values_torus : finrank ℂ d.homology = 2 ∧
    (∀ θ, FurtherProofs.PropertyP.IsCircleMap θ → (d.muOfMap θ : End ℂ d.homology) = 0) ∧
      (∀ x, d.muPoint (d.muPoint x) = (4 : ℂ) • x) ∧
        finrank ℂ ↥(End.maxGenEigenspace (d.muPoint : End ℂ d.homology) 2) = 1 := by
  refine FurtherProofs.InstantonKnot.values_flatTorus
    GaugeAnalysis.TwistedTorus.isTransverseCurve_dualCircle ?_ d
  have h := TorusModel.dualCircle_inter_crossTorus
  exact (congrArg ncard h).trans (ncard_singleton _) ▸ odd_one

/-- Value. The operators of surfaces in the flat three-torus vanish. -/
theorem mu_torus (R : FibreSurface (𝓡 3) (Manifold.FlatTorus 3)) : d.mu R = 0 :=
  (values_torus d).2.1 R.map ⟨R.2.2.1, R.2.2.2.1⟩

/-- Value. The operator of a point has the square `4`, and the simple eigenvalue `2`. -/
theorem muPoint_torus : (∀ x, d.muPoint (d.muPoint x) = (4 : ℂ) • x) ∧
    finrank ℂ ↥(End.maxGenEigenspace (d.muPoint : End ℂ d.homology) 2) = 1 :=
  (values_torus d).2.2

/-- The flat three-torus has data, and so such operators. -/
theorem exists_muPoint_torus :
    ∃ (a : FloerData (Manifold.FlatTorus.orientation 3) GaugeAnalysis.TwistedTorus.dualCircle)
      (d : OrientationData a), d.muPoint ≠ 0 := by
  obtain ⟨d⟩ := FurtherProofs.InstantonKnot.nonempty_orientationData Closed.torusModel
    (TorusModel.data TorusModel.isGood)
  refine ⟨_, d, fun h => ?_⟩
  have h1 := (values_torus d).1
  have h2 : ∀ x : d.homology, x = 0 := fun x => by
    have h3 := (muPoint_torus d).1 x
    rw [h, LinearMap.zero_apply] at h3
    exact (smul_eq_zero.1 h3.symm).resolve_left (by norm_num)
  have := subsingleton_of_forall_eq 0 h2
  rw [finrank_zero_of_subsingleton] at h1
  norm_num at h1

end Values

/-- Value. On the flat three-torus the moduli space of dimension zero from a generator to itself is
one positive point.  The integral of a form is its value there, and the class of degree zero with
the constant value `c` has the integral `c`. -/
theorem isClassIntegral_torus :
    ∃ (a : FloerData (Manifold.FlatTorus.orientation 3) GaugeAnalysis.TwistedTorus.dualCircle)
      (d : OrientationData a) (x : a.CriticalClass),
      (∀ B ∈ d.trajectories x x 0, ∀ (v : Fin 0 → FramePairPath a.atlas) (σ : ℤ),
        d.IsFrameSign x x B v σ → σ = 1) ∧
      (∀ (Ω : TrajectoryForm a.atlas 0) (r : ℝ),
        d.IsModuliIntegral x x Ω r ↔ r = Ω (fun _ => (d.rep x).form) ![]) ∧
      ∀ c r : ℝ, d.IsClassIntegral x x (k := 0) (fun _ _ f => f = c) r ↔ r = c := by
  classical
  obtain ⟨d⟩ := FurtherProofs.InstantonKnot.nonempty_orientationData Closed.torusModel
    (TorusModel.data TorusModel.isGood)
  have ⟨x⟩ : Nonempty (TorusModel.data TorusModel.isGood).CriticalClass :=
    ⟨Quot.mk _ (TorusModel.criticalPoint TorusModel.isGood true)⟩
  refine ⟨_, d, x, fun B hB v σ hσ => ?_, fun Ω r => isModuliIntegral_self,
    fun c r => isClassIntegral_const.trans (by rw [if_pos rfl])⟩
  obtain ⟨-, rfl⟩ := mem_trajectories_zero_iff.1 hB
  exact eq_of_isFrameSign (Subsingleton.elim v ![] ▸ hσ) OrientationData.isFrameSign_const

/-! ### Surfaces of genus two -/

/-- Value. In the product of a surface of genus two with the circle the operator of the surface has
a square that is not zero. -/
theorem exists_mu_mu_ne_zero :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (_ : T2Space M) (_ : CompactSpace M)
      (o : Manifold.Orientation (𝓡 3) M) (w : Set M) (R : FibreSurface (𝓡 3) M),
      Surface.IsOfType R.carrier 2 0 0 ∧ MeetsOddly R w ∧
        (∃ a : FloerData o w, Nonempty (OrientationData a)) ∧
          ∀ (a : FloerData o w) (d : OrientationData a), d.mu R ∘ₗ d.mu R ≠ 0 :=
  exists_mu_comp_mu_ne_zero

/-- **The operator of a surface follows the trajectories**: for some surface of genus two it has an
entry from `x` to `y` that is not zero, and no trajectories of index two run from `y` to `x`. -/
theorem exists_capOperator_ne_zero :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (_ : T2Space M) (_ : CompactSpace M)
      (o : Manifold.Orientation (𝓡 3) M) (w : Set M) (R : FibreSurface (𝓡 3) M) (a : FloerData o w)
      (d : OrientationData a) (x y : a.CriticalClass),
      d.capOperator (fun x => IsSurfaceClassValue a.metric (d.rep x).bundle o R)
          (Finsupp.single x 1) y ≠ 0 ∧ d.trajectories y x 2 = ∅ := by
  obtain ⟨M, _, _, _, _, _, o, w, R, -, -, ⟨a, ⟨d⟩⟩, h⟩ := exists_mu_comp_mu_ne_zero
  have h1 : d.capOperator (fun x => IsSurfaceClassValue a.metric (d.rep x).bundle o R) ≠ 0 :=
    fun h0 => h a d (by
      have h1 : d.mu R = 0 := by
        rw [OrientationData.mu, h0, OrientationData.inducedMap, inducedEndomorphism]
        split_ifs with h2
        · exact Submodule.linearMap_qext _ (LinearMap.ext fun z => congrArg _ (Subtype.ext rfl))
        · rfl
      rw [h1, LinearMap.zero_comp])
  obtain ⟨x, y, hxy⟩ : ∃ x y, d.capOperator (fun x =>
      IsSurfaceClassValue a.metric (d.rep x).bundle o R) (Finsupp.single x 1) y ≠ 0 := by
    by_contra! h2
    exact h1 (Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext (h2 x)))
  obtain ⟨δ, hδ⟩ := d.exists_degree_eq_sub a.isAdmissible.choose_spec.1
  refine ⟨M, _, _, inferInstance, inferInstance, inferInstance, o, w, R, a, d, x, y, hxy,
    not_nonempty_iff_eq_empty.1 fun h2 => ?_⟩
  have h3 := hδ x y 2 (nonempty_iff_ne_empty.2 fun h3 => hxy ?_)
  · have h4 := hδ y x 2 h2
    rw [h3, sub_sub, eq_sub_iff_add_eq, add_eq_left] at h4
    exact absurd h4 (by decide)
  · have := a.finite_criticalClass
    rw [OrientationData.capOperator, operatorOfEntries,
      FurtherProofs.AdmissibleFloer.operatorOfMatrix_single_apply, one_mul]
    split_ifs with h4
    · obtain ⟨Ω, -, h5⟩ := h4.choose_spec
      rw [(isModuliIntegral_of_eq_empty h3).1 h5, Complex.ofReal_zero]
    · rfl

private theorem two_smul_eq_sum {U : Type*} [AddCommGroup U] [Module ℝ U] (v : Fin 2 → U)
    (j : Fin 2) : (2 : ℝ) • v j = ∑ i, Matrix.diagonal (fun _ => (2 : ℝ)) i j • v i := by
  fin_cases j <;> simp

/-- **An integral that is not zero**: for some data there is a two-form on the connections whose
integral over a moduli space of dimension two is one number alone, and not zero.  The double of a
basis of the tangent space there has its sign. -/
theorem exists_isModuliIntegral_ne_zero :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M) (w : Set M) (a : FloerData o w)
      (d : OrientationData a) (x y : a.CriticalClass) (Ω : TrajectoryForm a.atlas 2) (r : ℝ),
      (∀ B (v : Fin 2 → FramePairPath a.atlas) σ, d.IsFrameSign x y B v σ →
        d.IsFrameSign x y B (fun j => (2 : ℝ) • v j) σ) ∧
      r ≠ 0 ∧ ∀ s, d.IsModuliIntegral x y Ω s ↔ s = r := by
  obtain ⟨M, _, _, _, _, _, o, w, R, a, d, x, y, h, -⟩ := exists_capOperator_ne_zero
  have := a.finite_criticalClass
  rw [OrientationData.capOperator, operatorOfEntries,
    FurtherProofs.AdmissibleFloer.operatorOfMatrix_single_apply, one_mul] at h
  split_ifs at h with h1
  · obtain ⟨Ω, -, h2⟩ := h1.choose_spec
    refine ⟨M, _, _, inferInstance, o, w, a, d, x, y, Ω, _, fun B v σ hσ => ?_,
      fun h3 => h (congrArg _ h3), fun s => ⟨fun h3 => isModuliIntegral_unique h3 h2,
        fun h3 => h3 ▸ h2⟩⟩
    exact (isFrameSign_iff_of_basis (L := Matrix.diagonal fun _ => 2) (by simp)
      (two_smul_eq_sum v) hσ).2 (by simp)
  · exact absurd rfl h

/-! ### Laws, for all data -/

section Laws

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {w : Set M} {a : FloerData o w} (d : OrientationData a) (e : Nonempty (Closed.OrientedFrame o))

include e

omit [T2Space M] [CompactSpace M] in
private theorem inducedMap_mk {E : a.CriticalClass → a.CriticalClass → ℝ → Prop}
    (hE : ∀ x y, ∃! r, E x y r)
    (hc : d.differential ∘ₗ operatorOfEntries E = operatorOfEntries E ∘ₗ d.differential) :
    ∃ n : a.CriticalClass → a.CriticalClass → ℝ, (∀ x y r, E x y r ↔ r = n x y) ∧
      ∀ z : LinearMap.ker d.differential, ∃ z' : LinearMap.ker d.differential,
        (∀ y, z'.1 y = z.1.sum fun x c => c * n x y) ∧
          d.inducedMap (operatorOfEntries E) (Submodule.Quotient.mk z) =
            Submodule.Quotient.mk z' := by
  choose n hn hu using hE
  have : Finite a.CriticalClass := inferInstanceAs (Finite (d.slice e).Generator)
  have hE (x y r) : E x y r ↔ r = n x y := ⟨hu x y r, fun h => h ▸ hn x y⟩
  obtain rfl : E = fun x y r => r = n x y :=
    funext fun x => funext fun y => funext fun r => propext (hE x y r)
  refine ⟨n, hE, fun z => ⟨⟨_, FurtherProofs.AdmissibleFloer.mem_ker_of_comp_eq hc z z.2⟩,
    fun y => ?_, ?_⟩⟩
  · have h := mu_entries.1 n
    show operatorOfEntries _ z.1 y = _
    conv_lhs => rw [← z.1.sum_single]
    simp only [Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← h, ← smul_eq_mul, ← Finsupp.smul_apply, ← map_smul, Finsupp.smul_single_one]
  · rw [OrientationData.inducedMap, FurtherProofs.AdmissibleFloer.inducedEndomorphism_eq hc]
    rfl

/-- The operator of a surface multiplies the class of a cycle with the matrix whose entries are the
integrals of its class.  They exist and are unique, and the result is a cycle. -/
theorem mu_mk (R : FibreSurface (𝓡 3) M) : ∃ n : a.CriticalClass → a.CriticalClass → ℝ,
    (∀ x y r, d.IsClassIntegral x y (IsSurfaceClassValue a.metric (d.rep x).bundle o R) r ↔
      r = n x y) ∧
      ∀ z : LinearMap.ker d.differential, ∃ z' : LinearMap.ker d.differential,
        (∀ y, z'.1 y = z.1.sum fun x c => c * n x y) ∧
          d.mu R (Submodule.Quotient.mk z) = Submodule.Quotient.mk z' :=
  inducedMap_mk d e (fun x y => d.existsUnique_surfaceIntegral e x y R) (d.comp_surfaceOperator e R)

/-- So does the operator of a point. -/
theorem muPoint_mk : ∃ n : a.CriticalClass → a.CriticalClass → ℝ,
    (∀ x y r, d.IsClassIntegral x y (IsPointClassValue a.metric (d.rep x).bundle o) r ↔
      r = n x y) ∧
      ∀ z : LinearMap.ker d.differential, ∃ z' : LinearMap.ker d.differential,
        (∀ y, z'.1 y = z.1.sum fun x c => c * n x y) ∧
          d.muPoint (Submodule.Quotient.mk z) = Submodule.Quotient.mk z' :=
  inducedMap_mk d e (fun x y => d.existsUnique_pointIntegral e x y) (d.comp_pointOperator e)

/-- The operator of a surface depends additively on its class. -/
theorem mu_add {R R' S : FibreSurface (𝓡 3) M} (h : ∀ p, S.map p = R.map p * R'.map p) :
    d.mu S = d.mu R + d.mu R' :=
  d.mu_add e h

/-- The operators commute. -/
theorem commute_mu (R R' : FibreSurface (𝓡 3) M) :
    Commute (d.mu R : End ℂ d.homology) (d.mu R') ∧
      Commute (d.mu R : End ℂ d.homology) d.muPoint :=
  ⟨d.commute_mu e R R', d.commute_muPoint e R⟩

omit e in
/-- **Degrees modulo eight**: the operators of surfaces have the degree `-2` and that of a point has
the degree `-4`.  So an automorphism of the homology multiplies them by `i` and by `-1`, and the
eigenspaces for `l` and `i l` are isomorphic. -/
theorem exists_turn : ∃ T : d.homology ≃ₗ[ℂ] d.homology,
    (∀ R x, T (d.mu R x) = Complex.I • d.mu R (T x)) ∧ ∀ x, T (d.muPoint x) = -d.muPoint (T x) := by
  obtain ⟨δ, hδ⟩ := d.exists_degree_eq_sub a.isAdmissible.choose_spec.1
  obtain ⟨T, h, h', -⟩ := d.exists_turn hδ
  exact ⟨T, fun R => h R.map, h'⟩

end Laws

end OperatorsSanity

end InstantonFloer.Admissible

namespace Supplements.InstantonOperators

open scoped Manifold ContDiff Topology
open Set Module
open InstantonFloer InstantonFloer.Admissible
open Links5.SuturedClosure (IsDualMap IsTwoSided exists_isDualMap)

/-! ### Surfaces as fibres -/

section Surfaces

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {S V W : Set M} (h : IsTwoSided (𝓡 3) S V W)

include h

/-- **Closed surfaces with two sides are fibres** of maps to the circle, which turn from one side to
the other. -/
theorem exists_fibreSurface : ∃ R : FibreSurface (𝓡 3) M, R.carrier = S ∧
    ∀ p ∈ S, ∀ᶠ q in 𝓝 p, (q ∈ V → (R.map q).im < 0) ∧ (q ∈ W → 0 < (R.map q).im) := by
  obtain ⟨θ, hθ⟩ := exists_isDualMap h
  exact ⟨.ofMap hθ.contMDiff hθ.norm_eq_one hθ.regular, ext hθ.eq_one_iff, fun p hp =>
    (hθ.im_neg p hp).and (hθ.im_pos p hp)⟩

/-- **The choice of the map to the circle is harmless**: the operator depends only on the surface
and its sides. -/
theorem mu_eq_of_isDualMap {o : Manifold.Orientation (𝓡 3) M} {w : Set M} {a : FloerData o w}
    (d : OrientationData a) (e : Nonempty (Closed.OrientedFrame o)) {R R' : FibreSurface (𝓡 3) M}
    (hR : IsDualMap (𝓡 3) S V W R.map) (hR' : IsDualMap (𝓡 3) S V W R'.map) : d.mu R' = d.mu R := by
  obtain ⟨f, hf, -, h1⟩ := hR.exists_angle h hR'
  exact d.mu_eq_of_exp e hf h1

end Surfaces

/-! ### Common eigenvectors -/

/-- Value. **The eigenvalues for a surface of genus two**, for all data.  On its product with the
circle, with a bundle that is odd on the surface and on a torus, the common eigenvalues of the
operators of the surface and of a point are those of Muñoz, `(0, 2)`, `(2, 2)`, `(-2, 2)`,
`(0, -2)`, `(2 i, -2)` and `(-2 i, -2)`, and `2` is a simple eigenvalue of the operator of the
surface. -/
theorem exists_eigenvalues :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (_ : T2Space M) (_ : CompactSpace M) (_ : ConnectedSpace M)
      (o : Manifold.Orientation (𝓡 3) M) (w : Set M) (R : FibreSurface (𝓡 3) M),
      Surface.IsOfType R.carrier 2 0 0 ∧ MeetsOddly R w ∧
        Nonempty (Closed.OrientedFrame o) ∧ (∃ a : FloerData o w, Nonempty (OrientationData a)) ∧
          ∀ (a : FloerData o w) (d : OrientationData a), finrank ℂ d.homology = 8 ∧
            (∀ z p : ℂ, (∃ x ≠ 0, d.mu R x = z • x ∧ d.muPoint x = p • x) ↔
              p = 2 ∧ (z = 0 ∨ z = 2 ∨ z = -2) ∨
                p = -2 ∧ (z = 0 ∨ z = 2 * Complex.I ∨ z = -(2 * Complex.I))) ∧
              finrank ℂ ↥(End.maxGenEigenspace (d.mu R) 2) = 1 :=
  exists_hasValues_genusTwo

section Closed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {w : Set M} {a : FloerData o w}
  (d : OrientationData a)

/-- An eigenvector of the operator with the matrix `n` of integrals is one up to boundaries. -/
private theorem exists_matrix {E : a.CriticalClass → a.CriticalClass → ℝ → Prop}
    (hE : ∀ x y, ∃! r, E x y r)
    (hc : d.differential ∘ₗ operatorOfEntries E = operatorOfEntries E ∘ₗ d.differential) :
    ∃ n : a.CriticalClass → a.CriticalClass → ℝ, (∀ x y r, E x y r ↔ r = n x y) ∧
      ∀ (z : LinearMap.ker d.differential) (l : ℂ),
        d.inducedMap (operatorOfEntries E) (Submodule.Quotient.mk z) =
          l • Submodule.Quotient.mk z →
        operatorOfMatrix (fun x y => (n x y : ℂ)) z - l • z.1 ∈ LinearMap.range d.differential := by
  choose n hn hu using hE
  have hE (x y r) : E x y r ↔ r = n x y := ⟨hu x y r, fun h => h ▸ hn x y⟩
  obtain rfl : E = fun x y r => r = n x y :=
    funext fun x => funext fun y => funext fun r => propext (hE x y r)
  have h1 : operatorOfEntries (fun x y r => r = n x y) =
      operatorOfMatrix fun x y => (n x y : ℂ) := by
    simp [operatorOfEntries]
  rw [h1] at hc
  refine ⟨n, hE, fun z l h => ?_⟩
  rw [h1, OrientationData.inducedMap,
    FurtherProofs.AdmissibleFloer.inducedEndomorphism_eq hc] at h
  exact (Submodule.Quotient.eq (boundariesIn d.differential)).1 h

variable [T2Space M] [CompactSpace M]

/-- A common eigenvector of the operators of a surface and of a point on the level of cycles. -/
private theorem exists_cycle (e : Nonempty (Closed.OrientedFrame o)) {R : FibreSurface (𝓡 3) M}
    {l : ℂ} {x : d.homology} (hx : x ≠ 0) (hR : d.mu R x = l • x)
    (hP : d.muPoint x = (2 : ℂ) • x) :
    ∃ (n m : a.CriticalClass → a.CriticalClass → ℝ) (z : LinearMap.ker d.differential),
      (∀ x y r, d.IsClassIntegral x y (IsSurfaceClassValue a.metric (d.rep x).bundle o R) r ↔
        r = n x y) ∧
      (∀ x y r, d.IsClassIntegral x y (IsPointClassValue a.metric (d.rep x).bundle o) r ↔
        r = m x y) ∧
      z ∉ boundariesIn d.differential ∧
      operatorOfMatrix (fun x y => (n x y : ℂ)) z - l • z ∈ LinearMap.range d.differential ∧
      operatorOfMatrix (fun x y => (m x y : ℂ)) z - (2 : ℂ) • z ∈ LinearMap.range d.differential ∧
      d.mu R (Submodule.Quotient.mk z) = l • Submodule.Quotient.mk z ∧
      d.muPoint (Submodule.Quotient.mk z) = (2 : ℂ) • Submodule.Quotient.mk z := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨n, hn, hn'⟩ := exists_matrix d (fun x y => d.existsUnique_surfaceIntegral e x y R)
    (d.comp_surfaceOperator e R)
  obtain ⟨m, hm, hm'⟩ := exists_matrix d (fun x y => d.existsUnique_pointIntegral e x y)
    (d.comp_pointOperator e)
  exact ⟨n, m, z, hn, hm, fun h => hx ((Submodule.Quotient.mk_eq_zero _).2 h), hn' _ _ hR,
    hm' _ _ hP, hR, hP⟩

end Closed

/-- The operator of a point on the flat three-torus has an eigenvector for the value two. -/
private theorem exists_eigenvector_torus
    {a : FloerData (Manifold.FlatTorus.orientation 3) GaugeAnalysis.TwistedTorus.dualCircle}
    (d : OrientationData a) : ∃ x ≠ 0, d.muPoint x = (2 : ℂ) • x := by
  have h1 := (OperatorsSanity.muPoint_torus d).2
  have h2 : End.HasUnifEigenvalue (d.muPoint : End ℂ d.homology) 2 ⊤ := fun h => by
    rw [show End.maxGenEigenspace (d.muPoint : End ℂ d.homology) 2 = ⊥ from h] at h1
    simp at h1
  obtain ⟨x, hx⟩ := (h2.lt zero_lt_one).exists_hasUnifEigenvector
  exact ⟨x, hx.2, hx.apply_eq_smul⟩

/-- Value. **The top eigenvector and the integrals**, for surfaces of genus one and two in some
products with the circle.  For the genus `g` the integrals of the class of the surface multiply some
cycle by `2 g - 2`, up to boundaries, and those of the class of a point multiply it by `2`.  So do
the operators with its class, which is not zero. -/
theorem exists_topCycle {g : ℕ} (hg : g = 1 ∨ g = 2) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (_ : T2Space M) (_ : CompactSpace M)
      (o : Manifold.Orientation (𝓡 3) M) (w : Set M) (R : FibreSurface (𝓡 3) M)
      (a : FloerData o w) (d : OrientationData a) (n m : a.CriticalClass → a.CriticalClass → ℝ)
      (z : LinearMap.ker d.differential),
      Surface.IsOfType R.carrier g 0 0 ∧ MeetsOddly R w ∧
      (∀ x y r, d.IsClassIntegral x y (IsSurfaceClassValue a.metric (d.rep x).bundle o R) r ↔
        r = n x y) ∧
      (∀ x y r, d.IsClassIntegral x y (IsPointClassValue a.metric (d.rep x).bundle o) r ↔
        r = m x y) ∧
      z ∉ boundariesIn d.differential ∧
      operatorOfMatrix (fun x y => (n x y : ℂ)) z - (2 * g - 2 : ℂ) • z ∈
        LinearMap.range d.differential ∧
      operatorOfMatrix (fun x y => (m x y : ℂ)) z - (2 : ℂ) • z ∈ LinearMap.range d.differential ∧
      d.mu R (Submodule.Quotient.mk z) = (2 * g - 2 : ℂ) • Submodule.Quotient.mk z ∧
      d.muPoint (Submodule.Quotient.mk z) = (2 : ℂ) • Submodule.Quotient.mk z := by
  rcases hg with rfl | rfl
  · obtain ⟨d⟩ := FurtherProofs.InstantonKnot.nonempty_orientationData Closed.torusModel
      (TorusModel.data TorusModel.isGood)
    obtain ⟨x, hx, h⟩ := exists_eigenvector_torus d
    obtain ⟨h1, -⟩ := FurtherProofs.InstantonKnot.isProductOf_threeTorus
    obtain ⟨n, m, z, h2⟩ := exists_cycle d ⟨Closed.torusModel⟩ (R := TorusModel.crossTorus)
      (l := 2 * (1 : ℕ) - 2) hx (by simp [OperatorsSanity.mu_torus]) h
    exact ⟨_, _, _, inferInstance, inferInstance, inferInstance, _, _, TorusModel.crossTorus, _, d,
      n, m, z, h1.isOfType, ⟨h1.isTransverseCurve, h1.odd_ncard⟩, h2⟩
  · obtain ⟨M, _, _, _, _, _, _, o, w, R, hR, hw, hF, ⟨a, ⟨d⟩⟩, h⟩ := exists_eigenvalues
    obtain ⟨x, hx, h1, h2⟩ := ((h a d).2.1 2 2).2 (.inl ⟨rfl, .inr (.inl rfl)⟩)
    obtain ⟨n, m, z, h3⟩ := exists_cycle d hF (l := 2 * (2 : ℕ) - 2) hx (by
      rw [h1]
      norm_num) h2
    exact ⟨M, _, _, inferInstance, inferInstance, inferInstance, o, w, R, a, d, n, m, z, hR, hw, h3⟩

end Supplements.InstantonOperators

end
