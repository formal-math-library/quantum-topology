import Canon.AlgebraicTopology.HQFT.CrossedAlgebra
import Canon.Lemmas.HQFT.CircleModels
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.Trace

open scoped TensorProduct Manifold ContDiff
open Set Metric HQFT

namespace HQFTCrossedAlgebraSanity

universe u v w w'

variable {E : Type v} [TopologicalSpace E] {e₀ : E}

/-- Characterisation: reversing an X-surface swaps its two bases, so the reversal is a `B−`
exactly when the surface itself is a `B+`. -/
theorem isDiscMinus_reverse_iff (S : XSurface.{u} E e₀) :
    XSurface.IsDiscMinus S.reverse ↔ S.IsDiscPlus := by
  refine ⟨?_, ?_⟩ <;> rintro ⟨disc, bases⟩ <;> exact ⟨disc, bases⟩

/-- Degenerate case: a `B+` has at least one point, which rules out the empty X-surface. -/
theorem nonempty_of_isDiscPlus {S : XSurface.{u} E e₀} (hS : S.IsDiscPlus) :
    Nonempty S.W := by
  obtain ⟨⟨e⟩, _⟩ := hS
  exact ⟨e.symm ⟨0, mem_closedBall_self zero_le_one⟩⟩

/-- Degenerate case: a `B−` has at least one point, which rules out the empty X-surface. -/
theorem nonempty_of_isDiscMinus {S : XSurface.{u} E e₀} (hS : S.IsDiscMinus) :
    Nonempty S.W := by
  obtain ⟨⟨e⟩, _⟩ := hS
  exact Nonempty.intro (e.symm ⟨0, mem_closedBall_self zero_le_one⟩)

/-- A crossed algebra over the trivial group: the ground ring `L = L₁ = ℚ` with trivial action,
whose form is twice the multiplication, `η(a, b) = 2 a b`. -/
def groundRingTwo :
    CrossedGroupAlgebraCat.{0} Unit ℚ where
  carrier := ℚ
  grading _ := ⊤
  form :=
    (2 : ℚ) • LinearMap.mul ℚ ℚ
  action := 1
  isCrossed := {
    independent := by apply iSupIndep_subsingleton
    iSup_eq_top := iSup_const
    one_mem := Submodule.mem_top
    mul_mem _ _ _ _ _ _ := Submodule.mem_top
    projective _ := inferInstance
    finite _ := inferInstance
    isSymm := ⟨fun s t => by simp [mul_comm]⟩
    orthogonal _ _ hgh := absurd (Subsingleton.elim _ _) hgh
    isPerfPair _ := by
      have twice : Function.Bijective ((2 : ℚ) • LinearMap.mul ℚ ℚ) := by
        refine ⟨fun s t hst => ?_, fun φ => ⟨φ 1 / 2, LinearMap.ext_ring ?_⟩⟩
        · have key := LinearMap.congr_fun hst 1
          simp only [LinearMap.smul_apply, LinearMap.mul_apply', smul_eq_mul, mul_one] at key
          linarith
        · simp only [LinearMap.smul_apply, LinearMap.mul_apply', smul_eq_mul, mul_one]
          ring
      have := LinearMap.IsPerfPair.of_bijective _ twice
      exact LinearMap.IsPerfPair.congr
        ((2 : ℚ) • LinearMap.mul ℚ ℚ)
        Submodule.topEquiv Submodule.topEquiv _ (by ext; simp)
    assoc := fun r s t => by simp [mul_assoc]
    map_mem _ _ _ _ := Submodule.mem_top
    form_map _ _ _ := by simp
    map_eq_self _ _ _ := by simp
    map_mul_eq _ _ _ _ _ _ := by simp [mul_comm]
    trace_eq := by
      intro i j c _ _ _ _ _ _ _
      cases i
      cases j
      congr 1 }

/-- With `η(a, b) = 2ab` on the ground ring of the trivial group, one gets
`τ(B−)(a) = η(a, 1) = 2a` rather than `a`. So `τ(B−)` is the counit belonging to `η`, and it does
depend on how `η` is normalised. -/
theorem discMinusValue_groundRingTwo (q : ℚ) :
    groundRingTwo.discMinusValue q = 2 * q := by
  calc groundRingTwo.discMinusValue q
      = ((2 : ℚ) • LinearMap.mul ℚ ℚ) q 1 := rfl
    _ = 2 * q := by simp [mul_comm]

variable {G : Type*} [Group G] {k : Type w} [CommRing k]

/-- Characterisation: by symmetry of the form, `τ(B−)(a) = η(a, 1_L)` is also `η(1_L, a)`. -/
theorem discMinusValue_eq_form_one (A : CrossedGroupAlgebraCat.{w'} G k) (z : A.carrier) :
    A.discMinusValue z = A.form 1 z := by
  have swapped := A.isCrossed.isSymm.eq z 1
  exact swapped

/-- Characterisation: `τ(B−)` is zero on every `Lα` with `α ≠ 1`, so it is determined by `L₁`. -/
theorem discMinusValue_eq_zero (A : CrossedGroupAlgebraCat.{w'} G k) {g : G} (hg : g ≠ 1)
    {z : A.carrier} (hz : z ∈ A.grading g) : A.discMinusValue z = 0 := by
  exact A.isCrossed.orthogonal (by simpa using hg) z hz 1 A.isCrossed.one_mem

/-- Degenerate case: no loops at all are needed to split a disc, since a disc is itself an
admissible piece (a disc with at most two holes). -/
theorem exists_splittingSystem_empty_of_isDisc {S : XSurface.{u} E e₀} (hS : S.IsDisc) :
    ∃ σ : S.SplittingSystem, σ.N = 0 := by
  obtain ⟨e⟩ := hS
  have ballConvex := convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  have ballConn : ConnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isConnected_iff_connectedSpace.mp
      (ballConvex.isConnected ⟨0, mem_closedBall_self zero_le_one⟩)
  have surfConn : ConnectedSpace S.W := e.symm.surjective.connectedSpace e.symm.continuous
  refine ⟨{
      N := 0
      loop := Fin.elim0
      isEmbedding := fun i => i.elim0
      range_subset_interior := fun i => i.elim0
      pairwise_disjoint := fun i => i.elim0
      isPiece := fun p _ => ⟨0, Fin.elim0, Fin.elim0, ∅, by norm_num, fun i => i.elim0,
        fun i => i.elim0, ⟨(Homeomorph.setCongr ?_).trans ((Homeomorph.Set.univ S.W).trans
          (e.trans (Homeomorph.setCongr ?_)))⟩⟩ }, rfl⟩
  · simp only [connectedComponentIn_univ, compl_empty, iUnion_of_empty]
    exact PreconnectedSpace.connectedComponent_eq_univ p
  · simp

/-- Characterisation: no loop of a splitting system meets the boundary of the surface. -/
theorem SplittingSystem.disjoint_boundary {S : XSurface.{u} E e₀} (σ : S.SplittingSystem)
    (a : Fin σ.N) :
    Disjoint (range (σ.loop a)) ((𝓡∂ (1 + 1)).boundary S.W) := by
  rw [← ModelWithCorners.compl_interior, disjoint_compl_right_iff_subset]
  exact σ.range_subset_interior a

/-- Non-instance: distinct loops of a splitting system have distinct base points. -/
theorem SplittingSystem.loop_one_ne {S : XSurface.{u} E e₀} (σ : S.SplittingSystem)
    {a b : Fin σ.N} (hab : a ≠ b) : σ.loop a 1 ≠ σ.loop b 1 := by
  intro coincide
  have apart : Disjoint (range (σ.loop a)) (range (σ.loop b)) := σ.pairwise_disjoint hab
  exact Set.disjoint_left.mp apart (mem_range_self 1) ⟨1, coincide.symm⟩

/-- Characterisation: if every preferred chart of the circle is positive, then a parametrisation
has positive derivative everywhere, that is, it follows the orientation. -/
theorem CircleParam.mfderiv_pos {N : XManifold.{u} E e₀ 1} (γ : N.CircleParam)
    (allPos : ∀ p, N.orientation.sign p = 1) (r : ℝ) :
    0 < (show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) from
      mfderiv 𝓘(ℝ, ℝ) (𝓡 1) γ.toFun r) 1 0 := by
  have oriented := γ.orientation r
  simpa [allPos] using oriented

open Canon.Models.Annulus in
/-- For the oriented circle `ℝ/ℤ`, the projection `t ↦ [t]` from the line is a parametrisation,
whereas the reversed map `t ↦ [-t]` is not. -/
theorem exists_circleParam_quotient (φ : C(Circ, E)) (hφ : φ 0 = e₀) :
    (∃ γ : (HQFT.Model.circleX φ hφ).CircleParam, ∀ r : ℝ, γ.toFun r = (r : Circ)) ∧
      ¬ ∃ γ : (HQFT.Model.circleX φ hφ).CircleParam,
        ∀ r : ℝ, γ.toFun r = ((-r : ℝ) : Circ) := by
  refine ⟨?_, ?_⟩
  · refine ⟨{
        toFun := fun s => (s : Circ)
        contMDiff := fun s => (param_affine s).1
        periodic := fun s => AddCircle.coe_add_period 1 s
        injOn := fun y hy z hz hyz =>
          (AddCircle.coe_eq_coe_iff_of_mem_Ico (hp := ⟨one_pos⟩)
            (a := 0) (by simpa using hy) (by simpa using hz)).1 hyz
        surjective := by exact QuotientAddGroup.mk_surjective
        basepoint_mem := coe_zero_circ
        orientation := fun r => ?_ }, fun _ => rfl⟩
    change 0 < (((1 : ℤˣ) : ℤ) : ℝ) * (show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) from
      mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun s : ℝ => (s : Circ)) r) 1 0
    rw [(param_affine r).2]; simp [ContinuousLinearMap.toSpanSingleton_apply]
  · rintro ⟨γ, hγ⟩
    have positive := γ.orientation 0
    have formula : γ.toFun = (fun s : ℝ => (s : Circ)) ∘ fun s : ℝ => -s := funext hγ
    obtain ⟨h, q₁, q₂, q₃, q₄, q₅, q₆⟩ := γ
    obtain rfl : h = (fun s : ℝ => (s : Circ)) ∘ fun s : ℝ => -s := formula
    replace positive : 0 < (((1 : ℤˣ) : ℤ) : ℝ) *
        (show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) from
          mfderiv 𝓘(ℝ, ℝ) (𝓡 1) ((fun s : ℝ => (s : Circ)) ∘ fun s : ℝ => -s) 0) 1 0 :=
      positive
    have outer := ((param_affine (-0)).1.mdifferentiableAt (by simp)).hasMFDerivAt
    rw [(outer.comp 0 (hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).neg.hasMFDerivAt).mfderiv,
      (param_affine (-0)).2, show (((1 : ℤˣ) : ℤ) : ℝ) = 1 by norm_num, one_mul] at positive
    have negative :
        ((ContinuousLinearMap.toSpanSingleton ℝ (WithLp.toLp 2 fun _ : Fin 1 => (1 : ℝ))).comp
          (-ContinuousLinearMap.id ℝ ℝ)) 1 0
          = -1 := by simp [ContinuousLinearMap.toSpanSingleton_apply]
    exact absurd (positive.trans_eq negative) (by norm_num)

/-- Characterisation: admitting a circle parametrisation forces an X-manifold to be connected,
as a continuous image of the line. -/
theorem CircleParam.connectedSpace {N : XManifold.{u} E e₀ 1} (γ : N.CircleParam) :
    ConnectedSpace N.M :=
  Function.Surjective.connectedSpace γ.surjective γ.contMDiff.continuous

/-- Characterisation: the inverse of the loop of a parametrisation `γ` is `s ↦ γ(-s)`. -/
theorem CircleParam.loop_symm_apply {N : XManifold.{u} E e₀ 1} (γ : N.CircleParam)
    (s : unitInterval) : γ.loop.symm s = γ.toFun (-s) := by
  calc γ.loop.symm s
      = γ.toFun (unitInterval.symm s : ℝ) := rfl
    _ = γ.toFun (1 - (s : ℝ)) := by rw [unitInterval.coe_symm_eq]
    _ = γ.toFun (-s) := γ.periodic.sub_eq'

variable {A : CrossedGroupAlgebraCat.{w'} G k}

/-- Characterisation: any realisation sends `B−` to the functional `a ↦ η(1_L, a)`. -/
theorem Realization.unitIso_τ_discMinus (F : A.Realization.{u} E e₀) (S : XSurface.{u} E e₀)
    (hS : S.IsDiscMinus) (void : IsEmpty S.xBase₁.M) (γ : S.xBase₀.CircleParam)
    (ξ : F.space S.xBase₀) :
    F.unitIso S.xBase₁ void (F.τ S ξ) = A.form 1 (F.stateMap _ γ ξ) := by
  calc F.unitIso S.xBase₁ void (F.τ S ξ)
      = A.discMinusValue (F.stateMap _ γ ξ) := F.τ_discMinus S hS void γ ξ
    _ = A.form 1 (F.stateMap _ γ ξ) := discMinusValue_eq_form_one A _

/-- Characterisation (3.2.3): a disc with two holes `D−−+(α, β; 1, 1)` multiplies `a ∈ Lα` with
`b`, and in a realisation this product can be written as `ϕα(b) a`. -/
theorem Realization.stateMap_τ_pants (F : A.Realization.{u} E e₀) (S : XSurface.{u} E e₀)
    (hS : S.IsDiscWithHoles) {P Q : XManifold.{u} E e₀ 1} (J : P.DisjointUnion Q S.xBase₀)
    (p : P.CircleParam) (q : Q.CircleParam) (r : S.xBase₁.CircleParam)
    (μ : Path (S.incl₁ (r.toFun 0)) (S.incl₀ (J.i (p.toFun 0))))
    (ν : Path (S.incl₁ (r.toFun 0)) (S.incl₀ (J.j (q.toFun 0))))
    (hμ : ∀ s, S.charMap (μ s) = e₀) (hν : ∀ s, S.charMap (ν s) = e₀)
    (hr : (r.loop.map S.isClosedEmbedding₁.continuous).Homotopic
      ((μ.trans ((p.loop.map (S.isClosedEmbedding₀.continuous.comp
          J.isLocalDiffeomorph_i.contMDiff.continuous)).trans μ.symm)).trans
        (ν.trans ((q.loop.map (S.isClosedEmbedding₀.continuous.comp
          J.isLocalDiffeomorph_j.contMDiff.continuous)).trans ν.symm))))
    (y : F.space P) (z : F.space Q) {g : G} (hy : F.stateMap P p y ∈ A.grading g) :
    F.stateMap _ r (F.τ S ((F.tensorIso J).symm (y ⊗ₜ z))) =
      A.action g (F.stateMap Q q z) * F.stateMap P p y := by
  have hz := LinearMap.mem_range_self (F.stateMap Q q) z
  rw [F.range_stateMap Q q] at hz
  exact (F.τ_pants S hS J p q r μ ν hμ hν hr y z).trans (A.isCrossed.map_mul_eq hz hy).symm

/-- Characterisation (5.1.b): let `β` be the class of the path joining the two base points of an
annulus. In a realisation, applying `ϕβ` after `τ(C−+(α; β))` gives back the original vector. -/
theorem Realization.action_stateMap_τ_annulus (F : A.Realization.{u} E e₀)
    (S : XSurface.{u} E e₀) (hS : S.IsAnnulus)
    (γ₀ : S.xBase₀.CircleParam) (γ₁ : S.xBase₁.CircleParam)
    (μ : Path (S.incl₀ (γ₀.toFun 0)) (S.incl₁ (γ₁.toFun 0)))
    (hμ : (γ₁.loop.map S.isClosedEmbedding₁.continuous).Homotopic
      ((μ.symm.trans (γ₀.loop.map S.isClosedEmbedding₀.continuous)).trans μ))
    (ξ : F.space S.xBase₀) :
    A.action (F.fundamentalGroupEquiv (.op (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk ((μ.map S.charMap.continuous).cast
          (S.charMap_basepoint₀ _ γ₀.basepoint_mem).symm
          (S.charMap_basepoint₁ _ γ₁.basepoint_mem).symm)))))
      (F.stateMap _ γ₁ (F.τ S ξ)) = F.stateMap _ γ₀ ξ := by
  rw [F.τ_annulus S hS γ₀ γ₁ μ hμ ξ]
  rw [← AlgEquiv.mul_apply, ← map_mul]
  rw [mul_inv_cancel, map_one, AlgEquiv.one_apply]

end HQFTCrossedAlgebraSanity

noncomputable section

namespace HQFTCrossedAlgebraSanity
namespace PrepA

open Filter Topology

instance :
    Fact ((0 : ℝ) < 1) where
  out := one_pos

theorem symm_val {w : EuclideanSpace ℝ (Fin 2)} (hp : 0 ≤ w 0) :
    ((𝓡∂ 2).symm w).1 = w := by
  have inRange : w ∈ range (𝓡∂ 2) := by
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact hp
  exact (𝓡∂ 2).right_inv inRange

theorem range_eq_halfSpace :
    range (𝓡∂ 2) = {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p 0} :=
  (range_modelWithCornersEuclideanHalfSpace 2).trans rfl

theorem det_aff (s s' : Bool) :
    LinearMap.det
      ((if s = s' then ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) else
          -ContinuousLinearMap.id ℝ _ :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] _) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _) =
      1 := by
  split_ifs with same
  · exact LinearMap.det_id
  · change LinearMap.det (-LinearMap.id :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = 1
    rw [← neg_one_smul ℝ LinearMap.id]
    rw [LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin]
    norm_num

/-- In dimension `2` the boundary orientation determinant of `f` is the negative of the second
coordinate of `f e₀`, where `e₀` is the unit tangent vector of the boundary. -/
theorem boundaryOrientationDet_eq
    (f : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    boundaryOrientationDet f = -(f (EuclideanSpace.single 0 1)) 1 := by
  simp [Matrix.det_fin_two, boundaryOrientationDet]

/-- If, read in charts around a point, a map between manifolds agrees with `z ↦ T z + d`, then it
is smooth at that point and its derivative there is `T`. -/
theorem contMDiffAt_of_affine
    {V P X W Q Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace P] [TopologicalSpace X]
    [ChartedSpace P X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace Q] [TopologicalSpace Y]
    [ChartedSpace Q Y]
    {I : ModelWithCorners ℝ V P} {I' : ModelWithCorners ℝ W Q}
    (full : range I = univ) {f : X → Y} {x : X} (cont : ContinuousAt f x)
    (T : V →L[ℝ] W) (d : W)
    (hread : (extChartAt I' (f x) ∘ f ∘ (extChartAt I x).symm)
      =ᶠ[𝓝 (extChartAt I x x)] fun z ↦ T z + d) :
    ContMDiffAt I I' ∞ f x ∧
      mfderiv I I' f x = T := by
  have smooth : ContMDiffAt I I' ∞ f x := contMDiffAt_iff.2 ⟨cont, by
    rw [full, contDiffWithinAt_univ]
    exact (T.contDiff.add contDiff_const).contDiffAt.congr_of_eventuallyEq hread⟩
  have linear : HasFDerivAt (extChartAt I' (f x) ∘ f ∘ (extChartAt I x).symm) T
      (extChartAt I x x) :=
    (T.hasFDerivAt.add_const d).congr_of_eventuallyEq hread
  refine ⟨smooth, ?_⟩
  rw [(smooth.mdifferentiableAt (by simp)).mfderiv, full, fderivWithin_univ]
  exact linear.fderiv

/-- The model circle, as the quotient `ℝ/ℤ`. -/
abbrev Circ := AddCircle (1 : ℝ)

/-- The unique representative in `[c, c + 1)` of a point `z` of `ℝ/ℤ`. -/
def L (c : ℝ) (z : Circ) : ℝ :=
  (AddCircle.equivIco 1 c z : ℝ)

theorem L_mem (a : ℝ) (x : Circ) : L a x ∈ Ico a (a + 1) :=
  (AddCircle.equivIco 1 a x).property

theorem coe_L (a : ℝ) (x : Circ) : ((L a x : ℝ) : Circ) = x := by
  unfold L
  exact AddCircle.coe_equivIco

theorem L_coe {a r : ℝ} (hr : r ∈ Ico a (a + 1)) : L a r = r := by
  unfold L
  exact AddCircle.equivIco_coe_of_mem hr

theorem L_coe_eq (c t : ℝ) :
    L c t = t - toIcoDiv one_pos c t := by
  simp [← self_sub_toIcoDiv_zsmul, QuotientAddGroup.equivIcoMod_coe,
    AddCircle.equivIco, L]

theorem L_ne {a : ℝ} {x : Circ} (hx : x ≠ a) : L a x ≠ a := by
  intro h
  exact hx ((coe_L a x).symm.trans (congrArg (fun r : ℝ ↦ (r : Circ)) h))

theorem continuousAt_L {a : ℝ} {x : Circ} (hx : x ≠ a) : ContinuousAt (L a) x := by
  have h := AddCircle.continuousAt_equivIco 1 a hx
  exact continuous_subtype_val.continuousAt.comp h

theorem coe_ne_of_mem {a r : ℝ} (inside : r ∈ Ioo a (a + 1)) :
    (r : Circ) ≠ a := by
  have left : a ∈ Ico a (a + 1) := ⟨le_rfl, by linarith⟩
  intro same
  exact inside.1.ne'
    ((AddCircle.coe_eq_coe_iff_of_mem_Ico (Ioo_subset_Ico_self inside) left).1 same)

/-- Away from the class of `a`, the function `t ↦ L a t` is locally the subtraction of a
constant. -/
theorem L_eventually {a r₀ : ℝ} (off : (r₀ : Circ) ≠ a) :
    ∃ d : ℝ, ∀ᶠ t : ℝ in 𝓝 r₀, L a (t : Circ) = t - d := by
  refine ⟨toIcoDiv one_pos a r₀, ?_⟩
  filter_upwards
    [eventuallyEq_toIcoDiv_nhds one_pos a
      ((AddCommGroup.not_modEq_iff_ne_mod_zmultiples).2 off)] with t ht
  rw [L_coe_eq a t, ht]

/-- The parameter at which the preferred chart around `z ∈ ℝ/ℤ` is cut open: it represents the
point opposite to `z`. -/
def base (z : Circ) : ℝ :=
  L 0 z + 1 / 2

theorem ne_base (z : Circ) :
    z ≠ ((base z : ℝ) : Circ) := by
  intro h
  have e : z + ((1 / 2 : ℝ) : Circ) = z :=
    calc z + ((1 / 2 : ℝ) : Circ) = ((base z : ℝ) : Circ) := by
          rw [base, AddCircle.coe_add, coe_L]
      _ = z := h.symm
  have half : ((1 / 2 : ℝ) : Circ) = 0 := by simpa using e
  rw [AddCircle.coe_eq_zero_iff_of_mem_Ico ⟨by norm_num, by norm_num⟩] at half
  norm_num at half

/-- The chart of the circle cut open at `c`: a point goes to its representative in
`(c, c + 1)`. -/
def cchart (c : ℝ) :
    OpenPartialHomeomorph Circ (EuclideanSpace ℝ (Fin 1)) where
  toFun z := WithLp.toLp 2 fun _ ↦ L c z
  invFun v := ((v 0 : ℝ) : Circ)
  source := {z | z ≠ c}
  target := {v | v 0 ∈ Ioo c (c + 1)}
  map_source' z hz := ⟨lt_of_le_of_ne (L_mem c z).1 (Ne.symm (L_ne hz)), (L_mem c z).2⟩
  map_target' v hv := coe_ne_of_mem hv
  left_inv' z _ := coe_L c z
  right_inv' v hv := by
    ext j
    rw [Subsingleton.elim j 0]
    exact L_coe (Ioo_subset_Ico_self hv)
  open_source := isOpen_ne
  open_target := by
    have coord : Continuous fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0 :=
      PiLp.continuous_apply 2 _ 0
    exact isOpen_Ioo.preimage coord
  continuousOn_toFun z hz := ((PiLp.continuous_toLp 2 _).continuousAt.comp
    (continuousAt_pi.2 fun _ ↦ continuousAt_L hz)).continuousWithinAt
  continuousOn_invFun := by
    have coord : Continuous fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0 :=
      PiLp.continuous_apply 2 _ 0
    exact ((AddCircle.continuous_mk' 1).comp coord).continuousOn

instance circCharted :
    ChartedSpace (EuclideanSpace ℝ (Fin 1)) Circ where
  atlas := range cchart
  chartAt z := cchart (base z)
  mem_chart_source z := ne_base z
  chart_mem_atlas z := ⟨base z, rfl⟩

theorem ctrans_eventuallyEq (c c' : ℝ) {v : EuclideanSpace ℝ (Fin 1)}
    (off : ((v 0 : ℝ) : Circ) ≠ c') :
    ∃ d, (fun z ↦ cchart c' ((cchart c).symm z)) =ᶠ[𝓝 v] fun z ↦ z + d := by
  obtain ⟨k, hk⟩ := L_eventually off
  refine Exists.intro (WithLp.toLp 2 fun _ ↦ -k) ?_
  filter_upwards [(PiLp.continuous_apply 2 _ 0).continuousAt.eventually hk] with u hu
  ext j
  rw [Subsingleton.elim j 0]
  show L c' ((u 0 : ℝ) : Circ) = u 0 + -k
  rw [hu]
  ring

instance circManifold :
    IsManifold (𝓡 1) ∞ Circ := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨a, rfl⟩ ⟨a', rfl⟩ u ⟨hu, -⟩
  rw [OpenPartialHomeomorph.trans_source] at hu
  obtain ⟨d, hd⟩ := ctrans_eventuallyEq a a' (v := u) hu.2
  exact ((contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq hd).contDiffWithinAt

/-- The circle oriented by declaring all charts positive; this is coherent because the changes of
charts are translations. -/
def circOrientation :
    HQFT.ManifoldOrientation (𝓡 1) Circ where
  sign _ := 1
  eventually_coherent p := by
    refine Filter.Eventually.of_forall (fun q ↦ ?_)
    have hq : ((L (base p) q : ℝ) : Circ) ≠ ((base q : ℝ) : Circ) := by
      rw [coe_L]
      exact ne_base q
    obtain ⟨d, hd⟩ := ctrans_eventuallyEq (base p) (base q) (v := extChartAt (𝓡 1) p q) hq
    have hone : tangentCoordChange (𝓡 1) p q q = ContinuousLinearMap.id ℝ _ := by
      rw [tangentCoordChange_def, ModelWithCorners.range_eq_univ, fderivWithin_univ]
      change fderiv ℝ (fun z ↦ cchart (base q) ((cchart (base p)).symm z)) _ = _
      rw [hd.fderiv_eq, fderiv_add_const, fderiv_fun_id]
    rw [hone, ContinuousLinearMap.coe_id, LinearMap.det_id]
    norm_num

theorem isPreconnected_univ_circ :
    IsPreconnected (univ : Set Circ) := by
  have onto : Function.Surjective fun r : ℝ ↦ (r : Circ) := fun z ↦ ⟨L 0 z, coe_L 0 z⟩
  rw [← onto.range_eq]
  exact isPreconnected_range (AddCircle.continuous_mk' 1)

/-- The pointed closed oriented `1`-manifold `ℝ/ℤ`, pointed at `0`. -/
def circleManifold :
    HQFT.PointedClosedManifold.{0} 1 where
  M := Circ
  orientation := circOrientation
  basepoints := {0}
  existsUnique_basepoint z := ⟨0, ⟨rfl, isPreconnected_univ_circ.subset_connectedComponent
      (mem_univ z) (mem_univ 0)⟩, fun _ hz ↦ hz.1⟩

/-- The model annulus, the product of `ℝ/ℤ` with `[0, 1]`. -/
abbrev Ann := Circ × unitInterval

/-- The coordinate transverse to the boundary: the distance `r` to `S¹ × 0` when `e = false`, the
distance `1 - r` to `S¹ × 1` when `e = true`. -/
def fs (e : Bool) (r : ℝ) : ℝ :=
  if e then 1 - r else r

/-- The coordinate along the boundary. Its sign is changed near `S¹ × 1`, which makes the charts
at the two ends induce the same orientation. -/
def fl (e : Bool) (r : ℝ) : ℝ :=
  if e then -r else r

@[simp]
theorem fs_false (r : ℝ) :
    fs false r = r := rfl

@[simp]
theorem fs_true (r : ℝ) :
    fs true r = 1 - r := rfl

@[simp]
theorem fl_false (r : ℝ) :
    fl false r = r := rfl

@[simp]
theorem fl_true (r : ℝ) :
    fl true r = -r := rfl

@[simp] lemma fs_fs (b : Bool) (s : ℝ) : fs b (fs b s) = s := by
  cases b <;> simp

@[simp] lemma fl_fl (b : Bool) (t : ℝ) : fl b (fl b t) = t := by
  cases b <;> simp

theorem fs_mem {b : Bool} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    fs b s ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := hs
  cases b
  · rw [fs_false]
    exact ⟨h0, h1⟩
  · rw [fs_true]
    exact ⟨by linarith, by linarith⟩

theorem continuous_fs (e : Bool) :
    Continuous (fs e) := by
  cases e
  · exact (continuous_congr fs_false).2 continuous_id
  · exact (continuous_congr fs_true).2 (continuous_const.sub continuous_id)

theorem continuous_fl (e : Bool) :
    Continuous (fl e) := by
  cases e
  · exact (continuous_congr fl_false).2 continuous_id
  · exact (continuous_congr fl_true).2 continuous_neg

/-- The point of the Euclidean plane with coordinates `r` and `t`. -/
def vec (r t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![r, t]

@[simp]
theorem vec_zero (r t : ℝ) :
    vec r t 0 = r := rfl

@[simp]
theorem vec_one (r t : ℝ) :
    vec r t 1 = t := rfl

theorem vec_eta (v : EuclideanSpace ℝ (Fin 2)) :
    vec (v 0) (v 1) = v := by
  ext j
  fin_cases j
  · rfl
  · rfl

theorem continuous_vec : Continuous fun p : ℝ × ℝ ↦ vec p.1 p.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
  fin_cases j
  · exact continuous_fst
  · exact continuous_snd

/-- The chart `(x, s) ↦ (fs e s, fl e (L c x + 1 - c))` of the annulus. It is defined off the
segment `{c} × [0, 1]` and off one boundary circle, and it covers the end `S¹ × 0` for `e = false`
and the end `S¹ × 1` for `e = true`. -/
def achart (c : ℝ) (e : Bool) :
    OpenPartialHomeomorph Ann (EuclideanHalfSpace 2) where
  toFun q := ⟨vec (fs e q.2) (fl e (L c q.1 + 1 - c)), (fs_mem q.2.2).1⟩
  invFun z := (((fl e (z.1 1) - 1 + c : ℝ) : Circ), projIcc 0 1 zero_le_one (fs e (z.1 0)))
  source := {q | q.1 ≠ c ∧ fs e q.2 < 1}
  target := {z | z.1 0 < 1 ∧ fl e (z.1 1) ∈ Ioo 1 2}
  map_source' q hq := by
    have hL := mem_Ico.1 (L_mem c q.1)
    have hne := L_ne hq.1
    refine ⟨hq.2, ?_, ?_⟩ <;> simp only [vec_one, fl_fl]
    · linarith [lt_of_le_of_ne hL.1 (Ne.symm hne)]
    · linarith [hL.2]
  map_target' z hz := by
    have hz0 : fs e (z.1 0) ∈ Icc (0 : ℝ) 1 := fs_mem ⟨z.2, hz.1.le⟩
    refine ⟨coe_ne_of_mem ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩, ?_⟩
    simp only [projIcc_of_mem _ hz0, fs_fs]
    exact hz.1
  left_inv' q _ := by
    show ((((fl e (fl e (L c q.1 + 1 - c)) - 1 + c : ℝ)) : Circ),
      projIcc 0 1 zero_le_one (fs e (fs e q.2))) = q
    have hcancel : L c q.1 + 1 - c - 1 + c = L c q.1 := by ring
    simp only [projIcc_val, fs_fs, fl_fl]
    rw [hcancel, coe_L]
  right_inv' z hz := by
    have hz0 : fs e (z.1 0) ∈ Icc (0 : ℝ) 1 := fs_mem ⟨z.2, hz.1.le⟩
    have hz1 : fl e (z.1 1) - 1 + c ∈ Ico c (c + 1) :=
      ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
    have hcancel : fl e (z.1 1) - 1 + c + 1 - c = fl e (z.1 1) := by ring
    apply Subtype.ext
    show vec (fs e (projIcc 0 1 zero_le_one (fs e (z.1 0)) : ℝ))
      (fl e (L c ((fl e (z.1 1) - 1 + c : ℝ) : Circ) + 1 - c)) = z.1
    rw [projIcc_of_mem _ hz0, L_coe hz1, hcancel]
    simp only [fs_fs, fl_fl]
    exact vec_eta z.1
  open_source := by
    have away : IsOpen {q : Ann | q.1 ≠ (c : Circ)} :=
      isOpen_ne_fun continuous_fst continuous_const
    have height : Continuous fun q : Ann ↦ fs e q.2 :=
      (continuous_fs e).comp (continuous_subtype_val.comp continuous_snd)
    exact away.inter (isOpen_lt height continuous_const)
  open_target := by
    have coord (j : Fin 2) : Continuous fun z : EuclideanHalfSpace 2 ↦ z.1 j :=
      (PiLp.continuous_apply 2 _ j).comp continuous_subtype_val
    have along : Continuous fun z : EuclideanHalfSpace 2 ↦ fl e (z.1 1) :=
      (continuous_fl e).comp (coord 1)
    exact (isOpen_lt (coord 0) continuous_const).inter (isOpen_Ioo.preimage along)
  continuousOn_toFun := by
    intro q hq
    have angle : ContinuousAt (fun p : Ann ↦ L c p.1) q :=
      (continuousAt_L hq.1).comp continuous_fst.continuousAt
    have along : ContinuousAt (fun p : Ann ↦ fl e (L c p.1 + 1 - c)) q :=
      ContinuousAt.comp (continuous_fl e).continuousAt
        ((angle.add continuousAt_const).sub continuousAt_const)
    have height : Continuous fun p : Ann ↦ fs e p.2 :=
      (continuous_fs e).comp (continuous_subtype_val.comp continuous_snd)
    apply ContinuousAt.continuousWithinAt
    exact ContinuousAt.codRestrict
      (t := {w : EuclideanSpace ℝ (Fin 2) | 0 ≤ w 0}) _
      (continuous_vec.continuousAt.comp (height.continuousAt.prodMk along))
  continuousOn_invFun := by
    have coord (j : Fin 2) : Continuous fun z : EuclideanHalfSpace 2 ↦ z.1 j :=
      (PiLp.continuous_apply 2 _ j).comp continuous_subtype_val
    have angle : Continuous fun z : EuclideanHalfSpace 2 ↦
        ((fl e (z.1 1) - 1 + c : ℝ) : Circ) :=
      (AddCircle.continuous_mk' 1).comp
        ((((continuous_fl e).comp (coord 1)).sub continuous_const).add continuous_const)
    have height : Continuous fun z : EuclideanHalfSpace 2 ↦
        projIcc (0 : ℝ) 1 zero_le_one (fs e (z.1 0)) :=
      continuous_projIcc.comp ((continuous_fs e).comp (coord 0))
    exact (angle.prodMk height).continuousOn

/-- Which end of the annulus the preferred chart at a point belongs to: `true` exactly when the
second coordinate is at least `1/2`. -/
def side (q : Ann) : Bool :=
  if (1 / 2 : ℝ) ≤ q.2 then true else false

theorem side_eq_true {p : Ann} (far : (1 / 2 : ℝ) ≤ p.2) :
    side p = true := by
  rw [side, if_pos far]

theorem side_eq_false {p : Ann} (near : ¬(1 / 2 : ℝ) ≤ p.2) :
    side p = false := by
  rw [side, if_neg near]

theorem fs_side_lt (q : Ann) :
    fs (side q) q.2 < 1 := by
  by_cases hq : (1 / 2 : ℝ) ≤ q.2
  · rw [side_eq_true hq, fs_true]
    linarith
  · have hlt := not_le.1 hq
    rw [side_eq_false hq, fs_false]
    linarith

instance annCharted :
    ChartedSpace (EuclideanHalfSpace 2) Ann where
  atlas := range fun i : ℝ × Bool ↦ achart i.1 i.2
  chartAt q := achart (base q.1) (side q)
  mem_chart_source q := ⟨ne_base q.1, fs_side_lt q⟩
  chart_mem_atlas q := ⟨(base q.1, side q), rfl⟩

/-- The changes of charts of the annulus: the identity or minus the identity, followed by a
translation. -/
def aff (e e' : Bool) (d : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (if e = e' then v else -v) + vec (fs e' (fs e 0)) (fl e' d)

theorem aff_eq (e e' : Bool) (d : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    aff e e' d v =
      vec (fs e' (fs e (v 0))) (fl e' (fl e (v 1) + d)) := by
  ext j; fin_cases j <;> cases e <;> cases e' <;>
    simp [aff, fs, fl, vec] <;> ring

theorem hasFDerivAt_aff (e e' : Bool) (d : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (aff e e' d)
      (if e = e' then ContinuousLinearMap.id ℝ _ else -ContinuousLinearMap.id ℝ _) p := by
  unfold aff
  split_ifs
  exacts [(hasFDerivAt_id p).add_const _, (hasFDerivAt_id p).neg.add_const _]

theorem contDiff_aff (e e' : Bool) (d : ℝ) :
    ContDiff ℝ ∞ (aff e e' d) := by
  unfold aff
  split_ifs
  exacts [contDiff_id.add contDiff_const, contDiff_id.neg.add contDiff_const]

/-- Read on the half-plane, each transition map between charts of the annulus agrees locally with
one of the affine maps `aff`. -/
theorem trans_eventuallyEq (c₁ c₂ : ℝ) (e₁ e₂ : Bool)
    {v : EuclideanSpace ℝ (Fin 2)} (hlow : v 0 < 1)
    (hoff : ((fl e₁ (v 1) - 1 + c₁ : ℝ) : Circ) ≠ c₂) :
    ∃ d, (fun z ↦ ((achart c₂ e₂) ((achart c₁ e₁).symm ((𝓡∂ 2).symm z))).1)
      =ᶠ[𝓝[{z | 0 ≤ z 0}] v] aff e₁ e₂ d := by
  obtain ⟨n, hn⟩ := L_eventually hoff
  refine ⟨c₁ - n - c₂, ?_⟩
  have angle : Continuous fun z : EuclideanSpace ℝ (Fin 2) ↦ fl e₁ (z 1) - 1 + c₁ :=
    (((continuous_fl e₁).comp (PiLp.continuous_apply 2 _ 1)).sub continuous_const).add
      continuous_const
  have angleLim : Tendsto (fun z : EuclideanSpace ℝ (Fin 2) ↦ fl e₁ (z 1) - 1 + c₁) (𝓝 v)
      (𝓝 (fl e₁ (v 1) - 1 + c₁)) := angle.tendsto v
  have nearLow : ∀ᶠ z : EuclideanSpace ℝ (Fin 2) in 𝓝 v, z 0 < 1 :=
    (PiLp.continuous_apply 2 _ 0).continuousAt.eventually (gt_mem_nhds hlow)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds nearLow,
    nhdsWithin_le_nhds (angleLim.eventually hn)] with z hz0 hz1 hzL
  have hz := symm_val (w := z) hz0
  have hheight : fs e₁ (z 0) ∈ Icc (0 : ℝ) 1 := fs_mem ⟨hz0, hz1.le⟩
  rw [aff_eq]
  change vec (fs e₂ (projIcc 0 1 zero_le_one (fs e₁ (((𝓡∂ 2).symm z).1 0)) : ℝ))
    (fl e₂ (L c₂ ((fl e₁ (((𝓡∂ 2).symm z).1 1) - 1 + c₁ : ℝ) : Circ) + 1 - c₂)) = _
  rw [hz, projIcc_of_mem _ hheight, hzL]
  congr 2
  ring

instance annManifold :
    IsManifold (𝓡∂ 2) ∞ Ann := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨⟨c₁, e₁⟩, rfl⟩ ⟨⟨c₂, e₂⟩, rfl⟩ z ⟨hdom, hrange⟩
  rw [OpenPartialHomeomorph.trans_source] at hdom
  obtain ⟨htgt, hsrc⟩ := hdom
  have hinv := (𝓡∂ 2).right_inv hrange
  simp only [modelWithCornersEuclideanHalfSpace_toFun] at hinv
  have hlow : z 0 < 1 := by
    rw [← hinv]
    exact htgt.1
  obtain ⟨d, hd⟩ := trans_eventuallyEq c₁ c₂ e₁ e₂ (v := z) hlow
    (by have off := hsrc.1; rwa [← hinv])
  rw [range_eq_halfSpace] at hrange
  have hread : ContDiffWithinAt ℝ ∞
      (fun y ↦ ((achart c₂ e₂) ((achart c₁ e₁).symm ((𝓡∂ 2).symm y))).1)
      {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ y 0} z :=
    ((contDiff_aff e₁ e₂ d).contDiffAt (x := z)).contDiffWithinAt.congr_of_eventuallyEq hd
      (hd.eq_of_nhdsWithin hrange)
  refine hread.mono fun y hy ↦ ?_
  have hyr := hy.2
  rwa [range_eq_halfSpace] at hyr

theorem extChart_mem {p q : Ann}
    (hq : q ∈ (chartAt (EuclideanHalfSpace 2) p).source) :
    (extChartAt (𝓡∂ 2) p q) 0 < 1 ∧
      0 ≤ (extChartAt (𝓡∂ 2) p q) 0 ∧
      ((fl (side p) ((extChartAt (𝓡∂ 2) p q) 1) - 1 + base p.1 : ℝ) : Circ) ≠ base q.1 := by
  have hlift : fl (side p) (fl (side p) (L (base p.1) q.1 + 1 - base p.1)) - 1 + base p.1 =
      L (base p.1) q.1 := by
    rw [fl_fl]
    ring
  refine ⟨hq.2, (fs_mem q.2.2).1, ?_⟩
  change ((fl (side p) (fl (side p) (L (base p.1) q.1 + 1 - base p.1)) - 1 + base p.1 : ℝ) :
    Circ) ≠ _
  rw [hlift, coe_L]
  exact ne_base q.1

/-- The annulus oriented by declaring all charts positive; this is coherent because the
transitions `w ↦ ±w + c` of the plane have determinant `1`. -/
def annOrientation :
    HQFT.ManifoldOrientation (𝓡∂ 2) Ann where
  sign _ := 1
  eventually_coherent p := by
    have hnear := (chartAt (EuclideanHalfSpace 2) p).open_source.mem_nhds (mem_chart_source _ p)
    filter_upwards [hnear] with q hq
    obtain ⟨hlow, hge, hoff⟩ := extChart_mem hq
    obtain ⟨d, hd⟩ := trans_eventuallyEq (base p.1) (base q.1) (side p) (side q) hlow hoff
    rw [← range_eq_halfSpace] at hd
    have hin : extChartAt (𝓡∂ 2) p q ∈ range (𝓡∂ 2) := by
      rw [range_eq_halfSpace]
      exact hge
    have hderiv := ((hasFDerivAt_aff (side p) (side q) d
      (extChartAt (𝓡∂ 2) p q)).hasFDerivWithinAt
        (s := range (𝓡∂ 2))).congr_of_eventuallyEq hd (hd.eq_of_nhdsWithin hin)
    have hchange : tangentCoordChange (𝓡∂ 2) p q q = _ :=
      hderiv.fderivWithin ((𝓡∂ 2).uniqueDiffOn _ hin)
    rw [hchange, det_aff]
    norm_num

/-- The boundary of the annulus `S¹ × [0, 1]` consists of the two circles `S¹ × {0, 1}`. -/
theorem boundary_ann :
    (𝓡∂ 2).boundary Ann =
      {q | (q.2 : ℝ) = 0 ∨ (q.2 : ℝ) = 1} := by
  ext q
  change (𝓡∂ 2).IsBoundaryPoint q ↔ _
  rw [ModelWithCorners.isBoundaryPoint_iff]
  rw [frontier_range_modelWithCornersEuclideanHalfSpace]
  change (0 : ℝ) = fs (side q) q.2 ↔ ((q.2 : ℝ) = 0 ∨ (q.2 : ℝ) = 1)
  by_cases far : (1 / 2 : ℝ) ≤ q.2
  · rw [side_eq_true far, fs_true]
    constructor
    · intro hq
      exact Or.inr (by linarith)
    · rintro (hq | hq)
      · linarith
      · linarith
  · have near := not_le.1 far
    rw [side_eq_false far, fs_false]
    constructor
    · intro hq
      exact Or.inl hq.symm
    · rintro (hq | hq)
      · exact hq.symm
      · linarith

/-- The circle at height `r` in the annulus, as the map `z ↦ (z, r)`. -/
def incl (r : unitInterval) (z : Circ) :
    Ann :=
  (z, r)

theorem side_zero (z : Circ) : side (z, 0) = false := by
  apply side_eq_false
  norm_num

theorem side_one (z : Circ) : side (z, 1) = true := by
  apply side_eq_true
  norm_num

/-- The endpoint of the unit interval belonging to side `e`: `0` for `false`, `1` for `true`. -/
def endpt (e : Bool) :
    unitInterval :=
  if e then 1 else 0

theorem side_endpt (e : Bool) (z : Circ) : side (z, endpt e) = e :=
  match e with
  | false => side_zero z
  | true => side_one z

theorem fs_endpt (e : Bool) :
    fs e (endpt e) = 0 := by
  cases e
  · simp [endpt]
  · simp [endpt]

/-- The boundary inclusions are affine in charts: `incl 0` reads `w ↦ (0, w₀ + c)`, and `incl 1`
reads `w ↦ (0, -w₀ + c)`. -/
theorem incl_affine (e : Bool) (z : Circ) :
    ContMDiffAt (𝓡 1) (𝓡∂ 2) ∞ (incl (endpt e)) z ∧
      mfderiv (𝓡 1) (𝓡∂ 2) (incl (endpt e)) z =
        (ContinuousLinearMap.toSpanSingleton ℝ (vec 0 (fl e 1))).comp (EuclideanSpace.proj
          (0 : Fin 1)) := by
  have hz : ((L (base z) z : ℝ) : Circ) ≠ base z := by
    rw [coe_L]
    exact ne_base z
  obtain ⟨n, hn⟩ := L_eventually (a := base z) (r₀ := L (base z) z) hz
  refine contMDiffAt_of_affine
    (ModelWithCorners.range_eq_univ (𝓡 1)) (continuous_id.prodMk continuous_const).continuousAt
    _ (vec 0 (fl e (-n + 1 - base z))) ?_
  filter_upwards [(PiLp.continuous_apply 2 _ 0).continuousAt.eventually hn] with y hy
  change vec (fs (side (((y 0 : ℝ) : Circ), endpt e)) (endpt e))
    (fl (side (((y 0 : ℝ) : Circ), endpt e)) (L (base z) ((y 0 : ℝ) : Circ) + 1 - base z)) = _
  rw [side_endpt, fs_endpt, hy]
  ext j; fin_cases j <;> cases e <;>
    simp [fl, vec, ContinuousLinearMap.toSpanSingleton_apply] <;>
    ring

/-- The cobordism from `S¹ × 0` to `S¹ × 1` given by the annulus `ℝ/ℤ × [0, 1]`. -/
def annulus :
    HQFT.Cobordism.{0} 1 where
  W := Ann
  chartedSpace := annCharted
  isManifold := annManifold
  orientation := annOrientation
  base₀ := circleManifold
  base₁ := circleManifold
  incl₀ := incl (endpt false)
  incl₁ := incl (endpt true)
  isClosedEmbedding₀ :=
    (continuous_id.prodMk continuous_const).isClosedEmbedding fun _ _ h ↦ congrArg Prod.fst h
  isClosedEmbedding₁ :=
    (continuous_id.prodMk continuous_const).isClosedEmbedding fun _ _ h ↦ congrArg Prod.fst h
  contMDiff₀ z := (incl_affine false z).1
  contMDiff₁ z := (incl_affine true z).1
  disjoint_range := by
    rw [Set.disjoint_left]
    rintro _ ⟨y, rfl⟩ ⟨z, hyz⟩
    have heights := congrArg (fun q : Ann ↦ (q.2 : ℝ)) hyz
    simp [incl, endpt] at heights
  range_union := by
    rw [boundary_ann]
    ext q
    constructor
    · rintro (⟨z, rfl⟩ | ⟨z, rfl⟩)
      · simp [incl, endpt]
      · simp [incl, endpt]
    · rintro (hq | hq)
      · left
        refine ⟨q.1, Prod.ext rfl (Subtype.ext ?_)⟩
        change ((endpt false : unitInterval) : ℝ) = q.2
        simp [endpt, hq]
      · right
        refine ⟨q.1, Prod.ext rfl (Subtype.ext ?_)⟩
        change ((endpt true : unitInterval) : ℝ) = q.2
        simp [endpt, hq]
  orientation₀ z := by
    change (((1 * 1 : ℤˣ) : ℤ) : ℝ) *
      boundaryOrientationDet (mfderiv (𝓡 1) (𝓡∂ 2) (incl (endpt false)) z) < 0
    rw [(incl_affine false z).2, boundaryOrientationDet_eq]
    simp [vec, fl]
  orientation₁ z := by
    change 0 < (((1 * 1 : ℤˣ) : ℤ) : ℝ) *
      boundaryOrientationDet (mfderiv (𝓡 1) (𝓡∂ 2) (incl (endpt true)) z)
    rw [(incl_affine true z).2, boundaryOrientationDet_eq]
    simp [vec, fl]

/-- The annulus made into an X-surface over `(ℝ/ℤ, 0)` by projecting onto its circle factor; the
restriction `g|C⁰` then represents the generator of `π₁(S¹) = ℤ`. -/
def annulusX :
    XSurface.{0} Circ 0 :=
  { annulus with
    charMap := ⟨fun q : Ann ↦ q.1, continuous_fst⟩
    charMap_basepoint₀ := fun _ h ↦ h
    charMap_basepoint₁ := fun _ h ↦ h }

/-- The homeomorphism from `ℝ/ℤ` to the unit circle of the Euclidean plane. -/
def circHomeo :
    Circ ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  (AddCircle.homeomorphCircle one_ne_zero).trans (
    (Complex.orthonormalBasisOneI.repr.toHomeomorph).subtype fun u ↦ by
      change u ∈ Metric.sphere (0 : ℂ) 1 ↔ _
      simp)

/-- The midpoint `1/2` of the unit interval. -/
def half :
    unitInterval :=
  ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩

/-- The unit circle mapped onto the core `S¹ × {1/2}` of the annulus. -/
def coreLoop (u : Circle) :
    Ann :=
  ((AddCircle.homeomorphCircle one_ne_zero).symm u, half)

theorem continuous_coreLoop :
    Continuous coreLoop :=
  Continuous.prodMk (AddCircle.homeomorphCircle one_ne_zero).symm.continuous continuous_const

theorem isEmbedding_coreLoop : Topology.IsEmbedding coreLoop := by
  have hinj : Function.Injective coreLoop := fun _ _ h =>
    (AddCircle.homeomorphCircle one_ne_zero).symm.injective (congrArg Prod.fst h)
  exact (continuous_coreLoop.isClosedEmbedding hinj).isEmbedding

theorem range_coreLoop :
    range coreLoop = {q : Ann | (q.2 : ℝ) = 1 / 2} := by
  ext q
  refine ⟨?_, fun hq => ⟨AddCircle.homeomorphCircle one_ne_zero q.1, ?_⟩⟩
  · rintro ⟨u, rfl⟩
    rfl
  · exact Prod.ext ((AddCircle.homeomorphCircle one_ne_zero).symm_apply_apply q.1)
      (Subtype.ext hq.symm)

/-- Removing the core circle leaves exactly the lower and the upper half-open annulus. -/
theorem compl_range_core :
    (⋃ _j : Fin 1, range coreLoop)ᶜ =
      {q : Ann | (q.2 : ℝ) < 1 / 2} ∪ {q : Ann | 1 / 2 < (q.2 : ℝ)} := by
  rw [iUnion_const, range_coreLoop]
  ext q
  simp only [mem_union, mem_compl_iff, mem_ofPred_eq]
  constructor
  · intro hq
    exact lt_or_gt_of_ne hq
  · rintro (hq | hq)
    · exact hq.ne
    · exact hq.ne'

/-- If a set is the union of two disjoint open sets, one of which is preconnected, then that one is
the connected component of each of its points. -/
theorem component_eq {F U V : Set Ann}
    (hsplit : F = U ∪ V) (openU : IsOpen U) (openV : IsOpen V)
    (hdisj : Disjoint U V) (hconn : IsPreconnected U)
    {w : Ann} (hwU : w ∈ U) :
    connectedComponentIn F w = U := by
  have hsub : U ⊆ F := subset_union_left.trans hsplit.ge
  have hcover : connectedComponentIn F w ⊆ U ∪ V :=
    (connectedComponentIn_subset F w).trans hsplit.le
  apply Subset.antisymm
  · exact isPreconnected_connectedComponentIn.subset_left_of_subset_union openU openV hdisj
      hcover ⟨w, mem_connectedComponentIn (hsub hwU), hwU⟩
  · exact hconn.subset_connectedComponentIn hwU hsub

theorem isPreconnected_lower :
    IsPreconnected {q : Ann | (q.2 : ℝ) < 1 / 2} := by
  have hprod : {q : Ann | (q.2 : ℝ) < 1 / 2} = univ ×ˢ Iio half :=
    Set.ext fun _ => ⟨fun h => ⟨mem_univ _, h⟩, fun h => h.2⟩
  rw [hprod]
  exact IsPreconnected.prod isPreconnected_univ_circ isPreconnected_Iio

theorem isPreconnected_upper :
    IsPreconnected {q : Ann | 1 / 2 < (q.2 : ℝ)} := by
  have hprod : {q : Ann | 1 / 2 < (q.2 : ℝ)} = univ ×ˢ Ioi half :=
    Set.ext fun _ => ⟨fun h => ⟨mem_univ _, h⟩, fun h => h.2⟩
  rw [hprod]
  exact IsPreconnected.prod isPreconnected_univ_circ isPreconnected_Ioi

/-- The model `{3/4 < ‖z‖ ≤ 1}` of a piece: a closed disc with a single hole of radius `3/4`, not
containing the circle that bounds the hole. -/
def pieceSet :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 3 / 4 < ‖x‖ ∧ ‖x‖ ≤ 1}

/-- The map from the annulus to the plane sending `(z, s)` to `φ(s) · z`. -/
def radial (φ : ℝ → ℝ) (q : Ann) :
    EuclideanSpace ℝ (Fin 2) :=
  φ q.2 • (circHomeo q.1 : EuclideanSpace ℝ (Fin 2))

theorem norm_radial (φ : ℝ → ℝ) (q : Ann) (hq : 0 ≤ φ q.2) :
    ‖radial φ q‖ = φ q.2 := by
  have hunit : ‖(circHomeo q.1 : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
    mem_sphere_zero_iff_norm.1 (circHomeo q.1).2
  rw [radial, norm_smul, hunit, mul_one, Real.norm_of_nonneg hq]

/-- For `φ` injective and positive on `[0, 1]`, the part `{φ(s) ∈ (3/4, 1]}` of the annulus is
homeomorphic to the model piece. -/
theorem piece_homeo (φ : ℝ → ℝ) (cont : Continuous φ)
    (inj : InjOn φ (Icc 0 1)) (pos : ∀ r ∈ Icc (0 : ℝ) 1, 0 < φ r)
    (onto : ∀ y ∈ Ioc (3 / 4 : ℝ) 1, ∃ r ∈ Icc (0 : ℝ) 1, φ r = y) :
    Nonempty ({q : Ann | φ q.2 ∈ Ioc (3 / 4 : ℝ) 1} ≃ₜ pieceSet) := by
  have radialCont : Continuous (radial φ) :=
    (cont.comp (continuous_subtype_val.comp continuous_snd)).smul
      (continuous_subtype_val.comp
        (circHomeo.continuous.comp continuous_fst))
  have radialInj : Function.Injective (radial φ) := by
    intro p q hpq
    have hp := pos _ p.2.2
    have hφ : φ p.2 = φ q.2 := by
      calc φ p.2 = ‖radial φ p‖ := (norm_radial φ p hp.le).symm
        _ = ‖radial φ q‖ := by rw [hpq]
        _ = φ q.2 := norm_radial φ q (pos _ q.2.2).le
    have hscaled : φ p.2 • (circHomeo p.1 : EuclideanSpace ℝ (Fin 2)) =
        φ q.2 • (circHomeo q.1 : EuclideanSpace ℝ (Fin 2)) := hpq
    rw [← hφ] at hscaled
    have hangle : p.1 = q.1 :=
      circHomeo.injective (Subtype.ext (smul_right_injective _ hp.ne' hscaled))
    exact Prod.ext hangle (Subtype.ext (inj p.2.2 q.2.2 hφ))
  have hemb : Topology.IsEmbedding
      (radial φ ∘ (Subtype.val : {q : Ann | φ q.2 ∈ Ioc (3 / 4 : ℝ) 1} → Ann)) :=
    (radialCont.isClosedEmbedding radialInj).isEmbedding.comp Topology.IsEmbedding.subtypeVal
  have himage : range (radial φ ∘
      (Subtype.val : {q : Ann | φ q.2 ∈ Ioc (3 / 4 : ℝ) 1} → Ann)) = pieceSet := by
    ext x
    constructor
    · rintro ⟨⟨q, hq⟩, rfl⟩
      change 3 / 4 < ‖radial φ q‖ ∧ ‖radial φ q‖ ≤ 1
      rw [norm_radial φ q (pos _ q.2.2).le]
      exact hq
    · rintro ⟨hlow, hup⟩
      obtain ⟨r, hr, hφr⟩ := onto ‖x‖ ⟨hlow, hup⟩
      have hxpos : (0 : ℝ) < ‖x‖ := lt_trans (by norm_num : (0 : ℝ) < 3 / 4) hlow
      have hx : ‖x‖ ≠ 0 := hxpos.ne'
      have hdir : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx]
      refine ⟨⟨(circHomeo.symm ⟨‖x‖⁻¹ • x, hdir⟩, ⟨r, hr⟩), ?_⟩, ?_⟩
      · change φ r ∈ Ioc (3 / 4 : ℝ) 1
        rw [hφr]
        exact ⟨hlow, hup⟩
      · change φ r • ((circHomeo (circHomeo.symm ⟨‖x‖⁻¹ • x, hdir⟩) :
          EuclideanSpace ℝ (Fin 2))) = x
        rw [Homeomorph.apply_symm_apply, hφr]
        change ‖x‖ • (‖x‖⁻¹ • x) = x
        exact smul_inv_smul₀ hx x
  exact ⟨hemb.toHomeomorph.trans (Homeomorph.setCongr himage)⟩

/-- The lower half `S¹ × [0, 1/2)` of the annulus is homeomorphic to the model piece, through the
radius function `s ↦ 1 - s/2`. -/
theorem lower_homeo :
    Nonempty ({q : Ann | (q.2 : ℝ) < 1 / 2} ≃ₜ pieceSet) := by
  have hset : {q : Ann | (q.2 : ℝ) < 1 / 2} =
      {q : Ann | (fun r : ℝ => 1 - r / 2) q.2 ∈ Ioc (3 / 4 : ℝ) 1} := by
    ext x
    obtain ⟨bot, top⟩ := x.2.2
    simp only [mem_ofPred_eq, mem_Ioc]
    constructor
    · intro hx
      exact ⟨by linarith, by linarith⟩
    · intro hx
      linarith [hx.1]
  rw [hset]
  refine piece_homeo (fun r : ℝ => 1 - r / 2) (by fun_prop) ?_
    (fun r hr => by linarith [hr.2]) ?_
  · intro r _ r' _ heq
    have heq' : 1 - r / 2 = 1 - r' / 2 := heq
    linarith
  · intro y hy
    exact ⟨2 * (1 - y), ⟨by linarith [hy.2], by linarith [hy.1]⟩, by ring⟩

/-- The upper half `S¹ × (1/2, 1]` of the annulus is homeomorphic to the model piece, through the
radius function `s ↦ (1 + s)/2`. -/
theorem upper_homeo :
    Nonempty ({q : Ann | 1 / 2 < (q.2 : ℝ)} ≃ₜ pieceSet) := by
  have hset : {q : Ann | 1 / 2 < (q.2 : ℝ)} =
      {q : Ann | (fun r : ℝ => (1 + r) / 2) q.2 ∈ Ioc (3 / 4 : ℝ) 1} := by
    ext x
    obtain ⟨bot, top⟩ := x.2.2
    simp only [mem_ofPred_eq, mem_Ioc]
    constructor
    · intro hx
      exact ⟨by linarith, by linarith⟩
    · intro hx
      linarith [hx.1]
  rw [hset]
  refine piece_homeo (fun r : ℝ => (1 + r) / 2) (by fun_prop) ?_
    (fun r hr => by linarith [hr.1]) ?_
  · intro r _ r' _ heq
    have heq' : (1 + r) / 2 = (1 + r') / 2 := heq
    linarith
  · intro y hy
    exact ⟨2 * y - 1, ⟨by linarith [hy.1], by linarith [hy.2]⟩, by ring⟩

/-- A splitting system of loops in Turaev's sense (§5.2, Step 8), on the annulus `ℝ/ℤ × [0, 1]`
viewed as an X-surface over `(ℝ/ℤ, 0)`. It consists of one loop, the core circle `S¹ × {1/2}`.
Cutting along it leaves `S¹ × [0, 1/2)` and `S¹ × (1/2, 1]`, and each of these is a disc with a
single hole of radius `3/4` whose boundary circle (the cut) has been taken away. The example is not
degenerate: the X-surface is nonempty, is not a disc, and the system does contain a loop.
Catalogue: qt-def-pants-decomposition-6. -/
def ssA_prepWitness :
    annulusX.SplittingSystem where
  N := 1
  loop _ := coreLoop
  isEmbedding := fun _ => isEmbedding_coreLoop
  range_subset_interior _ := by
    have hmid : ¬((half : ℝ) = 0 ∨ (half : ℝ) = 1) := by norm_num [half]
    rintro _ ⟨z, rfl⟩
    rw [← ModelWithCorners.compl_boundary]; change coreLoop z ∉ (𝓡∂ 2).boundary Ann
    rw [boundary_ann]
    exact hmid
  pairwise_disjoint i j hne := absurd (Subsingleton.elim i j) hne
  isPiece x hx := by
    have height : Continuous fun q : Ann => (q.2 : ℝ) :=
      continuous_subtype_val.comp continuous_snd
    have openLow : IsOpen {q : Ann | (q.2 : ℝ) < 1 / 2} :=
      isOpen_lt height continuous_const
    have openUp : IsOpen {q : Ann | 1 / 2 < (q.2 : ℝ)} :=
      isOpen_lt continuous_const height
    have apart : Disjoint {q : Ann | (q.2 : ℝ) < 1 / 2} {q : Ann | 1 / 2 < (q.2 : ℝ)} :=
      disjoint_left.2 fun q below above =>
        lt_asymm (show (q.2 : ℝ) < 1 / 2 from below) (show 1 / 2 < (q.2 : ℝ) from above)
    have sides : x ∈ {q : Ann | (q.2 : ℝ) < 1 / 2} ∪ {q : Ann | 1 / 2 < (q.2 : ℝ)} :=
      compl_range_core ▸ hx
    have model : Nonempty (connectedComponentIn (⋃ _j : Fin 1, range coreLoop)ᶜ x ≃ₜ
        pieceSet) := by
      rcases sides with below | above
      · rw [component_eq compl_range_core openLow openUp apart isPreconnected_lower below]
        exact lower_homeo
      · rw [component_eq (compl_range_core.trans (union_comm _ _)) openUp openLow apart.symm
          isPreconnected_upper above]
        exact upper_homeo
    obtain ⟨ψ⟩ := model
    refine ⟨1, fun _ => 0, fun _ => 3 / 4, {some 0}, by norm_num, fun _ =>
      ⟨by norm_num, Metric.closedBall_subset_ball (by norm_num)⟩,
      fun i j hne => absurd (Subsingleton.elim i j) hne,
      ⟨ψ.trans (Homeomorph.setCongr ?_)⟩⟩
    ext v
    simp only [pieceSet, mem_ofPred_eq, Set.mem_sdiff,
      Metric.mem_closedBall, dist_zero_right, mem_iUnion, Metric.mem_ball,
      exists_const, mem_singleton_iff, exists_prop,
      exists_eq_left, Option.elim, Metric.mem_sphere]
    exact ⟨fun h => ⟨⟨h.2, not_lt.2 h.1.le⟩, h.1.ne'⟩,
      fun h => ⟨lt_of_le_of_ne (not_lt.1 h.1.2) (Ne.symm h.2), h.1.1⟩⟩

end HQFTCrossedAlgebraSanity.PrepA

end

noncomputable section

namespace HQFTCrossedAlgebraSanity.PrepC

open Filter Topology Bundle
open scoped Real

theorem smul_single_eq (v : EuclideanSpace ℝ (Fin 1)) :
    v 0 • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) = v := by
  have expand := (EuclideanSpace.basisFun (Fin 1) ℝ).sum_repr v
  rw [Fin.sum_univ_one, EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply] at expand
  exact expand

/-- How the signs combine in the coherence condition, stated for real numbers. -/
theorem sign_aux {x y z t : ℝ} (_hx : x ≠ 0) (_hz : z ≠ 0) (ht : t ≠ 0)
    (hy : y = t * z) (hxz : 0 < x * z) :
    0 < (if 0 < x then (1 : ℝ) else -1) * (if 0 < y then (1 : ℝ) else -1) * t := by
  subst hy
  rcases mul_pos_iff.1 hxz with ⟨px, pz⟩ | ⟨nx, nz⟩
  · rcases lt_or_gt_of_ne ht with nt | pt
    · rw [if_pos px, if_neg (not_lt.2 (mul_neg_of_neg_of_pos nt pz).le)]
      linarith
    · rw [if_pos px, if_pos (mul_pos pt pz)]
      linarith
  · rcases lt_or_gt_of_ne ht with nt | pt
    · rw [if_neg (not_lt.2 nx.le), if_pos (mul_pos_of_neg_of_neg nt nz)]
      linarith
    · rw [if_neg (not_lt.2 nx.le), if_neg (not_lt.2 (mul_neg_of_pos_of_neg pt nz).le)]
      linarith

theorem cast_ite_sign (P : Prop) [Decidable P] :
    ((((if P then (1 : ℤˣ) else -1) : ℤˣ) : ℤ) : ℝ) = if P then (1 : ℝ) else -1 := by
  rcases Classical.em P with h | h <;> simp [h]

/-- The single coordinate of a vector in `ℝ¹`. -/
def coord (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  x 0

theorem eq_zero_of_coord {v : EuclideanSpace ℝ (Fin 1)} (hv : coord v = 0) :
    v = 0 := by
  have hv0 : v 0 = 0 := hv
  rw [← smul_single_eq v, hv0, zero_smul]

theorem coord_ne_zero {v : EuclideanSpace ℝ (Fin 1)} (hv : v ≠ 0) : coord v ≠ 0 :=
  fun h => hv (eq_zero_of_coord h)

theorem continuous_coord : Continuous coord := by
  have evalCont : Continuous fun x : EuclideanSpace ℝ (Fin 1) => x 0 :=
    PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0
  exact evalCont

/-- An endomorphism of `ℝ¹` scales the coordinate by its determinant. -/
theorem coord_apply_eq_det_mul
    (A : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))
    (v : EuclideanSpace ℝ (Fin 1)) :
    coord (A v) =
      LinearMap.det (A : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) *
        coord v := by
  have entry : LinearMap.det (A : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) =
      A (EuclideanSpace.single 0 1) 0 := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis,
      Matrix.det_unique, LinearMap.toMatrix_apply, Fin.default_eq_zero,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_repr,
      EuclideanSpace.basisFun_apply]
    rfl
  have scale : A v = v 0 • A (EuclideanSpace.single 0 1) := by
    conv_lhs => rw [← smul_single_eq v, map_smul]
  rw [entry]
  change A v 0 = A (EuclideanSpace.single 0 1) 0 * v 0
  rw [scale, PiLp.smul_apply, smul_eq_mul, mul_comm]

/-- The standard parametrisation `c(t) = exp(2πit)` of the pointed oriented circle, as in
Turaev. -/
def circleParam (s : ℝ) : Circle :=
  Circle.exp (2 * π * s)

theorem circleParam_zero :
    circleParam 0 = 1 := by
  simp only [circleParam, mul_zero, Circle.exp_zero]

theorem circleParam_add (r s : ℝ) :
    circleParam (r + s) = circleParam r * circleParam s := by
  simp only [circleParam, mul_add, Circle.exp_add]

theorem circleParam_periodic : Function.Periodic circleParam 1 := by
  intro r
  simp only [circleParam, mul_add, mul_one, Circle.exp_add_two_pi]

theorem circleParam_injOn :
    InjOn circleParam (Ico 0 1) := by
  have period_pos : (0 : ℝ) < 2 * π := mul_pos two_pos Real.pi_pos
  have hscale : ∀ r ∈ Ico (0 : ℝ) 1, 2 * π * r ∈ Ico (0 : ℝ) (2 * π) := fun r hr =>
    ⟨mul_nonneg period_pos.le hr.1, by nlinarith [hr.2]⟩
  intro r hr s hs hrs
  have hexp : Circle.exp (2 * π * r) = Circle.exp (2 * π * s) := hrs
  have hmul := Circle.exp_injOn_Ico (a := 0) (b := 2 * π) (by linarith)
    (hscale r hr) (hscale s hs) hexp
  exact mul_left_cancel₀ period_pos.ne' hmul

theorem circleParam_surjective : Function.Surjective circleParam := by
  intro u
  have period_ne : (2 * π : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  refine ⟨Complex.arg (u : ℂ) / (2 * π), ?_⟩
  calc circleParam (Complex.arg (u : ℂ) / (2 * π))
      = Circle.exp (2 * π * (Complex.arg (u : ℂ) / (2 * π))) := rfl
    _ = Circle.exp (Complex.arg (u : ℂ)) := by rw [mul_div_cancel₀ _ period_ne]
    _ = u := by rw [Circle.exp_arg]

/-- `c` is `C^m` for every `m`. -/
theorem circleParam_contMDiff (m : WithTop ℕ∞) : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) m circleParam := by
  have hlin : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) m (fun r : ℝ => 2 * π * r) :=
    contMDiff_iff_contDiff.2 (contDiff_const.mul contDiff_id)
  exact contMDiff_circleExp.comp hlin

theorem hasMFDerivAt_circleParam (s : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 1) circleParam s (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) circleParam s) := by
  have hdiff : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) circleParam s :=
    (circleParam_contMDiff 1).mdifferentiableAt one_ne_zero
  exact hdiff.hasMFDerivAt

/-- The tangent vector `ċ(0) ∈ T₁S¹ = ℝ¹` with which `c` leaves the base point. -/
def expGen :
    EuclideanSpace ℝ (Fin 1) :=
  (show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) from
    mfderiv 𝓘(ℝ, ℝ) (𝓡 1) circleParam 0) 1

attribute [local instance]
  finrank_real_complex_fact'

/-- The value at `0` of the real derivative of `t ↦ exp(2πit)`, taken as a function into `ℂ`. -/
def expDerivValue : ℂ :=
  Complex.exp (((2 * π * 0 : ℝ) : ℂ) * Complex.I) *
    (((2 * π * 1 : ℝ) : ℂ) * Complex.I)

theorem expDerivValue_ne_zero :
    expDerivValue ≠ 0 := by
  have speed : ((2 * π * 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  exact mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero speed Complex.I_ne_zero)

theorem hasDerivAt_coe_circleParam : HasDerivAt
    (fun s : ℝ => ((circleParam s : Circle) : ℂ)) expDerivValue 0 := by
  have ident := hasDerivAt_id (0 : ℝ)
  have angle : HasDerivAt (fun s : ℝ => 2 * π * s) (2 * π * 1) 0 :=
    ident.const_mul (2 * π)
  have exponent : HasDerivAt (fun s : ℝ => ((2 * π * s : ℝ) : ℂ) * Complex.I)
      (((2 * π * 1 : ℝ) : ℂ) * Complex.I) 0 := angle.ofReal_comp.mul_const Complex.I
  exact exponent.cexp

/-- `ċ(0)` does not vanish, since its image under the inclusion `S¹ → ℂ` is `2πi ≠ 0`. -/
theorem expGen_ne_zero :
    expGen ≠ 0 := by
  intro hgen
  have planar : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ((fun u : Circle => (u : ℂ)) ∘ circleParam) 0
      (ContinuousLinearMap.smulRight
        (1 : ℝ →L[ℝ] ℝ) expDerivValue) := by
    have flat := hasDerivAt_coe_circleParam.hasFDerivAt
    exact hasMFDerivAt_iff_hasFDerivAt.2 flat
  have smoothIncl : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) 1 (fun u : Circle => (u : ℂ)) :=
    contMDiff_coe_sphere
  have diffIncl : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun u : Circle => (u : ℂ))
      (circleParam 0) :=
    smoothIncl.mdifferentiableAt one_ne_zero
  have chain := HasMFDerivAt.comp (0 : ℝ) diffIncl.hasMFDerivAt (hasMFDerivAt_circleParam 0)
  have sameMaps := chain.mfderiv.symm.trans planar.mfderiv
  have vanish :
      (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun u : Circle => (u : ℂ)) (circleParam 0)) expGen = 0 := by
    rw [hgen]
    exact (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun u : Circle => (u : ℂ)) (circleParam 0)).map_zero
  have value : (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun u : Circle => (u : ℂ)) (circleParam 0)) expGen =
      (1 : ℝ) • expDerivValue :=
    DFunLike.congr_fun sameMaps (1 : ℝ)
  rw [one_smul] at value
  exact expDerivValue_ne_zero (value.symm.trans vanish)

/-- The left-invariant vector field on `S¹` generated by `ċ(0)`: its value at `g` is
`d(L_g)₁ ċ(0)`, an element of `T_g S¹ = ℝ¹`. -/
def circleField (z : Circle) :
    EuclideanSpace ℝ (Fin 1) :=
  mulInvariantVectorField (I := 𝓡 1) (G := Circle) expGen z

/-- The field has no zeros, because `d(L_g)₁` has the left inverse `d(L_{g⁻¹})_g`. -/
theorem circleField_ne_zero (z : Circle) : circleField z ≠ 0 := by
  intro hz
  have vanish : mfderiv (𝓡 1) (𝓡 1) (z * ·) (1 : Circle) expGen = 0 := hz
  have back : mfderiv (𝓡 1) (𝓡 1) (z⁻¹ * ·) (z * 1)
      (mfderiv (𝓡 1) (𝓡 1) (z * ·) (1 : Circle) expGen) = 0 := by
    rw [vanish]
    exact map_zero _
  have diffMul : ∀ b w : Circle, MDifferentiableAt (𝓡 1) (𝓡 1) (b * ·) w := fun b w =>
    (contMDiff_mul_left (I := 𝓡 1) (n := 1) (G := Circle) (a := b)).mdifferentiableAt one_ne_zero
  have chain : HasMFDerivAt (𝓡 1) (𝓡 1) ((z⁻¹ * ·) ∘ (z * ·)) (1 : Circle)
      ((mfderiv (𝓡 1) (𝓡 1) (z⁻¹ * ·) (z * 1)).comp (mfderiv (𝓡 1) (𝓡 1) (z * ·) 1)) :=
    HasMFDerivAt.comp (1 : Circle) (diffMul z⁻¹ (z * 1)).hasMFDerivAt
      (diffMul z 1).hasMFDerivAt
  have chainId : HasMFDerivAt (𝓡 1) (𝓡 1) id (1 : Circle)
      ((mfderiv (𝓡 1) (𝓡 1) (z⁻¹ * ·) (z * 1)).comp (mfderiv (𝓡 1) (𝓡 1) (z * ·) 1)) :=
    chain.congr_of_eventuallyEq (Eventually.of_forall fun w => (inv_mul_cancel_left z w).symm)
  have sameMaps := chainId.mfderiv
  rw [mfderiv_id] at sameMaps
  have onGen := DFunLike.congr_fun sameMaps expGen
  simp only [id_eq] at onGen
  exact expGen_ne_zero (onGen.trans back)

/-- The velocity of `c` is the invariant field along `c`, that is `ċ(t) = d(L_{c(t)})₁ ċ(0)`. This
is the derivative at `s = 0` of the identity `c(t + s) = c(t) c(s)`. -/
theorem mfderiv_circleParam_one (s : ℝ) :
    (show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) from mfderiv 𝓘(ℝ, ℝ) (𝓡 1) circleParam s) 1 =
      circleField (circleParam s) := by
  -- first differentiate the product `r ↦ c(s) c(r)`
  have leftMul : HasMFDerivAt (𝓡 1) (𝓡 1) (circleParam s * ·) (circleParam 0)
      (mfderiv (𝓡 1) (𝓡 1) (circleParam s * ·) 1) := by
    rw [circleParam_zero]
    have smoothLeft := contMDiff_mul_left (I := 𝓡 1) (n := 1) (G := Circle)
      (a := circleParam s)
    exact (smoothLeft.mdifferentiableAt one_ne_zero).hasMFDerivAt
  have product : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 1) ((circleParam s * ·) ∘ circleParam) 0
      ((mfderiv (𝓡 1) (𝓡 1) (circleParam s * ·) 1).comp (mfderiv 𝓘(ℝ, ℝ) (𝓡 1)
        circleParam 0)) :=
    HasMFDerivAt.comp (0 : ℝ) leftMul (hasMFDerivAt_circleParam 0)
  have product' : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 1) (circleParam ∘ fun r : ℝ => s + r) 0
      ((mfderiv (𝓡 1) (𝓡 1) (circleParam s * ·) 1).comp (mfderiv 𝓘(ℝ, ℝ) (𝓡 1)
        circleParam 0)) :=
    product.congr_of_eventuallyEq (Eventually.of_forall fun r => circleParam_add s r)
  -- then differentiate the translate `r ↦ c(s + r)`
  have translate : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => s + r) 0
      (ContinuousLinearMap.id ℝ ℝ) :=
    hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_const_add_iff s).2 (hasFDerivAt_id 0))
  have atSum : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 1) circleParam (s + 0)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) circleParam s) := by
    rw [add_zero]
    exact hasMFDerivAt_circleParam s
  have translated : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 1) (circleParam ∘ fun r : ℝ => s + r) 0
      ((mfderiv 𝓘(ℝ, ℝ) (𝓡 1) circleParam s).comp (ContinuousLinearMap.id ℝ ℝ)) :=
    HasMFDerivAt.comp (0 : ℝ) atSum translate
  have sameMaps := translated.mfderiv.symm.trans product'.mfderiv
  exact DFunLike.congr_fun sameMaps (1 : ℝ)

/-- The invariant field, packaged as a map into the total space of the tangent bundle. -/
def fieldSection (z : Circle) :
    TangentBundle (𝓡 1) Circle :=
  TotalSpace.mk' (EuclideanSpace ℝ (Fin 1)) z (circleField z)

/-- The value of the field at `h`, expressed in the preferred chart around `g`. -/
def fieldIn (x y : Circle) :
    EuclideanSpace ℝ (Fin 1) :=
  tangentCoordChange (𝓡 1) y x y (circleField y)

theorem fieldIn_self (x : Circle) : fieldIn x x = circleField x := by
  have hsource := mem_extChartAt_source (I := 𝓡 1) x
  exact tangentCoordChange_self hsource

theorem fieldIn_comp {x y : Circle}
    (hy : y ∈ (extChartAt (𝓡 1) x).source) :
    tangentCoordChange (𝓡 1) x y y (fieldIn x y) = circleField y := by
  have own := mem_extChartAt_source (I := 𝓡 1) y
  unfold fieldIn
  rw [tangentCoordChange_comp ⟨⟨own, hy⟩, own⟩]
  exact tangentCoordChange_self own

/-- The chart reading of the vector field at `g` is continuous at `g`. Indeed it is obtained from
the continuous section by applying the trivialisation at `g` and projecting to the fibre. -/
theorem continuousAt_fieldIn (x : Circle) : ContinuousAt (fieldIn x) x := by
  have secCont : Continuous fieldSection :=
    (contMDiff_mulInvariantVectorField
      (I := 𝓡 1) (G := Circle) expGen).continuous
  have chartMem : fieldSection x ∈ (trivializationAt (EuclideanSpace ℝ (Fin 1))
      (TangentSpace (𝓡 1)) x).source := by
    rw [Trivialization.mem_source]
    exact mem_chart_source _ _
  have trivCont : ContinuousAt ((trivializationAt (EuclideanSpace ℝ (Fin 1))
      (TangentSpace (𝓡 1)) x) ∘ fieldSection) x := by
    refine ContinuousAt.comp (f := fieldSection) (x := x) ?_ secCont.continuousAt
    have nearby := (trivializationAt (EuclideanSpace ℝ (Fin 1))
      (TangentSpace (𝓡 1)) x).open_source.mem_nhds chartMem
    exact (Trivialization.continuousOn _).continuousAt nearby
  have reading : fieldIn x = Prod.snd ∘ ((trivializationAt (EuclideanSpace ℝ (Fin 1))
      (TangentSpace (𝓡 1)) x) ∘ fieldSection) := rfl
  rw [reading]
  exact continuous_snd.continuousAt.comp trivCont

/-- The sign attached to the preferred chart at `g`: whether `d(L_g)₁ ċ(0)` has positive or
negative coordinate there. -/
def circleSign (z : Circle) : ℤˣ :=
  if 0 < coord (circleField z) then 1 else -1

/-- The orientation that `t ↦ exp(2πit)` induces on `S¹ ⊂ ℂ`, given by chart signs: the preferred
chart at `g` carries the sign of the coordinate of `d(L_g)₁ ċ(0)`. -/
def circleOrientation :
    ManifoldOrientation (𝓡 1) Circle where
  sign := circleSign
  eventually_coherent z := by
    have hz : coord (circleField z) ≠ 0 := coord_ne_zero (circleField_ne_zero z)
    have start : 0 < coord (circleField z) * coord (fieldIn z z) := by
      rw [fieldIn_self z]
      exact mul_self_pos.mpr hz
    have readCont : ContinuousAt (fun w => coord (fieldIn z w)) z :=
      continuous_coord.continuousAt.comp (continuousAt_fieldIn z)
    have prodCont : ContinuousAt (fun w => coord (circleField z) * coord (fieldIn z w)) z :=
      continuousAt_const.mul readCont
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 1) z,
      prodCont.eventually (lt_mem_nhds start)] with w hw positive
    have hw0 : coord (circleField w) ≠ 0 := coord_ne_zero (circleField_ne_zero w)
    have factor : coord (circleField w) =
        LinearMap.det (tangentCoordChange (𝓡 1) z w w :
          EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) * coord (fieldIn z w) := by
      rw [← fieldIn_comp hw]
      exact coord_apply_eq_det_mul _ _
    have readNe : coord (fieldIn z w) ≠ 0 := by
      intro h0
      apply hw0
      rw [factor, h0, mul_zero]
    have detNe : LinearMap.det (tangentCoordChange (𝓡 1) z w w :
        EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) ≠ 0 := by
      intro h0
      apply hw0
      rw [factor, h0, zero_mul]
    simp only [cast_ite_sign, circleSign, Int.cast_mul, Units.val_mul]
    exact sign_aux hz readNe detNe factor positive

/-- `S¹` with its orientation and the single base point `1`, as a pointed closed oriented
`1`-manifold. -/
def pointedCircle :
    PointedClosedManifold.{0} 1 where
  M := Circle
  orientation := circleOrientation
  basepoints := {1}
  existsUnique_basepoint u := by
    refine ⟨1, ⟨Set.mem_singleton 1, ?_⟩, fun b hb => hb.1⟩
    rw [PreconnectedSpace.connectedComponent_eq_univ]; exact Set.mem_univ 1

/-- The pointed circle as a manifold over `S¹ = K(ℤ, 1)`, the characteristic map being the
identity. -/
def circleX :
    HQFT.XManifold.{0} Circle 1 1 :=
  { pointedCircle with
    charMap := ContinuousMap.id Circle
    charMap_basepoint := fun _ hb => hb }

/-- The parametrisation is positively oriented: the velocity `ċ(t) = d(L_{c(t)})₁ ċ(0)` has the
same sign as the chart at `c(t)`. -/
theorem circleParam_orientation (s : ℝ) :
    0 < ((circleSign (circleParam s) : ℤ) : ℝ) *
      (show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) from
        mfderiv 𝓘(ℝ, ℝ) (𝓡 1) circleParam s) 1 0 := by
  have nonzero : coord (circleField (circleParam s)) ≠ 0 :=
    coord_ne_zero (circleField_ne_zero (circleParam s))
  rw [mfderiv_circleParam_one s]
  change 0 < ((circleSign (circleParam s) : ℤ) : ℝ) * coord (circleField (circleParam s))
  rw [circleSign, cast_ite_sign]
  split_ifs with hpos
  · linarith
  · have hneg := (not_lt.1 hpos).lt_of_ne nonzero
    linarith

/-- The oriented based parametrisation `c(t) = exp(2πit)` which Turaev uses for the standard
pointed oriented circle `(S¹, 1)` (§4.5; §5.2, Step 1). It is a non-degenerate example: the
circle is an honest one and `c` runs around it exactly once.
Catalogue: qt-con-construction-of-the-1-1-dimensional-hqft-with-target-k-pi-1. -/
def circleParamX_prepWitness :
    circleX.CircleParam :=
  { toFun := circleParam, contMDiff := circleParam_contMDiff ∞
    periodic := circleParam_periodic, injOn := circleParam_injOn
    surjective := circleParam_surjective, orientation := circleParam_orientation
    basepoint_mem := by
      show circleParam 0 ∈ ({1} : Set Circle); exact Set.mem_singleton_iff.mpr circleParam_zero }

/-- Evaluated at `t`, the loop of the standard parametrisation is `exp(2πit)`; so it is the
generator loop of `π₁(S¹, 1)`. -/
theorem circleParamX_prepWitness_loop_apply (s : unitInterval) :
    circleParamX_prepWitness.loop s = Circle.exp (2 * π * (s : ℝ)) := rfl

end HQFTCrossedAlgebraSanity.PrepC

end

noncomputable section

namespace HQFTCrossedAlgebraSanity.PrepZ

open _root_.HQFT _root_.CrossedGroupAlgebra
open FundamentalGroup
open scoped Real

section GroupRing

variable {G : Type*} [Group G]
variable {K : Type*} [Field K]

/-- The projective trace agrees with the trace of Mathlib for free modules of finite rank. -/
theorem projectiveTrace_eq_trace (V : Type*) [AddCommGroup V] [Module K V]
    [Module.Free K V] [Module.Finite K V] :
    LinearMap.projectiveTrace K V = LinearMap.trace K V := by
  rw [LinearMap.trace_eq_contract']
  rfl

/-- On `a · α` and `b · α⁻¹` the induced inner product takes the value `η(a, b)`. -/
theorem inducedForm_single_inv (B : LinearMap.BilinForm K K) (g : G) (r s : K) :
    inducedForm B G (MonoidAlgebra.single g r) (MonoidAlgebra.single g⁻¹ s) = B r s := by
  simp [inducedForm]

/-- Under the action of `β`, the element `a · α` goes to `a · βαβ⁻¹`. -/
theorem action_single (h g : G) (r : K) :
    groupAlgebraAction K K G h (MonoidAlgebra.single g r) =
      MonoidAlgebra.single (h * g * h⁻¹) r := by
  simp [MulAut.conj_apply, groupAlgebraAction]

/-- Axiom (3.2.3) for `K[G]`: if `x ∈ K·α` and `y ∈ K·β`, then `φβ(x) y = y x`. -/
theorem groupAlgebraAction_mul_eq {g h : G} {p q : MonoidAlgebra K G}
    (hp : p ∈ MonoidAlgebra.grade K G g) (hq : q ∈ MonoidAlgebra.grade K G h) :
    groupAlgebraAction K K G h p * q = q * p := by
  rcases LinearMap.mem_range.1 hp with ⟨r, rfl⟩
  rcases LinearMap.mem_range.1 hq with ⟨s, rfl⟩
  simp only [MonoidAlgebra.lsingle_apply, action_single, MonoidAlgebra.single_mul_single,
    inv_mul_cancel_right, mul_comm r s]

/-- Values of the induced form of `K[G]` on multiples of group elements: `η (a · α, b · β)` is
`a b` when `α β = 1`, and vanishes otherwise. -/
theorem inducedForm_mul_single [DecidableEq G] (g h : G) (r s : K) :
    inducedForm (LinearMap.mul K K) G (MonoidAlgebra.single g r) (MonoidAlgebra.single h s) =
      if g * h = 1 then r * s else 0 := by
  by_cases hgh : g * h = 1
  · have inverse : h = g⁻¹ := eq_inv_of_mul_eq_one_right hgh
    rw [if_pos hgh, inverse, inducedForm_single_inv, LinearMap.mul_apply']
  · have distinct : g⁻¹ ≠ h := by
      rintro rfl
      exact hgh (mul_inv_cancel g)
    rw [if_neg hgh]
    simp [inducedForm, distinct]

/-- The induced form of `K[G]` multiplies its arguments and reads off the coefficient of `1`. -/
theorem inducedForm_mul_apply (p q : MonoidAlgebra K G) :
    inducedForm (LinearMap.mul K K) G p q = (p * q).coeff 1 := by
  classical
  induction p using MonoidAlgebra.induction_linear with
  | zero =>
    simp [MonoidAlgebra.coeff_zero]
  | add u v hu hv => simp [add_mul, MonoidAlgebra.coeff_add, hu, hv]
  | single g r =>
    induction q using MonoidAlgebra.induction_linear with
    | zero =>
      simp [MonoidAlgebra.coeff_zero]
    | add u v hu hv => simp [mul_add, MonoidAlgebra.coeff_add, hu, hv]
    | single h s =>
      rw [inducedForm_mul_single, MonoidAlgebra.single_mul_single,
        MonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- Exchanging two factors does not affect the coefficient of `1` in their product. -/
theorem coeff_one_mul_comm (p q : MonoidAlgebra K G) :
    (p * q).coeff 1 = (q * p).coeff 1 := by
  classical
  induction p using MonoidAlgebra.induction_linear with
  | zero =>
    simp [MonoidAlgebra.coeff_zero]
  | add u v hu hv => simp [add_mul, mul_add, MonoidAlgebra.coeff_add, hu, hv]
  | single g r =>
    induction q using MonoidAlgebra.induction_linear with
    | zero =>
      simp [MonoidAlgebra.coeff_zero]
    | add u v hu hv => simp [add_mul, mul_add, MonoidAlgebra.coeff_add, hu, hv]
    | single h s =>
      simp only [MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_single,
        Finsupp.single_apply]
      exact if_congr mul_eq_one_comm (mul_comm r s) rfl

omit [Group G] in
/-- Distinct scalars `a` give distinct elements `a · α`. -/
theorem lsingle_injective (g : G) : Function.Injective
    (MonoidAlgebra.lsingle (R := K) (S := K) g) :=
  (MonoidAlgebra.coeffLinearEquiv K
    (S := K) (M := G)).symm.injective.comp (Finsupp.single_injective g)

/-- The linear identification of `K` with the homogeneous piece `K · α` of `K[G]`. -/
def gradeEquiv (g : G) : K ≃ₗ[K] MonoidAlgebra.grade K (A := K) G g :=
  LinearEquiv.ofInjective _ (lsingle_injective g)

instance (g : G) : Module.Free K (MonoidAlgebra.grade K (A := K) G g) :=
  Module.Free.of_equiv (gradeEquiv g)

instance (g : G) : Module.Finite K (MonoidAlgebra.grade K (A := K) G g) :=
  Module.Finite.equiv (gradeEquiv g)

/-- The homogeneous pieces of `K[G]` are all one-dimensional. -/
theorem finrank_grade (g : G) :
    Module.finrank K (MonoidAlgebra.grade K (A := K) G g) = 1 := by
  have dims := (gradeEquiv (K := K) g).finrank_eq
  rw [← dims, Module.finrank_self]

/-- The grading `Lα = K · α` makes `K[G]` a `G`-algebra. -/
theorem groupRing_isGroupGradedAlgebra : IsGroupGradedAlgebra
    (MonoidAlgebra.grade K (A := K) G) := by
  let back : (G →₀ K) →ₗ[K] MonoidAlgebra K G :=
    (MonoidAlgebra.coeffLinearEquiv K
      (S := K) (M := G)).symm.toLinearMap
  have pieces : ∀ g : G, MonoidAlgebra.grade K (A := K) G g =
      (LinearMap.range (Finsupp.lsingle (R := K) (M := K) g)).map back :=
    fun g => LinearMap.range_comp _ _
  refine
    { independent := ?_
      iSup_eq_top := ?_
      one_mem := LinearMap.mem_range.mpr ⟨1, rfl⟩
      mul_mem := fun _ _ _ _ hp hq => ?_
      projective := fun g => Module.Projective.of_equiv (gradeEquiv g)
      finite := fun g => Module.Finite.equiv (gradeEquiv g) }
  · rw [show MonoidAlgebra.grade K (A := K) G = _ from funext pieces]
    exact back.iSupIndep_map (MonoidAlgebra.coeffLinearEquiv K).symm.injective
      (iSupIndep_range_lsingle G K K)
  · rw [iSup_congr pieces, ← Submodule.map_iSup, Finsupp.iSup_lsingle_range,
      Submodule.map_top, LinearMap.range_eq_top]
    exact (MonoidAlgebra.coeffLinearEquiv K
      (S := K) (M := G)).symm.surjective
  · rcases LinearMap.mem_range.1 hp with ⟨c, rfl⟩
    rcases LinearMap.mem_range.1 hq with ⟨d, rfl⟩
    exact LinearMap.mem_range.2 ⟨c * d, by simp⟩

/-- The induced form turns the `G`-algebra `K[G]` into a Frobenius `G`-algebra. -/
theorem groupRing_isGroupGradedFrobenius : IsGroupGradedFrobenius
    (MonoidAlgebra.grade K (A := K) G) (inducedForm (LinearMap.mul K K) G) := by
  classical
  have base : IsGroupGradedAlgebra (MonoidAlgebra.grade K (A := K) G) :=
    groupRing_isGroupGradedAlgebra
  have mulBij : Function.Bijective (LinearMap.mul K K) := by
    refine ⟨?_, ?_⟩
    · intro c d hcd
      simpa using LinearMap.congr_fun hcd 1
    · intro f
      exact ⟨f 1, LinearMap.ext_ring (by simp)⟩
  refine
    { toIsGroupGradedAlgebra := base
      isSymm := ⟨fun p q => ?_⟩
      orthogonal := fun g h hgh p hp q hq => ?_
      isPerfPair := fun g => ?_
      assoc := fun p q r => by rw [inducedForm_mul_apply, inducedForm_mul_apply, mul_assoc] }
  · rw [inducedForm_mul_apply p q, inducedForm_mul_apply q p]
    exact coeff_one_mul_comm p q
  · rcases LinearMap.mem_range.1 hp with ⟨c, rfl⟩
    rcases LinearMap.mem_range.1 hq with ⟨d, rfl⟩
    simp only [MonoidAlgebra.lsingle_apply]
    rw [inducedForm_mul_single, if_neg hgh]
  · have perfect := LinearMap.IsPerfPair.of_bijective _ mulBij
    refine LinearMap.IsPerfPair.congr
      (LinearMap.mul K K) (gradeEquiv g).symm (gradeEquiv g⁻¹).symm _ ?_
    ext
    change inducedForm (LinearMap.mul K K) G
      (MonoidAlgebra.single g 1) (MonoidAlgebra.single g⁻¹ 1) = 1 * 1
    rw [inducedForm_mul_single]
    exact if_pos (mul_inv_cancel g)

/-- Conjugating by `β` leaves the coefficient of `1` unchanged. -/
theorem coeff_one_action (h : G) (p : MonoidAlgebra K G) :
    (groupAlgebraAction K K G h p).coeff 1 = p.coeff 1 := by
  classical
  induction p using MonoidAlgebra.induction_linear with
  | zero =>
    simp [MonoidAlgebra.coeff_zero]
  | add u v hu hv => simp [MonoidAlgebra.coeff_add, hu, hv]
  | single g r =>
    simp only [action_single, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    exact if_congr (by simp) rfl rfl

/-- On `K[G]`, the endomorphism on the left of (3.2.4) is the scalar `k`. -/
theorem restrict_left_eq (g h : G) (c : K)
    (stable : ∀ p ∈ MonoidAlgebra.grade K (A := K) G g,
      MonoidAlgebra.lsingle (R := K) (S := K) (g * h * g⁻¹ * h⁻¹) c *
        groupAlgebraAction K K G h p ∈ MonoidAlgebra.grade K (A := K) G g) :
    (LinearMap.mulLeft K
        (MonoidAlgebra.lsingle (R := K) (S := K) (g * h * g⁻¹ * h⁻¹) c) ∘ₗ
      (groupAlgebraAction K K G h).toLinearMap).restrict stable =
        c • LinearMap.id := by
  have cancel : g * h * g⁻¹ * h⁻¹ * (h * g * h⁻¹) = g := by simp [mul_assoc]
  refine LinearMap.ext ?_
  rintro ⟨p, hp⟩
  obtain ⟨s, rfl⟩ := LinearMap.mem_range.1 hp
  refine Subtype.ext ?_
  change MonoidAlgebra.single (g * h * g⁻¹ * h⁻¹) c *
      groupAlgebraAction K K G h (MonoidAlgebra.single g s) = c • MonoidAlgebra.single g s
  rw [action_single, MonoidAlgebra.single_mul_single, MonoidAlgebra.smul_single', cancel]

/-- On `K[G]`, the endomorphism on the right of (3.2.4) is the scalar `k` as well. -/
theorem restrict_right_eq (g h : G) (c : K)
    (stable : ∀ q ∈ MonoidAlgebra.grade K (A := K) G h,
      groupAlgebraAction K K G g⁻¹
        (MonoidAlgebra.lsingle (R := K) (S := K) (g * h * g⁻¹ * h⁻¹) c * q) ∈
          MonoidAlgebra.grade K (A := K) G h) :
    ((groupAlgebraAction K K G g⁻¹).toLinearMap ∘ₗ
      LinearMap.mulLeft K
        (MonoidAlgebra.lsingle (R := K) (S := K) (g * h * g⁻¹ * h⁻¹) c)).restrict stable =
      c • LinearMap.id := by
  have cancel : g⁻¹ * (g * h * g⁻¹ * h⁻¹ * h) * g⁻¹⁻¹ = h := by simp [mul_assoc]
  refine LinearMap.ext ?_
  rintro ⟨q, hq⟩
  obtain ⟨s, rfl⟩ := LinearMap.mem_range.1 hq
  refine Subtype.ext ?_
  change groupAlgebraAction K K G g⁻¹ (MonoidAlgebra.single (g * h * g⁻¹ * h⁻¹) c *
      MonoidAlgebra.single h s) = c • MonoidAlgebra.single h s
  rw [MonoidAlgebra.single_mul_single, action_single, MonoidAlgebra.smul_single', cancel]

/-- Since `K · α` has rank one, the scalar endomorphism `k` of it has projective trace `k`. -/
theorem projectiveTrace_smul_id (g : G)
    [Module.Finite K (MonoidAlgebra.grade K (A := K) G g)]
    [Module.Projective K (MonoidAlgebra.grade K (A := K) G g)] (c : K) :
    LinearMap.projectiveTrace K (MonoidAlgebra.grade K (A := K) G g)
      (c • LinearMap.id) = c := by
  rw [projectiveTrace_eq_trace, map_smul, LinearMap.trace_id, finrank_grade]
  simp

variable (K G) in
/-- The group ring `K[G]` is a crossed `G`-algebra (Turaev, end of §3.2): the pieces are
`Lα = K · α`, the form is `η (a, b) = (a b)₁`, and `G` permutes the pieces by conjugation. -/
theorem groupRing_isCrossedGroupAlgebra : IsCrossedGroupAlgebra
    (MonoidAlgebra.grade K (A := K) G)
    (inducedForm (LinearMap.mul K K) G)
    (groupAlgebraAction K K G) := by
  have frobenius : IsGroupGradedFrobenius
      (MonoidAlgebra.grade K (A := K) G) (inducedForm (LinearMap.mul K K) G) :=
    groupRing_isGroupGradedFrobenius
  refine
    { toIsGroupGradedFrobenius := frobenius
      map_mem := fun h g p hp => ?_
      form_map := fun h p q => ?_
      map_eq_self := fun h p hp => ?_
      map_mul_eq := fun _ _ _ _ hp hq => groupAlgebraAction_mul_eq hp hq
      trace_eq := fun g h p hp _ _ _ _ stable stable' => ?_ }
  · obtain ⟨s, rfl⟩ := LinearMap.mem_range.1 hp
    refine LinearMap.mem_range.2 ⟨s, ?_⟩
    simp only [MonoidAlgebra.lsingle_apply, action_single]
  · rw [inducedForm_mul_apply p q, inducedForm_mul_apply, ← map_mul]
    exact coeff_one_action h (p * q)
  · obtain ⟨s, rfl⟩ := LinearMap.mem_range.1 hp
    simp only [MonoidAlgebra.lsingle_apply, action_single, mul_inv_cancel_right]
  · obtain ⟨s, rfl⟩ := LinearMap.mem_range.1 hp
    rw [restrict_left_eq, restrict_right_eq]
    rw [projectiveTrace_smul_id, projectiveTrace_smul_id]

end GroupRing

/-- `2πℤ`, the group of deck transformations of `Circle.exp : ℝ → S¹`, is isomorphic to `ℤ`. -/
def zmultiplesTwoPiEquivInt :
    AddSubgroup.zmultiples (2 * π) ≃+ ℤ :=
  ((AddMonoidHom.ofInjective (f := zmultiplesHom ℝ (2 * π)) fun m n hmn => by
      simpa [zmultiplesHom_apply, Real.pi_ne_zero] using hmn).trans
    (AddEquiv.addSubgroupCongr
      (AddSubgroup.range_zmultiplesHom (2 * π)))).symm

/-- The isomorphism `π₁(S¹, z) ≅ ℤ` given by the monodromy of the universal cover
`Circle.exp : ℝ → S¹`. -/
def fundamentalGroupCircleEquiv (u : Circle) :
    FundamentalGroup Circle u ≃* Multiplicative ℤ :=
  let start : Circle.exp ⁻¹' {u} :=
    ⟨(Circle.exp_surjective u).choose,
      (Circle.exp_surjective u).choose_spec⟩
  (Circle.isAddQuotientCoveringMap_exp.fundamentalGroupEquiv start).trans
    (MulOpposite.opMulEquiv.symm.trans
      (AddEquiv.toMultiplicative zmultiplesTwoPiEquivInt))

/-- `π₁(S¹, 1) = ℤ` for Turaev's order of multiplication; the order is immaterial because `ℤ` is
abelian. -/
def circleClassEquiv :
    (FundamentalGroup Circle 1)ᵐᵒᵖ ≃* Multiplicative ℤ :=
  (MulEquiv.op (fundamentalGroupCircleEquiv 1)).trans
    MulOpposite.opMulEquiv.symm

/-- `S¹` is a `K(ℤ, 1)`, as it is covered by the contractible space `ℝ`. -/
theorem isEilenbergMacLaneOne_circle :
    IsEilenbergMacLaneOne (Multiplicative ℤ) Circle where
  pathConnectedSpace := by infer_instance
  nonempty_mulEquiv u := ⟨fundamentalGroupCircleEquiv u⟩
  exists_contractible_cover :=
    ⟨ℝ, inferInstance, Circle.exp,
      Circle.isCoveringMap_exp, inferInstance⟩

/-- The surface underlying an X-disc is simply connected. -/
theorem simplyConnected_of_isDisc {S : XSurface.{0} Circle 1} (hS : S.IsDisc) :
    SimplyConnectedSpace S.W := by
  obtain ⟨e⟩ := hS
  have ball : ContractibleSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    Convex.contractibleSpace (convex_closedBall _ _)
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have total := e.contractibleSpace
  infer_instance

section PathClass

variable {T : Type*} [TopologicalSpace T] {t₀ : T}
variable {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]

/-- If `g` sends both ends of the path `σ` to `x`, this is the element of `π₁(X, x)` represented
by the image of `σ`. -/
def pathClass (f : C(P, T)) {a b : P} (γ : Path a b) (ha : f a = t₀) (hb : f b = t₀) :
    Concat T t₀ :=
  Concat.mk ((γ.map f.continuous).cast ha.symm hb.symm)

theorem mk_cast_trans {p q r : T} (γ : Path p q) (δ : Path q r)
    (hp : t₀ = p) (hq : t₀ = q) (hr : t₀ = r) :
    Concat.mk ((γ.trans δ).cast hp hr) =
      Concat.mk (γ.cast hp hq) * Concat.mk (δ.cast hq hr) := by
  subst hp
  subst hq
  subst hr
  simp only [Path.cast_rfl_rfl]
  exact (Concat.mk_mul_mk γ δ).symm

theorem mk_cast_symm {p q : T} (γ : Path p q) (hp : t₀ = p) (hq : t₀ = q) :
    Concat.mk (γ.symm.cast hq hp) = (Concat.mk (γ.cast hp hq))⁻¹ := by
  subst hp
  subst hq
  simp only [Path.cast_rfl_rfl]
  exact (Concat.inv_mk γ).symm

theorem mk_cast_congr {p q : T} {γ δ : Path p q} (hγδ : γ.Homotopic δ)
    (hp : t₀ = p) (hq : t₀ = q) :
    Concat.mk (γ.cast hp hq) = Concat.mk (δ.cast hp hq) := by
  subst hp
  subst hq
  simp only [Path.cast_rfl_rfl]
  have same := (FundamentalGroupoid.fromPath_eq_iff_homotopic γ δ).2 hγδ
  exact congrArg MulOpposite.op same

theorem pathClass_trans (f : C(P, T)) {a b c : P} (γ : Path a b) (δ : Path b c)
    (ha : f a = t₀) (hb : f b = t₀) (hc : f c = t₀) :
    pathClass f (γ.trans δ) ha hc = pathClass f γ ha hb * pathClass f δ hb hc := by
  unfold pathClass
  rw [Path.map_trans]
  exact mk_cast_trans (γ.map f.continuous) (δ.map f.continuous) ha.symm hb.symm hc.symm

theorem pathClass_symm (f : C(P, T)) {a b : P} (γ : Path a b)
    (ha : f a = t₀) (hb : f b = t₀) :
    pathClass f γ.symm hb ha = (pathClass f γ ha hb)⁻¹ := by
  unfold pathClass
  rw [← Path.map_symm]
  exact mk_cast_symm (γ.map f.continuous) ha.symm hb.symm

theorem pathClass_congr (f : C(P, T)) {a b : P} {γ δ : Path a b}
    (hγδ : γ.Homotopic δ) (ha : f a = t₀) (hb : f b = t₀) :
    pathClass f γ ha hb = pathClass f δ ha hb :=
  mk_cast_congr (hγδ.map f) ha.symm hb.symm

theorem pathClass_eq_of_apply (f : C(P, T)) (f' : C(Q, T)) {a b : P} {a' b' : Q}
    (γ : Path a b) (δ : Path a' b') (ha : f a = t₀) (hb : f b = t₀)
    (ha' : f' a' = t₀) (hb' : f' b' = t₀) (agree : ∀ s, f (γ s) = f' (δ s)) :
    pathClass f γ ha hb = pathClass f' δ ha' hb' := by
  unfold pathClass
  refine congrArg Concat.mk ?_
  ext s
  exact agree s

/-- The class is trivial when `g` is constant along the path. -/
theorem pathClass_const (f : C(P, T)) {a b : P} (γ : Path a b)
    (ha : f a = t₀) (hb : f b = t₀) (const : ∀ s, f (γ s) = t₀) :
    pathClass f γ ha hb = 1 := by
  unfold pathClass
  rw [Concat.one_eq_mk_refl]
  refine congrArg Concat.mk ?_
  ext s
  exact const s

/-- Loops in a simply connected space have trivial class. -/
theorem pathClass_simplyConnected [SimplyConnectedSpace P] (f : C(P, T)) {a : P}
    (γ : Path a a) (ha : f a = t₀) : pathClass f γ ha ha = 1 := by
  rw [pathClass_congr f (SimplyConnectedSpace.paths_homotopic γ (Path.refl a)) ha ha]
  exact pathClass_const f (Path.refl a) ha ha fun _ => ha

end PathClass

/-- The group ring `ℚ[ℤ]` as a crossed `ℤ`-algebra (Turaev, end of §3.2): `L_n = ℚ · tⁿ`, the
form `η (a, b)` reads off the coefficient of `1` in `a b`, and conjugation acts trivially. -/
def laurentCrossed :
    CrossedGroupAlgebraCat.{0} (Multiplicative ℤ) ℚ where
  carrier :=
    MonoidAlgebra ℚ (Multiplicative ℤ)
  grading :=
    MonoidAlgebra.grade ℚ (A := ℚ) (Multiplicative ℤ)
  form :=
    inducedForm (LinearMap.mul ℚ ℚ) (Multiplicative ℤ)
  action :=
    groupAlgebraAction ℚ ℚ (Multiplicative ℤ)
  isCrossed :=
    groupRing_isCrossedGroupAlgebra (Multiplicative ℤ) ℚ

/-- The primitive HQFT of Turaev with target `S¹` and trivial cocycle: every circle X-manifold `M`
has `A_M = ℚ`, and each `f_#` and each `τ(W)` is the identity map. -/
def primitiveHQFT :
    _root_.HQFT.{0} Circle 1 1 ℚ where
  space _ := ModuleCat.of ℚ ℚ
  act _ := LinearEquiv.refl ℚ ℚ
  τ _ := LinearMap.id
  projective := fun _ => inferInstanceAs (Module.Projective ℚ ℚ)
  finite := fun _ => inferInstanceAs (Module.Finite ℚ ℚ)
  act_comp _ _ _ _ := rfl
  act_isotopic _ _ _ := rfl
  tensorIso := fun _ => (TensorProduct.lid ℚ ℚ).symm
  tensorIso_natural := fun _ _ _ _ _ _ _ => by
    ext
    simp only [TensorProduct.lid_symm_apply, TensorProduct.map_id, LinearEquiv.refl_toLinearMap,
      LinearEquiv.coe_coe, LinearMap.comp_id, LinearMap.id_comp]
  tensorIso_swap := fun _ _ _ _ => by ext; simp
  tensorIso_assoc := fun _ _ _ _ _ _ _ => by ext; simp
  unitIso := fun _ _ => LinearEquiv.refl ℚ ℚ
  tensorIso_unit_right _ _ _ _ := by
    ext
    simp only [TensorProduct.lid_symm_apply, TensorProduct.map_id, TensorProduct.rid_tmul,
      LinearEquiv.coe_coe, LinearEquiv.refl_toLinearMap, LinearEquiv.refl_symm,
      LinearMap.coe_comp, LinearMap.id_apply, Function.comp_apply, one_smul]
  tensorIso_unit_left _ _ _ _ := by
    ext
    simp only [TensorProduct.lid_symm_apply, TensorProduct.map_id, TensorProduct.lid_tmul,
      LinearEquiv.coe_coe, LinearEquiv.refl_toLinearMap, LinearEquiv.refl_symm,
      LinearMap.coe_comp, LinearMap.id_apply, Function.comp_apply, smul_eq_mul, mul_one]
  τ_natural _ := rfl
  τ_disjointUnion _ := by
    ext
    simp only [TensorProduct.lid_symm_apply, TensorProduct.map_id, LinearEquiv.coe_coe,
      LinearMap.comp_id, LinearMap.id_comp]
  τ_gluing _ _ := rfl
  τ_cylinder _ := rfl
  τ_homotopy := fun _ _ _ _ _ _ _ _ _ => rfl

/-- The element `α ∈ ℤ` represented by a circle X-manifold with a parametrisation. -/
def cls (N : XManifold.{0} Circle 1 1) (p : N.CircleParam) : Multiplicative ℤ :=
  circleClassEquiv
    (pathClass N.charMap p.loop
      (N.charMap_basepoint _ p.basepoint_mem) (N.charMap_basepoint _ p.basepoint_mem))

/-- The map `A_M = ℚ → ℚ[ℤ]` on states: `v` goes to `v · tᵅ`, where `α` is the class of the
parametrised circle. -/
def primStateMap (N : XManifold.{0} Circle 1 1) (p : N.CircleParam) :
    primitiveHQFT.space N →ₗ[ℚ] laurentCrossed.carrier :=
  MonoidAlgebra.lsingle (R := ℚ) (S := ℚ) (cls N p)

theorem primStateMap_apply (N : XManifold.{0} Circle 1 1) (p : N.CircleParam) (r : ℚ) :
    primStateMap N p r = MonoidAlgebra.single (cls N p) r := rfl

/-- An X-homeomorphism that matches up two parametrisations preserves the class. -/
theorem cls_act {N N' : XManifold.{0} Circle 1 1} (e : N.XHomeomorph N')
    (p : N.CircleParam) (p' : N'.CircleParam)
    (compat : ∀ s, p'.toFun s = e.toDiffeomorph (p.toFun s)) :
    cls N' p' = cls N p := by
  have pointwise : ∀ s : unitInterval,
      N'.charMap (p'.toFun (s : ℝ)) = N.charMap (p.toFun (s : ℝ)) := fun s => by
    rw [compat, e.charMap_comp]
  unfold cls
  congr 1
  exact pathClass_eq_of_apply _ _ _ _ _ _ _ _ pointwise

/-- For an X-disc, the class of the outgoing boundary circle is trivial. -/
theorem cls_xBase₁_of_isDisc {S : XSurface.{0} Circle 1} (hS : S.IsDisc)
    (p : S.xBase₁.CircleParam) : cls S.xBase₁ p = 1 := by
  have simple := simplyConnected_of_isDisc hS
  have base : S.charMap (S.incl₁ (p.toFun 0)) = 1 :=
    S.xBase₁.charMap_basepoint _ p.basepoint_mem
  have trivial_class := pathClass_simplyConnected S.charMap
    (p.loop.map S.isClosedEmbedding₁.continuous) base
  unfold cls
  rw [pathClass_eq_of_apply S.xBase₁.charMap S.charMap p.loop
    (p.loop.map S.isClosedEmbedding₁.continuous) _ _ base base fun _ => rfl,
    trivial_class, map_one]

/-- For an X-disc, the class of the incoming boundary circle is trivial. -/
theorem cls_xBase₀_of_isDisc {S : XSurface.{0} Circle 1} (hS : S.IsDisc)
    (p : S.xBase₀.CircleParam) : cls S.xBase₀ p = 1 := by
  have simple := simplyConnected_of_isDisc hS
  have base : S.charMap (S.incl₀ (p.toFun 0)) = 1 :=
    S.xBase₀.charMap_basepoint _ p.basepoint_mem
  have trivial_class := pathClass_simplyConnected S.charMap
    (p.loop.map S.isClosedEmbedding₀.continuous) base
  unfold cls
  rw [pathClass_eq_of_apply S.xBase₀.charMap S.charMap p.loop
    (p.loop.map S.isClosedEmbedding₀.continuous) _ _ base base fun _ => rfl,
    trivial_class, map_one]

/-- The boundary circles of an X-annulus `C−+(α; β)` have equal classes: they are conjugate, and
`ℤ` is abelian. -/
theorem cls_annulus (S : XSurface.{0} Circle 1) (p₀ : S.xBase₀.CircleParam)
    (p₁ : S.xBase₁.CircleParam) (γ : Path (S.incl₀ (p₀.toFun 0)) (S.incl₁ (p₁.toFun 0)))
    (hγ : (p₁.loop.map S.isClosedEmbedding₁.continuous).Homotopic
      ((γ.symm.trans (p₀.loop.map S.isClosedEmbedding₀.continuous)).trans γ)) :
    cls S.xBase₁ p₁ = cls S.xBase₀ p₀ := by
  have base₀ : S.charMap (S.incl₀ (p₀.toFun 0)) = 1 :=
    S.xBase₀.charMap_basepoint _ p₀.basepoint_mem
  have base₁ : S.charMap (S.incl₁ (p₁.toFun 0)) = 1 :=
    S.xBase₁.charMap_basepoint _ p₁.basepoint_mem
  unfold cls
  -- move both loops into the surface
  rw [pathClass_eq_of_apply S.xBase₀.charMap S.charMap p₀.loop
      (p₀.loop.map S.isClosedEmbedding₀.continuous) _ _ base₀ base₀ fun _ => rfl,
    pathClass_eq_of_apply S.xBase₁.charMap S.charMap p₁.loop
      (p₁.loop.map S.isClosedEmbedding₁.continuous) _ _ base₁ base₁ fun _ => rfl]
  -- write the outgoing loop as a conjugate of the incoming one
  rw [pathClass_congr S.charMap hγ base₁ base₁, pathClass_trans _ _ _ base₁ base₀ base₁,
    pathClass_trans _ _ _ base₁ base₀ base₀, pathClass_symm]
  -- conjugation disappears in `ℤ`
  rw [map_mul, map_mul, map_inv, mul_right_comm, inv_mul_cancel, one_mul]

/-- Consider an X-disc with two holes `D−−+(α, β; 1, 1)`. The class of its outgoing circle is the
product `α β` of the classes of its two incoming circles. -/
theorem cls_pants
    (S : XSurface.{0} Circle 1) {M N : XManifold.{0} Circle 1 1}
    (U : M.DisjointUnion N S.xBase₀)
    (p : M.CircleParam) (q : N.CircleParam) (r : S.xBase₁.CircleParam)
    (γ : Path (S.incl₁ (r.toFun 0)) (S.incl₀ (U.i (p.toFun 0))))
    (ε : Path (S.incl₁ (r.toFun 0)) (S.incl₀ (U.j (q.toFun 0))))
    (hγ : ∀ s, S.charMap (γ s) = 1)
    (hε : ∀ s, S.charMap (ε s) = 1)
    (hr : (r.loop.map S.isClosedEmbedding₁.continuous).Homotopic
      ((γ.trans
          ((p.loop.map
            (S.isClosedEmbedding₀.continuous.comp
              U.isLocalDiffeomorph_i.contMDiff.continuous)).trans γ.symm)).trans
        (ε.trans
          ((q.loop.map
            (S.isClosedEmbedding₀.continuous.comp
              U.isLocalDiffeomorph_j.contMDiff.continuous)).trans ε.symm)))) :
    cls S.xBase₁ r = cls M p * cls N q := by
  have baseR : S.charMap (S.incl₁ (r.toFun 0)) = 1 :=
    S.xBase₁.charMap_basepoint _ r.basepoint_mem
  have baseP : S.charMap (S.incl₀ (U.i (p.toFun 0))) = 1 :=
    (U.charMap_i _).trans (M.charMap_basepoint _ p.basepoint_mem)
  have baseQ : S.charMap (S.incl₀ (U.j (q.toFun 0))) = 1 :=
    (U.charMap_j _).trans (N.charMap_basepoint _ q.basepoint_mem)
  -- each boundary loop has the same class when it is viewed inside the surface
  have outer := pathClass_eq_of_apply S.xBase₁.charMap S.charMap r.loop
    (r.loop.map S.isClosedEmbedding₁.continuous)
    (S.xBase₁.charMap_basepoint _ r.basepoint_mem)
    (S.xBase₁.charMap_basepoint _ r.basepoint_mem) baseR baseR fun _ => rfl
  have first := pathClass_eq_of_apply M.charMap S.charMap p.loop
    (p.loop.map
      (S.isClosedEmbedding₀.continuous.comp U.isLocalDiffeomorph_i.contMDiff.continuous))
    (M.charMap_basepoint _ p.basepoint_mem)
    (M.charMap_basepoint _ p.basepoint_mem) baseP baseP fun _ => (U.charMap_i _).symm
  have second := pathClass_eq_of_apply N.charMap S.charMap q.loop
    (q.loop.map
      (S.isClosedEmbedding₀.continuous.comp U.isLocalDiffeomorph_j.contMDiff.continuous))
    (N.charMap_basepoint _ q.basepoint_mem)
    (N.charMap_basepoint _ q.basepoint_mem) baseQ baseQ fun _ => (U.charMap_j _).symm
  -- the arcs `γ` and `ε` are sent to the base point, so their classes drop out of the product
  have arcP := pathClass_const S.charMap γ baseR baseP hγ
  have arcQ := pathClass_const S.charMap ε baseR baseQ hε
  have product := pathClass_congr S.charMap hr baseR baseR
  rw [pathClass_trans _ _ _ baseR baseR baseR,
    pathClass_trans _ _ _ baseR baseP baseR,
    pathClass_trans _ _ _ baseP baseP baseR,
    pathClass_trans _ _ _ baseR baseQ baseR,
    pathClass_trans _ _ _ baseQ baseQ baseR,
    pathClass_symm, pathClass_symm, arcP, arcQ] at product
  simp only [mul_one, one_mul, inv_one] at product
  unfold cls
  rw [outer, first, second, product]
  exact map_mul circleClassEquiv _ _

/-- The primitive HQFT with target `S¹ = K(ℤ, 1)` realises the crossed `ℤ`-algebra `ℚ[ℤ]` in the
sense of Turaev (Theorem 4.1, §5.2). All `A_M` are `ℚ`, all `τ` are the identity, and the state map
of a circle of class `α` is `v ↦ v · tᵅ`. This is a non-degenerate example: `ℤ` and `S¹` are both
nontrivial, and the state maps of circles in different classes land in different summands `ℚ · tᵅ`
of `ℚ[ℤ]`.
Catalogue: qt-con-construction-of-the-1-1-dimensional-hqft-with-target-k-pi-1. -/
def realizeZ_prepWitness :
    laurentCrossed.Realization.{0} Circle 1 :=
  { primitiveHQFT with
    isEilenbergMacLaneOne :=
      isEilenbergMacLaneOne_circle
    fundamentalGroupEquiv :=
      circleClassEquiv
    stateMap := primStateMap
    stateMap_injective := fun M c => lsingle_injective (K := ℚ) (cls M c)
    range_stateMap := fun _ _ => rfl
    stateMap_act := by
      intro M M' e c c' compat
      refine LinearMap.ext fun (x : ℚ) => ?_
      change MonoidAlgebra.single (cls M' c') x = MonoidAlgebra.single (cls M c) x
      rw [cls_act e c c' compat]
    τ_discPlus := by
      intro B hB _ c
      change MonoidAlgebra.single (cls B.xBase₁ c) (1 : ℚ) = 1
      rw [cls_xBase₁_of_isDisc hB.1 c]
      rfl
    τ_discMinus := by
      intro B hB _ c (x : ℚ)
      change x = inducedForm (LinearMap.mul ℚ ℚ) (Multiplicative ℤ)
        (MonoidAlgebra.single (cls B.xBase₀ c) x) (MonoidAlgebra.single 1 1)
      classical
      rw [cls_xBase₀_of_isDisc hB.1 c, inducedForm_mul_single, if_pos (mul_one 1), mul_one]
    τ_annulus := by
      intro C _ c₀ c₁ arc hArc (x : ℚ)
      change MonoidAlgebra.single (cls C.xBase₁ c₁) x =
        groupAlgebraAction ℚ ℚ (Multiplicative ℤ) _
          (MonoidAlgebra.single (cls C.xBase₀ c₀) x)
      rw [cls_annulus C c₀ c₁ arc hArc, action_single, mul_inv_cancel_comm]
    τ_pants := by
      intro C _ M N U p q r γ ε hγ hε hr (x : ℚ) (y : ℚ)
      change MonoidAlgebra.single (cls C.xBase₁ r) ((TensorProduct.lid ℚ ℚ) (x ⊗ₜ y)) =
        MonoidAlgebra.single (cls M p) x * MonoidAlgebra.single (cls N q) y
      rw [cls_pants C U p q r γ ε hγ hε hr, MonoidAlgebra.single_mul_single,
        TensorProduct.lid_tmul, smul_eq_mul] }

end HQFTCrossedAlgebraSanity.PrepZ

end

namespace HQFTCrossedAlgebraSanity.PrepA

/-- The X-annulus `ℝ/ℤ × [0, 1]` is not an X-disc `B+`, because its incoming circle `ℝ/ℤ × 0` is
nonempty. Hence `IsDiscPlus` is not the predicate that always holds: it fails at a concrete
X-surface. Whether it ever holds is left open here, since no explicit X-disc is available at this
point.
Catalogue: qt-con-the-x-discs-b-and-b. -/
theorem not_isDiscPlus_annulusX : ¬ XSurface.IsDiscPlus annulusX :=
  fun disc => disc.2.false (0 : Circ)

/-- The X-annulus `ℝ/ℤ × [0, 1]` is not an X-disc `B−`, because its outgoing circle `ℝ/ℤ × 1` is
nonempty. Hence `IsDiscMinus` is not the predicate that always holds: it fails at a concrete
X-surface. Whether it ever holds is left open here, since no explicit X-disc is available at this
point.
Catalogue: qt-con-the-x-discs-b-and-b. -/
theorem not_isDiscMinus_annulusX : ¬ XSurface.IsDiscMinus annulusX :=
  fun disc => disc.2.false (0 : Circ)

end HQFTCrossedAlgebraSanity.PrepA

namespace HQFTCrossedAlgebraSanity.PrepC

/-- The loop of the standard parametrisation `t ↦ exp(2πit)` of `(S¹, 1)` passes through `−1` at
`t = 1/2`. It is therefore not the constant loop, whose value there would be `1`. -/
theorem circleParamX_prepWitness_loop_half : circleParamX_prepWitness.loop
    ⟨1 / 2, by norm_num, by norm_num⟩ = (-1 : Circle) := by
  have angle : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
  have time : ((⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) : ℝ) = 1 / 2 := rfl
  rw [circleParamX_prepWitness_loop_apply, time, angle]
  refine Circle.ext ?_
  rw [Circle.coe_neg, Circle.coe_one, Circle.coe_exp, Complex.exp_pi_mul_I]

end HQFTCrossedAlgebraSanity.PrepC
