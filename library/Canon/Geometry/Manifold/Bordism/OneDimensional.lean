import Canon.Geometry.Manifold.Bordism.Cubical
import Canon.Geometry.Manifold.Bordism.FramedOne
import Canon.CategoryTheory.Monoidal.Functor.Strong
import Canon.Geometry.Manifold.GenericMap.SheetData
import Canon.Lemmas.Geometry.Manifold.JetBundle.Pi
import Canon.Lemmas.Manifold.ConnectedSum.BallChart
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.VectorField.Pullback
import Canon.Geometry.Manifold.Bordism.OneDimensional.Oriented
import Canon.Geometry.Manifold.Bordism.OneDimensional.ZigzagPresentation

open Set Topology CategoryTheory MonoidalCategory Manifold Module ClosedOrientedManifold
open scoped Manifold ContDiff

noncomputable section

universe u

local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)
local notation "𝓠" m:max => modelWithCornersEuclideanQuadrant m

section FiberwiseOrientedMetric

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']

/-- `R(p)` for a submersion `p : M → U` (`dp` surjective everywhere) with `1`-dimensional fibres
(`dim M = dim U + 1`): a fiberwise Riemannian metric with a fiberwise orientation, recorded by its
positive unit vector field `v` (which, the fibres being `1`-dimensional, determines and is
determined by the pair): a smooth vertical (`dp(v) = 0`) nowhere vanishing vector field.
See more: Grady–Pavlov, The geometric cobordism hypothesis, §6.1, p. 58, prose.
Catalogue: qt-def-the-sheaf-r-of-fiberwise-oriented-riemannian-metrics-in-dime. -/
structure Manifold.FiberwiseOrientedMetric (I : ModelWithCorners ℝ E H)
    (J : ModelWithCorners ℝ E' H') {M U : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [TopologicalSpace U] [ChartedSpace H' U] (p : M → U)
    (hp : ∀ x, Function.Surjective (mfderiv I J p x)) (hdim : finrank ℝ E = finrank ℝ E' + 1)
    where
  /-- The positive unit vector of the fibre at `x`. -/
  toFun : ∀ x : M, TangentSpace I x
  contMDiff_toFun : ContMDiff I I.tangent ∞ fun x => (⟨x, toFun x⟩ : TangentBundle I M)
  mfderiv_toFun : ∀ x, mfderiv I J p x (toFun x) = 0
  ne_zero : ∀ x, toFun x ≠ 0

variable [CompleteSpace E] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {M U M' U' : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace U] [ChartedSpace H' U] [TopologicalSpace M'] [ChartedSpace H M']
  [IsManifold I ∞ M'] [TopologicalSpace U'] [ChartedSpace H' U'] {p : M → U} {p' : M' → U'}
  {hp : ∀ x, Function.Surjective (mfderiv I J p x)}
  {hp' : ∀ x, Function.Surjective (mfderiv I J p' x)} {hdim : finrank ℝ E = finrank ℝ E' + 1}

/-- Auxiliary: the restriction `R(p) → R(p')` along a local diffeomorphism `i : M' → M` over a
local diffeomorphism `j : U' → U`, with `p ∘ i = j ∘ p'`, `M'` and `U'` on the models of `M` and
`U`: it pulls `v` back through the invertible `dᵢ` (`VectorField.mpullback`).
See more: Grady–Pavlov, The geometric cobordism hypothesis, §6.1, p. 58, prose (auxiliary; the
printed notion is `Manifold.FiberwiseOrientedMetric.restrict`).
Catalogue: qt-def-the-sheaf-r-of-fiberwise-oriented-riemannian-metrics-in-dime. -/
def Manifold.FiberwiseOrientedMetric.restrictEtale (v : FiberwiseOrientedMetric I J p hp hdim)
    {i : M' → M} {j : U' → U} (hi : IsLocalDiffeomorph I I ∞ i)
    (hj : IsLocalDiffeomorph J J ∞ j) (hpi : p ∘ i = j ∘ p') :
    FiberwiseOrientedMetric I J p' hp' hdim where
  toFun := VectorField.mpullback I I i v.toFun
  contMDiff_toFun :=
    have hn : (∞ : WithTop ℕ∞) ≠ 0 := WithTop.coe_ne_zero.mpr ENat.top_ne_zero
    v.contMDiff_toFun.mpullback_vectorField hi.contMDiff
      (fun x => ⟨(hi x).mfderivToContinuousLinearEquiv hn, rfl⟩) ENat.coe_top_add_one.le
  mfderiv_toFun x := by
    have hn : (∞ : WithTop ℕ∞) ≠ 0 := WithTop.coe_ne_zero.mpr ENat.top_ne_zero
    have hinv : (mfderiv I I i x).IsInvertible :=
      ⟨(hi x).mfderivToContinuousLinearEquiv hn, rfl⟩
    have hjinv : (mfderiv J J j (p' x)).IsInvertible :=
      ⟨(hj (p' x)).mfderivToContinuousLinearEquiv hn, rfl⟩
    by_cases hdp' : MDifferentiableAt I J p' x
    · by_cases hdp : MDifferentiableAt I J p (i x)
      · refine hjinv.injective ?_
        have h := congrArg (fun f => mfderiv I J f x (VectorField.mpullback I I i v.toFun x)) hpi
        rw [mfderiv_comp x hdp ((hi x).mdifferentiableAt hn),
          mfderiv_comp x ((hj (p' x)).mdifferentiableAt hn) hdp'] at h
        simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, VectorField.mpullback_apply,
          hinv.self_apply_inverse, v.mfderiv_toFun] at h
        rw [map_zero]
        exact h.symm
      · obtain ⟨a, ha⟩ := hp (i x) (mfderiv I J p' x (VectorField.mpullback I I i v.toFun x))
        rw [mfderiv_zero_of_not_mdifferentiableAt hdp] at ha
        exact ha.symm
    · rw [mfderiv_zero_of_not_mdifferentiableAt hdp']
      rfl
  ne_zero x h := by
    have hn : (∞ : WithTop ℕ∞) ≠ 0 := WithTop.coe_ne_zero.mpr ENat.top_ne_zero
    have hinv : (mfderiv I I i x).IsInvertible :=
      ⟨(hi x).mfderivToContinuousLinearEquiv hn, rfl⟩
    refine v.ne_zero (i x) ?_
    rw [← hinv.self_apply_inverse (v.toFun (i x))]
    exact (congrArg (mfderiv I I i x) h).trans (map_zero _)

end FiberwiseOrientedMetric

section FiberwiseOrientedMetricRestrict

variable {E H E' H' F G F' G' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] [TopologicalSpace G'] {I : ModelWithCorners ℝ E H}
  {J : ModelWithCorners ℝ E' H'} {I' : ModelWithCorners ℝ F G} {J' : ModelWithCorners ℝ F' G'}
  {M U M' U' : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace U] [ChartedSpace H' U] [TopologicalSpace M'] [ChartedSpace G M']
  [IsManifold I' ∞ M'] [TopologicalSpace U'] [ChartedSpace G' U'] {p : M → U} {p' : M' → U'}
  {hp : ∀ x, Function.Surjective (mfderiv I J p x)}
  {hp' : ∀ x, Function.Surjective (mfderiv I' J' p' x)} {hdim : finrank ℝ E = finrank ℝ E' + 1}
  {hdim' : finrank ℝ F = finrank ℝ F' + 1}

/-- `w ∈ R(p')` is the restriction of `v ∈ R(p)` along `(i, j)`, with `M'`, `U'` on their own
models: `i` and `j` are smooth, `p ∘ i = j ∘ p'`, and `dᵢ (w x) = v (i x)` for every `x`.
See more: Grady–Pavlov, The geometric cobordism hypothesis, §6.1, p. 58, prose.
Catalogue: qt-def-the-sheaf-r-of-fiberwise-oriented-riemannian-metrics-in-dime. -/
def Manifold.FiberwiseOrientedMetric.IsRestriction (v : FiberwiseOrientedMetric I J p hp hdim)
    (i : M' → M) (j : U' → U) (w : FiberwiseOrientedMetric I' J' p' hp' hdim') : Prop :=
  ContMDiff I' I ∞ i ∧ ContMDiff J' J ∞ j ∧ p ∘ i = j ∘ p' ∧
    ∀ x, mfderiv I' I i x (w.toFun x) = v.toFun (i x)

/-- The restriction map `R(p) → R(p')` of the presheaf `R` along a fiberwise open embedding: a
smooth `i : M' → M` over a smooth `j : U' → U`, `p ∘ i = j ∘ p'`, with `M'`, `U'` on their own
models (`p'` smooth, `U'` a manifold), `dᵢ` mapping `ker dp'` bijectively onto `ker dp`. The
field is the unique vertical `w` with `dᵢ (w x) = v (i x)` (`IsRestriction`); it is smooth, as
the inverse, near each point, of `u ↦ (dp' u, φ (dᵢ u))` in coordinates. Base change along any
smooth `j` (evaluation at `U' = ∗` among them) is covered; `j` and the square record the
morphism, the construction reads `i`, `p'` and the kernels only. Width: `hker` asks fibrewise
étale only; injectivity of `i` on fibres is not asked: wider than fiberwise open embeddings.
Not claimed: `R` as a functor on
`FEmb₁`, nor its gluing condition.
See more: Grady–Pavlov, The geometric cobordism hypothesis, §6.1, p. 58, prose.
Catalogue: qt-def-the-sheaf-r-of-fiberwise-oriented-riemannian-metrics-in-dime. -/
def Manifold.FiberwiseOrientedMetric.restrict [IsManifold J' ∞ U']
    (v : FiberwiseOrientedMetric I J p hp hdim) {i : M' → M} {j : U' → U}
    (hp's : ContMDiff I' J' ∞ p') (hi : ContMDiff I' I ∞ i) (_hj : ContMDiff J' J ∞ j)
    (_hpi : p ∘ i = j ∘ p')
    (hker : ∀ x, Set.BijOn (mfderiv I' I i x) {w | mfderiv I' J' p' x w = 0}
      {u | mfderiv I J p (i x) u = 0}) :
    FiberwiseOrientedMetric I' J' p' hp' hdim' where
  toFun x := Function.invFunOn (mfderiv I' I i x) {w | mfderiv I' J' p' x w = 0} (v.toFun (i x))
  contMDiff_toFun := by
    have hsmul : ∀ (y : M) (u : TangentSpace I y), mfderiv I J p y u = 0 →
        ∃ a : ℝ, a • v.toFun y = u := by
      intro y u hu
      have hE : FiniteDimensional ℝ (TangentSpace I y) := Module.finite_of_finrank_pos (by
        change 0 < finrank ℝ E; omega)
      let f : TangentSpace I y →ₗ[ℝ] TangentSpace J (p y) := (mfderiv I J p y).toLinearMap
      have hf : Function.Surjective f := hp y
      have hE' : FiniteDimensional ℝ (TangentSpace J (p y)) := Module.Finite.of_surjective f hf
      have hk : finrank ℝ (LinearMap.ker f) = 1 := by
        have h := LinearMap.finrank_range_add_finrank_ker f
        rw [LinearMap.range_eq_top.2 hf, finrank_top] at h
        change finrank ℝ E' + _ = finrank ℝ E at h
        omega
      obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨v.toFun y, v.mfderiv_toFun y⟩ :
        LinearMap.ker f) (fun h => v.ne_zero y (congrArg Subtype.val h))).1 hk ⟨u, hu⟩
      exact ⟨c, congrArg Subtype.val hc⟩
    suffices H : ∀ w : ∀ x : M', TangentSpace I' x, (∀ x, mfderiv I' J' p' x (w x) = 0) →
        (∀ x, mfderiv I' I i x (w x) = v.toFun (i x)) →
        ContMDiff I' I'.tangent ∞ (fun x => (⟨x, w x⟩ : TangentBundle I' M')) from
      H _ (fun x => Function.invFunOn_mem ((hker x).surjOn (v.mfderiv_toFun (i x))))
        (fun x => Function.invFunOn_eq ((hker x).surjOn (v.mfderiv_toFun (i x))))
    intro w hw0 hw x₀
    have hF : FiniteDimensional ℝ F := Module.finite_of_finrank_pos (by omega)
    have hF₀ : FiniteDimensional ℝ (TangentSpace I' x₀) := hF
    have hF' : FiniteDimensional ℝ F' :=
      (Module.Finite.of_surjective (mfderiv I' J' p' x₀).toLinearMap (hp' x₀) :
        FiniteDimensional ℝ (TangentSpace J' (p' x₀)))
    have hmn : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := ENat.coe_top_add_one.le
    set eM := trivializationAt F (TangentSpace I' (M := M')) x₀
    set eU := trivializationAt F' (TangentSpace J' (M := U')) (p' x₀)
    set eN := trivializationAt E (TangentSpace I (M := M)) (i x₀)
    let P : M' → F →L[ℝ] F' := inTangentCoordinates I' J' id p' (fun x => mfderiv I' J' p' x) x₀
    let D : M' → F →L[ℝ] E := inTangentCoordinates I' I id i (fun x => mfderiv I' I i x) x₀
    let Vc : M' → E := fun x => (eN ⟨i x, v.toFun (i x)⟩).2
    have hP : ContMDiffAt I' 𝓘(ℝ, F →L[ℝ] F') ∞ P x₀ := (hp's x₀).mfderiv_const hmn
    have hD : ContMDiffAt I' 𝓘(ℝ, F →L[ℝ] E) ∞ D x₀ := (hi x₀).mfderiv_const hmn
    have hV : ContMDiffAt I' 𝓘(ℝ, E) ∞ Vc x₀ := by
      have h := (Bundle.contMDiffAt_section (i x₀)).1 (v.contMDiff_toFun (i x₀))
      exact h.comp x₀ (hi x₀)
    have hb : ∀ x (hx : x ∈ eM.baseSet) (hx' : p' x ∈ eU.baseSet) (hx'' : i x ∈ eN.baseSet),
        (∀ c, P x c = eU.continuousLinearEquivAt ℝ (p' x) hx'
          (mfderiv I' J' p' x ((eM.continuousLinearEquivAt ℝ x hx).symm c))) ∧
        (∀ c, D x c = eN.continuousLinearEquivAt ℝ (i x) hx''
          (mfderiv I' I i x ((eM.continuousLinearEquivAt ℝ x hx).symm c))) := by
      intro x hx hx' hx''
      refine ⟨fun c => ?_, fun c => ?_⟩
      · simp only [P, inTangentCoordinates, id]
        rw [ContinuousLinearMap.inCoordinates_eq hx hx']
        rfl
      · simp only [D, inTangentCoordinates, id]
        rw [ContinuousLinearMap.inCoordinates_eq hx hx'']
        rfl
    have hVc : ∀ x (hx'' : i x ∈ eN.baseSet),
        Vc x = eN.continuousLinearEquivAt ℝ (i x) hx'' (v.toFun (i x)) := fun x hx'' =>
      (Bundle.Trivialization.continuousLinearEquivAt_apply' (R := ℝ) eN ⟨i x, v.toFun (i x)⟩
        hx'').symm
    have hV0 : Vc x₀ ≠ 0 := by
      intro h
      have hb0 : i x₀ ∈ eN.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
      rw [hVc x₀ hb0] at h
      exact v.ne_zero (i x₀) ((eN.continuousLinearEquivAt ℝ (i x₀) hb0).map_eq_zero_iff.1 h)
    have hE : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
    obtain ⟨φ₀, hφ₀⟩ : ∃ φ : Module.Dual ℝ E, φ (Vc x₀) ≠ 0 := by
      by_contra h
      exact hV0 ((Module.forall_dual_apply_eq_zero_iff ℝ _).1 fun φ =>
        not_not.1 fun h' => h ⟨φ, h'⟩)
    let φ : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap φ₀
    have hφ0 : φ (Vc x₀) ≠ 0 := hφ₀
    let K : M' → F →L[ℝ] F' × ℝ := fun x => (P x).prod (φ.comp (D x))
    have hK : ContMDiffAt I' 𝓘(ℝ, F →L[ℝ] F' × ℝ) ∞ K x₀ :=
      ((ContinuousLinearMap.prodₗᵢ (E := F) (F := F') (G := ℝ) (𝕜 := ℝ)
        ℝ).toContinuousLinearEquiv.contDiff (n := ∞)).comp_contMDiffAt
        (hP.prodMk_space ((contMDiffAt_const (c := φ)).clm_comp hD))
    have hinj : ∀ x (hx : x ∈ eM.baseSet) (hx' : p' x ∈ eU.baseSet)
        (hx'' : i x ∈ eN.baseSet), φ (Vc x) ≠ 0 → (K x).IsInvertible := by
      intro x hx hx' hx'' hφx
      have hK : Function.Injective (K x) := by
        refine (injective_iff_map_eq_zero (K x)).2 fun c hc => ?_
        have h1 : P x c = 0 := congrArg Prod.fst hc
        have h2 : φ (D x c) = 0 := congrArg Prod.snd hc
        rw [(hb x hx hx' hx'').1 c] at h1
        have h0 := (eU.continuousLinearEquivAt ℝ (p' x) hx').map_eq_zero_iff.1 h1
        obtain ⟨a, ha⟩ := hsmul (i x) _ ((hker x).mapsTo h0)
        rw [(hb x hx hx' hx'').2 c, ← ha, map_smul, ← hVc x hx'', map_smul, smul_eq_mul] at h2
        have ha0 : a = 0 := (mul_eq_zero.1 h2).resolve_right hφx
        rw [ha0, zero_smul] at ha
        have hw' := (hker x).injOn h0 (show mfderiv I' J' p' x 0 = 0 from map_zero _)
          (ha.symm.trans (map_zero _).symm)
        have := congrArg (eM.continuousLinearEquivAt ℝ x hx) hw'
        rwa [ContinuousLinearEquiv.apply_symm_apply, map_zero] at this
      let e := (LinearMap.linearEquivOfInjective (K x : F →ₗ[ℝ] F' × ℝ) hK
        (by rw [finrank_prod, finrank_self]; exact hdim')).toContinuousLinearEquiv
      exact ⟨e, rfl⟩
    have hinv0 := hinj x₀ (FiberBundle.mem_baseSet_trivializationAt' _)
      (FiberBundle.mem_baseSet_trivializationAt' _) (FiberBundle.mem_baseSet_trivializationAt' _)
      hφ0
    have hc : ContMDiffAt I' 𝓘(ℝ, F) ∞ (fun x => (K x).inverse (0, φ (Vc x))) x₀ :=
      (hinv0.contDiffAt_map_inverse.comp_contMDiffAt hK).clm_apply
        (contMDiffAt_const.prodMk_space (φ.contDiff.comp_contMDiffAt hV))
    refine (Bundle.contMDiffAt_section x₀).2 (hc.congr_of_eventuallyEq ?_)
    filter_upwards [eM.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' _),
      (hp's x₀).continuousAt.preimage_mem_nhds
        (eU.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' _)),
      (hi x₀).continuousAt.preimage_mem_nhds
        (eN.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' _)),
      (φ.continuous.continuousAt.comp hV.continuousAt).eventually_ne hφ0] with x hx hx' hx'' hφx
    have hKx : K x ((eM ⟨x, w x⟩).2) = (0, φ (Vc x)) := by
      rw [← Bundle.Trivialization.continuousLinearEquivAt_apply' (R := ℝ) eM ⟨x, w x⟩ hx]
      refine Prod.ext ?_ ?_
      · change P x _ = 0
        rw [(hb x hx hx' hx'').1, ContinuousLinearEquiv.symm_apply_apply, hw0, map_zero]
      · change φ (D x _) = φ (Vc x)
        rw [(hb x hx hx' hx'').2, ContinuousLinearEquiv.symm_apply_apply, hw, hVc x hx'']
    change _ = (K x).inverse (0, φ (Vc x))
    rw [← hKx, (hinj x hx hx' hx'' hφx).inverse_apply_self]
  mfderiv_toFun x := Function.invFunOn_mem ((hker x).surjOn (v.mfderiv_toFun (i x)))
  ne_zero x h := v.ne_zero (i x) <| by
    rw [← Function.invFunOn_eq ((hker x).surjOn (v.mfderiv_toFun (i x)))]
    exact (congrArg (mfderiv I' I i x) h).trans (map_zero _)

end FiberwiseOrientedMetricRestrict

/-- A `k`-morphism of `Bord^SO_n`, the source of the forgetful functor `α`, for any `n ≥ k`: an
oriented `k`-dimensional `k`-bordism. So an object is a finite set of points with signs, and a
`1`-morphism is an oriented curve between two such sets.
See more: Lurie, On the classification of topological field theories, Remark 2.5.9.
See more: Lurie, On the classification of topological field theories, §3.2, unnumbered.
Catalogue: qt-con-forgetful-functor-from-g-structured-bordisms-to-unoriented-b. -/
structure OrientedCubicalBordism (k : ℕ) extends CubicalBordism.{u} k k where
  /-- In each direction the faces are constant in the later ones. -/
  isKBordism : toCubicalBordism.IsKBordism
  /-- The orientation. -/
  orientation : TangentOrientation (𝓠 k) carrier k

namespace OrientedCubicalBordism

variable {k : ℕ}

/-- The forgetful map `α` of `Bord^G_n → Bord_n` on `k`-morphisms, `χ : SO(n) → O(n)`: forget
the orientation.
See more: Lurie, On the classification of topological field theories, §3.2, unnumbered.
Catalogue: qt-con-forgetful-functor-from-g-structured-bordisms-to-unoriented-b. -/
def forget (B : OrientedCubicalBordism.{u} k) : {M : CubicalBordism.{u} k k // M.IsKBordism} :=
  ⟨B.toCubicalBordism, B.isKBordism⟩

end OrientedCubicalBordism

namespace CubicalBordism

variable {k n : ℕ}

/-- The cubical bordism with the incoming and the outgoing part exchanged in the last direction. -/
def reverse (M : CubicalBordism.{u} k n) : CubicalBordism.{u} k n :=
  { M with
    faceIn := fun i => if (i : ℕ) + 1 = k then M.faceOut i else M.faceIn i
    faceOut := fun i => if (i : ℕ) + 1 = k then M.faceIn i else M.faceOut i
    isClosed_faceIn := fun i => by
      split_ifs; exacts [M.isClosed_faceOut i, M.isClosed_faceIn i]
    isClosed_faceOut := fun i => by
      split_ifs; exacts [M.isClosed_faceIn i, M.isClosed_faceOut i]
    union_eq := fun i => by
      split_ifs; exacts [(union_comm _ _).trans (M.union_eq i), M.union_eq i]
    disjoint := fun i => by split_ifs; exacts [(M.disjoint i).symm, M.disjoint i] }

/-- The reflection of the last coordinate of a cube. -/
def reflectLast {m : ℕ} (t : Fin m → unitInterval) (l : Fin m) : unitInterval :=
  if (l : ℕ) + 1 = m then unitInterval.symm (t l) else t l

/-- Reflecting twice changes nothing. -/
theorem reflectLast_reflectLast {m : ℕ} (t : Fin m → unitInterval) :
    reflectLast (reflectLast t) = t := by
  ext l
  unfold reflectLast
  split_ifs <;> simp

/-- The reflection is smooth. -/
theorem contMDiff_reflectLast (m : ℕ) :
    ContMDiff (ModelWithCorners.pi fun _ : Fin m => 𝓡∂ 1)
      (ModelWithCorners.pi fun _ : Fin m => 𝓡∂ 1) ∞ (reflectLast (m := m)) := by
  refine Manifold.contMDiff_pi (fun _ : Fin m => 𝓡∂ 1) fun l => ?_
  have hl : ContMDiff (ModelWithCorners.pi fun _ : Fin m => 𝓡∂ 1) (𝓡∂ 1) ∞
      fun t : Fin m → unitInterval => t l := 
    Manifold.contMDiff_pi_apply (fun _ : Fin m => 𝓡∂ 1) l
  unfold reflectLast
  split_ifs
  · rw [contMDiff_iff_comp_subtypeVal_Icc]
    exact ⟨unitInterval.continuous_symm.comp hl.continuous,
      contMDiff_const.sub (contMDiff_subtypeVal_Icc.comp hl)⟩
  · exact hl

/-- Exchanging the two parts in the last direction keeps a `k`-bordism a `k`-bordism. -/
theorem IsKBordism.reverse {M : CubicalBordism.{u} k n} (hM : M.IsKBordism) :
    M.reverse.IsKBordism := by
  rw [IsKBordism] at hM ⊢
  intro i S hS
  have hin : ∀ j, M.reverse.faceIn j = if (j : ℕ) + 1 = k then M.faceOut j else M.faceIn j :=
    fun _ => rfl
  have hout : ∀ j, M.reverse.faceOut j = if (j : ℕ) + 1 = k then M.faceIn j else M.faceOut j :=
    fun _ => rfl
  have hS' : S ∈ ({M.faceIn i, M.faceOut i} : Set (Set M.carrier)) := by
    rcases hS with hS | hS
    · rw [hS, hin]
      split_ifs
      exacts [.inr rfl, .inl rfl]
    · rw [mem_singleton_iff.1 hS, hout]
      split_ifs
      exacts [.inl rfl, .inr rfl]
  obtain ⟨d, hd, N, hN, e, he, hr, hlt, hgt⟩ := hM i S hS'
  have hprod : ContMDiff ((𝓠 d).prod (ModelWithCorners.pi fun _ : Fin (k - 1 - i) => 𝓡∂ 1))
      ((𝓠 d).prod (ModelWithCorners.pi fun _ : Fin (k - 1 - i) => 𝓡∂ 1)) ∞
      fun p : N.carrier × (Fin (k - 1 - i) → unitInterval) => (p.1, reflectLast p.2) :=
    contMDiff_fst.prodMk ((contMDiff_reflectLast _).comp contMDiff_snd)
  let φ : Diffeomorph ((𝓠 d).prod (ModelWithCorners.pi fun _ : Fin (k - 1 - i) => 𝓡∂ 1))
      ((𝓠 d).prod (ModelWithCorners.pi fun _ : Fin (k - 1 - i) => 𝓡∂ 1))
      (N.carrier × (Fin (k - 1 - i) → unitInterval))
      (N.carrier × (Fin (k - 1 - i) → unitInterval)) ∞ :=
    { toFun p := (p.1, reflectLast p.2)
      invFun p := (p.1, reflectLast p.2)
      left_inv p := Prod.ext rfl (reflectLast_reflectLast p.2)
      right_inv p := Prod.ext rfl (reflectLast_reflectLast p.2)
      contMDiff_toFun := hprod
      contMDiff_invFun := hprod }
  refine ⟨d, hd, N, hN, e ∘ φ, he.comp_diffeomorph φ, (φ.surjective.range_comp e).trans hr,
    fun j => ?_, fun l j hj => ?_⟩
  · have hj : ¬ ((j.castLE i.2.le : Fin k) : ℕ) + 1 = k := by
      have := j.2
      have := i.2
      simp only [Fin.val_castLE]
      omega
    rw [hin, hout, if_neg hj, if_neg hj]
    exact ⟨congrArg (φ ⁻¹' ·) (hlt j).1, congrArg (φ ⁻¹' ·) (hlt j).2⟩
  · have hjl : (j : ℕ) + 1 = k ↔ (l : ℕ) + 1 = k - 1 - i := by
      have := l.2
      have := j.2
      omega
    have h := hgt l j hj
    rw [hin, hout]
    by_cases hl : (l : ℕ) + 1 = k - 1 - i
    · rw [if_pos (hjl.2 hl), if_pos (hjl.2 hl)]
      refine ⟨(congrArg (φ ⁻¹' ·) h.2).trans (Set.ext fun p => ?_),
        (congrArg (φ ⁻¹' ·) h.1).trans (Set.ext fun p => ?_)⟩
      · show reflectLast p.2 l = 1 ↔ p.2 l = 0
        rw [reflectLast, if_pos hl, unitInterval.symm_eq_one]
      · show reflectLast p.2 l = 0 ↔ p.2 l = 1
        rw [reflectLast, if_pos hl, unitInterval.symm_eq_zero]
    · rw [if_neg (mt hjl.1 hl), if_neg (mt hjl.1 hl)]
      refine ⟨(congrArg (φ ⁻¹' ·) h.1).trans (Set.ext fun p => ?_),
        (congrArg (φ ⁻¹' ·) h.2).trans (Set.ext fun p => ?_)⟩
      · show reflectLast p.2 l = 0 ↔ p.2 l = 0
        rw [reflectLast, if_neg hl]
      · show reflectLast p.2 l = 1 ↔ p.2 l = 1
        rw [reflectLast, if_neg hl]

end CubicalBordism

/-- The inverse `B̄ : N → M` of `B : M → N`: the opposite orientation, incoming and outgoing
faces swapped in the last direction `k - 1` (the one in which `B` goes from `M` to `N`).
See more: Lurie, On the classification of topological field theories, Remark 2.5.9.
Catalogue: qt-con-forgetful-functor-from-g-structured-bordisms-to-unoriented-b. -/
def OrientedCubicalBordism.reverse {k : ℕ} (B : OrientedCubicalBordism.{u} k) :
    OrientedCubicalBordism.{u} k where
  toCubicalBordism := B.toCubicalBordism.reverse
  isKBordism := B.isKBordism.reverse
  orientation := B.orientation.neg
