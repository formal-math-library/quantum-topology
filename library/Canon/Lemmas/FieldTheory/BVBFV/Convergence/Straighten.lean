/-
Changes to charts centred at given points, in the interior and on the boundary.
-/
import Canon.FieldTheory.BVBFV.PolarisedManifold
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.PairBound
import Canon.Lemmas.Manifold.Integral.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Changes to centred charts

Configurations near a given one are read in the charts centred at its points.  A boundary point
is read by the horizontal coordinates of the chart of the manifold centred at it, which are
coordinates of the boundary near it.

* `BVBFV.extChartAt_apply_zero_eq_zero_iff`: the height vanishes exactly on the boundary.
* `BVBFV.exists_boundaryStraightening`: the coordinates of the boundary near a point.
* `BVBFV.continuousOn_frameSign_tangentCoordChange`: the signs of coordinate frames.
-/

open scoped Manifold ContDiff Topology
open Set Module Filter

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ}

/-- In a chart of a manifold with boundary the height vanishes exactly on the boundary. -/
theorem extChartAt_apply_zero_eq_zero_iff {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M] {z x : M}
    (hx : x ∈ (extChartAt (𝓡∂ (n + 1)) z).source) :
    extChartAt (𝓡∂ (n + 1)) z x 0 = 0 ↔ (𝓡∂ (n + 1)).IsBoundaryPoint x := by
  have hnn : 0 ≤ extChartAt (𝓡∂ (n + 1)) z x 0 := by
    have h := extChartAt_target_subset_range (I := 𝓡∂ (n + 1)) z
      ((extChartAt (𝓡∂ (n + 1)) z).map_source hx)
    rw [range_modelWithCornersEuclideanHalfSpace] at h
    exact h
  rw [extChartAt_source] at hx
  have hint : (𝓡∂ (n + 1)).IsInteriorPoint x ↔ 0 < extChartAt (𝓡∂ (n + 1)) z x 0 := by
    rw [ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
      (chart_mem_atlas (EuclideanHalfSpace (n + 1)) z) hx]
    constructor
    · intro h
      have h' := (chartAt (EuclideanHalfSpace (n + 1)) z).interior_extend_target_subset_interior_range h
      rwa [interior_range_modelWithCornersEuclideanHalfSpace] at h'
    · intro h
      refine (chartAt (EuclideanHalfSpace (n + 1)) z).mem_interior_extend_target
        ((chartAt (EuclideanHalfSpace (n + 1)) z).map_source hx) ?_
      rwa [interior_range_modelWithCornersEuclideanHalfSpace]
  rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint, hint, not_lt]
  exact ⟨fun h => h.le, fun h => le_antisymm h hnn⟩

/-- The sign of the frame of a chart read with a fixed basis is locally constant. -/
theorem continuousOn_frameSign_tangentCoordChange {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] (o : Manifold.Orientation I M) (c : M)
    (b : Basis (Fin (finrank ℝ E)) ℝ E) :
    ContinuousOn (fun x => Manifold.frameSign (o.toFun x)
      (fun i => (tangentCoordChange I c x x (b i) : TangentSpace I x)))
      (extChartAt I c).source := by
  intro x₀ hx₀
  refine ContinuousAt.continuousWithinAt ?_
  refine (continuousAt_const (y := Manifold.frameSign (o.toFun x₀)
      (fun i => (tangentCoordChange I c x₀ x₀ (b i) : TangentSpace I x₀)))).congr ?_
  have hkey : ∀ x ∈ (extChartAt I c).source, Manifold.frameSign (o.toFun x)
      (fun i => (tangentCoordChange I c x x (b i) : TangentSpace I x)) =
      SignType.sign (LinearMap.det ((finBasis ℝ E).constr ℝ ⇑b)) *
        Manifold.frameSign (o.toFun x) (Manifold.chartFrame I c x) := by
    intro x hx
    have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
    let T : E →ₗ[ℝ] E := ((tangentCoordChange I c x x : E →L[ℝ] E) : E →ₗ[ℝ] E)
    have hT : LinearMap.det T ≠ 0 := Manifold.det_tangentCoordChange_ne_zero I hx
    let A : E →ₗ[ℝ] E := (finBasis ℝ E).constr ℝ ⇑b
    have hA : ⇑A ∘ ⇑(finBasis ℝ E) = ⇑b := funext fun i => (finBasis ℝ E).constr_basis ℝ _ i
    have hAdet : LinearMap.det A ≠ 0 := by
      intro h0
      have h1 := (finBasis ℝ E).det_comp A (finBasis ℝ E)
      rw [hA, Basis.det_self, mul_one, h0] at h1
      exact ((finBasis ℝ E).isUnit_det b).ne_zero h1
    have hTA : LinearMap.det (T ∘ₗ A) ≠ 0 := by
      rw [LinearMap.det_comp]
      exact mul_ne_zero hT hAdet
    have hTAsign : (SignType.sign (LinearMap.det (T ∘ₗ A)) : ℝ) =
        SignType.sign (LinearMap.det T) * SignType.sign (LinearMap.det A) := by
      rw [LinearMap.det_comp, sign_mul, SignType.coe_mul]
    let b' : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x) := finBasis ℝ E
    have h1 : Manifold.frameSign (o.toFun x) (⇑(T ∘ₗ A) ∘ ⇑b') =
        SignType.sign (LinearMap.det (T ∘ₗ A)) * Manifold.frameSign (o.toFun x) ⇑b' :=
      Manifold.frameSign_comp_basis (V := TangentSpace I x) (o.toFun x) b' (T ∘ₗ A)
        hTA
    have h2 : Manifold.frameSign (o.toFun x) (⇑T ∘ ⇑b') =
        SignType.sign (LinearMap.det T) * Manifold.frameSign (o.toFun x) ⇑b' :=
      Manifold.frameSign_comp_basis (V := TangentSpace I x) (o.toFun x) b' T hT
    have h3 : (fun i => (tangentCoordChange I c x x (b i) : TangentSpace I x)) =
        ⇑(T ∘ₗ A) ∘ ⇑b' := funext fun i => by
      change _ = tangentCoordChange I c x x (A (finBasis ℝ E i))
      rw [(finBasis ℝ E).constr_basis]
    rw [h3, show Manifold.chartFrame I c x = ⇑T ∘ ⇑b' from rfl]
    rw [hTAsign] at h1
    refine h1.trans (Eq.trans ?_
      (congrArg (fun t => (SignType.sign (LinearMap.det A) : ℝ) * t) h2.symm))
    ring
  filter_upwards [(isOpen_extChartAt_source c).mem_nhds hx₀,
    Manifold.frameSign_chartFrame_eventuallyEq I o hx₀] with x hx hs
  rw [hkey x hx, hkey x₀ hx₀, hs]

variable (P : PolarisedManifold n)

/-- Near a point of the boundary the horizontal coordinates of the centred chart of the manifold
are coordinates of the boundary; in them the differential of the inclusion is the inclusion of
the hyperplane. -/
theorem exists_boundaryStraightening (e : P.N) {u₀ : EuclideanSpace ℝ (Fin n)}
    (hu₀ : u₀ ∈ (extChartAt (𝓡 n) e).target) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin n)))
      (D D' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)),
      let z := P.incl ((extChartAt (𝓡 n) e).symm u₀)
      let χ := fun u => horizontalProj n
        (extChartAt (𝓡∂ (n + 1)) z (P.incl ((extChartAt (𝓡 n) e).symm u)))
      IsOpen U ∧ u₀ ∈ U ∧ U ⊆ (extChartAt (𝓡 n) e).target ∧
      (∀ u ∈ U, P.incl ((extChartAt (𝓡 n) e).symm u) ∈ (extChartAt (𝓡∂ (n + 1)) z).source) ∧
      (∀ u ∈ U, horizontalLift n (χ u) =
        extChartAt (𝓡∂ (n + 1)) z (P.incl ((extChartAt (𝓡 n) e).symm u))) ∧
      InjOn χ U ∧ ContinuousOn χ U ∧ ContinuousOn D U ∧ ContinuousOn D' U ∧
      (∀ u ∈ U, ∀ w, D' u (D u w) = w) ∧
      ∀ u ∈ U, HasFDerivAt χ (D u) u ∧ ∀ w,
        tangentCoordChange (𝓡∂ (n + 1)) (P.incl ((extChartAt (𝓡 n) e).symm u)) z
            (P.incl ((extChartAt (𝓡 n) e).symm u))
            (mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl ((extChartAt (𝓡 n) e).symm u)
              (tangentCoordChange (𝓡 n) e ((extChartAt (𝓡 n) e).symm u)
                ((extChartAt (𝓡 n) e).symm u) w)) = horizontalLift n (D u w) := by
  set φ := extChartAt (𝓡 n) e with hφ
  set z := P.incl (φ.symm u₀) with hz
  set θ := extChartAt (𝓡∂ (n + 1)) z with hθ
  let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun u => θ (P.incl (φ.symm u))
  let T : Set (EuclideanSpace ℝ (Fin n)) := φ.target ∩ φ.symm ⁻¹' (P.incl ⁻¹' θ.source)
  have hTopen : IsOpen T :=
    (continuousOn_extChartAt_symm (I := 𝓡 n) e).isOpen_inter_preimage
      (isOpen_extChartAt_target e) ((isOpen_extChartAt_source z).preimage P.smooth_incl.continuous)
  have hu₀T : u₀ ∈ T := ⟨hu₀, mem_extChartAt_source z⟩
  have hf : ContDiffOn ℝ ∞ f T := (contMDiff_iff.1 P.smooth_incl).2 e z
  have hfz : ∀ u ∈ T, f u 0 = 0 := fun u hu => by
    rw [extChartAt_apply_zero_eq_zero_iff hu.2]
    have h : P.incl (φ.symm u) ∈ Set.range P.incl := ⟨_, rfl⟩
    rw [P.isBoundary.2.2.1] at h
    exact h
  let χ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun u => horizontalProj n (f u)
  have hχ : ContDiffOn ℝ ∞ χ T := (horizontalProj n).contDiff.comp_contDiffOn hf
  have hlift : ∀ u ∈ T, horizontalLift n (χ u) = f u := fun u hu => by
    have h := horizontalLift_add_vertical (f u)
    rwa [hfz u hu, zero_smul, add_zero] at h
  have hfd : ∀ u ∈ T, HasFDerivAt f (fderiv ℝ f u) u := fun u hu =>
    ((hf.differentiableOn (by simp)).differentiableAt (hTopen.mem_nhds hu)).hasFDerivAt
  have hD0 : ∀ u ∈ T, ∀ w, fderiv ℝ f u w 0 = 0 := fun u hu w => by
    have h1 : HasFDerivAt (fun x => f x 0)
        ((EuclideanSpace.proj (0 : Fin (n + 1))).comp (fderiv ℝ f u)) u :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).hasFDerivAt).comp u (hfd u hu)
    have h2 : HasFDerivAt (fun x => f x 0) (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) u :=
      (hasFDerivAt_const (0 : ℝ) u).congr_of_eventuallyEq
        (eventually_of_mem (hTopen.mem_nhds hu) hfz)
    exact congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => L w) (h1.unique h2)
  have hid : ∀ u ∈ T, ∀ w,
      tangentCoordChange (𝓡∂ (n + 1)) (P.incl (φ.symm u)) z (P.incl (φ.symm u))
        (mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl (φ.symm u)
          (tangentCoordChange (𝓡 n) e (φ.symm u) (φ.symm u) w)) = fderiv ℝ f u w := by
    intro u hu w
    set y := φ.symm u with hy
    have hye : y ∈ φ.source := φ.map_target hu.1
    have h1 : HasFDerivWithinAt (extChartAt (𝓡 n) y ∘ φ.symm)
        (tangentCoordChange (𝓡 n) e y y) (range (𝓡 n)) u := by
      have := hasFDerivWithinAt_tangentCoordChange (I := 𝓡 n) (x := e) (y := y) (z := y)
        ⟨hye, mem_extChartAt_source y⟩
      rwa [show extChartAt (𝓡 n) e y = u from φ.right_inv hu.1] at this
    set cy := extChartAt (𝓡 n) y with hcy
    set ci := extChartAt (𝓡∂ (n + 1)) (P.incl y) with hci
    have h1' : HasFDerivAt (cy ∘ φ.symm) (tangentCoordChange (𝓡 n) e y y) u := by
      have h := h1
      rwa [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at h
    have h2 : HasFDerivAt (ci ∘ P.incl ∘ cy.symm)
        (mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl y) ((cy ∘ φ.symm) u) := by
      have h := ((P.smooth_incl.mdifferentiableAt (x := y) (by simp)).hasMFDerivAt).2
      rw [ModelWithCorners.range_eq_univ] at h
      exact h.hasFDerivAt univ_mem
    have h3 : HasFDerivWithinAt (θ ∘ ci.symm)
        (tangentCoordChange (𝓡∂ (n + 1)) (P.incl y) z (P.incl y)) (range (𝓡∂ (n + 1)))
        (((ci ∘ P.incl ∘ cy.symm) ∘ cy ∘ φ.symm) u) := by
      have hval : ((ci ∘ P.incl ∘ cy.symm) ∘ cy ∘ φ.symm) u = ci (P.incl y) := by
        simp [hcy, hy]
      rw [hval]
      exact hasFDerivWithinAt_tangentCoordChange (I := 𝓡∂ (n + 1))
        ⟨mem_extChartAt_source (P.incl y), hu.2⟩
    have h4 := h2.comp u h1'
    have h5 := h3.comp u h4.hasFDerivWithinAt (s := univ) fun x _ => ⟨_, rfl⟩
    rw [hasFDerivWithinAt_univ] at h5
    have hev : f =ᶠ[𝓝 u] (θ ∘ ci.symm) ∘ (ci ∘ P.incl ∘ cy.symm) ∘ cy ∘ φ.symm := by
      have hs : ∀ᶠ x in 𝓝 u, φ.symm x ∈ cy.source ∩ P.incl ⁻¹' ci.source := by
        refine (continuousAt_extChartAt_symm'' hu.1).eventually_mem ?_
        exact ((isOpen_extChartAt_source y).inter
          ((isOpen_extChartAt_source (P.incl y)).preimage P.smooth_incl.continuous)).mem_nhds
            ⟨mem_extChartAt_source y, mem_extChartAt_source (P.incl y)⟩
      filter_upwards [hs] with x hx
      simp only [f, Function.comp_apply]
      rw [cy.left_inv hx.1, ci.left_inv hx.2]
    exact congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) => L w)
      ((h5.congr_of_eventuallyEq hev).unique (hfd u hu))
  let D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    fun u => (horizontalProj n).comp (fderiv ℝ f u)
  have hDlift : ∀ u ∈ T, ∀ w, horizontalLift n (D u w) = fderiv ℝ f u w := fun u hu w => by
    have h := horizontalLift_add_vertical (fderiv ℝ f u w)
    rwa [hD0 u hu w, zero_smul, add_zero] at h
  have hχd : ∀ u ∈ T, HasFDerivAt χ (D u) u := fun u hu =>
    (horizontalProj n).hasFDerivAt.comp u (hfd u hu)
  have hDinj : Function.Injective (D u₀) := by
    intro v w hvw
    have h := congrArg (horizontalLift n) hvw
    rw [hDlift _ hu₀T, hDlift _ hu₀T, ← hid _ hu₀T, ← hid _ hu₀T] at h
    have hye : φ.symm u₀ ∈ φ.source := φ.map_target hu₀
    have hinj1 : Function.Injective
        (tangentCoordChange (𝓡∂ (n + 1)) (P.incl (φ.symm u₀)) z (P.incl (φ.symm u₀))) :=
      fun a b hab => by
        rw [← hz] at hab
        rwa [tangentCoordChange_self (mem_extChartAt_source z),
          tangentCoordChange_self (mem_extChartAt_source z)] at hab
    have hinj2 : Function.Injective
        (tangentCoordChange (𝓡 n) e (φ.symm u₀) (φ.symm u₀)) := by
      intro a b hab
      have hd := Manifold.det_tangentCoordChange_ne_zero (𝓡 n) (c := e) (x := φ.symm u₀) hye
      exact (LinearMap.equivOfDetNeZero _ hd).injective hab
    exact hinj2 ((P.isBoundary.2.2.2.1 _) (hinj1 h))
  let Dequiv : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (LinearEquiv.ofInjectiveEndo (D u₀ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
      hDinj).toContinuousLinearEquiv
  have hstrict : HasStrictFDerivAt χ (Dequiv : EuclideanSpace ℝ (Fin n) →L[ℝ] _) u₀ := by
    refine ((hχ.contDiffAt (hTopen.mem_nhds hu₀T)).hasStrictFDerivAt' ?_ (by simp))
    exact hχd u₀ hu₀T
  let W := (hstrict.toOpenPartialHomeomorph χ).source
  have hWinj : InjOn χ W := (hstrict.toOpenPartialHomeomorph χ).injOn
  have hDc : ContinuousOn D T :=
    continuousOn_const.clm_comp (hf.continuousOn_fderiv_of_isOpen hTopen (by simp))
  let N : Set (EuclideanSpace ℝ (Fin n)) := T ∩ D ⁻¹' {L | L.IsInvertible}
  have hN : IsOpen N := hDc.isOpen_inter_preimage hTopen ContinuousLinearEquiv.isOpen
  have hu₀N : u₀ ∈ N := ⟨hu₀T, Dequiv, rfl⟩
  have hD'c : ContinuousOn (fun u => (D u).inverse) N := fun u hu =>
    (hu.2.contDiffAt_map_inverse (n := 0)).continuousAt.comp_continuousWithinAt
      ((hDc u hu.1).mono inter_subset_left)
  refine ⟨N ∩ W, D, fun u => (D u).inverse,
    hN.inter (hstrict.toOpenPartialHomeomorph χ).open_source,
    ⟨hu₀N, hstrict.mem_toOpenPartialHomeomorph_source⟩, fun u hu => hu.1.1.1,
    fun u hu => hu.1.1.2, fun u hu => hlift u hu.1.1, hWinj.mono inter_subset_right,
    hχ.continuousOn.mono fun u hu => hu.1.1, hDc.mono fun u hu => hu.1.1,
    hD'c.mono inter_subset_left, fun u hu w => ?_,
    fun u hu => ⟨hχd u hu.1.1, fun w => (hid u hu.1.1 w).trans (hDlift u hu.1.1 w).symm⟩⟩
  exact hu.1.2.inverse_apply_eq.2 rfl

end BVBFV
