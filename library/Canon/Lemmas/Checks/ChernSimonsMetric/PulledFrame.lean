/-
The gauge of an orthonormal frame of a hyperbolic 3-manifold.
-/
import Canon.Lemmas.Checks.ChernSimonsMetric.FrameGauge
import Canon.Lemmas.Checks.ChernSimonsMetric.GaugeFrame
import Canon.Lemmas.Checks.ChernSimonsMetric.HalfTurn
import Canon.Lemmas.Checks.ChernSimonsMetric.LogProjection
import Canon.Lemmas.Checks.ChernSimonsMetric.RelatedForm
import Canon.Lemmas.Hyperbolic.CuspModel
import Canon.Lemmas.Manifold.FrameIdentification.Embedding

/-!
# The gauge of an orthonormal frame

A smooth orthonormal frame of a hyperbolic 3-manifold `M` pulls back to an invariant frame of
hyperbolic space, which gives an equivariant map to `SL(2, ℂ)`.

## Main results

* `Checks.ChernSimonsMetric.exists_equivariant_matrixChernSimonsForm`: the Chern–Simons form of the
  frame, pulled back to hyperbolic space, is eight times the real part of the form of the map.
-/

open Set Manifold Hyperbolic Hyperbolic.CoordinateModels ComplexConjugate
open scoped MatrixGroups Manifold ContDiff

noncomputable section

namespace Checks.ChernSimonsMetric

open UpperHalfSpace

/-- The coordinates `(x, y, log t)` in terms of `(z, t)`. -/
def toLog (x : ℂ × ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[x.1.re, x.1.im, Real.log x.2]

/-- The two changes of coordinates are inverse. -/
theorem logChart_toLog (p : UpperHalfSpace) : logChart (toLog (coords p)) = p :=
  logChartHomeomorph.right_inv p

/-- The two changes of coordinates are inverse. -/
theorem toLog_fromLog (y : EuclideanSpace ℝ (Fin 3)) : toLog (fromLog y) = y :=
  logChartHomeomorph.left_inv y

/-- The coordinates `(x, y, log t)` are smooth. -/
theorem contDiffOn_toLog : ContDiffOn ℝ ∞ toLog {x | 0 < x.2} := by
  refine contDiffOn_euclidean.2 fun i => ?_
  fin_cases i
  · exact (Complex.reCLM.contDiff.comp contDiff_fst).contDiffOn
  · exact (Complex.imCLM.contDiff.comp contDiff_fst).contDiffOn
  · exact contDiff_snd.contDiffOn.log fun x hx => hx.ne'

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {h : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)} {S : CompleteStructure M}
  (hΦ : IsDevelopingCover isModel_upperHalfSpaceCoord h (S.proj ∘ upperHalfSpacePoint))
include hΦ

/-- The projection is a local diffeomorphism. -/
theorem bijective_mfderiv_proj_logChart (y : EuclideanSpace ℝ (Fin 3)) :
    Function.Bijective (mfderiv (𝓡 3) (𝓡 3) (fun y => S.proj (logChart y)) y) := by
  set L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡 3) (𝓡 3) (fun y => S.proj (logChart y)) y with hL
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun a ha => ?_
    have h1 := inner_mfderiv_proj_logChart hΦ y a a
    have h2 : h.inner (S.proj (logChart y)) (L a) (L a) = 0 := by
      rw [ha]
      exact map_zero _
    have h3 : a 2 * a 2 + (a 0 * a 0 + a 1 * a 1) / Real.exp (y 2) ^ 2 = 0 := h1.symm.trans h2
    have he : 0 < Real.exp (y 2) ^ 2 := by positivity
    have h4 : a 2 * a 2 = 0 ∧ (a 0 * a 0 + a 1 * a 1) / Real.exp (y 2) ^ 2 = 0 :=
      (add_eq_zero_iff_of_nonneg (mul_self_nonneg _)
        (div_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) he.le)).1 h3
    have h5 := (add_eq_zero_iff_of_nonneg (mul_self_nonneg (a 0)) (mul_self_nonneg (a 1))).1
      ((div_eq_zero_iff.1 h4.2).resolve_right he.ne')
    ext i
    fin_cases i
    exacts [mul_self_eq_zero.1 h5.1, mul_self_eq_zero.1 h5.2, mul_self_eq_zero.1 h4.1]
  have hsurj : Function.Surjective L :=
    LinearMap.injective_iff_surjective (f := (L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _)).1 hinj
  exact ⟨hinj, hsurj⟩

/-- The frame `e` in the coordinates `(x, y, log t)`. -/
def logFrame (S : CompleteStructure M) (e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x) (k : Fin 3) :
    (y : EuclideanSpace ℝ (Fin 3)) → TangentSpace (𝓡 3) y :=
  VectorField.mpullback (𝓡 3) (𝓡 3) (fun y => S.proj (logChart y)) (e k)

variable {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}

/-- The projection carries the frame in the coordinates to the frame of the manifold. -/
theorem mfderiv_logFrame (k : Fin 3) (y : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) (𝓡 3) (fun y => S.proj (logChart y)) y (logFrame S e k y) =
      e k (S.proj (logChart y)) :=
  mfderiv_mpullback_of_bijective (bijective_mfderiv_proj_logChart hΦ y) (e k)

/-- The frame in the coordinates is a frame. -/
theorem isLocalFrameOn_logFrame
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) :
    IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (logFrame S e) univ :=
  isLocalFrameOn_mpullback_of_bijective he (contMDiff_proj_logChart hΦ)
    (bijective_mfderiv_proj_logChart hΦ)

/-- The frame in the coordinates is smooth. -/
theorem contDiff_logFrame (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (k : Fin 3) : ContDiff ℝ ∞ fun y => (show EuclideanSpace ℝ (Fin 3) from logFrame S e k y) :=
  contMDiff_vectorSpace_iff_contDiff.1
    (contMDiffOn_univ.1 ((isLocalFrameOn_logFrame hΦ he).contMDiffOn k))

/-- The frame `e` in the coordinates `(z, t)`. -/
def halfFrame (S : CompleteStructure M) (e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x) (k : Fin 3)
    (x : ℂ × ℝ) : ℂ × ℝ :=
  fderiv ℝ fromLog (toLog x) (logFrame S e k (toLog x))

/-- The frame in the coordinates `(z, t)` is smooth. -/
theorem contDiffOn_halfFrame (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (k : Fin 3) : ContDiffOn ℝ ∞ (halfFrame S e k) {x | 0 < x.2} :=
  ((contDiff_fromLog.fderiv_right (m := ∞) le_rfl).comp_contDiffOn contDiffOn_toLog).clm_apply
    ((contDiff_logFrame hΦ he k).comp_contDiffOn contDiffOn_toLog)

/-- The frame in the coordinates `(z, t)` is orthonormal for the hyperbolic metric. -/
theorem isHyperbolicOrthonormal_halfFrame
    (horth : ∀ x i j, h.inner x (e i x) (e j x) = if i = j then 1 else 0) (p : UpperHalfSpace) :
    IsHyperbolicOrthonormal p fun k => halfFrame S e k (coords p) := by
  intro i j
  set y := toLog (coords p) with hy
  have hp : p.t = Real.exp (y 2) := congrArg UpperHalfSpace.t (logChart_toLog p).symm
  have h1 := inner_mfderiv_proj_logChart hΦ y (logFrame S e i y) (logFrame S e j y)
  rw [mfderiv_logFrame hΦ, mfderiv_logFrame hΦ, horth] at h1
  show ((fderiv ℝ fromLog y (logFrame S e i y)).1 *
      conj (fderiv ℝ fromLog y (logFrame S e j y)).1).re +
    (fderiv ℝ fromLog y (logFrame S e i y)).2 * (fderiv ℝ fromLog y (logFrame S e j y)).2 = _
  generalize logFrame S e i y = a at h1 ⊢
  generalize logFrame S e j y = b at h1 ⊢
  erw [fderiv_fromLog, fderiv_fromLog]
  have he : Real.exp (y 2) ≠ 0 := (Real.exp_pos _).ne'
  have h2 : (if i = j then p.t ^ 2 else 0) = Real.exp (y 2) ^ 2 * if i = j then 1 else 0 := by
    rw [hp, mul_ite, mul_one, mul_zero]
  rw [h2, h1]
  field_simp
  simp
  ring

omit hΦ in
/-- The element `γ` of the group in the coordinates `(x, y, log t)`. -/
theorem fromLog_toLog_coords (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    fromLog ∘ (fun y => toLog (coords (γ (logChart y)))) = coordinateMap γ ∘ fromLog :=
  funext fun _ => (congrArg coords (logChart_toLog _)).trans (coordinateMap_coords γ _).symm

/-- The differential of an element of the group in the coordinates `(x, y, log t)`: the projection
forgets it, and it is the differential in the coordinates `(z, t)`. -/
theorem exists_deck_fderiv {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hγ : γ ∈ S.Γ)
    (y : EuclideanSpace ℝ (Fin 3)) :
    ∃ L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3), ∀ a,
      (mfderiv (𝓡 3) (𝓡 3) (fun y => S.proj (logChart y)) (toLog (coords (γ (logChart y)))) (L a) :
          EuclideanSpace ℝ (Fin 3)) =
        mfderiv (𝓡 3) (𝓡 3) (fun y => S.proj (logChart y)) y a ∧
      fderiv ℝ fromLog (toLog (coords (γ (logChart y)))) (L a) =
        fderiv ℝ (coordinateMap γ) (fromLog y) (fderiv ℝ fromLog y a) := by
  let P : EuclideanSpace ℝ (Fin 3) → M := fun y => S.proj (logChart y)
  let F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun y =>
    toLog (coords (γ (logChart y)))
  have hPF : P ∘ F = P := funext fun y =>
    (congrArg S.proj (logChart_toLog _)).trans (S.proj_apply_of_mem hγ _)
  have hγd : DifferentiableAt ℝ (coordinateMap γ) (fromLog y) := differentiableAt_coordinateMap γ _
  have hLd : Differentiable ℝ fromLog := contDiff_fromLog.differentiable (by simp)
  have hFd : DifferentiableAt ℝ F y := by
    have h1 : F = toLog ∘ coordinateMap γ ∘ fromLog := funext fun y =>
      congrArg toLog (coordinateMap_coords γ _).symm
    rw [h1]
    refine DifferentiableAt.comp y ?_ (hγd.comp y (hLd y))
    refine (contDiffOn_toLog.contDiffAt ((isOpen_lt continuous_const continuous_snd).mem_nhds
      ?_)).differentiableAt (by simp)
    show 0 < (coordinateMap γ (coords (logChart y))).2
    rw [coordinateMap_coords]
    exact UpperHalfSpace.t_pos _
  refine ⟨fderiv ℝ F y, fun a => ⟨?_, ?_⟩⟩
  · have hc := mfderiv_comp y (I := 𝓡 3) (I' := 𝓡 3) (I'' := 𝓡 3)
      ((contMDiff_proj_logChart hΦ (F y)).mdifferentiableAt (by simp)) hFd.mdifferentiableAt
    rw [mfderiv_eq_fderiv] at hc
    have h1 := congrArg (fun Q : EuclideanSpace ℝ (Fin 3) → M =>
      (show EuclideanSpace ℝ (Fin 3) from mfderiv (𝓡 3) (𝓡 3) Q y a)) hPF
    exact (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => L a)
      hc).symm.trans h1
  · have h1 := fderiv_comp y (hLd (F y)) hFd
    rw [show fromLog ∘ F = _ from fromLog_toLog_coords γ, fderiv_comp y hγd (hLd y)] at h1
    exact (congrArg (fun L => L a) h1).symm

/-- The group preserves the frame in the coordinates `(z, t)`. -/
theorem fderiv_coordinateMap_halfFrame {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hγ : γ ∈ S.Γ)
    (p : UpperHalfSpace) (k : Fin 3) :
    fderiv ℝ (coordinateMap γ) (coords p) (halfFrame S e k (coords p)) =
      halfFrame S e k (coords (γ p)) := by
  obtain ⟨y, rfl⟩ : ∃ y, logChart y = p := ⟨_, logChart_toLog p⟩
  obtain ⟨L, hL⟩ := exists_deck_fderiv hΦ hγ y
  have h1 : halfFrame S e k (coords (logChart y)) = fderiv ℝ fromLog y (logFrame S e k y) := by
    show fderiv ℝ fromLog (toLog (fromLog y)) (logFrame S e k (toLog (fromLog y))) = _
    rw [toLog_fromLog]
  have h2 : L (logFrame S e k y) = logFrame S e k (toLog (coords (γ (logChart y)))) := by
    have h3 := congrArg (fun x : M => (show EuclideanSpace ℝ (Fin 3) from e k x))
      ((S.proj_apply_of_mem hγ _).symm.trans
        (congrArg S.proj (logChart_toLog (γ (logChart y))).symm))
    exact (bijective_mfderiv_proj_logChart hΦ _).1 ((hL _).1.trans
      ((mfderiv_logFrame hΦ k y).trans (h3.trans (mfderiv_logFrame (e := e) hΦ k _).symm)))
  rw [h1]
  refine (hL _).2.symm.trans ?_
  rw [h2]
  rfl

/-- **The gauge of an orthonormal frame.**  It carries the vertical direction at the base point to
the third vector of the frame. -/
theorem exists_equivariant_matrixChernSimonsForm
    (horth : ∀ x i j, h.inner x (e i x) (e j x) = if i = j then 1 else 0)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) :
    ∃ g, ContDiffOn ℝ ∞ (gaugeEntries g) {x | 0 < x.2} ∧
      (∀ γ ∈ S.Γ, ∀ p, moebius (g (γ p)) = γ * moebius (g p)) ∧
      (∀ p, moebius (g p) basePoint = p ∧
        fderiv ℝ (coordinateMap (moebius (g p))) (coords basePoint) (0, 1) =
          halfFrame S e 2 (coords p)) ∧
      ∀ y, pullback (𝓡 3) (𝓡 3) (fun y => S.proj (logChart y))
        (matrixChernSimonsForm (frameConnectionEntry he)) y (fun i => EuclideanSpace.single i 1) =
          8 * (Real.exp (y 2) * (chernSimonsDensity g (fromLog y)).re) := by
  obtain ⟨ε, g, hε, hg, heq, hm⟩ := exists_equivariant_mapsFrame (S := S) (G := halfFrame S e)
    (contDiffOn_halfFrame hΦ he) (isHyperbolicOrthonormal_halfFrame hΦ horth)
    fun γ hγ p k => fderiv_coordinateMap_halfFrame hΦ hγ p k
  have hform : ∀ y, pullback (𝓡 3) (𝓡 3) (fun y => S.proj (logChart y))
      (matrixChernSimonsForm (frameConnectionEntry he)) y (fun i => EuclideanSpace.single i 1) =
        8 * (Real.exp (y 2) * (chernSimonsDensity g (fromLog y)).re) := fun y => by
    rw [← matrixChernSimonsForm_related (contMDiff_proj_logChart hΦ)
      (fun y => isInvertible_mfderiv_of_bijective (bijective_mfderiv_proj_logChart hΦ y)) he
      (isLocalFrameOn_logFrame hΦ he) (fun k y => mfderiv_logFrame hΦ k y)]
    refine matrixChernSimonsForm_eq_density hg (isLocalFrameOn_logFrame hΦ he)
      (fun p => (hm p).1) hε (fun y k => ?_) y
    refine ((hm (logChart y)).2 k).trans ?_
    show halfFrame S e k (fromLog y) = _
    rw [halfFrame, toLog_fromLog]
  have hvert : baseFrame ε 2 = (0, ε) := by simp [baseFrame, verticalTuple]
  rcases mul_self_eq_one_iff.1 ((sq ε).symm.trans hε) with rfl | rfl
  · exact ⟨g, hg, heq, fun p => ⟨(hm p).1, hvert ▸ (hm p).2 2⟩, hform⟩
  · refine ⟨fun p => g p * halfTurn, ?_, fun γ hγ p => ?_, fun p => ⟨?_, ?_⟩, fun y => ?_⟩
    · rw [gaugeEntries_mul_halfTurn]
      exact mulHalfTurn.contDiff.comp_contDiffOn hg
    · rw [map_mul, map_mul, heq γ hγ, mul_assoc]
    · rw [map_mul, IsometryEquiv.mul_apply, moebius_halfTurn_basePoint, (hm p).1]
    · rw [map_mul, fderiv_coordinateMap_mul, ContinuousLinearMap.comp_apply, fderiv_halfTurn,
        moebius_halfTurn_basePoint, ← hvert, (hm p).2 2]
    · rw [hform, chernSimonsDensity_mul_halfTurn]

end Checks.ChernSimonsMetric

end
