/-
Lemmas only: the resolved conifold as an open part of six-space.
-/
import Canon.Lemmas.BareCurves.RoomOrientation
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.FurtherProofs.SkeinCount.ConifoldEmbedding

/-!
# The resolved conifold as an open part of six-space

The resolved conifold is diffeomorphic to `S² × ℝ⁴`, and polar coordinates turn this product into an
open part of six-space.  The orientation of an almost complex structure does not change when the
structure moves, so one such map serves a whole family of structures.

## Main results

* `BareCurves.almostComplexOrientation_eq`: a family of structures has one orientation.
* `BareCurves.exists_room`: the map to six-space.
-/

open ConifoldTransition Filter Function Manifold Metric Module Set SkeinCount Topology
open SkeinCount.ConifoldProduct
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- The points of the sphere and the quaternions as points of six-space. -/
private def place (y : EuclideanSpace ℝ (Fin 3) × (Fin 2 → ℂ)) : Room :=
  (!₂[Real.exp (y.2 0).re * y.1 0, Real.exp (y.2 0).re * y.1 1],
    !₂[Real.exp (y.2 0).re * y.1 2, (y.2 0).im, (y.2 1).re, (y.2 1).im])

private theorem contDiff_place : ContDiff ℝ ∞ place := by
  have hre (k : Fin 2) : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 3) × (Fin 2 → ℂ) =>
      (y.2 k).re := Complex.reCLM.contDiff.comp (by fun_prop)
  have him (k : Fin 2) : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 3) × (Fin 2 → ℂ) =>
      (y.2 k).im := Complex.imCLM.contDiff.comp (by fun_prop)
  refine ContDiff.prodMk (contDiff_euclidean.2 fun i => ?_) (contDiff_euclidean.2 fun i => ?_) <;>
    fin_cases i <;> simp <;> fun_prop

/-- The point of the sphere and the quaternion are read back. -/
private def polar (r : Room) : EuclideanSpace ℝ (Fin 3) × (Fin 2 → ℂ) :=
  (‖(halves r).1‖⁻¹ • (halves r).1, ![⟨Real.log ‖(halves r).1‖, r.2 1⟩, ⟨r.2 2, r.2 3⟩])

private theorem halves_place (y : EuclideanSpace ℝ (Fin 3) × (Fin 2 → ℂ)) :
    (halves (place y)).1 = Real.exp (y.2 0).re • y.1 := by
  ext i
  fin_cases i <;> simp [halves, place]

private theorem polar_place {y : EuclideanSpace ℝ (Fin 3) × (Fin 2 → ℂ)} (hy : ‖y.1‖ = 1) :
    polar (place y) = y := by
  have h : ‖(halves (place y)).1‖ = Real.exp (y.2 0).re := by
    rw [halves_place, norm_smul, hy, mul_one, Real.norm_eq_abs, Real.abs_exp]
  refine Prod.ext ?_ (funext fun i => ?_)
  · rw [polar, h, halves_place, inv_smul_smul₀ (Real.exp_pos _).ne']
  · rw [polar, h, Real.log_exp]
    fin_cases i <;> simp [place]

private theorem differentiableAt_polar {r : Room} (hr : (halves r).1 ≠ 0) :
    DifferentiableAt ℝ polar r := by
  have h1 : DifferentiableAt ℝ (fun r => (halves r).1) r :=
    ((ContinuousLinearMap.fst ℝ _ _).comp halves).differentiableAt
  have h2 : DifferentiableAt ℝ (fun r => ‖(halves r).1‖) r := h1.norm ℝ hr
  have h3 {a b : Room → ℝ} (ha : DifferentiableAt ℝ a r) (hb : DifferentiableAt ℝ b r) :
      DifferentiableAt ℝ (fun r => (⟨a r, b r⟩ : ℂ)) r :=
    Complex.equivRealProdCLM.symm.differentiableAt.comp r (ha.prodMk hb)
  refine ((h2.inv (norm_ne_zero_iff.2 hr)).smul h1).prodMk (differentiableAt_pi.2 fun i => ?_)
  fin_cases i
  · exact h3 (h2.log (norm_ne_zero_iff.2 hr)) (by fun_prop)
  · exact h3 (by fun_prop) (by fun_prop)

/-- Points of the resolved conifold are known by the quaternion. -/
private theorem injOn_readQuaternion : InjOn readQuaternion resolvedConifold := by
  rw [← range_embed]
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
  rw [readQuaternion_embed, readQuaternion_embed, Prod.mk.injEq] at h
  exact congrArg embed (Prod.ext (Subtype.ext h.1) h.2)

/-- The same for tangent vectors. -/
private theorem eq_zero_of_readQuaternion {y v : Coord} (hv : v ∈ resolvedConifoldTangent y)
    (h : readQuaternion v = 0) : v = 0 := by
  have h1 : v.1 = 0 := congrArg (fun q => WithLp.ofLp q.1) h
  have h2 : lineProjectionDeriv v.1 = 0 := by
    rw [h1]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lineProjectionDeriv]
  have h3 : (y.1, v.2) ∈ resolvedConifold := ⟨hv.1.1, by simpa [h2] using hv.2.2⟩
  have h4 : (y.1, (0 : Fin 2 → Fin 2 → ℂ)) ∈ resolvedConifold := ⟨hv.1.1, mul_zero _⟩
  have h5 : readQuaternion (y.1, v.2) = readQuaternion (y.1, 0) := by
    refine Prod.ext rfl ((congrArg Prod.snd h).trans ?_)
    exact (congrArg Prod.snd (map_zero readQuaternion)).symm
  exact Prod.ext h1 (Prod.ext_iff.1 (injOn_readQuaternion h3 h4 h5)).2

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- The resolved conifold is an open part of six-space. -/
private theorem exists_map {e : X → Coord} (he : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Coord) ∞ e)
    (hr : range e = resolvedConifold) : ∃ f : X → Room, Injective f ∧
      ∀ x, IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, Room) ∞ f x := by
  have hs := he.contMDiff
  have hn (x : X) : ‖(readQuaternion (e x)).1‖ = 1 := by
    obtain ⟨z, hz⟩ := range_embed.ge (hr.le (mem_range_self x))
    rw [← hz, readQuaternion_embed]
    exact norm_eq_of_mem_sphere z.1
  let f : X → Room := fun x => place (readQuaternion (e x))
  have hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Room) ∞ f :=
    (contDiff_place.comp readQuaternion.contDiff).contMDiff.comp hs
  have hp (x : X) : polar (f x) = readQuaternion (e x) := polar_place (hn x)
  have hf' (x : X) : Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Room) f x) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hd : DifferentiableAt ℝ polar (f x) := differentiableAt_polar (by
      rw [halves_place]
      exact smul_ne_zero (Real.exp_pos _).ne' (norm_ne_zero_iff.1 ((hn x).trans_ne one_ne_zero)))
    have h1 := mfderiv_comp x hd.mdifferentiableAt (hf.mdifferentiable (by simp) x)
    have h2 := mfderiv_comp x readQuaternion.mdifferentiableAt (hs.mdifferentiable (by simp) x)
    rw [show polar ∘ f = readQuaternion ∘ e from funext hp, h2,
      ContinuousLinearMap.mfderiv_eq] at h1
    have h3 : readQuaternion (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v) = 0 :=
      (congrArg (fun L => L v) h1).trans ((congrArg
        (mfderiv 𝓘(ℝ, Room) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × (Fin 2 → ℂ)) polar (f x)) hv).trans
          (map_zero _))
    exact he.isImmersion.injective_mfderiv (by simp) x ((eq_zero_of_readQuaternion
      ((range_mfderiv_eq he hr x).le (mem_range_self v)) h3).trans (map_zero _).symm)
  refine ⟨f, fun x y h => he.isEmbedding.injective (injOn_readQuaternion
    (hr.le (mem_range_self x)) (hr.le (mem_range_self y)) ?_), fun x => ?_⟩
  · rw [← hp, h, hp]
  · refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall hf) ⟨hf' x, ?_⟩
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      ((finrank_eq_six he hr).trans finrank_room)).1 (hf' x)

/-- Almost complex structures that depend smoothly on the time have one orientation. -/
theorem almostComplexOrientation_eq {J : ℝ → EndoField E X} (hJ : ∀ t, IsSmoothFamily J t)
    (hJ' : ∀ t, IsAlmostComplexStructure (J t)) (s t : ℝ) (x : X) :
    (almostComplexOrientation (hJ' s)).toFun x = (almostComplexOrientation (hJ' t)).toFun x := by
  let K (t : ℝ) : E →L[ℝ] E := J t x
  have hK : Continuous K := continuous_iff_continuousAt.2 fun t => by
    obtain ⟨O, hO, -, h⟩ := hJ t
    have h1 := (h.contMDiffAt (prod_mem_nhds hO (univ_mem (f := 𝓝 x)))).continuousAt
    have h2 := h1.comp (f := fun s => (s, x)) (by fun_prop)
    exact (FiberBundle.totalSpaceMk_isInducing (E →L[ℝ] E) _ x).continuousAt_iff.2 h2
  have hKK (t : ℝ) : (K t).toLinearMap ∘ₗ (K t).toLinearMap = -LinearMap.id :=
    AlmostComplex.toLinearMap_comp_self (hJ' t) x
  have h : IsLocallyConstant fun t => (almostComplexOrientation (hJ' t)).toFun x := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun t => ?_
    have h1 : Continuous fun s => (1 - (K s).comp (K t)).det :=
      ContinuousLinearMap.continuous_det.comp (by fun_prop)
    have h2 : 0 < (1 - (K t).comp (K t)).det := by
      have h3 : (1 - (K t).comp (K t)).toLinearMap = (2 : ℝ) • LinearMap.id := by
        refine Eq.trans (b := LinearMap.id - (K t).toLinearMap ∘ₗ (K t).toLinearMap) rfl ?_
        rw [hKK, sub_neg_eq_add, two_smul]
      rw [ContinuousLinearMap.det, h3, LinearMap.det_smul, LinearMap.det_id]
      positivity
    filter_upwards [h1.continuousAt.eventually (lt_mem_nhds h2)] with s hs
    exact AlmostComplex.orientation_eq_of_det_pos (hKK s) (hKK t) hs
      (AlmostComplex.exists_frame (hJ' s) x).choose_spec
      (AlmostComplex.exists_frame (hJ' t) x).choose_spec
  exact h.apply_eq_of_preconnectedSpace s t

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- A manifold that is embedded onto the resolved conifold is connected. -/
private theorem preconnectedSpace {e : X → Coord}
    (he : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Coord) ∞ e) (hr : range e = resolvedConifold) :
    PreconnectedSpace X := by
  have h : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere
      (by rw [← finrank_eq_rank]; simp) 0 1)
  have : PreconnectedSpace ConifoldProduct :=
    inferInstanceAs (PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × (Fin 2 → ℂ)))
  refine ⟨he.isEmbedding.isInducing.isPreconnected_image.1 ?_⟩
  rw [image_univ, hr, ← range_embed]
  exact isPreconnected_range contMDiff_embed.continuous

/-- A reflection of six-space. -/
private theorem exists_reflection : ∃ R : Room ≃L[ℝ] Room, ∀ r,
    (-roomOrientation).PreservesAt roomOrientation R r := by
  let b := (pairBasis 2 4).reindex (finCongr finrank_room)
  let i : Fin (finrank ℝ Room) := finCongr finrank_room 0
  let R : Room ≃ₗ[ℝ] Room := b.equiv (b.unitsSMul (update 1 i (-1))) (Equiv.refl _)
  refine ⟨R.toContinuousLinearEquiv, fun r => ⟨R, fun v => ?_, ?_⟩⟩
  · rw [ContinuousLinearEquiv.mfderiv_eq]
    rfl
  · have h : b.map R = b.unitsSMul (update 1 i (-1)) :=
      (b.map_equiv _ _).trans (Basis.reindex_refl _)
    have h1 : Orientation.map _ R (-b.orientation) = b.orientation := by
      rw [Orientation.map_neg, ← Basis.orientation_map, h, Basis.orientation_neg_single]
      exact neg_neg b.orientation
    have h2 : (-roomOrientation).toFun r = -b.orientation := congrArg _ (roomOrientation_eq r)
    rw [h2, roomOrientation_eq]
    exact h1

/-- The resolved conifold is an open part of six-space, with the same orientation. -/
theorem exists_room {e : X → Coord} (he : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Coord) ∞ e)
    (hr : range e = resolvedConifold) {J : ℝ → EndoField E X} (hJ : ∀ t, IsSmoothFamily J t)
    (hJ' : ∀ t, IsAlmostComplexStructure (J t)) : ∃ room : X → Room, IsOpenEmbedding room ∧
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Room) ∞ room ∧
      ∀ t, (almostComplexOrientation (hJ' t)).Preserves roomOrientation room := by
  obtain ⟨f, hi, hf⟩ := exists_map he hr
  have hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Room) ∞ f := fun x => (hf x).contMDiffAt
  have ho : IsOpenEmbedding f :=
    .of_continuous_injective_isOpenMap hs.continuous hi (IsLocalDiffeomorph.isOpenMap hf)
  have := preconnectedSpace he hr
  suffices h : ∃ R : Room ≃L[ℝ] Room,
      ∀ x, (almostComplexOrientation (hJ' 0)).PreservesAt roomOrientation (R ∘ f) x by
    obtain ⟨R, hR⟩ := h
    refine ⟨R ∘ f, R.toHomeomorph.isOpenEmbedding.comp ho, R.contDiff.contMDiff.comp hs,
      fun t x => ?_⟩
    obtain ⟨A, hA, hA'⟩ := hR x
    exact ⟨A, hA, by rwa [almostComplexOrientation_eq hJ hJ' t 0]⟩
  rcases Orientation.forall_preservesAt_or_forall_neg (almostComplexOrientation (hJ' 0))
    roomOrientation (n := ∞) (by simp) isPreconnected_univ fun x _ => hf x with h | h
  · exact ⟨.refl ℝ Room, fun x => h x trivial⟩
  · obtain ⟨R, hR⟩ := exists_reflection
    exact ⟨R, fun x => (hR (f x)).comp (h x trivial) R.mdifferentiableAt
      (hs.mdifferentiable (by simp) x)⟩

end BareCurves
