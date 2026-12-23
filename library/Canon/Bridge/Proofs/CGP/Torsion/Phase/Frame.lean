/-
Frames along longitudes and meridians that read the vectors of the new solid tori in space.
-/
import Canon.Bridge.Proofs.CGP.Torsion.Phase.Turn
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FieldInvariantModB
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeDirection
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.GluingCores

/-!
# Frames of a surgery gluing

At a point of a punctured tube the coordinates of vectors of the new solid torus are read in
space.  Along a longitude these form a frame whose determinant has the sign opposite to that of
the tube, so that the degree of the turn is the sign of the tube.  The boundary of a spanning
chain, a longitude with multiples of meridians, is the image of the circle under the points of
these curves.

## Main definitions

* `Canon.Link.IsSurgeryGluing.coordField`: a section of the manifold in the coordinates of a new
  solid torus.
* `Canon.Link.IsSurgeryGluing.longFrame`, `Canon.Link.IsSurgeryGluing.merFrame`

## Main results

* `Canon.Link.IsSurgeryGluing.hasTurnDegree_longFrame`
* `Canon.Link.IsSurgeryGluing.tubeBoundary_eq_pushChain`
-/

noncomputable section

open scoped Manifold ContDiff Real Topology
open Set Metric Function Filter

namespace Canon.Link

theorem tubeCover_zero (z : ℂ) : tubeCover (0, z) = (1, z) := by
  simp [tubeCover]

namespace IsSurgeryGluing

open FieldDegree

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} {L : Link}
  {τ : Fin L.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}

/-- The coordinates of the vectors at the point `q` of a new solid torus, read at `y` in space. -/
def solidReadMap (ψ : SphereThree → M) (σ : ℝ × ℂ → M) (y : E3) (q : Circle × ℂ) : E3 →L[ℝ] E3 :=
  ((differential (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) y).inverse.comp
    (onSolidTorus (differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) σ) q)).comp
      (UnknotTube.splitEquiv : E3 →L[ℝ] ℝ × ℂ)

/-- A section in the coordinates of a new solid torus at a point of it. -/
def coordField (σ : ℝ × ℂ → M) (X : ∀ x : M, TangentSpace (𝓡 3) x) (p : ℝ × ℂ) : E3 :=
  UnknotTube.splitEquiv.symm ((differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) σ p).inverse (X (σ p)))

variable (g : L.IsSurgeryGluing o τ ψ σ)
include g

theorem differential_solid_bijective (i : Fin L.numComponents) (p : ℝ × ℂ) :
    Bijective (differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p) :=
  bijective_differential (g.solid_localDiffeomorph i p) (by simp)

theorem differential_solid_inverse (i : Fin L.numComponents) (p : ℝ × ℂ) (V : E3) :
    differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p
      ((differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p).inverse V) = V :=
  ContinuousLinearMap.IsInvertible.self_apply_inverse
    ⟨ContinuousLinearEquiv.ofBijective (differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p)
      (LinearMap.ker_eq_bot.2 (g.differential_solid_bijective i p).1)
      (LinearMap.range_eq_top.2 (g.differential_solid_bijective i p).2), rfl⟩ _

/-- The coordinates of a section with a value given by the differential. -/
theorem coordField_eq {i : Fin L.numComponents} {X : ∀ x : M, TangentSpace (𝓡 3) x} {p : ℝ × ℂ}
    {a : ℝ} {z : ℂ}
    (h : (X (σ i p) : E3) = differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p (a, z)) :
    coordField (σ i) X p = vec a z := by
  rw [coordField, vec]
  exact congrArg UnknotTube.splitEquiv.symm ((g.differential_solid_bijective i p).1
    ((g.differential_solid_inverse i p _).trans h))

/-- A section read in space is its coordinates read in the frame. -/
theorem pullVector_eq_solidReadMap (i : Fin L.numComponents) {y : E3} (hy : y ∉ L.image) {p : ℝ × ℂ}
    (h : σ i p = ψ (toSphereThree y)) (X : ∀ x : M, TangentSpace (𝓡 3) x) :
    pullVector (ψ ∘ toSphereThree) X y =
      solidReadMap ψ (σ i) y (tubeCover p) (coordField (σ i) X p) := by
  refine pullVector_eq_of_differential (g.isLocalDiffeomorphAt_exterior hy) ?_
  simp only [solidReadMap, coordField, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
  rw [onSolidTorus_tubeCover (g.isTubeSystem_solid.differential_add_one i)]
  refine (congrArg (fun V : E3 => differential (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) y
    ((differential (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) y).inverse V))
    (g.differential_solid_inverse i p (X (σ i p)))).trans ?_
  refine (differential_pullVector (s := fun _ => (X (σ i p) : E3))
    (g.isLocalDiffeomorphAt_exterior hy)).trans ?_
  show (X (σ i p) : E3) = X (ψ (toSphereThree y))
  rw [h]

theorem solidReadMap_injective (i : Fin L.numComponents) {y : E3} (hy : y ∉ L.image)
    (q : Circle × ℂ) : Injective (solidReadMap ψ (σ i) y q) := fun u v h => by
  obtain ⟨p, rfl⟩ := surjective_tubeCover q
  simp only [solidReadMap, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at h
  rw [onSolidTorus_tubeCover (g.isTubeSystem_solid.differential_add_one i)] at h
  have hψ := bijective_differential (g.isLocalDiffeomorphAt_exterior hy) (by simp)
  refine UnknotTube.splitEquiv.injective ((g.differential_solid_bijective i p).1 ?_)
  have e : ∀ V : E3, differential (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) y
      ((differential (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) y).inverse V) = V := fun V =>
    ContinuousLinearMap.IsInvertible.self_apply_inverse
      ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.2 hψ.1)
        (LinearMap.range_eq_top.2 hψ.2), rfl⟩ V
  rw [← e (differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p _), h, e]

/-- The frame at the points `y` of space over the points `q` of a new solid torus. -/
theorem continuous_solidReadMap (i : Fin L.numComponents) (y : C(Circle, E3))
    (q : C(Circle, Circle × ℂ)) (hy : ∀ a, y a ∉ L.image)
    (h : ∀ a, onSolidTorus (σ i) (q a) = ψ (toSphereThree (y a))) :
    Continuous fun a => solidReadMap ψ (σ i) (y a) (q a) := by
  refine continuous_clm_apply.2 fun v => continuous_iff_continuousAt.2 fun a => ?_
  let W : ℝ × ℂ → TangentBundle (𝓡 3) M := fun p =>
    ⟨σ i p, differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p (UnknotTube.splitEquiv v)⟩
  have hW : Continuous W :=
    (((g.isTubeSystem_solid.isLocalDiffeomorph i).contMDiff).continuous_tangentMap (by simp)).comp
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℂ)).symm.continuous.comp
        (continuous_id.prodMk continuous_const) :
        Continuous fun p : ℝ × ℂ => (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℂ)).symm
          (p, UnknotTube.splitEquiv v))
  have hper : ∀ t z, W (t + 1, z) = W (t, z) := fun t z =>
    congrArg₂ (fun x (V : E3) => (⟨x, V⟩ : TangentBundle (𝓡 3) M)) (g.solid_periodic i t z)
      (by rw [g.isTubeSystem_solid.differential_add_one])
  exact continuousAt_inverse_differential (f := ψ ∘ toSphereThree) (y := y)
    (W := fun a => onSolidTorus W (q a)) y.continuous.continuousAt
    ((continuous_onSolidTorus hper hW).comp q.continuous).continuousAt (fun a => h a)
    (g.isLocalDiffeomorphAt_exterior (hy a))

variable (i : Fin L.numComponents) {r : ℝ}

/-- The longitude of radius `r`. -/
def longPoint (r : ℝ) : C(Circle, E3) :=
  ⟨fun a => onSolidTorus (τ i) (a, (r : ℂ)),
    (continuous_onSolidTorus (g.tubes.periodic i) (g.tubes.smooth i).continuous).comp (by fun_prop)⟩

/-- The meridian of radius `r`. -/
def merPoint (r : ℝ) : C(Circle, E3) :=
  ⟨fun a => τ i (0, (r : ℂ) * a), (g.tubes.smooth i).continuous.comp (by fun_prop)⟩

theorem longPoint_notMem (hr : 0 < r) (a : Circle) : g.longPoint i r a ∉ L.image :=
  g.tubes.apply_notMem_image _ (Complex.ofReal_ne_zero.2 hr.ne')

theorem merPoint_notMem (hr : 0 < r) (a : Circle) : g.merPoint i r a ∉ L.image :=
  g.tubes.apply_notMem_image _
    (mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero a))

theorem longPoint_eq (hr : 0 < r) (a : Circle) :
    σ i (0, (r : ℂ) * a) = ψ (toSphereThree (g.longPoint i r a)) := by
  have h := g.onSolidTorus_eq i 1 a hr
  rw [Circle.coe_one, mul_one] at h
  refine Eq.trans ?_ h
  simp [onSolidTorus]

theorem merPoint_eq (hr : 0 < r) (a : Circle) :
    onSolidTorus (σ i) (a, (r : ℂ)) = ψ (toSphereThree (g.merPoint i r a)) := by
  have h := g.onSolidTorus_eq i a 1 hr
  rw [Circle.coe_one, mul_one] at h
  rw [h]
  simp [IsOpenTubeFamily.sphereTube, onSolidTorus, merPoint]

variable (hr : 0 < r)

/-- **The frame along the longitude**: the coordinates at `(0, r a)` read in space. -/
def longFrame : C(Circle × E3, E3) :=
  ⟨fun q => solidReadMap ψ (σ i) (g.longPoint i r q.1) (1, (r : ℂ) * q.1) q.2,
    ((g.continuous_solidReadMap i (g.longPoint i r) ⟨fun a => (1, (r : ℂ) * a), by fun_prop⟩
      (g.longPoint_notMem i hr) fun a => (by
        rw [← g.longPoint_eq i hr a]
        simp [onSolidTorus])).comp continuous_fst).clm_apply continuous_snd⟩

/-- **The frame along the meridian**: the coordinates at `(a, r)` read in space. -/
def merFrame : C(Circle × E3, E3) :=
  ⟨fun q => solidReadMap ψ (σ i) (g.merPoint i r q.1) (q.1, (r : ℂ)) q.2,
    ((g.continuous_solidReadMap i (g.merPoint i r) ⟨fun a => (a, (r : ℂ)), by fun_prop⟩
      (g.merPoint_notMem i hr) (g.merPoint_eq i hr)).comp continuous_fst).clm_apply continuous_snd⟩

theorem isFrame_longFrame : IsFrame (g.longFrame i hr) where
  ne_zero a _ hv h :=
    hv (g.solidReadMap_injective i (g.longPoint_notMem i hr a) _ (h.trans (map_zero _).symm))
  map_neg _ v := map_neg (solidReadMap _ _ _ _) v

theorem isFrame_merFrame : IsFrame (g.merFrame i hr) where
  ne_zero a _ hv h :=
    hv (g.solidReadMap_injective i (g.merPoint_notMem i hr a) _ (h.trans (map_zero _).symm))
  map_neg _ v := map_neg (solidReadMap _ _ _ _) v

/-- A section along the longitude in the frame. -/
theorem pullVector_longPoint (X : ∀ x : M, TangentSpace (𝓡 3) x) (a : Circle) :
    pullVector (ψ ∘ toSphereThree) X (g.longPoint i r a) =
      g.longFrame i hr (a, coordField (σ i) X (0, (r : ℂ) * a)) := by
  rw [g.pullVector_eq_solidReadMap i (g.longPoint_notMem i hr a) (g.longPoint_eq i hr a),
    tubeCover_zero]
  rfl

/-- A section along the meridian in the frame. -/
theorem pullVector_merPoint (X : ∀ x : M, TangentSpace (𝓡 3) x) (t : ℝ) :
    pullVector (ψ ∘ toSphereThree) X (g.merPoint i r (Circle.exp (2 * π * t))) =
      g.merFrame i hr (Circle.exp (2 * π * t), coordField (σ i) X (t, (r : ℂ))) := by
  rw [g.pullVector_eq_solidReadMap i (g.merPoint_notMem i hr _) (p := (t, (r : ℂ)))
    (by rw [← g.merPoint_eq i hr]; exact (onSolidTorus_tubeCover (g.solid_periodic i) _).symm)]
  rfl

/-- The boundary of a spanning chain as images of the circle. -/
theorem tubeBoundary_eq_pushChain (c : Fin L.numComponents → ℤ) (r : ℝ) :
    tubeBoundary g.tubes i c r = pushChain (g.longPoint i r) 1 circleCycle +
      ∑ j, c j • pushChain (g.merPoint j r) 1 circleCycle := by
  simp only [tubeBoundary, tubeLongitudeChain, tubeMeridianChain, circleCycle, pushChain_toChain,
    curveEdge]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j _ => ?_)
  · refine congrArg SingularSimplex.toChain (ContinuousMap.ext fun t => ?_)
    exact (onSolidTorus_tubeCover (g.tubes.periodic i)
      (((stdSimplexHomeomorphUnitInterval t : unitInterval) : ℝ), (r : ℂ))).symm
  · rfl

/-- **Along the longitude of a positive tube the degree of the turn is one.** -/
theorem hasTurnDegree_longFrame (hs : tubeSign (τ i) = 1) :
    HasTurnDegree (g.longFrame i hr) 1 := by
  have hdet : ∀ a, (solidReadMap ψ (σ i) (g.longPoint i r a) (1, (r : ℂ) * a)).det ≠ 0 :=
      fun a h0 => by
    have hinj := g.solidReadMap_injective i (g.longPoint_notMem i hr a) (1, (r : ℂ) * a)
    exact (LinearEquiv.ofBijective (solidReadMap ψ (σ i) _ _).toLinearMap ⟨hinj,
      LinearMap.injective_iff_surjective.1 hinj⟩).isUnit_det'.ne_zero h0
  set Λ := solidReadMap ψ (σ i) (g.longPoint i r 1) (1, (r : ℂ) * ((1 : Circle) : ℂ))
  set D := fderiv ℝ (τ i) (0, (r : ℂ))
  set y := τ i (0, (r : ℂ))
  have hy : g.longPoint i r 1 = y := by simp [longPoint, onSolidTorus, y]
  have hyL : y ∉ L.image := hy ▸ g.longPoint_notMem i hr 1
  have hf := g.isLocalDiffeomorphAt_exterior hyL
  -- the differentials along two curves through the point
  have key : ∀ (c : ℝ → ℝ × ℂ) (k : ℝ → ℝ × ℂ) (c' k' : ℝ × ℂ) (t : ℝ),
      c t = (0, (r : ℂ)) → k t = (0, (r : ℂ)) → HasDerivAt c c' t → HasDerivAt k k' t →
      (∀ᶠ x in 𝓝 t, σ i (k x) = ψ (toSphereThree (τ i (c x)))) →
      Λ (vec k'.1 k'.2) = D c' := by
    intro c k c' k' t hct hkt hc hk he
    have hσ : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) (0, (r : ℂ))
        (differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) (0, (r : ℂ))) :=
      ((g.solid_localDiffeomorph i _).contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
    have hψ : HasMFDerivAt (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) y
        (differential (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) y) :=
      (hf.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
    have hτc : HasDerivAt (fun x => τ i (c x)) (D c') t :=
      HasFDerivAt.comp_hasDerivAt t
        (hct.symm ▸ ((g.tubes.smooth i).differentiable (by simp) (0, (r : ℂ))).hasFDerivAt :
          HasFDerivAt (τ i) D (c t)) hc
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (σ i ∘ k) t
        ((differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) (0, (r : ℂ))).comp
          (ContinuousLinearMap.toSpanSingleton ℝ k')) :=
      HasMFDerivAt.comp t (hkt.symm ▸ hσ) hk.hasFDerivAt.hasMFDerivAt
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (σ i ∘ k) t
        ((differential (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) y).comp
          (ContinuousLinearMap.toSpanSingleton ℝ (D c'))) := by
      refine HasMFDerivAt.congr_of_eventuallyEq (HasMFDerivAt.comp (g := ψ ∘ toSphereThree) t
        (by rw [hct]; exact hψ) hτc.hasFDerivAt.hasMFDerivAt) (he.mono fun x hx => hx)
    have h3 := DFunLike.congr_fun (hasMFDerivAt_unique h1 h2) (1 : ℝ)
    have h4 : differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) (0, (r : ℂ)) ((1 : ℝ) • k') =
        differential (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) y ((1 : ℝ) • D c') := h3
    rw [one_smul, one_smul] at h4
    simp only [Λ, solidReadMap, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    rw [hy, Circle.coe_one, mul_one, ← tubeCover_zero,
      onSolidTorus_tubeCover (g.isTubeSystem_solid.differential_add_one i)]
    simp only [vec, ContinuousLinearEquiv.apply_symm_apply]
    exact pullVector_eq_of_differential (s := fun _ =>
      differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) (0, (r : ℂ)) (k'.1, k'.2)) hf h4.symm
  have hu : HasDerivAt (fun x : ℝ => (r : ℂ) * unitPoint x) ((r : ℂ) * (2 * π * Complex.I)) 0 := by
    have h := (hasDerivAt_unitPoint (0 : ℝ)).const_mul (r : ℂ)
    simpa [unitPoint] using h
  have e1 := key (fun x => (0, (r : ℂ) * unitPoint x)) (fun x => (x, (r : ℂ)))
    (0, (r : ℂ) * (2 * π * Complex.I)) (1, 0) 0 (by simp [unitPoint]) rfl
    ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk hu)
    ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (r : ℂ)))
    (Eventually.of_forall fun x => by
      simpa [unitPoint] using g.gluing i x 0 r hr)
  have e2 := key (fun x => (0, (x : ℂ))) (fun x => (0, (x : ℂ))) (0, 1) (0, 1) r rfl rfl
    ((hasDerivAt_const r (0 : ℝ)).prodMk (hasDerivAt_id r).ofReal_comp)
    ((hasDerivAt_const r (0 : ℝ)).prodMk (hasDerivAt_id r).ofReal_comp)
    ((eventually_gt_nhds hr).mono fun x hx => by
      simpa [unitPoint] using g.gluing i 0 0 x hx)
  have e3 := key (fun x => (x, (r : ℂ))) (fun x => (0, (r : ℂ) * unitPoint x)) (1, 0)
    (0, (r : ℂ) * (2 * π * Complex.I)) 0 rfl (by simp [unitPoint])
    ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (r : ℂ)))
    ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk hu)
    (Eventually.of_forall fun x => by
      simpa [unitPoint] using g.gluing i 0 x r hr)
  obtain ⟨-, hpos⟩ := g.tubes.tubeSign_mul_tripleProduct_pos i (0, (r : ℂ))
  rw [hs, one_mul] at hpos
  have hI : ((0 : ℝ), (r : ℂ) * (2 * π * Complex.I)) = (2 * π * r) • ((0 : ℝ), Complex.I) := by
    simp only [Prod.smul_mk, smul_zero, Complex.real_smul]
    push_cast
    ring_nf
  have hlt : Λ.det < 0 := by
    have h := CircleSurgery.tripleProduct_map Λ.toLinearMap (vec 1 0) (vec 0 1)
      (vec 0 ((r : ℂ) * (2 * π * Complex.I)))
    simp only [ContinuousLinearMap.coe_coe, e1, e2, e3] at h
    rw [hI, map_smul] at h
    simp only [tripleProduct, Matrix.det_fin_three] at h hpos
    simp [vec, UnknotTube.splitEquiv] at h hpos
    have hpr : 0 < 2 * π * r := by positivity
    nlinarith
  have h := hasTurnDegree_of_linear (A := g.longFrame i hr)
    (fun a => solidReadMap ψ (σ i) (g.longPoint i r a) (1, (r : ℂ) * a)) (fun _ _ => rfl) hdet
  rwa [show (SignType.sign Λ.det : ℤ) = -1 by rw [sign_neg hlt]; rfl, neg_neg] at h

end IsSurgeryGluing

end Canon.Link
