/-
A flat meridian disc in an embedded part of space and the meridians of the other part of the library.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.RibbonGraph.SpaceChart
import Canon.Other.Proofs.Lemmas.Manifold.Graph.TransverseDisc
import Canon.Other.Proofs.Lemmas.Manifold.Meridian.Chart
import Canon.RibbonGraph.Meridian

/-!
# Flat discs and meridians

Let an open part of space be embedded in an oriented 3-manifold, which may have boundary, let a
curve of space go to a curve of the manifold, and let a flat disc of space cross it positively and
go to a disc that meets a set `K` in its centre only, a point near which `K` is the curve.  Then
the boundary of the image disc is homologous off `K` to a meridian of the curve in the sense of
`Canon.IsMeridianLoop`: a small copy of space straightens the curve along the disc.

## Main results

* `RibbonGraphB.exists_isMeridianLoop_of_flatDisc`
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Skein

noncomputable section

namespace RibbonGraphB

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The curve moved in the two directions of the disc, as a map of Euclidean space. -/
private def tube (c : ℝ → ℝ × ℝ × ℝ) (t₀ : ℝ) (u v : ℝ × ℝ × ℝ) (x : E3) : E3 :=
  ofCoords3 (c (t₀ + x 2) + x 0 • u + x 1 • v)

private theorem coords3_tube (c : ℝ → ℝ × ℝ × ℝ) (t₀ : ℝ) (u v : ℝ × ℝ × ℝ) (x : E3) :
    Knot.coords3 (tube c t₀ u v x) = c (t₀ + x 2) + x 0 • u + x 1 • v :=
  coords3_ofCoords3 _

private theorem contDiffAt_tube {c : ℝ → ℝ × ℝ × ℝ} {t₀ : ℝ} (u v : ℝ × ℝ × ℝ) {x : E3}
    (hc : ContDiffAt ℝ ∞ c (t₀ + x 2)) : ContDiffAt ℝ ∞ (tube c t₀ u v) x := by
  have hp : ∀ i : Fin 3, ContDiffAt ℝ ∞ (fun y : E3 => y i) x := fun i =>
    (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff.contDiffAt
  exact ofCoords3.contDiff.contDiffAt.comp x
    (((hc.comp (f := fun y : E3 => t₀ + y 2) x (contDiffAt_const.add (hp 2))).add
      ((hp 0).smul contDiffAt_const)).add ((hp 1).smul contDiffAt_const))

private theorem det_fderiv_tube {c : ℝ → ℝ × ℝ × ℝ} {t₀ : ℝ} (u v : ℝ × ℝ × ℝ)
    (hc : DifferentiableAt ℝ c t₀) :
    LinearMap.det (fderiv ℝ (tube c t₀ u v) 0).toLinearMap = det3 u v (deriv c t₀) := by
  have h2 : HasFDerivAt (fun x : E3 => t₀ + x 2)
      (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ) 0 :=
    ((EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt).const_add t₀
  have hc' : HasFDerivAt c (ContinuousLinearMap.toSpanSingleton ℝ (deriv c t₀))
      (t₀ + (0 : E3) 2) := by
    simpa using hc.hasDerivAt.hasFDerivAt
  have h : HasFDerivAt (tube c t₀ u v) (ofCoords3.comp
      ((EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).smulRight (deriv c t₀) +
        (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).smulRight u +
        (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).smulRight v)) 0 :=
    ofCoords3.hasFDerivAt.comp (0 : E3)
      ((((hc'.comp (0 : E3) h2).congr_fderiv (ContinuousLinearMap.ext fun x => by simp)).add
        (((EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt).smul_const u)).add
        (((EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt).smul_const v))
  rw [h.fderiv, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, det3, ofCoords3_apply]
  ring

/-- Space squeezed into the ball of radius `δ`. -/
private theorem univBall_apply {δ : ℝ} (hδ : 0 < δ) (x : E3) :
    OpenPartialHomeomorph.univBall (0 : E3) δ x = (δ * (√(1 + ‖x‖ ^ 2))⁻¹) • x := by
  rw [OpenPartialHomeomorph.univBall, dif_pos hδ]
  show δ • ((√(1 + ‖x‖ ^ 2))⁻¹ • x) +ᵥ (0 : E3) = _
  simp [smul_smul]

/-- The parameter of the axis under the squeeze. -/
private theorem strictMono_div_sqrt {δ : ℝ} (hδ : 0 < δ) :
    StrictMono fun z : ℝ => δ * (z / √(1 + z ^ 2)) := by
  intro z z' hz
  dsimp only
  rw [← Real.sin_arctan, ← Real.sin_arctan]
  refine mul_lt_mul_of_pos_left (Real.strictMonoOn_sin ?_ ?_ (Real.arctan_strictMono hz)) hδ
  · exact ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
  · exact ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]

omit [FiniteDimensional ℝ E] in
/-- The embedding read on Euclidean space: smooth, positive, with bijective differential. -/
private theorem chart_coords3 {o : Manifold.Orientation I F} {ψ : ℝ × ℝ × ℝ → F}
    {N : Set (ℝ × ℝ × ℝ)} (hN : IsOpen N) (hψ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ ψ N)
    (hpos : ∀ p ∈ N,
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt o ψ p)
    {x : E3} (hx : Knot.coords3 x ∈ N) :
    ContMDiffAt (𝓡 3) I ∞ (ψ ∘ Knot.coords3) x ∧
      (Manifold.Orientation.euclidean 3).PreservesAt o (ψ ∘ Knot.coords3) x := by
  have h1 : ContMDiffAt (𝓡 3) I ∞ (ψ ∘ Knot.coords3) x :=
    (hψ.contMDiffAt (hN.mem_nhds hx)).comp x (Knot.coords3.contMDiff.contMDiffAt)
  refine ⟨h1, ?_⟩
  have hcomp : ψ = (ψ ∘ Knot.coords3) ∘ ofCoords3 :=
    funext fun q => congrArg ψ (coords3_ofCoords3 q).symm
  have h2 := hpos _ hx
  have h3 := preserves_ofCoords3 (Knot.coords3 x)
  rw [hcomp] at h2
  rw [← ofCoords3_coords3 x]
  exact Manifold.Orientation.PreservesAt.of_comp_right h3 h2
    (by rw [ofCoords3_coords3]; exact h1.mdifferentiableAt (by simp))
    (ofCoords3.contMDiff.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0))

/-- **The boundary of a flat disc is homologous to a meridian.**  The curve `c` of space goes by
the embedding `ψ` of the open set `N` to the curve `a` near the parameter `t₀`; the disc with
centre `c t₀` and radii `u`, `v` lies in `N`, meets `K` under `ψ` only at the centre, and has with
the curve intersection number `+1`; and near `a t₀` the set `K` is the curve. -/
theorem exists_isMeridianLoop_of_flatDisc {o : Manifold.Orientation I F} {K : Set F}
    {ψ : ℝ × ℝ × ℝ → F} {N : Set (ℝ × ℝ × ℝ)} (hN : IsOpen N)
    (hψ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ ψ N) (hinj : InjOn ψ N)
    (hpos : ∀ p ∈ N,
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt o ψ p)
    {a : ℝ → F} {D : Set ℝ} {c : ℝ → ℝ × ℝ × ℝ} {t₀ η : ℝ} (hη : 0 < η)
    (hc : ∀ t ∈ Ioo (t₀ - η) (t₀ + η),
      t ∈ D ∧ ContDiffAt ℝ ∞ c t ∧ c t ∈ N ∧ a t = ψ (c t) ∧ a t ∈ K)
    (hclosed : ∀ η' ∈ Ioc 0 η, IsClosed (K \ a '' Ioo (t₀ - η') (t₀ + η')))
    {u v : ℝ × ℝ × ℝ} (hdet : 0 < det3 u v (deriv c t₀))
    (hdiscN : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ 1 → c t₀ + x • u + y • v ∈ N)
    (honly : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ 1 → ψ (c t₀ + x • u + y • v) ∈ K → x = 0 ∧ y = 0)
    {γ : C(Circle, ↥Kᶜ)}
    (hγ : ∀ w : Circle, (γ w : F) = ψ (c t₀ + (w : ℂ).re • u + (w : ℂ).im • v)) :
    ∃ μ : C(Circle, ↥Kᶜ), Canon.IsMeridianLoop o.toOther K a D μ ∧
      Canon.loopHomologyClass γ = Canon.loopHomologyClass μ := by
  have ht₀ : t₀ ∈ Ioo (t₀ - η) (t₀ + η) := ⟨by linarith, by linarith⟩
  obtain ⟨-, hc₀, hcN, hac, -⟩ := hc t₀ ht₀
  set G := tube c t₀ u v with hG
  have hG0 : Knot.coords3 (G 0) = c t₀ := by simp [hG, coords3_tube]
  have hGsm0 : ContDiffAt ℝ ∞ G 0 := contDiffAt_tube u v (by simpa using hc₀)
  have hdet0 : 0 < LinearMap.det (fderiv ℝ G 0).toLinearMap := by
    rw [det_fderiv_tube u v (hc₀.differentiableAt (by simp))]
    exact hdet
  -- a ball on which the straightening is a positive embedding
  let L : E3 ≃L[ℝ] E3 := (LinearMap.equivOfDetNeZero _ hdet0.ne').toContinuousLinearEquiv
  have hL : HasFDerivAt G (L : E3 →L[ℝ] E3) 0 :=
    (hGsm0.differentiableAt (by simp)).hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext fun _ => rfl)
  have hs := hGsm0.hasStrictFDerivAt' hL (by simp)
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hs.toOpenPartialHomeomorph G).open_source.eventually_mem
      hs.mem_toOpenPartialHomeomorph_source |>.and
    (((ContinuousLinearMap.continuous_det.continuousAt.comp
        (hGsm0.continuousAt_fderiv (by simp))).eventually_mem (isOpen_Ioi.mem_nhds hdet0)).and
    ((Knot.coords3.continuous.continuousAt.comp hGsm0.continuousAt).eventually_mem
      (hN.mem_nhds (show (Knot.coords3 ∘ G) 0 ∈ N by rw [Function.comp_apply, hG0]; exact hcN)))))
  set η' := min η δ₀
  have hη' : η' ∈ Ioc 0 η := ⟨lt_min hη hδ₀, min_le_left _ _⟩
  have hη'mem : ∀ {t : ℝ}, t ∈ Ioo (t₀ - η') (t₀ + η') → t ∈ Ioo (t₀ - η) (t₀ + η) :=
    fun ht => ⟨by linarith [ht.1, hη'.2], by linarith [ht.2, hη'.2]⟩
  -- on a smaller ball only the axis goes into `K`
  have hcont : ContinuousAt (fun x => ψ (Knot.coords3 (G x))) 0 :=
    (show ContinuousAt ψ ((Knot.coords3 ∘ G) 0) by
      rw [Function.comp_apply, hG0]; exact hψ.continuousOn.continuousAt (hN.mem_nhds hcN)).comp
      (Knot.coords3.continuous.continuousAt.comp hGsm0.continuousAt)
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff_ball.1
    (hcont.eventually_mem ((hclosed η' hη').isOpen_compl.mem_nhds fun h => h.2
      ⟨t₀, ⟨by linarith [hη'.1], by linarith [hη'.1]⟩, by rw [hac, hG0]⟩))
  set δ := min (min δ₁ η') 1
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hη'.1) one_pos
  have hδδ₁ : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδη : δ ≤ η' := (min_le_left _ _).trans (min_le_right _ _)
  have hδ₀' : ∀ x ∈ ball (0 : E3) δ, x ∈ ball (0 : E3) δ₀ :=
    fun x hx => ball_subset_ball (hδη.trans (min_le_right _ _)) hx
  have hpar : ∀ x ∈ ball (0 : E3) δ, t₀ + x 2 ∈ Ioo (t₀ - η') (t₀ + η') := fun x hx => by
    have h := ((PiLp.norm_apply_le x 2).trans_lt (mem_ball_zero_iff.1 hx)).trans_le hδη
    rw [Real.norm_eq_abs, abs_lt] at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hK : ∀ x ∈ ball (0 : E3) δ, ψ (Knot.coords3 (G x)) ∈ K ↔ x 0 = 0 ∧ x 1 = 0 := by
    refine fun x hx => ⟨fun h => ?_, fun ⟨h0, h1⟩ => ?_⟩
    · by_contra hne
      refine hball₁ x (ball_subset_ball hδδ₁ hx) ⟨h, ?_⟩
      rintro ⟨t, ht, hta⟩
      obtain ⟨-, -, hctN, hct, -⟩ := hc t (hη'mem ht)
      have heq : Knot.coords3 (G x) = c t :=
        hinj (hball x (hδ₀' x hx)).2.2 hctN (hta.symm.trans hct)
      have hy : (!₂[0, 0, t - t₀] : E3) ∈ ball (0 : E3) δ₀ := by
        rw [mem_ball_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_three]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          norm_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_add]
        rw [Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs, abs_lt]
        exact ⟨by linarith [ht.1, min_le_right η δ₀], by linarith [ht.2, min_le_right η δ₀]⟩
      have : x = !₂[0, 0, t - t₀] := by
        refine (hs.toOpenPartialHomeomorph G).injOn (hball x (hδ₀' x hx)).1 (hball _ hy).1 ?_
        show G x = G _
        rw [← ofCoords3_coords3 (G x), heq]
        simp [hG, tube]
      exact hne (by simp [this])
    · obtain ⟨-, -, -, hat, hatK⟩ := hc _ (hη'mem (hpar x hx))
      rw [hG, coords3_tube, h0, h1, zero_smul, zero_smul, add_zero, add_zero, ← hat]
      exact hatK
  -- the copy of space
  set b := OpenPartialHomeomorph.univBall (0 : E3) δ
  have hbmem : ∀ x, b x ∈ ball (0 : E3) δ := fun x => by
    rw [← OpenPartialHomeomorph.univBall_target _ hδ]
    exact b.map_source (by simp [b])
  have hbpos : (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) b :=
    ((Manifold.Orientation.euclidean 3).preserves_toOther_iff _ _).1
      (by rw [Manifold.Orientation.toOther_euclidean]
          exact Canon.isOrientationPreserving_univBall hδ)
  have hGat : ∀ x, ContMDiffAt (𝓡 3) (𝓡 3) ∞ G (b x) := fun x =>
    (contDiffAt_tube u v (hc _ (hη'mem (hpar _ (hbmem x)))).2.1).contMDiffAt
  have hGpos : ∀ x, (Manifold.Orientation.euclidean 3).PreservesAt
      (Manifold.Orientation.euclidean 3) G (b x) := fun x => by
    rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos]
    have h : 0 < LinearMap.det (fderiv ℝ G (b x)).toLinearMap := (hball _ (hδ₀' _ (hbmem x))).2.1
    rw [← Manifold.Orientation.basisFun_det_apply_single] at h
    exact h
  set φ : E3 → F := (ψ ∘ Knot.coords3) ∘ G ∘ b with hφ
  have hch : ∀ x, ContMDiffAt (𝓡 3) I ∞ (ψ ∘ Knot.coords3) (G (b x)) ∧
      (Manifold.Orientation.euclidean 3).PreservesAt o (ψ ∘ Knot.coords3) (G (b x)) := fun x =>
    chart_coords3 hN hψ hpos (hball _ (hδ₀' _ (hbmem x))).2.2
  have hbat : ∀ x, ContMDiffAt (𝓡 3) (𝓡 3) ∞ b x := fun x =>
    (Canon.isLocalDiffeomorphAt_univBall hδ x).contMDiffAt
  have hφs : ∀ x, ContMDiffAt (𝓡 3) I ∞ φ x := fun x =>
    (hch x).1.comp x ((hGat x).comp x (hbat x))
  have hφp : (Manifold.Orientation.euclidean 3).Preserves o φ := fun x =>
    (hch x).2.comp (g := ψ ∘ Knot.coords3) (f := G ∘ b)
      ((hGpos x).comp (g := G) (f := b) (hbpos x) ((hGat x).mdifferentiableAt (by simp))
        ((hbat x).mdifferentiableAt (by simp))) ((hch x).1.mdifferentiableAt (by simp))
      (((hGat x).comp x (hbat x)).mdifferentiableAt (by simp))
  have hφK : ∀ x, φ x ∈ K ↔ x 0 = 0 ∧ x 1 = 0 := fun x => by
    refine (hK _ (hbmem x)).trans ?_
    have : 0 < δ * (√(1 + ‖x‖ ^ 2))⁻¹ := by positivity
    simp [b, univBall_apply hδ, this.ne']
  let μ : C(Circle, ↥Kᶜ) := ⟨fun w => ⟨φ !₂[(w : ℂ).re, (w : ℂ).im, 0], fun h => by
      obtain ⟨h0, h1⟩ := (hφK _).1 h
      exact Circle.coe_ne_zero w (Complex.ext (by simpa using h0) (by simpa using h1))⟩,
    (Continuous.comp (g := φ) (continuous_iff_continuousAt.2 fun x => (hφs x).continuousAt)
      (by fun_prop)).subtype_mk _⟩
  refine ⟨μ, ⟨φ, fun x => ?_, fun x y h => ?_, ?_, hφK,
    ⟨fun z => t₀ + δ * (z / √(1 + z ^ 2)), fun z z' h =>
      (add_lt_add_iff_left t₀).2 (strictMono_div_sqrt hδ h),
      continuous_const.add (continuous_const.mul (continuous_id.div (by fun_prop)
        fun z => (Real.sqrt_pos.2 (by positivity)).ne')), fun z => ?_⟩, fun w => rfl⟩, ?_⟩
  · refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      (BoundarylessManifold.isInteriorPoint (I := 𝓡 3)) (.of_forall hφs) ?_
    obtain ⟨A, hA, -⟩ := hφp x
    rw [show ⇑(mfderiv (𝓡 3) I φ x) = ⇑A from funext fun w => (hA w).symm]
    exact A.bijective
  · have h1 : Knot.coords3 (G (b x)) = Knot.coords3 (G (b y)) :=
      hinj (hball _ (hδ₀' _ (hbmem x))).2.2 (hball _ (hδ₀' _ (hbmem y))).2.2 h
    refine b.injOn (by simp [b]) (by simp [b]) ((hs.toOpenPartialHomeomorph G).injOn
      (hball _ (hδ₀' _ (hbmem x))).1 (hball _ (hδ₀' _ (hbmem y))).1 ?_)
    show G (b x) = G (b y)
    rw [← ofCoords3_coords3 (G (b x)), h1, ofCoords3_coords3]
  · rw [← Manifold.Orientation.toOther_euclidean, Manifold.Orientation.preserves_toOther_iff]
    exact hφp
  · have hb : (b !₂[0, 0, z]) = (!₂[0, 0, δ * (z / √(1 + z ^ 2))] : E3) := by
      rw [univBall_apply hδ]
      ext i
      fin_cases i <;>
        simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, div_eq_inv_mul, mul_assoc,
          Real.sq_sqrt (sq_nonneg z)]
    have hm := hpar _ (hbmem !₂[0, 0, z])
    simp only [hb, Matrix.cons_val] at hm
    obtain ⟨hD, -, -, hat, -⟩ := hc _ (hη'mem hm)
    refine ⟨hD, ?_⟩
    show ψ (Knot.coords3 (G (b !₂[0, 0, z]))) = _
    rw [hb, hat, hG, coords3_tube]
    simp
  -- the small circle in the disc
  have hk : 0 < δ * (√2)⁻¹ ∧ δ * (√2)⁻¹ ≤ 1 := by
    refine ⟨by positivity, mul_le_one₀ (min_le_right _ _) (by positivity) ?_⟩
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 one_le_two)
  set k := δ * (√2)⁻¹ with hk'
  have hsq : ∀ w : Circle, (w : ℂ).re ^ 2 + (w : ℂ).im ^ 2 = 1 := fun w => by
    have := Circle.normSq_coe w
    rw [Complex.normSq_apply] at this
    linarith [this, sq (w : ℂ).re, sq (w : ℂ).im]
  have hμ : ∀ w : Circle,
      (μ w : F) = ψ (c t₀ + (k * (w : ℂ).re) • u + (k * (w : ℂ).im) • v) := fun w => by
    show ψ (Knot.coords3 (G (b !₂[(w : ℂ).re, (w : ℂ).im, 0]))) = _
    rw [hG, coords3_tube, univBall_apply hδ]
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, hsq, hk', one_add_one_eq_two]
  have hl : ∀ s : unitInterval, 0 < 1 - (1 - k) * (s : ℝ) ∧ 1 - (1 - k) * (s : ℝ) ≤ 1 := fun s =>
    ⟨by nlinarith [s.2.1, s.2.2, hk.1, hk.2], by nlinarith [s.2.1, s.2.2, hk.1, hk.2]⟩
  have hdisc : ∀ (s : unitInterval) (w : Circle),
      ((1 - (1 - k) * (s : ℝ)) * (w : ℂ).re) ^ 2 + ((1 - (1 - k) * (s : ℝ)) * (w : ℂ).im) ^ 2 ≤ 1 :=
    fun s w => by
      rw [mul_pow, mul_pow, ← mul_add, hsq, mul_one]
      nlinarith [hl s]
  have hoff : ∀ p : unitInterval × Circle, ψ (c t₀ +
      ((1 - (1 - k) * (p.1 : ℝ)) * (p.2 : ℂ).re) • u +
      ((1 - (1 - k) * (p.1 : ℝ)) * (p.2 : ℂ).im) • v) ∈ Kᶜ := fun p h => by
    obtain ⟨h0, h1⟩ := honly _ _ (hdisc p.1 p.2) h
    exact Circle.coe_ne_zero p.2 (Complex.ext ((mul_eq_zero.1 h0).resolve_left (hl p.1).1.ne')
      ((mul_eq_zero.1 h1).resolve_left (hl p.1).1.ne'))
  have hcont' : Continuous fun p : unitInterval × Circle => ψ (c t₀ +
      ((1 - (1 - k) * (p.1 : ℝ)) * (p.2 : ℂ).re) • u +
      ((1 - (1 - k) * (p.1 : ℝ)) * (p.2 : ℂ).im) • v) :=
    hψ.continuousOn.comp_continuous (by fun_prop) fun p => hdiscN _ _ (hdisc p.1 p.2)
  exact Canon.loopHomologyClass_eq_of_homotopic ⟨
    { toFun := fun p => ⟨_, hoff p⟩
      continuous_toFun := hcont'.subtype_mk _
      map_zero_left := fun w => Subtype.ext ((by simp : ψ _ = _).trans (hγ w).symm)
      map_one_left := fun w => Subtype.ext ((by simp : ψ _ = _).trans (hμ w).symm) }⟩

end RibbonGraphB

end
