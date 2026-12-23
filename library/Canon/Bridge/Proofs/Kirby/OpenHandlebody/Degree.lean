import Canon.Bridge.Proofs.Kirby.OpenHandlebody.Form
import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.HomeomorphPush
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.SignatureOrientation
import Canon.Other.Proofs.Lemmas.Manifold.OrientationAt.Sides

/-!
# The degree in the boxes of an open embedding of a handlebody

Whether an injective map preserves orientation in the sense of local degree is constant on
connected sets.  The collar of a handle is a smooth positive change of coordinates of the box, so
if the ball preserves orientation in that sense, so does the handle, and a fundamental cycle has
degree one at the centre of the box.  No smoothness of the maps into the manifold is needed.

## Main results

* `Canon.SpatialFramedLink.IsOpenHandlebodyEmbedding.isNullAway_handleBox`: the degree of a box
  from the orientation of the ball.
-/

noncomputable section

open Set Filter Topology Module Function
open scoped Manifold ContDiff ComplexConjugate

namespace Canon

open BoxCochain

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

namespace SpatialFramedLink.IsOpenHandlebodyEmbedding

variable {W : Type} [TopologicalSpace W] [ChartedSpace E4 W]
  [IsManifold (𝓡 4) ∞ W] {F : SpatialFramedLink} {S : Finset (Fin F.numComponents)}
  {o : ManifoldOrientation (𝓡 4) W}
  {τ : Fin F.numComponents → ℝ × ℂ → E3}
  {Δ : Fin F.numComponents → ℂ → E3}
  {ψ : E4 → W} {σ : {i // i ∉ S} → ℂ × ℂ → W}

variable (h : F.IsOpenHandlebodyEmbedding S τ Δ ψ σ)

omit [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W] in
include h in
/-- The sign of a tube times the orientation of its coordinates is positive. -/
theorem tubeSign_mul_tripleProduct_pos (j : {i // i ∉ S}) :
    0 < h.tubeSign j * tripleProduct (fderiv ℝ (τ j) (0, 0) (1, 0))
      (fderiv ℝ (τ j) (0, 0) (0, 1)) (fderiv ℝ (τ j) (0, 0) (0, Complex.I)) := by
  set t := τ j
  set v : Fin (finrank ℝ (ℝ × ℂ)) → ℝ × ℂ := fun k =>
    SolidTorus.coverBasis (Fin.cast SolidTorus.finrank_cover k)
  have hv : IsPositiveFrame SolidTorus.coverOrientation v := by
    have := isPositiveFrame_orientation_self
      (SolidTorus.coverBasis.reindex (finCongr SolidTorus.finrank_cover.symm))
    rw [show v = ⇑(SolidTorus.coverBasis.reindex (finCongr SolidTorus.finrank_cover.symm)) from
      funext fun k => by simp [v]]
    exact this
  have key : ∀ {o' : Orientation ℝ E3 (Fin (finrank ℝ E3))},
      PreservesOrientation (fderiv ℝ t (0, 0)).toLinearMap SolidTorus.coverOrientation o' →
      IsPositiveFrame o' fun k => ![fderiv ℝ t (0, 0) (1, 0), fderiv ℝ t (0, 0) (0, 1),
        fderiv ℝ t (0, 0) (0, Complex.I)] (Fin.cast finrank_euclideanSpace_fin k) := by
    rintro o' ⟨hh, hiff⟩
    refine Eq.mp (congrArg (IsPositiveFrame _) (funext fun k => ?_)) ((hiff v).1 hv)
    show fderiv ℝ t (0, 0) (v _) = _
    have e : Fin.cast SolidTorus.finrank_cover (Fin.cast hh k) =
        Fin.cast finrank_euclideanSpace_fin k := rfl
    simp only [v, e]
    generalize Fin.cast finrank_euclideanSpace_fin k = m
    fin_cases m <;> simp [SolidTorus.coverBasis, Module.Basis.coe_ofEquivFun] <;> rfl
  have hdet : IsPositiveFrame (euclideanOrientation 3) (fun k => ![fderiv ℝ t (0, 0) (1, 0),
        fderiv ℝ t (0, 0) (0, 1), fderiv ℝ t (0, 0) (0, Complex.I)]
          (Fin.cast finrank_euclideanSpace_fin k)) ↔
      0 < tripleProduct (fderiv ℝ t (0, 0) (1, 0)) (fderiv ℝ t (0, 0) (0, 1))
        (fderiv ℝ t (0, 0) (0, Complex.I)) := by
    rw [isPositiveFrame_euclidean_det, tripleProduct, ← Matrix.det_transpose]
    refine iff_of_eq (congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => 0 < M.det) ?_)
    ext i k
    fin_cases i <;> rfl
  rcases preservesOrientationAt_or_neg (o := SolidTorus.coverManifoldOrientation)
    (o' := standardOrientation 3) (f := t) (x := 0)
    (by rw [differential, mfderiv_eq_fderiv]; exact h.tubes.1.deriv_bijective j 0) with hp | hp
  · have hp' := hp
    rw [PreservesOrientationAt, differential, mfderiv_eq_fderiv] at hp'
    rw [tubeSign, h.tubes.1.linkingNumber_tubeMeridian_of_positive hp, if_pos rfl, Int.cast_one,
      one_mul]
    exact hdet.1 (key hp')
  · have hp' := hp
    rw [PreservesOrientationAt, differential, mfderiv_eq_fderiv] at hp'
    rw [tubeSign, h.tubes.1.linkingNumber_tubeMeridian_of_negative hp, if_pos rfl, Int.cast_neg,
      Int.cast_one, neg_one_mul, neg_pos]
    exact lt_of_le_of_ne (not_lt.1 fun h' => (hdet.2 h').not_neg (key hp'))
      (tripleProduct_fderiv_ne_zero (h.tubes.1.deriv_bijective j _))

/-- The collar of a handle as a map into four-space. -/
def collarMap (τ : ℝ × ℂ → E3) (q : ℂ × ℂ) : E4 :=
  Link.collarRadius ‖q.1‖ • (toSphereThree (τ ((Complex.log q.1).im / (2 * Real.pi), q.2))).1

omit [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W] in
include h in
/-- Over the collar a handle is the ball after the collar map. -/
theorem handle_eq_ball_collarMap (i : {i // i ∉ S}) {q : ℂ × ℂ} (hq : 1 < ‖q.1‖) :
    σ i q = ψ (collarMap (τ i) q) := by
  have he : ((‖q.1‖ : ℝ) : ℂ) * unitPoint ((Complex.log q.1).im / (2 * Real.pi)) = q.1 := by
    rw [unitPoint, Circle.coe_exp, Complex.log_im]
    conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I q.1]
    congr 2
    push_cast
    field_simp
  have := h.attach i ((Complex.log q.1).im / (2 * Real.pi)) q.2 ‖q.1‖ hq
  rwa [he] at this

omit [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W] in
include h in
/-- The collar map goes into the dotted ball. -/
theorem collarMap_mem_dottedBall (i : {i // i ∉ S}) {q : ℂ × ℂ} (hq : 1 < ‖q.1‖) :
    collarMap (τ i) q ∈ F.toLink.dottedBall S Δ :=
  h.smul_mem_dottedBall i _ q.2 (Ioo_subset_Ico_self (Link.collarRadius_mem hq))

omit [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W] in
include h in
/-- The collar map in linear coordinates is continuous over the collar. -/
theorem continuousOn_collarMap_comp (i : {i // i ∉ S}) (L : E4 ≃L[ℝ] ℂ × ℂ) (p : E4) :
    ContinuousOn (fun x => collarMap (τ i) (L (x - p))) {x | 1 < ‖(L (x - p)).1‖} := by
  -- the ball is an embedding, so continuity can be read in the manifold
  refine continuousOn_iff_continuous_domRestrict.2 ?_
  refine continuous_subtype_val.comp (f := fun x : {x | 1 < ‖(L (x - p)).1‖} =>
    (⟨_, h.collarMap_mem_dottedBall i x.2⟩ : ↥(F.toLink.dottedBall S Δ))) ?_
  rw [h.isOpenEmbedding_ball.isInducing.continuous_iff]
  exact (((h.isOpenEmbedding_handle i).continuous.comp (L.continuous.comp
    (continuous_subtype_val.sub continuous_const)))).congr fun x =>
      h.handle_eq_ball_collarMap i x.2

omit [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W] in
include h in
/-- The collar map is differentiable at the points `(r, 0)`. -/
theorem differentiableAt_collarMap (i : {i // i ∉ S}) {r : ℝ} (hr : 1 < r) :
    DifferentiableAt ℝ (collarMap (τ i)) ((r : ℂ), 0) := by
  have hr0 : (0 : ℝ) < r := by linarith
  have : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hS : ContDiff ℝ ∞ fun q : E3 => (toSphereThree q).1 :=
    (contMDiff_coe_sphere.comp contMDiff_toSphereThree).contDiff
  have hfst : DifferentiableAt ℝ (fun q : ℂ × ℂ => q.1) ((r : ℂ), 0) := differentiableAt_fst
  have hlog : DifferentiableAt ℝ (fun q : ℂ × ℂ => (Complex.log q.1).im / (2 * Real.pi))
      ((r : ℂ), 0) := by
    have hl : DifferentiableAt ℝ Complex.log (r : ℂ) :=
      (Complex.differentiableAt_log (Or.inl (by simpa using hr0))).restrictScalars ℝ
    have := Complex.imCLM.differentiableAt.comp ((r : ℂ), (0 : ℂ)) (hl.comp ((r : ℂ), (0 : ℂ)) hfst)
    simpa [div_eq_mul_inv, Function.comp_def] using this.mul_const (2 * Real.pi)⁻¹
  have hrad : DifferentiableAt ℝ (fun q : ℂ × ℂ => Link.collarRadius ‖q.1‖) ((r : ℂ), 0) := by
    have hn : DifferentiableAt ℝ (fun q : ℂ × ℂ => ‖q.1‖) ((r : ℂ), 0) :=
      hfst.norm ℝ (by simpa using hr0.ne')
    have h2 : DifferentiableAt ℝ (fun q : ℂ × ℂ => (1 + (‖q.1‖ ^ 2)⁻¹) / 2) ((r : ℂ), 0) := by
      have h1 : DifferentiableAt ℝ (fun q : ℂ × ℂ => ‖q.1‖ ^ 2) ((r : ℂ), 0) := hn.pow 2
      have h3 : DifferentiableAt ℝ (fun q : ℂ × ℂ => (‖q.1‖ ^ 2)⁻¹) ((r : ℂ), 0) :=
        h1.fun_inv (by simpa using hr0.ne')
      simpa only [div_eq_mul_inv] using (h3.const_add 1).mul_const ((2 : ℝ)⁻¹)
    exact h2.sqrt (by simp only [Complex.norm_real, Real.norm_eq_abs]; positivity)
  exact hrad.smul (((hS.differentiable (by simp)).comp
    ((h.tubes.1.smooth i).differentiable (by simp))).differentiableAt.comp _
      (hlog.prodMk differentiableAt_snd))

omit [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W] in
include h in
/-- The collar map carries the box directions at `(r, 0)` to a positive frame of four-space. -/
theorem det_fderiv_collarMap_boxFrame_pos (i : {i // i ∉ S}) {r : ℝ} (hr : 1 < r) :
    0 < (Matrix.of fun a b : Fin 4 =>
      fderiv ℝ (collarMap (τ i)) ((r : ℂ), 0) (boxFrame (h.tubeSign i) b) a).det := by
  set s := h.tubeSign i
  have hgd := h.differentiableAt_collarMap i hr
  set A := fderiv ℝ (τ i) ((0 : ℝ), (0 : ℂ))
  set q₀ := τ i ((0 : ℝ), (0 : ℂ))
  set ρ := Link.collarRadius r with hρ
  have hρpos : 0 < ρ := Real.sqrt_pos.2 (by positivity)
  -- curves in the collar
  have hcurve : ∀ {c : ℝ → ℂ × ℂ} {γ : ℝ → E4} {v : ℂ × ℂ} {w : E4},
      HasDerivAt c v 0 → HasDerivAt γ w 0 → c 0 = ((r : ℂ), 0) →
      (∀ᶠ u in 𝓝 (0 : ℝ), collarMap (τ i) (c u) = γ u) →
      fderiv ℝ (collarMap (τ i)) ((r : ℂ), 0) v = w := fun {c γ v w} hc hγ hc0 he =>
    (((hgd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc hc0.symm).congr_of_eventuallyEq
      (he.mono fun u hu => hu.symm)).unique hγ)
  have hcoll : ∀ (t : ℝ) (z : ℂ) (u : ℝ), 0 < u → -(1 / 2) < t → t < 1 / 2 →
      collarMap (τ i) ((u : ℂ) * unitPoint t, z) =
        Link.collarRadius u • (toSphereThree (τ i (t, z))).1 := fun t z u hu ht ht' => by
    have ha : Complex.arg ((u : ℂ) * unitPoint t) = 2 * Real.pi * t := by
      rw [Complex.arg_real_mul _ hu, unitPoint]
      exact Circle.arg_exp (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    simp [collarMap, Complex.log_im, ha, abs_of_pos hu, Real.pi_ne_zero, norm_unitPoint]
  have hr0 : (0 : ℝ) < r := by linarith
  have : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hS : ContDiff ℝ ∞ fun q : E3 => (toSphereThree q).1 :=
    (contMDiff_coe_sphere.comp contMDiff_toSphereThree).contDiff
  have htube : ∀ {k : ℝ → ℝ × ℂ} {v : ℝ × ℂ}, HasDerivAt k v 0 → k 0 = (0, 0) →
      HasDerivAt (fun u => ρ • (toSphereThree (τ i (k u))).1)
        (ρ • sphereVelocity q₀ (A v)) 0 := fun {k v} hk hk0 => by
    rw [← fderiv_coe_toSphereThree]
    exact ((hS.differentiable (by simp) q₀).hasFDerivAt.comp_hasDerivAt_of_eq 0
      ((((h.tubes.1.smooth i).differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt_of_eq 0
        hk hk0.symm) (by simp [q₀, hk0])).const_smul ρ
  obtain ⟨d, hd0, hdρ⟩ : ∃ d < 0, HasDerivAt (fun u : ℝ => Link.collarRadius (r + u)) d 0 := by
    have hr0 : 0 < r := by linarith
    have h1 := ((((hasDerivAt_id (0 : ℝ)).const_add r).pow 2).inv
      (by simpa using hr0.ne')).const_add 1 |>.div_const 2 |>.sqrt (by
        simp only [id_eq, add_zero, Pi.pow_apply, Pi.inv_apply]
        positivity)
    refine ⟨_, ?_, h1⟩
    simp only [id_eq, add_zero, Pi.pow_apply, Pi.inv_apply]
    refine div_neg_of_neg_of_pos (div_neg_of_neg_of_pos (div_neg_of_neg_of_pos ?_ ?_) two_pos) ?_
    · simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one, neg_lt_zero]
      positivity
    · positivity
    · positivity
  let U : Fin 4 → E4 := ![ρ • sphereVelocity q₀ (A (0, 1)),
    ρ • sphereVelocity q₀ (A (0, -s • Complex.I)), d • (toSphereThree q₀).1,
    ρ • sphereVelocity q₀ (A ((2 * Real.pi * r)⁻¹, 0))]
  have hu0 : unitPoint 0 = 1 := by simp [unitPoint]
  have hvel : ∀ k, fderiv ℝ (collarMap (τ i)) ((r : ℂ), 0) (boxFrame s k) = U k := by
    intro k
    fin_cases k
    · refine hcurve (c := fun u => ((r : ℂ), (u : ℂ)))
        ((hasDerivAt_const 0 (r : ℂ)).prodMk (hasDerivAt_id (0 : ℝ)).ofReal_comp)
        (htube (k := fun u => (0, (u : ℂ))) ((hasDerivAt_const 0 (0 : ℝ)).prodMk
          (hasDerivAt_id (0 : ℝ)).ofReal_comp) (by simp)) (by simp) ?_
      exact Eventually.of_forall fun u => by
        simpa [hu0] using hcoll 0 (u : ℂ) r hr0 (by norm_num) (by norm_num)
    · refine hcurve (c := fun u => ((r : ℂ), u • (-s • Complex.I)))
        ((hasDerivAt_const 0 (r : ℂ)).prodMk
          (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const (-s • Complex.I)))
        (htube (k := fun u => (0, u • (-s • Complex.I))) ((hasDerivAt_const 0 (0 : ℝ)).prodMk
          (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const (-s • Complex.I))) (by simp))
        (by simp) ?_
      exact Eventually.of_forall fun u => by
        simpa [hu0] using hcoll 0 (u • (-s • Complex.I)) r hr0 (by norm_num) (by norm_num)
    · refine hcurve (c := fun u => (((r + u : ℝ) : ℂ), (0 : ℂ)))
        ((((hasDerivAt_id (0 : ℝ)).const_add r).ofReal_comp).prodMk (hasDerivAt_const 0 _))
        (hdρ.smul_const _) (by simp) ?_
      filter_upwards [Ioi_mem_nhds (show -r < 0 by linarith)] with u hu
      simpa [hu0] using
        hcoll 0 0 (r + u) (by linarith [mem_Ioi.1 hu]) (by norm_num) (by norm_num)
    · refine hcurve (c := fun u => ((r : ℂ) * unitPoint ((2 * Real.pi * r)⁻¹ * u), (0 : ℂ))) ?_
        (htube (k := fun u => ((2 * Real.pi * r)⁻¹ * u, 0))
          ((by simpa using (hasDerivAt_id (0 : ℝ)).const_mul ((2 * Real.pi * r)⁻¹) :
            HasDerivAt (fun u => (2 * Real.pi * r)⁻¹ * u) ((2 * Real.pi * r)⁻¹) 0).prodMk
            (hasDerivAt_const 0 _)) (by simp)) (by simp [hu0]) ?_
      · refine (((hasDerivAt_unitPoint 0).scomp_of_eq (0 : ℝ)
          ((hasDerivAt_id (0 : ℝ)).const_mul ((2 * Real.pi * r)⁻¹)) (by simp)).const_mul
            (r : ℂ)).prodMk (hasDerivAt_const 0 _) |>.congr_deriv ?_
        have := Real.pi_pos.ne'
        simp [boxFrame, hu0, Complex.ext_iff]
        field_simp
      · have hev : ∀ᶠ u : ℝ in 𝓝 0, (2 * Real.pi * r)⁻¹ * u ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) :=
          (continuous_const.mul continuous_id).continuousAt.eventually_mem
            (Ioo_mem_nhds (by simp) (by simp))
        filter_upwards [hev] with u hu
        simpa using hcoll ((2 * Real.pi * r)⁻¹ * u) 0 r hr0 hu.1 hu.2
  have hdet : 0 < (Matrix.of fun a b : Fin 4 => U b a).det := by
    have e : A ((2 * Real.pi * r)⁻¹, 0) = ((2 * Real.pi * r)⁻¹) • A (1, 0) := by
      rw [← map_smul]; simp
    have e' : A (0, -s • Complex.I) = -s • A (0, Complex.I) := by rw [← map_smul]; simp
    have hl : ∀ (c : ℝ) (v : E3), sphereVelocity q₀ (c • v) = c • sphereVelocity q₀ v :=
      fun c v => by rw [← fderiv_coe_toSphereThree, ← fderiv_coe_toSphereThree, map_smul]
    have key : (Matrix.of fun a b : Fin 4 => U b a).det =
        (-d) * (2 * Real.pi * r)⁻¹ * ρ ^ 3 * (8 / (sqLength q₀ + 1) ^ 3) *
          (s * tripleProduct (A (1, 0)) (A (0, 1)) (A (0, Complex.I))) := by
      rw [mul_assoc _ (8 / _) _, ← mul_left_comm s, ← det_sphereVelocity]
      simp only [U, e, e', hl]
      simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
      ring
    rw [key]
    have hpi := Real.pi_pos
    have hq : 0 < sqLength q₀ + 1 := by unfold sqLength; positivity
    exact mul_pos (by have := neg_pos.2 hd0; positivity)
      (h.tubeSign_mul_tripleProduct_pos i)
  simpa only [hvel] using hdet

include h in
/-- A fundamental cycle has degree one at the centre of a box when the ball preserves orientation
in the sense of local degree. -/
theorem isNullAway_handleBox [T2Space W] {c : singularChains W 4}
    (hc : IsFundamentalCycle o c) (i : {i // i ∉ S})
    (hψ : ∀ x ∈ F.toLink.dottedBall S Δ,
      IsTopologicallyOrientationPreservingAt (standardOrientation 4) o ψ x) :
    IsNullAway {h.handleBox h.tubeSign i (cubeCenter 4)}
      (c - pushChain (h.handleBox h.tubeSign i) 4 (cubeChain 4)) := by
  set s := h.tubeSign i
  have hs : s ≠ 0 := left_ne_zero_of_mul (h.tubeSign_mul_tripleProduct_pos i).ne'
  let Φ : E4 ≃L[ℝ] (Fin 4 → ℝ) := PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℝ
  let T : C(Fin 4 → ℝ, E4) := ⟨Φ.symm, Φ.symm.continuous⟩
  obtain ⟨v, t₀, ht₀, hvt, hdet, hnull⟩ := exists_isNullAway_cubeChain_four_sub T fun x i => rfl
  set p := T (cubeCenter 4)
  have hE : finrank ℝ E4 = 3 + 1 := finrank_euclideanSpace_fin
  set o₀ : ManifoldOrientation (𝓡 4) E4 := standardOrientation 4
  have hp : ∀ k, p k = 1 / 2 := fun k => rfl
  have hF : HasFDerivAt (fun x : E4 => Link.boxMap s (Φ x)) (boxLinear s) p := by
    let Lξ : E4 →L[ℝ] ℂ := (EuclideanSpace.proj 2 : E4 →L[ℝ] ℝ).smulRight (1 : ℂ) +
      (EuclideanSpace.proj 3 : E4 →L[ℝ] ℝ).smulRight Complex.I
    let Lη : E4 →L[ℝ] ℂ := (EuclideanSpace.proj 0 : E4 →L[ℝ] ℝ).smulRight (1 : ℂ) +
      (EuclideanSpace.proj 1 : E4 →L[ℝ] ℝ).smulRight (-s • Complex.I)
    have hξ : HasFDerivAt (fun x : E4 => offCocorePair (Φ x)) Lξ p := by
      rw [show (fun x : E4 => offCocorePair (Φ x)) = fun x => Lξ x - Lξ p from funext fun x => by
        apply Complex.ext <;> simp [centredPair, Lξ, Φ, hp]]
      exact Lξ.hasFDerivAt.sub_const _
    have hη : HasFDerivAt (fun x : E4 => (Link.boxMap s (Φ x)).2) Lη p := by
      rw [show (fun x : E4 => (Link.boxMap s (Φ x)).2) = fun x => Lη x - Lη p from
          funext fun x => by
        apply Complex.ext <;> simp [Link.boxMap, Lη, Φ, hp]
        ring]
      exact Lη.hasFDerivAt.sub_const _
    have h0 : offCocorePair (Φ p) = 0 := by
      apply Complex.ext <;> simp [centredPair, Φ, hp]
    have hsq : HasFDerivAt (fun x : E4 => (Link.boxMap s (Φ x)).1) Lξ p := by
      have h1 := ((h0.symm ▸ hasFDerivAt_squeeze_zero one_pos :
        HasFDerivAt (squeeze 1) _ (offCocorePair (Φ p))).comp p hξ)
      rw [one_smul, ContinuousLinearMap.id_comp] at h1
      refine h1.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
      show (Link.boxMap s (Φ x)).1 = squeeze 1 (offCocorePair (Φ x))
      rw [Link.boxMap_fst, squeeze_eq one_pos, one_mul]
    refine (hsq.prodMk hη).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun u => Prod.ext ?_ ?_ <;> apply Complex.ext <;>
      simp [boxLinear_apply, Lξ, Lη]
    ring
  -- the handle as a map of four-space centred at `p`
  let L : E4 ≃L[ℝ] ℂ × ℂ := (LinearEquiv.ofBijective (boxLinear s).toLinearMap
    (bijective_boxLinear hs)).toContinuousLinearEquiv
  have hL : ∀ x, L x = boxLinear s x := fun _ => rfl
  let f : C(E4, W) := ⟨fun x => σ i (L (x - p)),
    (h.isOpenEmbedding_handle i).continuous.comp (L.continuous.comp (continuous_id.sub
      continuous_const))⟩
  have hf : Topology.IsOpenEmbedding f := (h.isOpenEmbedding_handle i).comp
    (L.toHomeomorph.isOpenEmbedding.comp (Homeomorph.subRight p).isOpenEmbedding)
  let G : C(E4, E4) := ⟨fun x => p + L.symm (Link.boxMap s (Φ x)),
    continuous_const.add (L.symm.continuous.comp ((Link.boxMap s).continuous.comp Φ.continuous))⟩
  have hGinj : Injective G := fun x y e => Φ.injective ((Link.isOpenEmbedding_boxMap hs).injective
    (L.symm.injective (add_left_cancel e)))
  have hfG : (f.comp G).comp T = h.handleBox h.tubeSign i := ContinuousMap.ext fun x => by
    show σ i (L (p + L.symm (Link.boxMap s (Φ (Φ.symm x))) - p)) = _
    rw [add_sub_cancel_left, L.apply_symm_apply, Φ.apply_symm_apply]
    rfl
  have hGp : G p = p := by
    have h0 : Link.boxMap s (Φ p) = 0 := by
      refine Prod.ext ?_ ?_
      · exact Link.boxMap_fst_eq_zero_iff.2 (by
          apply Complex.ext <;> simp [offCocorePair, centredPair, Φ, hp])
      · apply Complex.ext <;> simp [Link.boxMap, Φ, hp]
    show p + L.symm _ = p
    rw [h0, map_zero, add_zero]
  have hGd : HasFDerivAt G (ContinuousLinearMap.id ℝ E4) p := by
    refine ((L.symm.hasFDerivAt.comp p hF).const_add p).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun u => L.symm_apply_apply u
  -- the point of the collar
  set x₀ : E4 := p + EuclideanSpace.single 2 2
  have hx₀ : L (x₀ - p) = (((2 : ℝ) : ℂ), (0 : ℂ)) := by
    rw [show x₀ - p = EuclideanSpace.single 2 2 from add_sub_cancel_left _ _, hL, boxLinear_apply]
    simp [Prod.ext_iff, Complex.ext_iff]
  set U : Set E4 := {x | 1 < ‖(L (x - p)).1‖}
  have hU : IsOpen U := isOpen_lt continuous_const
    ((L.continuous.comp (continuous_id.sub continuous_const)).fst.norm)
  have hx₀U : x₀ ∈ U := by
    show 1 < ‖(L (x₀ - p)).1‖
    rw [hx₀]; simp
  let k : E4 → E4 := fun x => collarMap (τ i) (L (x - p))
  have hfk : ∀ x ∈ U, f x = ψ (k x) := fun x hx => h.handle_eq_ball_collarMap i hx
  have hki : InjOn k U := fun x hx y hy e => hf.injective (by rw [hfk x hx, hfk y hy, e])
  have hkd : HasFDerivAt k
      ((fderiv ℝ (collarMap (τ i)) (((2 : ℝ) : ℂ), (0 : ℂ))).comp (L : E4 →L[ℝ] ℂ × ℂ)) x₀ := by
    refine HasFDerivAt.comp (g := collarMap (τ i)) (f := fun x => L (x - p)) x₀ ?_
      ((L.hasFDerivAt.comp x₀ ((hasFDerivAt_id x₀).sub_const p)).congr_fderiv
        (ContinuousLinearMap.ext fun _ => rfl))
    rw [hx₀]
    exact (h.differentiableAt_collarMap i one_lt_two).hasFDerivAt
  have hkpos : PreservesOrientation (differential (𝓡 4) (𝓡 4) k x₀).toLinearMap
      (o₀.orient x₀) (o₀.orient (k x₀)) := by
    refine (preservesOrientation_self_iff_det_pos _ (euclideanOrientation 4)).2 ?_
    rw [differential, mfderiv_eq_fderiv, hkd.fderiv,
      ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis]
    refine (h.det_fderiv_collarMap_boxFrame_pos i one_lt_two).trans_eq
      (congrArg Matrix.det (Matrix.ext fun a b => ?_))
    have hLb : L (EuclideanSpace.single b 1) = boxFrame s b := by
      rw [hL, boxLinear_apply]
      fin_cases b <;> simp [boxFrame, Prod.ext_iff, Complex.ext_iff]
    simp [LinearMap.toMatrix_apply, hLb, s]
  have hk : IsTopologicallyOrientationPreservingAt o₀ o₀ k x₀ :=
    isTopologicallyOrientationPreservingAt_of_preservesOrientation hU hx₀U
      (h.continuousOn_collarMap_comp i L p) hki hkd.differentiableAt.mdifferentiableAt hkpos
  have hψc : ContinuousOn ψ (F.toLink.dottedBall S Δ) :=
    continuousOn_iff_continuous_domRestrict.2 h.isOpenEmbedding_ball.continuous
  have hkm : k x₀ ∈ F.toLink.dottedBall S Δ := h.collarMap_mem_dottedBall i hx₀U
  have hfx₀ : IsTopologicallyOrientationPreservingAt o₀ o f x₀ :=
    ((isTopologicallyOrientationPreservingAt_comp_iff hU hx₀U
      (h.continuousOn_collarMap_comp i L p) hki (Link.isOpen_dottedBall h.discs) hkm hψc
      h.ball_injective hk).2 (hψ _ hkm)).congr
        (Filter.eventuallyEq_of_mem (hU.mem_nhds hx₀U) fun x hx => (hfk x hx).symm)
  have hfo : IsTopologicallyOrientationPreserving o₀ o f :=
    isTopologicallyOrientationPreserving_of_at f.continuous hf.injective hfx₀
  -- the simplex and the box at the centre
  have hσ : HasLocalOrientationClass o₀ p (straightSimplex v).toChain := by
    refine hasLocalOrientationClass_chartSimplex (x := p) (v := v) hE (mem_extChartAt_source p)
      BoundarylessManifold.isInteriorPoint ?_ (by simp [chartAt_self_eq])
      (fun t => by simp [chartAt_self_eq]) ?_ ht₀ (by simpa [chartAt_self_eq] using hvt)
    · rw [show tangentCoordChange (𝓡 4) p p p = ContinuousLinearMap.id ℝ E4 from
        ContinuousLinearMap.ext fun e => tangentCoordChange_self (mem_extChartAt_source p)]
      exact preservesOrientation_id _
    · show IsPositiveFrame (euclideanOrientation 4) _
      rw [isPositiveFrame_euclidean_det]
      exact hdet
  have h₁ : IsNullAway {f p} (c - pushChain f 4 (straightSimplex v).toChain) :=
    (hc.hasLocalOrientationClass _).isNullAway_sub BoundarylessManifold.isInteriorPoint
      (hσ.pushChain_of_injective hf.injective hfo)
  have hG : HasLocalOrientationClass o₀ p (pushChain G 4 (straightSimplex v).toChain) := by
    have := hσ.pushChain (o' := o₀) (f := G) hE BoundarylessManifold.isInteriorPoint
      BoundarylessManifold.isInteriorPoint hGd.hasMFDerivAt.mdifferentiableAt (by
        rw [differential, hGd.hasMFDerivAt.mfderiv]
        exact preservesOrientation_id _) fun y hy => hGinj hy
    rwa [hGp] at this
  have hmaps : MapsTo f ({p} : Set E4)ᶜ ({f p} : Set W)ᶜ := fun x hx e => hx (hf.injective e)
  have hmapsG : MapsTo G ({p} : Set E4)ᶜ ({p} : Set E4)ᶜ := fun x hx e =>
    hx (hGinj ((show G x = p from e).trans hGp.symm))
  have h₂ := (hσ.isNullAway_sub BoundarylessManifold.isInteriorPoint hG).pushChain f
    hmaps
  have h₃ := (hnull.pushChain G hmapsG).pushChain f hmaps
  rw [map_sub, ← pushChain_comp f G] at h₂
  rw [map_sub, map_sub, ← pushChain_comp f G, ← pushChain_comp f G, ← pushChain_comp,
    show ((f.comp G).comp T) = h.handleBox h.tubeSign i from hfG] at h₃
  have h₄ := (h₁.add h₂).sub h₃
  have hfp : f p = h.handleBox h.tubeSign i (cubeCenter 4) := by
    rw [← hfG]
    show f p = f (G p)
    rw [hGp]
  rw [hfp] at h₄
  convert h₄ using 1
  abel

end SpatialFramedLink.IsOpenHandlebodyEmbedding

end Canon

end
