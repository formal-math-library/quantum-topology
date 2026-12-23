/-
Charts of the three-torus as wide as one likes.
-/
import Canon.InstantonFloer.Admissible.Models.KnotTorus
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.InverseFunction

/-!
# All positive parametrisations of the three-torus

The injective smooth maps from open sets of space to the three-torus with positive determinant in
the three angles are the charts of a bifold without singular points, with the flat metric and a
constant unit field.  So positive charts may be as wide as an injective map can be.

## Main definitions and results

* `Disproofs.WideTorus.rates`: the rates at which the angles turn along a map to the torus.
* `Disproofs.WideTorus.Piece`: the injective positive maps from open sets of space.
* `Disproofs.WideTorus.atlas`, `metric`, `field`: the bifold with these charts.
* `Disproofs.WideTorus.frameSign_chart`: its charts are positive for the orientation of the
  three-torus as a closure, for one of the two factors.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter Module
open InstantonWeb InstantonWeb.FlatModel InstantonFloer.Admissible
open InstantonFloer.Admissible.KnotTorusModel

noncomputable section

namespace Disproofs.WideTorus

/-- The rates at which the three angles turn along a map `φ` to the torus, for the orientation
factor `s` of the first. -/
def rates (s : ℝ) (φ : Coord 3 → Torus) (x : Coord 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun k μ => factor s k * ((starRingEnd ℂ) (phase (φ x) k) *
    fderiv ℝ (fun q => phase (φ q) k) x (EuclideanSpace.single μ 1)).im

/-- The angles are of absolute value one. -/
theorem conj_phase_mul (y : Torus) (k : Fin 3) : (starRingEnd ℂ) (phase y k) * phase y k = 1 := by
  have h : ∀ z : Circle, (starRingEnd ℂ) (z : ℂ) * z = 1 := fun z => by
    rw [mul_comm, Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
  fin_cases k <;> exact h _

theorem factor_mul_self {s : ℝ} (hs : |s| = 1) (k : Fin 3) : factor s k * factor s k = 1 := by
  have : s * s = 1 := by rw [← abs_mul_abs_self, hs, one_mul]
  fin_cases k <;> simp [factor, this]

/-- The rates along a vector. -/
theorem rates_mulVec (s : ℝ) (φ : Coord 3 → Torus) (x v : Coord 3) (k : Fin 3) :
    (rates s φ x *ᵥ v) k = factor s k * ((starRingEnd ℂ) (phase (φ x) k) *
      fderiv ℝ (fun q => phase (φ q) k) x v).im := by
  conv_rhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v]
  simp only [Matrix.mulVec, dotProduct, rates, Matrix.of_apply, map_sum, map_smul, Finset.mul_sum,
    Complex.im_sum, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [mul_smul_comm, Complex.smul_im, smul_eq_mul]
  ring

/-- Along the covering the angles turn at the rate one. -/
theorem rates_cover {s : ℝ} (hs : |s| = 1) (u : Coord 3) : rates s (cover s) u = 1 := by
  ext k μ
  have h := conj_phase_mul (cover s u) k
  rw [phase_cover] at h
  simp only [rates, Matrix.of_apply, fderiv_phase]
  rw [phase_cover, ← mul_assoc, h, one_mul, Complex.im_ofReal_mul, Complex.I_im, mul_one,
    ← mul_assoc, factor_mul_self hs, one_mul]
  simp [Matrix.one_apply]

/-- The angles of a map that is smooth at a point are smooth there. -/
theorem differentiableAt_phase {φ : Coord 3 → Torus} {x : Coord 3}
    (h : ContMDiffAt (𝓡 3) (𝓡 3) ∞ φ x) (k : Fin 3) :
    DifferentiableAt ℝ (fun q => phase (φ q) k) x :=
  (((contMDiff_phase k).contMDiffAt.comp x h).contDiffAt).differentiableAt (by simp)

/-- The chain rule for the rates. -/
theorem rates_comp {s : ℝ} {φ φ' : Coord 3 → Torus} {ψ : Coord 3 → Coord 3} {r : Coord 3}
    (hφ : ContMDiffAt (𝓡 3) (𝓡 3) ∞ φ' (ψ r)) (hψ : DifferentiableAt ℝ ψ r)
    (he : φ' ∘ ψ =ᶠ[𝓝 r] φ) : rates s φ' (ψ r) * jacobian ψ r = rates s φ r := by
  ext k μ
  have h1 : (rates s φ' (ψ r) * jacobian ψ r) k μ =
      (rates s φ' (ψ r) *ᵥ (fderiv ℝ ψ r (EuclideanSpace.single μ 1) : Coord 3)) k := rfl
  have h2 : fderiv ℝ (fun q => phase (φ q) k) r =
      (fderiv ℝ (fun q => phase (φ' q) k) (ψ r)).comp (fderiv ℝ ψ r) := by
    rw [← fderiv_comp r (differentiableAt_phase hφ k) hψ]
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [he] with q hq
    exact (congrArg (fun y => phase y k) hq).symm
  rw [h1, rates_mulVec, rates, Matrix.of_apply, h2, ← he.self_of_nhds]
  rfl

/-- An injective smooth map from an open set of space to the torus whose angles turn with positive
determinant. -/
structure Piece (s : ℝ) where
  /-- The open set. -/
  domain : Set (Coord 3)
  /-- The map. -/
  map : Coord 3 → Torus
  /-- The set is open. -/
  isOpen_domain : IsOpen domain
  /-- The map is injective. -/
  injOn : InjOn map domain
  /-- It is smooth. -/
  contMDiffOn : ContMDiffOn (𝓡 3) (𝓡 3) ∞ map domain
  /-- The determinant is positive. -/
  det_pos : ∀ x ∈ domain, 0 < (rates s map x).det

namespace Piece

variable {s : ℝ} (c : Piece s) {x : Coord 3}

theorem contMDiffAt (hx : x ∈ c.domain) : ContMDiffAt (𝓡 3) (𝓡 3) ∞ c.map x :=
  c.contMDiffOn.contMDiffAt (c.isOpen_domain.mem_nhds hx)

/-- A piece is a local diffeomorphism. -/
theorem bijective_mfderiv (hx : x ∈ c.domain) :
    Function.Bijective (mfderiv (𝓡 3) (𝓡 3) c.map x) := by
  let D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (mfderiv (𝓡 3) (𝓡 3) c.map x).toLinearMap
  have hi : Function.Injective D := by
    refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun v hv => ?_)
    have h0 : rates s c.map x *ᵥ v = 0 := by
      funext k
      have hc := mfderiv_comp x ((contMDiff_phase k _).mdifferentiableAt (by simp))
        ((c.contMDiffAt hx).mdifferentiableAt (by simp))
      have he : fderiv ℝ (fun q => phase (c.map q) k) x v = 0 := by
        rw [← mfderiv_eq_fderiv]
        refine (DFunLike.congr_fun hc v).trans ?_
        exact (congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (fun y => phase y k) (c.map x)) hv).trans
          (map_zero _)
      rw [rates_mulVec, he, mul_zero, Complex.zero_im, mul_zero]
      rfl
    have h1 := Matrix.eq_zero_of_mulVec_eq_zero (c.det_pos x hx).ne' h0
    ext k
    exact congrFun h1 k
  exact ⟨hi, (LinearMap.injective_iff_surjective (f := D)).1 hi⟩

/-- A piece carries open sets to open sets. -/
theorem isOpen_image {U : Set (Coord 3)} (hU : IsOpen U) (hs : U ⊆ c.domain) :
    IsOpen (c.map '' U) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [← Manifold.map_nhds_eq_of_bijective_mfderiv ((c.contMDiffAt (hs hx)).of_le (by simp))
    (c.bijective_mfderiv (hs hx))]
  exact image_mem_map (hU.mem_nhds hx)

/-- Two pieces differ near two points over one point by a smooth map. -/
theorem exists_change (c' : Piece s) {y : Coord 3} (hx : x ∈ c.domain) (hy : y ∈ c'.domain)
    (h : c.map x = c'.map y) :
    ∃ (U : Set (Coord 3)) (ψ : Coord 3 → Coord 3), IsOpen U ∧ x ∈ U ∧ U ⊆ c.domain ∧ ψ x = y ∧
      MapsTo ψ U c'.domain ∧ ContDiffOn ℝ ∞ ψ U ∧ ∀ r ∈ U, c'.map (ψ r) = c.map r := by
  obtain ⟨Φ, hΦy, hΦ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    (BoundarylessManifold.isInteriorPoint) (f := c'.map) (x := y)
    (by filter_upwards [c'.isOpen_domain.mem_nhds hy] with z hz using c'.contMDiffAt hz)
    (c'.bijective_mfderiv hy)
  have hs : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ.symm Φ.target := Φ.contMDiffOn_invFun
  have hV : IsOpen (Φ.target ∩ Φ.symm ⁻¹' c'.domain) :=
    hs.continuousOn.isOpen_inter_preimage Φ.open_target c'.isOpen_domain
  have hxy : Φ.symm (c.map x) = y := by
    rw [h, hΦ hΦy]
    exact Φ.left_inv hΦy
  have hxt : c.map x ∈ Φ.target := by
    rw [h, hΦ hΦy]
    exact Φ.map_source hΦy
  refine ⟨c.domain ∩ c.map ⁻¹' (Φ.target ∩ Φ.symm ⁻¹' c'.domain), Φ.symm ∘ c.map,
    c.contMDiffOn.continuousOn.isOpen_inter_preimage c.isOpen_domain hV, ⟨hx, hxt, ?_⟩,
    inter_subset_left, hxy, fun r hr => hr.2.2, ?_, fun r hr => ?_⟩
  · rw [mem_preimage, hxy]
    exact hy
  · exact contMDiffOn_iff_contDiffOn.1
      (hs.comp (c.contMDiffOn.mono inter_subset_left) fun r hr => hr.2.1)
  · exact (hΦ (Φ.map_target hr.2.1)).trans (Φ.right_inv hr.2.1)

end Piece

/-- The ball of radius one half about a point, under the covering. -/
def ballPiece {s : ℝ} (hs : |s| = 1) (u : Coord 3) : Piece s where
  domain := Metric.ball u (1 / 2)
  map := cover s
  isOpen_domain := Metric.isOpen_ball
  injOn := injOn_cover hs u
  contMDiffOn := (contMDiff_cover s).contMDiffOn
  det_pos _ _ := by
    rw [rates_cover hs, Matrix.det_one]
    exact one_pos

/-- The bifold of all pieces. -/
def atlas {s : ℝ} (hs : |s| = 1) : BifoldAtlas 3 (𝓡 3) Torus (∅ : Set Torus) where
  Index := Piece s
  axes _ := ∅
  card_axes _ := by simp
  domain := Piece.domain
  isOpen_domain := Piece.isOpen_domain
  stable_domain _ _ hg _ hx := by simpa [mem_signGroup_empty.1 hg] using hx
  chart := Piece.map
  continuousOn_chart c := c.contMDiffOn.continuousOn
  isOpen_image c _ hU hs := c.isOpen_image hU hs
  chart_eq_iff c x hx y hy := by
    constructor
    · exact fun h => ⟨1, one_mem_signGroup _, by simpa using (c.injOn hx hy h).symm⟩
    · rintro ⟨g, hg, rfl⟩
      simp [mem_signGroup_empty.1 hg]
  chart_mem_iff _ x _ := by simp [isFree_empty]
  exists_chart p := by
    obtain ⟨u, x, hx, h⟩ := (KnotTorusModel.atlas hs).exists_chart p
    exact ⟨ballPiece hs u, x, hx, h⟩
  contMDiffAt_chart c _ hx _ := c.contMDiffAt hx
  bijective_mfderiv c _ hx _ := c.bijective_mfderiv hx
  exists_lift c c' _ hx _ hy h := c.exists_change c' hx hy h

variable {s : ℝ} (hs : |s| = 1)

/-- The changes of charts carry the rates into each other. -/
theorem rates_lift {i j : (atlas hs).Index} {U : Set (Coord 3)} {ψ : Coord 3 → Coord 3}
    (hl : (atlas hs).IsLift i j U ψ) {r : Coord 3} (hr : r ∈ U) :
    rates s (Piece.map j) (ψ r) * jacobian ψ r = rates s (Piece.map i) r := by
  obtain ⟨hU, -, hj, hψ, hc⟩ := hl
  refine rates_comp (Piece.contMDiffAt j (hj hr))
    ((hψ.contDiffAt (hU.mem_nhds hr)).differentiableAt (by simp)) ?_
  filter_upwards [hU.mem_nhds hr] with q hq
  exact hc q hq

theorem isOriented_atlas : (atlas hs).IsOriented := by
  intro i j U ψ hl r hr
  have h := congrArg Matrix.det (rates_lift hs hl hr)
  rw [Matrix.det_mul] at h
  have hj := Piece.det_pos j (ψ r) (hl.2.2.1 hr)
  exact pos_of_mul_pos_right (h.symm ▸ Piece.det_pos i r (hl.2.1 hr)) hj.le

/-- The rates are smooth. -/
theorem contDiffOn_rates (c : Piece s) (k μ : Fin 3) :
    ContDiffOn ℝ ∞ (fun x => rates s c.map x k μ) c.domain := by
  have h : ContDiffOn ℝ ∞ (fun q => phase (c.map q) k) c.domain :=
    contMDiffOn_iff_contDiffOn.1 ((contMDiff_phase k).comp_contMDiffOn c.contMDiffOn)
  have hd : ContDiffOn ℝ ∞ (fun x => fderiv ℝ (fun q => phase (c.map q) k) x
      (EuclideanSpace.single μ 1)) c.domain :=
    (h.fderiv_of_isOpen c.isOpen_domain (by simp)).clm_apply contDiffOn_const
  exact contDiffOn_const.mul (Complex.imCLM.contDiff.comp_contDiffOn
    ((Complex.conjCLE.contDiff.comp_contDiffOn h).mul hd))

/-- The inverse of a smooth family of invertible matrices is smooth. -/
theorem contDiffOn_inv {A : Coord 3 → Matrix (Fin 3) (Fin 3) ℝ} {S : Set (Coord 3)}
    (h : ∀ μ a, ContDiffOn ℝ ∞ (fun x => A x μ a) S) (h0 : ∀ x ∈ S, (A x).det ≠ 0) (μ ν : Fin 3) :
    ContDiffOn ℝ ∞ (fun x => (A x)⁻¹ μ ν) S := by
  have hdet : ∀ B : Coord 3 → Matrix (Fin 3) (Fin 3) ℝ,
      (∀ μ a, ContDiffOn ℝ ∞ (fun x => B x μ a) S) → ContDiffOn ℝ ∞ (fun x => (B x).det) S := by
    intro B hB
    simp only [Matrix.det_fin_three]
    fun_prop
  refine ((hdet A h).inv h0).mul (g := fun x => (A x).adjugate μ ν) ?_ |>.congr fun x _ => ?_
  · simp only [Matrix.adjugate_apply]
    refine hdet _ fun a b => ?_
    by_cases ha : a = ν
    · simpa [Matrix.updateRow_apply, ha] using contDiffOn_const
    · simpa [Matrix.updateRow_apply, ha] using h a b
  · simp [Matrix.inv_def]

/-- The flat metric. -/
def metric : BifoldMetric (atlas hs) where
  gram c x := (rates s (Piece.map c) x)ᵀ * rates s (Piece.map c) x
  contDiffOn_gram c μ ν := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact ContDiffOn.sum fun k _ => (contDiffOn_rates c k μ).mul (contDiffOn_rates c k ν)
  posDef_gram c x hx := by
    have h := Matrix.PosDef.conjTranspose_mul_self (rates s (Piece.map c) x)
      (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2
        (Piece.det_pos c x hx).ne'.isUnit))
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  gram_lift i j U ψ hl r hr := by
    rw [← rates_lift hs hl hr, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]

/-- A linear map of space in terms of its matrix. -/
theorem fderiv_toLp (ψ : Coord 3 → Coord 3) (r : Coord 3) (v : Fin 3 → ℝ) :
    fderiv ℝ ψ r (WithLp.toLp 2 v) = WithLp.toLp 2 (jacobian ψ r *ᵥ v) := by
  ext ν
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (WithLp.toLp 2 v)]
  simp [Matrix.mulVec, dotProduct, jacobian, mul_comm]

/-- The unit field along the first angle. -/
def field : UnitField (metric hs) where
  toFun c x := WithLp.toLp 2 ((rates s (Piece.map c) x)⁻¹ *ᵥ ![1, 0, 0])
  contDiffOn_toFun c := by
    refine (contDiffOn_piLp 2).2 fun μ => ?_
    simp only [Matrix.mulVec, dotProduct]
    exact ContDiffOn.sum fun k _ => (contDiffOn_inv (contDiffOn_rates c)
      (fun x hx => (Piece.det_pos c x hx).ne') μ k).mul contDiffOn_const
  unit c x hx := by
    have hd : IsUnit (rates s (Piece.map c) x).det := (Piece.det_pos c x hx).ne'.isUnit
    set A := rates s (Piece.map c) x
    have h : A *ᵥ (A⁻¹ *ᵥ ![1, 0, 0]) = ![1, 0, 0] := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hd, Matrix.one_mulVec]
    have e : (A⁻¹ *ᵥ ![1, 0, 0]) ⬝ᵥ ((Aᵀ * A) *ᵥ (A⁻¹ *ᵥ ![1, 0, 0])) = 1 := by
      rw [← Matrix.mulVec_mulVec, h, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, h]
      simp
    refine Eq.trans ?_ e
    generalize A⁻¹ *ᵥ ![1, 0, 0] = v
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    show (Aᵀ * A) μ ν * v μ * v ν = _
    ring
  fderiv_lift i j U ψ hl r hr := by
    have hi : IsUnit (rates s (Piece.map i) r).det := (Piece.det_pos i r (hl.2.1 hr)).ne'.isUnit
    have hj : IsUnit (rates s (Piece.map j) (ψ r)).det :=
      (Piece.det_pos j (ψ r) (hl.2.2.1 hr)).ne'.isUnit
    have h : jacobian ψ r * (rates s (Piece.map i) r)⁻¹ = (rates s (Piece.map j) (ψ r))⁻¹ := by
      rw [← Matrix.nonsing_inv_mul_cancel_left _ (jacobian ψ r) hj, rates_lift hs hl hr,
        Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hi, Matrix.mul_one]
    rw [fderiv_toLp, Matrix.mulVec_mulVec, h]

/-- The determinant of the differential of a map of space. -/
theorem det_fderiv (ψ : Coord 3 → Coord 3) (x : Coord 3) :
    LinearMap.det (fderiv ℝ ψ x : Coord 3 →ₗ[ℝ] Coord 3) = (jacobian ψ x).det := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
  congr 1

/-- The charts are positive when the covering is. -/
theorem frameSign_chart (h : IsPositiveAtlas torusOrientation (KnotTorusModel.atlas hs))
    (c : (atlas hs).Index) {x : Coord 3} (hx : x ∈ (atlas hs).domain c) :
    Manifold.frameSign (torusOrientation.toFun ((atlas hs).chart c x))
      (fun k => mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) ((atlas hs).chart c) x
        (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ))) = 1 := by
  obtain ⟨u, y, hy, hyx⟩ := (KnotTorusModel.atlas hs).exists_chart (Piece.map c x)
  obtain ⟨U, ψ, hU, hxU, hUs, hψx, hmap, hψ, hcov⟩ :=
    Piece.exists_change c (ballPiece hs u) hx hy hyx.symm
  have hs0 : s ≠ 0 := fun e => by simp [e] at hs
  have hd : DifferentiableAt ℝ ψ x := (hψ.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)
  let C : Coord 3 ≃ₗ[ℝ] Coord 3 := LinearEquiv.ofBijective
    (mfderiv (𝓡 3) (𝓡 3) (cover s) y).toLinearMap (bijective_mfderiv_cover hs0 y)
  have hc : ∀ v, mfderiv (𝓡 3) (𝓡 3) (Piece.map c) x v = C (fderiv ℝ ψ x v) := by
    intro v
    have he : Piece.map c =ᶠ[𝓝 x] cover s ∘ ψ := by
      filter_upwards [hU.mem_nhds hxU] with q hq
      exact (hcov q hq).symm
    rw [he.mfderiv_eq, mfderiv_comp x ((contMDiff_cover s _).mdifferentiableAt (by simp))
      hd.mdifferentiableAt, mfderiv_eq_fderiv, hψx]
    rfl
  let F : Coord 3 →ₗ[ℝ] Coord 3 := fderiv ℝ ψ x
  let T : Coord 3 →ₗ[ℝ] Coord 3 :=
    (C : Coord 3 →ₗ[ℝ] Coord 3) ∘ₗ F ∘ₗ (C.symm : Coord 3 →ₗ[ℝ] Coord 3)
  have hdet : 0 < LinearMap.det T := by
    have hr := congrArg Matrix.det (rates_comp (s := s) (φ := Piece.map c) (φ' := cover s)
      (contMDiff_cover s _) hd (by filter_upwards [hU.mem_nhds hxU] with q hq using hcov q hq))
    rw [rates_cover hs, one_mul] at hr
    rw [LinearMap.det_conj, det_fderiv, hr]
    exact Piece.det_pos c x hx
  let o : _root_.Orientation ℝ (Coord 3) (Fin (finrank ℝ (Coord 3))) :=
    torusOrientation.toFun (cover s y)
  have hb := Manifold.frameSign_comp_basis o (stdFrame.map C) T hdet.ne'
  have h1 : Manifold.frameSign o (stdFrame.map C) = 1 := by
    refine Eq.trans (congrArg (Manifold.frameSign o) (funext fun k => ?_)) ((h u).2 y hy)
    exact congrArg C (stdFrame_apply k)
  rw [h1, sign_pos hdet] at hb
  have h2 : ∀ (p : Torus) (_ : p = cover s y) (v : Fin (finrank ℝ (Coord 3)) → Coord 3),
      v = ⇑T ∘ ⇑(stdFrame.map C) →
        Manifold.frameSign (V := Coord 3) (torusOrientation.toFun p) v = 1 := by
    rintro _ rfl _ rfl
    exact hb.trans (by simp)
  refine h2 _ hyx.symm _ (funext fun k => (hc _).trans ?_)
  show _ = C (F (C.symm (C (stdFrame k))))
  rw [C.symm_apply_apply, stdFrame_apply]
  rfl

end Disproofs.WideTorus

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
