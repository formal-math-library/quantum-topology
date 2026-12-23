/-
The torus coordinates of the surface of a tube with tunnels for the surgery triangle.
-/
import Canon.Lemmas.FloerAnalysis.Diag.Assembly
import Canon.Lemmas.FloerAnalysis.HS.CircleBand
import Canon.Lemmas.FloerAnalysis.SURG.SurfaceLift
import Canon.Lemmas.FloerAnalysis.SURG.TriangleComplements
import Canon.Lemmas.FloerAnalysis.SURG.TriangleFrame
import Canon.Lemmas.FloerAnalysis.ISO.BandCoordinates
import Canon.Lemmas.FloerAnalysis.SURG.UpperComplement
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.SurfaceCollar
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold3.CrossingSign

/-!
# Positive coordinates of the torus

On the surface of a tube with tunnels, oriented as the boundary of the exterior, the angle about
the knot and the height against the direction of the knot are positive coordinates.  With both
measured in periods they are the coordinates `(u, v)` of the surgery triangle, on a cross about
the parallel `u = 0` and the meridian `v = 0` without feet.

## Main definitions and results

* `FloerAnalysis.Surgery.torusPlane`: the coordinates in the three-manifold.
* `FloerAnalysis.Surgery.exists_cross_avoids_feet`: a cross without feet.
* `FloerAnalysis.Surgery.exists_torusChart`: the coordinates on the Riemann surface.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Module Manifold3 Manifold3.TunnelFilling FloerAnalysis.Diag

noncomputable section

namespace FloerAnalysis.Surgery

/-- The coordinates of the tube of the point `(u, v)` of the torus. -/
def torusCoord (a₀ θ₀ : ℝ) (x : ℝ × ℝ) : ℝ × ℂ :=
  (a₀ - 2 * π * x.2, (Circle.exp (θ₀ + 2 * π * x.1) : ℂ))

/-- The coordinates of the torus are smooth. -/
theorem contDiff_torusCoord (a₀ θ₀ : ℝ) : ContDiff ℝ ∞ (torusCoord a₀ θ₀) := by
  refine (contDiff_const.sub (contDiff_const.mul contDiff_snd)).prodMk ?_
  simp only [Circle.coe_exp]
  exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
    (contDiff_const.add (contDiff_const.mul contDiff_fst))).mul contDiff_const)

/-- The derivative of the coordinates of the torus. -/
theorem fderiv_torusCoord_apply (a₀ θ₀ : ℝ) (x v : ℝ × ℝ) :
    fderiv ℝ (torusCoord a₀ θ₀) x v =
      (-(2 * π * v.2), (2 * π * v.1) • ((Circle.exp (θ₀ + 2 * π * x.1) : ℂ) * Complex.I)) := by
  have hA : HasFDerivAt (fun y : ℝ × ℝ => a₀ - 2 * π * y.2)
      (-((2 * π) • ContinuousLinearMap.snd ℝ ℝ ℝ)) x :=
    (hasFDerivAt_snd.const_mul (2 * π)).const_sub a₀
  have hS : HasFDerivAt (fun y : ℝ × ℝ => θ₀ + 2 * π * y.1)
      ((2 * π) • ContinuousLinearMap.fst ℝ ℝ ℝ) x :=
    (hasFDerivAt_fst.const_mul (2 * π)).const_add θ₀
  have hE : ∀ t : ℝ, HasDerivAt (fun u : ℝ => (Circle.exp u : ℂ))
      ((Circle.exp t : ℂ) * Complex.I) t := fun t => by
    simpa only [Circle.coe_exp, Complex.ofReal_one, one_mul, id_eq] using
      (((hasDerivAt_id t).ofReal_comp).mul_const Complex.I).cexp
  have h : HasFDerivAt (torusCoord a₀ θ₀) _ x :=
    hA.prodMk ((hE _).hasFDerivAt.comp x hS)
  rw [h.fderiv]
  simp [mul_comm, mul_assoc]
  ring

/-- The determinant of the images of two horizontal vectors and of the vertical one. -/
theorem det_collarFrame (L : ℂ × ℝ →L[ℝ] ℝ × ℂ) (u v : ℂ) :
    realComplexBasis.det ![L (u, 0), L (v, 0), L (0, 1)] = signedArea u v *
      realComplexBasis.det ![L (1, 0), L (Complex.I, 0), L (0, 1)] := by
  have key : ∀ z : ℂ, L (z, 0) = z.re • L (1, 0) + z.im • L (Complex.I, 0) := fun z => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    refine Prod.ext ?_ (by simp)
    simp [Complex.real_smul]
  rw [key u, key v]
  simp only [Basis.det_apply, Matrix.det_fin_three, Basis.toMatrix_apply, map_add, map_smul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Finsupp.add_apply,
    Finsupp.smul_apply, smul_eq_mul, signedArea]
  ring

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}

/-- The coordinates `(u, v)` of the boundary torus in the three-manifold. -/
def torusPlane (T : Knot.Tube K) (a₀ θ₀ : ℝ) (x : ℝ × ℝ) : Y :=
  T 0 (torusCoord a₀ θ₀ x)

/-- The coordinates of the boundary torus are smooth. -/
theorem contMDiff_torusPlane (T : Knot.Tube K) (a₀ θ₀ : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (torusPlane T a₀ θ₀) := by
  refine (T.contMDiff 0).comp ?_
  exact (contDiff_torusCoord a₀ θ₀).fst.contMDiff.prodMk
    (contDiff_torusCoord a₀ θ₀).snd.contMDiff

/-- The coordinates of the boundary torus identify exactly the translates by integers. -/
theorem torusPlane_eq_iff (T : Knot.Tube K) (a₀ θ₀ : ℝ) {x y : ℝ × ℝ} :
    torusPlane T a₀ θ₀ x = torusPlane T a₀ θ₀ y ↔
      (∃ m : ℤ, x.1 - y.1 = m) ∧ ∃ n : ℤ, x.2 - y.2 = n := by
  simp only [torusPlane, torusCoord, T.apply_eq_iff, true_and,
    (show ∀ a b : Circle, (a : ℂ) = b ↔ a = b from fun a b => Subtype.coe_injective.eq_iff),
    Circle.exp_eq_exp]
  constructor
  · rintro ⟨⟨m, hm⟩, k, hk⟩
    exact ⟨⟨m, mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)⟩, -k,
      mul_left_cancel₀ Real.two_pi_pos.ne' (by push_cast; linarith)⟩
  · rintro ⟨⟨m, hm⟩, n, hn⟩
    refine ⟨⟨m, by linear_combination (2 * π) * hm⟩, -n, ?_⟩
    push_cast
    linear_combination (-2 * π) * hn

/-- The coordinates of the boundary torus lie on the torus. -/
theorem torusPlane_mem_boundaryTorus (T : Knot.Tube K) (a₀ θ₀ : ℝ) (x : ℝ × ℝ) :
    torusPlane T a₀ θ₀ x ∈ T.boundaryTorus 0 :=
  T.apply_mem_boundaryTorus_iff.2 ⟨rfl, Circle.norm_coe _⟩

variable {t : ℕ} {φ : Fin t → E3 → Y} {T : Knot.Tube K}

/-- **A cross without feet** about a parallel and a meridian without feet. -/
theorem exists_cross_avoids_feet [T2Space Y] (hφ : IsTunnelCharts T.closedTube φ) {a₀ δ θ₀ : ℝ}
    (hδ : 0 < δ)
    (hfeet : ∀ a θ : ℝ, |a - a₀| ≤ 2 * δ →
      T 0 (a, (Circle.exp θ : ℂ)) ∉ ⋃ i, φ i '' closedFeet)
    (hlong : ∀ a : ℝ, T 0 (a, (Circle.exp θ₀ : ℂ)) ∉ ⋃ i, φ i '' closedFeet) :
    ∃ R, 0 < R ∧ R < 1 / 2 ∧ ∀ x : ℝ × ℝ,
      (∃ m : ℤ, |x.1 - m| ≤ R) ∨ (∃ m : ℤ, |x.2 - m| ≤ R) →
        torusPlane T a₀ θ₀ x ∉ ⋃ i, φ i '' closedFeet := by
  have hFc : IsClosed (⋃ i, φ i '' closedFeet) := isClosed_iUnion_of_finite fun i =>
    (isCompact_closedFeet.image (continuous_chart hφ i)).isClosed
  have hev : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ v ∈ Icc (0 : ℝ) 1,
      torusPlane T a₀ θ₀ (u, v) ∉ ⋃ i, φ i '' closedFeet := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun v _ => ?_
    refine ((contMDiff_torusPlane T a₀ θ₀).continuous.tendsto (0, v)).eventually
      (hFc.isOpen_compl.mem_nhds ?_)
    simpa [torusPlane, torusCoord] using hlong (a₀ - 2 * π * v)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min (ε / 2) (min (δ / π) (1 / 4)), by positivity, ?_, fun x hx => ?_⟩
  · linarith [min_le_right (ε / 2) (min (δ / π) (1 / 4)), min_le_right (δ / π) (1 / 4 : ℝ)]
  rcases hx with ⟨m, hm⟩ | ⟨m, hm⟩
  · rw [(torusPlane_eq_iff T a₀ θ₀ (y := (x.1 - m, Int.fract x.2))).2
      ⟨⟨m, by simp⟩, ⌊x.2⌋, Int.self_sub_fract x.2⟩]
    refine hball ?_ _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    rw [Real.dist_eq, sub_zero]
    linarith [min_le_left (ε / 2) (min (δ / π) (1 / 4))]
  · rw [(torusPlane_eq_iff T a₀ θ₀ (y := (x.1, x.2 - m))).2 ⟨⟨0, by simp⟩, m, by simp⟩]
    refine hfeet _ _ ?_
    have h1 : π * |x.2 - m| ≤ δ := by
      rw [← le_div_iff₀' Real.pi_pos]
      exact hm.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [show a₀ - 2 * π * (x.2 - m) - a₀ = -(2 * (π * (x.2 - m))) by ring, abs_neg, abs_mul,
      abs_mul, abs_two, abs_of_pos Real.pi_pos]
    linarith

variable [T2Space Y]

/-- Near a point of the boundary torus off the closed feet the tube with tunnels is the tube. -/
theorem eventually_tunnelBody_subset (hφ : IsTunnelCharts T.closedTube φ) {y : Y}
    (hy : y ∈ T.boundaryTorus 0) (hf : y ∉ ⋃ i, φ i '' closedFeet) :
    ∀ᶠ z in 𝓝 y, z ∈ tunnelBody T φ → z ∈ T.closedTube := by
  set A : Set E3 := tunnelModel ∩ {q | q 0 ^ 2 + q 1 ^ 2 ≤ 1 ∧ |q 2| ≤ 1} with hA
  have hAc : IsCompact A := by
    refine (isCompact_closedBall (0 : E3) 2).of_isClosed_subset
      (isClosed_tunnelModel.inter
        ((isClosed_le (f := fun y : E3 => y 0 ^ 2 + y 1 ^ 2) (by fun_prop) continuous_const).inter
          (isClosed_le (f := fun y : E3 => |y 2|) (by fun_prop) continuous_const))) fun q hq => ?_
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left two_pos.le,
      Fin.sum_univ_three]
    have h := (sq_le_one_iff_abs_le_one _).2 hq.2.2
    simp only [Real.norm_eq_abs, sq_abs]
    linarith [hq.2.1]
  have hyA : y ∉ ⋃ i, φ i '' A := fun h => by
    obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 h
    have hq1 : |q 2| = 1 := (Set.ext_iff.1 (preimage_boundaryTorus hφ i) q).1 hy
    exact hf (mem_iUnion.2 ⟨i, q, ⟨hq1, hq.2.1⟩, rfl⟩)
  filter_upwards [(isClosed_iUnion_of_finite fun i =>
    (hAc.image (continuous_chart hφ i)).isClosed).isOpen_compl.mem_nhds hyA] with z hz hb
  rw [tunnelBody_eq hφ] at hb
  refine hb.resolve_right fun h => hz ?_
  obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 h
  exact mem_iUnion.2
    ⟨i, q, ⟨hq.1, (sq_add_sq_lt_one_of_mem_tunnelPiece hq).le, le_of_lt hq.2⟩, rfl⟩

variable [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y} {X : Type}
  [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S}
  {Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X}

/-- In the coordinates of the tube the collar of the surface is positive. -/
theorem det_tubeCoord_pos (hT : T.PreservesOrientation oY) (h : SurfaceCollar oY T φ oX C)
    (hoS : ∀ x, oS.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    (hΦ : oS.Preserves oX Φ) {q : S × ℝ}
    {Ψ : S × ℝ → ℝ × ℂ} (hΨ : MDifferentiableAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ × ℂ) Ψ q)
    (heq : T 0 ∘ Ψ =ᶠ[𝓝 q] fun p => C (Φ p.1, p.2))
    {L : ℂ × ℝ →L[ℝ] ℝ × ℂ} (hL : mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ × ℂ) Ψ q = L) :
    0 < realComplexBasis.det ![L (1, 0), L (Complex.I, 0), L (0, 1)] := by
  have hD : (oS.prod lineOrientation).PreservesAt oY (fun p => C (Φ p.1, p.2)) q :=
    Manifold.Orientation.PreservesAt.comp (h.preserves _)
      ((hΦ q.1).prodMap (Manifold.Orientation.preservesAt_id _ q.2)
        (Φ.contMDiff.mdifferentiable (by simp) _) mdifferentiableAt_id)
      (h.isLocalDiffeomorph.mdifferentiable (by simp) _)
      ((Φ.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)).contMDiff.mdifferentiable (by simp) q)
  set b : Basis (Fin 3) ℝ (ℂ × ℝ) :=
    (Complex.basisOneI.prod (Basis.singleton (Fin 1) ℝ)).reindex finSumFinEquiv with hb
  have hn : finrank ℝ (ℂ × ℝ) = 3 := by simp
  have hbv : (fun i => L (b i)) = ![L (1, 0), L (Complex.I, 0), L (0, 1)] := by
    funext i
    have e0 : (finSumFinEquiv (m := 2) (n := 1)).symm 0 = Sum.inl 0 := rfl
    have e1 : (finSumFinEquiv (m := 2) (n := 1)).symm 1 = Sum.inl 1 := rfl
    have e2 : (finSumFinEquiv (m := 2) (n := 1)).symm 2 = Sum.inr 0 := rfl
    fin_cases i <;> simp [hb, e0, e1, e2]
  have hTd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) (Ψ q) :=
    (T.contMDiff_self 0).mdifferentiable (by simp) _
  have hcomp : mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (𝓡 3) (T 0 ∘ Ψ) q =
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) (Ψ q)).comp
        (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ × ℂ) Ψ q) := mfderiv_comp q hTd hΨ
  rw [← hbv]
  rcases lt_trichotomy 0 (realComplexBasis.det fun i => L (b i)) with hpos | hzero | hneg
  · exact hpos
  · exfalso
    obtain ⟨A, hA, -⟩ := hD.congr_of_eventuallyEq heq.symm
    have hA' : ∀ v, A v = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) (Ψ q) (L v) := fun v => by
      rw [hA v, hcomp, hL]
      rfl
    have hLi : Injective L := fun v w hvw =>
      A.injective ((hA' v).trans ((congrArg _ hvw).trans (hA' w).symm))
    have hli : LinearIndependent ℝ fun i => L (b i) :=
      b.linearIndependent.map' L.toLinearMap (LinearMap.ker_eq_bot.2 hLi)
    exact (realComplexBasis.is_basis_iff_det.1 ⟨hli, hli.span_eq_top_of_card_eq_finrank
      (by simp)⟩).ne_zero hzero.symm
  · exfalso
    have hneg' : (oS.prod lineOrientation).PreservesAt
        (-Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex) Ψ q :=
      Manifold.Orientation.preservesAt_neg_of_basis_det_neg hn finrank_real_prod_complex b
        realComplexBasis (prod_orientation_eq hoS (fun _ => rfl) hn q)
        (stdOrientationRealComplex_eq) (by rw [hL]; exact hneg)
    exact hD.not_neg (((((hT 0) (Ψ q)).neg_neg).comp hneg' hTd hΨ).congr_of_eventuallyEq heq)

/-- **The coordinates of the torus are positive.**  A map to the Riemann surface which is carried
by the collar to the coordinates of the torus near a point off the feet is positive there. -/
theorem signedArea_pos_of_torusPlane (hT : T.PreservesOrientation oY)
    (hφ : IsTunnelCharts T.closedTube φ) (h : SurfaceCollar oY T φ oX C)
    (hoS : ∀ x, oS.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    (hΦ : oS.Preserves oX Φ) {G : ℝ × ℝ → S} {a₀ θ₀ : ℝ} {x : ℝ × ℝ}
    (hG : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ G x)
    (heq : ∀ᶠ y in 𝓝 x, level C (Φ (G y)) = torusPlane T a₀ θ₀ y)
    (hf : torusPlane T a₀ θ₀ x ∉ ⋃ i, φ i '' closedFeet) :
    0 < signedArea (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G x ((1 : ℝ), (0 : ℝ)))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G x ((0 : ℝ), (1 : ℝ))) := by
  set z : ℝ × ℂ := torusCoord a₀ θ₀ x with hzd
  have hT0 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T 0) z :=
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (Eventually.of_forall fun _ => (T.contMDiff_self 0).contMDiffAt)
      (T.mfderiv_self_bijective 0 z)
  set D : S × ℝ → Y := fun p => C (Φ p.1, p.2) with hDd
  have hDs : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (𝓡 3) ∞ D :=
    h.isLocalDiffeomorph.contMDiff.comp
      ((Φ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  set q : S × ℝ := (G x, 0) with hqd
  have hq : D q = T 0 z := heq.self_of_nhds
  set Ψ : S × ℝ → ℝ × ℂ := hT0.localInverse ∘ D with hΨd
  have hli : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) hT0.localInverse (D q) :=
    hq.symm ▸ hT0.localInverse_mdifferentiableAt (by simp)
  have hΨm : MDifferentiableAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ × ℂ) Ψ q :=
    hli.comp q (hDs.mdifferentiable (by simp) q)
  have hΨq : Ψ q = z := (congrArg _ hq).trans hT0.localInverse_eventuallyEq_left.self_of_nhds
  have hTΨ : T 0 ∘ Ψ =ᶠ[𝓝 q] D :=
    (hDs.continuous.continuousAt.tendsto.eventually
      (hq.symm ▸ hT0.localInverse_eventuallyEq_right :))
  set L : ℂ × ℝ →L[ℝ] ℝ × ℂ := mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ × ℂ) Ψ q with hLd
  set G' : ℝ × ℝ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G x with hG'
  have hdet := det_tubeCoord_pos hT h hoS hΦ (q := q) hΨm hTΨ hLd.symm
  -- the horizontal vectors
  have hJ : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (fun y => (G y, (0 : ℝ))) x
      (G'.prod (0 : ℝ × ℝ →L[ℝ] ℝ)) :=
    (hG.mdifferentiableAt (by simp)).hasMFDerivAt.prodMk (hasMFDerivAt_const (0 : ℝ) x)
  have hgd : ∀ v, fderiv ℝ (torusCoord a₀ θ₀) x v = L (G' v, 0) := fun v => by
    have hc : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℂ) (fun y => Ψ (G y, 0)) x
        (L.comp (G'.prod (0 : ℝ × ℝ →L[ℝ] ℝ))) :=
      HasMFDerivAt.comp (g := Ψ) (f := fun y => (G y, (0 : ℝ))) x hΨm.hasMFDerivAt hJ
    have he : (fun y => Ψ (G y, 0)) =ᶠ[𝓝 x] torusCoord a₀ θ₀ := by
      filter_upwards [heq, (contDiff_torusCoord a₀ θ₀).continuous.continuousAt.tendsto.eventually
        hT0.localInverse_eventuallyEq_left] with y hy hy'
      exact (congrArg hT0.localInverse hy).trans hy'
    have hfd : HasFDerivAt (torusCoord a₀ θ₀) (L.comp (G'.prod (0 : ℝ × ℝ →L[ℝ] ℝ))) x :=
      (hc.congr_of_eventuallyEq he.symm).hasFDerivAt
    rw [hfd.fderiv]
    rfl
  -- the radial part of the vertical vector
  set w : ℂ := (Circle.exp (θ₀ + 2 * π * x.1) : ℂ) with hwd
  set c : ℝ := -(w.re * (L (0, 1)).2.re + w.im * (L (0, 1)).2.im) with hcd
  have hc0 : 0 ≤ c := by
    have hv : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (fun τ : ℝ => (G x, τ)) 0
        ((0 : ℝ →L[ℝ] ℂ).prod (ContinuousLinearMap.id ℝ ℝ)) :=
      (hasMFDerivAt_const (G x) (0 : ℝ)).prodMk (hasMFDerivAt_id (0 : ℝ))
    have hvc : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℂ) (fun τ : ℝ => Ψ (G x, τ)) 0
        (L.comp ((0 : ℝ →L[ℝ] ℂ).prod (ContinuousLinearMap.id ℝ ℝ))) :=
      HasMFDerivAt.comp (g := Ψ) (f := fun τ : ℝ => (G x, τ)) 0 hΨm.hasMFDerivAt hv
    have hfd : HasFDerivAt (fun τ : ℝ => Ψ (G x, τ))
        (L.comp ((0 : ℝ →L[ℝ] ℂ).prod (ContinuousLinearMap.id ℝ ℝ))) 0 := hvc.hasFDerivAt
    have hd : HasDerivAt (fun τ : ℝ => Ψ (G x, τ)) (L (0, 1)) 0 := by
      simpa using hfd.hasDerivAt
    have hd2 : HasDerivAt (fun τ : ℝ => (Ψ (G x, τ)).2) (L (0, 1)).2 0 :=
      (ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
    have hre : HasDerivAt (fun τ : ℝ => (Ψ (G x, τ)).2.re) (L (0, 1)).2.re 0 :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd2
    have him : HasDerivAt (fun τ : ℝ => (Ψ (G x, τ)).2.im) (L (0, 1)).2.im 0 :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd2
    have hn : HasDerivAt (fun τ : ℝ => 1 - ((Ψ (G x, τ)).2.re * (Ψ (G x, τ)).2.re +
        (Ψ (G x, τ)).2.im * (Ψ (G x, τ)).2.im)) (2 * c) 0 := by
      refine (((hre.fun_mul hre).fun_add (him.fun_mul him)).const_sub 1).congr_deriv ?_
      rw [show Ψ (G x, 0) = z from hΨq]
      simp only [hcd, hwd, hzd, torusCoord]
      ring
    have h2 : 0 ≤ (1 : ℝ) * (2 * c) := by
      refine mul_deriv_nonneg_of_eventually_mul_nonneg hn ?_ ?_
      · rw [show Ψ (G x, 0) = z from hΨq]
        have := Circle.normSq_coe (Circle.exp (θ₀ + 2 * π * x.1))
        rw [Complex.normSq_apply] at this
        simp only [hzd, torusCoord]
        linarith
      · have hcont : Tendsto (fun τ : ℝ => (G x, τ)) (𝓝 0) (𝓝 q) :=
          (continuous_const.prodMk continuous_id).tendsto _
        have hcD : Tendsto (fun τ : ℝ => D (G x, τ)) (𝓝 0) (𝓝 (torusPlane T a₀ θ₀ x)) := by
          rw [show torusPlane T a₀ θ₀ x = D q from hq.symm]
          exact (hDs.continuous.tendsto q).comp hcont
        filter_upwards [hcont.eventually hTΨ, hcD.eventually (eventually_tunnelBody_subset hφ
          (torusPlane_mem_boundaryTorus T a₀ θ₀ x) hf)] with τ hτ hτb
        replace hτ : T 0 (Ψ (G x, τ)) = D (G x, τ) := hτ
        have hsq : (Ψ (G x, τ)).2.re * (Ψ (G x, τ)).2.re +
            (Ψ (G x, τ)).2.im * (Ψ (G x, τ)).2.im = ‖(Ψ (G x, τ)).2‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
        rw [one_mul, hsq]
        rcases le_total 0 τ with h0 | h0
        · have hin : T 0 (Ψ (G x, τ)) ∈ T.closedTube :=
            hτ ▸ hτb ((h.mem_body_iff _ τ).2 h0)
          exact mul_nonneg h0 (sub_nonneg.2
            (pow_le_one₀ (norm_nonneg _) (T.apply_mem_closedTube_iff.1 hin)))
        · have hin : T 0 (Ψ (G x, τ)) ∈ T.exterior := hτ ▸ (closure_minimal
            (compl_subset_compl.2 ((T.closedTube_eq ▸ subset_union_left).trans subset_union_left))
            T.isClosed_exterior ((h.mem_exterior_iff _ τ).2 h0) : D (G x, τ) ∈ T.exterior)
          exact mul_nonneg_of_nonpos_of_nonpos h0 (sub_nonpos.2
            (one_le_pow₀ (T.apply_mem_exterior_iff.1 hin)))
    linarith
  -- the determinant
  have hdet' : realComplexBasis.det ![L (G' (1, 0), 0), L (G' (0, 1), 0), L (0, 1)] =
      4 * π ^ 2 * c := by
    rw [← hgd, ← hgd, fderiv_torusCoord_apply, fderiv_torusCoord_apply]
    simp only [Basis.det_apply, Matrix.det_fin_three, Basis.toMatrix_apply,
      realComplexBasis_repr_zero, realComplexBasis_repr_one, realComplexBasis_repr_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hcd, hwd]
    simp
    ring
  rw [det_collarFrame] at hdet'
  have hne : signedArea (G' (1, 0)) (G' (0, 1)) ≠ 0 :=
    Isotopy.signedArea_unit_ne_zero (hG.bijective_mfderiv (by simp)).1
  refine lt_of_le_of_ne ?_ hne.symm
  by_contra hneg
  exact (mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * π ^ 2) hc0).not_gt
    (hdet'.symm.trans_lt (mul_neg_of_neg_of_pos (not_le.1 hneg) hdet))

/-- **The coordinates of the torus on the Riemann surface.** -/
theorem exists_torusChart (hT : T.PreservesOrientation oY) (hφ : IsTunnelCharts T.closedTube φ)
    (h : SurfaceCollar oY T φ oX C)
    (hoS : ∀ x, oS.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    (hΦ : oS.Preserves oX Φ) [Nonempty S] {a₀ θ₀ R : ℝ}
    (hR : ∀ x : ℝ × ℝ, (∃ m : ℤ, |x.1 - m| ≤ R) ∨ (∃ m : ℤ, |x.2 - m| ≤ R) →
      torusPlane T a₀ θ₀ x ∉ ⋃ i, φ i '' closedFeet) :
    ∃ G : ℝ × ℝ → S, (∀ (x : ℝ × ℝ) (m n : ℤ), G (x.1 + m, x.2 + n) = G x) ∧
      ∀ x ∈ cross R, level C (Φ (G x)) = torusPlane T a₀ θ₀ x ∧
        IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ G x ∧
        0 < signedArea (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G x ((1 : ℝ), (0 : ℝ)))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G x ((0 : ℝ), (1 : ℝ))) := by
  have hfeet : ∀ x ∈ cross R, torusPlane T a₀ θ₀ x ∉ ⋃ i, φ i '' closedFeet := fun x hx =>
    hR x ((mem_cross.1 hx).imp (fun ⟨m, hm⟩ => ⟨m, hm.le⟩) fun ⟨m, hm⟩ => ⟨m, hm.le⟩)
  have hmem : ∀ x ∈ cross R, torusPlane T a₀ θ₀ x ∈ range fun s => level C (Φ s) := fun x hx => by
    have hfr : torusPlane T a₀ θ₀ x ∈ range (level C) := by
      rw [h.range_level, frontier_tunnelBody hφ]
      exact Or.inl ⟨torusPlane_mem_boundaryTorus T a₀ θ₀ x, fun hy => hfeet x hx
        (iUnion_mono (fun i => image_mono fun q (hq : q ∈ tunnelFeet) =>
          (⟨hq.1, hq.2.le⟩ : q ∈ closedFeet)) hy)⟩
    obtain ⟨p, hp⟩ := hfr
    exact ⟨Φ.symm p, by rw [← hp]; exact congrArg (level C) (Φ.apply_symm_apply p)⟩
  set G : ℝ × ℝ → S := fun x => invFun (fun s => level C (Φ s)) (torusPlane T a₀ θ₀ x) with hGd
  have hlev : ∀ x ∈ cross R, level C (Φ (G x)) = torusPlane T a₀ θ₀ x := fun x hx =>
    invFun_eq (f := fun s => level C (Φ s)) (hmem x hx)
  refine ⟨G, fun x m n => congrArg (invFun fun s => level C (Φ s))
    ((torusPlane_eq_iff T a₀ θ₀).2 ⟨⟨m, by simp⟩, n, by simp⟩), fun x hx => ?_⟩
  have hopen : IsOpen (cross R) := isOpen_cross R
  set U : TopologicalSpace.Opens (ℝ × ℝ) := ⟨cross R, hopen⟩ with hU
  set γ : U → Y := fun y => torusPlane T a₀ θ₀ y with hγd
  obtain ⟨g, hgs, hg⟩ := exists_contMDiff_lift (X := X) h.isLocalDiffeomorph h.injective
    (γ := γ) ((contMDiff_torusPlane T a₀ θ₀).comp contMDiff_subtype_val) (by
      rintro _ ⟨y, rfl⟩
      exact ⟨Φ (G y), hlev y y.2⟩)
  have hGU : ∀ y : U, G y = Φ.symm (g y) := fun y => by
    refine Φ.injective ?_
    refine Eq.trans ?_ (Φ.apply_symm_apply _).symm
    exact congrArg Prod.fst (h.injective ((hlev y y.2).trans (hg y).symm))
  have hGs : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ G x := by
    refine (contMDiffAt_subtype_iff (U := U) (x := ⟨x, hx⟩)).1 ?_
    refine ((Φ.symm.contMDiff.comp hgs) ⟨x, hx⟩).congr_of_eventuallyEq ?_
    exact Eventually.of_forall fun y => hGU y
  have heq : ∀ᶠ y in 𝓝 x, level C (Φ (G y)) = torusPlane T a₀ θ₀ y :=
    Eventually.mono (hopen.mem_nhds hx) hlev
  have hbij : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ G x := by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint ?_ ?_
    · filter_upwards [hopen.mem_nhds hx] with y hy
      refine (contMDiffAt_subtype_iff (U := U) (x := ⟨y, hy⟩)).1 ?_
      exact ((Φ.symm.contMDiff.comp hgs) ⟨y, hy⟩).congr_of_eventuallyEq
        (Eventually.of_forall fun y => hGU y)
    · set A : ℝ × ℝ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G x
      have hinj : Injective A := by
        have hGd := hGs.mdifferentiableAt (by simp)
        have hcomp := (((T.contMDiff 0).mdifferentiable (by simp)
          (torusCoord a₀ θ₀ x)).hasMFDerivAt.comp x
          (((contDiff_torusCoord a₀ θ₀).fst.differentiable (by simp)
              x).hasFDerivAt.hasMFDerivAt.prodMk
            ((contDiff_torusCoord a₀ θ₀).snd.differentiable (by simp) x).hasFDerivAt.hasMFDerivAt))
        have hl : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (fun y => level C (Φ (G y))) x
            ((mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun s => level C (Φ s)) (G x)).comp A) :=
          ((((contMDiff_level h.isLocalDiffeomorph).comp Φ.contMDiff).mdifferentiable (by simp)
            _).hasMFDerivAt).comp x hGd.hasMFDerivAt
        have e := hasMFDerivAt_unique (hl.congr_of_eventuallyEq (heq.mono fun y hy => hy.symm))
          hcomp
        intro v w hvw
        have h1 := congrArg (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun s => level C (Φ s)) (G x)) hvw
        have h2 := (DFunLike.congr_fun e v).symm.trans (h1.trans (DFunLike.congr_fun e w))
        have h3 := T.mfderiv_injective 0 _ h2
        have hv : ∀ u : ℝ × ℝ, (fderiv ℝ (fun y => (torusCoord a₀ θ₀ y).1) x u,
            fderiv ℝ (fun y => (torusCoord a₀ θ₀ y).2) x u) = fderiv ℝ (torusCoord a₀ θ₀) x u :=
          fun u => by
            have hd := (contDiff_torusCoord a₀ θ₀).differentiable (by simp) x
            exact (DFunLike.congr_fun (hd.hasFDerivAt.unique
              (hd.fst.hasFDerivAt.prodMk hd.snd.hasFDerivAt)) u).symm
        have h4 := (hv v).symm.trans (Eq.trans h3 (hv w))
        simp only [fderiv_torusCoord_apply, Prod.mk.injEq] at h4
        refine Prod.ext ?_ ?_
        · exact mul_left_cancel₀ Real.two_pi_pos.ne' (smul_left_injective ℝ
            (mul_ne_zero (Circle.coe_ne_zero _) Complex.I_ne_zero) h4.2)
        · exact mul_left_cancel₀ Real.two_pi_pos.ne' (neg_injective h4.1)
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := A.toLinearMap) (by simp [Complex.finrank_real_complex])).1 hinj⟩
  exact ⟨hlev x hx, hbij, signedArea_pos_of_torusPlane hT hφ h hoS hΦ hbij heq (hfeet x hx)⟩

end FloerAnalysis.Surgery
