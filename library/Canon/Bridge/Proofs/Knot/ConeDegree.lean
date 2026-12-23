import Canon.Bridge.Proofs.Manifold.LocalDegree
import Canon.Lemmas.Topology.LocalDegree
import Canon.Lemmas.Topology.OrientationPreserving
import Canon.Lemmas.Topology.SphereIsotopyOrientation
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.Orientation
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.Taming
import Canon.Other.Proofs.Lemmas.Manifold.Isotopy
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.SignatureOrientation
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SphereModel.Field
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Straightening
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain

/-!
# Local degree in the chart and local degree of the cone

A map `g` into the stereographic chart of the `3`-sphere has a radial extension to `ℝ⁴`,
`w ↦ w₀ • S (g (w₁, w₂, w₃))` with `S` the inverse stereographic projection.  For a continuous
injective `g` it has local degree one at a point with `w₀ > 0` exactly when `g` has local degree
one at `(w₁, w₂, w₃)`.  Both conditions are decided by the same determinant once an isotopy of the
sphere has made `g` smooth at the point, and isotopies change neither.

## Main results

* `Bridge.radialExtension`, `Bridge.preservingAt_radialExtension_iff`
-/

noncomputable section

open Set Metric Topology Filter
open scoped Manifold ContDiff unitInterval

namespace Bridge

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

open Canon (toSphereThree ofSphereThree SphereThree)
open Canon.SphereThree (northPole)

/-- The last three coordinates of a vector of `ℝ⁴`. -/
def lastThree : E4 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => !₂[w 1, w 2, w 3]
      map_add' := fun a b => by ext i; fin_cases i <;> simp
      map_smul' := fun c a => by ext i; fin_cases i <;> simp }

/-- The value of the projection to the last three coordinates. -/
theorem lastThree_apply (w : E4) : lastThree w = !₂[w 1, w 2, w 3] := rfl

/-- The radial extension to `ℝ⁴` of a map into the stereographic chart of the `3`-sphere. -/
def radialExtension (g : E3 → E3) (w : E4) : E4 :=
  w 0 • (toSphereThree (g (lastThree w)) : E4)

/-- An end of an isotopy of the sphere, extended radially, has local degree one away from the
origin. -/
theorem exists_radial_map {Φ : SphereThree ≃ₜ SphereThree}
    (hΦ : Canon.AreIsotopic (Homeomorph.refl SphereThree) Φ) :
    ∃ K : E4 → E4, (∀ (q : SphereThree) (s : ℝ), 0 < s → K (s • (q : E4)) = s • (Φ q : E4)) ∧
      ∀ z : E4, z ≠ 0 → IsOrientationPreservingAt K z := by
  obtain ⟨F, hF, hF0, hF1⟩ := hΦ
  have hinj : ∀ t : I, Function.Injective fun x => (F (t, x)).2 := fun t a b e =>
    (Prod.ext_iff.1 (F.injective (Prod.ext ((hF (t, a)).trans (hF (t, b)).symm) e))).2
  have h := Sphere.isOrientationPreserving_of_isotopy (U := (univ : Set SphereThree))
    (V := (univ : Set SphereThree)) isOpen_univ
    (h := fun p : SphereThree × I => (F (p.2, p.1)).2)
    (continuous_snd.comp (F.continuous.comp (continuous_snd.prodMk continuous_fst)))
    hinj (fun x => by simp [hF0]) (f := fun p => ⟨Φ p, mem_univ _⟩) (fun p => by simp [hF1])
  obtain ⟨K, hK, hKo⟩ := h
  have hK' : ∀ (q : SphereThree) (s : ℝ), 0 < s → K (s • (q : E4)) = s • (Φ q : E4) :=
    fun q s hs => hK ⟨q, mem_univ _⟩ s hs
  refine ⟨K, hK', fun z hz => ?_⟩
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
  let q : SphereThree := ⟨‖z‖⁻¹ • z, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']⟩
  have h1 := (hKo q (by simp)).conj (ContinuousLinearEquiv.smulLeft (R₁ := ℝ)
    (Units.mk0 ‖z‖ hr.ne') : E4 ≃L[ℝ] E4)
  have e1 : (ContinuousLinearEquiv.smulLeft (R₁ := ℝ)
    (Units.mk0 ‖z‖ hr.ne') : E4 ≃L[ℝ] E4) (q : E4) = z := by
    change ‖z‖ • ‖z‖⁻¹ • z = z
    rw [smul_inv_smul₀ hr.ne']
  rw [e1] at h1
  refine h1.congr ?_
  filter_upwards [isOpen_ne.mem_nhds hz] with y hy
  have hn : 0 < ‖y‖ := norm_pos_iff.2 hy
  let p : SphereThree := ⟨‖y‖⁻¹ • y, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']⟩
  have hy' : y = ‖y‖ • (p : E4) := (smul_inv_smul₀ hn.ne' y).symm
  change ‖z‖ • K (‖z‖⁻¹ • y) = K y
  rw [hy', smul_smul ‖z‖⁻¹, hK' p _ (mul_pos (inv_pos.2 hr) hn), hK' p _ hn, smul_smul,
    ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]

/-- The radial extension of a map with invertible derivative has local degree one exactly when
the Jacobian is positive. -/
theorem preservingAt_radialExtension_iff_det {h : E3 → E3} {u : E4} (hu : 0 < u 0)
    (hc : ∀ᶠ x in 𝓝 (lastThree u), ContinuousAt h x) {L : E3 ≃L[ℝ] E3}
    (hL : HasFDerivAt h (L : E3 →L[ℝ] E3) (lastThree u)) :
    IsOrientationPreservingAt (radialExtension h) u ↔ 0 < (L : E3 →L[ℝ] E3).det := by
  set v := lastThree u
  set p := h v
  have hS : HasFDerivAt (fun x => (toSphereThree x : E4))
      (fderiv ℝ (fun x => (toSphereThree x : E4)) p) p := by
    have : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
    exact (((contMDiff_coe_sphere.comp Canon.contMDiff_toSphereThree).contDiff
      (n := ∞)).differentiable (by simp) p).hasFDerivAt
  set DS := fderiv ℝ (fun x => (toSphereThree x : E4)) p
  have hhl : HasFDerivAt (fun w => h (lastThree w)) ((L : E3 →L[ℝ] E3).comp lastThree) u :=
    HasFDerivAt.comp (g := h) u hL lastThree.hasFDerivAt
  have hSh : HasFDerivAt (fun w => (toSphereThree (h (lastThree w)) : E4))
      (DS.comp ((L : E3 →L[ℝ] E3).comp lastThree)) u :=
    HasFDerivAt.comp (g := fun x => (toSphereThree x : E4)) (f := fun w => h (lastThree w)) u hS hhl
  have hd : HasFDerivAt (radialExtension h)
      (u 0 • (DS.comp ((L : E3 →L[ℝ] E3).comp lastThree)) +
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).smulRight (toSphereThree p : E4)) u :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt.smul hSh
  set D := u 0 • (DS.comp ((L : E3 →L[ℝ] E3).comp lastThree)) +
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).smulRight (toSphereThree p : E4)
  have hcone : ∀ᶠ w in 𝓝 u, ContinuousAt (radialExtension h) w := by
    filter_upwards [(lastThree.continuous.tendsto u).eventually hc] with w hw
    exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.continuousAt.smul
      (((continuous_subtype_val.comp Canon.continuous_toSphereThree).continuousAt).comp
        (hw.comp lastThree.continuous.continuousAt))
  let e₀ : E3 := EuclideanSpace.single 0 1
  let e₁ : E3 := EuclideanSpace.single 1 1
  let e₂ : E3 := EuclideanSpace.single 2 1
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hdet : D.det = u 0 ^ 3 * (8 / (Canon.sqLength p + 1) ^ 3) *
      Canon.tripleProduct (L e₀) (L e₁) (L e₂) := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b]
    have hrow : (LinearMap.toMatrix b b (D : E4 →ₗ[ℝ] E4)).transpose =
        Matrix.diagonal ![1, u 0, u 0, u 0] *
          Matrix.of ![(toSphereThree p).1.ofLp, (Canon.sphereVelocity p (L e₀)).ofLp,
            (Canon.sphereVelocity p (L e₁)).ofLp, (Canon.sphereVelocity p (L e₂)).ofLp] := by
      have hl : lastThree (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) = 0 ∧
          lastThree (EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) = e₀ ∧
          lastThree (EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) = e₁ ∧
          lastThree (EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) = e₂ := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
          simp [lastThree_apply, e₀, e₁, e₂]
      obtain ⟨l0, l1, l2, l3⟩ := hl
      have hv0 : Canon.sphereVelocity p 0 = 0 := by
        ext j; fin_cases j <;> simp [Canon.sphereVelocity]
      ext k i
      rw [Matrix.transpose_apply, LinearMap.toMatrix_apply, Matrix.diagonal_mul]
      simp only [b, OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
        EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr, D]
      fin_cases k <;>
        simp [l0, l1, l2, l3, DS, hv0, Canon.fderiv_coe_toSphereThree]
    rw [← Matrix.det_transpose, hrow, Matrix.det_mul, Matrix.det_diagonal,
      Canon.det_sphereVelocity, Fin.prod_univ_four]
    simp
    ring
  have htriple : Canon.tripleProduct (L e₀) (L e₁) (L e₂) = (L : E3 →L[ℝ] E3).det := by
    rw [ContinuousLinearMap.det,
      ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
    simp [Canon.tripleProduct, Matrix.det_fin_three, LinearMap.toMatrix_apply, e₀, e₁, e₂]
    ring
  have hpos : 0 < u 0 ^ 3 * (8 / (Canon.sqLength p + 1) ^ 3) :=
    mul_pos (pow_pos hu 3) (div_pos (by norm_num) (pow_pos (Canon.sqLength_add_one_pos p) 3))
  rw [htriple] at hdet
  constructor
  · intro ho
    by_contra hn
    have hne : (L : E3 →L[ℝ] E3).det ≠ 0 := L.toLinearEquiv.isUnit_det'.ne_zero
    exact not_isOrientationPreservingAt_of_hasFDerivAt hd
      (hdet ▸ mul_neg_of_pos_of_neg hpos (lt_of_le_of_ne (not_lt.1 hn) hne)) ho
  · intro hl
    exact isOrientationPreservingAt_of_hasFDerivAt hd hcone (hdet ▸ mul_pos hpos hl)

/-- Near a point where a continuous injective map is defined an isotopy of the sphere, fixing the
pole, makes it smooth with invertible derivative. -/
theorem exists_isotopy_hasFDerivAt {g : E3 → E3} {U : Set E3} (hU : IsOpen U)
    (hc : ContinuousOn g U) (hi : InjOn g U) {v : E3} (hv : v ∈ U) :
    ∃ Φ : SphereThree ≃ₜ SphereThree, Canon.AreIsotopic (Homeomorph.refl SphereThree) Φ ∧
      Φ northPole = northPole ∧ ∃ L : E3 ≃L[ℝ] E3,
        HasFDerivAt (fun x => ofSphereThree (Φ (toSphereThree (g x)))) (L : E3 →L[ℝ] E3) v := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU v hv
  let P := OpenPartialHomeomorph.univBall v r
  have htgt : P.target = ball v r := OpenPartialHomeomorph.univBall_target _ hr
  have hPo : IsOpenEmbedding P :=
    P.isOpenEmbedding (OpenPartialHomeomorph.univBall_source _ _)
  have hmem : ∀ x, P x ∈ ball v r := fun x => htgt ▸ P.map_source (by simp [P])
  let B : PartialDiffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞ :=
    { toPartialEquiv := P.toPartialEquiv
      open_source := P.open_source
      open_target := P.open_target
      contMDiffOn_toFun := OpenPartialHomeomorph.contDiff_univBall.contMDiff.contMDiffOn
      contMDiffOn_invFun := by
        rw [htgt]
        exact OpenPartialHomeomorph.contDiffOn_univBall_symm.contMDiffOn }
  let f : E3 → SphereThree := fun x => toSphereThree (g (P x))
  have hgo : IsOpenEmbedding (fun x => g (P x)) := by
    have hcont : Continuous fun x => g (P x) :=
      hc.comp_continuous hPo.continuous fun x => hball (hmem x)
    have hinj : Function.Injective fun x => g (P x) := fun a b e =>
      hPo.injective (hi (hball (hmem a)) (hball (hmem b)) e)
    exact .of_continuous_injective_isOpenMap hcont hinj fun W hW =>
      Canon.isOpen_image_of_continuousOn_injOn hW hcont.continuousOn hinj.injOn
  have hfo : IsOpenEmbedding f := Canon.isOpenEmbedding_toSphereThree.comp hgo
  have hfN : ∀ x, f x ≠ northPole := fun x => Canon.toSphereThree_ne_northPole _
  obtain ⟨Φ, hΦi, ⟨K, -, hK, hΦid⟩, hΦ⟩ := Canon.exists_areIsotopic_isLocalDiffeomorphAt
    Canon.Smoothing.handleStraightens IsOpenEmbedding.id
    (fun x => (Diffeomorph.refl (𝓡 3) E3 ∞).isLocalDiffeomorph x)
    hfo hfN (isCompact_singleton (x := (0 : E3)))
  have hΦN : Φ northPole = northPole := hΦid _ fun hn => by
    obtain ⟨x, hx⟩ := hK hn
    exact hfN x hx
  refine ⟨Φ, hΦi, hΦN, ?_⟩
  obtain ⟨D, hD0, hDf⟩ := hΦ 0 rfl
  have hP0 : P 0 = v := OpenPartialHomeomorph.univBall_apply_zero v r
  have hsymm0 : P.symm v = 0 := by rw [← hP0]; exact P.left_inv (by simp [P])
  set h : E3 → E3 := fun x => ofSphereThree (Φ (toSphereThree (g x))) with hh
  have hne : ∀ x, Φ (toSphereThree (g x)) ≠ northPole := fun x e =>
    Canon.toSphereThree_ne_northPole _ (Φ.injective (e.trans hΦN.symm))
  have hnear : ∀ᶠ x in 𝓝 v, x ∈ ball v r ∧ P.symm x ∈ D.source := by
    have h1 : ball v r ∈ 𝓝 v := ball_mem_nhds v hr
    have h2 : ContinuousAt P.symm v := P.continuousAt_symm (htgt ▸ mem_ball_self hr)
    have h3 : P.symm ⁻¹' D.source ∈ 𝓝 v :=
      h2.preimage_mem_nhds (hsymm0 ▸ D.open_source.mem_nhds hD0)
    exact (eventually_of_mem h1 fun x hx => hx).and h3
  have hgD : ∀ᶠ x in 𝓝 v, D (P.symm x) = Φ (toSphereThree (g x)) := by
    filter_upwards [hnear] with x hx
    rw [← hDf hx.2]
    change Φ (toSphereThree (g (P (P.symm x)))) = _
    rw [P.right_inv (htgt ▸ hx.1)]
  have hD : ContMDiffAt (𝓡 3) (𝓡 3) ∞ D (P.symm v) := by
    rw [hsymm0]
    exact D.contMDiffOn_toFun.contMDiffAt (D.open_source.mem_nhds hD0)
  have hPs : ContMDiffAt (𝓡 3) (𝓡 3) ∞ P.symm v :=
    B.contMDiffOn_invFun.contMDiffAt (P.open_target.mem_nhds (htgt ▸ mem_ball_self hr))
  have hDv : D (P.symm v) ≠ northPole := by
    rw [hgD.self_of_nhds]
    exact hne v
  have hs : ContDiffAt ℝ ∞ h v := by
    have h1 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun x => ofSphereThree (D (P.symm x))) v :=
      ContMDiffAt.comp (g := ofSphereThree) (f := fun x => D (P.symm x)) v
        (Canon.contMDiffOn_ofSphereThree.contMDiffAt (isOpen_compl_singleton.mem_nhds hDv))
        (hD.comp v hPs)
    exact (contMDiffAt_iff_contDiffAt.1 h1).congr_of_eventuallyEq
      (hgD.mono fun x hx => congrArg ofSphereThree hx.symm)
  let k : E3 → E3 := fun y => P (D.symm (toSphereThree y))
  have hk : ContDiffAt ℝ ∞ k (h v) := by
    have hs' : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun q => P (D.symm q)) (toSphereThree (h v)) := by
      rw [Canon.toSphereThree_ofSphereThree (hne v), ← hgD.self_of_nhds]
      exact OpenPartialHomeomorph.contDiff_univBall.contMDiff.contMDiffAt.comp _
        (D.contMDiffOn_invFun.contMDiffAt (D.open_target.mem_nhds (D.map_source (by
          rw [hsymm0]; exact hD0))))
    exact contMDiffAt_iff_contDiffAt.1 (hs'.comp (h v) Canon.contMDiff_toSphereThree.contMDiffAt)
  have hkh : k ∘ h =ᶠ[𝓝 v] id := by
    filter_upwards [hnear, hgD] with x hx hx'
    change P (D.symm (toSphereThree (ofSphereThree (Φ (toSphereThree (g x)))))) = x
    rw [Canon.toSphereThree_ofSphereThree (hne x), ← hx',
      show D.symm (D (P.symm x)) = P.symm x from D.left_inv hx.2, P.right_inv (htgt ▸ hx.1)]
  have hd : HasFDerivAt h (fderiv ℝ h v) v := (hs.differentiableAt (by simp)).hasFDerivAt
  have hinj : Function.Injective (fderiv ℝ h v) := by
    have h1 := hkh.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp v (hk.differentiableAt (by simp)) hd.differentiableAt, fderiv_id] at h1
    intro a b hab
    have ha := congrArg (fun T => T a) h1
    have hb := congrArg (fun T => T b) h1
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
    rw [← ha, hab, hb]
  have hdne : LinearMap.det (fderiv ℝ h v).toLinearMap ≠ 0 := fun h0 =>
    (LinearMap.det_eq_zero_iff_ker_ne_bot.1 h0) (LinearMap.ker_eq_bot.2 hinj)
  exact ⟨(fderiv ℝ h v).toContinuousLinearEquivOfDetNeZero hdne, by simpa using hd⟩

/-- An isotopy of the sphere fixing the pole, read in the chart, changes neither kind of local
degree one. -/
theorem preservingAt_isotopy {Φ : SphereThree ≃ₜ SphereThree}
    (hΦ : Canon.AreIsotopic (Homeomorph.refl SphereThree) Φ) (hN : Φ northPole = northPole)
    {g : E3 → E3} {u : E4} (hu : 0 < u 0) (hg : ContinuousAt g (lastThree u)) :
    (IsOrientationPreservingAt (radialExtension g) u →
        IsOrientationPreservingAt
          (radialExtension fun x => ofSphereThree (Φ (toSphereThree (g x)))) u) ∧
      (Canon.IsOrientationPreservingAt g (lastThree u) →
        Canon.IsOrientationPreservingAt (fun x => ofSphereThree (Φ (toSphereThree (g x))))
          (lastThree u)) := by
  have hne : ∀ y, Φ (toSphereThree y) ≠ northPole := fun y e =>
    Canon.toSphereThree_ne_northPole y (Φ.injective (e.trans hN.symm))
  constructor
  · intro h
    obtain ⟨K, hK, hKo⟩ := exists_radial_map hΦ
    have hz : radialExtension g u ≠ 0 :=
      smul_ne_zero hu.ne' (ne_zero_of_mem_unit_sphere _)
    refine ((hKo _ hz).comp h).congr ?_
    filter_upwards [(isOpen_lt continuous_const
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous).mem_nhds hu] with w hw
    change K (w 0 • (toSphereThree (g (lastThree w)) : E4)) = _
    replace hw : (0 : ℝ) < w 0 := hw
    rw [hK _ _ hw, radialExtension, Canon.toSphereThree_ofSphereThree (hne _)]
  · intro h
    set G : E3 → E3 := fun y => ofSphereThree (Φ (toSphereThree y))
    have hGc : Continuous G := Canon.continuousOn_ofSphereThree.comp_continuous
      (Φ.continuous.comp Canon.continuous_toSphereThree) hne
    have hGi : Function.Injective G := fun x y e => by
      have := congrArg toSphereThree e
      simp only [G, Canon.toSphereThree_ofSphereThree (hne x),
        Canon.toSphereThree_ofSphereThree (hne y)] at this
      exact Canon.toSphereThree_injective (Φ.injective this)
    have hGo : Canon.IsOrientationPreservingAt G (g (lastThree u)) := by
      have h' := hΦ.isOrientationPreservingEmbedding.2.2 (g (lastThree u)) (mem_univ _) (hne _)
      have e' : Canon.chartExpression (fun q : (univ : Set SphereThree) => Φ q) = G :=
        funext fun y => by simp [Canon.chartExpression, G]
      rwa [e'] at h'
    exact hGo.comp h hg (.of_forall fun y => hGc.continuousAt)
      (eventually_nhdsWithin_of_forall fun y hy e => hy (hGi e))

/-- The radial extension of a continuous injective map into the chart has local degree one at a
point of positive height exactly when the map has local degree one below it. -/
theorem preservingAt_radialExtension_iff {g : E3 → E3} {U : Set E3} (hU : IsOpen U)
    (hc : ContinuousOn g U) (hi : InjOn g U) {u : E4} (hu : 0 < u 0) (hv : lastThree u ∈ U) :
    IsOrientationPreservingAt (radialExtension g) u ↔
      Canon.IsOrientationPreservingAt g (lastThree u) := by
  obtain ⟨Φ, hΦ, hN, L, hL⟩ := exists_isotopy_hasFDerivAt hU hc hi hv
  set h : E3 → E3 := fun x => ofSphereThree (Φ (toSphereThree (g x)))
  have hne : ∀ y, Φ (toSphereThree y) ≠ northPole := fun y e =>
    Canon.toSphereThree_ne_northPole y (Φ.injective (e.trans hN.symm))
  have hhc : ContinuousOn h U := Canon.continuousOn_ofSphereThree.comp
    (Φ.continuous.comp_continuousOn (Canon.continuous_toSphereThree.comp_continuousOn hc))
    fun x _ => hne _
  have hev : ∀ᶠ x in 𝓝 (lastThree u), ContinuousAt h x :=
    eventually_of_mem (hU.mem_nhds hv) fun x hx => hhc.continuousAt (hU.mem_nhds hx)
  have hback : (fun x => ofSphereThree (Φ.symm (toSphereThree (h x)))) = g := funext fun x => by
    simp only [h, Canon.toSphereThree_ofSphereThree (hne _), Homeomorph.symm_apply_apply,
      Canon.ofSphereThree_toSphereThree]
  have hfwd := preservingAt_isotopy hΦ hN (g := g) hu (hc.continuousAt (hU.mem_nhds hv))
  have hbwd := preservingAt_isotopy (Φ := Φ.symm) (by simpa using hΦ.symm_congr)
    (by rw [Homeomorph.symm_apply_eq]; exact hN.symm) (g := h) hu hev.self_of_nhds
  rw [hback] at hbwd
  have hdet := preservingAt_radialExtension_iff_det hu hev hL
  have hdet' := Canon.isOrientationPreservingAt_iff_det_pos hL hev
  exact ⟨fun ho => hbwd.2 (hdet'.2 (hdet.1 (hfwd.1 ho))),
    fun ho => hbwd.1 (hdet.2 (hdet'.1 (hfwd.2 ho)))⟩

end Bridge
