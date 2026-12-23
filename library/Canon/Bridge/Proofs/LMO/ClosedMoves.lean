/-
Links in the box whose surgeries are homeomorphic are related by the moves.
-/
import Canon.Bridge.Proofs.Surgery.Converse
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.Presentation.Linking
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.TwoGluings
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.ClosedPresentation
import Canon.Lemmas.Knot.AffineFamily
import Canon.Lemmas.Manifold.DiscTheoremBalls
import Canon.Other.Proofs.Lemmas.Manifold.ConnectedSum.SphereSummand
import Canon.Other.Proofs.Lemmas.Manifold.ConnectedSum.Unique

/-!
# The moves between links with homeomorphic surgeries

Every framed link of space can be moved near the centre of the box of width and height two, where
it is a framed tangle without arcs.  Two such tangles are related by the moves as soon as surgery
along the links gives manifolds with an orientation-preserving homeomorphism.

Route: the homeomorphism is made smooth, and by the disc theorem the two gluings agree outside the
box.

## Main definitions and results

* `FiniteTypeFoundations.RelativeKirby.IsCentred`: a framed link moved near the centre of the box.
* `FiniteTypeFoundations.RelativeKirby.exists_isCentred`
* `FiniteTypeFoundations.RelativeKirby.IsCentred.eqvGen_tangleMove`
-/

open Set Filter Topology Metric Function
open Canon (SphereThree SpatialFramedLink toSphereThree ManifoldOrientation IsOrientedDisc
  IsOrientationPreserving)
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.RelativeKirby

/-- Three-space. -/
private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The centre of the box of width and height two. -/
def boxCentre : E := !₂[1, 0, 1]

/-- The outside of the box of width and height two lies in a disc that misses the points near the
centre of the box. -/
theorem exists_isOrientedDisc_boxExterior : ∃ b : E → SphereThree,
    IsOrientedDisc (-ManifoldOrientation.sphere 3) b ∧
      (∀ v x, ‖x - boxCentre‖ ≤ 1 / 4 → b v ≠ toSphereThree x) ∧
      ∀ q ∈ boxExterior 2 2, b '' closedBall 0 1 ∈ 𝓝 q := by
  let f : E → E := fun x => (1 / 2 : ℝ) • x + boxCentre
  have hf : ContDiff ℝ ∞ f := (contDiff_id.const_smul _).add contDiff_const
  have hd : ∀ x, fderiv ℝ f x = (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E := fun x =>
    (((hasFDerivAt_id x).const_smul (1 / 2 : ℝ)).add_const boxCentre).fderiv
  have hfi : Injective f := fun x y e =>
    smul_right_injective E (by norm_num : (1 / 2 : ℝ) ≠ 0) (add_right_cancel e)
  obtain ⟨g, C, hC, hgC, hgf⟩ := Manifold.exists_compactlySupported_diffeomorph_eqOn_ball
    (f := f) isOpen_univ (subset_univ _) hf.contDiffOn hfi.injOn
    (fun x _ => by
      rw [hd]
      exact (Units.mk0 (1 / 2 : ℝ) (by norm_num)).isUnit.smul_bijective)
    (by
      rw [hd]
      show 0 < LinearMap.det ((1 / 2 : ℝ) • (LinearMap.id : E →ₗ[ℝ] E))
      rw [LinearMap.det_smul, LinearMap.det_id]
      positivity)
  obtain ⟨H, hH, hHg, -⟩ := exists_sphereDiffeomorph_of_support g hC hgC
  have hD := Canon.isOrientedDisc_poleDisc one_pos
  refine ⟨H ∘ Canon.poleDisc 1, .of_isOrientationPreserving
    (H.toHomeomorph.isOpenEmbedding.comp hD.isOpenEmbedding)
    (fun v => (hD.isLocalDiffeomorph v).comp (g := H) (hg := H.isLocalDiffeomorph _))
    fun v => ?_, fun v x hx e => ?_, fun q hq => ?_⟩
  · exact Canon.PreservesOrientationAt.comp (g := H) (f := Canon.poleDisc 1)
      (Canon.isOrientationPreserving_neg_neg_iff.2 hH _) (hD.preservesOrientationAt v)
      ((H.isLocalDiffeomorph _).mdifferentiableAt (by simp))
      ((hD.isLocalDiffeomorph v).mdifferentiableAt (by simp))
  · have hy : ‖(2 : ℝ) • (x - boxCentre)‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg zero_le_two]
      linarith
    refine Canon.poleDisc_ne_toSphereThree one_pos hy v (H.injective (e.trans ?_))
    show _ = H _
    rw [hHg, hgf _ (mem_closedBall_zero_iff.2 (hy.trans (by norm_num)))]
    simp [f, smul_smul]
  · obtain ⟨p, rfl⟩ : ∃ p, H p = q := H.surjective q
    have hp : p ∉ toSphereThree '' closedBall 0 1 := by
      rintro ⟨y, hy, rfl⟩
      refine hq ⟨spaceEquiv.symm (f y), ?_, ?_⟩
      · have hc : ∀ i, |y i| ≤ 1 := fun i =>
          (PiLp.norm_apply_le y i).trans (mem_closedBall_zero_iff.1 hy)
        have e : spaceEquiv.symm (f y) = (1 / 2 * y 0 + 1, 1 / 2 * y 1, 1 / 2 * y 2 + 1) := by
          rw [ContinuousLinearEquiv.symm_apply_eq]
          ext i
          fin_cases i <;> simp [f, boxCentre, spaceEquiv_apply, TangleB.toSpace]
        rw [e]
        have h0 := abs_le.1 (hc 0)
        have h1 := abs_le.1 (hc 1)
        have h2 := abs_le.1 (hc 2)
        simp only [TangleB.openBox, mem_ofPred_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
      · rw [hHg, hgf y hy, boxSphere, ContinuousLinearEquiv.apply_symm_apply]
    refine mem_of_superset ((H.toHomeomorph.isOpenMap _ ((isCompact_closedBall _ _).image
      Canon.continuous_toSphereThree).isClosed.isOpen_compl).mem_nhds (mem_image_of_mem _ hp)) ?_
    rintro _ ⟨p, hp, rfl⟩
    by_cases hN : p = SphereThree.northPole
    · exact ⟨0, mem_closedBall_self zero_le_one, congrArg H ((Canon.poleDisc_zero 1).trans hN.symm)⟩
    obtain ⟨y, rfl⟩ := Canon.range_toSphereThree.symm.subset hN
    have hy : 1 < ‖y‖ := not_le.1 fun h => hp ⟨y, mem_closedBall_zero_iff.2 h, rfl⟩
    have hy0 : 0 < ‖y‖ := one_pos.trans hy
    have hv : ‖(‖y‖ ^ 2)⁻¹ • y‖ = ‖y‖⁻¹ := by
      rw [norm_smul, norm_inv, norm_pow, norm_norm]
      field_simp
    have hv1 : ‖(‖y‖ ^ 2)⁻¹ • y‖ ≤ 1 := hv ▸ inv_le_one_of_one_le₀ hy.le
    refine ⟨(‖y‖ ^ 2)⁻¹ • y, mem_closedBall_zero_iff.2 hv1, congrArg H ?_⟩
    rw [Canon.poleDisc_of_norm_le 1 hv1, Canon.inversionDisc_apply one_ne_zero
      (smul_ne_zero (by positivity) (norm_pos_iff.1 hy0)), hv, smul_smul]
    congr 1
    rw [show 1 / ‖y‖⁻¹ ^ 2 * (‖y‖ ^ 2)⁻¹ = 1 by field_simp, one_smul]

/-- **Links in the box with homeomorphic surgeries are related by the moves.** -/
theorem eqvGen_tangleMove_of_areOrientedHomeomorphic {k k' : ℕ} {S : FramedTangleB 0 k}
    {S' : FramedTangleB 0 k'} (hw : S.width = 2) (hh : S.height = 2) (hw' : S'.width = 2)
    (hh' : S'.height = 2) {L L' : SpatialFramedLink} (hL : IsCirclesOf S L)
    (hL' : IsCirclesOf S' L') (hb : ∀ i t, ‖L.curve i t - boxCentre‖ ≤ 1 / 4)
    (hb' : ∀ i t, ‖L'.curve i t - boxCentre‖ ≤ 1 / 4) {M M' : Canon.ClosedOrientedManifold 3}
    {ψ : SphereThree → M.carrier} {ψ' : SphereThree → M'.carrier}
    (g : L.IsGluedBy M.orientation ψ) (g' : L'.IsGluedBy M'.orientation ψ')
    (e : Canon.AreOrientedHomeomorphic M.orientation M'.orientation) :
    Relation.EqvGen TangleMove ⟨k, S⟩ ⟨k', S'⟩ := by
  have := g.isSurgeryPresentation.connectedSpace
  have := g'.isSurgeryPresentation.connectedSpace
  obtain ⟨h, ho⟩ := e.symm
  obtain ⟨Φ, hΦ⟩ := Canon.exists_diffeomorph_of_homeomorph M'.orientation M.orientation h ho
  obtain ⟨b, hbD, hbm, hbn⟩ := exists_isOrientedDisc_boxExterior
  have hoff : ∀ {K : SpatialFramedLink}, (∀ i t, ‖K.curve i t - boxCentre‖ ≤ 1 / 4) →
      ∀ v, b v ∉ K.toLink.sphereImage := fun hK v ⟨y, hy, e⟩ => by
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hy
    exact hbm v _ (hK i t) e.symm
  have disc : ∀ {K : SpatialFramedLink} {χ : SphereThree → M.carrier},
      K.IsGluedBy M.orientation χ → (∀ i t, ‖K.curve i t - boxCentre‖ ≤ 1 / 4) →
      IsOrientedDisc (-M.orientation) (χ ∘ b) := fun {K χ} hg hK => by
    obtain ⟨τ, σ, -, hg⟩ := hg
    have hl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (χ ∘ b) := fun v =>
      (hbD.isLocalDiffeomorph v).comp (g := χ) (hg := hg.exterior_localDiffeomorph _ (hoff hK v))
    refine .of_isOrientationPreserving (.of_continuous_injective_isOpenMap hl.contMDiff.continuous
      (fun v w e => hbD.isOpenEmbedding.injective
        (hg.exterior_injective (hoff hK v) (hoff hK w) e)) hl.isOpenMap) hl fun v => ?_
    exact Canon.PreservesOrientationAt.comp (g := χ) (f := b)
      (Canon.preservesOrientationAt_neg_neg_iff.2
        (hg.preservesOrientationAt_exterior (hoff hK v) K.toLink.isClosed_sphereImage))
      (hbD.preservesOrientationAt v)
      ((hg.exterior_localDiffeomorph _ (hoff hK v)).mdifferentiableAt (by simp))
      ((hbD.isLocalDiffeomorph v).mdifferentiableAt (by simp))
  have gΦ := g'.comp_diffeomorph Φ hΦ
  obtain ⟨D, hD, hDb⟩ := (disc g hb).exists_diffeomorph_eqOn (by norm_num) (disc gΦ hb')
  refine eqvGen_of_gluings (hw'.trans hw.symm) (hh'.trans hh.symm) hL hL'
    (g.comp_diffeomorph D (Canon.isOrientationPreserving_neg_neg_iff.1 hD)) gΦ (θ := id)
    ⟨?_, fun i => i.elim0⟩
  rw [hw, hh, eventually_nhdsSet_iff_forall]
  intro q hq
  filter_upwards [hbn q hq]
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨hoff hb v, hoff hb' v, (hDb hv).symm⟩

/-- The framed tangle `S` without arcs, in the box of width and height two, is the framed link `L`
moved near the centre of the box. -/
structure IsCentred {m : ℕ} (L : Knot.IntFramedLink (𝓡 3) E m) (S : FramedTangleB 0 m)
    (F : SpatialFramedLink) (Lk : Matrix (Fin m) (Fin m) ℤ) : Prop where
  width : S.width = 2
  height : S.height = 2
  isCirclesOf : IsCirclesOf S F
  near : ∀ i t, ‖F.curve i t - boxCentre‖ ≤ 1 / 4
  isCircleLinkingMatrix : IsCircleLinkingMatrix S Lk
  isSymm : Lk.IsSymm
  isotopicB : L.toLink.IsotopicB (circleFramedLink3 S Lk).toLink
  framing : (circleFramedLink3 S Lk).framing = L.framing
  eq_ofPeriodOne : ∃ e, circleFramedLink3 S Lk = Knot.IntFramedLink.ofPeriodOne F e

/-- **Every framed link of space can be moved near the centre of the box.** -/
theorem exists_isCentred {m : ℕ} (L : Knot.IntFramedLink (𝓡 3) E m) :
    ∃ S F Lk, IsCentred L S F Lk := by
  obtain ⟨R, hR, hb⟩ := Kontsevich.exists_norm_le L.toLink
  let r : ℝ := (4 * R)⁻¹
  have hr : 0 < r := by positivity
  let A : ℝ → E →L[ℝ] E := fun u => ((1 - u) + u * r) • ContinuousLinearMap.id ℝ E
  have hA : ∀ u ∈ Icc (0 : ℝ) 1, Injective (A u) := fun u hu =>
    smul_right_injective E (by nlinarith [hu.1, hu.2, mul_nonneg hu.1 hr.le] : (1 - u) + u * r ≠ 0)
  let K := L.toLink.mapAffine (A 1) (hA 1 (right_mem_Icc.2 zero_le_one)) boxCentre
  have hK : ∀ i t, K i t = r • L.toLink i t + boxCentre := fun i t => by
    show ((1 - 1) + 1 * r) • L.toLink i t + boxCentre = _
    simp
  have hLK : L.toLink.IsotopicB K := by
    refine Knot.Link.isotopic_of_linearFamily L.toLink _ _ A (fun u => u • boxCentre) ?_
      (contDiff_id.smul contDiff_const) hA (fun i t => ?_) fun i t => ?_
    · exact ((contDiff_const.sub contDiff_fst).add (contDiff_fst.mul contDiff_const)).smul
        contDiff_snd
    · simp [A]
    · simp [A, hK]
  obtain ⟨v, hv, hn⟩ := Canon.SpatialFramedLink.exists_framingNumber_eq_apply
    K.toPeriodOne L.framing
  let F : SpatialFramedLink := ⟨K.toPeriodOne, v, hv⟩
  have hnear : ∀ i t, ‖K i t - boxCentre‖ ≤ 1 / 4 := fun i t => by
    rw [hK, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hr.le]
    refine (mul_le_mul_of_nonneg_left (hb i t).le hr.le).trans_eq ?_
    simp only [r]
    field_simp
  let K₃ : Knot.Link 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) m :=
    K.map spaceEquiv.symm spaceEquiv.symm.contDiff.contMDiff spaceEquiv.symm.injective fun x => by
      rw [mfderiv_eq_fderiv, spaceEquiv.symm.fderiv]
      exact spaceEquiv.symm.injective
  have hbox : ∀ i t, K₃ i t ∈ TangleB.openBox 2 2 := fun i t => by
    have hc : ∀ j, |K i t j - boxCentre j| ≤ 1 / 4 := fun j =>
      (PiLp.norm_apply_le (K i t - boxCentre) j).trans (hnear i t)
    have h0 := abs_le.1 (hc 0)
    have h1 := abs_le.1 (hc 1)
    have h2 := abs_le.1 (hc 2)
    simp only [boxCentre, PiLp.toLp_apply, Matrix.cons_val] at h0 h1 h2
    show (K i t 0, K i t 1, K i t 2) ∈ _
    simp only [TangleB.openBox, mem_ofPred_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  let T := TangleB.ofLink 2 2 two_pos two_pos K₃ hbox
  have hd : ∀ j t, deriv (T.circle j) t = spaceEquiv.symm (deriv (F.curve j) t) := fun j t =>
    (spaceEquiv.symm.hasFDerivAt.comp_hasDerivAt t
      ((F.smooth j).differentiable (by simp) t).hasDerivAt).deriv
  let S : FramedTangleB 0 m :=
    { T with
      arcFrame := fun i _ => i.elim0
      circleFrame := fun j t => spaceEquiv.symm (v j t)
      arcFrame_not_tangent := fun i => i.elim0
      arcFrame_zero := fun i => i.elim0
      arcFrame_one := fun i => i.elim0
      arcFrame_contDiff := fun i => i.elim0
      circleFrame_not_tangent := fun j t c h => (hv j).ne_smul_deriv t c
        (spaceEquiv.symm.injective (h.trans (by rw [hd, map_smul])))
      circleFrame_periodic := fun j t => congrArg spaceEquiv.symm ((hv j).periodic t)
      circleFrame_contDiff := fun j => spaceEquiv.symm.contDiff.comp (hv j).smooth }
  have hpt : ∀ j t, TangleB.toSpace (S.circle j t) = K j (2 * Real.pi * t) := fun j t =>
    spaceEquiv.apply_symm_apply _
  have hLk : circleFramedLink3 S F.linkingMatrix = ⟨K, L.framing⟩ := by
    have h1 : Kontsevich.circleLink3 S.toTangleB = K := Knot.Link.ext fun j t => by
      rw [Kontsevich.circleLink3_apply, Kontsevich.ofBoxSpace_apply]
      refine (hpt j (t / (2 * Real.pi))).trans ?_
      congr 1
      field_simp
    exact congrArg₂ Knot.IntFramedLink.mk h1 (funext fun i => (dif_pos rfl).trans (hn i))
  refine ⟨S, F, F.linkingMatrix, rfl, rfl, ⟨Equiv.refl _, fun j t =>
    ⟨(spaceEquiv.apply_symm_apply _).symm, 1, 0, one_pos, ?_⟩⟩, fun i t => hnear i _,
    isCircleLinkingMatrix_linkingMatrix F S 0 (fun j t => (hpt j t).trans (add_zero _).symm)
      fun j t => spaceEquiv.apply_symm_apply _,
    F.isSymm_linkingMatrix, hLk ▸ hLK, hLk ▸ rfl, Equiv.refl _, hLk.trans ?_⟩
  · rw [one_smul, zero_smul, add_zero]
    exact (spaceEquiv.apply_symm_apply _).symm
  · exact congrArg₂ Knot.IntFramedLink.mk (Knot.Link.ofPeriodOne_toPeriodOne K).symm
      (funext fun i => (hn i).symm)

variable {m n : ℕ} {L : Knot.IntFramedLink (𝓡 3) E m} {L' : Knot.IntFramedLink (𝓡 3) E n}
  {S : FramedTangleB 0 m} {S' : FramedTangleB 0 n} {F F' : SpatialFramedLink}
  {Lk : Matrix (Fin m) (Fin m) ℤ} {Lk' : Matrix (Fin n) (Fin n) ℤ}
  {M M' : BordismB.ClosedOrientedManifold 3}

/-- Surgery on a framed link moved near the centre of the box gives a manifold onto which the moved
link is glued, up to a homeomorphism. -/
theorem IsCentred.exists_isGluedBy (h : IsCentred L S F Lk)
    (hM : Kirby.IsSurgery L.toSphere M.carrier M.orientation) :
    ∃ (X : Canon.ClosedOrientedManifold 3) (ψ : SphereThree → X.carrier),
      F.IsGluedBy X.orientation ψ ∧
        Canon.AreOrientedHomeomorphic M.orientation.toOther X.orientation := by
  obtain ⟨X, ψ, g⟩ := F.exists_isGluedBy
  obtain ⟨e, he⟩ := h.eq_ofPeriodOne
  refine ⟨X, ψ, g, hM.areOrientedHomeomorphic_of_isSurgeryPresentation (e := e)
    g.isSurgeryPresentation (he ▸ ⟨Equiv.refl _, fun _ => false, ?_, fun i =>
      congrFun h.framing i⟩)⟩
  exact (Knot.Link.IsotopicB.of_eq (Knot.Link.ext fun _ _ => rfl)).trans
    (Knot.Link.isotopic_toSphere_iff.2 h.isotopicB)

/-- **Framed links with homeomorphic surgeries are related by the moves** when they are moved near
the centre of the box. -/
theorem IsCentred.eqvGen_tangleMove (h : IsCentred L S F Lk) (h' : IsCentred L' S' F' Lk')
    (hM : Kirby.IsSurgery L.toSphere M.carrier M.orientation)
    (hM' : Kirby.IsSurgery L'.toSphere M'.carrier M'.orientation)
    (he : ∃ f : M.carrier ≃ₜ M'.carrier, M.orientation.HomeomorphPreserves M'.orientation f) :
    Relation.EqvGen TangleMove ⟨m, S⟩ ⟨n, S'⟩ := by
  obtain ⟨X, ψ, g, hX⟩ := h.exists_isGluedBy hM
  obtain ⟨X', ψ', g', hX'⟩ := h'.exists_isGluedBy hM'
  obtain ⟨f, hf⟩ := he
  exact eqvGen_tangleMove_of_areOrientedHomeomorphic h.width h.height h'.width h'.height
    h.isCirclesOf h'.isCirclesOf h.near h'.near g g' (hX.symm.trans
      (.trans ⟨f, (M.orientation.homeomorphPreserves_toOther_iff _ f).2 hf⟩ hX'))

end FiniteTypeFoundations.RelativeKirby

end
