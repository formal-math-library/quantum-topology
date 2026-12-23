/-
The exterior of tubes in a closed oriented 3-manifold as an oriented manifold with boundary.
-/
import Canon.Bridge.Proofs.TQFT.ClosedTubes
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.TorusSide
import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.ComplementEuler
import Canon.Other.Proofs.Lemmas.Manifold.FibredClass.CappedEuler
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.SideManifold
import Canon.Other.Proofs.Lemmas.Manifold.InteriorHomotopy
import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.EulerCharacteristic
import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.Existence

/-!
# The exterior of tubes in a closed oriented 3-manifold

What lies outside the open unit discs of framed tubes in a closed oriented 3-manifold, connected or
not, is a compact oriented manifold whose boundary consists of the boundary tori of the tubes.  It
has the Euler characteristic of the manifold.

## Main results

* `Canon.GluedTriangulation.exists_hasEulerChar`
* `Canon.IsFramedLinkTubes.exists_oriented_exterior`
* `Canon.IsFramedLinkTubes.isTopologicalManifoldWithBoundary_exterior`
* `Canon.IsFramedLinkTubes.eulerCharacteristic_exterior`
-/

noncomputable section

open Set Topology Metric Function Filter
open scoped Manifold ContDiff

namespace Canon

namespace GluedTriangulation

open TetrahedralGluing

/-- A triangulated compact 3-manifold has an Euler characteristic. -/
theorem exists_hasEulerChar {X : Type} [TopologicalSpace X] (T : GluedTriangulation X) :
    ∃ χ, HasEulerChar X χ := by
  classical
  let G := T.toTetrahedralGluing
  obtain ⟨e, hX, hb⟩ : {e : G.GluedSpace ≃ₜ X // IsTopologicalManifoldWithBoundary 3 X ∧
      e '' G.truncationTriangles = manifoldBoundary 3 X} := T.boundaryHomeomorph
  have := hX.t2Space
  have := G.compactSpace_gluedSpace
  have : CompactSpace X := e.compactSpace
  set R := G.topRegion {2} ∪ G.topRegion {3} ∪ G.topRegion {4}
  obtain ⟨P, -, hPR⟩ := exists_vertexPoint G
  have hint : manifoldInterior 3 X = (e '' G.truncationTriangles)ᶜ := by
    rw [hb]
    exact (compl_compl _).symm
  have hdisj : Disjoint R G.truncationTriangles := disjoint_left.2 fun y hR hy ↦ by
    obtain ⟨p, rfl, v, hv, h23⟩ := hy
    have : IsInner p := by rcases hR with (h | h) | h <;> exact h.1
    exact ((this v).2 hv).ne h23
  have hRo : IsOpen R :=
    ((isOpen_topRegion _).union (isOpen_topRegion _)).union (isOpen_topRegion _)
  have : Fintype G.InteriorVertex := Fintype.ofFinite _
  set S : Finset X := Finset.univ.image (e ∘ P)
  have hS : (S : Set X) = e '' (G.truncationTriangles ∪ R)ᶜ := by
    rw [← hPR, ← range_comp]
    simp only [S, Finset.coe_image, Finset.coe_univ, image_univ]
  have hset : e '' R ∪ (S : Set X) = manifoldInterior 3 X := by
    rw [hint, hS, ← image_union, ← Set.image_compl_eq e.bijective]
    refine congrArg _ (ext fun y ↦ ?_)
    simp only [mem_union, mem_compl_iff, not_or]
    exact ⟨fun h ↦ h.elim (fun hR ↦ disjoint_left.1 hdisj hR) And.left,
      fun h ↦ or_iff_not_imp_left.2 fun hR ↦ ⟨h, hR⟩⟩
  have hmem : ∀ a ∈ S, a ∈ manifoldInterior 3 X ∧ a ∉ e '' R := fun a ha ↦ by
    refine ⟨hset ▸ Or.inr ha, ?_⟩
    rintro ⟨y, hy, rfl⟩
    have h : e y ∈ e '' (G.truncationTriangles ∪ R)ᶜ := hS ▸ Finset.mem_coe.2 ha
    exact (e.injective.mem_set_image.1 h) (Or.inr hy)
  have hopen : ∀ Q ⊆ S, IsOpen (e '' R ∪ (Q : Set X)) := fun Q hQ ↦ by
    have hi : e '' R ∪ (Q : Set X) = manifoldInterior 3 X \ ↑(S \ Q) := by
      rw [← hset, Finset.coe_sdiff]
      ext y
      refine ⟨fun h ↦ h.elim (fun h' ↦ ⟨Or.inl h', fun hy ↦ (hmem y hy.1).2 h'⟩)
        fun hq ↦ ⟨Or.inr (hQ hq), fun hy ↦ hy.2 hq⟩, ?_⟩
      rintro ⟨h | h, hn⟩
      · exact Or.inl h
      · exact Or.inr (not_not.1 fun hq ↦ hn ⟨h, hq⟩)
    rw [hi]
    exact isOpen_manifoldInterior.sdiff (Finset.finite_toSet _).isClosed
  obtain ⟨eq⟩ := hX.nonempty_homotopyEquiv_manifoldInterior
  exact ⟨_, ((HasEulerChar.union_finset S hmem hopen
    (hasEulerChar_topRegions.of_homeomorph (e.image R))).of_homeomorph
      (Homeomorph.setCongr hset)).of_homotopyEquiv eq⟩

end GluedTriangulation

namespace IsFramedLinkTubes

variable {k : ℕ} {M : ClosedOrientedManifold 3} {t : Fin k → Circle × ℂ → M.carrier}

/-- The open unit discs of framed tubes are apart from a point of another tube. -/
theorem notMem_image_open_unit (h : IsFramedLinkTubes M.orientation t) {i : Fin k}
    {p : Circle × ℂ} (hp : 1 ≤ ‖p.2‖) : t i p ∉ ⋃ j, t j '' {q | ‖q.2‖ < 1} := by
  rintro hm
  obtain ⟨j, q, hq, e⟩ := mem_iUnion.1 hm
  obtain rfl : j = i := by
    by_contra hne
    exact disjoint_left.1 (h.disjoint hne) ⟨q, rfl⟩ ⟨p, e.symm⟩
  obtain rfl := (h.isEmbeddedTubeFamily.isOpenEmbedding j).injective e
  exact hq.not_ge hp

/-- The exterior of framed tubes is the non-negative side of a smooth function whose zero set, the
boundary tori, is regular. -/
theorem exists_sideLevel (h : IsFramedLinkTubes M.orientation t) :
    ∃ H : M.carrier → ℝ, Chartwise.IsCompactSide H ∧
      {y | 0 ≤ H y} = (⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ ∧
      ∀ y, H y = 0 ↔ ∃ i p, ‖p.2‖ = 1 ∧ t i p = y := by
  classical
  obtain ⟨σ, hσ, hσid, hσ1, -, -, hσpos, hσzero⟩ := exists_signProfile
  have hσnn : ∀ u, 0 ≤ σ u ↔ 0 ≤ u := fun u => by
    simp only [le_iff_lt_or_eq, hσpos, eq_comm (a := (0 : ℝ)), hσzero]
  let H₀ : Circle × ℂ → ℝ := fun p => σ (‖p.2‖ ^ 2 - 1)
  let T : Fin k × (Circle × ℂ) → M.carrier := fun z => t z.1 z.2
  have hTi : Injective T := by
    rintro ⟨i, p⟩ ⟨j, q⟩ e
    obtain rfl : i = j := by
      by_contra hij
      exact disjoint_left.1 (h.disjoint hij) ⟨p, rfl⟩ ⟨q, (e : t i p = t j q).symm⟩
    exact congrArg (Prod.mk i) ((h.isEmbeddedTubeFamily.isOpenEmbedding i).injective e)
  let H : M.carrier → ℝ := Function.extend T (fun z => H₀ z.2) 1
  have hH : ∀ i p, H (t i p) = H₀ p := fun i p => hTi.extend_apply _ _ (i, p)
  have hH' : ∀ y ∉ ⋃ i, range (t i), H y = 1 := fun y hy => by
    refine Function.extend_apply' _ _ _ ?_
    rintro ⟨z, rfl⟩
    exact hy (mem_iUnion.2 ⟨z.1, z.2, rfl⟩)
  have hzero : ∀ y, H y = 0 ↔ ∃ i p, ‖p.2‖ = 1 ∧ t i p = y := fun y => by
    by_cases hy : y ∈ ⋃ i, range (t i)
    · obtain ⟨i, p, rfl⟩ := mem_iUnion.1 hy
      rw [hH, hσzero, sub_eq_zero, sq_eq_one_iff,
        or_iff_left (by linarith [norm_nonneg p.2] : ‖p.2‖ ≠ -1)]
      exact ⟨fun hp => ⟨i, p, hp, rfl⟩, fun ⟨j, q, hq, e⟩ => by
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (@hTi (j, q) (i, p) e)
        exact hq⟩
    · rw [hH' y hy]
      exact iff_of_false one_ne_zero fun ⟨i, p, _, hp⟩ => hy (mem_iUnion.2 ⟨i, p, hp⟩)
  have hH₀s : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞ H₀ :=
    hσ.contMDiff.comp (((contDiff_norm_sq ℝ).sub contDiff_const).contMDiff.comp contMDiff_snd)
  have hsmooth : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H := fun y => by
    by_cases hy : y ∈ ⋃ i, range (t i)
    · obtain ⟨i, p, rfl⟩ := mem_iUnion.1 hy
      obtain ⟨Φ, hp, hΦ⟩ := (h.tube i).isLocalDiffeomorph p
      refine ((hH₀s.contMDiffAt).comp (t i p) (Φ.contMDiffOn_invFun.contMDiffAt
        (Φ.open_target.mem_nhds ((hΦ hp).symm ▸ Φ.map_source hp)))).congr_of_eventuallyEq ?_
      filter_upwards [Φ.open_target.mem_nhds ((hΦ hp).symm ▸ Φ.map_source hp)] with z hz
      have e : t i (Φ.invFun z) = z := (hΦ (Φ.map_target hz)).trans (Φ.right_inv hz)
      conv_lhs => rw [← e, hH]
      rfl
    · refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      have hK : IsClosed (⋃ i, t i '' {p | ‖p.2‖ ≤ 2}) := by
        refine isClosed_iUnion_of_finite fun i => (IsCompact.image ?_
          (h.tube i).isLocalDiffeomorph.contMDiff.continuous).isClosed
        rw [show {p : Circle × ℂ | ‖p.2‖ ≤ 2} = univ ×ˢ closedBall 0 2 by ext p; simp]
        exact isCompact_univ.prod (isCompact_closedBall _ _)
      have hyK : y ∈ (⋃ i, t i '' {p | ‖p.2‖ ≤ 2})ᶜ := fun hm => by
        obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 hm
        exact hy (mem_iUnion.2 ⟨i, p, hp⟩)
      filter_upwards [hK.isOpen_compl.mem_nhds hyK] with z hz
      by_cases hzr : z ∈ ⋃ i, range (t i)
      · obtain ⟨i, q, rfl⟩ := mem_iUnion.1 hzr
        have : 2 < ‖q.2‖ := not_le.1 fun hq => hz (mem_iUnion.2 ⟨i, q, hq, rfl⟩)
        rw [hH, show H₀ q = 1 from hσ1 _ (by nlinarith)]
      · exact hH' z hzr
  have hset : {y | 0 ≤ H y} = (⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ := by
    ext y
    by_cases hy : y ∈ ⋃ i, range (t i)
    · obtain ⟨i, p, rfl⟩ := mem_iUnion.1 hy
      rw [mem_ofPred_eq, hH, hσnn, sub_nonneg, one_le_sq_iff₀ (norm_nonneg _), mem_compl_iff]
      exact ⟨fun hp => h.notMem_image_open_unit hp,
        fun hn => not_lt.1 fun hp => hn (mem_iUnion.2 ⟨i, p, hp, rfl⟩)⟩
    · rw [mem_ofPred_eq, hH' y hy]
      exact iff_of_true zero_le_one fun hm => by
        obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 hm
        exact hy (mem_iUnion.2 ⟨i, p, hp⟩)
  refine ⟨H, ⟨hsmooth, fun y hy hd0 => ?_, ?_⟩, hset, hzero⟩
  · obtain ⟨i, p, hp, rfl⟩ := (hzero y).1 hy
    let c : ℝ → M.carrier := fun s => t i (p.1, (1 + s) • p.2)
    have hc0 : c 0 = t i p := by simp [c]
    have hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) c 0 :=
      ((h.tube i).isLocalDiffeomorph.contMDiff.comp (contMDiff_const.prodMk
        ((contDiff_const.add contDiff_id).smul contDiff_const).contMDiff)).mdifferentiableAt
        (by simp)
    have hder : HasDerivAt (fun s : ℝ => (1 + s) ^ 2 - 1) 2 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).sub_const 1
    have hev : (fun s => H (c s)) =ᶠ[𝓝 0] fun s => (1 + s) ^ 2 - 1 := by
      have : ∀ᶠ s in 𝓝 (0 : ℝ), |(1 + s) ^ 2 - 1| < 1 / 2 :=
        ((show Continuous fun s : ℝ => |(1 + s) ^ 2 - 1| by fun_prop).tendsto 0).eventually_lt_const
          (by norm_num)
      filter_upwards [this] with s hs
      show H (t i _) = _
      rw [hH]
      simp only [H₀, norm_smul, hp, mul_one, Real.norm_eq_abs, sq_abs]
      exact hσid _ hs.le
    have hfd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) H (c 0) := hsmooth.mdifferentiableAt (by simp)
    have hcomp := (hfd.hasMFDerivAt.comp 0 hc.hasMFDerivAt).congr_of_eventuallyEq hev.symm
    have h0 := DFunLike.congr_fun
      (hasMFDerivAt_unique hcomp hder.hasFDerivAt.hasMFDerivAt) (1 : ℝ)
    have hd' : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H (c 0) = 0 := by rw [hc0]; exact hd0
    rw [hd'] at h0
    have h2 : (0 : ℝ) = ContinuousLinearMap.toSpanSingleton ℝ (2 : ℝ) (1 : ℝ) := h0
    rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h2
    norm_num at h2
  · exact (isClosed_le continuous_const hsmooth.continuous).isCompact

/-- The exterior of framed tubes in a closed oriented 3-manifold is a compact oriented smooth
manifold with boundary the tori, smoothly and positively included. -/
theorem exists_oriented_exterior (h : IsFramedLinkTubes M.orientation t) :
    CompactSpace ↥(⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ ∧
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 3) ↥(⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ)
      (_ : IsManifold (𝓡∂ 3) ∞ ↥(⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ)
      (o : ManifoldOrientation (𝓡∂ 3) ↥(⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ),
      ContMDiff (𝓡∂ 3) (𝓡 3) ∞
          (Subtype.val : ↥(⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ → M.carrier) ∧
      IsOrientationPreserving o M.orientation Subtype.val ∧
      ∀ x : ↥(⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ,
        x ∈ (𝓡∂ 3).boundary ↥(⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ ↔
          ∃ i p, ‖p.2‖ = 1 ∧ t i p = x.1 := by
  obtain ⟨H, hside, hset, hzero⟩ := h.exists_sideLevel
  generalize (⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ = X at hset ⊢
  subst hset
  obtain ⟨cs, hM, hval, hbd, hinv⟩ := hside.exists_sideManifold
  have hbij : ∀ x : {x // 0 ≤ H x}, Bijective
      (differential (𝓡∂ 3) (𝓡 3) (Subtype.val : {x // 0 ≤ H x} → M.carrier) x) := fun x => by
    let r : M.carrier → {x // 0 ≤ H x} := fun y => if hy : 0 ≤ H y then ⟨y, hy⟩ else x
    have hr : ∀ y : {x // 0 ≤ H x}, r y = y := fun y => dif_pos y.2
    have hd := ((hinv r hr).mdifferentiableOn (by simp) x x.2).hasMFDerivWithinAt.comp x
      (hval.mdifferentiableAt (by simp) (x := x)).hasMFDerivAt.hasMFDerivWithinAt (s := univ)
      fun y _ => y.2
    have hid : HasMFDerivAt (𝓡∂ 3) (𝓡∂ 3) (r ∘ Subtype.val) x
        (ContinuousLinearMap.id ℝ (TangentSpace (𝓡∂ 3) x)) :=
      (hasMFDerivAt_id x).congr_of_eventuallyEq (Eventually.of_forall hr)
    have he := hasMFDerivAt_unique (hasMFDerivWithinAt_univ.1 hd) hid
    have hinj : Injective
        (differential (𝓡∂ 3) (𝓡 3) (Subtype.val : {x // 0 ≤ H x} → M.carrier) x) :=
      Function.LeftInverse.injective fun v => DFunLike.congr_fun he v
    exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  let _ : ChartedSpace (EuclideanHalfSpace 3) ↥{y | 0 ≤ H y} := cs
  have : IsManifold (𝓡∂ 3) ∞ ↥{y | 0 ≤ H y} := hM
  refine ⟨isCompact_iff_compactSpace.1 hside.isCompact, cs, hM,
    M.orientation.comap Subtype.val (hval.of_le (by simp)) hbij, hval,
    M.orientation.isOrientationPreserving_comap _ _ _, fun x => ?_⟩
  have hb : (𝓡∂ 3).boundary {x // 0 ≤ H x} = {x : {x // 0 ≤ H x} | H x.1 = 0} :=
    (manifoldBoundary_eq_boundary (M := {x // 0 ≤ H x})).symm.trans hbd
  exact (Set.ext_iff.1 hb x).trans (hzero x.1)

/-- What lies outside the open unit discs of framed tubes in a closed oriented 3-manifold is a
triangulated manifold with boundary the tori. -/
theorem isTopologicalManifoldWithBoundary_exterior (h : IsFramedLinkTubes M.orientation t) :
    IsTopologicalManifoldWithBoundary 3 ↥(⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ ∧
    Nonempty (GluedTriangulation ↥(⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ) ∧
    manifoldBoundary 3 ↥(⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ =
      {x | ∃ i p, ‖p.2‖ = 1 ∧ t i p = x.1} := by
  obtain ⟨hc, cs, hM, o, -, -, hbd⟩ := h.exists_oriented_exterior
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3)
    ↥(⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ
  refine ⟨isTopologicalManifoldWithBoundary_of_chartedSpace, nonempty_gluedTriangulation _, ?_⟩
  rw [manifoldBoundary_eq_boundary]
  exact Set.ext hbd

/-- The circle times what lies outside the closed unit disc has Euler characteristic zero. -/
theorem hasEulerChar_circle_prod_outside :
    HasEulerChar ↥{p : Circle × ℂ | 1 < ‖p.2‖} 0 := by
  refine hasEulerChar_circle_prod_punctured.of_homeomorph
    { toFun := fun p => ⟨(p.1.1, ((1 + ‖p.1.2‖⁻¹ : ℝ) : ℂ) * p.1.2), ?_⟩
      invFun := fun p => ⟨(p.1.1, ((1 - ‖p.1.2‖⁻¹ : ℝ) : ℂ) * p.1.2), trivial, ?_⟩
      left_inv := fun p => ?_
      right_inv := fun p => ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · have hn : 0 < ‖p.1.2‖ := norm_pos_iff.2 p.2.2
    show 1 < ‖((1 + ‖p.1.2‖⁻¹ : ℝ) : ℂ) * p.1.2‖
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), add_mul, one_mul,
      inv_mul_cancel₀ hn.ne']
    linarith
  · have hn : 1 < ‖p.1.2‖ := p.2
    have : 0 < 1 - ‖p.1.2‖⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hn)
    exact mul_ne_zero (by exact_mod_cast this.ne') (norm_pos_iff.1 (one_pos.trans hn))
  · have hn : 0 < ‖p.1.2‖ := norm_pos_iff.2 p.2.2
    refine Subtype.ext (Prod.ext rfl ?_)
    show _ * (_ * p.1.2) = p.1.2
    rw [← mul_assoc, ← Complex.ofReal_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    have : (1 - ((1 + ‖p.1.2‖⁻¹) * ‖p.1.2‖)⁻¹) * (1 + ‖p.1.2‖⁻¹) = 1 := by field_simp; ring
    rw [this, Complex.ofReal_one, one_mul]
  · have hn : 1 < ‖p.1.2‖ := p.2
    have h1 : 0 < 1 - ‖p.1.2‖⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hn)
    refine Subtype.ext (Prod.ext rfl ?_)
    show _ * (_ * p.1.2) = p.1.2
    rw [← mul_assoc, ← Complex.ofReal_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg h1.le]
    have hm : (1 - ‖p.1.2‖⁻¹) * ‖p.1.2‖ = ‖p.1.2‖ - 1 := by field_simp
    rw [hm]
    have : (1 + (‖p.1.2‖ - 1)⁻¹) * (1 - ‖p.1.2‖⁻¹) = 1 := by
      have : ‖p.1.2‖ - 1 ≠ 0 := (sub_pos.2 hn).ne'
      field_simp
      ring
    rw [this, Complex.ofReal_one, one_mul]
  · refine Continuous.subtype_mk (continuous_subtype_val.fst.prodMk
      ((Complex.continuous_ofReal.comp (continuous_const.add ?_)).mul
        continuous_subtype_val.snd)) _
    exact (continuous_norm.comp continuous_subtype_val.snd).inv₀
      fun p => norm_ne_zero_iff.2 p.2.2
  · refine Continuous.subtype_mk (continuous_subtype_val.fst.prodMk
      ((Complex.continuous_ofReal.comp (continuous_const.sub ?_)).mul
        continuous_subtype_val.snd)) _
    exact (continuous_norm.comp continuous_subtype_val.snd).inv₀
      fun p => (one_pos.trans (show 1 < ‖p.1.2‖ from p.2)).ne'

/-- **The exterior of framed tubes has the Euler characteristic of the manifold.** -/
theorem eulerCharacteristic_exterior (h : IsFramedLinkTubes M.orientation t) :
    eulerCharacteristic ↥(⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ = eulerCharacteristic M.carrier := by
  obtain ⟨hman, ⟨T⟩, hbd⟩ := h.isTopologicalManifoldWithBoundary_exterior
  have := h.exists_oriented_exterior.1
  obtain ⟨χ, hχ⟩ := T.exists_hasEulerChar
  obtain ⟨eq⟩ := hman.nonempty_homotopyEquiv_manifoldInterior
  have hopen := fun i => h.isEmbeddedTubeFamily.isOpenEmbedding i
  set U : Set M.carrier := (⋃ i, t i '' {p | ‖p.2‖ ≤ 1})ᶜ
  have hsub : U ⊆ (⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ := fun y hy hm => hy (by
    obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hm
    exact mem_iUnion.2 ⟨i, p, (show ‖p.2‖ < 1 from hp).le, rfl⟩)
  have hint : manifoldInterior 3 ↥(⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ = Subtype.val ⁻¹' U := by
    rw [show manifoldInterior 3 ↥(⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ =
      (manifoldBoundary 3 ↥(⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ)ᶜ from (compl_compl _).symm, hbd]
    ext x
    simp only [U, mem_compl_iff, mem_preimage, mem_ofPred_eq, mem_iUnion, mem_image]
    refine not_congr ⟨fun ⟨i, p, hp, e⟩ => ⟨i, p, hp.le, e⟩, fun ⟨i, p, hp, e⟩ =>
      ⟨i, p, hp.eq_or_lt.resolve_right fun hlt => x.2 (mem_iUnion.2 ⟨i, p, hlt, e⟩), e⟩⟩
  have hU : HasEulerChar U χ := by
    refine ((hχ.of_homotopyEquiv eq.symm).of_homeomorph (Homeomorph.setCongr hint)).of_homeomorph
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun y => ⟨⟨y.1, hsub y.2⟩, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
  have hUo : IsOpen U := by
    refine (isClosed_iUnion_of_finite fun i => (IsCompact.image ?_
      (hopen i).continuous).isClosed).isOpen_compl
    rw [show {p : Circle × ℂ | ‖p.2‖ ≤ 1} = univ ×ˢ closedBall 0 1 by ext p; simp]
    exact isCompact_univ.prod (isCompact_closedBall _ _)
  have hV : HasEulerChar ↥(⋃ i, range (t i)) 0 := by
    have hu := HasEulerChar.iUnion_finset (fun i => range (t i)) (fun i => (hopen i).isOpen_range)
      h.disjoint (a := 0) (fun i => (hasEulerChar_circle.prod_contractible (Y := ℂ)).of_homeomorph
        (hopen i).isEmbedding.toHomeomorph) Finset.univ
    simp only [mul_zero] at hu
    exact hu.of_homeomorph (Homeomorph.setCongr (by simp))
  have hI : HasEulerChar ↥(U ∩ ⋃ i, range (t i)) 0 := by
    have hpart : ∀ i, t i '' {p | 1 < ‖p.2‖} = U ∩ range (t i) := fun i => by
      ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        refine ⟨fun hm => ?_, mem_range_self _⟩
        obtain ⟨j, q, hq, e⟩ := mem_iUnion.1 hm
        obtain rfl : j = i := by
          by_contra hne
          exact disjoint_left.1 (h.disjoint hne) ⟨q, rfl⟩ ⟨p, e.symm⟩
        obtain rfl := (hopen j).injective e
        exact (show ‖q.2‖ ≤ 1 from hq).not_gt (show 1 < ‖q.2‖ from hp)
      · rintro ⟨hy, p, rfl⟩
        exact ⟨p, show 1 < ‖p.2‖ from not_le.1 fun hp => hy (mem_iUnion.2 ⟨i, p, hp, rfl⟩), rfl⟩
    have hu := HasEulerChar.iUnion_finset (fun i => U ∩ range (t i))
      (fun i => hUo.inter (hopen i).isOpen_range)
      (fun _ _ hij => (h.disjoint hij).mono inter_subset_right inter_subset_right) (a := 0)
      (fun i => (hasEulerChar_circle_prod_outside.of_homeomorph
        ((hopen i).isEmbedding.comp IsEmbedding.subtypeVal).toHomeomorph).of_homeomorph
          (Homeomorph.setCongr (by
            rw [range_comp, Subtype.range_coe_subtype, ← hpart]
            rfl))) Finset.univ
    simp only [mul_zero] at hu
    exact hu.of_homeomorph (Homeomorph.setCongr (by simp [inter_iUnion]))
  have hcover : U ∪ ⋃ i, range (t i) = univ := eq_univ_of_forall fun y => by
    by_cases hy : y ∈ U
    · exact Or.inl hy
    · obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 (not_not.1 hy)
      exact Or.inr (mem_iUnion.2 ⟨i, p, hp⟩)
  rw [hχ.eulerCharacteristic_eq, (hU.of_cover hUo (isOpen_iUnion fun i => (hopen i).isOpen_range)
    hcover hV hI).eulerCharacteristic_eq, add_zero, sub_zero]

end IsFramedLinkTubes

end Canon

end
