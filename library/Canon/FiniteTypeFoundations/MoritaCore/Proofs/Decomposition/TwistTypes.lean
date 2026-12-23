import Canon.Bridge.Proofs.Surface.CappingModel
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.FiniteTypeFoundations.MoritaDecomposition.TwistAnnulus
import Canon.Lemmas.FiniteTypeFoundations.MoritaDecomposition.TwistPaths
import Canon.Lemmas.Skein.FiniteGeneration.ModelTransfer
import Canon.Lemmas.Surface.FiniteOrderSimple.SeparatingSides
import Canon.Lemmas.Surface.InteriorType
import Mathlib.Topology.TietzeExtension

/-!
# The two sides of a band with a height

On a surface with one boundary circle let a band have a height which is at most `0` on the
boundary.  The part of height at least `1 / 6` is a surface with one boundary circle and the part
of height at most `1 / 6` one with two, the genera adding up to that of the surface: in the capped
surface these are the sides of the annulus, the second less the capping disc.

## Main results

* `FiniteTypeFoundations.BandTwist.exists_types_of_height`: the types of the sides.
-/

open Set Metric Topology Function Surface
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.BandTwist

/-- The radial contraction of the plane into the disc of radius `1 + δ`, the identity on the unit
disc. -/
def radialContraction (δ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ((1 + δ * (1 - (max 1 ‖v‖)⁻¹)) / max 1 ‖v‖) • v

/-- The contraction fixes the unit disc. -/
theorem radialContraction_of_norm_le {δ : ℝ} {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ ≤ 1) :
    radialContraction δ v = v := by
  simp [radialContraction, max_eq_left hv]

/-- The norm of a contracted point outside the unit disc. -/
theorem norm_radialContraction {δ : ℝ} (hδ : 0 < δ) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : 1 ≤ ‖v‖) : ‖radialContraction δ v‖ = 1 + δ * (1 - ‖v‖⁻¹) := by
  have h1 : ‖v‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hv
  have h2 : 0 ≤ δ * (1 - ‖v‖⁻¹) := mul_nonneg hδ.le (by linarith)
  rw [radialContraction, max_eq_right hv, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), div_mul_cancel₀]
  linarith

/-- The contraction is an open embedding. -/
theorem isOpenEmbedding_radialContraction {δ : ℝ} (hδ : 0 < δ) :
    IsOpenEmbedding (radialContraction δ) := by
  have hm : Continuous fun v : EuclideanSpace ℝ (Fin 2) => max 1 ‖v‖ :=
    continuous_const.max continuous_norm
  have hne : ∀ v : EuclideanSpace ℝ (Fin 2), max 1 ‖v‖ ≠ 0 := fun v =>
    (zero_lt_one.trans_le (le_max_left _ _)).ne'
  have hc : Continuous (radialContraction δ) :=
    (((continuous_const.add (continuous_const.mul (continuous_const.sub (hm.inv₀ hne)))).div hm
      hne)).smul continuous_id
  have hinj : Injective (radialContraction δ) := by
    intro v w h
    have hn : max 1 ‖v‖ = max 1 ‖w‖ := by
      have hv' := congrArg norm h
      rcases le_or_gt ‖v‖ 1 with hv | hv <;> rcases le_or_gt ‖w‖ 1 with hw | hw
      · rw [max_eq_left hv, max_eq_left hw]
      · rw [radialContraction_of_norm_le hv, norm_radialContraction hδ hw.le] at hv'
        have : ‖w‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hw
        nlinarith
      · rw [radialContraction_of_norm_le hw, norm_radialContraction hδ hv.le] at hv'
        have : ‖v‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hv
        nlinarith
      · rw [norm_radialContraction hδ hv.le, norm_radialContraction hδ hw.le] at hv'
        have : ‖v‖⁻¹ = ‖w‖⁻¹ := by
          by_contra hne'
          exact hne' (by linarith [mul_left_cancel₀ hδ.ne' (by linarith : δ * (1 - ‖v‖⁻¹) =
            δ * (1 - ‖w‖⁻¹))])
        rw [inv_inj.1 this]
    simp only [radialContraction, hn] at h
    have h1 : (max 1 ‖w‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_max_left _ _)
    have h2 : 0 ≤ δ * (1 - (max 1 ‖w‖)⁻¹) := mul_nonneg hδ.le (by linarith)
    exact smul_right_injective _ (div_ne_zero (by linarith) (hne w)) h
  exact .of_continuous_injective_isOpenMap hc hinj fun U hU =>
    Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl hU hc.continuousOn hinj.injOn

/-- The contraction has image in the disc of radius `1 + δ`. -/
theorem norm_radialContraction_lt {δ : ℝ} (hδ : 0 < δ) (v : EuclideanSpace ℝ (Fin 2)) :
    ‖radialContraction δ v‖ < 1 + δ := by
  rcases le_or_gt ‖v‖ 1 with hv | hv
  · rw [radialContraction_of_norm_le hv]
    linarith
  · rw [norm_radialContraction hδ hv.le]
    have : 0 < ‖v‖⁻¹ := inv_pos.2 (zero_lt_one.trans hv)
    nlinarith

/-- The contraction keeps the open unit disc. -/
theorem image_ball_radialContraction (δ : ℝ) :
    radialContraction δ '' ball 0 1 = ball 0 1 :=
  EqOn.image_eq_self fun _ hv => radialContraction_of_norm_le (mem_ball_zero_iff.1 hv).le

/-- A piece with one boundary circle, off which it is open in a closed surface, is connected
without the circle. -/
theorem isConnected_diff_circle {M : Type*} [TopologicalSpace M] (hM : ∀ x : M, IsPlanarAt x)
    {A K : Set M} {k : ℕ} (hA : IsOfType ↥A k 1 0) (hopen : IsOpen (A \ K))
    (hp : ∀ x : ↥A, (x : M) ∈ K → ¬ IsPlanarAt x) : IsConnected (A \ K) := by
  have : ConnectedSpace {x : ↥A // IsPlanarAt x} := hA.setOf_isPlanarAt.connectedSpace
  have hrange : A \ K = range fun x : {x : ↥A // IsPlanarAt x} => ((x : ↥A) : M) := by
    ext y
    constructor
    · intro hy
      refine ⟨⟨⟨y, hy.1⟩, ?_⟩, rfl⟩
      exact (hM y).of_mem_interior (interior_maximal sdiff_subset hopen hy)
    · rintro ⟨x, rfl⟩
      exact ⟨x.1.2, fun h => hp _ h x.2⟩
  rw [hrange]
  exact isConnected_range (continuous_subtype_val.comp continuous_subtype_val)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {g : ℕ}

/-- **The types of the two sides.** -/
theorem exists_types_of_height (o : Manifold.Orientation (𝓡∂ 2) S) (hS : IsOfType S g 1 0)
    {b : Circle × Icc (0 : ℝ) 1 → S} {h : S → ℝ} (hb : IsHeight b h)
    (hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ b)
    (hbij : ∀ p, Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) b p))
    (hbd : ∀ x ∈ (𝓡∂ 2).boundary S, h x ≤ 0) :
    ∃ n k : ℕ, g = n + k ∧ IsOfType ↥{x | 1 / 6 ≤ h x} n 1 0 ∧
      IsOfType ↥{x | h x ≤ 1 / 6} k 2 0 := by
  have := hS.compactSpace
  -- the closed surface
  have hX := isOfType_of_homeomorph_standard
    (nonempty_homeomorph_closedModel_standard g).some
  obtain ⟨M, _, _, _, oM, Φ, hM, -⟩ :=
    Skein.exists_halfSpace_model (QuantumRep.closedModelOrientation g) hX
  have := hM.boundarylessManifold (𝓡∂ 2)
  have := hM.compactSpace
  have := hM.connectedSpace
  have := hM.t2Space
  obtain ⟨z₀⟩ := hX.connectedSpace.toNonempty
  obtain ⟨ι, e, hι, hιi, hιd, -, he, -, hrange, hbdι⟩ :=
    QuantumRep.exists_capping_closedModel o hS (fun _ : Fin 1 => z₀)
      (fun i j _ => Subsingleton.elim i j) (fun _ => univ) fun _ => ⟨isOpen_univ, mem_univ _⟩
  let K : S → M := Φ ∘ ι
  let dM : EuclideanSpace ℝ (Fin 2) → M := Φ ∘ e 0
  have hKc : Continuous K := Φ.continuous.comp hι.continuous
  have hKi : Injective K := Φ.injective.comp hιi
  have hK : IsClosedEmbedding K := hKc.isClosedEmbedding hKi
  have hd : IsOpenEmbedding dM := Φ.toHomeomorph.isOpenEmbedding.comp
    (.of_continuous_injective_isOpenMap (he 0).1.continuous (he 0).2.1
      (Manifold.isOpenMap_of_bijective_mfderiv ((he 0).1.of_le (by simp)) (he 0).2.2.1))
  have hKr : range K = (dM '' ball 0 1)ᶜ := by
    rw [range_comp, hrange, iUnion_eq_const fun i => by rw [Subsingleton.elim i 0],
      show dM '' ball 0 1 = Φ '' (e 0 '' ball 0 1) from image_comp _ _ _]
    exact image_compl_eq Φ.bijective
  -- the height on the closed surface
  obtain ⟨h₁, hh₁⟩ := ContinuousMap.exists_extension hK ⟨h, hb.continuous⟩
  have hh : ∀ x, h₁ (K x) = h x := fun x => DFunLike.congr_fun hh₁ x
  have hsphere : ∀ v ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, h₁ (dM v) ≤ 0 := fun v hv => by
    have hmem : e 0 v ∈ ι '' (𝓡∂ 2).boundary S := by
      rw [hbdι]
      exact mem_iUnion.2 ⟨0, v, hv, rfl⟩
    obtain ⟨x, hx, hxv⟩ := hmem
    rw [show dM v = K x from (congrArg Φ hxv).symm, hh]
    exact hbd x hx
  let D := dM '' closedBall 0 1
  have hDc : IsClosed D := ((isCompact_closedBall _ _).image hd.continuous).isClosed
  classical
  let hX' : M → ℝ := fun y => if y ∈ D then min (h₁ y) 0 else h₁ y
  have hXc : Continuous hX' := by
    refine continuous_if (fun y hy => ?_) ((h₁.continuous.min continuous_const).continuousOn)
      h₁.continuous.continuousOn
    have hy' : y ∈ frontier (dM '' closedBall 0 1) := hy
    have hyD : y ∈ D := hDc.frontier_subset hy'
    obtain ⟨v, hv, rfl⟩ := hyD
    refine min_eq_left (hsphere v (mem_sphere_zero_iff_norm.2
      (le_antisymm (mem_closedBall_zero_iff.1 hv) (not_lt.1 fun hlt => hy'.2 ?_))))
    exact interior_mono (image_mono ball_subset_closedBall)
      ((hd.isOpenMap _ isOpen_ball).interior_eq.symm ▸
        mem_image_of_mem dM (mem_ball_zero_iff.2 hlt))
  have hXK : ∀ x, hX' (K x) = h x := fun x => by
    change (if _ then _ else _) = _
    split_ifs with hx
    · obtain ⟨v, hv, hvx⟩ := hx
      rw [hh, min_eq_left]
      have hv1 : ‖v‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 hv) (not_lt.1 fun hlt =>
        (hKr.subset (mem_range_self x)) ⟨v, mem_ball_zero_iff.2 hlt, hvx⟩)
      rw [← hh, ← hvx]
      exact hsphere v (mem_sphere_zero_iff_norm.2 hv1)
    · exact hh x
  have hXD : ∀ y ∈ D, hX' y ≤ 0 := fun y hy => by
    simp only [hX', if_pos hy]
    exact min_le_right _ _
  have hoff : ∀ y, hX' y = 1 / 6 ∨ 1 / 6 ≤ hX' y → y ∈ range K := fun y hy => by
    rw [hKr]
    intro hyb
    have := hXD y (image_mono ball_subset_closedBall hyb)
    rcases hy with hy | hy <;> linarith
  -- the annulus and its sides
  have hKs : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ K := Φ.contMDiff.comp hι
  have hKd : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) K x) := fun x => by
    rw [mfderiv_comp x (Φ.mdifferentiable (by simp) _) (hι.mdifferentiableAt (by simp))]
    exact ((Φ.isLocalDiffeomorph _).bijective_mfderiv (by simp)).comp (hιd x)
  obtain ⟨U, Ψ, hΨ⟩ := exists_diffeomorph_lowerThird (hK.isEmbedding.comp hb.isEmbedding)
    (hKs.comp hsm) fun p => by
      rw [mfderiv_comp p (hKs.mdifferentiableAt (by simp)) (hsm.mdifferentiableAt (by simp))]
      exact (hKd _).comp (hbij p)
  have hann : ∀ q, FiniteOrderSimple.annulusMap Ψ q = K (b (lowerThird q)) := hΨ
  have hht : ∀ q, hX' (FiniteOrderSimple.annulusMap Ψ q) = lowerHeight q.2 := fun q => by
    rw [hann, hXK, hb.apply_band, lowerThird_snd]
  have hcore : FiniteOrderSimple.core Ψ = {y | hX' y = 1 / 6} := by
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      change hX' _ = _
      rw [hht, show q.2 = 0 from hq]
      simp [lowerHeight]
    · intro hy
      obtain ⟨x, rfl⟩ := hoff y (.inl hy)
      change hX' (K x) = 1 / 6 at hy
      rw [hXK] at hy
      obtain ⟨p, rfl⟩ := hb.mem_range x (by rw [hy]; norm_num)
      rw [hb.apply_band] at hy
      refine ⟨(p.1, 0), rfl, ?_⟩
      rw [hann]
      refine congrArg (K ∘ b) (Prod.ext rfl (Subtype.ext ?_))
      rw [lowerThird_snd, hy]
      simp [lowerHeight]
  have hsep : ¬ IsPreconnected (FiniteOrderSimple.core Ψ)ᶜ := fun hpre => by
    obtain ⟨y, -, hy1, hy2⟩ := hpre (hX' ⁻¹' Iio (1 / 6)) (hX' ⁻¹' Ioi (1 / 6))
      (isOpen_Iio.preimage hXc) (isOpen_Ioi.preimage hXc)
      (fun y hy => by rw [hcore] at hy; exact lt_or_gt_of_ne hy)
      ⟨K (b (1, ⊥)), by rw [hcore]; simp [hXK, hb.apply_band], by simp [hXK, hb.apply_band]⟩
      ⟨K (b (1, ⊤)), by rw [hcore]; simp [hXK, hb.apply_band],
        by simp [hXK, hb.apply_band]; norm_num⟩
    exact lt_asymm (show hX' y < 1 / 6 from hy1) hy2
  obtain ⟨k, n, A, B, hAc, hBc, hcov, hAB, hAU, hBU, hA, hB, hpA, hpB, hg⟩ :=
    FiniteOrderSimple.exists_sides Ψ oM hsep
  have hplanar : ∀ y : M, IsPlanarAt y := FiniteOrderSimple.isPlanarAt_of_boundaryless
  have hsideA : ∀ {A B : Set M} {k : ℕ}, IsClosed B → A ∪ B = univ →
      A ∩ B = FiniteOrderSimple.core Ψ → IsOfType ↥A k 1 0 →
      (∀ x : ↥A, (x : M) ∈ FiniteOrderSimple.core Ψ → ¬ IsPlanarAt x) →
      IsConnected (A \ FiniteOrderSimple.core Ψ) := by
    intro A B k hBc hcov hAB hA hpA
    have hdiff : A \ FiniteOrderSimple.core Ψ = Bᶜ := by
      ext y
      rw [← hAB]
      have := (eq_univ_iff_forall.1 hcov) y
      simp only [mem_sdiff, mem_inter_iff, mem_compl_iff, mem_union] at this ⊢
      tauto
    exact isConnected_diff_circle hplanar hA
      (hdiff ▸ hBc.isOpen_compl) hpA
  have hle : ∀ y ∈ A, hX' y ≤ 1 / 6 := by
    intro y hy
    by_contra hlt
    have hy' : y ∈ A \ FiniteOrderSimple.core Ψ := ⟨hy, fun hc => hlt (hcore ▸ hc :).le⟩
    have hq : FiniteOrderSimple.annulusMap Ψ (1, -1) ∈ A \ FiniteOrderSimple.core Ψ := by
      refine ⟨(hAU _).2 (by norm_num), fun hc => ?_⟩
      rw [hcore, mem_ofPred_eq, hht] at hc
      have h0 := tan_lowerHeight (-1)
      rw [show lowerHeight (-1) = 1 / 6 from hc] at h0
      norm_num at h0
    obtain ⟨z, hz, hz1, hz2⟩ := (hsideA hBc hcov hAB hA hpA).isPreconnected
      (hX' ⁻¹' Iio (1 / 6)) (hX' ⁻¹' Ioi (1 / 6)) (isOpen_Iio.preimage hXc)
      (isOpen_Ioi.preimage hXc)
      (fun z hz => lt_or_gt_of_ne fun hc => hz.2 (hcore ▸ hc))
      ⟨_, hq, lt_of_le_of_ne (by rw [hht]; exact (lowerHeight_le_iff _).2 (by norm_num))
        fun hc => hq.2 (hcore ▸ hc)⟩ ⟨y, hy', not_le.1 hlt⟩
    exact lt_asymm (show hX' z < 1 / 6 from hz1) hz2
  have hge : ∀ y ∈ B, 1 / 6 ≤ hX' y := by
    intro y hy
    by_contra hlt
    have hy' : y ∈ B \ FiniteOrderSimple.core Ψ := ⟨hy, fun hc => hlt (hcore ▸ hc :).ge⟩
    have hq : FiniteOrderSimple.annulusMap Ψ (1, 1) ∈ B \ FiniteOrderSimple.core Ψ := by
      refine ⟨(hBU _).2 (by norm_num), fun hc => ?_⟩
      rw [hcore, mem_ofPred_eq, hht] at hc
      exact absurd ((lowerHeight_le_iff _).1 hc.le) (by norm_num)
    obtain ⟨z, hz, hz1, hz2⟩ := (hsideA hAc (union_comm A B ▸ hcov) (inter_comm A B ▸ hAB) hB
      hpB).isPreconnected
      (hX' ⁻¹' Iio (1 / 6)) (hX' ⁻¹' Ioi (1 / 6)) (isOpen_Iio.preimage hXc)
      (isOpen_Ioi.preimage hXc)
      (fun z hz => lt_or_gt_of_ne fun hc => hz.2 (hcore ▸ hc))
      ⟨y, hy', not_le.1 hlt⟩ ⟨_, hq, by
        change 1 / 6 < hX' _
        rw [hht]
        exact not_le.1 fun hc => absurd ((lowerHeight_le_iff _).1 hc) (by norm_num)⟩
    exact lt_asymm (show hX' z < 1 / 6 from hz1) hz2
  have hAeq : A = {y | hX' y ≤ 1 / 6} := Subset.antisymm hle fun y hy =>
    ((eq_univ_iff_forall.1 hcov) y).elim id fun hyB =>
      (hAB ▸ hcore ▸ (le_antisymm hy (hge y hyB) : y ∈ {y | hX' y = 1 / 6}) : y ∈ A ∩ B).1
  have hBeq : B = {y | 1 / 6 ≤ hX' y} := Subset.antisymm hge fun y hy =>
    ((eq_univ_iff_forall.1 hcov) y).elim
      (fun hyA => (hAB ▸ hcore ▸ (le_antisymm (hle y hyA) hy : y ∈ {y | hX' y = 1 / 6}) :
        y ∈ A ∩ B).2) id
  have hgk : g = k + n := hM.genus_eq_of_punctured hg rfl
  refine ⟨n, k, hgk.trans (add_comm k n), hB.of_homeomorph ?_, ?_⟩
  · -- the side away from the disc
    refine ((hK.isEmbedding.comp IsEmbedding.subtypeVal).toHomeomorph.trans
      (Homeomorph.setCongr ?_)).symm
    ext y
    rw [hBeq]
    constructor
    · rintro ⟨x, rfl⟩
      change 1 / 6 ≤ hX' (K x)
      rw [hXK]
      exact x.2
    · intro hy
      obtain ⟨x, rfl⟩ := hoff y (.inr hy)
      exact ⟨⟨x, show 1 / 6 ≤ h x from hXK x ▸ hy⟩, rfl⟩
  -- the side of the disc, less the disc
  obtain ⟨r, hr, hr'⟩ : ∃ δ : ℝ, 0 < δ ∧
      ball (0 : EuclideanSpace ℝ (Fin 2)) (1 + δ) ⊆ dM ⁻¹' (hX' ⁻¹' Iio (1 / 6)) := by
    obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
      ).exists_thickening_subset_open ((isOpen_Iio.preimage hXc).preimage hd.continuous)
      fun v hv => (hXD _ (mem_image_of_mem dM hv)).trans_lt (by norm_num : (0 : ℝ) < 1 / 6)
    rw [thickening_closedBall hδ zero_le_one, add_comm] at hsub
    exact ⟨δ, hδ, hsub⟩
  have hmem : ∀ v, dM (radialContraction r v) ∈ hX' ⁻¹' Iio (1 / 6) := fun v =>
    hr' (mem_ball_zero_iff.2 (norm_radialContraction_lt hr v))
  let d : EuclideanSpace ℝ (Fin 2) → ↥A := fun v =>
    ⟨dM (radialContraction r v), hAeq ▸ (show hX' _ ≤ 1 / 6 from le_of_lt (hmem v))⟩
  have hd' : IsOpenEmbedding d := by
    refine ⟨(hd.comp (isOpenEmbedding_radialContraction hr)).isEmbedding.codRestrict _ _, ?_⟩
    rw [show range d = Subtype.val ⁻¹' range (dM ∘ radialContraction r) from Set.ext fun y =>
      ⟨fun ⟨v, hv⟩ => ⟨v, congrArg Subtype.val hv⟩, fun ⟨v, hv⟩ => ⟨v, Subtype.ext hv⟩⟩]
    exact (hd.comp (isOpenEmbedding_radialContraction hr)).isOpen_range.preimage
      continuous_subtype_val
  refine (isOfType_compl_disc hA hd').of_homeomorph ?_
  refine ((IsEmbedding.subtypeVal.homeomorphImage _).trans
    (Homeomorph.setCongr ?_)).trans
    ((hK.isEmbedding.comp IsEmbedding.subtypeVal).toHomeomorph).symm
  ext y
  constructor
  · rintro ⟨a, ha, rfl⟩
    have hy : (a : M) ∈ range K := by
      rw [hKr]
      rintro ⟨v, hv, hva⟩
      rw [← image_ball_radialContraction r] at hv
      obtain ⟨w, hw, rfl⟩ := hv
      exact ha ⟨w, hw, Subtype.ext hva⟩
    obtain ⟨x, hx⟩ := hy
    refine ⟨⟨x, ?_⟩, hx⟩
    change h x ≤ 1 / 6
    rw [← hXK, hx]
    exact hle _ a.2
  · rintro ⟨x, rfl⟩
    have hxA : K x ∈ A := by
      rw [hAeq]
      change hX' (K x) ≤ 1 / 6
      rw [hXK]
      exact x.2
    refine ⟨⟨K x, hxA⟩, ?_, rfl⟩
    rintro ⟨v, hv, hvx⟩
    refine hKr.subset (mem_range_self (x : S)) ⟨_, ?_, congrArg Subtype.val hvx⟩
    rw [← image_ball_radialContraction r]
    exact mem_image_of_mem _ hv

end FiniteTypeFoundations.BandTwist
