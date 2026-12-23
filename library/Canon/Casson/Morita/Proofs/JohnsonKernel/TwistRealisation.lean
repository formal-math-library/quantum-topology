/-
Every twist of the first handles is realised by a separating twist of a bordered surface.
-/
import Canon.Bridge.Proofs.Surface.CappingModel
import Canon.Bridge.Proofs.Surface.CurveSmoothing
import Canon.Bridge.Proofs.Surface.DehnLickorish.Transfer
import Canon.Bridge.Proofs.Surface.StandardModel
import Canon.FiniteTypeFoundations.MoritaCore.Proofs.Decomposition.TwistMappingClass
import Canon.Lemmas.FiniteTypeFoundations.MoritaCore.HandleTwist
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Surface.StandardSum
import Canon.Lemmas.Surface.TypeUnion
import Canon.Surface.SeparatingTwist

/-!
# Realisation of the twists of the first handles

The standard closed surface of genus `n + m` has a circle with sides of genus `n` and `m`.  Made
smooth it is the core of a band with a height; a disc in the interior of the lower side gives a
surface with one boundary circle in which the side away from the boundary keeps genus `n`.  In a
frame of the group at the boundary the twist of the band is the twist of the first `n` handles or
its inverse.

## Main results

* `FiniteTypeFoundations.JohnsonKernel.exists_band_sides`: the band on the closed surface;
* `FiniteTypeFoundations.JohnsonKernel.exists_band_side`: the band on the bordered surface;
* `FiniteTypeFoundations.JohnsonKernel.exists_frame_handleTwist`: the twist in a frame.
-/

open Set Metric Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.JohnsonKernel

open BandTwist
open Surface (IsOfType IsPlanarAt circleOrientation)
open Surface.AnnulusExtension (rescale coe_rescale_snd contMDiff_rescale isEmbedding_rescale)

/-- A sub-annulus inside the open annulus has its orientation. -/
theorem preserves_rescale {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1) :
    (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves
      (circleOrientation.prod (Manifold.Orientation.icc 0 1)) (rescale α β) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => α + β * t) β t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul β).const_add α
  intro p
  have hmem : α + β * (p.2 : ℝ) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by nlinarith [p.2.2.1], by nlinarith [p.2.2.2]⟩
  have hval : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) p.2 :=
    (contMDiff_subtypeVal_Icc (n := 1) _).mdifferentiableAt one_ne_zero
  have hproj : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 1) (projIcc (0 : ℝ) 1 zero_le_one)
      (α + β * (p.2 : ℝ)) :=
    ((contMDiffOn_projIcc (n := 1)).contMDiffAt
      (Icc_mem_nhds hmem.1 hmem.2)).mdifferentiableAt one_ne_zero
  have hlin : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => α + β * t) (p.2 : ℝ) :=
    (hd _).differentiableAt.mdifferentiableAt
  have hin : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ)
      ((fun t : ℝ => α + β * t) ∘ (Subtype.val : Icc (0 : ℝ) 1 → ℝ)) p.2 :=
    MDifferentiableAt.comp (g := fun t : ℝ => α + β * t) p.2 hlin hval
  have hlinPres : (Manifold.Orientation.icc 0 1).PreservesAt Manifold.lineOrientation
      ((fun t : ℝ => α + β * t) ∘ (Subtype.val : Icc (0 : ℝ) 1 → ℝ)) p.2 :=
    Manifold.Orientation.PreservesAt.comp (g := fun t : ℝ => α + β * t)
      (Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos (hd _) hβ _)
      (Manifold.Orientation.preserves_subtypeVal_Icc _) hlin hval
  exact Manifold.Orientation.PreservesAt.prodMap (f := id)
    (g := projIcc (0 : ℝ) 1 zero_le_one ∘ (fun t : ℝ => α + β * t) ∘ Subtype.val)
    (Manifold.Orientation.preservesAt_id _ _)
    (Manifold.Orientation.PreservesAt.comp (g := projIcc (0 : ℝ) 1 zero_le_one)
      (Manifold.Orientation.preservesAt_projIcc hmem.1 hmem.2) hlinPres hproj hin)
    mdifferentiableAt_id
    (MDifferentiableAt.comp (g := projIcc (0 : ℝ) 1 zero_le_one) p.2 hproj hin)

/-- **A band between sides of given genera** on the closed model surface. -/
theorem exists_band_sides (n m : ℕ) :
    ∃ (b : Circle × Icc (0 : ℝ) 1 → Canon.HandlebodyProfile.Surface (n + m))
      (h : Canon.HandlebodyProfile.Surface (n + m) → ℝ),
      IsHeight b h ∧ ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡 2) ∞ b ∧
      (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves
        (QuantumRep.closedModelOrientation (n + m)) b ∧
      IsOfType ↥{x | 1 / 2 ≤ h x} n 1 0 := by
  classical
  let X := Canon.HandlebodyProfile.Surface (n + m)
  obtain ⟨H⟩ := Surface.nonempty_homeomorph_closedModel_standard (n + m)
  have hX : IsOfType X (n + m) 0 0 := Surface.isOfType_of_homeomorph_standard H
  have := hX.compactSpace
  have := hX.connectedSpace
  have := hX.t2Space
  have : TopologicalSpace.MetrizableSpace X := Manifold.metrizableSpace (𝓡 2) X
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨L, R, c, -, hLc, hRc, hLR, hc, hci, hcap, -, -, hL, hR⟩ :=
    Surface.exists_cut_standard n m
  obtain ⟨cs, F, -, -, -, hFc⟩ := Surface.exists_isotopy_image_eq_smooth (M := X) isClosed_empty
    (C := range (H.symm ∘ c))
    ⟨H.symm ∘ c, H.symm.isEmbedding.comp (hc.isClosedEmbedding hci).isEmbedding, rfl⟩
    (disjoint_empty _)
  let Φ : Surface.standard (n + m) ≃ₜ X := H.symm.trans (F 1)
  let c' : Circle → X := Φ ∘ c
  have hcs : range c' = cs.range := by
    rw [← hFc, ← range_comp]
    rfl
  have hcap' : Φ '' L ∩ Φ '' R = range c' := by
    rw [← image_inter Φ.injective, hcap, ← range_comp]
  have hcov : Φ '' L ∪ Φ '' R = univ := by
    rw [← image_union, hLR, image_univ_of_surjective Φ.surjective]
  have hplanar : ∀ x : X, IsPlanarAt x := fun x => ⟨chartAt _ x, mem_chart_source _ x⟩
  -- each side less the circle is open and connected
  have hside : ∀ {A B : Set (Surface.standard (n + m))} {k : ℕ}, IsClosed B →
      Φ '' A ∩ Φ '' B = range c' → Φ '' A ∪ Φ '' B = univ → IsOfType ↥A k 1 0 →
      IsOpen (Φ '' A \ range c') ∧ IsConnected (Φ '' A \ range c') := by
    intro A B k hB hi hu hA
    have hdiff : Φ '' A \ range c' = (Φ '' B)ᶜ := by
      ext y
      rw [← hi]
      exact ⟨fun hy h => hy.2 ⟨hy.1, h⟩,
        fun hy => ⟨((eq_univ_iff_forall.1 hu) y).resolve_right hy, fun h => hy h.2⟩⟩
    have hopen : IsOpen (Φ '' A \ range c') := hdiff ▸ (Φ.isClosed_image.2 hB).isOpen_compl
    refine ⟨hopen, isConnected_diff_circle hplanar (hA.of_homeomorph (Φ.image A)) hopen ?_⟩
    rintro ⟨x, hx⟩ ⟨z, rfl⟩
    exact Surface.IsOfType.not_isPlanarAt_of_isOpen_diff hplanar
      (hA.of_homeomorph (Φ.image A)) (Φ.continuous.comp hc) (Φ.injective.comp hci)
      (fun y hy => (hi.symm.subset hy).1) hopen z
  obtain ⟨hLo, hL'⟩ := hside hRc hcap' hcov hL
  obtain ⟨hRo, hR'⟩ := hside hLc (inter_comm _ _ ▸ hcap') (union_comm _ _ ▸ hcov) hR
  have hcompl : (range c')ᶜ = (Φ '' L \ range c') ∪ (Φ '' R \ range c') := by
    rw [← union_sdiff_distrib, hcov, compl_eq_univ_sdiff]
  have hdisj : ∀ y ∈ Φ '' L \ range c', y ∉ Φ '' R \ range c' := fun y hy hy' =>
    hy.2 (hcap' ▸ ⟨hy.1, hy'.1⟩)
  -- the band about the smooth circle
  obtain ⟨e, he, hecore, hepos⟩ := cs.exists_band
    (QuantumRep.closedModelOrientation (n + m)).toOther Canon.Skein.Torus.planeOrientation
  obtain ⟨-, b, f, hb, hsm, hor, -, hcore, -, -, -⟩ := Surface.exists_isDehnTwist_of_band
    (QuantumRep.closedModelOrientation (n + m)) (P := (∅ : Set X)) he hepos (disjoint_empty _)
  replace hcore : b '' {p | (p.2 : ℝ) = 1 / 2} = range c' := by
    rw [hcore, hcs]
    exact congrArg range (funext hecore)
  have hbij := Surface.AnnulusExtension.bijective_mfderiv_of_preserves hor
  obtain ⟨h, hcont, hhb, hrange⟩ := exists_height_of_separating hb hsm hbij (fun hpre => by
    rw [hcore, hcompl] at hpre
    obtain ⟨y, -, hy, hy'⟩ := hpre _ _ hLo hRo subset_rfl
      (hL'.nonempty.mono (subset_inter subset_union_left subset_rfl))
      (hR'.nonempty.mono (subset_inter subset_union_right subset_rfl))
    exact hdisj y hy hy')
  have hmid : ∀ y, h y = 1 / 2 ↔ y ∈ range c' := fun y => by
    rw [← hcore]
    refine ⟨fun hy => ?_, ?_⟩
    · obtain ⟨p, rfl⟩ := hrange y (by rw [hy]; norm_num)
      exact ⟨p, (hhb p).symm.trans hy, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact (hhb p).trans hp
  -- the sign of the height on each side
  have hsign : ∀ {A : Set X}, IsConnected (A \ range c') → ∀ {x y}, x ∈ A \ range c' →
      y ∈ A \ range c' → h x < 1 / 2 → h y < 1 / 2 := by
    intro A hA x y hx hy hlt
    by_contra hge
    obtain ⟨z, hz, hz'⟩ := (hA.isPreconnected.image h hcont.continuousOn).Icc_subset
      (mem_image_of_mem h hx) (mem_image_of_mem h hy)
      (show (1 / 2 : ℝ) ∈ Icc (h x) (h y) from ⟨hlt.le, not_lt.1 hge⟩)
    exact hz.2 ((hmid z).1 hz')
  have hb0 : h (b (1, ⊥)) < 1 / 2 := by rw [hhb]; norm_num [Set.Icc.coe_bot]
  have hb1 : 1 / 2 < h (b (1, ⊤)) := by rw [hhb]; norm_num [Set.Icc.coe_top]
  have hmem0 : b (1, ⊥) ∉ range c' := fun hm => hb0.ne ((hmid _).2 hm)
  have hmem1 : b (1, ⊤) ∉ range c' := fun hm => hb1.ne' ((hmid _).2 hm)
  have hoff : ∀ y, y ∉ range c' → y ∈ Φ '' L \ range c' ∨ y ∈ Φ '' R \ range c' :=
    fun y hy => hcompl.subset hy
  rcases hoff _ hmem1 with h1 | h1
  · -- the side of genus `n` is above
    have h0 : b (1, ⊥) ∈ Φ '' R \ range c' := (hoff _ hmem0).resolve_left fun h0 =>
      lt_asymm hb1 (hsign hL' h0 h1 hb0)
    refine ⟨b, h, ⟨hb, hcont, hhb, hrange⟩, hsm, hor, hL.of_homeomorph ((Φ.image L).trans
      (Homeomorph.setCongr (Subset.antisymm (fun y hy => ?_) fun y hy => ?_)))⟩
    · by_contra hlt
      have hyc : y ∉ range c' := fun hm => hlt ((hmid y).2 hm).ge
      exact lt_asymm hb1 (hsign hL' ⟨hy, hyc⟩ h1 (not_le.1 hlt))
    · by_cases hyc : y ∈ range c'
      · exact (hcap'.symm.subset hyc).1
      · rcases hoff y hyc with hy' | hy'
        · exact hy'.1
        · exact absurd (hsign hR' h0 hy' hb0) (not_lt.2 hy)
  · -- otherwise the band is turned over
    have h0 : b (1, ⊥) ∈ Φ '' L \ range c' := (hoff _ hmem0).resolve_right fun h0 =>
      lt_asymm hb1 (hsign hR' h0 h1 hb0)
    have hturn := annulusHalfTurn_involutive
    let T : Circle × Icc (0 : ℝ) 1 ≃ₜ Circle × Icc (0 : ℝ) 1 :=
      ⟨hturn.toPerm _, contMDiff_annulusHalfTurn.continuous, contMDiff_annulusHalfTurn.continuous⟩
    refine ⟨b ∘ annulusHalfTurn, fun y => 1 - h y,
      ⟨hb.comp T.isEmbedding, continuous_const.sub hcont, fun p => ?_, fun y hy => ?_⟩,
      hsm.comp contMDiff_annulusHalfTurn, fun p => Manifold.Orientation.PreservesAt.comp (hor _)
        (preserves_annulusHalfTurn p) (hsm.mdifferentiableAt (by simp))
        (contMDiff_annulusHalfTurn.mdifferentiableAt (by simp)),
      hL.of_homeomorph ((Φ.image L).trans
        (Homeomorph.setCongr (Subset.antisymm (fun y hy => ?_) fun y hy => ?_)))⟩
    · change 1 - h (b _) = _
      rw [hhb]
      exact sub_sub_cancel 1 _
    · rw [hturn.surjective.range_comp]
      exact hrange y ⟨by linarith [hy.2], by linarith [hy.1]⟩
    · have hle : h y ≤ 1 / 2 := by
        by_contra hgt
        have hyc : y ∉ range c' := fun hm => hgt ((hmid y).2 hm).le
        exact lt_asymm (not_le.1 hgt) (hsign hL' h0 ⟨hy, hyc⟩ hb0)
      show 1 / 2 ≤ 1 - h y
      linarith
    · by_cases hyc : y ∈ range c'
      · exact (hcap'.symm.subset hyc).1
      · rcases hoff y hyc with hy' | hy'
        · exact hy'.1
        · have hlt : h y < 1 / 2 := lt_of_le_of_ne
            (by linarith [show (1 / 2 : ℝ) ≤ 1 - h y from hy]) fun he => hyc ((hmid y).1 he)
          exact absurd (hsign hR' hy' h1 hlt) (lt_asymm hb1)

section Bordered

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- A continuous map into the interior of a surface which is smooth in a surface around it is
smooth. -/
theorem contMDiff_lift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H N] {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X] {ι : S → X}
    (hι : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ ι)
    (hιd : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡 2) ι x)) {b : N → S} (hb : Continuous b)
    (hint : ∀ p, (𝓡∂ 2).IsInteriorPoint (b p)) (hs : ContMDiff I (𝓡 2) ∞ (ι ∘ b)) :
    ContMDiff I (𝓡∂ 2) ∞ b := fun p => by
  obtain ⟨Φ, hp, hΦ⟩ := Surface.AnnulusExtension.isLocalDiffeomorphAt_of_isInteriorPoint hι
    (hint p) (hιd _)
  have hnear : ∀ᶠ q in 𝓝 p, b q ∈ Φ.source :=
    hb.continuousAt.preimage_mem_nhds (Φ.open_source.mem_nhds hp)
  have hΦs : ContMDiffAt I (𝓡 2) ∞ (fun q => Φ (b q)) p :=
    (hs p).congr_of_eventuallyEq (hnear.mono fun q hq => (hΦ hq).symm)
  refine ((Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds (Φ.map_source hp))).comp p
    hΦs).congr_of_eventuallyEq (hnear.mono fun q hq => ?_)
  exact (Φ.left_inv hq).symm

/-- **A band with a side of given genus away from the boundary.** -/
theorem exists_band_side (o : Manifold.Orientation (𝓡∂ 2) S) {n m : ℕ}
    (hS : IsOfType S (n + m) 1 0) :
    ∃ (b : Circle × Icc (0 : ℝ) 1 → S) (h : S → ℝ), IsHeight b h ∧
      ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ b ∧
      (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o b ∧
      (∀ x ∈ (𝓡∂ 2).boundary S, h x ≤ 0) ∧ IsOfType ↥{x | 1 / 6 ≤ h x} n 1 0 := by
  have := hS.compactSpace
  obtain ⟨b₁, h₁, hb, hsm, hor, htype⟩ := exists_band_sides n m
  obtain ⟨ι, e, hι, hιi, hιd, hιo, he, -, hrange, hbd⟩ :=
    QuantumRep.exists_capping_closedModel o hS (fun _ : Fin 1 => b₁ (1, ⊥))
      (Function.injective_of_subsingleton _) (fun _ => {y | h₁ y < 1 / 2}) fun _ =>
        ⟨isOpen_lt hb.continuous continuous_const,
          show h₁ (b₁ (1, ⊥)) < 1 / 2 by rw [hb.apply_band]; norm_num [Set.Icc.coe_bot]⟩
  have hsub : range (e 0) ⊆ {y | h₁ y < 1 / 2} := (he 0).2.2.2.2
  obtain ⟨v, -, hmax⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).exists_isMaxOn
    (nonempty_closedBall.2 zero_le_one) (f := fun v => h₁ (e 0 v))
    (hb.continuous.comp (he 0).1.continuous).continuousOn
  set ε := min (1 / 2) (1 / 2 - h₁ (e 0 v))
  have hε : 0 < ε := lt_min (by norm_num) (sub_pos.2 (hsub (mem_range_self v)))
  have hεv : ε ≤ 1 / 2 - h₁ (e 0 v) := min_le_right _ _
  have hε2 : ε ≤ 1 / 2 := min_le_left _ _
  set α := 1 / 2 - ε / 6 with hαdef
  have hα : 0 < α := by linarith
  have hαε : α + ε < 1 := by linarith
  let b₂ := b₁ ∘ rescale α ε
  have hb₂ : ∀ p, h₁ (b₂ p) = α + ε * p.2 := fun p => by
    show h₁ (b₁ (rescale α ε p)) = _
    rw [hb.apply_band, coe_rescale_snd hα.le hε.le hαε.le]
  have hdisc : ∀ w ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, h₁ (e 0 w) ≤ 1 / 2 - ε :=
    fun w hw => (hmax hw : h₁ (e 0 w) ≤ h₁ (e 0 v)).trans (by linarith)
  have hoff : ∀ y, 1 / 2 - ε < h₁ y → y ∈ range ι ∧ ∀ x ∈ (𝓡∂ 2).boundary S, ι x ≠ y :=
    fun y hy => by
      refine ⟨hrange ▸ ?_, fun x hx hxy => ?_⟩
      · simp only [mem_compl_iff, mem_iUnion, not_exists]
        rintro i ⟨w, hw, rfl⟩
        rw [Subsingleton.elim i 0] at hy
        linarith [hdisc w (ball_subset_closedBall hw)]
      · have := mem_image_of_mem ι hx
        rw [hbd, mem_iUnion] at this
        obtain ⟨i, w, hw, hwx⟩ := this
        rw [Subsingleton.elim i 0] at hwx
        rw [← hxy, ← hwx] at hy
        linarith [hdisc w (sphere_subset_closedBall hw)]
  have hlow : ∀ p, 1 / 2 - ε < h₁ (b₂ p) := fun p => by
    rw [hb₂]
    nlinarith [p.2.2.1]
  choose b hιb using fun p => (hoff _ (hlow p)).1
  have hι' : IsEmbedding ι := (hι.continuous.isClosedEmbedding hιi).isEmbedding
  have hb₂e : IsEmbedding b₂ :=
    hb.isEmbedding.comp (isEmbedding_rescale hα.le hε hαε.le)
  have hcomp : ι ∘ b = b₂ := funext hιb
  have hbe : IsEmbedding b := by
    rw [← hι'.of_comp_iff, hcomp]
    exact hb₂e
  have hb₂s : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡 2) ∞ b₂ :=
    hsm.comp (contMDiff_rescale hα.le hε.le hαε.le)
  have hbs : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ b :=
    contMDiff_lift hι hιd hbe.continuous (fun p => not_not.1 fun hp =>
      (hoff _ (hlow p)).2 (b p) ((ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).2 hp)
        (hιb p)) (hcomp ▸ hb₂s)
  let h : S → ℝ := fun x => (h₁ (ι x) - α) / ε
  refine ⟨b, h, ⟨hbe, (((hb.continuous.comp hι.continuous).sub continuous_const).div_const ε),
    fun p => ?_, fun x hx => ?_⟩, hbs, fun p => ?_, fun x hx => ?_, htype.of_homeomorph ?_⟩
  · show (h₁ (ι (b p)) - α) / ε = _
    rw [hιb, hb₂, add_sub_cancel_left, mul_div_cancel_left₀ _ hε.ne']
  · obtain ⟨hx0, hx1⟩ := hx
    rw [le_div_iff₀ hε, zero_mul] at hx0
    rw [div_le_iff₀ hε, one_mul] at hx1
    obtain ⟨⟨z, t⟩, hzt⟩ := hb.mem_range (ι x) ⟨by linarith, by linarith⟩
    have ht : (t : ℝ) = h₁ (ι x) := by rw [← hzt, hb.apply_band]
    obtain ⟨p, hp⟩ := Surface.AnnulusExtension.mem_range_rescale (α := α) hε
      (q := (z, t)) (by show α ≤ (t : ℝ); linarith) (by show (t : ℝ) ≤ α + ε; linarith)
    exact ⟨p, hιi (by rw [hιb]; exact (congrArg b₁ hp).trans hzt)⟩
  · refine Manifold.Orientation.PreservesAt.of_comp_left (g := ι) (hιo _) ?_
      (hι.mdifferentiableAt (by simp)) (hbs.mdifferentiableAt (by simp))
    rw [hcomp]
    exact Manifold.Orientation.PreservesAt.comp (hor _) (preserves_rescale hα hε hαε p)
      (hsm.mdifferentiableAt (by simp))
      ((contMDiff_rescale hα.le hε.le hαε.le).mdifferentiableAt (by simp))
  · have := mem_image_of_mem ι hx
    rw [hbd, mem_iUnion] at this
    obtain ⟨i, w, hw, hwx⟩ := this
    rw [Subsingleton.elim i 0] at hwx
    refine div_nonpos_of_nonpos_of_nonneg ?_ hε.le
    rw [← hwx]
    linarith [hdisc w (sphere_subset_closedBall hw)]
  · refine ((hι'.comp IsEmbedding.subtypeVal).toHomeomorph.trans (Homeomorph.setCongr ?_)).symm
    have key : ∀ x, 1 / 6 ≤ h x ↔ 1 / 2 ≤ h₁ (ι x) := fun x => by
      rw [le_div_iff₀ hε]
      constructor <;> intro <;> linarith
    refine Subset.antisymm ?_ fun y (hy : 1 / 2 ≤ h₁ y) => ?_
    · rintro _ ⟨x, rfl⟩
      exact (key x).1 x.2
    · obtain ⟨x, rfl⟩ := (hoff y (by linarith)).1
      exact ⟨⟨x, (key x).2 hy⟩, rfl⟩

/-- **Every twist of the first handles, or its inverse, is a separating twist in some frame.** -/
theorem exists_frame_handleTwist [T2Space S] (o : Manifold.Orientation (𝓡∂ 2) S) {n m : ℕ}
    (hS : IsOfType S (n + m) 1 0) (γ : C(Circle, S)) (hγi : Injective γ)
    (hγr : range γ = (𝓡∂ 2).boundary S) :
    ∃ (e : FreeGroup (Fin (n + m) ⊕ Fin (n + m)) ≃* FundamentalGroup S (γ 1))
      (f : Surface.diffeoGroup o (∅ : Set S)) (σ : ℤˣ),
      e (Surface.surfaceRelator (n + m)) = FundamentalGroup.circleClass γ ∧
      (QuotientGroup.mk f : Surface.Mod o (∅ : Set S)) ∈ Surface.separatingTwistSubgroup o ∧
      ∀ (hf : (f : S ≃ₜ S) (γ 1) = γ 1) (x : FreeGroup (Fin (n + m) ⊕ Fin (n + m))),
        FundamentalGroup.mapOfEq ((f : S ≃ₜ S) : C(S, S)) hf (e x) =
          e (((MoritaCore.handleTwist n m ^ (σ : ℤ) : Surface.Johnson.wordStabilizer (n + m)) :
            MoritaCore.Aut (n + m)) x) := by
  obtain ⟨b, h, hb, hsm, hor, hbd, htype⟩ := exists_band_side o hS
  have hbij := Surface.AnnulusExtension.bijective_mfderiv_of_preserves hor
  let δA : C(Circle, {x | h x ≤ 1 / 6}) :=
    ⟨fun z => ⟨γ z, (hbd _ (hγr ▸ mem_range_self z)).trans (by norm_num)⟩,
      γ.continuous.subtype_mk _⟩
  obtain ⟨n', k, e, ς, P, hg, hn, heR, -, -, -, htw⟩ := exists_separating_frame o hS hb hsm hbij hbd
    δA (fun z w hzw => hγi (congrArg Subtype.val hzw)) fun z => hγr ▸ mem_range_self z
  obtain rfl : n' = n := hn.genus_unique htype
  obtain rfl : m = k := Nat.add_left_cancel hg
  obtain ⟨f, hfb, hfo⟩ := Surface.AnnulusExtension.exists_twist o hb.isEmbedding.injective hsm
    hbij (disjoint_empty _)
  refine ⟨e, f, -ς, heR, inv_mem_iff.1 (Subgroup.subset_closure ?_), fun hf x => ?_⟩
  · -- the inverse of the twist is a positive twist about the core
    refine ⟨b '' {p | (p.2 : ℝ) = 1 / 2},
      ⟨fun z => b (z, ⟨1 / 2, by norm_num⟩), ?_, ?_⟩, ⟨b (1, ⟨1 / 2, by norm_num⟩),
        ⟨((1 : Circle), (⟨1 / 2, by norm_num⟩ : Icc (0 : ℝ) 1)), rfl, rfl⟩, fun hpre => ?_⟩,
      show Surface.IsDehnTwist o ∅ _ _ from ⟨b, f, hb.isEmbedding, hsm, hor, disjoint_empty _,
        rfl, hfb, hfo, (inv_inv _).symm⟩⟩
    · exact hb.isEmbedding.comp (isEmbedding_prodMkLeft _)
    · ext y
      exact ⟨fun ⟨z, hz⟩ => ⟨(z, ⟨1 / 2, by norm_num⟩), rfl, hz⟩,
        fun ⟨p, hp, hpy⟩ => ⟨p.1, hpy ▸ congrArg b (Prod.ext rfl (Subtype.ext hp.symm))⟩⟩
    · have : ConnectedSpace S := hS.connectedSpace
      rw [PreconnectedSpace.connectedComponent_eq_univ] at hpre
      have hne : ∀ y, h y ≠ 1 / 2 → y ∈ univ \ b '' {p | (p.2 : ℝ) = 1 / 2} := fun y hy =>
        ⟨trivial, fun ⟨p, hp, hpy⟩ => hy (by rw [← hpy, hb.apply_band]; exact hp)⟩
      obtain ⟨y, -, hy1, hy2⟩ := hpre (h ⁻¹' Iio (1 / 2)) (h ⁻¹' Ioi (1 / 2))
        (isOpen_Iio.preimage hb.continuous) (isOpen_Ioi.preimage hb.continuous)
        (fun y hy => lt_or_gt_of_ne (a := h y) fun he => by
          obtain ⟨p, rfl⟩ := hb.mem_range y (by rw [he]; norm_num)
          exact hy.2 ⟨p, (hb.apply_band p).symm.trans he, rfl⟩)
        ⟨b (1, ⊥), hne _ (by rw [hb.apply_band]; norm_num [Set.Icc.coe_bot]),
          by rw [mem_preimage, hb.apply_band]; norm_num [Set.Icc.coe_bot]⟩
        ⟨b (1, ⊤), hne _ (by rw [hb.apply_band]; norm_num [Set.Icc.coe_top]),
          by rw [mem_preimage, hb.apply_band]; norm_num [Set.Icc.coe_top]⟩
      exact lt_asymm (show h y < 1 / 2 from hy1) hy2
  obtain ⟨hfirst, hlast⟩ := htw 1 ((f : S ≃ₜ S) : C(S, S)) (by simpa using hfb) hfo hf
  rw [show ((MoritaCore.handleTwist n' m ^ ((-ς : ℤˣ) : ℤ) :
      Surface.Johnson.wordStabilizer (n' + m)) : MoritaCore.Aut (n' + m)) =
      MoritaCore.addHandlesAut n' m (MulAut.conj (Surface.surfaceRelator n' ^ (-(ς : ℤ)))) by
    rw [Subgroup.coe_zpow, map_zpow MulAut.conj, map_zpow, Units.val_neg]
    rfl]
  refine DFunLike.congr_fun (f := (FundamentalGroup.mapOfEq ((f : S ≃ₜ S) : C(S, S)) hf).comp
      e.toMonoidHom)
    (g := e.toMonoidHom.comp (MoritaCore.addHandlesAut n' m
      (MulAut.conj (Surface.surfaceRelator n' ^ (-(ς : ℤ))))).toMonoidHom)
    (FreeGroup.ext_hom _ _ fun a => ?_) x
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MoritaCore.addHandlesAut_of]
  have hs : -((ς : ℤ) * 1) = -(ς : ℤ) := by ring
  rcases a with j | j <;> refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · have h1 := hfirst (FreeGroup.of (Sum.inl i))
    rw [hs] at h1
    simp only [MoritaCore.addImages, Sum.elim_inl, Fin.addCases_left]
    exact h1
  · have h1 := hlast (FreeGroup.of (Sum.inl i))
    simpa [MoritaCore.addImages] using h1
  · have h1 := hfirst (FreeGroup.of (Sum.inr i))
    rw [hs] at h1
    simp only [MoritaCore.addImages, Sum.elim_inr, Fin.addCases_left]
    exact h1
  · have h1 := hlast (FreeGroup.of (Sum.inr i))
    simpa [MoritaCore.addImages] using h1

end Bordered

end FiniteTypeFoundations.JohnsonKernel

end
