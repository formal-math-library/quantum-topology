/-
Networks of the prescription cleared around their bulk fields.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Clearing
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Prepared
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Reshape
import Canon.DefectTQFT.Proofs.FRS.NormalForm.ShrinkMotion
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.FrameChart

/-!
# Prepared networks exist

Every network of the prescription has the vectors of a prepared one: isotopies of the world sheet
clear the surroundings of all bulk fields at once at the low heights, where they meet the vertical
ribbons only next to their slots, and the squares of the fields are parametrised affinely again.

## Main results

* `DefectTQFT.FRS.exists_prepared`: this.
-/

open CategoryTheory MonoidalCategory MonObj Set Filter DGGPR
open RibbonGraphB (unitSquare level)
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

section

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

/-- New squares which differ from the old ones only at bulk fields keep the shifted boundary. -/
theorem Network.Reshape.isShiftedBoundary_net {N : Network X} (R : N.Reshape)
    {d : X.carrier → ℝ} {π : X.carrier → X.carrier}
    (hR : ∀ c, ((∃ y, N.kind c = .boundaryVertex y) ∨ ∃ b, N.kind c = .boundaryField b) →
      R.square c = N.plaque c)
    (h : N.IsShiftedBoundary d π) : R.net.IsShiftedBoundary d π := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hline : ∀ x, N.IsOnBoundaryLine x → R.net.IsOnBoundaryLine x := fun x hx =>
    hx.imp id fun ⟨c, hc, hm⟩ => ⟨c, hc, (R.image_square c).symm ▸ hm⟩
  refine ⟨fun x hx => hline x (h1 x hx), h2, fun c hc => ?_, fun b x hx => ?_, fun x hx => ?_⟩
  · rw [show R.net.plaque c = N.plaque c from hR c hc]
    exact h3 c hc
  · exact (h4 b x hx).imp id fun ⟨c, hc, hm⟩ => ⟨c, hc, (R.image_square c).symm ▸ hm⟩
  · exact (h5 x ⟨R.shadow_net ▸ hx.1, hx.2⟩).imp (hline x) id

omit [RightRigidCategory C] in
/-- The condition of a plain column sees the curve on the unit interval only. -/
theorem IsPlainColumn.congr {h : X.carrier → ℝ} {b : X.Bulk} {F : BulkFrame X b} {above : Bool}
    {f f' : ℝ → X.carrier × ℝ} {ν ν' : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}
    (hc : IsPlainColumn h F above f ν) (hf : ∀ s ∈ Icc (0 : ℝ) 1, f' s = f s)
    (hν : ∀ s ∈ Icc (0 : ℝ) 1, ν' s = ν s) : IsPlainColumn h F above f' ν' := by
  have hv : ∀ s ∈ Icc (0 : ℝ) 1, curveVelocity f' s = curveVelocity f s := fun s hs =>
    congrArg (fun L => L (1 : ℝ)) (mfderivWithin_congr (I := 𝓘(ℝ, ℝ))
      (I' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (f₁ := f') (f := f) (s := Icc (0 : ℝ) 1) hf (hf s hs))
  obtain ⟨h1, h2, g, hg, hg0, hg1, hpt, hfr⟩ := hc
  refine ⟨(hf 0 (left_mem_Icc.2 zero_le_one)).trans h1, fun s hs => ?_, g, hg, hg0, hg1,
    fun s hs => ?_, fun s hs => ?_⟩
  · rw [hf s (Ioo_subset_Icc_self hs)]
    exact h2 s hs
  · rw [hf s hs]
    exact hpt s hs
  · rw [hν s (Ioo_subset_Icc_self hs), hv s (Ioo_subset_Icc_self hs)]
    exact hfr s hs

omit [RightRigidCategory C] in
/-- The vertical ribbons meet the low heights only next to their ends at the fields. -/
theorem exists_low_height {D : Double X} {b : X.Bulk} {F : BulkFrame X b} {above : Bool}
    {f : ℝ → X.carrier × ℝ} {ν : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hc : IsPlainColumn D.height F above f ν)
    {P : X.carrier → Prop} (hP : ∀ᶠ x in 𝓝 (f 1).1, P x) :
    ∃ m > (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, m ≤ |(f s).2| ∨ ∀ᶠ x in 𝓝 (f s).1, P x := by
  obtain ⟨V, hV, hVo, hV1⟩ := eventually_nhds_iff.1 hP
  set S : Set ℝ := Icc 0 1 ∩ (fun s => (f s).1) ⁻¹' Vᶜ
  have hS : IsCompact S := isCompact_Icc.of_isClosed_subset
    ((continuous_fst.comp_continuousOn hf).preimage_isClosed_of_isClosed isClosed_Icc
      hVo.isClosed_compl) inter_subset_left
  have hpos : ∀ s ∈ S, (0 : ℝ) < |(f s).2| := by
    rintro s ⟨hs, hsV⟩
    rw [abs_pos]
    rcases hs.1.eq_or_lt with rfl | h0
    · rw [hc.start]
      have hint := F.mapsTo_interior (F.rect_subset
        (show ((0, 0) : ℝ × ℝ) ∈ frameRect by norm_num [frameRect]))
      rw [F.map_zero] at hint
      have hh : 0 < D.height (X.bulkPt b) :=
        (D.isBoundaryDefining.nonneg _).lt_of_ne fun e =>
          disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary hint
            ((D.isBoundaryDefining.eq_zero_iff _).1 e.symm)
      exact mul_ne_zero (by cases above <;> simp [columnSide]) (Real.sqrt_ne_zero'.2 hh)
    rcases hs.2.eq_or_lt with rfl | h1
    · exact absurd hV1 hsV
    · exact fun e => by simpa [e] using (hc.side s ⟨h0, h1⟩).1
  obtain ⟨m, hm, hmle⟩ := hS.exists_forall_le'
    ((continuous_abs.comp_continuousOn (continuous_snd.comp_continuousOn hf)).mono
      inter_subset_left) hpos
  refine ⟨m, hm, fun s hs => ?_⟩
  by_cases h : (f s).1 ∈ V
  · exact Or.inr (eventually_nhds_iff.2 ⟨V, hV, hVo, h⟩)
  · exact Or.inl (hmle s ⟨hs, h⟩)

end

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} (Z : RTTheory k θ d)
  {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}

/-- **A network of the prescription is cleared around its bulk fields.** -/
theorem exists_prepared {N : Network X} (hN : N.IsFRS D) :
    ∃ (N' : Network X) (depth : X.carrier → ℝ) (proj : X.carrier → X.carrier)
      (F : ∀ b, BulkFrame X b),
      N'.IsPrepared D depth proj F ∧ HaveEqualVectors Z.map Z.unit D N N' := by
  classical
  obtain ⟨ha, ⟨hplanar, hframe, hleg, Φ, O, hdisj, hΦ⟩, depth, proj, hcol, hshift, hfaces⟩ := hN
  choose cb hcb hcb' using ha.2.1
  choose hO hsub hinj hsm hint hpos h0 hgerm hpl hcl using hΦ
  choose Ψb F place hsupp hdom hfixed hfield hplain hplace hmove hends hrect using fun b =>
    Network.exists_clearing ha hcol hshift (fun r hr => (hplanar r hr).1) (hcb b) (hO b) (hsub b)
      (hinj b) (hsm b) (hint b) (hpos b) (h0 b) (hgerm b) (hpl b (cb b) (hcb b)) (hcl b)
  obtain ⟨Ψ, hΨsupp, hΨ⟩ := Clasper.SupportedIsotopy.exists_disjointUnion Ψb
    fun b b' hne => (hdisj b b' hne).mono (hsupp b) (hsupp b')
  have hagree : ∀ b, ∀ x ∈ Φ b '' O b, ∀ t, Ψ.toFun t x = (Ψb b).toFun t x := fun b x hx t => by
    by_cases h : x ∈ (Ψb b).support
    · exact hΨ b x h t
    rw [(Ψb b).fixed t x h, Ψ.fixed t x]
    rw [hΨsupp, mem_iUnion, not_exists]
    intro b' hb'
    rcases eq_or_ne b' b with rfl | hne
    · exact h hb'
    · exact disjoint_left.1 (hdisj b' b hne) (hsupp b' hb') hx
  have hcolmem : ∀ b above r, N.IsVertical b above r → ∀ s ∈ Icc (0 : ℝ) 1,
      (N.strand r s).1 ∈ Φ b '' O b := fun b above r hr s hs => by
    obtain ⟨g, hg, hg0, hg1, hpt, -⟩ := (hplain b above r hr).profile
    rw [hpt s hs]
    exact hdom b (mem_image_of_mem _ ((F b).rect_subset (segment_mem_frameRect above
      ⟨hg0 ▸ hg (left_mem_Icc.2 zero_le_one) hs hs.1,
        hg1 ▸ hg hs (right_mem_Icc.2 zero_le_one) hs.2⟩)))
  -- one height below the double and below the vertical ribbons away from their slots
  have hlow : ∀ r, ∃ m > (0 : ℝ), ∀ b above, N.IsVertical b above r → ∀ s ∈ Icc (0 : ℝ) 1,
      m ≤ |(N.strand r s).2| ∨ ∀ᶠ x in 𝓝 (N.strand r s).1, ∀ t, Ψ.toFun t x = x := by
    intro r
    by_cases hr : ∃ b above, N.IsVertical b above r
    · obtain ⟨b, above, hr⟩ := hr
      have hopen : IsOpen (Φ b '' O b) :=
        (Clasper.SupportedIsotopy.isOpen_image_of_bijective_mfderiv (I := 𝓡∂ 2) (hO b)
          (fun _ _ => BoundarylessManifold.isInteriorPoint) (hsm b)
          fun q hq => bijective_of_isPositivePair (hpos b q hq)).1
      obtain ⟨m, hm, hmall⟩ := exists_low_height (D := D)
        (N.strand_contMDiffOn r).continuousOn (hplain b above r hr)
        (P := fun x => ∀ t, Ψ.toFun t x = x) (by
          filter_upwards [hfixed b above r hr,
            hopen.mem_nhds (hcolmem b above r hr 1 (right_mem_Icc.2 zero_le_one))] with x hx hxO t
          rw [hagree b x hxO t, hx t])
      exact ⟨m, hm, fun _ _ _ => hmall⟩
    · exact ⟨1, one_pos, fun b above h => absurd ⟨b, above, h⟩ hr⟩
  choose m hm hmle using hlow
  obtain ⟨lo, hlo, hlo_le⟩ := Ψ.isCompact_support.exists_forall_le'
    D.isBoundaryDefining.contMDiff.continuous.continuousOn (a := (0 : ℝ)) fun x hx =>
      (D.isBoundaryDefining.nonneg x).lt_of_ne fun e =>
        disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary (Ψ.support_subset_interior hx)
          ((D.isBoundaryDefining.eq_zero_iff x).1 e.symm)
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < 1 ∧ t < lo ∧ ∀ r, t < m r := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds one_pos),
      nhdsWithin_le_nhds (gt_mem_nhds hlo),
      nhdsWithin_le_nhds (eventually_all.2 fun r => gt_mem_nhds (hm r))]
      with t h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
  obtain ⟨ζ, hζ, hζ1, hζlo, hζm⟩ := hev.exists
  set M := N.slabMotion Ψ (half_pos hζ) (half_lt_self hζ) with hMdef
  have hheight : ∀ x ∈ Ψ.support, ζ ^ 2 < D.height x := fun x hx =>
    lt_of_lt_of_le (by nlinarith) (hlo_le x hx)
  have hzero : heightCutoff (ζ / 2) ζ 0 = 1 :=
    heightCutoff_of_abs_le (half_pos hζ).le (half_lt_self hζ) (by rw [abs_zero]; linarith)
  have hflat : M.IsFlatOnPlanar := by
    refine ⟨fun r hr s hs => ?_, fun r hr s hs v => ?_,
      fun x hx => Ψ.fixed_of_mem_boundary 1 hx⟩
    · have h0' := (hplanar r hr).1 s hs
      refine (slabLift_apply Ψ _ (contDiff_heightCutoff (ζ / 2) ζ) 1 _).trans ?_
      rw [h0', hzero, _root_.one_mul]
      rfl
    · exact mfderiv_slabLift_one Ψ (contDiff_heightCutoff _ _)
        (heightCutoff_eventuallyEq (half_pos hζ).le (half_lt_self hζ)
          (by rw [(hplanar r hr).1 s hs, abs_zero]; exact half_pos hζ)) v
  have hid : ∀ b above r, N.IsVertical b above r → ∀ s ∈ Icc (0 : ℝ) 1,
      (M.toDiffeomorph : X.carrier × ℝ → X.carrier × ℝ) =ᶠ[𝓝 (N.strand r s)] id := by
    intro b above r hr s hs
    rcases hmle r b above hr s hs with h | h
    · filter_upwards [(isOpen_lt continuous_const (continuous_abs.comp continuous_snd)).mem_nhds
        (show ζ < |(N.strand r s).2| from (hζm r).trans_le h)] with p hp
      exact slabLift_eq_self Ψ _ (contDiff_heightCutoff (ζ / 2) ζ) 1
        (Or.inr (heightCutoff_of_le_abs (half_pos hζ).le (half_lt_self hζ) (le_of_lt hp)))
    · filter_upwards [(continuous_fst.tendsto _).eventually h] with p hp
      exact (slabLift_apply Ψ _ (contDiff_heightCutoff (ζ / 2) ζ) 1 p).trans (Prod.ext (hp _) rfl)
  have hstrand : ∀ b above r, N.IsVertical b above r → ∀ s ∈ Icc (0 : ℝ) 1,
      M.moved.strand r s = N.strand r s ∧ M.moved.framing r s = N.framing r s := by
    intro b above r hr s hs
    refine ⟨(hid b above r hr s hs).self_of_nhds, ?_⟩
    show (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) M.toDiffeomorph (N.strand r s)
      (N.framing r s) : EuclideanSpace ℝ (Fin 2) × ℝ) = _
    rw [(hid b above r hr s hs).mfderiv_eq, mfderiv_id]
    rfl
  -- the fields are parametrised affinely again
  have hcb_eq : ∀ {b c}, N.kind c = .bulkField b → c = cb b := fun {b c} h => hcb' b c h
  let R : M.moved.Reshape :=
    { square := fun c => if ∃ b, N.kind c = .bulkField b then N.plaque c else M.moved.plaque c
      place := fun c => if h : ∃ b, N.kind c = .bulkField b then place h.choose else Prod.fst
      contMDiffOn := fun c => by
        split_ifs <;> [exact N.plaque_contMDiffOn c; exact M.moved.plaque_contMDiffOn c]
      contDiff := fun c => by
        split_ifs with h <;> [exact hplace _; exact contDiff_fst]
      positive := fun c => by
        have key : ∀ g, g = N.plaque c ∨ g = M.moved.plaque c → ∀ q ∈ unitSquare,
            IsPositivePair X.orientation (g q) (squareDeriv g q (1, 0))
              (squareDeriv g q (0, 1)) := by
          rintro g (rfl | rfl)
          exacts [N.plaque_positive c, M.moved.plaque_positive c]
        exact key _ (ite_eq_or_eq _ _ _)
      plaque_eq := fun c q hq => by
        by_cases h : ∃ b, N.kind c = .bulkField b
        · rw [if_pos h, dif_pos h]
          have h' := hmove h.choose q hq
          rw [← hcb_eq h.choose_spec] at h'
          refine Eq.trans ?_ h'
          show Ψ.toFun 1 (N.plaque c q) = _
          refine hagree h.choose _ ⟨_, hsub h.choose ?_, (hpl _ c h.choose_spec q hq).symm⟩ 1
          exact ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩,
            by linarith [hq.2.1], by linarith [hq.2.2]⟩
        · rw [if_neg h, dif_neg h]
      left := fun c y hy => by
        split_ifs with h <;> [exact (hends _ y hy).1; rfl]
      right := fun c y hy => by
        split_ifs with h <;> [exact (hends _ y hy).2.1; rfl]
      mono := fun c y hy => by
        split_ifs with h <;> [exact (hends _ y hy).2.2; exact fun x _ x' _ hlt => hlt] }
  have hsq : ∀ c, ¬ (∃ b, N.kind c = .bulkField b) → R.square c = M.moved.plaque c :=
    fun c h => if_neg h
  have hpull : ∀ b, ∀ q ∈ frameRect, ∃ x, Ψ.toFun 1 x = F b q ∧ 1 < depth x ∧
      (∀ c, c ≠ cb b → x ∉ N.plaque c '' unitSquare) ∧
      (x ∈ N.shadow ↔ q ∈ fieldRect ∨ q.1 = 2) := fun b q hq => by
    obtain ⟨x, hx, hrest⟩ := hrect b q hq
    have hFq : F b q ∈ Φ b '' O b := hdom b (mem_image_of_mem _ ((F b).rect_subset hq))
    have hxO : x ∈ Φ b '' O b := by
      by_contra h
      rw [(Ψb b).fixed 1 x fun h' => h (hsupp b h')] at hx
      exact h (hx ▸ hFq)
    exact ⟨x, (hagree b x hxO 1).trans hx, hrest⟩
  refine ⟨R.net, fun y => depth (M.base.symm y), fun y => M.base (proj (M.base.symm y)), F, ?_,
    (N.haveEqualVectors_slabMotion Z Ψ (half_pos hζ) (half_lt_self hζ) hheight).trans
      (R.haveEqualVectors Z)⟩
  have hshadow : R.net.shadow = M.base '' N.shadow := R.shadow_net.trans hflat.shadow_moved
  refine
    { assembled := ha
      isCollar := hcol.comp_symm M.base
      shifted := R.isShiftedBoundary_net (fun c hc => hsq c fun ⟨b, hb⟩ => ?_)
        (hflat.isShiftedBoundary_moved hshift)
      faces := R.shadow_net.symm ▸ hflat.hasDiscFaces_moved hfaces
      slice := fun r hr s hs => hflat.slice (fun r hr => (hplanar r hr).1) r hr hs
      inside := fun r hr s hs => hflat.inside (fun r hr => (hplanar r hr).2) r hr hs
      framing := fun r hr hb s hs =>
        hflat.framing_eq hr (Ioo_subset_Icc_self hs) (hframe r hr hb s hs)
      leg := fun b r hr => hflat.leg (r := r) hr.isPlanar
        ⟨(hleg b r hr).1, fun h => ((hleg b r hr).2 h).2.1⟩
      deep := fun b q hq => ?_
      disjoint := fun b b' hne => (hdisj b b' hne).mono (hdom b) (hdom b')
      region := ⟨fun r s hs => ?_, fun e he => ?_⟩
      clear := fun b => ⟨fun c hc q hq => ?_, fun c hc => ?_, fun q hq => ?_,
        fun b' above r hr s hs hmem => ?_, fun above r hr => ?_⟩ }
  · change N.kind c = .bulkField b at hb
    rcases hc with ⟨y, hy⟩ | ⟨y, hy⟩ <;> exact absurd (hb.symm.trans hy) (by simp)
  · obtain ⟨x, hx, hd, -⟩ := hpull b q hq
    show 1 < depth (M.base.symm (F b q))
    rwa [← hx, show Ψ.toFun 1 x = M.base x from rfl, M.base.symm_apply_apply]
  · by_cases hr : N.IsPlanar r
    · show (M.moved.strand r s).2 ^ 2 < D.height (M.moved.strand r s).1
      rw [hflat.slice (fun r hr => (hplanar r hr).1) r hr (Ioo_subset_Icc_self hs),
        zero_pow two_ne_zero]
      have hi := hflat.inside (fun r hr => (hplanar r hr).2) r hr (Ioo_subset_Ioc_self hs)
      exact (D.isBoundaryDefining.nonneg _).lt_of_ne fun e =>
        disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary hi
          ((D.isBoundaryDefining.eq_zero_iff _).1 e.symm)
    · simp only [Network.IsPlanar, not_forall, not_not] at hr
      obtain ⟨b, above, hr⟩ := hr
      show (M.moved.strand r s).2 ^ 2 < D.height (M.moved.strand r s).1
      rw [(hstrand b above r hr s (Ioo_subset_Icc_self hs)).1]
      exact ((hplain b above r hr).side s hs).2
  · obtain ⟨r, e⟩ := e
    obtain ⟨rfl, ⟨b, above, hr⟩ | ⟨b, hr⟩⟩ := (ha.2.2.2.2.2 r e).1 he
    · show (M.moved.strand r 0).2 ^ 2 = D.height (M.moved.strand r 0).1
      rw [(hstrand b above r hr 0 (left_mem_Icc.2 zero_le_one)).1, (hplain b above r hr).start,
        mul_pow, Real.sq_sqrt (D.isBoundaryDefining.nonneg _)]
      cases above <;> simp [columnSide]
    · show (M.moved.strand r 0).2 ^ 2 = D.height (M.moved.strand r 0).1
      rw [(hflat.leg hr.isPlanar ⟨(hleg b r hr).1, fun h => ((hleg b r hr).2 h).2.1⟩).1,
        (D.isBoundaryDefining.eq_zero_iff _).2 (X.bdryPt_boundary b)]
      exact zero_pow two_ne_zero
  · change N.kind c = .bulkField b at hc
    show R.square c q = F b (4 * q.1, 1 + q.2)
    simp only [R, if_pos (⟨b, hc⟩ : ∃ b, N.kind c = .bulkField b)]
    obtain rfl := hcb_eq hc
    exact hfield b q hq
  · change N.kind c ≠ .bulkField b at hc
    show Disjoint (R.square c '' unitSquare) (F b '' frameRect)
    refine (congrArg (Disjoint · (F b '' frameRect)) (R.image_square c)).mpr ?_
    rw [disjoint_right]
    rintro _ ⟨q, hq, rfl⟩ hmem
    obtain ⟨x, hx, -, hne, -⟩ := hpull b q hq
    rw [← hx] at hmem
    exact hne c (fun e => hc (e ▸ hcb b)) ((M.mem_image_plaque_iff c x).1 hmem)
  · obtain ⟨x, hx, -, -, hsh⟩ := hpull b q hq
    rw [hshadow, ← hx, show Ψ.toFun 1 x = M.base x from rfl,
      (EquivLike.injective M.base).mem_set_image]
    exact hsh
  · change N.IsVertical b' above r at hr
    have hmem' : (N.strand r s).1 ∈ Φ b '' O b := by
      have h := image_mono (f := F b) (F b).rect_subset hmem
      change (M.moved.strand r s).1 ∈ F b '' (F b).dom at h
      rw [(hstrand b' above r hr s hs).1] at h
      exact hdom b h
    exact by_contra fun hne => disjoint_left.1 (hdisj b' b hne) (hcolmem b' above r hr s hs) hmem'
  · exact (hplain b above r hr).congr (fun s hs => (hstrand b above r hr s hs).1)
      fun s hs => (hstrand b above r hr s hs).2

end DefectTQFT.FRS

end
