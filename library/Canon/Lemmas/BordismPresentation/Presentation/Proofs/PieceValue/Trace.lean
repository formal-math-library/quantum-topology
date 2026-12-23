/-
The trace of a surgery on two points of a surface.
-/
import Canon.Lemmas.Bordism.OpenSurgery.Basic
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.OpenGluingDesc
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.PieceValue.Glued
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.PieceValue.Region

/-!
# The trace of a surgery

The band from `-1` to `1` of the height of the glued space of two discs is a bordism from the
surface with one critical point, of index one, whose component meets the components of the two
centres and no other.

## Main definitions

* `BordismPresentation.Trace.lowerShift`: the translation of the line times a surface to the
  level `-1`.

## Main results

* `BordismPresentation.Trace.exists_trace`: the trace.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Metric BordismB Topology
open BordismPresentation.Surgery

noncomputable section

namespace BordismPresentation.Trace

/-- The translation of the line times a surface which carries zero to the level `-1`. -/
def lowerShift (L : ClosedOrientedManifold 2) :
    (ℝ × L.carrier) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 2), 𝓘(ℝ, ℝ).prod (𝓡 2)⟯ (ℝ × L.carrier) :=
  ({ toEquiv := Equiv.addLeft (-1 : ℝ)
     contMDiff_toFun := (contDiff_const.add contDiff_id).contMDiff
     contMDiff_invFun := (contDiff_const.add contDiff_id).contMDiff } :
    ℝ ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ).prodCongr (Diffeomorph.refl _ _ _)

/-- The translation subtracts one from the height. -/
@[simp]
theorem lowerShift_apply (L : ClosedOrientedManifold 2) (q : ℝ × L.carrier) :
    lowerShift L q = (-1 + q.1, q.2) := rfl

/-- The translation preserves orientations. -/
theorem preservesAt_lowerShift (L : ClosedOrientedManifold 2) (q : ℝ × L.carrier) :
    (Manifold.lineOrientation.prod L.orientation).PreservesAt
      (Manifold.lineOrientation.prod L.orientation) (lowerShift L) q := by
  have h : HasDerivAt (fun t : ℝ => -1 + t) 1 q.1 := (hasDerivAt_id q.1).const_add (-1)
  exact Manifold.Orientation.PreservesAt.prodMap
    (Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos h one_pos _)
    (Manifold.Orientation.preservesAt_id L.orientation q.2)
    h.differentiableAt.mdifferentiableAt mdifferentiableAt_id

/-- A critical point of a function on the model is a zero of its derivative. -/
theorem fderiv_eq_zero_of_isCriticalPoint {g : Model → ℝ} {z : Model}
    (h : Manifold.IsCriticalPoint (𝓘(ℝ, ℝ).prod (𝓡 2)) g z) : fderiv ℝ g z = 0 := by
  obtain ⟨-, h⟩ := h
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  rwa [mfderiv_eq_fderiv] at h

/-- The height of a line times a surface has no critical point. -/
theorem not_isCriticalPoint_fst (L : ClosedOrientedManifold 2) (q : ℝ × L.carrier) :
    ¬ Manifold.IsCriticalPoint (𝓘(ℝ, ℝ).prod (𝓡 2)) (Prod.fst : ℝ × L.carrier → ℝ) q := by
  rintro ⟨-, h⟩
  rw [mfderiv_fst] at h
  exact one_ne_zero (α := ℝ)
    (congrArg (fun A : ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => A (1, 0)) h)

variable {L : ClosedOrientedManifold 2} {d : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier}

/-- **The trace of a surgery**: a bordism from the surface with one critical point, of index one,
in whose component are the two centres and only points of their components. -/
theorem exists_trace (hd : Handle.IsDiscPair d)
    (ho : ∀ b, ∀ z ∈ half b,
      (Manifold.lineOrientation.prod (Manifold.Orientation.euclidean 2)).PreservesAt
        (Manifold.lineOrientation.prod L.orientation) (footMap d b) z) :
    ∃ (M : ClosedOrientedManifold 2) (W : BordismB L M) (f : W.carrier → ℝ) (p : W.carrier),
      IsMorseFunctionOn W f (-1) 1 ∧
      {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f x} = {p} ∧
      HasIndexAt (𝓡∂ (2 + 1)) f p 1 2 ∧
      (∀ b, W.inEnd (d b 0) ∈ connectedComponent p) ∧
      ∀ x, W.inEnd x ∈ connectedComponent p → ∃ b, x ∈ connectedComponent (d b 0) := by
  obtain ⟨D, hD, hU, hσ, hT2, hor⟩ := exists_openGluing d hd ho
  have : SecondCountableTopology L.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) L.carrier
  have : LocallyCompactSpace ↥tube := tube.isOpen.locallyCompactSpace
  have : LocallyCompactSpace L.carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 2)) L.carrier
  have : LocallyCompactSpace ↥(cutProduct d) := (cutProduct d).isOpen.locallyCompactSpace
  have : SigmaCompactSpace D.Space := sigmaCompactSpace_openGluing D
  have : IsManifold (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ D.Space := D.isManifold hD
  have : IsManifold (𝓘(ℝ, ℝ).prod (𝓡 2)) 1 D.Space := IsManifold.of_le (n := ∞) (by simp)
  have hD1 : D.IsSmooth (𝓘(ℝ, ℝ).prod (𝓡 2)) 1 :=
    ⟨fun x hx => (hD.1 x hx).of_le (by simp), fun y hy => (hD.2 y hy).of_le (by simp)⟩
  obtain ⟨o, -, hr⟩ := Manifold.OpenGluing.exists_orientation hD1 _ _ hor
  -- the height
  let h₁ : ↥tube → ℝ := fun z => modelQuad (-1) z.1
  let h₂ : ↥(cutProduct d) → ℝ := fun q => q.1.1
  have hhalf : ∀ z ∈ D.U, z.1 ∈ half (decide (0 < z.1.1)) := fun z hz =>
    mem_half_decide z.2 ((hU z).1 hz)
  have hagree : ∀ z ∈ D.U, h₁ z = h₂ (D.σ z) := fun z hz => by
    show modelQuad (-1) z.1 = (D.σ z).1.1
    rw [hσ _ z (hhalf z hz)]
    rfl
  let F : D.Space → ℝ := D.desc h₁ h₂
  have hFs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ F := by
    refine Manifold.OpenGluing.contMDiff_desc hD hagree ?_
      (contMDiff_fst.comp (Manifold.isLocalDiffeomorph_subtype_val _).contMDiff)
    have h : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ (modelQuad (-1)) := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact (contDiff_modelQuad _).contMDiff
    exact h.comp (Manifold.isLocalDiffeomorph_subtype_val _).contMDiff
  have hFr : ∀ q, F (D.inr q) = h₂ q := fun q => D.desc_inr hagree q
  -- the bicollar
  classical
  let x₀ : ↥tube := ⟨0, by simp [tube]⟩
  let E : ℝ × L.carrier → D.Space := fun w =>
    if h : w ∈ cutProduct d then D.inr ⟨w, h⟩ else D.inl x₀
  have hEval : E ∘ Subtype.val = D.inr := funext fun q => dif_pos q.2
  let β : ℝ × L.carrier → D.Space := E ∘ lowerShift L
  have hcut : ∀ q : ℝ × L.carrier, |q.1| < 1 / 2 → lowerShift L q ∈ cutProduct d :=
    fun q hq h => absurd (show 0 ≤ -1 + q.1 from h) (by linarith [abs_lt.1 hq])
  have hβeq : ∀ q, ∀ h : |q.1| < 1 / 2, β q = D.inr ⟨lowerShift L q, hcut q h⟩ := fun q h =>
    dif_pos (hcut q h)
  have hEd : ∀ q : ↥(cutProduct d),
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ E q.1 := fun q =>
    Manifold.isLocalDiffeomorphAt_of_comp_right (Manifold.isLocalDiffeomorph_subtype_val _ q)
      (hEval ▸ D.isLocalDiffeomorphAt_inr hD q)
  have hEo : ∀ q : ↥(cutProduct d),
      (Manifold.lineOrientation.prod L.orientation).PreservesAt o E q.1 := fun q => by
    refine Manifold.Orientation.PreservesAt.of_comp_right (j := Subtype.val)
      (Manifold.Orientation.restrictOpens_preserves _ _ q) ?_
      ((hEd q).mdifferentiableAt (by simp))
      ((Manifold.isLocalDiffeomorph_subtype_val (n := ∞) _ q).mdifferentiableAt (by simp))
    rw [hEval]
    exact hr q
  -- the chart at the point
  let φ : Model → D.Space := fun z => if h : z ∈ tube then D.inl ⟨z, h⟩ else D.inl x₀
  have hφval : φ ∘ Subtype.val = D.inl := funext fun z => dif_pos z.2
  have hφ0 : φ 0 = D.inl x₀ := dif_pos x₀.2
  have hφ : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ φ x₀.1 :=
    Manifold.isLocalDiffeomorphAt_of_comp_right (Manifold.isLocalDiffeomorph_subtype_val _ x₀)
      (hφval ▸ D.isLocalDiffeomorphAt_inl hD x₀)
  -- compact bands
  let K₁ : Set ↥tube := Subtype.val ⁻¹' {z | |modelQuad (-1) z| ≤ 2 ∧ |z.1| * ‖z.2‖ ≤ 1 / 2}
  let O : Set L.carrier := ⋃ b, d b '' ball 0 (1 / 2)
  let K₂ : Set ↥(cutProduct d) := Subtype.val ⁻¹' (Icc (-2) 2 ×ˢ Oᶜ)
  have hK₁ : IsCompact K₁ := IsInducing.subtypeVal.isCompact_preimage' (isCompact_core 2)
    fun z hz => Subtype.range_coe ▸ (hz.2.trans_lt one_half_lt_one : |z.1| * ‖z.2‖ < 1)
  have hK₂ : IsCompact K₂ := IsInducing.subtypeVal.isCompact_preimage'
    (isCompact_Icc.prod (IsClosed.isCompact (IsOpen.isClosed_compl (isOpen_iUnion fun b =>
      (hd.isLocalDiffeomorph b).isLocalHomeomorph.isOpenMap _ isOpen_ball))))
    fun q hq => Subtype.range_coe ▸ (fun _ ⟨b, hb⟩ =>
      hq.2 (mem_iUnion.2 ⟨b, 0, mem_ball_self one_half_pos, hb⟩) : q ∈ cutProduct d)
  have hK : IsCompact (F ⁻¹' Icc (-2) 2) := by
    refine ((hK₁.image D.continuous_inl).union (hK₂.image D.continuous_inr)).of_isClosed_subset
      (isClosed_Icc.preimage hFs.continuous) fun x hx => ?_
    obtain ⟨z | q, rfl⟩ := D.surjective_proj x
    · have hz : h₁ z ∈ Icc (-2 : ℝ) 2 := hx
      by_cases h : |z.1.1| * ‖z.1.2‖ ≤ 1 / 2
      · exact Or.inl ⟨z, ⟨abs_le.2 hz, h⟩, rfl⟩
      · have hzU : z ∈ D.U := (hU z).2 fun h0 => h (by simp [h0])
        refine Or.inr ⟨D.σ z, ?_, D.inr_σ hzU⟩
        show (D.σ z).1 ∈ Icc (-2 : ℝ) 2 ×ˢ Oᶜ
        rw [hσ _ z (hhalf z hzU)]
        refine ⟨hz, fun hO => ?_⟩
        obtain ⟨b, y, hy, hby⟩ := mem_iUnion.1 hO
        have he := (Prod.mk.inj (@hd.injective (b, y) (_, _) hby)).2
        rw [he, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_abs] at hy
        exact h hy.le
    · have hq : q.1.1 ∈ Icc (-2 : ℝ) 2 := by
        have := hx
        rwa [mem_preimage, show D.proj (Sum.inr q) = D.inr q from rfl, hFr] at this
      by_cases h : q.1.2 ∈ O
      · obtain ⟨b, y, hy, hby⟩ := mem_iUnion.1 h
        have hw : ((q.1.1, y) : Model) ∉ slit := fun ⟨h1, h2⟩ =>
          q.2 h2 ⟨b, by show d b 0 = _; rw [← hby, show y = 0 from h1]⟩
        have hzb := branch_branchInv (halfSign_sq b) hw
        have hn : |(branchInv (halfSign b) (q.1.1, y)).1| *
            ‖(branchInv (halfSign b) (q.1.1, y)).2‖ < 1 / 2 := by
          have := congrArg (fun w : Model => ‖w.2‖) hzb
          simp only [branch, norm_smul, Real.norm_eq_abs, abs_abs] at this
          rw [this]
          exact mem_ball_zero_iff.1 hy
        let z : ↥tube := ⟨branchInv (halfSign b) (q.1.1, y), hn.trans one_half_lt_one⟩
        have hzh : z.1 ∈ half b := ⟨mul_branchInv_fst_pos (halfSign_sq b) hw, z.2⟩
        have hzσ : D.σ z = q := Subtype.ext (by
          rw [hσ b z hzh]
          show Prod.map id (d b) (branch z.1) = q.1
          rw [hzb]
          exact Prod.ext rfl hby)
        refine Or.inl ⟨z, ⟨?_, hn.le⟩, D.inl_eq_inr_iff.2
          ⟨(hU z).2 (ne_zero_of_mem_half hzh), hzσ⟩⟩
        have he : modelQuad (-1) z.1 = q.1.1 := congrArg Prod.fst hzb
        show |modelQuad (-1) z.1| ≤ 2
        rw [he]
        exact abs_le.2 hq
      · exact Or.inr ⟨q, ⟨hq, h⟩, rfl⟩
  -- critical points
  have hcrit : ∀ x, F x ∈ Icc (-2) 2 →
      Manifold.IsCriticalPoint (𝓘(ℝ, ℝ).prod (𝓡 2)) F x → x = φ 0 := fun x _ hx => by
    have hFd : ∀ y, MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) F y := fun y =>
      (hFs y).mdifferentiableAt (by simp)
    obtain ⟨z | q, rfl⟩ := D.surjective_proj x
    · have h1 := (Manifold.isCriticalPoint_comp_iff_of_isLocalDiffeomorphAt
        (D.isLocalDiffeomorphAt_inl hD z) (hFd _)).2 hx
      have hq : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) (modelQuad (-1)) z.1 := by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact ((contDiff_modelQuad _).differentiable (by simp) _).mdifferentiableAt
      have h2 := isCriticalPoint_of_comp (f := modelQuad (-1))
        (Manifold.isLocalDiffeomorph_subtype_val _ z) hq h1
      have h3 := (fderiv_modelQuad_eq_zero_iff (by norm_num)).1
        (fderiv_eq_zero_of_isCriticalPoint h2)
      rw [hφ0]
      exact congrArg D.inl (Subtype.ext h3)
    · have h1 := (Manifold.isCriticalPoint_comp_iff_of_isLocalDiffeomorphAt
        (D.isLocalDiffeomorphAt_inr hD q) (hFd _)).2 hx
      rw [show F ∘ D.inr = Prod.fst ∘ Subtype.val from funext hFr] at h1
      exact absurd (isCriticalPoint_of_comp (Manifold.isLocalDiffeomorph_subtype_val _ q)
        mdifferentiableAt_fst h1) (not_isCriticalPoint_fst L q.1)
  -- the two axes
  obtain ⟨M, W, f, p, j, hf, hC, hi, hj, hjr, hjin, hjp⟩ := exists_bordism_of_height o L β hFs hK
    (fun q hq => IsLocalDiffeomorphAt.comp (𝓘(ℝ, ℝ).prod (𝓡 2)) D.Space
      ((lowerShift L).isLocalDiffeomorph q) (hEd ⟨_, hcut q hq⟩))
    (fun q hq q' hq' h => (lowerShift L).injective (congrArg Subtype.val
      (D.inr_injective (((hβeq q hq).symm.trans h).trans (hβeq q' hq')))))
    (fun q hq => Manifold.Orientation.PreservesAt.comp (g := E) (f := lowerShift L)
      (hEo ⟨_, hcut q hq⟩) (preservesAt_lowerShift L q)
      ((hEd ⟨_, hcut q hq⟩).mdifferentiableAt (by simp))
      ((lowerShift L).mdifferentiable (by simp) q))
    (fun q hq => by rw [hβeq q hq, hFr]; rfl)
    (fun x hx => by
      obtain ⟨q, rfl⟩ : ∃ q, D.inr q = x := by
        obtain ⟨z | q, rfl⟩ := D.surjective_proj x
        · refine ⟨_, D.inr_σ ((hU z).2 fun h0 => ?_)⟩
          have h1 : h₁ z < -1 / 2 := by linarith [(abs_lt.1 (show |h₁ z + 1| < 1 / 2 from hx)).2]
          simp only [h₁, modelQuad, h0] at h1
          nlinarith [norm_nonneg z.1.2]
        · exact ⟨q, rfl⟩
      rw [hFr] at hx
      have hq : |q.1.1 + 1| < 1 / 2 := hx
      refine ⟨(q.1.1 + 1, q.1.2), hq, ?_⟩
      rw [hβeq _ hq]
      exact congrArg D.inr (Subtype.ext (Prod.ext (by simp) rfl)))
    (σ := -1) (by norm_num) hφ
    (eventually_of_mem (tube.isOpen.mem_nhds x₀.2) fun z hz => by
      show F (φ z) = _
      rw [show φ z = D.inl ⟨z, hz⟩ from dif_pos hz]
      rfl)
    hcrit (k := 1) (l := 2) (ContinuousLinearMap.inr ℝ ℝ _) (fun v => by simp [modelQuad])
    ((ContinuousLinearMap.inl ℝ ℝ _).comp (EuclideanSpace.proj 0)) fun v => by
      simp [modelQuad, EuclideanSpace.norm_sq_eq]
  refine ⟨M, W, f, p, hf, hC, hi, fun b => ?_, fun x hx => ?_⟩
  · -- the segment from the point to a centre
    let c : unitInterval → D.Space := fun t => D.inl ⟨(halfSign b * t, 0), by simp [tube]⟩
    have hc : Continuous c := D.continuous_inl.comp (Continuous.subtype_mk (by fun_prop) _)
    have hsub : range c ⊆ range j := by
      rintro _ ⟨t, rfl⟩
      rw [hjr]
      show modelQuad (-1) (halfSign b * t, 0) ∈ Icc (-1 : ℝ) 1
      rw [modelQuad, mul_pow, halfSign_sq, norm_zero]
      constructor <;> nlinarith [t.2.1, t.2.2]
    have hpre : IsPreconnected (j ⁻¹' range c) := hj.isInducing.isPreconnected_image.1 (by
      rw [image_preimage_eq_of_subset hsub]
      exact isPreconnected_range hc)
    refine hpre.subset_connectedComponent (show p ∈ j ⁻¹' range c from ?_)
      (show W.inEnd (d b 0) ∈ j ⁻¹' range c from ?_)
    · refine ⟨0, ?_⟩
      rw [hjp, hφ0]
      exact congrArg D.inl (Subtype.ext (by simp [x₀]))
    · refine ⟨1, ?_⟩
      have hmem : ((halfSign b * (1 : unitInterval), 0) : Model) ∈ half b :=
        ⟨by simp [← sq, halfSign_sq], by simp⟩
      rw [hjin, hβeq _ (by norm_num)]
      refine D.inl_eq_inr_iff.2 ⟨(hU _).2 (ne_zero_of_mem_half hmem), Subtype.ext ?_⟩
      rw [hσ b _ hmem]
      simp [footMap, branch, modelQuad, halfSign_sq]
  · -- a component without centres is cut off
    by_contra hne
    have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) L.carrier
    let C := connectedComponent x
    have hCd : ∀ b y, d b y ∉ C := fun b y hy => hne ⟨b, by
      rw [← connectedComponent_eq_iff_mem, connectedComponent_eq hy]
      exact (connectedComponent_eq ((isPreconnected_range
        (hd.isLocalDiffeomorph b).contMDiff.continuous).subset_connectedComponent
          (mem_range_self 0) (mem_range_self y))).symm⟩
    let S : Set D.Space := D.inr '' (Subtype.val ⁻¹' (univ ×ˢ C))
    have hSl : D.inl ⁻¹' S = ∅ := eq_empty_of_forall_notMem fun z ⟨q, hq, hqz⟩ => by
      obtain ⟨hzU, rfl⟩ := D.inl_eq_inr_iff.1 hqz.symm
      have : (D.σ z).1.2 ∈ C := hq.2
      rw [hσ _ z (hhalf z hzU)] at this
      exact hCd _ _ this
    have hS : IsClopen S := by
      refine ⟨⟨D.isOpen_iff.2 ⟨?_, ?_⟩⟩, D.isOpenEmbedding_inr.isOpenMap _
        ((isOpen_univ.prod isOpen_connectedComponent).preimage continuous_subtype_val)⟩
      · rw [preimage_compl, hSl, compl_empty]
        exact isOpen_univ
      · rw [preimage_compl, preimage_image_eq _ D.inr_injective]
        exact ((isClosed_univ.prod isClosed_connectedComponent).preimage
          continuous_subtype_val).isOpen_compl
    have hxS : W.inEnd x ∈ j ⁻¹' S := by
      show j (W.inEnd x) ∈ S
      rw [hjin, hβeq _ (by norm_num)]
      exact mem_image_of_mem _ ⟨mem_univ _, mem_connectedComponent⟩
    have hp : p ∈ j ⁻¹' S := (hS.preimage hj.continuous).connectedComponent_subset hxS
      (connectedComponent_eq hx ▸ mem_connectedComponent)
    rw [mem_preimage, hjp, hφ0] at hp
    exact (eq_empty_iff_forall_notMem.1 hSl) x₀ hp

end BordismPresentation.Trace
