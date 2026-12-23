/-
Charts of the cut cylinder, one for each banded point.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.CutModel
import Canon.Bridge.Proofs.GilmerMasbaum.SectorHoles
import Canon.Bridge.Proofs.Bordism.CopyOrientation
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PositiveEmbedding
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Union
import Canon.WRT.BandedPoints

/-!
# The sector model

The cylinder over a surface with banded points is cut along the standard surface of genus `g + n`
so that, for each of the `n` points, a chart of the interior sees one hole of that surface as the
unit disc about `3`, the part of the outgoing side around it, the part of the incoming side inside
it, above it and beside the slab, and the interval times the line as straight lines.

## Main results

* `GilmerMasbaum.exists_sectorModel`
-/

noncomputable section

open Set Function Topology Filter Real
open scoped Manifold ContDiff

namespace GilmerMasbaum

open BordismB (ExtendedSurface ExtendedBordismB cylinder cylinderDiffeomorph)
open Canon (planeCoord standardHandlebodyUnion openUnitInterval IsBoundaryCollar
  standardHandlebodyOrientation mem_standardHandlebodyUnion_singleton)
open Canon.HandlebodyProfile (rimAngle rimAngle_mem)
open Canon.StandardPair (height)
open Canon.Skein.LineKink (Space)

/-- The charts of a point: the level, the coordinate in the sector and the height, squashed into
bounded ranges. -/
theorem exists_sectorSquashes (g n : ℕ) (i : Fin n) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ β q : ℝ → ℝ,
      (ContDiff ℝ ∞ σ ∧ ContDiff ℝ ∞ β ∧ ContDiff ℝ ∞ q) ∧
      ((∀ t, 0 < deriv σ t) ∧ (∀ t, 0 < deriv β t) ∧ ∀ t, 0 < deriv q t) ∧
      (∀ t ∈ Icc (-(21 / 20) : ℝ) (3 / 2), σ t = t) ∧
      (∀ t, holeRadius (holeMiddle (g + i)) (σ t) ∈
        Icc (3 * (g : ℝ) + 19 / 10) (3 * ((g : ℝ) + n) + 3)) ∧
      (∀ t, 11 / 2 ≤ t →
        3 * ((g : ℝ) + n) + 2 ≤ holeRadius (holeMiddle (g + i)) (σ t)) ∧
      ((∀ t ∈ Icc (-(3 / 2) : ℝ) (3 / 2), β t = t) ∧ ∀ t, |β t| ≤ 2) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, q t = t) ∧ ∀ t, q t ∈ Icc (-(ε / 2)) (1 + ε / 2) := by
  set c := holeMiddle (g + i) with hc_def
  have hc3 := three_le_holeMiddle (g + i)
  have hc1 : 1 < c := by linarith
  have hclo : 3 * (g : ℝ) + 3 ≤ c := by
    have := (Nat.cast_nonneg (i : ℕ) : (0 : ℝ) ≤ _)
    simp only [hc_def, holeMiddle]; push_cast; linarith
  have hchi : c ≤ 3 * ((g : ℝ) + n) := by
    have : ((i : ℕ) : ℝ) + 1 ≤ n := mod_cast i.2
    simp only [hc_def, holeMiddle]; push_cast; linarith
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  set R : ℝ := 3 * ((g : ℝ) + n) + 2
  set V := holeLevel c R
  have hRV : holeRadius c V = R := holeRadius_holeLevel hc1 (by linarith)
  have hRB : holeRadius c (holeLevel c (R + 1)) = R + 1 := holeRadius_holeLevel hc1 (by linarith)
  have hV : 3 / 2 < V := by
    refine not_le.1 fun h => ?_
    have := (strictMono_holeRadius hc1).monotone h
    linarith [(holeRadius_bounds hc3).2]
  have hVB : V < holeLevel c (R + 1) := (strictMono_holeRadius hc1).lt_iff_lt.1 (by linarith)
  obtain ⟨f, hf, hf', hfid, hfI⟩ := exists_squash (A := -(11 / 10)) (a := -(21 / 20)) (b := V)
    (B := holeLevel c (R + 1)) (by norm_num) (by linarith) hVB
  obtain ⟨β, hβ, hβ', hβid, hβI⟩ := exists_squash (A := -2) (a := -(3 / 2)) (b := 3 / 2) (B := 2)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨q, hq, hq', hqid, hqI⟩ := exists_squash (A := -(ε / 2)) (a := 0) (b := 1)
    (B := 1 + ε / 2) (by linarith) zero_le_one (by linarith)
  set t' : ℝ → ℝ := fun t => t + V * smoothTransition (t - 3 / 2)
  have ht' : ContDiff ℝ ∞ t' :=
    contDiff_id.add (contDiff_const.mul (smoothTransition.contDiff.comp (by fun_prop)))
  have htd : ∀ t, 0 < deriv t' t := fun t => by
    have hs := ((smoothTransition.contDiff (n := ⊤)).differentiable (by simp)
      (t - 3 / 2)).hasDerivAt
    have h : HasDerivAt t' (1 + V * deriv smoothTransition (t - 3 / 2)) t :=
      (hasDerivAt_id t).add ((hs.comp_sub_const t (3 / 2)).const_mul V)
    rw [h.deriv]
    have := smoothTransition.monotone.deriv_nonneg (x := t - 3 / 2)
    positivity
  refine ⟨f ∘ t', β, q, ⟨hf.comp ht', hβ, hq⟩, ⟨fun t => ?_, hβ', hq'⟩, fun t ht => ?_,
    fun t => ⟨?_, ?_⟩, fun t ht => ?_, ⟨hβid, fun t => abs_le.2 ⟨(hβI t).1.le, (hβI t).2.le⟩⟩,
    hqid, fun t => Ioo_subset_Icc_self (hqI t)⟩
  · rw [deriv_comp t (hf.differentiable (by simp) _) (ht'.differentiable (by simp) _)]
    exact mul_pos (hf' _) (htd t)
  · show f (t' t) = t
    rw [show t' t = t by
      simp only [t']; rw [smoothTransition.zero_of_nonpos (by linarith [ht.2])]; ring]
    exact hfid t ⟨ht.1, ht.2.trans hV.le⟩
  · have := strictMono_holeRadius hc1 (hfI (t' t)).1
    have := (holeRadius_bounds hc3).1
    show _ ≤ holeRadius c (f (t' t))
    linarith
  · have := strictMono_holeRadius hc1 (hfI (t' t)).2
    show holeRadius c (f (t' t)) ≤ _
    linarith
  · show R ≤ holeRadius c (f (t' t))
    have h1 : V ≤ t' t := by
      simp only [t']; rw [smoothTransition.one_of_one_le (by linarith)]; linarith
    have h2 := (strictMono_of_deriv_pos hf').monotone h1
    rw [hfid V ⟨by linarith, le_rfl⟩] at h2
    rw [← hRV]
    exact (strictMono_holeRadius hc1).monotone h2

set_option maxHeartbeats 1600000 in
/-- **The sector model.** -/
theorem exists_sectorModel {S : ExtendedSurface} (P : WRT.BandedPoints S) (g : ℕ)
    (e : S.surface.toOther.reverse.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Canon.HandlebodyProfile.Surface g)
    (he : Canon.IsOrientationPreserving S.surface.toOther.reverse.orientation
      (Canon.StandardCollar.orientation g) e)
    {lam : ℝ} (hlam : lam ∈ Ioc 0 (3 / 2)) {d : ℝ} (hd : 0 < d) :
    ∃ (D : ExtendedBordismB S (cutSurface (g + P.count)))
      (C : ExtendedBordismB (cutSurface (g + P.count)) S)
      (j₁ : D.toBordismB.carrier → (cylinder S.surface).carrier)
      (j₂ : C.toBordismB.carrier → (cylinder S.surface).carrier)
      (Φ : Fin P.count → Space → (cylinder S.surface).carrier) (τ : Fin P.count → ℝ → ℝ)
      (a b : Fin P.count → ℝ),
      ExtendedBordismB.IsGluing D C
        (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian) j₁ j₂ ∧
      D.weight = 0 ∧
      ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j₁ ∧ ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j₂ ∧
      (∀ i, IsOpenEmbedding (Φ i) ∧ IsLocalDiffeomorph (𝓡 3) (𝓡∂ (2 + 1)) ∞ (Φ i) ∧
        (Manifold.Orientation.euclidean 3).Preserves (cylinder S.surface).orientation (Φ i) ∧
        Canon.Skein.IsPositiveEmbedding (cylinder S.surface).toOther.orientation
          ((cylinder S.surface).toOtherDiffeomorph ∘ Φ i)) ∧
      (Pairwise fun i j => Disjoint (closure (range (Φ i))) (closure (range (Φ j)))) ∧
      (∀ i, closure (range (Φ i)) ⊆
        {z | ((cylinderDiffeomorph S.surface z).1 : ℝ) ∈ Ioo (0 : ℝ) 1}) ∧
      -- the C side and the D side
      (∀ i, ∀ p : Space, p 2 ∈ Icc d (1 - d) → |p 0 - 3| ≤ 3 / 2 → p 1 ≤ 3 / 2 →
        1 + d ≤ (p 0 - 3) ^ 2 + p 1 ^ 2 → Φ i p ∉ range j₁) ∧
      (∀ i, ∀ p : Space,
        ((p 0 - 3) ^ 2 + p 1 ^ 2 ≤ 1 ∨ p 2 ≤ 0 ∨ 1 ≤ p 2 ∨ 11 / 2 ≤ p 1) → Φ i p ∉ range j₂) ∧
      -- lines
      (∀ i, StrictAnti (τ i) ∧ ContDiff ℝ ∞ (τ i) ∧ 0 < a i ∧ b i < 1 ∧
        range (τ i) = Ioo (a i) (b i)) ∧
      (∀ i, ∀ s ∈ Icc (-1 : ℝ) 1, ∀ v : ℝ,
        ((cylinderDiffeomorph S.surface (Φ i !₂[3 + lam * s, v, 1 / 2])).1 : ℝ) = τ i v ∧
        (cylinderDiffeomorph S.surface (Φ i !₂[3 + lam * s, v, 1 / 2])).2 = P.interval i s) ∧
      (∀ i j, ∀ p : Space, ∀ s ∈ Icc (-1 : ℝ) 1,
        (cylinderDiffeomorph S.surface (Φ i p)).2 = P.interval j s →
          j = i ∧ p 0 = 3 + lam * s ∧ p 2 = 1 / 2) ∧
      -- stems
      ∀ i, ∀ s ∈ Icc (-1 : ℝ) 1, ∀ z : (cylinder S.surface).carrier,
        (cylinderDiffeomorph S.surface z).2 = P.interval i s →
          (((cylinderDiffeomorph S.surface z).1 : ℝ) ≤ τ i (11 / 2) → z ∉ range j₂) ∧
          (τ i (-(3 / 2)) ≤ ((cylinderDiffeomorph S.surface z).1 : ℝ) → z ∉ range j₁) := by
  classical
  have : Nonempty S.surface.carrier := ⟨e.symm (rimAt g 0)⟩
  have hk := sectorFactor_pos P.count
  have hk' : sectorFactor P.count ≤ 1 / (4 * ((P.count : ℝ) + 1)) := le_rfl
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hn : (0 : ℝ) ≤ (P.count : ℝ) := Nat.cast_nonneg _
  obtain ⟨e', he', harc⟩ := exists_diffeomorph_sectorArcs (g := g) hk hk'
    S.surface.toOther.reverse (γ := P.interval) P.contMDiffOn_interval
    P.mfderivWithin_interval_ne_zero P.interval_injective e he hlam
  let c : S.surface.toOther.reverse.carrier × openUnitInterval → standardHandlebodyUnion [g] :=
    Canon.StandardCollar.collar g ∘ Prod.map e' id
  have hc : IsBoundaryCollar (Canon.Skein.thickeningOrientation
      S.surface.toOther.reverse.orientation) (standardHandlebodyOrientation [g]) c :=
    (Canon.StandardCollar.isBoundaryCollar g).comp_diffeomorph e' he'
  obtain ⟨r₀, δ, hr₀a, hr₀R, hδ, hδc, hδs⟩ := exists_rimDepth g
  have hline : ∀ r ∈ Ico r₀ (3 * (g : ℝ) + 2), ∀ (x : S.surface.carrier) (θ : ℝ),
      e' x = rimAt g θ → lineCollar c (δ r, x) = polarPoint r θ (1 / 2) := fun r hr x θ hx => by
    refine Eq.trans ?_ (hδc r hr θ)
    rw [← hx]
    rfl
  set u₁ := δ r₀
  -- the squeeze and the twist
  obtain ⟨ψs, Φs, ρ, ε, hψs, hψv, hε, hε', hρ, hρs, hρid, hρR, hΦs, hfwd, hback⟩ :=
    exists_squeeze g P.count (collarCore c u₁) (isCompact_collarCore hc _) (collarCore_subset _)
  have hψP : ∀ r θ h, 3 * (g : ℝ) + 3 / 2 ≤ r →
      ψs (polarPoint r θ h) = polarPoint (ρ r) θ (ε + (1 - 2 * ε) * h) := fun r θ h hr => by
    obtain ⟨h1, h2⟩ := hψv (polarPoint r θ h)
    have hr0 : 0 < r := by linarith
    rw [hΦs _ (by rwa [norm_planeCoord_polarPoint hr0.le]), norm_planeCoord_polarPoint hr0.le,
      planeCoord_polarPoint, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      div_mul_cancel₀ _ hr0.ne', ← planeCoord_polarPoint (h := ε + (1 - 2 * ε) * h)] at h1
    rw [Canon.planeCoord_apply, Canon.planeCoord_apply] at h1
    ext m
    fin_cases m
    exacts [congrArg Complex.re h1, congrArg Complex.im h1, h2.trans (by simp [polarPoint])]
  have hρlow : ∀ r, r₀ ≤ ρ r → 3 * (g : ℝ) + 3 / 2 < r := fun r hr => by
    by_contra hle
    rw [hρid r (not_lt.1 hle)] at hr
    linarith [not_lt.1 hle]
  have hhalf : ε + (1 - 2 * ε) * (1 / 2) = 1 / 2 := by ring
  have hρlo : r₀ < ρ (3 * (g : ℝ) + 19 / 10) := by
    obtain ⟨r, hr⟩ := hρs r₀
    have hra := hρlow r hr.ge
    have hmem : ψs (polarPoint r 0 (1 / 2)) ∈ collarCore c u₁ := by
      rw [hψP r 0 _ hra.le, hr, hhalf,
        ← hline r₀ ⟨le_rfl, hr₀R⟩ (e'.symm (rimAt g 0)) 0 (e'.apply_symm_apply _),
        lineCollar_mem_collarCore_iff hc]
    have h := (hback _ hmem).2
    rw [norm_planeCoord_polarPoint (by linarith)] at h
    rw [← hr]
    exact hρ h
  have hρI : ∀ r ∈ Icc (3 * (g : ℝ) + 19 / 10) (3 * ((g : ℝ) + P.count) + 3),
      ρ r ∈ Ioo r₀ (3 * (g : ℝ) + 2) := fun r hr =>
    ⟨hρlo.trans_le (hρ.monotone hr.1), (hρ.monotone hr.2).trans_lt hρR⟩
  obtain ⟨T, hT, hTn, hTfwd, hTback, hTin, hTout⟩ := exists_sectorTwist g P.count
  have hTs : ∀ x, ‖planeCoord (T.symm x)‖ = ‖planeCoord x‖ ∧ T.symm x 2 = x 2 := fun x => by
    obtain ⟨h2, h3⟩ := hTn (T.symm x)
    rw [T.apply_symm_apply] at h2 h3
    exact ⟨h2.symm, h3.symm⟩
  let ψ := T.trans ψs
  have hψ : (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) ψ :=
    fun v => Manifold.Orientation.PreservesAt.comp (g := ψs) (f := T) (hψs _) (hT v)
      (ψs.mdifferentiable (by simp) _) (T.mdifferentiable (by simp) _)
  have hout : ∀ v ∈ standardHandlebodyUnion [g + P.count],
      ψ v ∈ standardHandlebodyUnion [g] := fun v hv => by
    obtain ⟨h1, -, h3⟩ := mem_standardHandlebodyUnion_singleton.1 hv
    push_cast at h1
    exact hfwd (T v) (by rw [(hTn v).1]; exact h1.le) (hTfwd v hv)
      (by rw [(hTn v).2]; exact Ioo_subset_Icc_self h3)
  have hin : collarCore c u₁ ⊆
      ψ '' (standardHandlebodyUnion [g + P.count] : Set (EuclideanSpace ℝ (Fin 3))) := fun x hx => by
    obtain ⟨h1, h2⟩ := hback (ψs.symm x) (by rwa [ψs.apply_symm_apply])
    exact ⟨T.symm (ψs.symm x), hTback _ h1 h2,
      show ψs (T (T.symm (ψs.symm x))) = x by rw [T.apply_symm_apply, ψs.apply_symm_apply]⟩
  -- the compact part of the outgoing side
  set dd := min d (1 / 20) with hdd
  set d' := min d (1 / 2) with hd'
  have hdd0 : 0 < dd := lt_min hd (by norm_num)
  have hd'0 : 0 < d' := lt_min hd (by norm_num)
  let W : Fin P.count → Set (ℝ × ℝ × ℝ) := fun i =>
    Icc (3 * (g : ℝ) + 3 / 2) (holeRadius (holeMiddle (g + i)) (3 / 2)) ×ˢ
      Icc (-(3 / 2)) (3 / 2) ×ˢ Icc d' (1 - d') ∩
      {x | 1 + dd ≤ x.2.1 ^ 2 + holeLevel (holeMiddle (g + i)) x.1 ^ 2}
  let outPart : Fin P.count → Set (EuclideanSpace ℝ (Fin 3)) := fun i =>
    (fun x : ℝ × ℝ × ℝ => T.symm
      (polarPoint x.1 (sectorAngle g P.count (sectorFactor P.count) i x.2.1) x.2.2)) '' W i
  have hangle : ∀ (i : Fin P.count) (θ : ℝ),
      |θ - rimAngle P.count i 0| ≤ 4 * sectorFactor P.count / 3 → θ ∈ Ioo (-π) π := fun i θ h => by
    obtain ⟨h1, h2⟩ := abs_le.1 h
    obtain ⟨h3, h4⟩ := rimAngle_mem i (t := 0) ⟨by norm_num, by norm_num⟩
    have : sectorFactor P.count ≤ 1 / 4 := hk'.trans (by gcongr; linarith)
    constructor <;> linarith [Real.pi_gt_three]
  have hcont : ∀ i, ∀ u : ℝ, |u| ≤ 3 / 2 →
      ContinuousAt (sectorAngle g P.count (sectorFactor P.count) i) u := fun i u hu =>
    continuousAt_const.add (contDiffAt_holeAngle _
      (hu.trans_lt (by linarith [three_le_holeMiddle (g + i)]))).continuousAt
  have hpolar : Continuous fun x : ℝ × ℝ × ℝ => polarPoint x.1 x.2.1 x.2.2 := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun m => ?_)
    fin_cases m <;> fun_prop
  have hout_cpt : IsCompact (⋃ i, outPart i) := isCompact_iUnion fun i => by
    have hB : IsCompact (Icc (3 * (g : ℝ) + 3 / 2) (holeRadius (holeMiddle (g + i)) (3 / 2)) ×ˢ
        Icc (-(3 / 2) : ℝ) (3 / 2) ×ˢ Icc d' (1 - d')) :=
      isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    have hf : ContinuousOn (fun x : ℝ × ℝ × ℝ =>
        x.2.1 ^ 2 + holeLevel (holeMiddle (g + i)) x.1 ^ 2)
        (Icc (3 * (g : ℝ) + 3 / 2) (holeRadius (holeMiddle (g + i)) (3 / 2)) ×ˢ
          Icc (-(3 / 2) : ℝ) (3 / 2) ×ˢ Icc d' (1 - d')) := by
      refine (continuous_fst.comp continuous_snd).continuousOn.pow 2 |>.add
        (ContinuousOn.pow ?_ 2)
      unfold holeLevel
      exact ((continuous_fst.pow 2).sub continuous_const).continuousOn.div
        (continuous_const.mul continuous_fst).continuousOn
        fun x hx => by linarith [hx.1.1]
    have hW : IsCompact (W i) :=
      hB.of_isClosed_subset (hf.preimage_isClosed_of_isClosed hB.isClosed isClosed_Ici)
        inter_subset_left
    refine hW.image_of_continuousOn (T.symm.continuous.comp_continuousOn fun x hx => ?_)
    exact (hpolar.continuousAt.comp (f := fun x : ℝ × ℝ × ℝ =>
      (x.1, sectorAngle g P.count (sectorFactor P.count) i x.2.1, x.2.2))
      (continuous_fst.continuousAt.prodMk (((hcont i _ (abs_le.2 hx.1.2.1)).comp
        (f := fun x : ℝ × ℝ × ℝ => x.2.1) (continuous_fst.comp continuous_snd).continuousAt).prodMk
        (continuous_snd.comp continuous_snd).continuousAt))).continuousWithinAt
  have hout_sub : (⋃ i, outPart i) ⊆
      (standardHandlebodyUnion [g + P.count] : Set (EuclideanSpace ℝ (Fin 3))) := by
    refine iUnion_subset fun i => ?_
    rintro _ ⟨⟨r, u, h⟩, ⟨⟨hr, hu, hh⟩, hs⟩, rfl⟩
    have hc3 := three_le_holeMiddle (g + i)
    have hchi : holeMiddle (g + i) ≤ 3 * ((g : ℝ) + P.count) := by
      have : ((i : ℕ) : ℝ) + 1 ≤ P.count := mod_cast i.2
      simp only [holeMiddle]; push_cast; linarith
    refine hTin i r u h hr.1 ?_ ((abs_le.2 hu).trans (by norm_num))
      ⟨hd'0.trans_le hh.1, by linarith [hh.2]⟩ (by linarith [mem_ofPred.1 hs])
    linarith [hr.2, (holeRadius_bounds hc3).2]
  obtain ⟨u₀', w, -, hKw, hinner, houter⟩ := exists_depths hc
    (isBoundaryCollar_cutSurface (g + P.count)) u₁ ψ hout hin hout_cpt hout_sub
  -- the boxes of the charts
  let box : Fin P.count → Set (EuclideanSpace ℝ (Fin 3)) := fun i =>
    (fun x : ℝ × ℝ × ℝ => polarPoint x.1 x.2.1 x.2.2) ''
      (Icc (3 * (g : ℝ) + 19 / 10) (3 * ((g : ℝ) + P.count) + 3) ×ˢ
        Icc (rimAngle P.count i 0 - 4 * sectorFactor P.count / 3)
          (rimAngle P.count i 0 + 4 * sectorFactor P.count / 3) ×ˢ Icc (-(ε / 2)) (1 + ε / 2))
  have hbox : ∀ i, IsCompact (box i) := fun i =>
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image hpolar
  have hboxg : ∀ i, ∀ x ∈ box i, ψs x ∈ standardHandlebodyUnion [g] ∧ ψs x ∉ collarCore c u₁ := by
    rintro i _ ⟨⟨r, θ, h⟩, ⟨hr, -, hh⟩, rfl⟩
    obtain ⟨hr1, hr2⟩ := hρI r hr
    have hra : 3 * (g : ℝ) + 3 / 2 ≤ r := by linarith [hr.1]
    refine ⟨?_, fun hK => ?_⟩
    · rw [hψP r θ h hra]
      refine mem_standardHandlebodyUnion_singleton.2 ⟨?_, fun j hj => ?_, ?_⟩
      · rw [norm_planeCoord_polarPoint (by linarith)]; exact hr2
      · refine lt_of_lt_of_le ?_ (norm_sub_norm_le _ _)
        have hj' : (j : ℝ) + 1 ≤ g := mod_cast hj
        rw [norm_planeCoord_polarPoint (by linarith), show Canon.holeCentre j =
          ((3 * ((j : ℝ) + 1) : ℝ) : ℂ) by simp [Canon.holeCentre], Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        linarith
      · have h1 : ε * (1 - 2 * ε) ≤ ε := by nlinarith
        constructor <;> simp [polarPoint] <;> nlinarith [hh.1, hh.2]
    · have h := (hback _ hK).2
      rw [norm_planeCoord_polarPoint (by linarith)] at h
      linarith [hr.1]
  obtain ⟨b₁, hb₁⟩ := exists_subset_openCore hc
    (K := ψs '' ⋃ i, box i) ((isCompact_iUnion hbox).image ψs.continuous) (by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exact (hboxg i x hi).1)
  set u₀ := min (min u₀' b₁) (δ (ρ (3 * ((g : ℝ) + P.count) + 3))) - 1 with hu₀
  have hlast : (3 * ((g : ℝ) + P.count) + 3) ∈
      Icc (3 * (g : ℝ) + 19 / 10) (3 * ((g : ℝ) + P.count) + 3) := ⟨by linarith, le_rfl⟩
  have hu₀' : u₀ < δ (ρ (3 * ((g : ℝ) + P.count) + 3)) ∧ u₀ < b₁ ∧ u₀ < u₀' := by
    refine ⟨?_, ?_, ?_⟩ <;>
      linarith [min_le_left (min u₀' b₁) (δ (ρ (3 * ((g : ℝ) + P.count) + 3))),
        min_le_right (min u₀' b₁) (δ (ρ (3 * ((g : ℝ) + P.count) + 3))),
        min_le_left u₀' b₁, min_le_right u₀' b₁]
  have hu : u₀ < u₁ :=
    hu₀'.1.trans (hδ ⟨le_rfl, hr₀R⟩ (Ioo_subset_Ico_self (hρI _ hlast)) (hρI _ hlast).1)
  have hdrop : openCore c u₀' ⊆ openCore c u₀ :=
    (openCore_subset_collarCore _).trans (collarCore_subset_openCore hu₀'.2.2)
  obtain ⟨D, C, j₁, j₂, hgl, hD0, hj₁, hj₂, hr₁, hr₂, -, -⟩ :=
    exists_isGluing_cutModel hc (g + P.count) hu w ψ hψ hinner (houter.trans hdrop)
  have hband : ∀ i, ∀ x ∈ box i, ∃ q : ℝ × S.surface.carrier,
      q.1 ∈ Ioo u₀ u₁ ∧ lineCollar c q = ψs x := fun i x hx => by
    have h0 : ψs x ∈ openCore c u₀ := hb₁ u₀ hu₀'.2.1.le
      (mem_image_of_mem _ (mem_iUnion.2 ⟨i, hx⟩))
    have h1 := (hboxg i x hx).2
    obtain ⟨q, hq⟩ := exists_lineCollar_eq (openCore_subset_collarCore _ h0)
      fun h => h1 (openCore_subset_collarCore _ h)
    rw [← hq] at h0 h1
    exact ⟨q, ⟨(lineCollar_mem_openCore_iff hc).1 h0,
      not_le.1 fun h => h1 ((lineCollar_mem_collarCore_iff hc).2 h)⟩, hq⟩
  have hcoord : ∀ z : (cylinder S.surface).carrier, ∀ q : ℝ × S.surface.carrier,
      cylinderLine c u₀ u₁ z = lineCollar c q →
        u₀ + (u₁ - u₀) * ((cylinderDiffeomorph S.surface z).1 : ℝ) = q.1 ∧
          (cylinderDiffeomorph S.surface z).2 = q.2 := fun z q h =>
    Prod.ext_iff.1 (injective_lineCollar hc h :)
  -- the charts
  choose σ β qh hsm hpos hσid hσI hσhi hβ hqid hqI using
    fun i : Fin P.count => exists_sectorSquashes g P.count i hε
  let R : Fin P.count → ℝ → ℝ := fun i v => holeRadius (holeMiddle (g + i)) (σ i v)
  let θc : Fin P.count → ℝ → ℝ := fun i u =>
    sectorAngle g P.count (sectorFactor P.count) i (β i (u - 3))
  let chart : Fin P.count → Space → Space := fun i => polarChart (R i) (θc i) (qh i)
  have hc1 : ∀ i : Fin P.count, 1 < holeMiddle (g + i) := fun i => by
    linarith [three_le_holeMiddle (g + i)]
  have hθ : ∀ i u, |θc i u - rimAngle P.count i 0| ≤ 4 * sectorFactor P.count / 3 := fun i u =>
    abs_sectorAngle_sub_le hk i ((hβ i).2 _)
  have hR0 : ∀ i v, 0 < R i v := fun i v => holeRadius_pos (hc1 i) _
  have hRs : ∀ i, ContDiff ℝ ∞ (R i) := fun i =>
    (contDiff_holeRadius (hc1 i)).comp (hsm i).1
  have hRd : ∀ i v, 0 < deriv (R i) v := fun i v => by
    show 0 < deriv (holeRadius (holeMiddle (g + i)) ∘ σ i) v
    rw [deriv_comp v ((contDiff_holeRadius (hc1 i)).differentiable (by simp) _)
      ((hsm i).1.differentiable (by simp) _)]
    exact mul_pos (deriv_holeRadius_pos (hc1 i) _) ((hpos i).1 v)
  have hθs : ∀ i, ContDiff ℝ ∞ (θc i) := fun i => contDiff_iff_contDiffAt.2 fun u => by
    have h := contDiffAt_holeAngle (sectorFactor P.count) (c := holeMiddle (g + i))
      (u := β i (u - 3)) (((hβ i).2 _).trans_lt (by linarith [three_le_holeMiddle (g + i)]))
    exact contDiffAt_const.add (h.comp u (f := fun u => β i (u - 3))
      ((hsm i).2.1.comp (contDiff_id.sub contDiff_const)).contDiffAt)
  have hθd : ∀ i u, deriv (θc i) u < 0 := fun i u => by
    obtain ⟨D, hD, hD0⟩ := exists_hasDerivAt_holeAngle hk (c := holeMiddle (g + i))
      (u := β i (u - 3)) (((hβ i).2 _).trans_lt (by linarith [three_le_holeMiddle (g + i)]))
    have hb := ((hsm i).2.1.differentiable (by simp) (u - 3)).hasDerivAt
    have h : HasDerivAt (θc i) (D * deriv (β i) (u - 3)) u :=
      ((hD.comp u ((hb.comp u ((hasDerivAt_id u).sub_const 3)))).const_add _).congr_deriv
        (by simp)
    rw [h.deriv]
    exact mul_neg_of_neg_of_pos hD0 ((hpos i).2.1 _)
  have hinj : ∀ i, Injective (chart i) := fun i =>
    polarChart_injective (hRd i) (hθd i) (hpos i).2.2 (hR0 i) fun s t => by
      obtain ⟨h1, h2⟩ := hangle i _ (hθ i s)
      obtain ⟨h3, h4⟩ := hangle i _ (hθ i t)
      rw [abs_lt]
      constructor <;> linarith
  have hchart : ∀ i p, chart i p ∈ box i := fun i p =>
    ⟨(R i (p 1), θc i (p 0), qh i (p 2)), ⟨hσI i _, ⟨by linarith [(abs_le.1 (hθ i (p 0))).1],
      by linarith [(abs_le.1 (hθ i (p 0))).2]⟩, hqI i _⟩, rfl⟩
  let Φ : Fin P.count → Space → (cylinder S.surface).carrier := fun i p =>
    cylinderPoint c u₀ u₁ (ψs (chart i p))
  have hΦl : ∀ i, ∀ x ∈ box i, cylinderLine c u₀ u₁ (cylinderPoint c u₀ u₁ (ψs x)) = ψs x :=
    fun i x hx => by
    obtain ⟨q, hq, e⟩ := hband i x hx
    rw [← e]
    exact cylinderLine_cylinderPoint hc hu (Ioo_subset_Icc_self hq)
  have hline' : ∀ i p, cylinderLine c u₀ u₁ (Φ i p) = ψs (chart i p) := fun i p =>
    hΦl i _ (hchart i p)
  have hchartl := fun i : Fin P.count =>
    isLocalDiffeomorph_polarChart (hRs i) (hθs i) (hsm i).2.2 (hR0 i) (hRd i) (hθd i) (hpos i).2.2
  have hloc : ∀ i p, IsLocalDiffeomorphAt (𝓡 3) (𝓡∂ (2 + 1)) ∞ (Φ i) p ∧
      (Manifold.Orientation.euclidean 3).PreservesAt (cylinder S.surface).orientation (Φ i) p :=
    fun i p => by
    obtain ⟨q, hq, e⟩ := hband i _ (hchart i p)
    obtain ⟨hP, hPo⟩ := isLocalDiffeomorphAt_cylinderPoint hc hu hq
    rw [e] at hP hPo
    have hA : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (ψs ∘ chart i) p :=
      ((hchartl i).1 p).comp _ _ (ψs.isLocalDiffeomorph _)
    refine ⟨hA.comp _ _ hP, ?_⟩
    exact Manifold.Orientation.PreservesAt.comp (g := cylinderPoint c u₀ u₁) (f := ψs ∘ chart i)
      hPo (Manifold.Orientation.PreservesAt.comp (g := ψs) (f := chart i) (hψs _) ((hchartl i).2 p)
        (ψs.mdifferentiable (by simp) _) ((hchartl i).1.mdifferentiable (by simp) _))
      (hP.mdifferentiableAt (by simp)) (hA.mdifferentiableAt (by simp))
  have hΦinj : ∀ i, Injective (Φ i) := fun i p p' h => by
    have h' := congrArg (cylinderLine c u₀ u₁) h
    rw [hline', hline'] at h'
    exact hinj i (ψs.injective h')
  -- the closed images of the boxes
  let shut : Fin P.count → Set (cylinder S.surface).carrier := fun i =>
    cylinderPoint c u₀ u₁ '' (ψs '' box i)
  have hshut : ∀ i, closure (range (Φ i)) ⊆ shut i := fun i => by
    refine closure_minimal ?_ (((hbox i).image ψs.continuous).image_of_continuousOn ?_).isClosed
    · rintro _ ⟨p, rfl⟩
      exact mem_image_of_mem _ (mem_image_of_mem _ (hchart i p))
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨q, hq, e⟩ := hband i x hx
      rw [← e]
      exact (isLocalDiffeomorphAt_cylinderPoint hc hu
        hq).1.contMDiffAt.continuousAt.continuousWithinAt
  -- the lines
  let τ : Fin P.count → ℝ → ℝ := fun i v =>
    ((cylinderDiffeomorph S.surface (Φ i !₂[3, v, 1 / 2])).1 : ℝ)
  have hhalfq : ∀ i, qh i (1 / 2) = 1 / 2 := fun i => hqid i _ ⟨by norm_num, by norm_num⟩
  have hτ' : ∀ (i : Fin P.count) (u v : ℝ) (x : S.surface.carrier), |u| ≤ 3 / 2 →
      e' x = rimAt g (sectorAngle g P.count (sectorFactor P.count) i u) →
      u₀ + (u₁ - u₀) *
          ((cylinderDiffeomorph S.surface (Φ i !₂[3 + u, v, 1 / 2])).1 : ℝ) = δ (ρ (R i v)) ∧
        (cylinderDiffeomorph S.surface (Φ i !₂[3 + u, v, 1 / 2])).2 = x := fun i u v x hu' hx => by
    refine hcoord _ (δ (ρ (R i v)), x) ?_
    rw [hline', hline _ (Ioo_subset_Ico_self (hρI _ (hσI i v))) x _ hx]
    simp only [chart, polarChart]
    rw [hψP _ _ _ (by linarith [(hσI i ((!₂[3 + u, v, 1 / 2] : Space) 1)).1])]
    simp [θc, (hβ i).1 u (abs_le.1 hu'), R]
    rw [← one_div, hhalfq, hhalf]
  have hlams : ∀ {s : ℝ}, s ∈ Icc (-1 : ℝ) 1 → |lam * s| ≤ 3 / 2 := fun {s} hs => by
    rw [abs_mul, abs_of_pos hlam.1]
    nlinarith [hlam.2, abs_le.2 hs, abs_nonneg s, hlam.1]
  have hd10 : 0 < u₁ - u₀ := sub_pos.2 hu
  have hτ : ∀ i v, u₀ + (u₁ - u₀) * τ i v = δ (ρ (R i v)) := fun i v => by
    have h := (hτ' i 0 v (e'.symm (rimAt g (sectorAngle g P.count (sectorFactor P.count) i 0)))
      (by norm_num) (e'.apply_symm_apply _)).1
    rwa [add_zero] at h
  have hsmono : ∀ i, StrictMono (R i) := fun i => strictMono_of_deriv_pos (hRd i)
  have hτanti : ∀ i, StrictAnti (τ i) := fun i v v' hv => by
    have h := hδ (Ioo_subset_Ico_self (hρI _ (hσI i v))) (Ioo_subset_Ico_self (hρI _ (hσI i v')))
      (hρ (hsmono i hv))
    rw [← hτ, ← hτ] at h
    nlinarith
  have hτsm : ∀ i, ContDiff ℝ ∞ (τ i) := fun i => by
    have hl : ContDiff ℝ ∞ fun v : ℝ => (!₂[3, v, 1 / 2] : Space) := contDiff_piLp' 2 fun m => by
      fin_cases m
      exacts [contDiff_const, contDiff_id, contDiff_const]
    exact (contMDiff_subtypeVal_Icc.comp (contMDiff_fst.comp
      ((cylinderDiffeomorph S.surface).contMDiff.comp
        ((show IsLocalDiffeomorph (𝓡 3) (𝓡∂ (2 + 1)) ∞ (Φ i) from
          fun p => (hloc i p).1).contMDiff.comp hl.contMDiff)))).contDiff
  set tlo := (δ (ρ (3 * ((g : ℝ) + P.count) + 3)) - u₀) / (u₁ - u₀) with htlo
  set thi := (δ (ρ (3 * (g : ℝ) + 19 / 10)) - u₀) / (u₁ - u₀) with hthi
  have hfirst : (3 * (g : ℝ) + 19 / 10) ∈
      Icc (3 * (g : ℝ) + 19 / 10) (3 * ((g : ℝ) + P.count) + 3) := ⟨le_rfl, by linarith⟩
  have htlo0 : 0 < tlo := div_pos (sub_pos.2 hu₀'.1) hd10
  have hthi1 : thi < 1 := by
    rw [hthi, div_lt_one hd10]
    linarith [hδ ⟨le_rfl, hr₀R⟩ (Ioo_subset_Ico_self (hρI _ hfirst)) hρlo]
  have hδle : ∀ {r r'}, r ∈ Icc (3 * (g : ℝ) + 19 / 10) (3 * ((g : ℝ) + P.count) + 3) →
      r' ∈ Icc (3 * (g : ℝ) + 19 / 10) (3 * ((g : ℝ) + P.count) + 3) → r ≤ r' →
      δ (ρ r') ≤ δ (ρ r) := fun {r r'} hr hr' h =>
    hδ.antitoneOn (Ioo_subset_Ico_self (hρI _ hr)) (Ioo_subset_Ico_self (hρI _ hr'))
      (hρ.monotone h)
  have hτb : ∀ i v, τ i v ∈ Icc tlo thi := fun i v => by
    have h1 := hδle (hσI i v) hlast (hσI i v).2
    have h2 := hδle hfirst (hσI i v) (hσI i v).1
    rw [← hτ] at h1 h2
    constructor
    · rw [htlo, div_le_iff₀ hd10]; linarith
    · rw [hthi, le_div_iff₀ hd10]; linarith
  have hbdd : ∀ i, BddBelow (range (τ i)) ∧ BddAbove (range (τ i)) := fun i =>
    ⟨⟨tlo, by rintro _ ⟨v, rfl⟩; exact (hτb i v).1⟩,
      ⟨thi, by rintro _ ⟨v, rfl⟩; exact (hτb i v).2⟩⟩
  -- the band over an interval
  have hstem : ∀ (j : Fin P.count), ∀ s ∈ Icc (-1 : ℝ) 1, ∀ z : (cylinder S.surface).carrier,
      (cylinderDiffeomorph S.surface z).2 = P.interval j s →
      ∃ r, ρ r ∈ Ico r₀ (3 * (g : ℝ) + 2) ∧ 3 * (g : ℝ) + 3 / 2 < r ∧
        δ (ρ r) = u₀ + (u₁ - u₀) * ((cylinderDiffeomorph S.surface z).1 : ℝ) ∧
        cylinderLine c u₀ u₁ z = ψs (polarPoint r
          (sectorAngle g P.count (sectorFactor P.count) j (lam * s)) (1 / 2)) := fun j s hs z hz => by
    have hle : u₀ + (u₁ - u₀) * ((cylinderDiffeomorph S.surface z).1 : ℝ) ≤ δ r₀ := by
      have := (cylinderDiffeomorph S.surface z).1.2.2
      show _ ≤ u₁
      nlinarith
    obtain ⟨r', hr', hr'e⟩ := hδs _ hle
    obtain ⟨r, rfl⟩ := hρs r'
    have hra := hρlow r hr'.1
    refine ⟨r, hr', hra, hr'e, ?_⟩
    rw [hψP r _ _ hra.le, hhalf, ← hline _ hr' (P.interval j s) _ (harc j s hs), hr'e, ← hz]
    rfl
  refine ⟨D, C, j₁, j₂, Φ, τ, fun i => sInf (range (τ i)), fun i => sSup (range (τ i)), hgl, hD0,
    hj₁, hj₂, fun i => ?_, ?_, fun i => ?_, fun i p hp2 hp0 hp1 hsum => ?_, fun i p hp => ?_,
    fun i => ?_, fun i s hs v => ?_, fun i j p s hs h => ?_, fun i s hs z hz => ⟨fun ht => ?_,
      fun ht => ?_⟩⟩
  · have hl : IsLocalDiffeomorph (𝓡 3) (𝓡∂ (2 + 1)) ∞ (Φ i) := fun p => (hloc i p).1
    refine ⟨hl.isLocalHomeomorph.isOpenEmbedding_of_injective (hΦinj i), hl,
      fun p => (hloc i p).2, ?_⟩
    have h1 : Canon.IsOrientationPreserving (Canon.standardOrientation 3)
        (cylinder S.surface).orientation.toOther (Φ i) := by
      rw [← Manifold.Orientation.toOther_euclidean]
      exact (Manifold.Orientation.preserves_toOther_iff _ _ _).2 fun p => (hloc i p).2
    exact Canon.Skein.isPositiveEmbedding_of_isOrientationPreserving
      ((cylinder S.surface).toOtherDiffeomorph.contMDiff.comp hl.contMDiff)
      ((cylinder S.surface).toOtherDiffeomorph.injective.comp (hΦinj i))
      ((cylinder S.surface).isOrientationPreserving_toOtherDiffeomorph.comp h1
        ((cylinder S.surface).toOtherDiffeomorph.mdifferentiable (by simp))
        (hl.mdifferentiable (by simp)))
  · refine fun i j hij => Disjoint.mono (hshut i) (hshut j) (disjoint_left.2 ?_)
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ ⟨_, ⟨y, hy, rfl⟩, hxy⟩
    have h := congrArg (cylinderLine c u₀ u₁) hxy
    rw [hΦl i x hx, hΦl j y hy] at h
    obtain rfl := ψs.injective h
    obtain ⟨⟨r, θ, t⟩, ⟨hr, hθi, -⟩, rfl⟩ := hx
    obtain ⟨⟨r', θ', t'⟩, ⟨hr', hθj, -⟩, hxy'⟩ := hy
    have hi : |θ - rimAngle P.count i 0| ≤ 4 * sectorFactor P.count / 3 :=
      abs_le.2 ⟨by linarith [hθi.1], by linarith [hθi.2]⟩
    have hj : |θ' - rimAngle P.count j 0| ≤ 4 * sectorFactor P.count / 3 :=
      abs_le.2 ⟨by linarith [hθj.1], by linarith [hθj.2]⟩
    obtain ⟨-, rfl, -⟩ := eq_of_polarPoint_eq (by linarith [hr'.1]) (by linarith [hr.1])
      (hangle j _ hj) (hangle i _ hi) hxy'
    exact hij (eq_of_abs_sub_rimAngle_lt hk' hi hj)
  · refine (hshut i).trans ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨q, hq, e⟩ := hband i x hx
    have h := (hcoord _ q ((hΦl i x hx).trans e.symm)).1
    constructor <;> nlinarith [hq.1, hq.2]
  · rw [hr₁]
    simp only [mem_ofPred_eq, not_not, hline']
    have hp1' : σ i (p 1) ≤ 3 / 2 := by
      have := (strictMono_of_deriv_pos (hpos i).1).monotone hp1
      rwa [hσid i (3 / 2) ⟨by norm_num, le_rfl⟩] at this
    refine ⟨T.symm (chart i p), hKw (mem_iUnion.2 ⟨i, (R i (p 1), p 0 - 3, p 2),
      ⟨⟨⟨by linarith [(hσI i (p 1)).1], (strictMono_holeRadius (hc1 i)).monotone hp1'⟩,
        abs_le.1 hp0, ⟨(min_le_left _ _).trans hp2.1, hp2.2.trans ?_⟩⟩, ?_⟩, ?_⟩),
      show ψs (T (T.symm _)) = _ by rw [T.apply_symm_apply]⟩
    · linarith [min_le_left d (1 / 2)]
    · show 1 + dd ≤ (p 0 - 3) ^ 2 + holeLevel _ (R i (p 1)) ^ 2
      rw [holeLevel_holeRadius (hc1 i)]
      rcases le_or_gt (-(21 / 20)) (p 1) with h | h
      · rw [hσid i _ ⟨h, hp1⟩]
        linarith [min_le_left d (1 / 20)]
      · have := (strictMono_of_deriv_pos (hpos i).1) h
        rw [hσid i (-(21 / 20)) ⟨le_rfl, by norm_num⟩] at this
        nlinarith [min_le_right d (1 / 20)]
    · show T.symm _ = T.symm _
      simp only [chart, polarChart, θc]
      rw [(hβ i).1 _ (abs_le.1 hp0), hqid i _ ⟨by linarith [hp2.1], by linarith [hp2.2]⟩]
  · rw [hr₂]
    simp only [mem_ofPred_eq, hline']
    rintro ⟨v, hv, hev⟩
    have hv' : T.symm (chart i p) ∈ standardHandlebodyUnion [g + P.count] := by
      rw [← show T v = chart i p from ψs.injective hev, T.symm_apply_apply]
      exact collarCore_subset _ hv
    rcases hp with h | h | h | h
    · have h0 : |p 0 - 3| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
      have h1 : |p 1| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
      refine hTout i (R i (p 1)) (p 0 - 3) (qh i (p 2)) (hR0 i _) ?_ ?_
      · show (p 0 - 3) ^ 2 + holeLevel _ (R i (p 1)) ^ 2 ≤ 1
        rw [holeLevel_holeRadius (hc1 i),
          hσid i _ ⟨by linarith [(abs_le.1 h1).1], by linarith [(abs_le.1 h1).2]⟩]
        exact h
      · simpa [chart, polarChart, θc, (hβ i).1 (p 0 - 3)
          ⟨by linarith [(abs_le.1 h0).1], by linarith [(abs_le.1 h0).2]⟩] using hv'
    all_goals
      obtain ⟨g1, -, g3⟩ := mem_standardHandlebodyUnion_singleton.1 hv'
      rw [(hTs _).1] at g1
      rw [(hTs _).2] at g3
      simp only [chart, polarChart, norm_planeCoord_polarPoint (hR0 i _).le] at g1
      replace g3 : qh i (p 2) ∈ Ioo (0 : ℝ) 1 := by simpa [chart, polarChart, polarPoint] using g3
      push_cast at g1
    · have := (strictMono_of_deriv_pos (hpos i).2.2).monotone h
      rw [hqid i 0 ⟨le_rfl, zero_le_one⟩] at this
      linarith [g3.1]
    · have := (strictMono_of_deriv_pos (hpos i).2.2).monotone h
      rw [hqid i 1 ⟨zero_le_one, le_rfl⟩] at this
      linarith [g3.2]
    · linarith [hσhi i _ h]
  · refine ⟨hτanti i, hτsm i, ?_, ?_, ?_⟩
    · exact htlo0.trans_le (le_csInf (range_nonempty _) (by rintro _ ⟨v, rfl⟩; exact (hτb i v).1))
    · exact (csSup_le (range_nonempty _) (by rintro _ ⟨v, rfl⟩; exact (hτb i v).2)).trans_lt hthi1
    · refine Subset.antisymm ?_ ((isConnected_range (hτsm i).continuous).Ioo_csInf_csSup_subset
        (hbdd i).1 (hbdd i).2)
      rintro _ ⟨v, rfl⟩
      exact ⟨(csInf_le (hbdd i).1 (mem_range_self (v + 1))).trans_lt (hτanti i (lt_add_one v)),
        (hτanti i (sub_one_lt v)).trans_le (le_csSup (hbdd i).2 (mem_range_self (v - 1)))⟩
  · obtain ⟨h1, h2⟩ := hτ' i (lam * s) v (P.interval i s) (hlams hs) (harc i s hs)
    exact ⟨mul_left_cancel₀ hd10.ne' (by linarith [hτ i v]), h2⟩
  · obtain ⟨r, hr, hra, -, hz⟩ := hstem j s hs _ h
    rw [hline'] at hz
    obtain ⟨-, eθ, eh⟩ := eq_of_polarPoint_eq (hR0 i _) (by linarith)
      (hangle i _ (hθ i _)) (sectorAngle_mem hk' hk j ((hlams hs).trans (by norm_num)))
      (ψs.injective hz)
    obtain rfl : j = i := (eq_of_abs_sub_rimAngle_lt hk' (hθ i (p 0))
      (eθ ▸ abs_sectorAngle_sub_le hk j ((hlams hs).trans (by norm_num)))).symm
    have h3 := three_le_holeMiddle (g + j)
    have e0 : β j (p 0 - 3) = β j (lam * s) := by
      rw [(hβ j).1 _ (abs_le.1 (hlams hs))]
      exact (strictAntiOn_holeAngle hk).injOn (abs_lt.1 (((hβ j).2 _).trans_lt (by linarith)))
        (abs_lt.1 ((hlams hs).trans_lt (by linarith))) (add_left_cancel eθ)
    refine ⟨rfl, by linarith [(strictMono_of_deriv_pos (hpos j).2.1).injective e0], ?_⟩
    exact (strictMono_of_deriv_pos (hpos j).2.2).injective (eh.trans (hhalfq j).symm)
  · rw [hr₂]
    obtain ⟨r, hr, hra, hrd, hz'⟩ := hstem i s hs z hz
    rintro ⟨v, hv, hev⟩
    have hv' := mem_standardHandlebodyUnion_singleton.1 (collarCore_subset _ hv)
    rw [hz'] at hev
    have hle : δ (ρ r) ≤ δ (ρ (R i (11 / 2))) := by rw [hrd, ← hτ]; nlinarith
    have hRr := hρ.le_iff_le.1 ((hδ.le_iff_ge hr (Ioo_subset_Ico_self (hρI _ (hσI i _)))).1 hle)
    have hn := (hTn v).1
    rw [show T v = polarPoint r _ (1 / 2) from ψs.injective hev,
      norm_planeCoord_polarPoint (by linarith)] at hn
    have g1 := hv'.1
    push_cast at g1
    linarith [hσhi i (11 / 2) le_rfl]
  · rw [hr₁]
    simp only [mem_ofPred_eq, not_not]
    obtain ⟨r, hr, hra, hrd, hz'⟩ := hstem i s hs z hz
    have hle : δ (ρ (R i (-(3 / 2)))) ≤ δ (ρ r) := by rw [hrd, ← hτ]; nlinarith
    have hRr := hρ.le_iff_le.1 ((hδ.le_iff_ge (Ioo_subset_Ico_self (hρI _ (hσI i _))) hr).1 hle)
    have hσlt : σ i (-(3 / 2)) < -(21 / 20) := by
      have := strictMono_of_deriv_pos (hpos i).1 (show (-(3 / 2) : ℝ) < -(21 / 20) by norm_num)
      rwa [hσid i (-(21 / 20)) ⟨le_rfl, by norm_num⟩] at this
    have hlev : holeLevel (holeMiddle (g + i)) r ≤ σ i (-(3 / 2)) :=
      (holeLevel_le_iff (hc1 i) (by linarith)).2 hRr
    refine ⟨T.symm (polarPoint r (sectorAngle g P.count (sectorFactor P.count) i (lam * s))
        (1 / 2)), hKw (mem_iUnion.2 ⟨i, (r, lam * s, 1 / 2),
      ⟨⟨⟨hra.le, hRr.trans ((strictMono_holeRadius (hc1 i)).monotone (by linarith))⟩,
        abs_le.1 (hlams hs), ⟨min_le_right _ _, ?_⟩⟩, ?_⟩, rfl⟩), ?_⟩
    · linarith [min_le_right d (1 / 2)]
    · show 1 + dd ≤ (lam * s) ^ 2 + holeLevel (holeMiddle (g + i)) r ^ 2
      nlinarith [min_le_right d (1 / 20)]
    · rw [hz']
      show ψs (T (T.symm _)) = _
      rw [T.apply_symm_apply]

end GilmerMasbaum

end
