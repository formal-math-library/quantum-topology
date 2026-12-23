/-
Smooth compressing discs of a side.
-/
import Canon.Lemmas.Manifold3.Sweep.SpansIn
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.LevelSurface
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.EssentialDisc
import Canon.Other.Proofs.Lemmas.Manifold.Surface.NullhomotopicCurve
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold

/-!
# Smooth compressing discs of a side

A loop of the edge of a compact side, essential there and null in the side, gives a meridian chart
of the side moved to a small height with a rim that bounds no disc in the moved edge.  The flow
that lowers the function carries its disc to a smooth disc of the side itself, transverse to the
edge along the rim, with a rim that bounds no singular disc in the edge.

## Main results

* `WaldhausenSphere.Sweep.exists_sideDisc`
-/

open Set Metric Filter Function Topology Canon Canon.Chartwise Manifold3.Sweep
open scoped Manifold ContDiff

noncomputable section

namespace WaldhausenSphere.Sweep

variable {N : Type*} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {h : N → ℝ}

/-- A simple loop of a compact regular level which spans in it is the rim of a disc there. -/
theorem boundsDiscIn_of_spansIn (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) {u : ℂ → N}
    (hi : InjOn u (sphere 0 1)) (hs : SpansIn u {x | h x = 0}) :
    BoundsDiscIn {x | h x = 0} (u '' sphere 0 1) := by
  classical
  obtain ⟨F, hF, hFS, hFu⟩ := hs
  set z₀ : {x | h x = 0} := ⟨F 0, hFS (by simp)⟩
  let F' : ℂ → {x | h x = 0} := fun z =>
    if hz : z ∈ closedBall (0 : ℂ) 1 then ⟨F z, hFS hz⟩ else z₀
  have hF' : ∀ z ∈ closedBall (0 : ℂ) 1, (F' z : N) = F z := fun z hz =>
    congrArg Subtype.val (dif_pos hz)
  have hF'c : ContinuousOn F' (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict, IsInducing.subtypeVal.continuous_iff]
    exact (continuousOn_iff_continuous_domRestrict.1 hF).congr fun z => (hF' z z.2).symm
  have hsph : ∀ z ∈ sphere (0 : ℂ) 1, (F' z : N) = u z := fun z hz =>
    (hF' z (sphere_subset_closedBall hz)).trans (hFu hz)
  obtain ⟨G, hG, hGs⟩ := exists_isDiscMap_of_injOn_sphere
    (hasPlaneCharts_of_manifoldInterior_eq_univ
      (manifoldBoundary_eq_empty_iff.1 (manifoldBoundary_zeros_eq_empty hh hreg)))
    hF'c fun z hz w hw e => hi hz hw (by rw [← hsph z hz, ← hsph w hw, e])
  let ι := Complex.orthonormalBasisOneI.repr
  have hm : ∀ p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ι.symm p ∈ closedBall (0 : ℂ) 1 := fun p => mem_closedBall_zero_iff.2
    ((ι.symm.norm_map _).trans_le (mem_closedBall_zero_iff.1 p.2))
  refine ⟨fun p => (G (ι.symm p) : N), (continuous_subtype_val.comp
      (hG.continuousOn.comp_continuous (ι.symm.continuous.comp continuous_subtype_val)
        hm)).isClosedEmbedding (fun p q e =>
      Subtype.ext (ι.symm.injective (hG.injOn (hm p) (hm q) (Subtype.ext e)))) |>.isEmbedding,
    range_subset_iff.2 fun p => (G _).2, ?_⟩
  have himg : (fun z => (G z : N)) '' sphere 0 1 = u '' sphere 0 1 := by
    rw [← image_image Subtype.val, hGs, image_image]
    exact image_congr hsph
  rw [← himg]
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨ι.symm p, by simpa using hp, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨ι z, by simp [mem_sphere_zero_iff_norm.1 hz]⟩,
      by simp [mem_sphere_zero_iff_norm.1 hz], by simp⟩

variable [SigmaCompactSpace N]

omit [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  [SigmaCompactSpace N] in
/-- A loop null in the side bounds a singular disc there, read on the Euclidean disc. -/
theorem exists_euclideanDisc {γ : C(Circle, {x // h x = 0})}
    {j : C({x // h x = 0}, {x // 0 ≤ h x})} (hj : ∀ x, (j x : N) = x)
    (hjγ : (j.comp γ).Nullhomotopic) :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → N)
      (c : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, {x // h x = 0})),
      ContinuousOn F (closedBall 0 1) ∧ (∀ p ∈ closedBall 0 1, 0 ≤ h (F p)) ∧
      (∀ p, (c p : N) = F p) ∧ (c.Nullhomotopic → γ.Nullhomotopic) := by
  classical
  let ι := Complex.orthonormalBasisOneI.repr
  obtain ⟨F, hF⟩ := exists_disc_extension_of_nullhomotopic hjγ
  let F₀ : EuclideanSpace ℝ (Fin 2) → N := fun p =>
    if hp : p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 then (F ⟨p, hp⟩ : N) else γ 1
  have hF₀ : ∀ p (hp : p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1), F₀ p = F ⟨p, hp⟩ :=
    fun p hp => dif_pos hp
  let r : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, Circle) :=
    ⟨fun p => ⟨ι.symm p, mem_sphere_zero_iff_norm.2 (by simp)⟩,
      Continuous.subtype_mk (by fun_prop) _⟩
  let r' : C(Circle, sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ⟨fun z => ⟨ι z, mem_sphere_zero_iff_norm.2 ((ι.norm_map _).trans (Circle.norm_coe z))⟩,
      Continuous.subtype_mk (by fun_prop) _⟩
  refine ⟨F₀, γ.comp r, ?_, fun p hp => ?_, fun p => ?_, fun hn => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp F.continuous).congr fun p => (hF₀ p p.2).symm
  · rw [hF₀ p hp]
    exact (F ⟨p, hp⟩).2
  · have hp := sphere_subset_closedBall p.2
    have hz : ι (r p : ℂ) = p := ι.apply_symm_apply p
    have he : F ⟨ι (r p : ℂ), hz.symm ▸ hp⟩ = j (γ (r p)) := hF (r p) _
    rw [hF₀ _ hp, show F ⟨(p : EuclideanSpace ℝ (Fin 2)), hp⟩ = j (γ (r p)) from
      (congrArg F (Subtype.ext hz.symm)).trans he, hj]
    rfl
  · rw [show γ = (γ.comp r).comp r' from ContinuousMap.ext fun z => congrArg γ
      (Subtype.ext (ι.symm_apply_apply _).symm)]
    exact hn.comp_left r'

/-- An essential loop of the edge that is null in the side gives a smooth embedded disc of the
side, transverse to the edge along an essential rim, and a point of the open side off it. -/
theorem exists_sideDisc (hh : IsCompactSide h) {γ : C(Circle, {x // h x = 0})}
    (hγ : ¬ γ.Nullhomotopic) {j : C({x // h x = 0}, {x // 0 ≤ h x})}
    (hj : ∀ x, (j x : N) = x) (hjγ : (j.comp γ).Nullhomotopic) :
    ∃ (D : ℂ → N) (U : Set ℂ) (q : N), IsOpen U ∧ closedBall 0 1 ⊆ U ∧
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ D U ∧ InjOn D (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, ∃ P : N → ℂ,
        ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ P (D z) ∧ ∀ᶠ v in 𝓝 z, P (D v) = v) ∧
      (∀ z ∈ sphere (0 : ℂ) 1, h (D z) = 0 ∧ fderiv ℝ (h ∘ D) z ≠ 0) ∧
      (∀ z ∈ ball (0 : ℂ) 1, 0 < h (D z)) ∧ ¬ SpansIn D {x | h x = 0} ∧
      0 < h q ∧ q ∉ D '' closedBall 0 1 := by
  obtain ⟨F, c, hF, hF0, hc0, hcn⟩ := exists_euclideanDisc hj hjγ
  obtain ⟨δ, hδ, hε⟩ := hh.exists_essential_meridianChart hF hF0 c hc0 fun hn => hγ (hcn hn)
  have hzc : IsCompact {x | h x = 0} :=
    hh.isCompact.of_isClosed_subset (isClosed_eq hh.contMDiff.continuous continuous_const)
      fun x hx => (show h x = 0 from hx).ge
  obtain ⟨Φ, X, δ₀, Ω, hc, hzΩ, -, hδ₀⟩ := exists_isFlowCollar isOpen_univ
    hh.contMDiff.contMDiffOn hzc (subset_univ _) (fun x hx => hh.regular x hx) fun x hx => hx
  obtain ⟨δ₁, hδ₁, hnear⟩ := hh.exists_pos_sub hc.isOpen hzΩ
  set ε := min δ (min δ₁ (δ₀ / 2))
  have hε0 : 0 < ε := lt_min hδ (lt_min hδ₁ (half_pos hδ₀))
  have hεδ₀ : ε < δ₀ := lt_of_le_of_lt
    ((min_le_right _ _).trans (min_le_right _ _)) (half_lt_self hδ₀)
  obtain ⟨hside, e, he, hno⟩ := hε ε hε0 (min_le_left _ _)
  -- lowering by `ε` carries the moved edge and side to the edge and side
  have hlevel : ∀ {x}, h x = ε → x ∈ Ω ∧ h (Φ (-ε) x) = 0 := fun {x} hx => by
    have hxΩ : x ∈ Ω := (hnear ε hε0.le ((min_le_right _ _).trans (min_le_left _ _))).2
      ⟨hx ▸ hε0.le, hx.le⟩
    obtain ⟨-, h2⟩ := hc.move x hxΩ (-ε) (by simpa [hx] using hδ₀)
    exact ⟨hxΩ, by rw [h2, hx, add_neg_cancel]⟩
  have hraise : ∀ {y}, h y = 0 → ∀ {t}, |t| < δ₀ → h (Φ t y) = t := fun {y} hy {t} ht =>
    (hc.flow_mem (hzΩ hy) hy ht).2.1
  have hpos : ∀ {x}, ε < h x → 0 < h (Φ (-ε) x) := fun {x} hx => by
    by_contra hle
    push Not at hle
    obtain ⟨s, hs, hs0 : h (Φ (-s) x) = 0⟩ := intermediate_value_Icc' hε0.le
      ((hh.contMDiff.continuous.comp (hc.continuous_flow.comp
        (continuous_neg.prodMk continuous_const))).continuousOn
        : ContinuousOn (fun s => h (Φ (-s) x)) (Icc 0 ε))
      ⟨hle, by show (0 : ℝ) ≤ h (Φ (-0) x); rw [neg_zero, hc.zero]; linarith⟩
    have h1 := hraise hs0 (t := s) (abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    rw [← hc.add, add_neg_cancel, hc.zero] at h1
    linarith [hs.2]
  have hback : ∀ x, Φ ε (Φ (-ε) x) = x := fun x => by rw [← hc.add, add_neg_cancel, hc.zero]
  set D : ℂ → N := fun z => Φ (-ε) (e (z, 0))
  set U : Set ℂ := (fun z => ((z, 0) : ℂ × ℝ)) ⁻¹' e.source
  have hU : IsOpen U := e.open_source.preimage (by fun_prop)
  have hBU : closedBall (0 : ℂ) 1 ⊆ U := fun z hz => he.disc_subset ⟨hz, rfl⟩
  have hι : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℝ) ∞ fun z : ℂ => ((z, 0) : ℂ × ℝ) :=
    (contDiff_id.prodMk contDiff_const).contMDiff
  have hD : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ D U := (hc.contMDiff_time (-ε)).comp_contMDiffOn
    (he.contMDiffOn.comp hι.contMDiffOn fun z hz => hz)
  -- a point of the chart off the disc
  obtain ⟨τ, ⟨hτ, hτ0⟩⟩ := (((continuous_const.prodMk continuous_id :
      Continuous fun t : ℝ => ((0 : ℂ), t)).continuousAt.eventually_mem (x := (0 : ℝ))
        (e.open_source.mem_nhds (hBU (mem_closedBall_self zero_le_one)))).filter_mono
    nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ∈ ({0}ᶜ : Set ℝ))
    ).exists
  refine ⟨D, U, Φ (-ε) (e (0, τ)), hU, hBU, hD, fun z hz w hw hzw => ?_, fun z hz => ?_,
    fun z hz => ?_, fun z hz => ?_, ?_, ?_, ?_⟩
  · have := congrArg (Φ ε) hzw
    simp only [D, hback] at this
    exact congrArg Prod.fst (e.injOn (hBU hz) (hBU hw) this)
  · refine ⟨fun y => (e.symm (Φ ε y)).1, ?_, ?_⟩
    · have ht : Φ ε (D z) ∈ e.target := by
        rw [hback]
        exact e.map_source (hBU hz)
      exact contDiff_fst.contMDiff.contMDiffAt.comp (D z)
        ((he.contMDiffOn_symm.contMDiffAt (e.open_target.mem_nhds ht)).comp (D z)
          (hc.contMDiff_time ε).contMDiffAt)
    · filter_upwards [hU.mem_nhds (hBU hz)] with v hv
      simp only [D, hback, e.left_inv hv]
  · have hz1 := mem_sphere_zero_iff_norm.1 hz
    have hzs : ((z, 0) : ℂ × ℝ) ∈ e.source := hBU (sphere_subset_closedBall hz)
    obtain ⟨hzΩ', hz0⟩ := hlevel (sub_eq_zero.1 ((he.eq_zero_iff _ hzs).2 hz1))
    refine ⟨hz0, fun hd => ?_⟩
    set k : ℂ × ℝ → ℝ := fun p => h (e p) - ε
    have hk : DifferentiableAt ℝ k (z, 0) := (contMDiffAt_iff_contDiffAt.1
      (hside.contMDiff.contMDiffAt.comp _ (he.contMDiffOn.contMDiffAt
        (e.open_source.mem_nhds hzs)))).differentiableAt (by simp)
    set L := fderiv ℝ k (z, 0)
    have hL : HasFDerivAt k L (z, 0) := hk.hasFDerivAt
    have hL1 : ∀ c : ℂ, L (c, 0) = 0 := fun c => by
      have hev : h ∘ D =ᶠ[𝓝 z] fun w => k (w, 0) := by
        filter_upwards [(ContinuousAt.comp (f := fun w : ℂ => ((w, 0) : ℂ × ℝ)) (x := z)
            (he.contMDiffOn.continuousOn.continuousAt (e.open_source.mem_nhds hzs))
            hι.continuous.continuousAt).eventually_mem
            ((hc.isOpen.inter (isOpen_lt (hh.contMDiff.continuous.sub continuous_const).abs
              continuous_const)).mem_nhds (show e (z, 0) ∈ Ω ∩ {y | |h y - ε| < δ₀} from
                ⟨hzΩ', by
                  simpa [sub_eq_zero.1 ((he.eq_zero_iff _ hzs).2 hz1)] using hδ₀⟩))] with w hw
        show h (Φ (-ε) (e (w, 0))) = h (e (w, 0)) - ε
        exact ((hc.move (e (w, 0)) hw.1 (-ε) (by rw [← sub_eq_add_neg]; exact hw.2)).2).trans
          (sub_eq_add_neg _ _).symm
      have hcomp : HasFDerivAt (fun w => k (w, 0)) (L.comp (ContinuousLinearMap.inl ℝ ℂ ℝ)) z :=
        HasFDerivAt.comp (g := k) (f := fun w : ℂ => ((w, 0) : ℂ × ℝ)) z hL
          (hasFDerivAt_prodMk_left (𝕜 := ℝ) z (0 : ℝ))
      rw [hev.fderiv_eq, hcomp.fderiv] at hd
      simpa using DFunLike.congr_fun hd c
    have hL2 : L (0, 1) = 0 := by
      have h1 : HasDerivAt (fun t : ℝ => k (z, t)) (L (0, 1)) 0 :=
        hL.comp_hasDerivAt 0 ((hasDerivAt_const 0 z).prodMk (hasDerivAt_id' 0))
      refine h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
      filter_upwards [(continuous_const.prodMk continuous_id :
        Continuous fun t : ℝ => (z, t)).continuousAt.eventually_mem (x := (0 : ℝ))
          (e.open_source.mem_nhds hzs)] with t ht
      exact (he.eq_zero_iff _ ht).2 hz1
    have hL0 : L = 0 := ContinuousLinearMap.ext fun p => by
      have hp : p = ((p.1, 0) : ℂ × ℝ) + p.2 • ((0, 1) : ℂ × ℝ) := by simp
      rw [hp, map_add, map_smul, hL1, hL2]
      simp
    have hzero : (h (e (z, 0)) - ε) = 0 := (he.eq_zero_iff _ hzs).2 hz1
    refine hside.regular _ hzero (ContinuousLinearMap.ext fun v => ?_)
    have hev : (fun x => h x - ε) =ᶠ[𝓝 (e (z, 0))] k ∘ e.symm := by
      filter_upwards [e.open_target.mem_nhds (e.map_source hzs)] with y hy
      simp only [k, comp_apply, e.right_inv hy]
    have hsymm := (he.contMDiffOn_symm.contMDiffAt
      (e.open_target.mem_nhds (e.map_source hzs))).mdifferentiableAt (by simp)
    have hL' : HasFDerivAt k L (e.symm (e (z, 0))) := by rw [e.left_inv hzs]; exact hL
    have hchain := hL'.hasMFDerivAt.comp (e (z, 0)) hsymm.hasMFDerivAt
    rw [hev.mfderiv_eq, hchain.mfderiv, hL0]
    rfl
  · refine hpos (sub_pos.1 ((he.pos_iff _ (hBU (ball_subset_closedBall hz))).2 ?_))
    simpa using hz
  · intro hs
    refine hno (boundsDiscIn_of_spansIn hside.contMDiff hside.regular
      (fun z hz w hw hzw => congrArg Prod.fst (e.injOn (hBU (sphere_subset_closedBall hz))
        (hBU (sphere_subset_closedBall hw)) hzw)) ?_)
    refine SpansIn.congr (hs.map (hc.contMDiff_time ε).continuous.continuousOn
      (U := {x | h x - ε = 0}) fun y hy => ?_) fun z _ => hback _
    show h (Φ ε y) - ε = 0
    rw [hraise hy (abs_lt.2 ⟨by linarith, hεδ₀⟩), sub_self]
  · refine hpos (sub_pos.1 ((he.pos_iff _ hτ).2 ?_))
    simp
  · rintro ⟨z, hz, hzq⟩
    have := congrArg (Φ ε) hzq
    simp only [D, hback] at this
    exact hτ0 (congrArg Prod.snd (e.injOn (hBU hz) hτ this)).symm

end WaldhausenSphere.Sweep
