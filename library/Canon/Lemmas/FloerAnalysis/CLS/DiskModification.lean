/-
Modifications of a continuous map of the disk inside one chart, and the homotopies that they
give.
-/
import Canon.HeegaardFloer.Holomorphic.Moduli
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Topology.Homotopy.Basic

/-!
# Moving a map of the disk inside a chart

A continuous map `u` of the closed disk into a manifold is moved, near a closed disk that `u`
sends into the domain of a chart `e`, by adding `χ h` to `e ∘ u`, for a bump function `χ` and a
small continuous `h`.  The moved map is homotopic to `u` relative to the circle and keeps every
condition that a compact set goes into an open set.  Moving towards a smooth approximation makes the
map continuously differentiable near the disk.

## Main results

* `FloerAnalysis.CLS.exists_pos_forall_modify`: small moves are homotopies and keep the
  compact-open conditions.
* `FloerAnalysis.CLS.exists_smoothing`: the map made differentiable near a disk.
-/

open Set Filter Metric
open HeegaardFloer
open scoped Manifold ContDiff Topology unitInterval

noncomputable section

namespace FloerAnalysis.CLS

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  {e : OpenPartialHomeomorph X E} {z₀ : ℂ} {χ : ContDiffBump z₀}

/-- The extension of a map of the closed disk agrees with it there. -/
theorem diskExtension_apply (u : C(closedBall (0 : ℂ) 1, X)) (z : closedBall (0 : ℂ) 1) :
    diskExtension u z = u z := by
  rw [diskExtension, dif_pos z.2]

/-- The extension of a continuous map of the closed disk is continuous there. -/
theorem continuousOn_extension (u : C(closedBall (0 : ℂ) 1, X)) :
    ContinuousOn (diskExtension u) (closedBall 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact u.continuous.congr fun z => (diskExtension_apply u z).symm

variable (e χ) in
open Classical in
/-- The map `f` moved in the chart `e` by `χ h`. -/
def moved (h : ℂ → E) (f : ℂ → X) (z : ℂ) : X :=
  if z ∈ closedBall z₀ χ.rOut then e.symm (e (f z) + χ z • h z) else f z

/-- On a set where `f` lies in the domain of the chart, the moved map is given by the formula. -/
theorem moved_eq_of_mem {h : ℂ → E} {f : ℂ → X} {z : ℂ} (hz : f z ∈ e.source) :
    moved e χ h f z = e.symm (e (f z) + χ z • h z) := by
  rw [moved]
  split_ifs with hc
  · rfl
  · rw [χ.zero_of_le_dist (not_le.1 hc).le, zero_smul, add_zero, e.left_inv hz]

/-- Outside the support the moved map is the map. -/
theorem moved_eq_of_notMem {h : ℂ → E} {f : ℂ → X} {z : ℂ} (hz : z ∉ ball z₀ χ.rOut)
    (hs : z ∈ closedBall z₀ χ.rOut → f z ∈ e.source) : moved e χ h f z = f z := by
  rw [moved]
  split_ifs with hc
  · rw [χ.zero_of_le_dist (not_lt.1 hz), zero_smul, add_zero, e.left_inv (hs hc)]
  · rfl

/-- A displacement zero does not move. -/
theorem moved_zero {h : ℂ → E} {f : ℂ → X} {z : ℂ} (hh : h z = 0)
    (hs : z ∈ closedBall z₀ χ.rOut → f z ∈ e.source) : moved e χ h f z = f z := by
  rw [moved]
  split_ifs with hc
  · rw [hh, smul_zero, add_zero, e.left_inv (hs hc)]
  · rfl

/-- Small displacements inside the support stay in the target of the chart and send compact sets
into open sets that contained their images. -/
theorem exists_pos_forall_moved_mem {f : ℂ → X} (hf : ContinuousOn f (closedBall 0 1))
    (hsub : closedBall z₀ χ.rOut ⊆ closedBall 0 1)
    (hs : MapsTo f (closedBall z₀ χ.rOut) e.source) {ι : Type*} [Finite ι] {C : ι → Set ℂ}
    {O : ι → Set X} (hC : ∀ j, IsCompact (C j))
    (hO : ∀ j, IsOpen (O j)) (hfO : ∀ j, MapsTo f (C j) (O j)) :
    ∃ δ > 0, ∀ a : E, ‖a‖ < δ →
      (∀ z ∈ closedBall z₀ χ.rOut, e (f z) + χ z • a ∈ e.target) ∧
      ∀ j, ∀ z ∈ C j, ∀ h : ℂ → E, h z = a → moved e χ h f z ∈ O j := by
  set K := closedBall z₀ χ.rOut with hK
  have hKc : IsCompact K := isCompact_closedBall _ _
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  have hef : Continuous fun z : K => e (f z) :=
    (e.continuousOn.comp (hf.mono hsub) hs).domRestrict
  have hshift : Continuous fun p : E × K => e (f p.2) + χ (p.2 : ℂ) • p.1 :=
    (hef.comp continuous_snd).add
      ((χ.continuous.comp (continuous_subtype_val.comp continuous_snd)).smul continuous_fst)
  have h1 : ∀ᶠ a : E in 𝓝 0, ∀ z ∈ (univ : Set K), e (f z) + χ (z : ℂ) • a ∈ e.target := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun z _ => ?_
    refine hshift.continuousAt.eventually_mem (e.open_target.mem_nhds ?_)
    simpa using e.map_source (hs z.2)
  have h2 : ∀ j, ∀ᶠ a : E in 𝓝 0, ∀ z : K, (z : ℂ) ∈ C j →
      e.symm (e (f z) + χ (z : ℂ) • a) ∈ O j := by
    intro j
    have hc : IsCompact {z : K | (z : ℂ) ∈ C j} :=
      (((hC j).isClosed).preimage continuous_subtype_val).isCompact
    refine hc.eventually_forall_of_forall_eventually fun z hz => ?_
    have hat : ContinuousAt (fun p : E × K => e.symm (e (f p.2) + χ (p.2 : ℂ) • p.1)) (0, z) := by
      refine ContinuousAt.comp ?_ hshift.continuousAt
      simpa using e.continuousAt_symm (e.map_source (hs z.2))
    refine hat.eventually_mem ((hO j).mem_nhds ?_)
    simpa [e.left_inv (hs z.2)] using hfO j hz
  obtain ⟨δ, hδ, hall⟩ := Metric.eventually_nhds_iff.1 (h1.and (eventually_all.2 h2))
  refine ⟨δ, hδ, fun a ha => ?_⟩
  obtain ⟨ht, hm⟩ := hall (y := a) (by rwa [dist_zero_right])
  refine ⟨fun z hz => ht ⟨z, hz⟩ trivial, fun j z hz h hh => ?_⟩
  rw [moved]
  split_ifs with hzK
  · rw [hh]
    exact hm j ⟨z, hzK⟩ hz
  · exact hfO j hz

/-- Small moves of a map of the disk are homotopic to it relative to the circle and keep the
compact-open conditions. -/
theorem exists_pos_forall_modify (u : C(closedBall (0 : ℂ) 1, X))
    (hsub : closedBall z₀ χ.rOut ⊆ ball 0 1)
    (hs : MapsTo (diskExtension u) (closedBall z₀ χ.rOut) e.source) {ι : Type*} [Finite ι]
    {C : ι → Set ℂ} {O : ι → Set X} (hC : ∀ j, IsCompact (C j))
    (hCd : ∀ j, C j ⊆ closedBall 0 1) (hO : ∀ j, IsOpen (O j))
    (hfO : ∀ j, MapsTo (diskExtension u) (C j) (O j)) :
    ∃ δ > 0, ∀ h : ℂ → E, ContinuousOn h (closedBall 0 1) →
      (∀ z ∈ closedBall (0 : ℂ) 1, ‖h z‖ < δ) → ∃ v : C(closedBall (0 : ℂ) 1, X),
        (∀ z ∈ closedBall (0 : ℂ) 1,
          diskExtension v z = moved e χ h (diskExtension u) z) ∧
        u.HomotopicRel v {z | ‖(z : ℂ)‖ = 1} ∧
        (∀ z ∈ closedBall z₀ χ.rOut, e (diskExtension u z) + χ z • h z ∈ e.target) ∧
        ∀ j, MapsTo (diskExtension v) (C j) (O j) := by
  have hf := continuousOn_extension u
  have hsub' : closedBall z₀ χ.rOut ⊆ closedBall (0 : ℂ) 1 := hsub.trans ball_subset_closedBall
  obtain ⟨δ, hδ, hall⟩ := exists_pos_forall_moved_mem hf hsub' hs hC hO hfO
  refine ⟨δ, hδ, fun h hh hsmall => ?_⟩
  set f := diskExtension u with hfdef
  set H : ℝ × ℂ → X := fun p => moved e χ (fun z => p.1 • h z) f p.2 with hH
  set A : Set (ℝ × ℂ) := Icc 0 1 ×ˢ closedBall z₀ χ.rOut
  set B : Set (ℝ × ℂ) := Icc 0 1 ×ˢ (closedBall 0 1 \ ball z₀ χ.rOut)
  have hA : ContinuousOn H A := by
    have h1 : ContinuousOn (fun p : ℝ × ℂ => e (f p.2) + χ p.2 • p.1 • h p.2) A :=
      ((e.continuousOn.comp (hf.mono hsub') hs).comp continuous_snd.continuousOn
        fun p hp => hp.2).add
        ((χ.continuous.comp continuous_snd).continuousOn.smul
          (continuous_fst.continuousOn.smul
            ((hh.mono hsub').comp continuous_snd.continuousOn fun p hp => hp.2)))
    refine (e.continuousOn_symm.comp h1 fun p hp => (hall (p.1 • h p.2) ?_).1 _ hp.2).congr
      fun p hp => moved_eq_of_mem (hs hp.2)
    rw [norm_smul, Real.norm_of_nonneg hp.1.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hp.1.2).trans_lt (hsmall _ (hsub' hp.2))
  have hB : ContinuousOn H B :=
    ((hf.mono fun z hz => hz.1).comp continuous_snd.continuousOn fun p hp => hp.2).congr
      fun p hp => moved_eq_of_notMem hp.2.2 fun hz => hs hz
  have hc : ContinuousOn H (Icc 0 1 ×ˢ closedBall 0 1) := by
    refine (hA.union_of_isClosed hB (isClosed_Icc.prod isClosed_closedBall)
      (isClosed_Icc.prod (isClosed_closedBall.sdiff isOpen_ball))).mono ?_
    rintro ⟨t, z⟩ ⟨ht, hz⟩
    by_cases hzb : z ∈ ball z₀ χ.rOut
    · exact Or.inl ⟨ht, ball_subset_closedBall hzb⟩
    · exact Or.inr ⟨ht, hz, hzb⟩
  let G : C(I × closedBall (0 : ℂ) 1, X) := ⟨fun p => H (p.1, p.2),
    hc.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)) fun p => ⟨p.1.2, p.2.2⟩⟩
  let v : C(closedBall (0 : ℂ) 1, X) := ⟨fun z => G (1, z), by fun_prop⟩
  have hv : ∀ z ∈ closedBall (0 : ℂ) 1, diskExtension v z = moved e χ h f z := fun z hz => by
    rw [diskExtension, dif_pos hz]
    simp [v, G, hH]
  refine ⟨v, hv, ⟨{
      toFun := G
      continuous_toFun := G.continuous
      map_zero_left := fun z => ?_
      map_one_left := fun z => rfl
      prop' := fun t z hz => ?_ }⟩, fun z hz => (hall _ (hsmall z (hsub' hz))).1 z hz,
    fun j z hz => ?_⟩
  · change moved e χ (fun w => ((0 : I) : ℝ) • h w) f z = u z
    rw [moved_zero (by simp) fun hc => hs hc, hfdef, diskExtension_apply]
  · change moved e χ (fun w => (t : ℝ) • h w) f z = u z
    rw [moved_eq_of_notMem ?_ fun hc => hs hc, hfdef, diskExtension_apply]
    intro hb
    exact (mem_ball_zero_iff.1 (hsub (ball_subset_closedBall hb))).ne hz
  · rw [hv z (hCd j hz)]
    exact (hall _ (hsmall z (hCd j hz))).2 j z hz h rfl

variable [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- A moved map is continuously differentiable, jointly in a parameter, at a point where the map
is, when the displacement is so wherever the chart formula applies. -/
theorem contMDiffAt_moved {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X) {R : ℝ} (hR : χ.rOut < R) {f : ℂ → X}
    (hs : MapsTo f (closedBall z₀ R) e.source) {h : P → ℂ → E} {c : P} {z : ℂ}
    (hf : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 1 f z)
    (hh : z ∈ ball z₀ R → ContDiffAt ℝ 1 (fun p : P × ℂ => h p.1 p.2) (c, z))
    (ht : z ∈ ball z₀ R → e (f z) + χ z • h c z ∈ e.target) :
    ContMDiffAt 𝓘(ℝ, P × ℂ) 𝓘(ℝ, E) 1 (fun p : P × ℂ => moved e χ (h p.1) f p.2) (c, z) := by
  have hsnd : ContMDiffAt 𝓘(ℝ, P × ℂ) 𝓘(ℝ, ℂ) 1 (fun p : P × ℂ => p.2) (c, z) :=
    contDiffAt_snd.contMDiffAt
  by_cases hz : z ∈ ball z₀ R
  · have hnhds : ∀ᶠ p : P × ℂ in 𝓝 (c, z), p.2 ∈ ball z₀ R :=
      continuous_snd.continuousAt.eventually_mem (isOpen_ball.mem_nhds hz)
    have hchi : ContDiffAt ℝ 1 (fun p : P × ℂ => χ p.2) (c, z) :=
      χ.contDiffAt.comp (c, z) contDiffAt_snd
    have hef : ContDiffAt ℝ 1 (fun y => e (f y)) z :=
      (((contMDiffAt_of_mem_maximalAtlas he (hs (ball_subset_closedBall hz))).of_le
        (WithTop.coe_le_coe.2 le_top)).comp z hf).contDiffAt
    have h1 : ContDiffAt ℝ 1 (fun p : P × ℂ => e (f p.2) + χ p.2 • h p.1 p.2) (c, z) :=
      (hef.comp (f := Prod.snd) (c, z) contDiffAt_snd).add (hchi.smul (hh hz))
    refine (((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt
      (e.open_target.mem_nhds (ht hz))).of_le (WithTop.coe_le_coe.2 le_top)).comp (c, z)
        h1.contMDiffAt |>.congr_of_eventuallyEq ?_
    filter_upwards [hnhds] with p hp using moved_eq_of_mem (hs (ball_subset_closedBall hp))
  · have hnhds : ∀ᶠ p : P × ℂ in 𝓝 (c, z), p.2 ∉ closedBall z₀ χ.rOut :=
      continuous_snd.continuousAt.eventually_mem (isClosed_closedBall.isOpen_compl.mem_nhds
        fun h => hz (closedBall_subset_ball hR h))
    refine (hf.comp (c, z) hsnd).congr_of_eventuallyEq ?_
    filter_upwards [hnhds] with p hp
    rw [moved, if_neg hp]
    rfl

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- A map of the disk can be homotoped, keeping compact-open conditions and the points near which
it is differentiable, to one that is continuously differentiable on a given disk. -/
theorem exists_smoothing (u : C(closedBall (0 : ℂ) 1, X))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X) {r : ℝ} (hr : 0 < r)
    (hsub : closedBall z₀ (3 * r) ⊆ ball 0 1)
    (hs : MapsTo (diskExtension u) (closedBall z₀ (3 * r)) e.source) {ι : Type*} [Finite ι]
    {C : ι → Set ℂ} {O : ι → Set X} (hC : ∀ j, IsCompact (C j))
    (hCd : ∀ j, C j ⊆ closedBall 0 1) (hO : ∀ j, IsOpen (O j))
    (hfO : ∀ j, MapsTo (diskExtension u) (C j) (O j)) :
    ∃ v : C(closedBall (0 : ℂ) 1, X), u.HomotopicRel v {z | ‖(z : ℂ)‖ = 1} ∧
      (∀ j, MapsTo (diskExtension v) (C j) (O j)) ∧
      ∀ z ∈ ball (0 : ℂ) 1, z ∈ ball z₀ (2 * r) ∨
          ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 1 (diskExtension u) z →
        ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 1 (diskExtension v) z := by
  set f := diskExtension u with hf
  let χ : ContDiffBump z₀ := ⟨2 * r, 9 / 4 * r, by linarith, by linarith⟩
  let ψ : ContDiffBump z₀ := ⟨5 / 2 * r, 11 / 4 * r, by linarith, by linarith⟩
  have hsubχ : closedBall z₀ χ.rOut ⊆ closedBall z₀ (3 * r) :=
    closedBall_subset_closedBall (show 9 / 4 * r ≤ 3 * r by linarith)
  -- the map to be approximated
  set F : ℂ → E := fun z => ψ z • e (f z) with hF
  have hFc : Continuous F := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : z ∈ ball z₀ (3 * r)
    · exact ψ.continuous.continuousAt.smul
        (((e.continuousOn.comp ((continuousOn_extension u).mono
          (hsub.trans ball_subset_closedBall)) hs)).continuousAt
            (Filter.mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall))
    · have h : z ∉ closedBall z₀ ψ.rOut := fun h => hz (closedBall_subset_ball
        (show 11 / 4 * r < 3 * r by linarith) h)
      refine (continuousAt_const (y := (0 : E))).congr ?_
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds h] with w hw
      simp [hF, ψ.zero_of_le_dist (not_le.1 (mt mem_closedBall.2 hw)).le]
  have hFeq : ∀ z ∈ closedBall z₀ (5 / 2 * r), F z = e (f z) := fun z hz => by
    simp [hF, ψ.one_of_mem_closedBall hz]
  obtain ⟨δ, hδ, hmod⟩ := exists_pos_forall_modify (χ := χ) (e := e) u (hsubχ.trans hsub)
    (hs.mono hsubχ (Subset.refl _)) hC hCd hO hfO
  obtain ⟨g, hg, hgF, -⟩ := hFc.exists_contDiff_approx 1 (ε := fun _ => δ) continuous_const
    fun _ => hδ
  obtain ⟨v, hv, hhom, htar, hvO⟩ := hmod (fun z => g z - F z)
    ((hg.continuous.sub hFc).continuousOn) fun z _ => by
      rw [← dist_eq_norm]
      exact hgF z
  refine ⟨v, hhom, hvO, fun z hzd hz => ?_⟩
  have heq : diskExtension v =ᶠ[𝓝 z] fun w => moved e χ (fun y => g y - F y) f w := by
    filter_upwards [isOpen_ball.mem_nhds hzd] with w hw using hv w (ball_subset_closedBall hw)
  rcases hz with hz | hz
  · refine ContMDiffAt.congr_of_eventuallyEq ?_ heq
    have hgt : g z ∈ e.target := by
      have hzc : z ∈ closedBall z₀ χ.rIn := ball_subset_closedBall hz
      have := htar z (closedBall_subset_closedBall χ.rIn_lt_rOut.le hzc)
      rwa [χ.one_of_mem_closedBall hzc, one_smul,
        hFeq z (closedBall_subset_closedBall (show 2 * r ≤ 5 / 2 * r by linarith) hzc),
        add_sub_cancel] at this
    refine (((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt
      (e.open_target.mem_nhds hgt)).of_le (WithTop.coe_le_coe.2 le_top)).comp z
        hg.contMDiff.contMDiffAt |>.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    have hwc : w ∈ closedBall z₀ χ.rIn := ball_subset_closedBall hw
    rw [moved_eq_of_mem (hs (closedBall_subset_closedBall (by linarith) hwc)),
      χ.one_of_mem_closedBall hwc, one_smul,
      hFeq w (closedBall_subset_closedBall (show 2 * r ≤ 5 / 2 * r by linarith) hwc),
      add_sub_cancel]
    rfl
  · refine ContMDiffAt.congr_of_eventuallyEq ?_ heq
    have hjoint := contMDiffAt_moved (P := ℝ) (c := (0 : ℝ)) (χ := χ) (R := 5 / 2 * r) he
      (show 9 / 4 * r < 5 / 2 * r by linarith)
      (hs.mono (closedBall_subset_closedBall (by linarith)) (Subset.refl _))
      (h := fun _ y => g y - F y) hz ?_ ?_
    · exact hjoint.comp z (contDiffAt_const.prodMk contDiffAt_id).contMDiffAt
    · intro hzb
      have hFd : ContDiffAt ℝ 1 F z := by
        refine ((((contMDiffAt_of_mem_maximalAtlas he
          (hs (closedBall_subset_closedBall (show 5 / 2 * r ≤ 3 * r by linarith)
            (ball_subset_closedBall hzb)))).of_le (WithTop.coe_le_coe.2 le_top)).comp z
              hz).contDiffAt).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_ball.mem_nhds hzb] with w hw
        exact hFeq w (ball_subset_closedBall hw)
      exact (hg.contDiffAt.sub hFd).comp ((0 : ℝ), z) contDiffAt_snd
    · intro hzb
      by_cases hzc : z ∈ closedBall z₀ χ.rOut
      · exact htar z hzc
      · rw [χ.zero_of_le_dist (not_le.1 hzc).le, zero_smul, add_zero]
        exact e.map_source (hs (closedBall_subset_closedBall
          (show 5 / 2 * r ≤ 3 * r by linarith) (ball_subset_closedBall hzb)))

end FloerAnalysis.CLS
