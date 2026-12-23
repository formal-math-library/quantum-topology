/-
Punctures of a surface turned into boundary circles.
-/
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.OpenGluing
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.RegularSuperlevelSubdomain
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Punctures turned into boundary circles

An interior point of a surface has a plane chart `ψ`.  The radial stretch `z ↦ g(‖z‖) z / ‖z‖`,
with `g` increasing from `1`, identifies the punctured plane with the outside of the unit disc,
and gluing the closed outside of the disc along it puts a circle in the place of the point.

## Main results

* `Export.exists_planeEmbedding`: an interior point is the centre of an embedded plane.
* `Export.exists_radialProfile`: the profile `g`.
* `Export.exists_holedSurface`: finitely many interior punctures become whole boundary circles.
-/

noncomputable section

open Set Filter Metric Module Function Topology
open scoped Manifold ContDiff

namespace Export

/-- An interior point of a surface is the centre of an embedded plane. -/
theorem exists_planeEmbedding {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {x : S}
    (hx : (𝓡∂ 2).IsInteriorPoint x) :
    ∃ ψ : EuclideanSpace ℝ (Fin 2) → S, IsOpenEmbedding ψ ∧ ψ 0 = x ∧
      IsLocalDiffeomorph (𝓡 2) (𝓡∂ 2) ∞ ψ := by
  set e := extChartAt (𝓡∂ 2) x
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_of_superset
    (isOpen_interior.mem_nhds (ModelWithCorners.isInteriorPoint_iff.1 hx)) interior_subset :
      e.target ∈ 𝓝 (e x))
  set u := OpenPartialHomeomorph.univBall (e x) r
  have hu : ContDiff ℝ ∞ u := OpenPartialHomeomorph.contDiff_univBall
  have humem : ∀ w, u w ∈ ball (e x) r := fun w => by
    rw [← OpenPartialHomeomorph.univBall_target (e x) hr]
    exact u.map_source (by simp [u])
  have hmem : ∀ w, u w ∈ e.target := fun w => hball (humem w)
  set ψ := e.symm ∘ u
  have hs : ContMDiff (𝓡 2) (𝓡∂ 2) ∞ ψ :=
    (contMDiffOn_extChartAt_symm x).comp_contMDiff hu.contMDiff hmem
  have hsrc : ∀ w, ψ w ∈ (chartAt (EuclideanHalfSpace 2) x).source := fun w => by
    rw [← extChartAt_source (𝓡∂ 2)]
    exact e.map_target (hmem w)
  have heψ : e ∘ ψ = u := funext fun w => e.right_inv (hmem w)
  have hinj : Injective ψ := fun v w h => u.injOn (by simp [u]) (by simp [u]) (by
    rw [← congrFun heψ v, ← congrFun heψ w, comp_apply, comp_apply, h])
  have hloc : IsLocalDiffeomorph (𝓡 2) (𝓡∂ 2) ∞ ψ := fun w => by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hs y) ?_
    have hd : DifferentiableAt ℝ u.symm (u w) :=
      ((OpenPartialHomeomorph.contDiffOn_univBall_symm (n := 1)).contDiffAt
        (isOpen_ball.mem_nhds (humem w))).differentiableAt one_ne_zero
    have hid : (u.symm ∘ u) = id := funext fun z => u.left_inv (by simp [u])
    have h := fderiv_comp w hd (hu.differentiable (by simp) w)
    rw [hid, fderiv_id] at h
    have hui : Injective (fderiv ℝ u w) :=
      LeftInverse.injective fun z => (DFunLike.congr_fun h z).symm
    have h2 : mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (e ∘ ψ) w = fderiv ℝ u w := by
      rw [heψ, mfderiv_eq_fderiv]
    rw [mfderiv_comp w ((contMDiffAt_extChartAt' (n := ∞) (hsrc w)).mdifferentiableAt (by simp))
      (hs.mdifferentiableAt (by simp))] at h2
    have hi : Injective (mfderiv (𝓡 2) (𝓡∂ 2) ψ w) := fun a b hab => hui (by
      rw [← h2]; exact congrArg (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e (ψ w)) hab)
    let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡 2) (𝓡∂ 2) ψ w
    exact ⟨hi, LinearMap.surjective_of_injective (f := D.toLinearMap) hi⟩
  refine ⟨ψ, IsOpenEmbedding.of_continuous_injective_isOpenMap hs.continuous hinj
    hloc.isOpenMap, ?_, hloc⟩
  show e.symm (u 0) = x
  rw [OpenPartialHomeomorph.univBall_apply_zero]
  exact extChartAt_to_inv x

/-- An increasing profile from `1` at `0` which is the identity far out. -/
theorem exists_radialProfile :
    ∃ (g : ℝ → ℝ) (L : ℝ), 0 < L ∧ ContDiff ℝ ∞ g ∧ StrictMono g ∧ g 0 = 1 ∧
      (∀ t, L ≤ t → g t = t) ∧ ∀ t, 0 < deriv g t := by
  set T := Real.smoothTransition
  have hT : ContDiff ℝ ∞ T := Real.smoothTransition.contDiff
  have hT' : Differentiable ℝ T := hT.differentiable (by simp)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hT.continuous_deriv (by simp)).continuousOn
  set L := |C| + 1 with hL
  have hLpos : 0 < L := by positivity
  have hb : ∀ s, deriv T s < L := fun s => by
    by_cases hs : s ∈ Icc (0 : ℝ) 1
    · exact lt_of_le_of_lt (((le_abs_self _).trans (hC s hs)).trans (le_abs_self _))
        (lt_add_one _)
    · have hconst : ∃ c, T =ᶠ[𝓝 s] fun _ => c := by
        rcases not_and_or.1 hs with h | h
        · refine ⟨0, ?_⟩
          filter_upwards [Iio_mem_nhds (not_le.1 h)] with y hy
          exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
        · refine ⟨1, ?_⟩
          filter_upwards [Ioi_mem_nhds (not_le.1 h)] with y hy
          exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
      obtain ⟨c, hc⟩ := hconst
      rw [hc.deriv_eq, deriv_const]
      exact hLpos
  have hd : ∀ t, 0 < deriv (fun t => t + 1 - T (t / L)) t := fun t => by
    have hd : HasDerivAt (fun t => t + 1 - T (t / L)) (1 - deriv T (t / L) * (1 / L)) t :=
      ((hasDerivAt_id t).add_const 1).sub
        ((hT' _).hasDerivAt.comp t ((hasDerivAt_id t).div_const L))
    rw [hd.deriv, mul_one_div, sub_pos, div_lt_one hLpos]
    exact hb _
  exact ⟨fun t => t + 1 - T (t / L), L, hLpos,
    (contDiff_id.add contDiff_const).sub (hT.comp (contDiff_id.div_const L)),
    strictMono_of_deriv_pos hd, by simp [T],
    fun t ht => by simp [T, Real.smoothTransition.one_of_one_le ((one_le_div hLpos).2 ht)], hd⟩

/-- A radial stretch is smooth off the centre with injective differential. -/
theorem contDiffAt_radialStretch_and_injective {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V]
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hpos : ∀ t, 0 < t → 0 < g t) (hd : ∀ t, 0 < deriv g t)
    {z : V} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (fun w : V => (g ‖w‖ / ‖w‖) • w) z ∧
      Injective (fderiv ℝ (fun w : V => (g ‖w‖ / ‖w‖) • w) z) := by
  have ht : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hn : ContDiffAt ℝ ∞ (fun w : V => ‖w‖) z := contDiffAt_norm ℝ hz
  have hh : ContDiffAt ℝ ∞ (fun w : V => g ‖w‖ / ‖w‖) z :=
    (hg.contDiffAt.comp z hn).div hn ht.ne'
  refine ⟨hh.smul contDiffAt_id, fun a b hab => sub_eq_zero.1 ?_⟩
  set v := a - b
  set t := ‖z‖ with htz
  have hq : HasDerivAt (fun s => g s / s) ((deriv g t * t - g t * 1) / t ^ 2) t :=
    ((hg.differentiable (by simp) t).hasDerivAt).div (hasDerivAt_id t) ht.ne'
  have hN := (hn.differentiableAt (by simp)).hasFDerivAt
  have hf := (hq.comp_hasFDerivAt z hN).smul (hasFDerivAt_id z)
  have h0 : fderiv ℝ (fun w : V => (g ‖w‖ / ‖w‖) • w) z v = 0 := by
    rw [map_sub, hab, sub_self]
  rw [show fderiv ℝ (fun w : V => (g ‖w‖ / ‖w‖) • w) z = _ from hf.fderiv] at h0
  simp only [Function.comp_apply, add_apply, ContinuousLinearMap.smulRight_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.coe_id', id_eq,
    smul_eq_mul] at h0
  set c := fderiv ℝ (fun w : V => ‖w‖) z v with hc
  set q := (deriv g t * t - g t * 1) / t ^ 2
  have hgt : g t / t ≠ 0 := (div_pos (hpos t ht) ht).ne'
  have hv : v = (-(q * c) / (g t / t)) • z := by
    refine (smul_right_injective V hgt) ?_
    simp only [smul_smul, mul_div_cancel₀ _ hgt, neg_smul]
    exact eq_neg_of_add_eq_zero_left h0
  have hcz : fderiv ℝ (fun w : V => ‖w‖) z z = t :=
    (hn.differentiableAt (by simp)).fderiv_norm_self
  obtain ⟨e, he⟩ : ∃ e : ℝ, v = e • z := ⟨_, hv⟩
  have hce : c = e * t := by rw [hc, he, map_smul, hcz, smul_eq_mul]
  rw [he, hce, smul_smul, ← add_smul, smul_eq_zero] at h0
  change g t / t * e + q * (e * t) = 0 ∨ z = 0 at h0
  rcases h0 with h0 | h0
  · have : e * deriv g t = 0 := by
      rw [← h0]
      simp only [q]
      field_simp
      ring
    rcases mul_eq_zero.1 this with h | h
    · rw [he, h, zero_smul]
    · exact absurd h (hd t).ne'
  · exact absurd h0 hz

/-- A map of a surface into an oriented surface agrees in orientation with the inclusion on a
connected open set if it is the inclusion near one of its points. -/
theorem preservesAt_of_isPreconnected {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] [IsManifold (𝓡∂ 2) ∞ X]
    {oX : Manifold.Orientation (𝓡∂ 2) X} {o : Manifold.Orientation (𝓡∂ 2) S} {f : X → S}
    {U : Set X} (hU : IsOpen U) (hc : IsPreconnected U)
    (hf : ∀ x ∈ U, ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) 1 f x)
    (hb : ∀ x ∈ U, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) f x))
    {x₀ : X} (hx₀ : x₀ ∈ U) (h₀ : oX.PreservesAt o f x₀) : ∀ x ∈ U, oX.PreservesAt o f x := by
  set A := {x | x ∈ U ∧ oX.PreservesAt o f x}
  set B := {x | x ∈ U ∧ oX.PreservesAt (-o) f x}
  have hA : IsOpen A := isOpen_iff_eventually.2 fun x hx =>
    (eventually_and.2 ⟨hU.eventually_mem hx.1, hx.2.eventually (hf x hx.1)⟩)
  have hB : IsOpen B := isOpen_iff_eventually.2 fun x hx =>
    (eventually_and.2 ⟨hU.eventually_mem hx.1, hx.2.eventually (hf x hx.1)⟩)
  have hsub : U ⊆ A ∪ B := fun x hx =>
    (oX.preservesAt_or_neg o (hb x hx)).imp (fun h => ⟨hx, h⟩) fun h => ⟨hx, h⟩
  have hdisj : Disjoint A B := disjoint_left.2 fun x hx hx' => hx.2.not_neg hx'.2
  have h := hc.subset_left_of_subset_union hA hB hdisj hsub ⟨x₀, hx₀, hx₀, h₀⟩
  exact fun x hx => (h hx).2

/-- One interior puncture becomes a boundary circle. -/
theorem exists_holedSurface_singleton {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : Manifold.Orientation (𝓡∂ 2) S) {p : S} (hp : (𝓡∂ 2).IsInteriorPoint p)
    (U : TopologicalSpace.Opens S) (hU : (U : Set S) = {p}ᶜ) :
    ∃ (F : Type) (_ : TopologicalSpace F) (_ : ChartedSpace (EuclideanHalfSpace 2) F)
      (_ : IsManifold (𝓡∂ 2) ∞ F) (_ : T2Space F) (_ : CompactSpace F)
      (oF : Manifold.Orientation (𝓡∂ 2) F) (j : U → F),
      IsOpenEmbedding j ∧ IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ j ∧
        (o.restrictOpens U).Preserves oF j ∧
        (∀ x : U, j x ∈ (𝓡∂ 2).boundary F ↔ (x : S) ∈ (𝓡∂ 2).boundary S) ∧
        ∀ y ∉ range j, y ∈ (𝓡∂ 2).boundary F := by
  obtain ⟨ψ, hψ, hψ0, hψd⟩ := exists_planeEmbedding hp
  obtain ⟨g, L, hL, hg, hmono, hg0, hgL, hgd⟩ := exists_radialProfile
  have hg1 : ∀ t, 0 < t → 1 < g t := fun t ht => hg0 ▸ hmono ht
  -- the closed outside of the unit disc
  let K : Set (EuclideanSpace ℝ (Fin 2)) := {z | 1 ≤ ‖z‖}
  have hH : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ fun z : EuclideanSpace ℝ (Fin 2) => ‖z‖ ^ 2 - 1 :=
    ((contDiff_norm_sq ℝ).sub contDiff_const).contMDiff
  have hK : ∀ z, z ∈ K ↔ (0 : ℝ) ≤ ‖z‖ ^ 2 - 1 := fun z => by
    show 1 ≤ ‖z‖ ↔ _
    rw [sub_nonneg, ← one_le_sq_iff₀ (norm_nonneg z)]
  have hreg : ∀ z : EuclideanSpace ℝ (Fin 2), ‖z‖ ^ 2 - 1 = 0 →
      Surjective (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun z => ‖z‖ ^ 2 - 1) z) := fun z hz (r : ℝ) => by
    rw [mfderiv_eq_fderiv, fderiv_sub_const, (hasStrictFDerivAt_norm_sq z).hasFDerivAt.fderiv]
    refine ⟨(r / 2) • z, ?_⟩
    show 2 • innerSL ℝ z ((r / 2) • z) = r
    rw [innerSL_apply_apply, real_inner_smul_right, real_inner_self_eq_norm_sq,
      show ‖z‖ ^ 2 = 1 by linarith, nsmul_eq_mul]
    norm_num
    ring
  have hint : ∀ z : EuclideanSpace ℝ (Fin 2), 1 < ‖z‖ → z ∈ interior K := fun z hz =>
    mem_interior.2 ⟨{w | 1 < ‖w‖}, fun w hw => le_of_lt (a := (1 : ℝ)) hw,
      isOpen_lt continuous_const continuous_norm, hz⟩
  have hc : ∀ y : K, ∃ c : Manifold.SubdomainChart 2 K, (y : EuclideanSpace ℝ (Fin 2)) ∈
      c.toFlat.source := fun y => by
    rcases (show (1 : ℝ) ≤ ‖(y : EuclideanSpace ℝ (Fin 2))‖ from y.2).lt_or_eq with h | h
    · exact Manifold.SubdomainChart.exists_of_mem_interior (hint _ h)
    · exact (Manifold.exists_subdomainChart_superlevel hH hK hreg
        (show ‖(y : EuclideanSpace ℝ (Fin 2))‖ ^ 2 - 1 = 0 by rw [← h]; norm_num)).imp
          fun c hc => hc.1
  let _ := Manifold.SubdomainChart.chartedSpace hc
  have : IsManifold (𝓡∂ 2) ∞ K := Manifold.SubdomainChart.isManifold hc
  have hbdK : ∀ y : K, (𝓡∂ 2).IsBoundaryPoint y ↔ ‖(y : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
      fun y => by
    rcases (show (1 : ℝ) ≤ ‖(y : EuclideanSpace ℝ (Fin 2))‖ from y.2).lt_or_eq with h | h
    · refine iff_of_false (fun hb => ?_) h.ne'
      exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint y).1
        (Manifold.SubdomainChart.isInteriorPoint_of_mem_interior hc (hint _ h)) hb
    · obtain ⟨c, hcy, hc0⟩ := Manifold.exists_subdomainChart_superlevel hH hK hreg
        (show ‖(y : EuclideanSpace ℝ (Fin 2))‖ ^ 2 - 1 = 0 by rw [← h]; norm_num)
      rw [Manifold.SubdomainChart.isBoundaryPoint_iff hc c y hcy, hc0 _ hcy, ← h]
      simp
  -- the radial stretch
  let R : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun w => (g ‖w‖ / ‖w‖) • w
  have hR : ∀ w : EuclideanSpace ℝ (Fin 2), w ≠ 0 → ‖R w‖ = g ‖w‖ := fun w hw => by
    have ht := norm_pos_iff.2 hw
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (zero_le_one.trans (hg1 _ ht).le) ht.le),
      div_mul_cancel₀ _ ht.ne']
  have hRinj : InjOn R {w | w ≠ 0} := fun a ha b hb hab => by
    have hn : ‖a‖ = ‖b‖ := hmono.injective (by rw [← hR a ha, ← hR b hb, hab])
    have ht := norm_pos_iff.2 ha
    simp only [R, hn] at hab
    exact smul_right_injective _ (div_pos (zero_lt_one.trans (hg1 _ ht)) ht).ne'
      (by rw [hn]; exact hab)
  have hRonto : ∀ y : EuclideanSpace ℝ (Fin 2), 1 < ‖y‖ → ∃ w, w ≠ 0 ∧ R w = y := fun y hy => by
    obtain ⟨t, htI, htg⟩ := intermediate_value_Icc (le_max_of_le_left (norm_nonneg y))
      hg.continuous.continuousOn (show ‖y‖ ∈ Icc (g 0) (g (max ‖y‖ L)) from
        ⟨hg0 ▸ hy.le, (le_max_left _ _).trans (hgL _ (le_max_right _ _)).ge⟩)
    have ht : 0 < t := htI.1.lt_or_eq.resolve_right fun h => by
      rw [← h, hg0] at htg
      linarith
    have hy0 : 0 < ‖y‖ := one_pos.trans hy
    refine ⟨(t / ‖y‖) • y, smul_ne_zero (div_pos ht hy0).ne' (norm_pos_iff.1 hy0), ?_⟩
    have hn : ‖(t / ‖y‖) • y‖ = t := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg ht.le hy0.le), div_mul_cancel₀ _ hy0.ne']
    simp only [R, hn, htg, smul_smul]
    rw [div_mul_div_cancel₀ ht.ne', div_self hy0.ne', one_smul]
  -- the chart of the plane read on the surface
  let e := (hψ.toOpenPartialHomeomorph ψ).symm
  have heψ : ∀ w, e (ψ w) = w := fun w => hψ.toOpenPartialHomeomorph_left_inv
  have hed : ∀ w, ContMDiffAt (𝓡∂ 2) (𝓡 2) ∞ e (ψ w) ∧
      Bijective (mfderiv (𝓡∂ 2) (𝓡 2) e (ψ w)) := fun w => by
    have hev : (hψd w).localInverse =ᶠ[𝓝 (ψ w)] e := by
      filter_upwards [(hψd w).localInverse.open_source.mem_nhds (hψd w).localInverse_mem_source]
        with y hy
      have h2 := (hψd w).localInverse_right_inv hy
      calc (hψd w).localInverse y = e (ψ ((hψd w).localInverse y)) := (heψ _).symm
        _ = e y := congrArg e h2
    refine ⟨(hψd w).localInverse_contMDiffAt.congr_of_eventuallyEq hev.symm, ?_⟩
    rw [← hev.mfderiv_eq]
    exact ((hψd w).localInverse_isLocalDiffeomorphAt.mfderivToContinuousLinearEquiv
      (by simp)).bijective
  have hψp : ∀ w, w ≠ 0 → ψ w ∈ U := fun w hw => by
    show ψ w ∈ (U : Set S)
    rw [hU, mem_compl_singleton_iff, ← hψ0]
    exact hψ.injective.ne hw
  let P : Set U := Subtype.val ⁻¹' range ψ
  have hP : ∀ {x : U}, x ∈ P → ∃ w, w ≠ 0 ∧ ψ w = x := fun {x} hx => by
    obtain ⟨w, hw⟩ := hx
    refine ⟨w, fun h => ?_, hw⟩
    have hx' : (x : S) ∈ (U : Set S) := x.2
    rw [hU, mem_compl_singleton_iff, ← hw, h, hψ0] at hx'
    exact hx' rfl
  have hone : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ K := by simp [K]
  classical
  let σ : U → K := fun x =>
    if h : R (e x) ∈ K then ⟨R (e x), h⟩ else ⟨EuclideanSpace.single 0 1, hone⟩
  have hσ : ∀ {x : U} {w}, w ≠ 0 → ψ w = x → (σ x : EuclideanSpace ℝ (Fin 2)) = R w :=
    fun {x w} hw hx => by
      have h1 : R (e x) = R w := by rw [← hx, heψ]
      have h2 : R w ∈ K := show 1 ≤ ‖R w‖ by
        rw [hR w hw]; exact (hg1 _ (norm_pos_iff.2 hw)).le
      simp only [σ, dif_pos (h1 ▸ h2 : R (e x) ∈ K), h1]
  have hPo : IsOpen P := hψ.isOpen_range.preimage continuous_subtype_val
  have hval : ∀ y : K, Bijective (mfderiv (𝓡∂ 2) (𝓡 2)
      (Subtype.val : K → EuclideanSpace ℝ (Fin 2)) y) :=
    Manifold.SubdomainChart.bijective_mfderiv_val hc
  have hσd : ∀ x ∈ P, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ σ x := fun x hx => by
    have hcomp : ∀ x ∈ P, (Subtype.val ∘ σ) =ᶠ[𝓝 x] fun x : U => R (e (x : S)) := fun x hx => by
      filter_upwards [hPo.mem_nhds hx] with z hz
      obtain ⟨w, hw, hwz⟩ := hP hz
      rw [comp_apply, hσ hw hwz, ← hwz, heψ]
    have hRe : ∀ x ∈ P, ContMDiffAt (𝓡∂ 2) (𝓡 2) ∞ (fun x : U => R (e (x : S))) x ∧
        Bijective (mfderiv (𝓡∂ 2) (𝓡 2) (fun x : U => R (e (x : S))) x) := fun x hx => by
      obtain ⟨w, hw, hwx⟩ := hP hx
      obtain ⟨h1, h2⟩ := contDiffAt_radialStretch_and_injective hg
        (fun t ht => zero_lt_one.trans (hg1 t ht)) hgd hw
      have h3 := hed w
      rw [hwx] at h3
      have h4 : ContMDiffAt (𝓡 2) (𝓡 2) ∞ R (e (x : S)) := by
        rw [← hwx, heψ]; exact h1.contMDiffAt
      have hv := Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡∂ 2) (n := ∞) U x
      have h5 : ContMDiffAt (𝓡∂ 2) (𝓡 2) ∞ (e ∘ Subtype.val : U → _) x :=
        h3.1.comp x hv.contMDiffAt
      refine ⟨ContMDiffAt.comp (g := R) (f := e ∘ Subtype.val) x h4 h5, ?_⟩
      show Bijective (mfderiv (𝓡∂ 2) (𝓡 2) (R ∘ (e ∘ Subtype.val)) x)
      rw [mfderiv_comp x (h4.mdifferentiableAt (by simp)) (h5.mdifferentiableAt (by simp)),
        mfderiv_comp x (h3.1.mdifferentiableAt (by simp)) (hv.mdifferentiableAt (by simp))]
      refine Bijective.comp (g := mfderiv (𝓡 2) (𝓡 2) R (e (x : S))) ?_
        (Bijective.comp (g := mfderiv (𝓡∂ 2) (𝓡 2) e (x : S)) h3.2
          (hv.mfderivToContinuousLinearEquiv (by simp)).bijective)
      rw [← hwx, heψ, mfderiv_eq_fderiv]
      exact ⟨h2, LinearMap.surjective_of_injective (f := (fderiv ℝ R w).toLinearMap) h2⟩
    have hsm : ∀ x ∈ P, ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ σ x := fun x hx =>
      Manifold.SubdomainChart.contMDiffWithinAt_of_comp_val hc
        ((hRe x hx).1.congr_of_eventuallyEq (hcomp x hx)).contMDiffWithinAt
    have hxi : (𝓡∂ 2).IsInteriorPoint x := by
      obtain ⟨w, -, hwx⟩ := hP hx
      rw [(𝓡∂ 2).isInteriorPoint_iff_isInteriorPoint_val, ← hwx]
      exact (hψd w).mdifferentiableAt (by simp) |>.isInteriorPoint_of_surjective_mfderiv
        ((hψd w).mfderivToContinuousLinearEquiv (by simp)).surjective
        BoundarylessManifold.isInteriorPoint
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) hxi
      (eventually_of_mem (hPo.mem_nhds hx) hsm) ?_
    have h := (hRe x hx).2
    rw [← (hcomp x hx).mfderiv_eq, mfderiv_comp x ((Manifold.SubdomainChart.contMDiff_val hc
      (σ x)).mdifferentiableAt (by simp)) ((hsm x hx).mdifferentiableAt (by simp))] at h
    exact (Bijective.of_comp_iff' (hval (σ x)) _).1 h
  have hσinj : InjOn σ P := fun a ha b hb hab => by
    obtain ⟨v, hv, hva⟩ := hP ha
    obtain ⟨w, hw, hwb⟩ := hP hb
    have := hRinj hv hw (by rw [← hσ hv hva, ← hσ hw hwb, hab])
    exact Subtype.ext (by rw [← hva, ← hwb, this])
  have : Nonempty U := ⟨⟨_, hψp _ (show EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ≠ 0 by simp)⟩⟩
  obtain ⟨D, hDU, hDV, hDσ, hD⟩ :=
    Manifold.OpenGluing.exists_of_isLocalDiffeomorphAt ⟨P, hPo⟩ σ hσinj hσd
  have hDU' : ∀ x, x ∈ D.U ↔ x ∈ P := fun x => by rw [hDU]; rfl
  have hVmem : ∀ y : K, y ∈ D.V ↔ 1 < ‖(y : EuclideanSpace ℝ (Fin 2))‖ := fun y => by
    rw [← SetLike.mem_coe, hDV]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨w, hw, hwx⟩ := hP hx
      rw [hσ hw hwx, hR w hw]
      exact hg1 _ (norm_pos_iff.2 hw)
    · intro hy
      obtain ⟨w, hw, hwy⟩ := hRonto _ hy
      exact ⟨⟨ψ w, hψp w hw⟩, ⟨w, rfl⟩, Subtype.ext ((hσ hw rfl).trans hwy)⟩
  have hB : IsClosed (ψ '' closedBall 0 1) :=
    ((isCompact_closedBall _ _).image hψ.continuous).isClosed
  have hout : ∀ w, w ≠ 0 → ψ w ∉ ψ '' closedBall 0 1 → g 1 < ‖R w‖ := fun w hw hn => by
    rw [hR w hw]
    exact hmono (not_le.1 fun h => hn ⟨w, mem_closedBall_zero_iff.2 h, rfl⟩)
  have ht2 : T2Space D.Space := by
    refine D.t2Space fun x y hx hy => ?_
    refine ⟨Subtype.val ⁻¹' (ψ '' closedBall 0 1)ᶜ,
      {z : K | ‖(z : EuclideanSpace ℝ (Fin 2))‖ < g 1},
      hB.isOpen_compl.preimage continuous_subtype_val,
      isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const,
      fun ⟨w, _, hw⟩ => hx ((hDU' x).2 ⟨w, hw⟩), ?_, fun x' hx' hxU => ?_⟩
    · exact lt_of_le_of_lt (not_lt.1 fun h => hy ((hVmem y).2 h)) (hg1 1 one_pos)
    · obtain ⟨w, hw, hwx⟩ := hP ((hDU' x').1 hxU)
      show ¬ ‖(D.σ x' : EuclideanSpace ℝ (Fin 2))‖ < g 1
      rw [hDσ, hσ hw hwx]
      exact (hout w hw (hwx ▸ hx')).le.not_gt
  have hcpt : CompactSpace D.Space := by
    refine D.compactSpace (K₁ := Subtype.val ⁻¹' (ψ '' ball 0 1)ᶜ)
      (K₂ := {z : K | ‖(z : EuclideanSpace ℝ (Fin 2))‖ ≤ g 1}) ?_ ?_ (fun x => ?_) fun y => ?_
    · rw [Subtype.isCompact_iff, image_preimage_eq_of_subset]
      · exact (hψ.isOpenMap _ isOpen_ball).isClosed_compl.isCompact
      · intro x hx
        refine ⟨⟨x, ?_⟩, rfl⟩
        show x ∈ (U : Set S)
        rw [hU]
        rintro rfl
        exact hx ⟨0, mem_ball_self one_pos, hψ0⟩
    · rw [Subtype.isCompact_iff]
      have : Subtype.val '' {z : K | ‖(z : EuclideanSpace ℝ (Fin 2))‖ ≤ g 1} =
          closedBall 0 (g 1) ∩ K := by
        ext z
        simp [and_comm]
      rw [this]
      exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
    · refine or_iff_not_imp_left.2 fun hx => ?_
      obtain ⟨v, hv, hvx⟩ := not_not.1 hx
      have hxP : x ∈ P := ⟨v, hvx⟩
      obtain ⟨w, hw, hwx⟩ := hP hxP
      refine ⟨(hDU' x).2 hxP, show ‖(D.σ x : EuclideanSpace ℝ (Fin 2))‖ ≤ g 1 from ?_⟩
      rw [hDσ, hσ hw hwx, hR w hw]
      rw [← hψ.injective (hvx.trans hwx.symm)]
      exact hmono.monotone (mem_ball_zero_iff.1 hv).le
    · refine or_iff_not_imp_left.2 fun hy => ?_
      have hy' : g 1 < ‖(y : EuclideanSpace ℝ (Fin 2))‖ := not_le.1 hy
      have hyV : y ∈ D.V := (hVmem y).2 ((hg1 1 one_pos).trans hy')
      refine ⟨hyV, fun ⟨v, hv, hvx⟩ => ?_⟩
      obtain ⟨w, hw, hwx⟩ := hP ((hDU' _).1 (D.τ_mem y hyV))
      have hys : σ (D.τ y) = y := by rw [← hDσ]; exact D.σ_τ y hyV
      rw [← hys, hσ hw hwx, hR w hw, ← hψ.injective (hvx.trans hwx.symm)] at hy'
      exact absurd (hmono.lt_iff_lt.1 hy') (not_lt.2 (mem_ball_zero_iff.1 hv).le)
  have : IsManifold (𝓡∂ 2) ∞ D.Space := Manifold.OpenGluing.isManifold hD
  -- orientations
  let ν : K → S := fun y => ψ y
  have hν : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ν :=
    hψd.contMDiff.comp (Manifold.SubdomainChart.contMDiff_val hc)
  have hνb : ∀ y, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) ν y) := fun y => by
    show Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) (ψ ∘ Subtype.val) y)
    rw [mfderiv_comp y ((hψd _).mdifferentiableAt (by simp))
      ((Manifold.SubdomainChart.contMDiff_val hc y).mdifferentiableAt (by simp))]
    exact Bijective.comp (g := mfderiv (𝓡 2) (𝓡∂ 2) ψ y)
      ((hψd _).mfderivToContinuousLinearEquiv (by simp)).bijective (hval y)
  let oK := o.comap ν (hν.of_le (by simp)) hνb
  have hνσ : ∀ x ∈ P, (o.restrictOpens U).PreservesAt oK σ x := by
    have hΦd : ∀ x ∈ P, ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) 1 (ν ∘ σ) x ∧
        Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) (ν ∘ σ) x) := fun x hx => by
      refine ⟨((hν _).comp x (hσd x hx).contMDiffAt).of_le (by simp), ?_⟩
      rw [mfderiv_comp x ((hν _).mdifferentiableAt (by simp))
        ((hσd x hx).mdifferentiableAt (by simp))]
      exact Bijective.comp (g := mfderiv (𝓡∂ 2) (𝓡∂ 2) ν (σ x)) (hνb _)
        ((hσd x hx).mfderivToContinuousLinearEquiv (by simp)).bijective
    have hPc : IsPreconnected P := by
      have hr : range ψ \ {p} = ψ '' {0}ᶜ := by
        rw [← hψ0, compl_eq_univ_sdiff, image_sdiff hψ.injective, image_univ, image_singleton]
      have hrk : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
        rw [← Module.finrank_eq_rank]; norm_num
      have := ((isConnected_compl_singleton_of_one_lt_rank hrk
        (0 : EuclideanSpace ℝ (Fin 2))).isPreconnected.image ψ hψ.continuous.continuousOn)
      rw [← hr] at this
      refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
      convert this using 1
      ext z
      refine ⟨fun ⟨x, hx, hxz⟩ => ⟨hxz ▸ hx, fun h => ?_⟩, fun ⟨h1, h2⟩ => ?_⟩
      · have hxU : z ∈ (U : Set S) := hxz ▸ x.2
        rw [hU] at hxU
        exact hxU h
      · exact ⟨⟨z, show z ∈ (U : Set S) by rw [hU]; exact h2⟩, h1, rfl⟩
    set w₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (L + 1) with hw₀
    have hn₀ : ‖w₀‖ = L + 1 := by simp [hw₀, abs_of_pos (by linarith : 0 < L + 1)]
    have hw₀' : w₀ ≠ 0 := norm_pos_iff.1 (by linarith)
    set x₀ : U := ⟨ψ w₀, hψp w₀ hw₀'⟩
    have hfar : ∀ᶠ x in 𝓝 x₀, ν (σ x) = x := by
      have hO : IsOpen (Subtype.val ⁻¹' (ψ '' {w | L < ‖w‖}) : Set U) :=
        (hψ.isOpenMap _ (isOpen_lt continuous_const continuous_norm)).preimage
          continuous_subtype_val
      filter_upwards [hO.mem_nhds (show x₀ ∈ _ from ⟨w₀, show L < ‖w₀‖ by linarith, rfl⟩)]
        with x hx
      obtain ⟨w, hwL, hwx⟩ := hx
      have hw : w ≠ 0 := norm_pos_iff.1 (hL.trans hwL)
      show ψ (σ x) = _
      rw [hσ hw hwx]
      simp only [R]
      rw [hgL _ hwL.le, div_self (norm_ne_zero_iff.2 hw), one_smul, hwx]
    have h₀ : (o.restrictOpens U).PreservesAt o (ν ∘ σ) x₀ :=
      (Manifold.Orientation.preserves_iff_forall_preservesAt.1
        (o.restrictOpens_preserves U) x₀).congr_of_eventuallyEq
          (hfar.mono fun x hx => by simpa using hx.symm)
    intro x hx
    have h := preservesAt_of_isPreconnected hPo hPc (fun x hx => (hΦd x hx).1)
      (fun x hx => (hΦd x hx).2) (show x₀ ∈ P from ⟨w₀, rfl⟩) h₀ x hx
    exact Manifold.Orientation.PreservesAt.of_comp_left (g := ν)
      (Manifold.Orientation.preserves_iff_forall_preservesAt.1
        (Manifold.Orientation.preserves_comap o ν _ hνb) (σ x)) h
      ((hν _).mdifferentiableAt (by simp)) ((hσd x hx).mdifferentiableAt (by simp))
  have hD1 : D.IsSmooth (𝓡∂ 2) 1 :=
    ⟨fun x hx => (hD.1 x hx).of_le (by simp), fun y hy => (hD.2 y hy).of_le (by simp)⟩
  obtain ⟨oS, hoS, -⟩ := Manifold.OpenGluing.exists_orientation hD1 (o.restrictOpens U) oK
    fun x hx => hDσ ▸ hνσ x ((hDU' x).1 hx)
  refine ⟨D.Space, inferInstance, inferInstance, inferInstance, ht2, hcpt, oS, D.inl,
    D.isOpenEmbedding_inl, Manifold.OpenGluing.isLocalDiffeomorphAt_inl hD, hoS,
    fun x => ?_, fun y hy => ?_⟩
  · rw [Manifold.OpenGluing.boundary_eq hD (by simp), mem_union,
      D.inl_injective.mem_set_image]
    refine ⟨fun h => ?_, fun h => Or.inl ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2 h)⟩
    rcases h with h | ⟨y, hy, hxy⟩
    · exact (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1 h
    · obtain ⟨hxU, rfl⟩ := D.inl_eq_inr_iff.1 hxy.symm
      exact absurd ((hbdK _).1 hy) ((hVmem _).1 (D.σ_mem x hxU)).ne'
  · obtain ⟨x | z, rfl⟩ := D.surjective_proj y
    · exact absurd ⟨x, rfl⟩ hy
    · rw [Manifold.OpenGluing.boundary_eq hD (by simp)]
      refine Or.inr ⟨z, (hbdK z).2 (le_antisymm (not_lt.1 fun h => hy ?_) z.2), rfl⟩
      exact ⟨D.τ z, (D.inr_of_mem ((hVmem z).2 h)).symm⟩

/-- **Punctures become boundary circles.** For finitely many interior points `P` of a compact
oriented surface `S` with open complement `U` there are a compact oriented surface `F` and a
smooth open embedding `U → F` preserving orientation and boundary such that every point outside
its image is a boundary point whose boundary component misses the image. -/
theorem exists_holedSurface {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : Manifold.Orientation (𝓡∂ 2) S) {P : Set S} (hP : P.Finite)
    (hPi : ∀ p ∈ P, p ∉ (𝓡∂ 2).boundary S) (U : TopologicalSpace.Opens S)
    (hU : (U : Set S) = Pᶜ) :
    ∃ (F : Type) (_ : TopologicalSpace F) (_ : ChartedSpace (EuclideanHalfSpace 2) F)
      (_ : IsManifold (𝓡∂ 2) ∞ F) (_ : T2Space F) (_ : CompactSpace F)
      (_ : SecondCountableTopology F)
      (oF : Manifold.Orientation (𝓡∂ 2) F) (j : U → F),
      IsOpenEmbedding j ∧ ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ j ∧
        IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ j ∧
        (o.restrictOpens U).Preserves oF j ∧
        (∀ x : U, j x ∈ (𝓡∂ 2).boundary F ↔ (x : S) ∈ (𝓡∂ 2).boundary S) ∧
        ∀ y ∉ range j, y ∈ (𝓡∂ 2).boundary F ∧
          Disjoint (connectedComponentIn ((𝓡∂ 2).boundary F) y) (range j) := by
  have main : ∀ (n : ℕ) (S : Type) [TopologicalSpace S] [T2Space S] [CompactSpace S]
      [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
      (o : Manifold.Orientation (𝓡∂ 2) S) (P : Finset S), P.card = n →
      (∀ p ∈ P, p ∉ (𝓡∂ 2).boundary S) → ∀ U : TopologicalSpace.Opens S,
      (U : Set S) = (↑P)ᶜ →
      ∃ (F : Type) (_ : TopologicalSpace F) (_ : ChartedSpace (EuclideanHalfSpace 2) F)
        (_ : IsManifold (𝓡∂ 2) ∞ F) (_ : T2Space F) (_ : CompactSpace F)
        (oF : Manifold.Orientation (𝓡∂ 2) F) (j : U → F),
        IsOpenEmbedding j ∧ IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ j ∧
          (o.restrictOpens U).Preserves oF j ∧
          (∀ x : U, j x ∈ (𝓡∂ 2).boundary F ↔ (x : S) ∈ (𝓡∂ 2).boundary S) ∧
          ∀ y ∉ range j, y ∈ (𝓡∂ 2).boundary F := by
    intro n
    induction n with
    | zero =>
      intro S _ _ _ _ _ o P hn _ U hU
      obtain rfl := Finset.card_eq_zero.1 hn
      refine ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, o,
        Subtype.val, U.isOpenEmbedding', Manifold.isLocalDiffeomorph_subtype_val U,
        o.restrictOpens_preserves U, fun x => Iff.rfl, fun y hy => absurd ?_ hy⟩
      rw [Subtype.range_coe]
      show y ∈ (U : Set S)
      simp [hU]
    | succ n ih =>
      intro S _ _ _ _ _ o P hn hPi U hU
      classical
      obtain ⟨p, P', hp, rfl, hn'⟩ := Finset.card_eq_succ.1 hn
      let U₁ : TopologicalSpace.Opens S := ⟨{p}ᶜ, isOpen_compl_singleton⟩
      obtain ⟨F₁, _, _, _, _, _, o₁, j₁, hj₁, hd₁, ho₁, hb₁, hr₁⟩ :=
        exists_holedSurface_singleton o (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint p).2
          (hPi p (Finset.mem_insert_self _ _))) U₁ rfl
      let P₁ : Finset F₁ := P'.attach.image fun q =>
        j₁ ⟨q.1, fun h => hp (mem_singleton_iff.1 h ▸ q.2)⟩
      have hP₁ : ∀ x : U₁, j₁ x ∈ P₁ ↔ (x : S) ∈ P' := fun x => by
        simp only [P₁, Finset.mem_image, Finset.mem_attach, true_and]
        exact ⟨fun ⟨q, hq⟩ => hj₁.injective hq ▸ q.2,
          fun h => ⟨⟨x, h⟩, rfl⟩⟩
      have hc₁ : P₁.card = n := by
        simp only [P₁]
        refine (Finset.card_image_of_injective P'.attach ?_).trans (Finset.card_attach.trans hn')
        exact fun a b h => Subtype.ext (congrArg (fun z : U₁ => (z : S)) (hj₁.injective h))
      have hi₁ : ∀ y ∈ P₁, y ∉ (𝓡∂ 2).boundary F₁ := fun y hy hb => by
        obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hy
        exact hPi _ (Finset.mem_insert_of_mem q.2) ((hb₁ _).1 hb)
      let U₂ : TopologicalSpace.Opens F₁ := ⟨(↑P₁)ᶜ, P₁.finite_toSet.isClosed.isOpen_compl⟩
      obtain ⟨F, _, _, _, _, _, oF, j₂, hj₂, hd₂, ho₂, hb₂, hr₂⟩ :=
        ih F₁ o₁ P₁ hc₁ hi₁ U₂ rfl
      have hU₁ : ∀ x : U, (x : S) ∈ U₁ := fun x => by
        have hx : (x : S) ∈ (U : Set S) := x.2
        simp only [hU, Finset.coe_insert, mem_compl_iff, mem_insert_iff, not_or] at hx
        exact hx.1
      have hU₂ : ∀ x : U, j₁ ⟨x, hU₁ x⟩ ∈ U₂ := fun x => by
        have hx : (x : S) ∈ (U : Set S) := x.2
        simp only [hU, Finset.coe_insert, mem_compl_iff, mem_insert_iff, not_or] at hx
        exact fun h => hx.2 ((hP₁ _).1 h)
      let i : U → U₁ := fun x => ⟨x, hU₁ x⟩
      have hi : IsOpenEmbedding i :=
        IsOpenEmbedding.of_comp _ U₁.isOpenEmbedding' U.isOpenEmbedding'
      have hid : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ i := fun x =>
        Manifold.isLocalDiffeomorphAt_of_comp_left (j := Subtype.val) Subtype.val_injective
          (Manifold.isLocalDiffeomorph_subtype_val U₁ _)
          (Manifold.isLocalDiffeomorph_subtype_val U x)
      let k : U → U₂ := fun x => ⟨j₁ (i x), hU₂ x⟩
      have hk : IsOpenEmbedding k :=
        IsOpenEmbedding.of_comp _ U₂.isOpenEmbedding' (hj₁.comp hi)
      have hkd : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ k := fun x =>
        Manifold.isLocalDiffeomorphAt_of_comp_left (j := Subtype.val) Subtype.val_injective
          (Manifold.isLocalDiffeomorph_subtype_val U₂ _)
          (IsLocalDiffeomorphAt.comp (𝓡∂ 2) F₁ (hid x) (hd₁ _))
      refine ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, oF,
        j₂ ∘ k, hj₂.comp hk, fun x => IsLocalDiffeomorphAt.comp (𝓡∂ 2) F (hkd x) (hd₂ _), ?_,
        fun x => ?_, fun y hy => ?_⟩
      · refine Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun x => ?_
        have hv : ∀ {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
            (V : TopologicalSpace.Opens M) (z : V),
            MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : V → M) z := fun V z =>
          (Manifold.isLocalDiffeomorph_subtype_val (n := ∞) V z).mdifferentiableAt (by simp)
        have hii : (o.restrictOpens U).PreservesAt (o.restrictOpens U₁) i x :=
          Manifold.Orientation.PreservesAt.of_comp_left (g := Subtype.val)
            (Manifold.Orientation.preserves_iff_forall_preservesAt.1
              (o.restrictOpens_preserves U₁) (i x))
            (Manifold.Orientation.preserves_iff_forall_preservesAt.1
              (o.restrictOpens_preserves U) x)
            (hv U₁ _) ((hid x).mdifferentiableAt (by simp))
        have hkk : (o.restrictOpens U).PreservesAt (o₁.restrictOpens U₂) k x :=
          Manifold.Orientation.PreservesAt.of_comp_left (g := Subtype.val)
            (Manifold.Orientation.preserves_iff_forall_preservesAt.1
              (o₁.restrictOpens_preserves U₂) (k x))
            ((Manifold.Orientation.preserves_iff_forall_preservesAt.1 ho₁ (i x)).comp hii
              ((hd₁ _).mdifferentiableAt (by simp)) ((hid x).mdifferentiableAt (by simp)))
            (hv U₂ _) ((hkd x).mdifferentiableAt (by simp))
        exact (Manifold.Orientation.preserves_iff_forall_preservesAt.1 ho₂ (k x)).comp hkk
          ((hd₂ _).mdifferentiableAt (by simp)) ((hkd x).mdifferentiableAt (by simp))
      · rw [comp_apply, hb₂, ← hb₁ (i x)]
      · by_cases hy₂ : y ∈ range j₂
        · obtain ⟨z, rfl⟩ := hy₂
          rw [hb₂]
          refine hr₁ _ fun ⟨x, hx⟩ => hy ?_
          have hxP : (x : S) ∉ P' := fun h => z.2 (show (z : F₁) ∈ P₁ by
            rw [← hx]; exact (hP₁ x).2 h)
          have hxU : (x : S) ∈ U := by
            show (x : S) ∈ (U : Set S)
            simp only [hU, Finset.coe_insert, mem_compl_iff, mem_insert_iff, not_or]
            exact ⟨x.2, hxP⟩
          exact ⟨⟨x, hxU⟩, congrArg j₂ (Subtype.ext hx)⟩
        · exact hr₂ y hy₂
  obtain ⟨F, _, _, _, _, _, oF, j, hj, hd, ho, hb, hr⟩ :=
    main _ S o hP.toFinset rfl (fun p hp => hPi p (hP.mem_toFinset.1 hp)) U
      (by rw [hU, hP.coe_toFinset])
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have : SecondCountableTopology F :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) F
  refine ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, oF, j, hj, hd.contMDiff, hd, ho, hb, fun y hy => ⟨hr y hy, ?_⟩⟩
  have hbdS : ∀ x ∈ (𝓡∂ 2).boundary S, x ∈ U := fun x hx => by
    show x ∈ (U : Set S)
    rw [hU]
    exact fun h => hPi x h hx
  have heq : (𝓡∂ 2).boundary F ∩ range j =
      j '' (Subtype.val ⁻¹' (𝓡∂ 2).boundary S) := by
    ext z
    constructor
    · rintro ⟨hz, x, rfl⟩
      exact ⟨x, (hb x).1 hz, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(hb x).2 hx, mem_range_self x⟩
  have hcl : IsClosed ((𝓡∂ 2).boundary F ∩ range j) := by
    rw [heq]
    refine (IsCompact.image ?_ hj.continuous).isClosed
    rw [Subtype.isCompact_iff, image_preimage_eq_of_subset
      (fun x hx => ⟨⟨x, hbdS x hx⟩, rfl⟩)]
    exact ((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)).isCompact
  rw [disjoint_left]
  intro z hz hzr
  have hyC := mem_connectedComponentIn (hr y hy)
  obtain ⟨q, hq, hq₁, hq₂⟩ := isPreconnected_connectedComponentIn
    (range j) ((𝓡∂ 2).boundary F ∩ range j)ᶜ hj.isOpen_range hcl.isOpen_compl
    (fun q _ => (em (q ∈ range j)).imp id fun h h' => h h'.2)
    ⟨z, hz, hzr⟩ ⟨y, hyC, fun h => hy h.2⟩
  exact hq₂ ⟨connectedComponentIn_subset _ _ hq, hq₁⟩

end Export
