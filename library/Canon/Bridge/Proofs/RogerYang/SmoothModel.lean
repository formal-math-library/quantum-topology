/-
An edge model isotopic to a given smooth triangulation.
-/
import Canon.Bridge.Proofs.RogerYang.PuncturedDisc
import Canon.Lemmas.Skein.RogerYang.Poisson.CuspDiscsExist
import Canon.Lemmas.Skein.RogerYang.Poisson.EdgeModel
import Canon.Lemmas.Surface.IdealTriangulation.SideCurve
import Canon.Lemmas.Teichmuller.Penner.MappingClassTransport
import Canon.Lemmas.Topology.AlexanderTrickCharts

/-!
# Edge models of smooth triangulations

A smooth ideal triangulation of a punctured surface is moved, by a homeomorphism supported in
small discs round the punctures and isotopic to the identity, to a triangulation which is an edge
model: at every puncture a smooth chart has the edges as equally spaced radii.  Lambda lengths do
not change.

Route: cusp discs are smoothed at their centres by `Canon.exists_chart_of_puncturedDisc`; the
change of parameter is undone by the Alexander trick, `Homeomorph.exists_isotopy_of_charts`.

## Main statement

* `Skein.RogerYang.Poisson.exists_isEdgeModel`
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Surface Surface.IdealRealization Skein.RogerYang.Straighten

noncomputable section

namespace Skein.RogerYang.Poisson

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar]

/-- A chart onto the disc which near the circle agrees with a positive disc is positive. -/
private theorem isPositiveChart_of_eqOn (o : Manifold.Orientation (𝓡 2) Sbar)
    {χ : OpenPartialHomeomorph Sbar ℂ} (htgt : χ.target = ball 0 1)
    (h1 : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ χ χ.source)
    (h2 : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ χ.symm χ.target) {f : ℂ → Sbar} {r : ℝ} (hr : r < 1)
    (heq : ∀ z ∈ ball (0 : ℂ) 1, r < ‖z‖ → χ.symm z = f z)
    (hf : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 →
      (Manifold.Orientation.euclidean 2).PreservesAt o (f ∘ planeC) (planeC.symm z)) :
    IsPositiveChart o χ := by
  let Φ : PartialDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ℂ Sbar ∞ :=
    ⟨χ.symm.toPartialEquiv, χ.open_target, χ.open_source, h2, h1⟩
  set W := planeC ⁻¹' ball (0 : ℂ) 1 with hW
  have hloc : ∀ u ∈ W, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (χ.symm ∘ planeC) u := fun u hu =>
    (planeC.toDiffeomorph.isLocalDiffeomorph u).comp (𝓡 2) Sbar
      ⟨Φ, (htgt.symm ▸ hu : planeC u ∈ χ.target), fun _ _ => rfl⟩
  set P := {u ∈ W | (Manifold.Orientation.euclidean 2).PreservesAt o (χ.symm ∘ planeC) u}
  have hWo : IsOpen W := isOpen_ball.preimage planeC.continuous
  have hP : IsOpen P := isOpen_iff_mem_nhds.2 fun u hu =>
    inter_mem (hWo.mem_nhds hu.1)
      (hu.2.eventually ((hloc u hu.1).contMDiffAt.of_le (by simp)))
  have hne : (W ∩ P).Nonempty := by
    set ρ := (max r 0 + 1) / 2 with hρ
    have hρ0 : 0 < ρ := by rw [hρ]; positivity
    have hρr : r < ρ := by linarith [le_max_left r 0, max_lt hr one_pos]
    have hρ1 : ρ < 1 := by linarith [max_lt hr one_pos]
    have hn : ‖(ρ : ℂ)‖ = ρ := by rw [Complex.norm_real, Real.norm_of_nonneg hρ0.le]
    have hz : (ρ : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (hn.trans_lt hρ1)
    have hzW : planeC.symm (ρ : ℂ) ∈ W := by
      rw [hW, mem_preimage, planeC.apply_symm_apply]
      exact hz
    refine ⟨_, hzW, hzW, (hf _ hz (by exact_mod_cast hρ0.ne')).congr_of_eventuallyEq ?_⟩
    have hopen : IsOpen (W ∩ {u | r < ‖planeC u‖}) :=
      hWo.inter (isOpen_lt continuous_const planeC.continuous.norm)
    filter_upwards [hopen.mem_nhds (x := planeC.symm (ρ : ℂ)) ⟨hzW, by
      rw [mem_ofPred_eq, planeC.apply_symm_apply, hn]; exact hρr⟩] with u hu
    exact (heq _ hu.1 hu.2).symm
  have hsub : W ⊆ P := by
    refine (((convex_ball (0 : ℂ) 1).linear_preimage
      planeC.toLinearEquiv.toLinearMap).isPreconnected).subset_of_closure_inter_subset hP hne ?_
    rintro u ⟨hu, huW⟩
    exact ⟨huW, Manifold.Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt (by simp)
      (hloc u huW) (closure_mono (fun v hv => hv.2) hu)⟩
  intro z hz
  refine (hsub ?_).2
  rw [hW, mem_preimage, planeC.apply_symm_apply, ← htgt]
  exact hz

variable {U : TopologicalSpace.Opens Sbar} {n : ℕ} {E : Type*}
  {T₁ : Surface.IdealTriangulation U (Fin n) E} {o : Manifold.Orientation (𝓡 2) Sbar}

/-- **A smooth triangulation is isotopic to an edge model.** -/
theorem exists_isEdgeModel {g k : ℕ}
    (hS : Surface.IsPuncturedSurface (Subtype.val : U → Sbar) g k)
    (oU : Manifold.Orientation (𝓡 2) U) (hoU : oU.Preserves o (Subtype.val : U → Sbar))
    (hsm : T₁.IsSmooth (𝓡 2) oU) :
    ∃ (T' : Surface.IdealTriangulation U (Fin n) E)
      (χ : Fin n × Fin 3 → OpenPartialHomeomorph Sbar ℂ)
      (ξ : Fin n × Fin 3 → ℝ × ℝ → Surface.idealTriangle),
      IsEdgeModel o T' χ ξ ∧ T'.side = T₁.side ∧
      ∀ (x : Teichmuller.DecoratedSpace (Subtype.val : U → Sbar)) e,
        Teichmuller.DecoratedSpace.signedLength x (T'.edgeSet e) =
          Teichmuller.DecoratedSpace.signedLength x (T₁.edgeSet e) := by
  have : T2Space Sbar := hS.1.t2Space
  have hs : Fact (SideLeTwo T₁.side) := ⟨T₁.sideLeTwo⟩
  obtain ⟨-, -, hb, -, -, -⟩ := exists_diffeomorph_opens hsm
  obtain ⟨D, ξ, hD⟩ := exists_isCuspDiscs o hS oU hoU T₁ hsm
  set σ := cornerPerm T₁.sideLeTwo hb with hσ
  have hsucc : Teichmuller.cornerSucc T₁ = ⇑σ := cornerSucc_eq T₁ hb
  -- the turns from the chosen corner of each puncture
  set rot : Fin n × Fin 3 → ℂ := fun p => Complex.exp (((2 * Real.pi * CuspCycle.idx σ p /
    CuspCycle.per σ p : ℝ) : ℂ) * Complex.I) with hrot
  have hrot1 : ∀ p, ‖rot p‖ = 1 := fun p => Complex.norm_exp_ofReal_mul_I _
  have hiter : ∀ (b : Fin n × Fin 3) (m : ℕ), ∀ z ∈ ball (0 : ℂ) 1, D (σ^[m] b) z = D b
      (Complex.exp (((2 * Real.pi * m / CuspCycle.per σ b : ℝ) : ℂ) * Complex.I) * z) := by
    intro b m
    induction m with
    | zero => intro z _; simp
    | succ m ih =>
      intro z hz
      have ht := hD.turn (σ^[m] b) z hz
      rw [hsucc] at ht
      change _ = D _ (Complex.exp (((2 * Real.pi / CuspCycle.per σ (σ^[m] b) : ℝ) : ℂ) *
        Complex.I) * z) at ht
      rw [CuspCycle.per_iterate] at ht
      rw [Function.iterate_succ_apply', ht, ih _ (by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
        exact mem_ball_zero_iff.1 hz), ← mul_assoc, ← Complex.exp_add]
      congr 3
      push_cast
      ring
  let R := {p : Fin n × Fin 3 // CuspCycle.base σ p = p}
  let rep : Fin n × Fin 3 → R := fun p => ⟨CuspCycle.base σ p, CuspCycle.base_base σ p⟩
  have hDrep : ∀ p, ∀ z ∈ ball (0 : ℂ) 1, D p z = D (rep p) (rot p * z) := fun p z hz => by
    have h := hiter (CuspCycle.base σ p) (CuspCycle.idx σ p) z hz
    rwa [CuspCycle.iterate_idx, CuspCycle.per_base] at h
  -- the smoothed discs
  choose r h χ₀ _ hr h0 hfix htgt hsrc hsymm hsm1 hsm2 using fun i : R =>
    Canon.exists_chart_of_puncturedDisc one_pos (hD.continuousOn i) (hD.injOn i)
      (hD.contMDiffOn i) (hD.injective_mfderiv i)
  have hinv : ∀ i, ∀ w ∈ ball (0 : ℂ) 1, (h i).symm w ∈ ball (0 : ℂ) 1 := fun i w hw => by
    by_contra hcon
    rw [mem_ball_zero_iff, not_lt] at hcon
    have h' := hfix i _ ((hr i).le.trans hcon)
    rw [Homeomorph.apply_symm_apply] at h'
    rw [← h'] at hcon
    exact hcon.not_gt (mem_ball_zero_iff.1 hw)
  have hdisj : Pairwise fun i j : R => Disjoint (χ₀ i).source (χ₀ j).source := fun i j hij => by
    change Disjoint (χ₀ i).source (χ₀ j).source
    rw [hsrc, hsrc]
    refine hD.disjoint i j ?_
    rintro ⟨m, hm⟩
    refine hij (Subtype.ext ?_)
    rw [hsucc] at hm
    rw [← i.2, ← j.2, ← hm, CuspCycle.base_iterate]
  obtain ⟨F, hF0, hF1, hFr, hFout, hFc, hFh⟩ :=
    Homeomorph.exists_isotopy_of_charts χ₀ hdisj htgt h hr hfix h0
  -- the isotopy fixes the punctures
  have hcentre : ∀ i : R, (χ₀ i).symm 0 = D i 0 := fun i => by
    rw [hsymm i 0 (mem_ball_self one_pos), h0]
  have hFU : ∀ x, x ∉ U → ∀ t, F (t, x) = x := fun x hx t => by
    by_cases hx' : ∃ i, x ∈ (χ₀ i).source
    · obtain ⟨i, hi⟩ := hx'
      rw [hsrc] at hi
      obtain ⟨w, hw, rfl⟩ := hi
      by_cases hw0 : w = 0
      · rw [hw0, ← hcentre, hFc]
      · exact absurd (hD.mem i w hw hw0) hx
    · exact hFout x (fun i hi => hx' ⟨i, hi⟩) t
  have hiff : ∀ t x, x ∈ U ↔ F (t, x) ∈ U := fun t x => by
    constructor
    · intro hx
      by_contra hF'
      exact hF' (((hFh t).injective (hFU _ hF' t)).symm ▸ hx)
    · intro hF'
      by_contra hx
      exact hx (hFU x hx t ▸ hF')
  let φt : unitInterval → (U ≃ₜ U) := fun t =>
    ((hFh t).homeomorph _).subtype fun x => hiff t x
  have hφ : (φt 1).IsotopicB (Homeomorph.refl U) := by
    refine Homeomorph.IsotopicB.symm (Homeomorph.isotopic_iff.2 ⟨⟨fun p => φt p.1 p.2, ?_⟩,
      fun x => Subtype.ext (hF0 x), fun x => rfl, fun t => (φt t).isHomeomorph⟩)
    exact Continuous.subtype_mk (F.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) _
  set Φ : Sbar → Sbar := fun x => F (1, x) with hΦ
  have hΦD : ∀ i : R, ∀ w ∈ ball (0 : ℂ) 1, Φ (D i w) = (χ₀ i).symm w := fun i w hw => by
    have hw' : (h i).symm w ∈ (χ₀ i).target := (htgt i).symm ▸ hinv i w hw
    have e : D i w = (χ₀ i).symm ((h i).symm w) := by
      rw [hsymm i _ (hinv i w hw), Homeomorph.apply_symm_apply]
    change F (1, D i w) = _
    rw [e, hF1 i _ ((χ₀ i).map_target hw'), (χ₀ i).right_inv hw', Homeomorph.apply_symm_apply]
  -- the charts of the corners
  let χ : Fin n × Fin 3 → OpenPartialHomeomorph Sbar ℂ := fun p =>
    (χ₀ (rep p)).transHomeomorph
      (Homeomorph.mulLeft₀ (rot p)⁻¹ (inv_ne_zero (Complex.exp_ne_zero _)))
  have hχs : ∀ p z, (χ p).symm z = (χ₀ (rep p)).symm (rot p * z) := fun p z => by
    change (χ₀ (rep p)).symm (((rot p)⁻¹)⁻¹ * z) = _
    rw [inv_inv]
  have hball : ∀ p, ∀ z ∈ ball (0 : ℂ) 1, rot p * z ∈ ball (0 : ℂ) 1 := fun p z hz => by
    rw [mem_ball_zero_iff, norm_mul, hrot1, one_mul]
    exact mem_ball_zero_iff.1 hz
  have hχt : ∀ p, (χ p).target = ball 0 1 := fun p => by
    ext z
    change ((rot p)⁻¹)⁻¹ * z ∈ (χ₀ (rep p)).target ↔ _
    rw [inv_inv, htgt, mem_ball_zero_iff, mem_ball_zero_iff, norm_mul, hrot1, one_mul]
  have hχD : ∀ p, ∀ z ∈ ball (0 : ℂ) 1, (χ p).symm z = Φ (D p z) := fun p z hz => by
    rw [hχs, hDrep p z hz, hΦD _ _ (hball p z hz)]
  have hc0 : ∀ p, (χ p).symm 0 = D p 0 := fun p => by
    rw [hχD p 0 (mem_ball_self one_pos)]
    exact hFU _ (hD.centre_notMem p) 1
  have hχ1 : ∀ p, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ (χ p) (χ p).source := fun p =>
    (contDiff_const.mul contDiff_id).contMDiff.comp_contMDiffOn (hsm1 (rep p))
  have hχ2 : ∀ p, ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ (χ p).symm (χ p).target := fun p => by
    have h1 := (hsm2 (rep p)).comp ((contDiff_const (c := rot p)).mul contDiff_id
      ).contMDiff.contMDiffOn (s := ball (0 : ℂ) 1) fun z hz => (htgt (rep p)).symm ▸ hball p z hz
    rw [hχt]
    exact h1.congr fun z _ => hχs p z
  have hend : ∀ p, IsEndChart (range (Subtype.val : U → Sbar))ᶜ (χ p) ((χ p).symm 0) := by
    intro p
    have h0t : (0 : ℂ) ∈ (χ p).target := (hχt p).symm ▸ mem_ball_self one_pos
    refine ⟨(χ p).map_target h0t, (χ p).right_inv h0t, hχ1 p, hχ2 p, ?_⟩
    rintro x ⟨hxs, hxV⟩
    rw [Subtype.range_coe] at hxV
    have hz := hχt p ▸ (χ p).map_source hxs
    have hx := (χ p).left_inv hxs
    by_cases hz0 : χ p x = 0
    · exact mem_singleton_iff.2 (hx.symm.trans (congrArg _ hz0))
    · rw [hχD p _ hz] at hx
      exact absurd (hx ▸ (hiff 1 _).1 (hD.mem p _ hz hz0)) hxV
  -- the homeomorphism is a local diffeomorphism of the surface
  have hloc : ∀ i : R, ∀ w ∈ ball (0 : ℂ) 1, w ≠ 0 →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (D i) w := by
    intro i w hw h0
    refine Canon.isLocalDiffeomorphAt_of_bijective_mfderiv_of_isInteriorPoint
      BoundarylessManifold.isInteriorPoint
      ((isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hw, h0⟩) (hD.contMDiffOn i)
      ⟨hD.injective_mfderiv i w hw h0, ?_⟩
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (K := ℝ)
      (show Module.finrank ℝ ℂ = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) by simp)
      (f := (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (D i) w).toLinearMap)).1 (hD.injective_mfderiv i w hw h0)
  have hΦloc : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ Φ x := by
    intro x hx
    by_cases hx' : ∃ i, x ∈ (χ₀ i).source
    · obtain ⟨i, hi⟩ := hx'
      rw [hsrc] at hi
      obtain ⟨w, hw, rfl⟩ := hi
      have hw0 : w ≠ 0 := fun e => hD.centre_notMem i (e ▸ hx)
      obtain ⟨Ψ, hwΨ, hΨ⟩ := hloc i w hw hw0
      have hxΨ : D i w ∈ Ψ.target := by rw [hΨ hwΨ]; exact Ψ.map_source hwΨ
      have hback : Ψ.symm (D i w) = w := by rw [hΨ hwΨ]; exact Ψ.left_inv hwΨ
      let Φ₀ : PartialDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ℂ Sbar ∞ :=
        ⟨(χ₀ i).symm.toPartialEquiv, (χ₀ i).open_target, (χ₀ i).open_source, hsm2 i, hsm1 i⟩
      have hΨl : IsLocalDiffeomorphAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ Ψ.symm (D i w) :=
        ⟨Ψ.symm, hxΨ, fun _ _ => rfl⟩
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (hΨl.comp (𝓡 2) Sbar (g := (χ₀ i).symm) ⟨Φ₀, by
          change Ψ.symm (D i w) ∈ (χ₀ i).target
          rw [hback, htgt]
          exact hw, fun _ _ => rfl⟩) ?_
      filter_upwards [Ψ.open_target.mem_nhds hxΨ, hΨl.contMDiffAt.continuousAt.eventually_mem
        (show ball (0 : ℂ) 1 ∈ 𝓝 (Ψ.symm (D i w)) from
          hback.symm ▸ isOpen_ball.mem_nhds hw)] with y hy hyb
      change (χ₀ i).symm (Ψ.symm y) = Φ y
      exact (hΦD i _ hyb).symm.trans
        (congrArg Φ ((hΨ (Ψ.map_target hy)).trans (Ψ.right_inv hy)))
    · have hev : id =ᶠ[𝓝 x] Φ := by
        set K := ⋃ i : R, (χ₀ i).symm '' closedBall 0 (r i)
        have hsubt : ∀ i, closedBall (0 : ℂ) (r i) ⊆ (χ₀ i).target := fun i => by
          rw [htgt]
          exact closedBall_subset_ball (hr i)
        have hK : IsCompact K := isCompact_iUnion fun i =>
          (isCompact_closedBall _ _).image_of_continuousOn
            ((χ₀ i).continuousOn_symm.mono (hsubt i))
        have hxK : x ∉ K := fun hxK => by
          obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hxK
          exact hx' ⟨i, (χ₀ i).map_target (hsubt i hz)⟩
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK] with y hy
        by_cases hy' : ∃ i, y ∈ (χ₀ i).source
        · obtain ⟨i, hi⟩ := hy'
          exact (hFr i y hi (le_of_not_gt fun hlt => hy (mem_iUnion.2
            ⟨i, _, mem_closedBall_zero_iff.2 hlt.le, (χ₀ i).left_inv hi⟩)) 1).symm
        · exact (hFout y (fun i hi => hy' ⟨i, hi⟩) 1).symm
      exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((Diffeomorph.refl (𝓡 2) Sbar ∞).isLocalDiffeomorph x) hev
  have hpos : ∀ p, IsPositiveChart o (χ p) := fun p =>
    isPositiveChart_of_eqOn o (hχt p) (hχ1 p) (hχ2 p) (hr (rep p))
      (fun y hy hyr => by
        rw [hχs, hsymm _ _ (hball p y hy), hDrep p y hy,
          hfix _ _ (by rw [norm_mul, hrot1, one_mul]; exact hyr.le)])
      (hD.positive p)
  set T' := T₁.congr (φt 1)
  have hsucc' : Teichmuller.cornerSucc T' = Teichmuller.cornerSucc T₁ := rfl
  refine ⟨T', χ, ξ, ⟨⟨fun p => ?_, fun p z hz hz0 => ?_, fun p => ?_, fun p => ?_, fun p => ?_,
    fun p z hz hz0 => ?_, fun p z hz hz0 => ?_, fun p z hz => ?_, fun p q hpq => ?_,
    hD.continuousOn_sector, fun p s hs' θ hθ => ?_, hD.sector_start, hD.sector_end⟩, hχt, hend,
    fun p => ?_, fun p => ?_, fun p => ?_, fun p t ht => ?_⟩, rfl, fun x e => ?_⟩
  · rw [hc0]
    exact hD.centre_notMem p
  · rw [hχD p z hz]
    exact (hiff 1 _).1 (hD.mem p z hz hz0)
  · exact hχt p ▸ (χ p).continuousOn_symm
  · exact hχt p ▸ (χ p).symm.injOn
  · exact (hχt p ▸ hχ2 p).mono sdiff_subset
  · exact injective_mfderiv_symm (hend p) ((hχt p).symm ▸ hz)
  · exact hpos p z ((hχt p).symm ▸ hz)
  · rw [hsucc']
    rw [hχD _ z hz, hχD p _ (by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact mem_ball_zero_iff.1 hz), hD.turn p z hz]
  · have e : ∀ p, (fun p => (χ p).symm) p '' ball 0 1 = Φ '' (D p '' ball 0 1) := fun p => by
      rw [image_image]
      exact image_congr fun z hz => hχD p z hz
    rw [e, e]
    exact (disjoint_image_iff (hFh 1).injective).2 (hD.disjoint p q hpq)
  · rw [hsucc']
    rw [hχD p _ (by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hs'.1.le]
      exact hs'.2), hD.apply_sector p s hs' θ hθ]
    rfl
  · exact hpos p
  · obtain ⟨h1, h2⟩ := partner_spec (hb p.1 (p.2 + 2))
    rw [hsucc', hsucc]
    exact ⟨h1, h2⟩
  · -- the edges are smooth
    obtain ⟨γ, hγ, hγs, -⟩ := hsm.exists_sideCurve p.1 p.2
    have hin : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ (fun t => (γ t : Sbar)) (Ioo 0 1) :=
      contMDiff_subtype_val.comp_contMDiffOn hγs
    intro t ht
    refine (((hΦloc _ (γ t).2).contMDiffAt.comp_contMDiffWithinAt t (hin t ht))).congr
      (fun s hs' => ?_) ?_ <;>
    · rw [edgeCurve_of_mem _ (by assumption), Function.comp_apply, hγ _ (by assumption)]
      rfl
  · obtain ⟨γ, hγ, hγs, hγi⟩ := hsm.exists_sideCurve p.1 p.2
    have hev : edgeCurve T' χ p =ᶠ[𝓝 t] fun s => Φ (γ s : Sbar) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs'
      rw [edgeCurve_of_mem _ hs', hγ s hs']
      rfl
    have hγd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) γ t :=
      (hγs.contMDiffAt (isOpen_Ioo.mem_nhds ht)).mdifferentiableAt (by simp)
    have hvd : MDifferentiableAt (𝓡 2) (𝓡 2) (Subtype.val : U → Sbar) (γ t) :=
      (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
    rw [hev.mfderiv_eq]
    have e : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun s => Φ (γ s : Sbar)) t =
        (mfderiv (𝓡 2) (𝓡 2) Φ (γ t : Sbar)).comp (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t) := by
      have e1 : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (Subtype.val ∘ γ) t = mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t := by
        rw [mfderiv_comp t hvd hγd, Manifold.mfderiv_opens_subtype_val]
        exact ContinuousLinearMap.id_comp _
      rw [← e1]
      exact mfderiv_comp t ((hΦloc _ (γ t).2).contMDiffAt.mdifferentiableAt (by simp))
        (hvd.comp t hγd)
    rw [e]
    exact (((hΦloc _ (γ t).2).mfderivToContinuousLinearEquiv (by simp)).injective).comp (hγi t ht)
  · refine (Teichmuller.DecoratedSpace.signedLength_eq_of_mk_eq hS x ?_).symm
    rw [Surface.IdealTriangulation.congr_edgeSet]
    exact Quot.sound ⟨φt 1, hφ, rfl⟩

end Skein.RogerYang.Poisson

end
