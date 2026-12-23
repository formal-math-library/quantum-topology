/-
Functions that mark immersed points.
-/
import Canon.Lemmas.BareCurves.Linear.Variation
import Canon.Lemmas.BareCurves.MapFamily.Marked
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Functions that mark immersed points

Near an immersed point a linear function in a chart of `X` is a coordinate of all the surfaces of a
family.

## Main results

* `BareCurves.exists_isMarking`: there are functions that mark immersed points.
-/

open Filter Function Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {w : V → S → X}

/-- A function that marks one point. -/
private theorem exists_mark {q : S} (hq : q ∈ (𝓡∂ 2).interior S)
    (hi : Injective (curveDeriv (E := E) (w 0) q))
    (hw : ∀ᶠ x in 𝓝 (0 : V), ∀ p, ContMDiffAt (𝓘(ℝ, V).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞
      (fun x : V × S => w x.1 x.2) (x, p)) :
    ∃ H : X → EuclideanSpace ℝ (Fin 2), ∃ N ∈ 𝓝 q, ∀ᶠ x in 𝓝 (0 : V),
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ H (w x q) ∧
      (let d : E →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) H (w x q)
      Injective (d.comp (curveDeriv (E := E) (w x) q))) ∧
      InjOn (fun p => H (w x p)) N ∧
      ∀ N' ∈ 𝓝 q, ∀ᶠ x' in 𝓝 x, ∃ p ∈ N', H (w x' p) = H (w x q) := by
  obtain ⟨Λ, hΛ⟩ := (curveDeriv (E := E) (w 0) q).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hi)
  let A : E →L[ℝ] EuclideanSpace ℝ (Fin 2) := Λ.toContinuousLinearMap
  let H (x : X) : EuclideanSpace ℝ (Fin 2) := A (extChartAt 𝓘(ℝ, E) (w 0 q) x)
  have hx₀ := mem_extChartAt_source (I := 𝓘(ℝ, E)) (w 0 q)
  have hH {x : X} (hx : x ∈ (extChartAt 𝓘(ℝ, E) (w 0 q)).source) :
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ H x :=
    A.contDiff.contMDiff.contMDiffAt.comp x
      (contMDiffAt_extChartAt' (by rwa [← extChartAt_source 𝓘(ℝ, E)]))
  have hw₀ := hw.self_of_nhds
  have hx {x : V} (hx : ∀ p, ContMDiffAt (𝓘(ℝ, V).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞
      (fun x : V × S => w x.1 x.2) (x, p)) (p : S) : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, E) (w x) p :=
    ((hx p).comp p (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  have hHw : ContMDiffAt (𝓘(ℝ, V).prod (𝓡∂ 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (fun r : V × S => H (w r.1 r.2)) (0, q) :=
    ContMDiffAt.comp (g := H) (0, q) (hH hx₀) (hw₀ q)
  have hd : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun p => H (w 0 p)) q
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) := by
    have h1 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) (w 0 q)) (w 0 q)
        (ContinuousLinearMap.id ℝ E) :=
      mfderiv_extChartAt_self (I := 𝓘(ℝ, E)) (x := w 0 q) ▸
        (mdifferentiableAt_extChartAt (mem_chart_source E (w 0 q))).hasMFDerivAt
    refine ((A.hasFDerivAt.hasMFDerivAt.comp (w 0 q) h1).comp q
      (hx hw₀ q).hasMFDerivAt).congr_mfderiv ?_
    exact ContinuousLinearMap.ext fun a => DFunLike.congr_fun hΛ a
  have hqs := mem_extChartAt_source (I := 𝓡∂ 2) q
  set c := extChartAt (𝓡∂ 2) q with hcq
  have hc : c q ∈ interior c.target := ModelWithCorners.isInteriorPoint_iff.1 hq
  have hcs : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ c.symm (c q) :=
    (contMDiffOn_extChartAt_symm q).contMDiffAt (mem_interior_iff_mem_nhds.1 hc)
  let G (r : V × EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := H (w r.1 (c.symm r.2))
  have hG : ContDiffAt ℝ ∞ G (0, c q) := by
    have h1 : ContMDiffAt 𝓘(ℝ, V × EuclideanSpace ℝ (Fin 2)) (𝓘(ℝ, V).prod (𝓡∂ 2)) ∞
        (fun r : V × EuclideanSpace ℝ (Fin 2) => (r.1, c.symm r.2)) (0, c q) :=
      contDiffAt_fst.contMDiffAt.prodMk
        (hcs.comp (0, c q) (contDiffAt_snd (E := V)).contMDiffAt)
    exact (ContMDiffAt.comp_of_eq hHw h1 (congrArg (Prod.mk 0) (c.left_inv hqs))).contDiffAt
  let L := fderiv ℝ G (0, c q)
  have hL (a : EuclideanSpace ℝ (Fin 2)) : L (0, a) = a := by
    have h1 : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) c q
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) :=
      mfderiv_extChartAt_self (I := 𝓡∂ 2) (x := q) ▸
        (mdifferentiableAt_extChartAt (mem_chart_source _ q)).hasMFDerivAt
    have h2 : HasFDerivAt (fun z => G (0, z)) (L.comp (.inr ℝ V _)) (c q) :=
      (hG.differentiableAt (by simp)).hasFDerivAt.comp (c q) (hasFDerivAt_prodMk_right 0 (c q))
    have h3 := (h2.hasMFDerivAt.comp q h1).congr_of_eventuallyEq (f₁ := fun p => H (w 0 p)) (by
      filter_upwards [(isOpen_extChartAt_source q).mem_nhds hqs] with p hp
      simp only [G, comp_apply, hcq, (extChartAt (𝓡∂ 2) q).left_inv hp])
    exact congrArg (fun l : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => l a)
      (hasMFDerivAt_unique h3 hd)
  have hΨ : HasFDerivAt (fun r : V × EuclideanSpace ℝ (Fin 2) => (r.1, G r))
      (((ContinuousLinearEquiv.refl ℝ V).skewProd (.refl ℝ (EuclideanSpace ℝ (Fin 2)))
        (L.comp (.inl ℝ V (EuclideanSpace ℝ (Fin 2)))) :
          (V × EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] V × EuclideanSpace ℝ (Fin 2)) :
          V × EuclideanSpace ℝ (Fin 2) →L[ℝ] V × EuclideanSpace ℝ (Fin 2)) (0, c q) := by
    refine (hasFDerivAt_fst.prodMk (hG.differentiableAt (by simp)).hasFDerivAt).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun r => Prod.ext rfl ?_
    have h1 := L.map_add (r.1, 0) (0, r.2)
    rw [hL, Prod.mk_add_mk, add_zero, zero_add] at h1
    exact h1.trans (add_comm _ _)
  have := FiniteDimensional.complete ℝ V
  let e := ContDiffAt.toOpenPartialHomeomorph _ (contDiffAt_fst.prodMk hG) hΨ (by simp)
  have he : (0, c q) ∈ e.source := ContDiffAt.mem_toOpenPartialHomeomorph_source _ hΨ (by simp)
  obtain ⟨U, hU, W, hW, hUW⟩ := mem_nhds_prod_iff.1 (e.open_source.mem_nhds he)
  refine ⟨H, c ⁻¹' W ∩ c.source, inter_mem ((continuousAt_extChartAt q).preimage_mem_nhds hW)
    ((isOpen_extChartAt_source q).mem_nhds hqs), ?_⟩
  have hcont : ContinuousAt (fun x => w x q) 0 :=
    ContinuousAt.comp (f := fun x : V => (x, q)) (hw₀ q).continuousAt (by fun_prop)
  filter_upwards [hw, eventually_mem_nhds_iff.2 hU, eventually_injective_curveDeriv (e := id)
    (p := fun _ : V => q) (K := 𝓘(ℝ, V)) (y := fun x p => H (w x p)) hHw
      ((congrArg (fun l : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => Injective l)
        hd.mfderiv).mpr injective_id) contMDiffAt_id contMDiffAt_const,
    hcont.preimage_mem_nhds (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (w 0 q))] with x h1 h2 h3 h4
  have hcW := mem_of_mem_nhds hW
  have hxU := mem_of_mem_nhds h2
  refine ⟨hH h4, ?_, fun p hp p' hp' h => ?_, fun N' hN' => ?_⟩
  · have h5 := mfderiv_comp q ((hH h4).mdifferentiableAt (by simp)) (hx h1 q)
    exact (congrArg (fun l : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) =>
      Injective l) h5).mp h3
  · refine c.injOn hp.2 hp'.2 (congrArg Prod.snd (e.injOn (hUW (mk_mem_prod hxU hp.1))
      (hUW (mk_mem_prod hxU hp'.1)) (Prod.ext rfl ?_)))
    change H (w x (c.symm (c p))) = H (w x (c.symm (c p')))
    rwa [c.left_inv hp.2, c.left_inv hp'.2]
  · have h5 : c.symm ⁻¹' N' ∈ 𝓝 (c q) :=
      hcs.continuousAt.preimage_mem_nhds ((c.left_inv hqs).symm ▸ hN')
    have h6 := e.image_mem_nhds (hUW (mk_mem_prod hxU hcW)) (prod_mem_nhds univ_mem h5)
    have h7 : e (x, c q) = (x, H (w x q)) := Prod.ext rfl (congrArg (fun p => H (w x p))
      (c.left_inv hqs))
    rw [h7] at h6
    filter_upwards [(Continuous.prodMk_left (H (w x q))).continuousAt.preimage_mem_nhds h6]
      with x' hx'
    obtain ⟨⟨x'', z⟩, ⟨-, hz⟩, h8⟩ := hx'
    obtain rfl : x'' = x' := congrArg Prod.fst h8
    exact ⟨c.symm z, hz, congrArg Prod.snd h8⟩

/-- **There are functions that mark immersed points.** -/
theorem exists_isMarking {r : ℝ} (hr : 0 < r)
    (hw : ContMDiffOn (𝓘(ℝ, V).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun x : V × S => w x.1 x.2)
      (ball 0 r ×ˢ univ)) {Q : Set S} (hQ : Q.Finite) (hQi : Q ⊆ (𝓡∂ 2).interior S)
    (hi : ∀ q ∈ Q, Injective (curveDeriv (E := E) (w 0) q)) :
    ∃ H, ∃ ρ > 0, ρ ≤ r ∧ IsMarking E Q ρ w H := by
  have h : ∀ᶠ x in 𝓝 (0 : V), ∀ p, ContMDiffAt (𝓘(ℝ, V).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞
      (fun x : V × S => w x.1 x.2) (x, p) := by
    filter_upwards [ball_mem_nhds 0 hr] with x hx p
    exact hw.contMDiffAt (prod_mem_nhds (isOpen_ball.mem_nhds hx) univ_mem)
  choose! H N hN hHN using fun q (hq : q ∈ Q) => exists_mark (hQi hq) (hi q hq) h
  obtain ⟨ρ, hρ, hb⟩ := eventually_nhds_iff_ball.1 ((eventually_all_finite hQ).2 hHN)
  have hb' : ∀ x ∈ ball (0 : V) (min r ρ), _ := fun x hx =>
    hb x (ball_subset_ball (min_le_right r ρ) hx)
  exact ⟨H, min r ρ, lt_min hr hρ, min_le_left r ρ, fun q hq x hx => (hb' x hx q hq).1,
    fun q hq x hx => (hb' x hx q hq).2.1,
    fun q hq => ⟨N q, hN q hq, fun x hx => (hb' x hx q hq).2.2.1⟩,
    fun q hq x hx => (hb' x hx q hq).2.2.2⟩

end BareCurves
