/-
Bands near cores, uniformly in parameters: embedded, and meeting the boundary only in their ends.
-/
import Canon.Bridge.Proofs.Skein.Marked.Curves
import Canon.Lemmas.Manifold.BoundaryLevelSet
import Canon.Lemmas.Skein.TangleStack
import Canon.Lemmas.Skein.Wall.ThinArc
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Bands near their cores, uniformly

Let finitely many maps of parameters and points of the rectangle send the two ends of the
rectangle to the boundary of `F × ℝ`.  On a compact set, let them be immersed and injective
where a level function is `≤ 0`, with interior values off the ends and transversal to the
boundary at the ends.  Then all this holds where the level function is small.  Injectivity and
immersion are the lemmas of `Canon.Lemmas.Skein.Wall.ThinArc`; near an end the height over the
boundary vanishes on the end and has a nonzero derivative along the rectangle, so by Rolle's
theorem it vanishes nowhere else.

## Main results

* `Skein.MarkedBridge.exists_pos_forall_isBand_near`.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- In any chart the coordinate across the boundary has no derivative along the boundary. -/
theorem mfderiv_extChartAt_apply_zero {x y : F}
    (hy : y ∈ (chartAt (EuclideanHalfSpace 2) x).source) (hb : (𝓡∂ 2).IsBoundaryPoint y)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v 0 = 0) :
    (show EuclideanSpace ℝ (Fin 2) from mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (extChartAt (𝓡∂ 2) x) y v) 0 = 0 := by
  set Y := extChartAt (𝓡∂ 2) y y
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (extChartAt (𝓡∂ 2) x) y
  have hd : HasFDerivWithinAt (fun z => extChartAt (𝓡∂ 2) x ((extChartAt (𝓡∂ 2) y).symm z)) D
      (range (𝓡∂ 2)) Y := by
    have := (mdifferentiableAt_extChartAt (I := 𝓡∂ 2) hy).hasMFDerivAt.2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      comp_def, id_eq] at this
    exact this
  have hY0 : Y 0 = 0 :=
    (Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero (mem_chart_source _ y)).1 hb
  have hline : ∀ t : ℝ, (Y + t • v) 0 = 0 := fun t => by simp [hY0, hv]
  have hran : ∀ t : ℝ, Y + t • v ∈ range (𝓡∂ 2) := fun t => by
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact (hline t).ge
  have hcurve : HasDerivWithinAt (fun t : ℝ => Y + t • v) v univ 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add Y).hasDerivWithinAt (s := univ)
    simp only [id_eq, one_smul] at h
    exact h
  have hcomp := (EuclideanSpace.proj (0 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt (0 : ℝ)
    (hd.comp_hasDerivWithinAt_of_eq (0 : ℝ) hcurve (fun t _ => hran t) (by simp))
  have htend : Tendsto (fun t : ℝ => Y + t • v) (𝓝 0) (𝓝[range (𝓡∂ 2)] Y) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hran⟩
    exact Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ),
      extChartAt (𝓡∂ 2) x ((extChartAt (𝓡∂ 2) y).symm (Y + t • v)) 0 = 0 := by
    have h1 := htend.eventually (extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 2) y)
    have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), (extChartAt (𝓡∂ 2) y).symm (Y + t • v) ∈
        (chartAt (EuclideanHalfSpace 2) x).source := by
      refine ((continuousAt_extChartAt_symm (I := 𝓡∂ 2) y).tendsto.comp
        (htend.mono_right nhdsWithin_le_nhds)).eventually
          ((chartAt (EuclideanHalfSpace 2) x).open_source.mem_nhds ?_)
      rw [extChartAt_to_inv]
      exact hy
    filter_upwards [h1, h2] with t ht hts
    have hsrc : (extChartAt (𝓡∂ 2) y).symm (Y + t • v) ∈
        (chartAt (EuclideanHalfSpace 2) y).source := by
      simpa [extChartAt_source] using (extChartAt (𝓡∂ 2) y).map_target ht
    refine (Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero hts).1
      ((Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero hsrc).2 ?_)
    rw [(extChartAt (𝓡∂ 2) y).right_inv ht]
    exact hline t
  rw [hasDerivWithinAt_univ] at hcomp
  exact hcomp.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Near a point of an end with transversal velocity the rectangle meets the boundary only in
the end, transversally. -/
theorem eventually_boundary_iff_of_transversal {Φ : P × (ℝ × ℝ) → F × ℝ}
    (hΦ : ContMDiffOn 𝓘(ℝ, P × (ℝ × ℝ)) thickeningModel ∞ Φ (univ ×ˢ bandRect))
    (hends : ∀ x ∈ univ ×ˢ bandRect, x.2.1 = 0 ∨ x.2.1 = 1 →
      Φ x ∈ thickeningModel.boundary (F × ℝ))
    {x₀ : P × (ℝ × ℝ)} (hx₀ : x₀.2 ∈ bandRect) (he : x₀.2.1 = 0 ∨ x₀.2.1 = 1)
    (ht : (bandVel (fun q => Φ (x₀.1, q)) x₀.2).1 0 ≠ 0) :
    ∀ᶠ x in 𝓝[univ ×ˢ bandRect] x₀,
      (Φ x ∈ thickeningModel.boundary (F × ℝ) ↔ x.2.1 = 0 ∨ x.2.1 = 1) ∧
      (x.2.1 = 0 ∨ x.2.1 = 1 → (bandVel (fun q => Φ (x.1, q)) x.2).1 0 ≠ 0) := by
  set D : Set (P × (ℝ × ℝ)) := univ ×ˢ bandRect with hD
  set c := (Φ x₀).1 with hc
  set f : P × (ℝ × ℝ) → ℝ := fun x => extChartAt (𝓡∂ 2) c (Φ x).1 0 with hf
  have hu : UniqueDiffOn ℝ D := uniqueDiffOn_univ.prod
    ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num)))
  have hx₀D : x₀ ∈ D := ⟨trivial, hx₀⟩
  have h1 := contMDiff_fst.comp_contMDiffOn hΦ
  -- a box in which the chart is defined
  obtain ⟨O, hO, hx₀O, hsrc⟩ : ∃ O, IsOpen O ∧ x₀ ∈ O ∧
      ∀ x ∈ O ∩ D, (Φ x).1 ∈ (chartAt (EuclideanHalfSpace 2) c).source := by
    obtain ⟨O, hO, hOx, hsub⟩ := mem_nhdsWithin.1 ((h1.continuousOn x₀ hx₀D)
      ((chartAt (EuclideanHalfSpace 2) c).open_source.mem_nhds (mem_chart_source _ c)))
    exact ⟨O, hO, hOx, fun x hx => hsub hx⟩
  have hOD : UniqueDiffOn ℝ (O ∩ D) := by
    rw [inter_comm]
    exact hu.inter hO
  have hfs : ContDiffOn ℝ ∞ f (O ∩ D) := by
    have h := (contMDiffOn_extChartAt (I := 𝓡∂ 2) (x := c)).comp (h1.mono inter_subset_right)
      hsrc
    exact (contDiff_piLp_apply 2).comp_contDiffOn h.contDiffOn
  set d : P × (ℝ × ℝ) → ℝ := fun x => fderivWithin ℝ f (O ∩ D) x (0, ((1 : ℝ), (0 : ℝ))) with hd
  have hdc : ContinuousOn d (O ∩ D) :=
    (hfs.continuousOn_fderivWithin hOD (by simp)).clm_apply continuousOn_const
  -- the derivative along a slice is the velocity in the chart
  have hslice : ∀ x ∈ O ∩ D, d x = (show EuclideanSpace ℝ (Fin 2) from
      mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (extChartAt (𝓡∂ 2) c) (Φ x).1
        (bandVel (fun q => Φ (x.1, q)) x.2).1) 0 := by
    intro x hx
    set S : Set (ℝ × ℝ) := (fun q : ℝ × ℝ => ((x.1, q) : P × (ℝ × ℝ))) ⁻¹' O ∩ bandRect
    have hS : S ∈ 𝓝[bandRect] x.2 :=
      inter_mem (mem_nhdsWithin_of_mem_nhds ((hO.preimage (by fun_prop)).mem_nhds hx.1))
        self_mem_nhdsWithin
    have hur : UniqueDiffWithinAt ℝ bandRect x.2 :=
      ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))) x.2 hx.2.2
    have hι : HasFDerivWithinAt (fun q : ℝ × ℝ => ((x.1, q) : P × (ℝ × ℝ)))
        (ContinuousLinearMap.inr ℝ P (ℝ × ℝ)) S x.2 :=
      ((hasFDerivAt_const x.1 x.2).prodMk (hasFDerivAt_id x.2)).hasFDerivWithinAt
    have hm : MapsTo (fun q : ℝ × ℝ => ((x.1, q) : P × (ℝ × ℝ))) S (O ∩ D) :=
      fun q hq => ⟨hq.1, trivial, hq.2⟩
    have ha : HasFDerivWithinAt (fun q : ℝ × ℝ => f (x.1, q))
        ((fderivWithin ℝ f (O ∩ D) x).comp (ContinuousLinearMap.inr ℝ P (ℝ × ℝ))) bandRect x.2 :=
      (HasFDerivWithinAt.comp (g := f) x.2 (hfs.differentiableOn (by simp) x hx).hasFDerivWithinAt
        hι hm).mono_of_mem_nhdsWithin hS
    have hgd : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) thickeningModel (fun q => Φ (x.1, q))
        bandRect x.2 :=
      ((KRel.contMDiffOn_slice_prod hΦ x.1) x.2 hx.2.2).mdifferentiableWithinAt (by simp)
    have hchart := ((mdifferentiableAt_extChartAt (I := 𝓡∂ 2)
      (hsrc x hx)).hasMFDerivAt).comp_hasMFDerivWithinAt x.2
        ((hasMFDerivAt_fst (Φ x)).comp_hasMFDerivWithinAt x.2 hgd.hasMFDerivWithinAt)
    have hb := (EuclideanSpace.proj (0 : Fin 2)).hasFDerivAt.comp_hasFDerivWithinAt x.2
      (hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 hchart)
    exact DFunLike.congr_fun (hur.eq ha hb) ((1 : ℝ), (0 : ℝ))
  have hd0 : d x₀ ≠ 0 := by
    rw [hslice x₀ ⟨hx₀O, hx₀D⟩]
    show (show EuclideanSpace ℝ (Fin 2) from mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (extChartAt (𝓡∂ 2) c) c (bandVel (fun q => Φ (x₀.1, q)) x₀.2).1) 0 ≠ 0
    rw [mfderiv_extChartAt_self]
    exact ht
  -- a ball in which the derivative does not vanish, and only one end is seen
  obtain ⟨W, hW, hx₀W, hWd⟩ := mem_nhdsWithin.1
    ((hdc x₀ ⟨hx₀O, hx₀D⟩).eventually (isOpen_ne.mem_nhds hd0))
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hW.inter hO) x₀ ⟨hx₀W, hx₀O⟩
  refine mem_nhdsWithin.2 ⟨Metric.ball x₀ (min r (1 / 2)), Metric.isOpen_ball,
    Metric.mem_ball_self (lt_min hr (by norm_num)), ?_⟩
  rintro x ⟨hxb, hxD⟩
  have hsub : ∀ {z}, z ∈ Metric.ball x₀ (min r (1 / 2)) → z ∈ D → z ∈ O ∩ D ∧ d z ≠ 0 := by
    intro z hz hzD
    obtain ⟨hzW, hzO⟩ := hball (Metric.ball_subset_ball (min_le_left _ _) hz)
    exact ⟨⟨hzO, hzD⟩, hWd ⟨hzW, hzO, hzD⟩⟩
  obtain ⟨hxO, hdx⟩ := hsub hxb hxD
  refine ⟨⟨fun hb => ?_, hends x hxD⟩, fun hxe h0 => ?_⟩
  · by_contra hne
    set e := x₀.2.1 with hedef
    -- the point of the end on the line through `x`
    have hmem : ∀ t ∈ uIcc e x.2.1, ((x.1, (t, x.2.2)) : P × (ℝ × ℝ)) ∈
        Metric.ball x₀ (min r (1 / 2)) ∧ ((x.1, (t, x.2.2)) : P × (ℝ × ℝ)) ∈ D := by
      intro t ht'
      have h := Metric.mem_ball.1 hxb
      simp only [Prod.dist_eq, max_lt_iff] at h
      have hte : dist t e ≤ dist x.2.1 e := by
        rw [Real.dist_eq, Real.dist_eq]
        exact abs_sub_left_of_mem_uIcc ht'
      refine ⟨?_, trivial, (convex_Icc 0 1).ordConnected.uIcc_subset
        (by rcases he with h | h <;> rw [h] <;> simp) hxD.2.1 ht', hxD.2.2⟩
      simp only [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨h.1, hte.trans_lt h.2.1, h.2.2⟩
    have hxe : x.2.1 ≠ e := fun h => hne (h ▸ he)
    have hfx : f (x.1, (x.2.1, x.2.2)) = 0 :=
      (Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero (hsrc x hxO)).1
        (TangleStack.mem_boundary_prod_real_iff.1 hb)
    obtain ⟨heb, heD⟩ := hmem e left_mem_uIcc
    have hfe : f (x.1, (e, x.2.2)) = 0 :=
      (Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero
        (hsrc _ (hsub heb heD).1)).1
        (TangleStack.mem_boundary_prod_real_iff.1 (hends _ heD he))
    set lo := min e x.2.1
    set hi := max e x.2.1
    have hlohi : lo < hi := min_lt_max.2 hxe.symm
    set L : ℝ → P × (ℝ × ℝ) := fun t => (x.1, (t, x.2.2))
    have hL : MapsTo L (Icc lo hi) (O ∩ D) := fun t ht' => (hsub (hmem t ht').1 (hmem t ht').2).1
    have hLd : ∀ t, HasDerivAt L ((0 : P), ((1 : ℝ), (0 : ℝ))) t := fun t =>
      HasDerivAt.prodMk (hasDerivAt_const t x.1)
        (HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t x.2.2))
    obtain ⟨t, ht', hzero⟩ := exists_hasDerivAt_eq_zero (f := f ∘ L) (f' := fun t => d (L t)) hlohi
      (hfs.continuousOn.comp (fun t _ => (hLd t).continuousAt.continuousWithinAt) hL)
      (by
        rcases le_total e x.2.1 with h | h <;>
          simp only [lo, hi, h, min_eq_left, min_eq_right, max_eq_left, max_eq_right, comp_apply,
            L, hfe, hfx])
      fun t ht' => ((hfs.differentiableOn (by simp) _
        (hL (Ioo_subset_Icc_self ht'))).hasFDerivWithinAt.comp_hasDerivWithinAt t (hLd
            t).hasDerivWithinAt hL).hasDerivAt
          (Icc_mem_nhds ht'.1 ht'.2)
    exact (hsub (hmem t (Ioo_subset_Icc_self ht')).1 (hmem t (Ioo_subset_Icc_self ht')).2).2 hzero
  · refine hdx ((hslice x hxO).trans ?_)
    exact mfderiv_extChartAt_apply_zero (hsrc x hxO)
      (TangleStack.mem_boundary_prod_real_iff.1 (hends x hxD hxe)) h0

/-- **Bands near their cores are embedded and meet the boundary only in their ends, uniformly.**
The cores are the points of `K` at level `≤ 0`. -/
theorem exists_pos_forall_isBand_near [T2Space F] [FiniteDimensional ℝ P] {m : ℕ}
    {Φ : Fin m → P × (ℝ × ℝ) → F × ℝ}
    (hΦ : ∀ j, ContMDiffOn 𝓘(ℝ, P × (ℝ × ℝ)) thickeningModel ∞ (Φ j) (univ ×ˢ bandRect))
    (hends : ∀ j, ∀ x ∈ univ ×ˢ bandRect, x.2.1 = 0 ∨ x.2.1 = 1 →
      Φ j x ∈ thickeningModel.boundary (F × ℝ))
    {K : Set (P × (ℝ × ℝ))} (hK : IsCompact K) (hKD : K ⊆ univ ×ˢ bandRect)
    {h : P × (ℝ × ℝ) → ℝ} (hh : Continuous h)
    (himm : ∀ j, ∀ x ∈ K, h x ≤ 0 → Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel (fun q => Φ j (x.1, q)) bandRect x.2))
    (hinj : ∀ i j, ∀ x ∈ K, ∀ y ∈ K, h x ≤ 0 → h y ≤ 0 → x.1 = y.1 → Φ i x = Φ j y →
      i = j ∧ x = y)
    (hint : ∀ j, ∀ x ∈ K, h x ≤ 0 → Φ j x ∈ thickeningModel.boundary (F × ℝ) →
      x.2.1 = 0 ∨ x.2.1 = 1)
    (htr : ∀ j, ∀ x ∈ K, h x ≤ 0 → x.2.1 = 0 ∨ x.2.1 = 1 →
      (bandVel (fun q => Φ j (x.1, q)) x.2).1 0 ≠ 0) :
    ∃ ε > 0, (∀ j, ∀ x ∈ K, h x ≤ ε →
        Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel (fun q => Φ j (x.1, q))
          bandRect x.2) ∧
        (Φ j x ∈ thickeningModel.boundary (F × ℝ) ↔ x.2.1 = 0 ∨ x.2.1 = 1) ∧
        (x.2.1 = 0 ∨ x.2.1 = 1 → (bandVel (fun q => Φ j (x.1, q)) x.2).1 0 ≠ 0)) ∧
      ∀ i j, ∀ x ∈ K, ∀ y ∈ K, h x ≤ ε → h y ≤ ε → x.1 = y.1 → Φ i x = Φ j y →
        i = j ∧ x = y := by
  have hu : UniqueDiffOn ℝ bandRect :=
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))
  obtain ⟨η, hη, hηinj⟩ := KRel.exists_pos_forall_eq_slice_prod hu
    ((convex_Icc 0 1).prod (convex_Icc (-1) 1)) hΦ hK hKD hh hinj himm
  -- each point at level `≤ 0` has a good neighbourhood
  have key : ∀ j, ∀ x₀ ∈ K, h x₀ ≤ 0 → ∀ᶠ x in 𝓝[univ ×ˢ bandRect] x₀,
      Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel (fun q => Φ j (x.1, q))
          bandRect x.2) ∧
      (Φ j x ∈ thickeningModel.boundary (F × ℝ) ↔ x.2.1 = 0 ∨ x.2.1 = 1) ∧
      (x.2.1 = 0 ∨ x.2.1 = 1 → (bandVel (fun q => Φ j (x.1, q)) x.2).1 0 ≠ 0) := by
    intro j x₀ hx₀ h₀
    refine (KRel.eventually_injective_mfderivWithin_slice_prod hu (hΦ j) (hKD hx₀)
      (himm j x₀ hx₀ h₀)).and ?_
    by_cases he : x₀.2.1 = 0 ∨ x₀.2.1 = 1
    · exact eventually_boundary_iff_of_transversal (hΦ j) (hends j) (hKD hx₀).2 he
        (htr j x₀ hx₀ h₀ he)
    · have hi : (𝓡∂ 2).IsInteriorPoint (Φ j x₀).1 :=
        ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint _).resolve_right fun hb =>
          he (hint j x₀ hx₀ h₀ (TangleStack.mem_boundary_prod_real_iff.2 hb))
      have h1 : ∀ᶠ x in 𝓝[univ ×ˢ bandRect] x₀, (𝓡∂ 2).IsInteriorPoint (Φ j x).1 :=
        ((contMDiff_fst.comp_contMDiffOn (hΦ j)).continuousOn x₀ (hKD hx₀))
          (((𝓡∂ 2).isOpen_interior (M := F) (n := ∞) (by simp)).mem_nhds hi)
      have h2 : ∀ᶠ x in 𝓝[univ ×ˢ bandRect] x₀, ¬(x.2.1 = 0 ∨ x.2.1 = 1) := by
        refine mem_nhdsWithin_of_mem_nhds ((IsOpen.mem_nhds ?_) he)
        exact ((isClosed_eq continuous_snd.fst continuous_const).union
          (isClosed_eq continuous_snd.fst continuous_const)).isOpen_compl
      filter_upwards [h1, h2] with x hx1 hx2
      refine ⟨iff_of_false (fun hb => ?_) hx2, fun h' => absurd h' hx2⟩
      exact ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).1
        (TangleStack.mem_boundary_prod_real_iff.1 hb) hx1
  choose! U hU hxU hUsub using fun j x₀ hx₀ h₀ => mem_nhdsWithin.1 (key j x₀ hx₀ h₀)
  set V : Fin m → Set (P × (ℝ × ℝ)) := fun j => ⋃ x₀ ∈ K ∩ {x | h x ≤ 0}, U j x₀ with hV
  have hVo : ∀ j, IsOpen (V j) := fun j => isOpen_biUnion fun x₀ hx₀ => hU j x₀ hx₀.1 hx₀.2
  have hpos : ∀ j, ∃ δ > 0, ∀ x ∈ K, h x ≤ δ → x ∈ V j := by
    intro j
    rcases (K \ V j).eq_empty_or_nonempty with hE | hE
    · exact ⟨1, one_pos, fun x hx _ => by_contra fun hxV => hE.subset ⟨hx, hxV⟩⟩
    · obtain ⟨z, hz, hzmin⟩ := (hK.diff (hVo j)).exists_isMinOn hE hh.continuousOn
      have hz0 : 0 < h z := lt_of_not_ge fun hz0 =>
        hz.2 (mem_biUnion (show z ∈ K ∩ {x | h x ≤ 0} from ⟨hz.1, hz0⟩) (hxU j z hz.1 hz0))
      exact ⟨h z / 2, half_pos hz0, fun x hx hxle => by_contra fun hxV =>
        absurd (isMinOn_iff.1 hzmin x ⟨hx, hxV⟩) (by linarith)⟩
  choose δ hδ hδV using hpos
  obtain ⟨ε, hε, hεle⟩ := NormalBand.exists_pos_forall_le δ hδ
  refine ⟨min ε η, lt_min hε hη, fun j x hx hxε => ?_, fun i j x hx y hy hxε hyε =>
    hηinj i j x hx y hy (hxε.trans (min_le_right _ _)) (hyε.trans (min_le_right _ _))⟩
  obtain ⟨x₀, hx₀, hxU'⟩ := mem_iUnion₂.1
    (hδV j x hx (hxε.trans ((min_le_left _ _).trans (hεle j))))
  exact hUsub j x₀ hx₀.1 hx₀.2 ⟨hxU', hKD hx⟩

end Skein.MarkedBridge
