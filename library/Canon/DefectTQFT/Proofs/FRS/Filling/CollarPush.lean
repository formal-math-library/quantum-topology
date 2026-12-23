/-
An inward push of a world sheet along the lines of a collar, fixed at given interior points.
-/
import Canon.Lemmas.DefectTQFT.FRS.Existence.Collar

/-!
# Pushing along a collar

The points of a collar are pushed along its lines, up to a given depth only.  At the boundary
this is an inward push whose lines are those of the collar; below that depth it is the identity.

## Main definitions

* `DefectTQFT.FRS.pushCutoff δ`: the factor of the push at a given depth.

## Main results

* `DefectTQFT.FRS.BoundaryCollar.exists_depth_avoid`: depths which avoid points of the interior.

* `DefectTQFT.FRS.BoundaryCollar.exists_linePush`: the push.
-/

open Set Function Filter Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace DefectTQFT.FRS

/-- The factor of the push at the depth `t`: `1` at the boundary, `0` from the depth `δ` on. -/
def pushCutoff (δ t : ℝ) : ℝ :=
  1 - Real.smoothTransition (t / δ)

theorem pushCutoff_nonneg (δ t : ℝ) : 0 ≤ pushCutoff δ t :=
  sub_nonneg.2 (Real.smoothTransition.le_one _)

theorem pushCutoff_le_one (δ t : ℝ) : pushCutoff δ t ≤ 1 :=
  sub_le_self _ (Real.smoothTransition.nonneg _)

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 2) X]

namespace BoundaryCollar

variable (c : BoundaryCollar X)

omit [T2Space X] in
/-- Small depths avoid a closed set of interior points. -/
theorem exists_depth_avoid {K : Set X} (hK : IsClosed K) (hKi : K ⊆ (𝓡∂ 2).interior X) :
    ∃ δ > (0 : ℝ), ∀ p, halfLineCoord p.1 ≤ δ → c.map p ∉ K := by
  obtain ⟨u, v, hu, -, hu0, hv, huv⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (halfLineMk 0 : EuclideanHalfSpace 1)))
    (isCompact_univ (X := c.base.carrier))
    (hK.isOpen_compl.preimage c.isLocalDiffeomorph.contMDiff.continuous) (by
      rintro ⟨t, m⟩ ⟨ht, -⟩ hm
      obtain rfl : t = halfLineMk 0 := ht
      exact disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary (hKi hm)
        (c.mem_boundary_iff.2 ⟨m, rfl⟩))
  obtain ⟨ε, hε, hεu⟩ := exists_halfLineCoord_lt_subset hu (hu0 rfl)
  exact ⟨ε / 2, half_pos hε, fun p hp => huv
    ⟨hεu _ (show halfLineCoord p.1 < ε by linarith), hv (mem_univ _)⟩⟩

/-- **The push along the lines of a collar** up to the depth `δ`, with positive rate at the
boundary for every equation of the boundary. -/
theorem exists_linePush {δ : ℝ} (hδ : 0 < δ) :
    ∃ Ψ : EuclideanHalfSpace 1 × X → X,
      ContMDiff ((𝓡∂ 1).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ Ψ ∧ (∀ x, Ψ (halfLineMk 0, x) = x) ∧
      IsClosed (c.map '' {q | halfLineCoord q.1 ≤ δ}) ∧
      (∀ s x, x ∉ c.map '' {q | halfLineCoord q.1 ≤ δ} → Ψ (s, x) = x) ∧
      (∀ s q, Ψ (s, c.map q) = c.map
        (halfLineMk (halfLineCoord q.1 + halfLineCoord s * pushCutoff δ (halfLineCoord q.1)),
          q.2)) ∧
      (∀ s m, Ψ (s, c.point 0 m) = c.point (halfLineCoord s) m) ∧
      ∀ h : X → ℝ, IsBoundaryDefining h → ∀ x ∈ (𝓡∂ 2).boundary X,
        0 < halfLineRate (I := 𝓡∂ 2) (h ∘ Ψ) (halfLineMk 0, x) := by
  classical
  set χ : ℝ → ℝ := pushCutoff δ with hχ
  have hχs : ContDiff ℝ ∞ χ :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.div_const δ))
  have hχ0 : χ 0 = 1 := by simp [hχ, pushCutoff, Real.smoothTransition.zero_of_nonpos]
  have hχnn : ∀ t, 0 ≤ χ t := fun t => sub_nonneg.2 (Real.smoothTransition.le_one _)
  have hχout : ∀ t, δ ≤ t → χ t = 0 := fun t ht => by
    simp [hχ, pushCutoff, Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 ht)]
  let g : EuclideanHalfSpace 1 → EuclideanHalfSpace 1 × c.base.carrier →
      EuclideanHalfSpace 1 × c.base.carrier := fun s q =>
    (halfLineMk (halfLineCoord q.1 + halfLineCoord s * χ (halfLineCoord q.1)), q.2)
  let Ψ : EuclideanHalfSpace 1 × X → X := fun w =>
    if h : ∃ q, c.map q = w.2 then c.map (g w.1 h.choose) else w.2
  have hΨmap : ∀ s q, Ψ (s, c.map q) = c.map (g s q) := fun s q => by
    have h : ∃ q', c.map q' = c.map q := ⟨q, rfl⟩
    show (if h : ∃ q', c.map q' = c.map q then c.map (g s h.choose) else c.map q) = _
    rw [dif_pos h, c.injective h.choose_spec]
  have hgout : ∀ s q, δ ≤ halfLineCoord q.1 → g s q = q := fun s q hq => by
    show (halfLineMk (_ + _ * χ _), q.2) = q
    rw [hχout _ hq, mul_zero, add_zero, halfLineMk_coord]
  have hΨout : ∀ s x, x ∉ c.map '' {q | halfLineCoord q.1 ≤ δ} → Ψ (s, x) = x := fun s x hx => by
    by_cases hr : ∃ q, c.map q = x
    · obtain ⟨q, rfl⟩ := hr
      rw [hΨmap, hgout s q (not_le.1 fun h => hx (mem_image_of_mem _ h)).le]
    · exact dif_neg hr
  have hcl : IsClosed (c.map '' {q | halfLineCoord q.1 ≤ δ}) :=
    isClosed_image_halfLineCoord_le c.isLocalDiffeomorph.contMDiff.continuous δ
  have hgs : ContMDiff (((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡 1)))) ((𝓡∂ 1).prod (𝓡 1)) ∞
      (fun w : EuclideanHalfSpace 1 × EuclideanHalfSpace 1 × c.base.carrier => g w.1 w.2) := by
    have ht := contMDiff_halfLineCoord.comp (contMDiff_fst.comp (contMDiff_snd (I := 𝓡∂ 1)
      (J := (𝓡∂ 1).prod (𝓡 1)) (M := EuclideanHalfSpace 1)
      (N := EuclideanHalfSpace 1 × c.base.carrier) (n := ∞)))
    refine (contMDiff_halfLineMk_comp (ht.add ((contMDiff_halfLineCoord.comp contMDiff_fst).mul
      (hχs.contMDiff.comp ht))) fun w => add_nonneg (halfLineCoord_nonneg _)
        (mul_nonneg (halfLineCoord_nonneg _) (hχnn _))).prodMk (contMDiff_snd.comp contMDiff_snd)
  have hΨs : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ Ψ := fun w => by
    by_cases hw : w.2 ∈ range c.map
    · obtain ⟨q, hq⟩ := hw
      have hl := c.isLocalDiffeomorph q
      have h1 : ContMDiffAt (𝓡∂ 2) ((𝓡∂ 1).prod (𝓡 1)) ∞ hl.localInverse w.2 :=
        hq ▸ hl.localInverse_contMDiffAt
      refine (((c.isLocalDiffeomorph.contMDiff.comp hgs).contMDiffAt).comp w
        (contMDiffAt_fst.prodMk (h1.comp w contMDiffAt_snd))).congr_of_eventuallyEq ?_
      filter_upwards [(hl.localInverse.open_source.preimage continuous_snd).mem_nhds
        (show w.2 ∈ hl.localInverse.source from hq ▸ hl.localInverse_mem_source)] with z hz
      show Ψ (z.1, z.2) = _
      conv_lhs => rw [← hl.localInverse_right_inv hz]
      exact hΨmap _ _
    · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [(hcl.isOpen_compl.preimage continuous_snd).mem_nhds
        fun h => hw (image_subset_range _ _ h)] with z hz
      exact hΨout z.1 z.2 hz
  refine ⟨Ψ, hΨs, fun x => ?_, hcl, hΨout, hΨmap, fun s m => ?_, fun h hh x hx => ?_⟩
  · by_cases hr : x ∈ range c.map
    · obtain ⟨q, rfl⟩ := hr
      rw [hΨmap]
      show c.map (halfLineMk (_ + halfLineCoord (halfLineMk 0) * _), q.2) = _
      rw [halfLineCoord_mk_of_nonneg le_rfl, zero_mul, add_zero, halfLineMk_coord]
    · exact hΨout _ _ fun h => hr (image_subset_range _ _ h)
  · rw [show c.point 0 m = c.map (halfLineMk 0, m) from rfl, hΨmap]
    show c.map (halfLineMk (_ + _ * χ (halfLineCoord (halfLineMk 0))), m) = _
    rw [halfLineCoord_mk_of_nonneg le_rfl, hχ0, zero_add, mul_one]
    rfl
  · obtain ⟨m, rfl⟩ := c.mem_boundary_iff.1 hx
    have hline : ∀ s : EuclideanHalfSpace 1, Ψ (s, c.point 0 m) = c.map (s, m) := fun s => by
      rw [show c.point 0 m = c.map (halfLineMk 0, m) from rfl, hΨmap]
      show c.map (halfLineMk (_ + _ * χ (halfLineCoord (halfLineMk 0))), m) = _
      rw [halfLineCoord_mk_of_nonneg le_rfl, hχ0, zero_add, mul_one, halfLineMk_coord]
    have hg : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞ (h ∘ c.map) :=
      hh.contMDiff.comp c.isLocalDiffeomorph.contMDiff
    set ρ : ℝ := halfLineRate (I := 𝓡 1) (h ∘ c.map) (halfLineMk 0, m) with hρ
    have h1 := hasDerivWithinAt_halfLine (hh.contMDiff.comp hΨs) (le_refl (0 : ℝ)) (c.point 0 m)
    have h2 := hasDerivWithinAt_halfLine hg (le_refl (0 : ℝ)) m
    have heq : ∀ t, (h ∘ Ψ) (halfLineMk t, c.point 0 m) = (h ∘ c.map) (halfLineMk t, m) :=
      fun t => congrArg h (hline _)
    have hΨρ : halfLineRate (I := 𝓡∂ 2) (h ∘ Ψ) (halfLineMk 0, c.point 0 m) = ρ :=
      (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ h1 (h2.congr (fun t _ => heq t) (heq 0))
    rw [hΨρ]
    have hbot : ∀ z, (h ∘ c.map) (halfLineMk 0, z) = 0 := fun z =>
      (hh.eq_zero_iff _).2 (c.mem_boundary_iff.2 ⟨z, rfl⟩)
    have hnn : 0 ≤ ρ := by
      refine ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1
        (h2.mono Ioi_subset_Ici_self)) (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) => ?_)
      rw [slope_def_field, sub_zero, hbot, sub_zero]
      exact div_nonneg (hh.nonneg _) ht.le
    refine hnn.lt_of_ne fun h0 => hh.mfderiv_ne_zero _ hx ?_
    let L : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
      mfderiv ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℝ) (h ∘ c.map) (halfLineMk 0, m)
    have hw : ∀ w : EuclideanSpace ℝ (Fin 1), L (0, w) = 0 := fun w => by
      refine (mfderiv_prod_eq_add_apply (p := (halfLineMk 0, m))
        (v := ((0, w) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))
        (hg.mdifferentiableAt (by simp))).trans ?_
      rw [show (fun z => (h ∘ c.map) (halfLineMk 0, z)) = fun _ => (0 : ℝ) from funext hbot,
        mfderiv_const]
      exact (congrArg (· + _) (map_zero _)).trans (zero_add _)
    have hu : L (EuclideanSpace.single 0 1, 0) = 0 := h0.symm
    have hL : ∀ v, L v = 0 := fun v => by
      obtain ⟨a, w⟩ := v
      rw [show (a, w) = a 0 • ((EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)),
          (0 : EuclideanSpace ℝ (Fin 1))) + (0, w) from Prod.ext (by
            ext j
            rw [Subsingleton.elim j 0]
            simp) (by simp), map_add, map_smul, hu, hw, smul_zero, add_zero]
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨u, rfl⟩ := ((c.isLocalDiffeomorph (halfLineMk 0, m)).mfderivToContinuousLinearEquiv
      (by simp)).surjective v
    exact ((congrArg (fun T => T u) (mfderiv_comp (halfLineMk 0, m)
      (hh.contMDiff.mdifferentiableAt (by simp))
      (c.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp)))).symm.trans (hL u))

end BoundaryCollar

end DefectTQFT.FRS

end
