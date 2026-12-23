import Canon.CyclicExpansion.Proofs.Existence.Regions
import Canon.CyclicExpansion.Proofs.Existence.StrandValue

/-!
# The decomposition of a lift by the colourings of its curves

Beside one fibre in each region a fibre is the sum of its idempotents, so the value of a lift is a
sum over colours of the regions. A curve between colours which do not differ by one kills the
term, and otherwise its windings give a phase: the value of the lift is the sum over the
colourings of the phases of the curves times the values of the coloured curve systems.

## Main results

* `Canon.CurveSystem.pointsValue_eq_prod`: windings are phases.
* `Canon.CurveSystem.apply_mk_eq_finsum`: the decomposition.
* `Canon.CurveSystem.sum_sectorValue_of_numCurves_eq_zero`: the empty system.
* `Canon.CurveSystem.exists_sectorForm`: the form that the pair values give on the product.
-/

noncomputable section

open Set Filter Function Topology Polynomial
open scoped Manifold ContDiff Real

namespace Canon.CurveSystem

open Skein.Torus (planeManifoldOrientation planeOrientation)

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  {C : CurveSystem X} {σ : X → ℤ}

variable [IsManifold (𝓡 2) ∞ X] {o : ManifoldOrientation (𝓡 2) X} {A : ℂˣ} {r : ℕ}
  {B : Fin C.numCurves → AnnulusBand o}
  (hB0 : ∀ i t, (B i).toFun (t, 0) = C.curve i t)
  (hBd : Pairwise (Disjoint on fun i => range (B i).toFun))

/-- The colour on the left of a curve. -/
def leftColour (B : Fin C.numCurves → AnnulusBand o) (σ : X → ℤ) (i : Fin C.numCurves) : ℤ :=
  σ ((B i).toFun (0, 1 / 4))

/-- The colour on the right of a curve. -/
def rightColour (B : Fin C.numCurves → AnnulusBand o) (σ : X → ℤ) (i : Fin C.numCurves) : ℤ :=
  σ ((B i).toFun (0, -(1 / 4)))

include hB0 hBd

theorem annulus_side_pos (i : Fin C.numCurves) {q : ℝ × ℝ} (hq : 0 < q.2) :
    (B i).toFun q ∈ connectedComponentIn C.supportᶜ ((B i).toFun (0, 1 / 4)) :=
  side_subset_region (fun j => ⟨(B j).isAnnularBand, hB0 j⟩) hBd i isConnected_Ioi
    self_notMem_Ioi (show (1 / 4 : ℝ) ∈ Ioi 0 by simp) ⟨q, ⟨trivial, hq⟩, rfl⟩

theorem annulus_side_neg (i : Fin C.numCurves) {q : ℝ × ℝ} (hq : q.2 < 0) :
    (B i).toFun q ∈ connectedComponentIn C.supportᶜ ((B i).toFun (0, -(1 / 4))) :=
  side_subset_region (fun j => ⟨(B j).isAnnularBand, hB0 j⟩) hBd i isConnected_Iio
    self_notMem_Iio (show (-(1 / 4) : ℝ) ∈ Iio 0 by simp) ⟨q, ⟨trivial, hq⟩, rfl⟩

theorem annulus_notMem_support (i : Fin C.numCurves) {q : ℝ × ℝ} (hq : q.2 ≠ 0) :
    (B i).toFun q ∉ C.support := fun h =>
  hq ((band_mem_support_iff (fun j => ⟨(B j).isAnnularBand, hB0 j⟩) hBd).1 h)

variable [T2Space X]

omit [T2Space X] in
/-- Near a point of a curve there are only the colours of its two sides. -/
theorem eventually_sideColour (hσ : ∀ x ∉ C.support, ∀ᶠ y in 𝓝 x, σ y = σ x)
    (i : Fin C.numCurves) (t : ℝ) :
    ∀ᶠ y in 𝓝[C.supportᶜ] (C.curve i t), σ y = leftColour B σ i ∨ σ y = rightColour B σ i := by
  have hnhds : range (B i).toFun ∈ 𝓝 (C.curve i t) :=
    (B i).isAnnularBand.isLocalDiffeomorph.isOpen_range.mem_nhds ⟨(t, 0), hB0 i t⟩
  filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with y hy hyC
  obtain ⟨q, rfl⟩ := hy
  rcases lt_trichotomy q.2 0 with h | h | h
  · exact .inr (eq_of_mem_connectedComponentIn hσ (annulus_side_neg hB0 hBd i h))
  · exact absurd ((band_mem_support_iff (fun j => ⟨(B j).isAnnularBand, hB0 j⟩) hBd).2 h) hyC
  · exact .inl (eq_of_mem_connectedComponentIn hσ (annulus_side_pos hB0 hBd i h))

omit [T2Space X] in
/-- Both sides of a curve come arbitrarily near each of its points. -/
theorem frequently_sideColour (hσ : ∀ x ∉ C.support, ∀ᶠ y in 𝓝 x, σ y = σ x)
    (i : Fin C.numCurves) (t : ℝ) :
    (∃ᶠ y in 𝓝[C.supportᶜ] (C.curve i t), σ y = leftColour B σ i) ∧
      ∃ᶠ y in 𝓝[C.supportᶜ] (C.curve i t), σ y = rightColour B σ i := by
  have htend : ∀ {S : Set ℝ}, (∀ u ∈ S, u ≠ 0) →
      Tendsto (fun u => (B i).toFun (t, u)) (𝓝[S] 0) (𝓝[C.supportᶜ] (C.curve i t)) := by
    intro S hS
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun u hu =>
      annulus_notMem_support hB0 hBd i (hS u hu)⟩
    rw [← hB0 i t]
    exact ((B i).smooth.continuous.comp (Continuous.prodMk_right t)).continuousWithinAt
  exact ⟨(htend (S := Ioi 0) fun u hu => ne_of_gt hu).frequently
      ((eventually_nhdsWithin_of_forall (s := Ioi (0 : ℝ)) fun u hu =>
        eq_of_mem_connectedComponentIn hσ
          (annulus_side_pos hB0 hBd i (q := (t, u)) hu)).frequently),
    (htend (S := Iio 0) fun u hu => ne_of_lt hu).frequently
      ((eventually_nhdsWithin_of_forall (s := Iio (0 : ℝ)) fun u hu =>
        eq_of_mem_connectedComponentIn hσ
          (annulus_side_neg hB0 hBd i (q := (t, u)) hu)).frequently)⟩

omit [T2Space X] in
/-- A locally constant function is a colouring if and only if it jumps by one at each curve. -/
theorem isColouring_iff (hσ : ∀ x ∉ C.support, ∀ᶠ y in 𝓝 x, σ y = σ x) :
    C.IsColouring σ ↔ ∀ i, leftColour B σ i - rightColour B σ i = 1 ∨
      leftColour B σ i - rightColour B σ i = -1 := by
  refine ⟨fun h i => ?_, fun h => ⟨hσ, fun x hx => ?_⟩⟩
  · obtain ⟨a, -, ha₀, ha₁⟩ := h.exists_step (C.curve i 0) (mem_iUnion.2 ⟨i, 0, rfl⟩)
    obtain ⟨y, hya, hy⟩ := (ha₀.and_eventually (eventually_sideColour hB0 hBd hσ i 0)).exists
    obtain ⟨z, hza, hz⟩ := (ha₁.and_eventually (eventually_sideColour hB0 hBd hσ i 0)).exists
    obtain ⟨u, hu, hu'⟩ := ((frequently_sideColour hB0 hBd hσ i 0).1.and_eventually
      (eventually_sideColour hB0 hBd hσ i 0)).exists
    rcases hy with hy | hy <;> rcases hz with hz | hz <;> omega
  · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨hl, hr⟩ := frequently_sideColour hB0 hBd hσ i t
    have he := eventually_sideColour hB0 hBd hσ i t
    rcases h i with h | h
    · exact ⟨rightColour B σ i, he.mono fun y hy => by omega, hr,
        hl.mono fun y hy => by omega⟩
    · exact ⟨leftColour B σ i, he.mono fun y hy => by omega, hl,
        hr.mono fun y hy => by omega⟩

variable {Ψ : SkeinModule (o.prod TQFT.circleOrientation) ℂ A →ₗ[ℂ] ℂ}

/-- At one curve the windings are a phase between neighbouring colours and vanish otherwise. -/
theorem pointsValue_step (hA : IsPrimitiveRoot (A : ℂ) (4 * r)) (hr : 2 ≤ r)
    (hΨ : SkeinModule.KillsTop r Ψ) (hσ : ∀ x ∉ C.support, ∀ᶠ y in 𝓝 x, σ y = σ x)
    (hσr : ∀ x ∉ C.support, σ x ∈ Ioo 0 (r : ℤ)) {S : Finset X} (hS : ↑S ⊆ C.supportᶜ)
    (hSm : ∀ x ∉ C.support, ∃ j ∈ S, j ∈ connectedComponentIn C.supportᶜ x)
    (b : Fin C.numCurves → ℤ) (i : Fin C.numCurves) :
    pointsValue Ψ C b S (fun x => colourIdempotent A r (σ x)) =
      if leftColour B σ i - rightColour B σ i = 1 ∨ leftColour B σ i - rightColour B σ i = -1 then
        windingPhase A (b i) (leftColour B σ i) (rightColour B σ i) *
          pointsValue Ψ C (update b i 0) S (fun x => colourIdempotent A r (σ x))
      else 0 := by
  classical
  set p := (B i).toFun (0, -(1 / 4))
  set q := (B i).toFun (0, 1 / 4)
  set c : X → ℂ[X] := fun x => colourIdempotent A r (σ x)
  set S₀ := S.filter (· ∉ (B i).core)
  have hp : p ∉ C.support := annulus_notMem_support hB0 hBd i (by norm_num)
  have hq : q ∉ C.support := annulus_notMem_support hB0 hBd i (by norm_num)
  have hT : ↑(insert p (insert q S₀)) ⊆ C.supportᶜ := by
    simp only [Finset.coe_insert, insert_subset_iff]
    exact ⟨hp, hq, (Finset.coe_subset.2 (Finset.filter_subset _ _)).trans hS⟩
  have hTm : ∀ x ∉ C.support, ∃ j ∈ insert p (insert q S₀),
      j ∈ connectedComponentIn C.supportᶜ x := fun x hx => by
    obtain ⟨j, hj, hjx⟩ := hSm x hx
    by_cases hc : j ∈ (B i).core
    · obtain ⟨v, -, rfl⟩ := hc
      rcases lt_trichotomy v.2 0 with h | h | h
      · refine ⟨p, Finset.mem_insert_self _ _, ?_⟩
        rw [connectedComponentIn_eq hjx,
          ← connectedComponentIn_eq (annulus_side_neg hB0 hBd i h)]
        exact mem_connectedComponentIn hp
      · exact absurd ((band_mem_support_iff (fun j => ⟨(B j).isAnnularBand, hB0 j⟩) hBd).2 h)
          (connectedComponentIn_subset _ _ hjx)
      · refine ⟨q, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ?_⟩
        rw [connectedComponentIn_eq hjx,
          ← connectedComponentIn_eq (annulus_side_pos hB0 hBd i h)]
        exact mem_connectedComponentIn hq
    · exact ⟨j, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_filter.2 ⟨hj, hc⟩)), hjx⟩
  have hBj : ∀ j, j ≠ i → Disjoint (B i).core (C.curve j).range := fun j hj =>
    Set.disjoint_left.2 fun x hx hx' => by
      obtain ⟨v, -, rfl⟩ := hx
      obtain ⟨t, ht⟩ := hx'
      exact Set.disjoint_left.1 (hBd hj.symm) ⟨v, rfl⟩ ⟨(t, 0), (hB0 j t).trans ht⟩
  obtain ⟨K, hK, R, hbox⟩ := exists_boxValue_strandStack_eq (Ψ := Ψ) (B i) (hB0 i) hBj
    (S := S₀) (Set.disjoint_left.2 fun x hx hx' => (Finset.mem_filter.1 hx').2 hx) b c
  have hswap : ∀ b', pointsValue Ψ C b' S c = pointsValue Ψ C b' (insert p (insert q S₀)) c :=
    fun b' => pointsValue_idempotent_eq o hA (by omega) hΨ hσ hS hT hSm hTm
  rw [hswap b, hswap (update b i 0),
    show pointsValue Ψ C b (insert p (insert q S₀)) c = _ from
      (congrArg (fun b' => pointsValue Ψ C b' (insert p (insert q S₀)) c)
        (update_eq_self i b).symm).trans (hbox (b i)), hbox 0]
  split_ifs with h
  · exact strand_eq_phase (B i) hK R hA (by omega) hΨ hr h (b i)
  · exact strand_eq_zero (B i) hK R hA (by omega) hΨ (hσr q hq) (hσr p hp)
      (fun h' => h (.inl h')) (fun h' => h (.inr h')) (b i)

open Classical in
/-- The windings of a coloured lift are phases between neighbouring colours. -/
theorem pointsValue_eq_prod (hA : IsPrimitiveRoot (A : ℂ) (4 * r)) (hr : 2 ≤ r)
    (hΨ : SkeinModule.KillsTop r Ψ) (hσ : ∀ x ∉ C.support, ∀ᶠ y in 𝓝 x, σ y = σ x)
    (hσr : ∀ x ∉ C.support, σ x ∈ Ioo 0 (r : ℤ)) {S : Finset X} (hS : ↑S ⊆ C.supportᶜ)
    (hSm : ∀ x ∉ C.support, ∃ j ∈ S, j ∈ connectedComponentIn C.supportᶜ x)
    (b : Fin C.numCurves → ℤ) :
    pointsValue Ψ C b S (fun x => colourIdempotent A r (σ x)) =
      if ∀ i, leftColour B σ i - rightColour B σ i = 1 ∨
          leftColour B σ i - rightColour B σ i = -1 then
        (∏ i, windingPhase A (b i) (leftColour B σ i) (rightColour B σ i)) *
          sectorValue r Ψ C σ
      else 0 := by
  split_ifs with h
  · rw [sectorValue_eq_pointsValue o hA (by omega) hΨ hσ hσr hS hSm]
    set c : X → ℂ[X] := fun x => colourIdempotent A r (σ x)
    suffices key : ∀ T : Finset (Fin C.numCurves), pointsValue Ψ C b S c =
        (∏ i ∈ T, windingPhase A (b i) (leftColour B σ i) (rightColour B σ i)) *
          pointsValue Ψ C (T.piecewise 0 b) S c by
      rw [key Finset.univ, Finset.piecewise_univ]
    intro T
    induction T using Finset.induction_on with
    | empty => rw [Finset.prod_empty, one_mul, Finset.piecewise_empty]
    | insert i T hi ih =>
      have hstep := pointsValue_step (Ψ := Ψ) hB0 hBd hA hr hΨ hσ hσr hS hSm (T.piecewise 0 b) i
      rw [if_pos (h i), T.piecewise_eq_of_notMem _ _ hi] at hstep
      rw [ih, hstep, Finset.prod_insert hi, Finset.piecewise_insert]
      simp only [Pi.zero_apply]
      ring
  · obtain ⟨i, hi⟩ := not_forall.1 h
    rw [pointsValue_step (Ψ := Ψ) hB0 hBd hA hr hΨ hσ hσr hS hSm b i, if_neg hi]

omit [T2Space X] in
/-- The colours beside a curve are those on the two sides of any oriented band about it. -/
theorem IsSideColours.eq_colours (hσ : ∀ x ∉ C.support, ∀ᶠ y in 𝓝 x, σ y = σ x)
    {i : Fin C.numCurves} {l s : ℤ} (h : C.IsSideColours o σ i l s) :
    l = leftColour B σ i ∧ s = rightColour B σ i := by
  obtain ⟨e, hes, heo, hecur, hcol⟩ := h
  have hloc := (B i).isAnnularBand.isLocalDiffeomorph (0, 0)
  set g := hloc.localInverse
  have h00 : e !₂[0, 0] = (B i).toFun (0, 0) := (hecur 0).trans (hB0 i 0).symm
  have hzero : (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) = 0 := by ext j; fin_cases j <;> simp
  rw [hzero] at h00
  set G : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := g ∘ e
  have hGd : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ G 0 :=
    (h00 ▸ hloc.localInverse_contMDiffAt :
      ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ g (e 0)).comp 0 hes.contMDiffAt
  have hsrc : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), (B i).toFun (G v) = e v := by
    have hmem : g.source ∈ 𝓝 (e 0) :=
      hloc.localInverse_open_source.mem_nhds (h00 ▸ hloc.localInverse_mem_source)
    filter_upwards [hes.continuous.continuousAt.preimage_mem_nhds hmem] with v hv
    exact hloc.localInverse_right_inv hv
  have hG0 : G 0 = (0, 0) := by
    change g (e 0) = _
    rw [h00]
    exact hloc.localInverse_left_inv hloc.localInverse_mem_target
  have hGt : ∀ᶠ t in 𝓝 (0 : ℝ), G !₂[t, 0] = (t, 0) := by
    have hmem : g.target ∈ 𝓝 ((0, 0) : ℝ × ℝ) :=
      g.open_target.mem_nhds hloc.localInverse_mem_target
    filter_upwards [(Continuous.prodMk_left (0 : ℝ)).continuousAt.preimage_mem_nhds hmem]
      with t ht
    change g (e _) = _
    rw [hecur, ← hB0]
    exact hloc.localInverse_left_inv ht
  -- the derivative sends the two directions to `(1, 0)` and to `(a, c)` with `c > 0`
  set L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ := fderiv ℝ G 0
  have hGf : HasFDerivAt G L 0 := ((contMDiffAt_iff_contDiffAt.1 hGd).differentiableAt
    (by simp)).hasFDerivAt
  have hline : ∀ j : Fin 2, HasDerivAt (fun u : ℝ => G (u • EuclideanSpace.single j (1 : ℝ)))
      (L (EuclideanSpace.single j (1 : ℝ))) 0 := fun j => by
    have h1 : HasDerivAt (fun u : ℝ => u • EuclideanSpace.single j (1 : ℝ))
        (EuclideanSpace.single j (1 : ℝ)) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))
    exact (show HasFDerivAt G L ((0 : ℝ) • EuclideanSpace.single j (1 : ℝ)) by
      rw [zero_smul]; exact hGf).comp_hasDerivAt 0 h1
  have he0 : ∀ u : ℝ, u • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = !₂[u, 0] := fun u => by
    ext j; fin_cases j <;> simp
  have he1 : ∀ u : ℝ, u • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) = !₂[0, u] := fun u => by
    ext j; fin_cases j <;> simp
  have hL0 : L (EuclideanSpace.single 0 1) = (1, 0) := by
    refine (hline 0).unique ?_
    refine HasDerivAt.congr_of_eventuallyEq ((hasDerivAt_id (0 : ℝ)).prodMk
      (hasDerivAt_const (0 : ℝ) (0 : ℝ))) (hGt.mono fun u hu => ?_)
    change G _ = (u, (0 : ℝ))
    rw [he0]
    exact hu
  have hpres : PreservesOrientation L.toLinearMap (euclideanOrientation 2) planeOrientation := by
    have hcomp : HasMFDerivAt (𝓡 2) (𝓡 2) ((B i).toFun ∘ G) 0
        ((mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (B i).toFun (G 0)).comp L) :=
      ((B i).smooth.mdifferentiableAt (by simp)).hasMFDerivAt.comp 0 hGf.hasMFDerivAt
    have h2 := (hcomp.congr_of_eventuallyEq (hsrc.mono fun v hv => hv.symm)).mfderiv
    refine PreservesOrientation.of_comp_left ((B i).positive (G 0)) ?_
    have h3 := heo 0
    have hpt : (B i).toFun (G 0) = e 0 := hsrc.self_of_nhds
    change PreservesOrientation (mfderiv (𝓡 2) (𝓡 2) e 0).toLinearMap _ _ at h3
    rw [h2] at h3
    exact hpt ▸ h3
  have hpos : 0 < (L (EuclideanSpace.single 1 1)).2 := by
    have hbE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
    have hbF : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
    let bE := ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis).reindex (finCongr hbE.symm)
    let bF := (Module.Basis.finTwoProd ℝ).reindex (finCongr hbF.symm)
    have hiff := (preservesOrientation_rayOfNeZero_iff (A := L.toLinearMap) bE.det_ne_zero
      bF.det_ne_zero (hbF.trans hbE.symm) bE).1 hpres
    rw [bE.det_self, one_mul, Module.Basis.det_reindex, Module.Basis.det_apply,
      Matrix.det_fin_two] at hiff
    simpa [Module.Basis.toMatrix_apply, frameMap, bE, hL0] using hiff
  have hφ : HasDerivAt (fun u : ℝ => (G (u • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).2)
      (L (EuclideanSpace.single 1 1)).2 0 :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 (hline 1)
  have hsmall : ∀ᶠ u : ℝ in 𝓝[≠] 0,
      0 < u⁻¹ * (G (u • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).2 ∧
        (B i).toFun (G (u • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) =
          e (u • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) ∧ u ∈ Ioo (-1 : ℝ) 1 := by
    have hevB : ∀ᶠ u : ℝ in 𝓝 0,
        (B i).toFun (G (u • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) =
          e (u • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) :=
      ((continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul _ _)).eventually hsrc
    filter_upwards [(hasDerivAt_iff_tendsto_slope.1 hφ).eventually (eventually_gt_nhds hpos),
      nhdsWithin_le_nhds hevB,
      nhdsWithin_le_nhds (Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (zero_lt_one' ℝ))]
      with u h1 h2 h3
    exact ⟨by simpa [slope_def_field, hG0, div_eq_inv_mul] using h1, h2, h3⟩
  constructor
  · obtain ⟨u, ⟨hu, hBe, hu1⟩, hu0⟩ := ((hsmall.filter_mono
      (nhdsWithin_mono _ (fun u hu => ne_of_gt hu : Ioi (0 : ℝ) ⊆ {0}ᶜ))).and
        (self_mem_nhdsWithin : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < u)).exists
    rw [← (hcol !₂[0, u] ⟨by simpa using hu0, by simpa using hu1.2⟩).1, ← he1, ← hBe]
    exact eq_of_mem_connectedComponentIn hσ (annulus_side_pos hB0 hBd i
      ((mul_pos_iff_of_pos_left (inv_pos.2 hu0)).1 hu))
  · obtain ⟨u, ⟨hu, hBe, hu1⟩, hu0⟩ := ((hsmall.filter_mono
      (nhdsWithin_mono _ (fun u hu => ne_of_lt hu : Iio (0 : ℝ) ⊆ {0}ᶜ))).and
        (self_mem_nhdsWithin : ∀ᶠ u in 𝓝[<] (0 : ℝ), u < 0)).exists
    have := (hcol !₂[0, -u] ⟨by simpa using hu0, by simpa using neg_lt.1 hu1.1⟩).2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_neg] at this
    rw [← this, ← he1, ← hBe]
    refine eq_of_mem_connectedComponentIn hσ (annulus_side_neg hB0 hBd i ?_)
    by_contra hn
    exact hu.not_ge (mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.2 hu0.le) (not_lt.1 hn))

omit hB0 hBd

/-- The idempotents of the colours add up to one where the top colour is killed. -/
theorem chebyshevS_dvd_one_sub_sum (hA : IsPrimitiveRoot (A : ℂ) (4 * r)) (hr : 1 ≤ r) :
    Chebyshev.S ℂ ((r : ℤ) - 1) ∣
      1 - ∑ s ∈ Finset.Icc (1 : ℤ) (r - 1), colourIdempotent A r s :=
  chebyshevS_dvd_of_eval_colourEigen hA hr fun t ht => by
    rw [eval_sub, eval_one, eval_finsetSum, Finset.sum_congr rfl
      (fun s _ => eval_colourIdempotent hA s ht), Finset.sum_ite_eq, if_pos ht, sub_self]

/-- Without windings and fibres a lift is the sum over all colours of the fibres of any points. -/
theorem apply_mk_windLift_eq_sum (hA : IsPrimitiveRoot (A : ℂ) (4 * r)) (hr : 1 ≤ r)
    (hΨ : SkeinModule.KillsTop r Ψ) (b : Fin C.numCurves → ℤ) {S : Finset X}
    (hS : ↑S ⊆ C.supportᶜ) :
    Ψ (SkeinModule.mk _ ℂ A (C.windLift b)) =
      pointsValue Ψ C b S (fun _ => ∑ s ∈ Finset.Icc (1 : ℤ) (r - 1), colourIdempotent A r s) := by
  classical
  rw [← pointsValue_dvd_congr hΨ (c := fun _ => 1)
    fun _ _ => chebyshevS_dvd_one_sub_sum hA hr, ← pointsValue_empty fun _ => 1]
  induction S using Finset.induction_on with
  | empty => rfl
  | insert p S hp ih =>
    rw [Finset.coe_insert, insert_subset_iff] at hS
    rw [pointsValue_insert_one o hS.1 hp rfl]
    exact ih hS.2

variable [ConnectedSpace X]

/-- The value of a lift is the sum over the colourings of the phases of its curves times the
values of the coloured curve systems. -/
theorem apply_mk_eq_finsum (hA : IsPrimitiveRoot (A : ℂ) (4 * r)) (hr : 2 ≤ r)
    (hΨ : SkeinModule.KillsTop r Ψ) {b : Fin C.numCurves → ℤ}
    {L : FramedLink ((𝓡 2).prod (𝓡 1)) (X × Circle)} (hL : C.IsLift b L)
    (l rt : (X → ℤ) → Fin C.numCurves → ℤ)
    (hside : ∀ σ ∈ C.colourings r, ∀ i, C.IsSideColours o σ i (l σ i) (rt σ i)) :
    Ψ (SkeinModule.mk (o.prod TQFT.circleOrientation) ℂ A L) =
      ∑ᶠ σ ∈ C.colourings r,
        (∏ i, windingPhase A (b i) (l σ i) (rt σ i)) * sectorValue r Ψ C σ := by
  classical
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) X
  obtain ⟨B, hB0, hBd⟩ := C.exists_annuli o
  choose! rep hrep using fun V (hV : V ∈ C.regions) => (isConnected_region hV).1.nonempty
  set S := (C.finite_regions o).toFinset.image rep
  have hS : ↑S ⊆ C.supportᶜ := fun x hx => by
    obtain ⟨V, hV, rfl⟩ := Finset.mem_image.1 hx
    have hV' := (C.finite_regions o).mem_toFinset.1 hV
    exact (isConnected_region hV').2 (hrep V hV')
  have hcomp : ∀ x ∉ C.support, rep (connectedComponentIn C.supportᶜ x) ∈ S := fun x hx =>
    Finset.mem_image_of_mem _
      ((C.finite_regions o).mem_toFinset.2 (connectedComponentIn_mem_regions hx))
  have hSm : ∀ x ∉ C.support, ∃ j ∈ S, j ∈ connectedComponentIn C.supportᶜ x := fun x hx =>
    ⟨_, hcomp x hx, hrep _ (connectedComponentIn_mem_regions hx)⟩
  have hfix : ∀ j ∈ S, rep (connectedComponentIn C.supportᶜ j) = j := fun j hj => by
    obtain ⟨V, hV, rfl⟩ := Finset.mem_image.1 hj
    have hV' := (C.finite_regions o).mem_toFinset.1 hV
    rw [← eq_connectedComponentIn hV' (hrep V hV')]
  -- the function with given colours at the points
  let ext' : ((j : X) → j ∈ S → ℤ) → X → ℤ := fun κ x =>
    if x ∈ C.support then 0
    else if h : rep (connectedComponentIn C.supportᶜ x) ∈ S then κ _ h else 0
  have hextS : ∀ κ j (hj : j ∈ S), ext' κ j = κ j hj := fun κ j hj => by
    simp only [ext', if_neg (hS hj : j ∉ C.support), dif_pos (hcomp j (hS hj))]
    congr 1
    exact hfix j hj
  have hloc : ∀ κ, ∀ x ∉ C.support, ∀ᶠ y in 𝓝 x, ext' κ y = ext' κ x := fun κ x hx => by
    filter_upwards [C.isOpen_compl_support.connectedComponentIn.mem_nhds
      (mem_connectedComponentIn hx)] with y hy
    have hyC : y ∉ C.support := connectedComponentIn_subset _ _ hy
    simp only [ext', if_neg hx, if_neg hyC, connectedComponentIn_eq hy]
  set T := S.pi fun _ => Finset.Icc (1 : ℤ) (r - 1)
  have hrange : ∀ κ ∈ T, ∀ x ∉ C.support, ext' κ x ∈ Ioo 0 (r : ℤ) := fun κ hκ x hx => by
    simp only [ext', if_neg hx, dif_pos (hcomp x hx)]
    have := Finset.mem_Icc.1 (Finset.mem_pi.1 hκ _ (hcomp x hx))
    exact ⟨by omega, by omega⟩
  set good : ((j : X) → j ∈ S → ℤ) → Prop := fun κ => ∀ i,
    leftColour B (ext' κ) i - rightColour B (ext' κ) i = 1 ∨
      leftColour B (ext' κ) i - rightColour B (ext' κ) i = -1
  have hset : (((T.filter good).image ext' : Finset (X → ℤ)) : Set (X → ℤ)) = C.colourings r := by
    ext σ
    simp only [Finset.coe_image, Finset.coe_filter, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨κ, ⟨hκ, hgood⟩, rfl⟩
      exact ⟨(isColouring_iff hB0 hBd (hloc κ)).2 hgood, fun x hx => if_pos hx, hrange κ hκ⟩
    · rintro ⟨hσ, hσ0, hσr⟩
      have he : ext' (fun j _ => σ j) = σ := funext fun x => by
        by_cases hx : x ∈ C.support
        · simp only [ext', if_pos hx, hσ0 x hx]
        · simp only [ext', if_neg hx, dif_pos (hcomp x hx)]
          exact eq_of_mem_connectedComponentIn hσ.eventually_eq
            (hrep _ (connectedComponentIn_mem_regions hx))
      refine ⟨fun j _ => σ j, ⟨Finset.mem_pi.2 fun j hj => Finset.mem_Icc.2 ?_, ?_⟩, he⟩
      · obtain ⟨h1, h2⟩ := hσr j (hS hj)
        exact ⟨by omega, by omega⟩
      · change ∀ i, _
        rw [he]
        exact (isColouring_iff hB0 hBd hσ.eventually_eq).1 hσ
  have hinj : InjOn ext' ↑(T.filter good) := fun κ _ κ' _ h =>
    funext fun j => funext fun hj => by rw [← hextS κ j hj, h, hextS κ' j hj]
  rw [hL.mk_eq, apply_mk_windLift_eq_sum hA (by omega) hΨ b hS,
    pointsValue_sum (fun _ => Finset.Icc (1 : ℤ) (r - 1)) (fun _ s => colourIdempotent A r s) S hS,
    ← hset, finsum_mem_coe_finset, Finset.sum_image hinj, Finset.sum_filter]
  refine Finset.sum_congr rfl fun κ hκ => ?_
  rw [pointsValue_congr (c' := fun x => colourIdempotent A r (ext' κ x)) fun j hj => by
      change _ = colourIdempotent A r (ext' κ j)
      rw [dif_pos (Finset.mem_coe.1 hj), hextS],
    pointsValue_eq_prod hB0 hBd hA hr hΨ (hloc κ) (hrange κ hκ) hS hSm b]
  split_ifs with h
  · have hmem : ext' κ ∈ C.colourings r :=
      ⟨(isColouring_iff hB0 hBd (hloc κ)).2 h, fun x hx => if_pos hx, hrange κ hκ⟩
    refine congrArg (· * _) (Finset.prod_congr rfl fun i _ => ?_)
    obtain ⟨h1, h2⟩ := IsSideColours.eq_colours hB0 hBd (hloc κ) (hside _ hmem i)
    rw [h1, h2]
  · rfl

/-- Without curves the values of the colours add up to that of the empty link. -/
theorem sum_sectorValue_of_numCurves_eq_zero (hA : IsPrimitiveRoot (A : ℂ) (4 * r)) (hr : 1 ≤ r)
    (hΨ : SkeinModule.KillsTop r Ψ) (hC : C.numCurves = 0) :
    ∑ s ∈ Finset.Icc (1 : ℤ) (r - 1), sectorValue r Ψ C (fun _ => s) =
      Ψ (SkeinModule.mk (o.prod TQFT.circleOrientation) ℂ A
        (FramedLink.emptyLink ((𝓡 2).prod (𝓡 1)) (X × Circle))) := by
  classical
  have hsupp : C.support = ∅ := iUnion_eq_empty.2 fun i => (Fin.cast hC i).elim0
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  have hS : ((({x₀} : Finset X)) : Set X) ⊆ C.supportᶜ := by simp [hsupp]
  rw [← FramedLink.eq_emptyLink (L := C.windLift 0) hC, apply_mk_windLift_eq_sum hA hr hΨ 0 hS,
    pointsValue_sum (fun _ => Finset.Icc (1 : ℤ) (r - 1)) (fun _ s => colourIdempotent A r s) _ hS]
  refine Finset.sum_bij' (fun s _ _ _ => s) (fun κ _ => κ x₀ (Finset.mem_singleton_self _))
    (fun s hs => Finset.mem_pi.2 fun _ _ => hs) (fun κ hκ => Finset.mem_pi.1 hκ _ _)
    (fun _ _ => rfl) (fun κ _ => funext fun x => funext fun hx => by
      obtain rfl := Finset.mem_singleton.1 hx; rfl) fun s hs => ?_
  rw [sectorValue_eq_pointsValue o hA hr hΨ (fun _ _ => .of_forall fun _ => rfl)
    (fun _ _ => ?_) hS fun x hx => ⟨x₀, Finset.mem_singleton_self _, ?_⟩]
  · exact pointsValue_congr fun j hj => by rw [dif_pos (Finset.mem_coe.1 hj)]
  · have := Finset.mem_Icc.1 hs
    exact ⟨by omega, by omega⟩
  · rw [hsupp, compl_empty, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
    trivial

omit [ConnectedSpace X] in
/-- Moved to the product of the surface with the circle, the form of the pair values kills the
top colour and has the values of the moved links. -/
theorem exists_sectorForm (N : ClosedOrientedManifold 3) [ConnectedSpace N.carrier]
    (e : (X × Circle) ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ N.carrier)
    (he : IsOrientationPreserving (o.prod TQFT.circleOrientation) N.orientation e) (hr : 3 ≤ r)
    (hA : IsPrimitiveRoot (A : ℂ) (4 * r)) (Φ : SkeinModule N.orientation ℂ A →ₗ[ℂ] ℂ)
    (hΦ : ∀ (K : FramedLink (𝓡 3) N.carrier) v, N.IsPairValue (2 * r) A K v →
      v = Φ (SkeinModule.mk N.orientation ℂ A K)) :
    ∃ Ψ : SkeinModule (o.prod TQFT.circleOrientation) ℂ A →ₗ[ℂ] ℂ, SkeinModule.KillsTop r Ψ ∧
      (∀ (L : FramedLink ((𝓡 2).prod (𝓡 1)) (X × Circle)),
        Φ (SkeinModule.mk N.orientation ℂ A (L.map e.contMDiff e.injective
          fun x => (e.mfderivToContinuousLinearEquiv (by simp) x).injective)) =
          Ψ (SkeinModule.mk (o.prod TQFT.circleOrientation) ℂ A L)) ∧
      Φ (SkeinModule.mk N.orientation ℂ A (FramedLink.emptyLink (𝓡 3) N.carrier)) =
        Ψ (SkeinModule.mk (o.prod TQFT.circleOrientation) ℂ A
          (FramedLink.emptyLink ((𝓡 2).prod (𝓡 1)) (X × Circle))) := by
  refine ⟨Φ ∘ₗ SkeinModule.map ℂ A e.contMDiff e.injective he,
    ClosedOrientedManifold.killsTop_comp_map hr hA hΦ e.contMDiff e.injective he, fun L => ?_, ?_⟩
  · exact congrArg Φ (SkeinModule.map_mk _ _ _ L).symm
  · refine congrArg Φ (Eq.trans ?_ (SkeinModule.map_mk _ _ _ _).symm)
    rw [FramedLink.eq_emptyLink (L := (FramedLink.emptyLink ((𝓡 2).prod (𝓡 1)) (X × Circle)).map
      e.contMDiff e.injective he.injective_mfderiv) rfl]

end Canon.CurveSystem

end
