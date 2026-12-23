import Canon.Lemmas.Bordism.BoundarylessEnds
import Canon.Lemmas.Bordism.OrientedBoundaryCollar
import Canon.Lemmas.Manifold.CollarFunction
import Canon.Lemmas.Manifold.HalfSpaceBoundaryCollar
import Canon.Lemmas.SpinTQFT.Rigid.BordismGluing

/-!
# A manifold with boundary as one half of a closed manifold

A compact oriented manifold with boundary lies in its double, a closed oriented manifold, as the
set where a smooth function with regular value `0` is not negative.

## Main results

* `Checks.BoundedManifold.exists_height`: the function on the double of a bordism.
* `Checks.BoundedManifold.exists_closed_half`: the statement, and
  `Checks.BoundedManifold.exists_closed_half_retraction`: the manifold is a retract of its double.
-/

open Set Function Filter Manifold BordismB
open scoped Manifold ContDiff Topology

noncomputable section

namespace Checks.BoundedManifold

variable {m : ℕ}

/-- The collar coordinate near the end of a bordism extends to a smooth function that vanishes
exactly on that end. -/
theorem exists_collar_height {M L : ClosedOrientedManifold m} (U : BordismB M L) :
    ∃ f : U.carrier → ℝ, ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f ∧ (∀ w, 0 ≤ f w) ∧
      (∀ w, f w = 0 ↔ ∃ y, w = U.outCollar (halfLineMk 0, y)) ∧
      ∀ q : EuclideanHalfSpace 1 × L.carrier, halfLineCoord q.1 < 1 / 2 →
        f (U.outCollar q) = halfLineCoord q.1 := by
  let θ : ℝ → ℝ := fun t => (t - 1) * Real.smoothTransition (2 - 2 * t)
  have hθ : ContDiff ℝ ∞ θ := (contDiff_id.sub contDiff_const).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))
  have hθ1 : ∀ t, 1 ≤ t → θ t = 0 := fun t ht => by
    simp [θ, Real.smoothTransition.zero_of_nonpos (by linarith : 2 - 2 * t ≤ 0)]
  have hθ0 : ∀ t, t ≤ 1 / 2 → θ t = t - 1 := fun t ht => by
    simp [θ, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 - 2 * t)]
  have hθp : ∀ t, 0 < t → 0 < 1 + θ t := fun t ht => by
    rcases le_total 1 t with h1 | h1
    · rw [hθ1 t h1]
      norm_num
    · have h2 := Real.smoothTransition.le_one (2 - 2 * t)
      have h3 := Real.smoothTransition.nonneg (2 - 2 * t)
      simp only [θ]
      nlinarith
  have hv : ∀ q : EuclideanHalfSpace 1 × L.carrier,
      1 + collarFun U.outCollar θ (U.outCollar q) = 1 + θ (halfLineCoord q.1) := fun q => by
    rw [collarFun_apply U.injective_outCollar]
  have h0 : ∀ w, (∃ y, w = U.outCollar (halfLineMk 0, y)) ∨
      0 < 1 + collarFun U.outCollar θ w := by
    intro w
    by_cases hw : w ∈ range U.outCollar
    · obtain ⟨⟨t, y⟩, rfl⟩ := hw
      rcases (halfLineCoord_nonneg t).eq_or_lt with ht | ht
      · exact Or.inl ⟨y, by rw [ht, halfLineMk_coord]⟩
      · exact Or.inr (by rw [hv]; exact hθp _ ht)
    · rw [collarFun_of_notMem_range hw]
      norm_num
  have h1 : ∀ y, 1 + collarFun U.outCollar θ (U.outCollar (halfLineMk 0, y)) = 0 := fun y => by
    rw [hv]
    simp [hθ0]
  refine ⟨fun w => 1 + collarFun U.outCollar θ w, contMDiff_const.add
    (contMDiff_collarFun U.isLocalDiffeomorph_outCollar U.injective_outCollar hθ hθ1),
    fun w => ?_, fun w => ⟨fun hw => ?_, ?_⟩, fun q hq => ?_⟩
  · rcases h0 w with ⟨y, rfl⟩ | h
    exacts [(h1 y).ge, h.le]
  · exact (h0 w).resolve_right fun h => h.ne' hw
  · rintro ⟨y, rfl⟩
    exact h1 y
  · simp only [hv]
    rw [hθ0 _ hq.le]
    ring

/-- The double of a bordism from the empty manifold has a smooth function with regular value `0`
which is not negative exactly on the bordism. -/
theorem exists_height {L : ClosedOrientedManifold m}
    (U : BordismB (ClosedOrientedManifold.empty m) L) :
    ∃ h : (glue U U.reverse).carrier → ℝ, ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ h ∧
      range (glueInl U U.reverse) = {x | 0 ≤ h x} ∧
      (∀ w, (𝓡∂ (m + 1)).IsBoundaryPoint w ↔ h (glueInl U U.reverse w) = 0) ∧
      ∀ x, h x = 0 → mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) h x ≠ 0 := by
  obtain ⟨f, hf, hf0, hfz, hfc⟩ := exists_collar_height U
  have hseam : ∀ y, f (U.outCollar (halfLineMk 0, y)) =
      (fun w : U.reverse.carrier => -f w) (U.reverse.inCollar (halfLineMk 0, y)) := fun y => by
    have h1 := (hfz _).2 ⟨y, rfl⟩
    exact h1.trans (neg_eq_zero.2 h1).symm
  let h : (glue U U.reverse).carrier → ℝ := GluedSpace.desc f (fun w => -f w) hseam
  have hl : ∀ w, h (glueInl U U.reverse w) = f w := fun w => rfl
  have hr : ∀ w, h (glueInr U U.reverse w) = -f w := fun w => rfl
  have hG := isGluing_glue U U.reverse
  let B : ℝ × L.carrier → (glue U U.reverse).carrier :=
    bicollar U U.reverse (glueInl U U.reverse) (glueInr U U.reverse)
  have hBd : ∀ y, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ B (0, y) :=
    hG.isLocalDiffeomorphAt_bicollar
  have hB : ∀ y, h ∘ B =ᶠ[𝓝 (0, y)] fun p => -p.1 := by
    intro y
    have hU : {p : ℝ × L.carrier | |p.1| < 1 / 2} ∈ 𝓝 ((0 : ℝ), y) :=
      (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).mem_nhds (by simp)
    filter_upwards [hU] with p (hp : |p.1| < 1 / 2)
    obtain ⟨hp1, hp2⟩ := abs_lt.1 hp
    rcases le_total p.1 0 with h0 | h0
    · have h1 : B p = glueInl U U.reverse (U.outCollar (halfLineMk (-p.1), p.2)) :=
        if_pos h0
      have h2 := halfLineCoord_mk_of_nonneg (neg_nonneg.2 h0)
      rw [comp_apply, h1, hl, hfc _ (by rw [h2]; linarith), h2]
    · have h1 : B p = glueInr U U.reverse (U.reverse.inCollar (halfLineMk p.1, p.2)) :=
        hG.bicollar_of_nonneg h0 p.2
      have h2 := halfLineCoord_mk_of_nonneg h0
      rw [comp_apply, h1, hr]
      exact congrArg Neg.neg ((hfc _ (by rw [h2]; linarith)).trans h2)
  have hB0 : ∀ y, B (0, y) = glueInl U U.reverse (U.outCollar (halfLineMk 0, y)) := fun y =>
    hG.bicollar_zero y
  -- the three kinds of points
  have hcases : ∀ x : (glue U U.reverse).carrier, (∃ y, x = B (0, y)) ∨
      (∃ w, x = glueInl U U.reverse w ∧ w ∉ U.outCollar '' {p | p.1.1 0 = 0}) ∨
      ∃ w, x = glueInr U U.reverse w ∧ w ∉ U.reverse.inCollar '' {p | p.1.1 0 = 0} := by
    intro x
    rcases hG.range_union.ge (mem_univ x) with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · by_cases hw : w ∈ U.outCollar '' {p | p.1.1 0 = 0}
      · obtain ⟨y, rfl⟩ := (IsGluing.mem_outSeam_iff U w).1 hw
        exact Or.inl ⟨y, (hB0 y).symm⟩
      · exact Or.inr (Or.inl ⟨w, rfl, hw⟩)
    · by_cases hw : w ∈ U.reverse.inCollar '' {p | p.1.1 0 = 0}
      · obtain ⟨y, rfl⟩ := (IsGluing.mem_inSeam_iff U.reverse w).1 hw
        exact Or.inl ⟨y, ((hB0 y).trans ((hG.eq_iff _ _).2 ⟨y, rfl, rfl⟩)).symm⟩
      · exact Or.inr (Or.inr ⟨w, rfl, hw⟩)
  have hs : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ h := by
    intro x
    rcases hcases x with ⟨y, rfl⟩ | ⟨w, rfl, hw⟩ | ⟨w, rfl, hw⟩
    · exact contMDiffAt_of_comp_isLocalDiffeomorphAt (hBd y)
        (contMDiff_fst.neg.contMDiffAt.congr_of_eventuallyEq (hB y))
    · exact contMDiffAt_of_comp_isLocalDiffeomorphAt (hG.isLocalDiffeomorphAt_left w hw) (hf w)
    · exact contMDiffAt_of_comp_isLocalDiffeomorphAt (hG.isLocalDiffeomorphAt_right w hw)
        (hf.neg w)
  refine ⟨h, hs, ?_, fun w => ?_, fun x hx => ?_⟩
  · refine Subset.antisymm ?_ fun x (hx : 0 ≤ h x) => ?_
    · rintro _ ⟨w, rfl⟩
      exact hf0 w
    · rcases hG.range_union.ge (mem_univ x) with hw | ⟨w, rfl⟩
      · exact hw
      · obtain ⟨y, hy⟩ := (hfz w).1 (le_antisymm (neg_nonneg.1 hx) (hf0 w))
        exact ⟨_, (hG.eq_iff _ _).2 ⟨y, rfl, hy⟩⟩
  · rw [hl, hfz, ← IsGluing.mem_outSeam_iff]
    change w ∈ (𝓡∂ (m + 1)).boundary U.carrier ↔ _
    rw [U.boundary_eq, mem_union, or_iff_right]
    rintro ⟨q, -⟩
    exact isEmptyElim q.2
  · obtain ⟨y, rfl⟩ : ∃ y, x = B (0, y) := by
      rcases hcases x with hy | ⟨w, rfl, hw⟩ | ⟨w, rfl, hw⟩
      · exact hy
      · exact absurd ((IsGluing.mem_outSeam_iff U w).2 ((hfz w).1 hx)) hw
      · exact absurd ((IsGluing.mem_inSeam_iff U.reverse w).2 ((hfz w).1 (neg_eq_zero.1 hx))) hw
    intro h0
    have h1 := mfderiv_comp ((0 : ℝ), y) (hs.mdifferentiableAt (by simp))
      ((hBd y).mdifferentiableAt (by simp))
    have h2 : HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 m)) 𝓘(ℝ, ℝ) (fun p : ℝ × L.carrier => -p.1) (0, y)
        (-ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin m))) :=
      (hasMFDerivAt_fst _).neg
    rw [(hB y).mfderiv_eq, h0, h2.mfderiv] at h1
    have h3 := congrArg (fun A : ℝ × EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ => A (1, 0)) h1
    exact neg_ne_zero.2 one_ne_zero h3

variable {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) W] [IsManifold (𝓡∂ (m + 1)) ∞ W]

/-- **The closed double.** A compact oriented manifold with boundary embeds in a closed oriented
manifold, preserving the orientation, as the set where a smooth function with regular value `0` is
not negative.  It is a retract of the closed manifold. -/
theorem exists_closed_half_retraction (o : Manifold.Orientation (𝓡∂ (m + 1)) W) :
    ∃ (X : BordismB (ClosedOrientedManifold.empty m) (ClosedOrientedManifold.empty m))
      (i : W → X.carrier) (h : X.carrier → ℝ) (ρ : C(X.carrier, W)), (∀ w, ρ (i w) = w) ∧
      ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ i ∧ Injective i ∧
      o.Preserves X.orientation i ∧ ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ h ∧
      range i = {x | 0 ≤ h x} ∧ (∀ w, (𝓡∂ (m + 1)).IsBoundaryPoint w ↔ h (i w) = 0) ∧
      ∀ x, h x = 0 → mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) h x ≠ 0 := by
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin m)) ((𝓡∂ (m + 1)).boundary W) :=
    BoundaryChart.boundaryChartedSpace (m + 1) W
  have : IsManifold (𝓡 m) ∞ ((𝓡∂ (m + 1)).boundary W) := BoundaryChart.isManifold_boundary (m + 1) W
  have : CompactSpace ((𝓡∂ (m + 1)).boundary W) := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ (m + 1)) (M := W) (n := ∞) (by simp)).isCompact
  obtain ⟨c, hc, hce, hc0, -⟩ := exists_collar_boundary_halfSpace (m := m) (M := W)
  have hbij : ∀ p, Function.Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) c p) :=
    fun p => ((hc p).mfderivToContinuousLinearEquiv (by simp)).bijective
  obtain ⟨oY, hY⟩ := Orientation.exists_eq_prod_right BordismB.halfLine (halfLineMk 0)
    ((-o).comap c (hc.contMDiff.of_le (by simp)) hbij)
  have hrev : (BordismB.halfLine.prod oY).Reverses o c := by
    rintro ⟨t, x⟩
    refine (?_ : (BordismB.halfLine.prod oY).PreservesAt (-o) c (halfLineMk 0, x))
      |>.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
        (isPreconnected_range (f := fun q : EuclideanHalfSpace 1 => (q, x))
          (Continuous.prodMk_left x)) (fun p _ => hc p) ⟨halfLineMk 0, rfl⟩ ⟨t, rfl⟩
    obtain ⟨A, hA, hAo⟩ := Orientation.preserves_comap (-o) c _ hbij (halfLineMk 0, x)
    exact ⟨A, hA, by rw [← hY x]; exact hAo⟩
  let U := bordismOfCollar hc hce.injective hc0 Subtype.range_val hrev
  obtain ⟨h, hs, hr, hb, hd⟩ := exists_height U
  have hG := isGluing_glue U U.reverse
  -- the fold, which is the identity on both halves
  have hseam : ∀ y, id (U.outCollar (halfLineMk 0, y)) =
      id (U.reverse.inCollar (halfLineMk 0, y)) := fun _ => rfl
  exact ⟨glue U U.reverse, glueInl U U.reverse, h,
    ⟨GluedSpace.desc (id : W → W) (id : W → W) hseam,
      GluedSpace.continuous_desc hseam continuous_id continuous_id⟩, fun _ => rfl,
    hG.contMDiff_left, hG.injective_left, hG.preserves_left, hs, hr, hb, hd⟩

/-- A compact oriented manifold with boundary embeds in a closed oriented manifold, preserving the
orientation, as the set where a smooth function with regular value `0` is not negative. -/
theorem exists_closed_half (o : Manifold.Orientation (𝓡∂ (m + 1)) W) :
    ∃ (X : BordismB (ClosedOrientedManifold.empty m) (ClosedOrientedManifold.empty m))
      (i : W → X.carrier) (h : X.carrier → ℝ),
      ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ i ∧ Injective i ∧
      o.Preserves X.orientation i ∧ ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ h ∧
      range i = {x | 0 ≤ h x} ∧ (∀ w, (𝓡∂ (m + 1)).IsBoundaryPoint w ↔ h (i w) = 0) ∧
      ∀ x, h x = 0 → mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) h x ≠ 0 :=
  let ⟨X, i, h, _, _, H⟩ := exists_closed_half_retraction o
  ⟨X, i, h, H⟩

end Checks.BoundedManifold
