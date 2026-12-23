/-
The special levels of a link at rest.
-/
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Swept
import Canon.Lemmas.FloerLinks.Picture.Existence

/-!
# Special levels

The levels of the critical and of the double points of the rest are finitely many, the arc has no
double point at rest, and near every point of the rest that is not double some point has a level
off any finite set, with no double point in between.

## Main results

* `FloerLinks.Sweep.IsSweepRest.not_isDouble_arc`: the arc has no double point.
* `FloerLinks.Sweep.IsSweepRest.exists_specialLevels`: the finite set.
* `FloerLinks.Sweep.IsSweepRest.exists_level_notMem`: points of other levels nearby.
-/

noncomputable section

open FoamCat FoamCat.DrawingCode Knot Set Filter
open FloerLinks.SphereLoops
open scoped Manifold ContDiff Topology

namespace FloerLinks.Sweep

/-- Space. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ}

/-- Levels are smooth. -/
theorem contDiff_level (M : Link (𝓡 3) Space n) (c σ : ℝ) (j : Fin n) :
    ContDiff ℝ ∞ (level M c σ j) := by
  have h := fun k => contDiff_euclidean.1 (M.contMDiff j).contDiff k
  exact (h 0).sub (contDiff_const.mul (h 1))

/-- A double point keeps to the same projection at parameters a period apart. -/
theorem isDouble_int_mul_iff (M : Link (𝓡 3) Space n) (j : Fin n) (θ : ℝ) (z : ℤ) :
    IsDouble M (M j (θ + z * (2 * Real.pi))) ↔ IsDouble M (M j θ) := by
  rw [(M.periodic j).int_mul z θ]

/-- The level has the period of the link. -/
theorem level_periodic (M : Link (𝓡 3) Space n) (c σ : ℝ) (j : Fin n) :
    Function.Periodic (level M c σ j) (2 * Real.pi) := fun θ => by
  simp only [level, M.periodic j θ]

namespace IsSweepRest

variable {L M : Link (𝓡 3) Space n} {i : Fin n} {a b : ℝ} {ρ : ℝ → ℝ} {c θ₁ θ₂ : ℝ}
  (h : IsSweepRest L M i a b ρ c θ₁ θ₂) {σ : ℝ}

include h

/-- The coordinates of the arc at rest. -/
theorem arc_coord {θ : ℝ} (hθ : θ ∈ Icc a b) :
    M i θ 0 = L i θ 2 ∧ M i θ 1 = ρ θ ∧ M i θ 2 = 0 := by
  rw [h.cycled, cycleMap_apply, h.radius.eq_arc θ hθ]
  simp [h.turned.plane θ hθ]

/-- The rest is in the ball, so its coordinates are small. -/
theorem abs_coord_le_one {j : Fin n} {θ : ℝ} (hθ : OffArc i a b j θ) (k : Fin 3) :
    |M j θ k| ≤ 1 := by
  have hk : ∀ m, |L j θ m| ≤ 1 := fun m =>
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (L j θ) m).trans (h.turned.inside j θ hθ)
  rw [h.cycled, cycleMap_apply]
  fin_cases k <;> simp [hk]

/-- **The arc has no double point at rest.** -/
theorem not_isDouble_arc {θ : ℝ} (hθ : θ ∈ Ioo a b) : ¬ IsDouble M (M i θ) := by
  rintro ⟨-, y, hy, hne, hxy⟩
  obtain ⟨j, η, rfl⟩ := mem_iUnion.1 hy
  obtain ⟨z, hz⟩ := exists_reduced i a b j η
  rw [← (M.periodic j).int_mul z η] at hne hxy
  simp only [planeProj, Prod.mk.injEq] at hxy
  obtain ⟨hX, hY, -⟩ := h.arc_coord (Ioo_subset_Icc_self hθ)
  have hpos : 0 < ρ θ := by
    rw [h.radius.eq_arc θ (Ioo_subset_Icc_self hθ)]
    exact h.turned.side θ hθ
  rcases hz with ⟨rfl, hu⟩ | hu
  · obtain ⟨hX', hY', hW'⟩ := h.arc_coord (Ioo_subset_Icc_self hu)
    refine hne (PiLp.ext fun k => ?_)
    fin_cases k
    exacts [hxy.1, hxy.2, by simpa [(h.arc_coord (Ioo_subset_Icc_self hθ)).2.2] using hW']
  · have h1 := h.abs_coord_le_one hu 0
    rw [hxy.1] at h1
    have h2 := h.abs_coord_le_one hu 1
    rw [hxy.2, hY, h.crest θ hθ h1, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h2
    norm_num at h2

/-- **The double points at rest are off the arc.** -/
theorem exists_offArc_of_isDouble {j : Fin n} {θ : ℝ} (hd : IsDouble M (M j θ)) :
    ∃ z : ℤ, OffArc i a b j (θ + z * (2 * Real.pi)) := by
  obtain ⟨z, hz⟩ := exists_reduced i a b j θ
  rcases hz with ⟨rfl, hu⟩ | hu
  · exact absurd ((isDouble_int_mul_iff M j θ z).2 hd) (h.not_isDouble_arc hu)
  · exact ⟨z, hu⟩

/-- **The special levels are finitely many.** -/
theorem exists_specialLevels (hσ : σ = 1 ∨ σ = -1) :
    ∃ E : Finset ℝ, ∀ j θ, OffArc i a b j θ →
      (deriv (level M c σ j) θ = 0 ∨ IsDouble M (M j θ)) → level M c σ j θ ∈ E := by
  classical
  obtain ⟨P, hP⟩ := h.projection
  obtain ⟨D, χ, -, -, hD⟩ := Picture.exists_drawnLink_of_isProjectionOf hP
  choose p hp using fun d : Fin D.numCrossings => (Placement.exists_crossPoint (D := D) d)
  have hpi := Real.two_pi_pos
  let I : Fin n → Set ℝ := fun j =>
    if j = i then Icc b (a + 2 * Real.pi) else Icc 0 (2 * Real.pi)
  have hI : ∀ j, IsCompact (I j) := fun j => by
    simp only [I]
    split_ifs <;> exact isCompact_Icc
  have hIoff : ∀ j, ∀ θ ∈ I j, OffArc i a b j θ := fun j θ hθ => by
    by_cases e : j = i
    · exact .inr (by simpa [I, e] using hθ)
    · exact .inl e
  have hfin : ∀ j, {θ | θ ∈ I j ∧ deriv (level M c σ j) θ = 0}.Finite := fun j => by
    have hd : Continuous (deriv (level M c σ j)) :=
      (contDiff_level M c σ j).continuous_deriv (by simp)
    refine IsCompact.finite ((hI j).inter_right (isClosed_eq hd continuous_const)) ?_
    refine isDiscrete_iff_discreteTopology.2 (discreteTopology_subtype_iff.2 fun θ hθ => ?_)
    obtain ⟨hθI, hθ0⟩ := hθ
    have hdd : HasDerivAt (deriv (level M c σ j)) (deriv (deriv (level M c σ j)) θ) θ :=
      ((contDiff_infty_iff_deriv.1 (contDiff_level M c σ j)).2.differentiable (by simp)
        θ).hasDerivAt
    rw [Filter.inf_principal_eq_bot]
    filter_upwards [hdd.eventually_ne (h.morse σ hσ j θ (hIoff j θ hθI) hθ0)] with u hu hu'
    exact hu hu'.2
  refine ⟨(Finset.univ.image fun d => (χ (p d)).1 - σ * c * (χ (p d)).2) ∪
    Finset.univ.biUnion fun j => (hfin j).toFinset.image (level M c σ j), fun j θ hoff hs => ?_⟩
  rcases hs with hs | ⟨hx, y, hy, hne, hxy⟩
  · refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, ?_⟩)
    by_cases e : j = i
    · exact Finset.mem_image_of_mem _
        ((hfin j).mem_toFinset.2 ⟨by simpa [I, e] using hoff.resolve_left (not_not.2 e), hs⟩)
    set z : ℤ := -⌊θ / (2 * Real.pi)⌋ with hz
    have hu : θ + z * (2 * Real.pi) ∈ Icc 0 (2 * Real.pi) := by
      have h₁ := (le_div_iff₀ hpi).1 (Int.floor_le (θ / (2 * Real.pi)))
      have h₂ := (div_lt_iff₀ hpi).1 (Int.lt_floor_add_one (θ / (2 * Real.pi)))
      simp only [hz, Int.cast_neg, mem_Icc]
      constructor <;> nlinarith
    have hper := (level_periodic M c σ j).int_mul z
    refine Finset.mem_image.2 ⟨θ + z * (2 * Real.pi), (hfin j).mem_toFinset.2 ⟨by
      simpa only [I, if_neg e] using hu, ?_⟩, hper θ⟩
    rw [← hs, ← deriv_comp_add_const (level M c σ j) (z * (2 * Real.pi)) θ]
    exact congrArg (fun g => deriv g θ) (funext hper)
  · obtain ⟨d, hd⟩ := Placement.exists_crossPoint_of_double hD hx hy hne.symm hxy.symm
    refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨d, Finset.mem_univ _, ?_⟩)
    rw [Placement.crossPoint_unique (hp d).1 hd, Homeomorph.apply_symm_apply]
    rfl

omit h in
/-- The parameters of double points form a closed set. -/
theorem isClosed_setOf_isDouble (hM : ∃ P : Diagram.PlaneDiagram n, P.IsProjectionOf M)
    (j : Fin n) : IsClosed {θ | IsDouble M (M j θ)} := by
  obtain ⟨P, hP⟩ := hM
  obtain ⟨D, χ, -, -, hD⟩ := Picture.exists_drawnLink_of_isProjectionOf hP
  choose p hp using fun d : Fin D.numCrossings => (Placement.exists_crossPoint (D := D) d)
  have hset : {θ | IsDouble M (M j θ)} = (fun θ => planeProj (M j θ)) ⁻¹' range (χ ∘ p) := by
    ext θ
    constructor
    · rintro ⟨hx, y, hy, hne, hxy⟩
      obtain ⟨d, hd⟩ := Placement.exists_crossPoint_of_double hD hx hy hne.symm hxy.symm
      exact ⟨d, by rw [Function.comp_apply, Placement.crossPoint_unique (hp d).1 hd,
        Homeomorph.apply_symm_apply]⟩
    · rintro ⟨d, hd⟩
      obtain ⟨x, hx, y, hy, hxy, ex, ey⟩ := Placement.isDouble_crossPoint hD (hp d).1
      refine ⟨mem_iUnion.2 ⟨j, θ, rfl⟩, ?_⟩
      by_cases e : x = M j θ
      · exact ⟨y, hy, fun e' => hxy (e.trans e'.symm), ey.trans hd⟩
      · exact ⟨x, hx, e, ex.trans hd⟩
  rw [hset]
  refine (Set.finite_range _).isClosed.preimage ?_
  have := (M.contMDiff j).continuous
  simp only [planeProj]
  fun_prop

/-- **Near a point of the rest that is not double** a point has a level off a finite set, with no
double point in between. -/
theorem exists_level_notMem (hσ : σ = 1 ∨ σ = -1) {j : Fin n} {θ : ℝ} (hoff : OffArc i a b j θ)
    (hfree : ¬ IsDouble M (M j θ)) (E : Finset ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η, |η - θ| < ε ∧ level M c σ j η ∉ E ∧
      ∀ r ∈ uIcc θ η, OffArc i a b j r ∧ ¬ IsDouble M (M j r) := by
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.isOpen_iff.1 (isClosed_setOf_isDouble h.projection j).isOpen_compl θ hfree
  obtain ⟨l, u, hlu, hθ, hsub⟩ : ∃ l u, l < u ∧ θ ∈ Icc l u ∧ ∀ r ∈ Icc l u,
      OffArc i a b j r ∧ |r - θ| < min δ ε := by
    set e := min δ ε / 2 with he
    have he0 : 0 < e := by positivity
    have hlt : e < min δ ε := half_lt_self (lt_min hδ hε)
    by_cases hj : j = i
    · obtain ⟨h1, h2⟩ := hoff.resolve_left (not_not.2 hj)
      have hba : b < a + 2 * Real.pi := h.turned.lt_period
      refine ⟨max b (θ - e), min (a + 2 * Real.pi) (θ + e), max_lt (lt_min hba (by linarith))
        (lt_min (by linarith) (by linarith)), ⟨max_le h1 (by linarith),
        le_min h2 (by linarith)⟩, fun r hr => ⟨.inr ⟨(le_max_left _ _).trans hr.1,
        hr.2.trans (min_le_left _ _)⟩, lt_of_le_of_lt (abs_sub_le_iff.2 ⟨?_, ?_⟩) hlt⟩⟩
      · linarith [hr.2.trans (min_le_right _ _)]
      · linarith [(le_max_right _ _).trans hr.1]
    · exact ⟨θ - e, θ + e, by linarith, ⟨by linarith, by linarith⟩, fun r hr =>
        ⟨.inl hj, lt_of_le_of_lt (abs_sub_le_iff.2 ⟨by linarith [hr.2], by linarith [hr.1]⟩) hlt⟩⟩
  obtain ⟨η, hη, hηE⟩ : ∃ η ∈ Icc l u, level M c σ j η ∉ E := by
    by_contra hno
    push Not at hno
    have hc := (contDiff_level M c σ j).continuous
    have hconn := (isPreconnected_Icc (a := l) (b := u)).image _ hc.continuousOn
    have hsingle : (level M c σ j '' Icc l u).Subsingleton := fun x hx y hy => by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      exacts [Icc_infinite hlt ((E.finite_toSet.subset (image_subset_iff.2 hno)).subset
          (hconn.Icc_subset hx hy)),
        Icc_infinite hlt ((E.finite_toSet.subset (image_subset_iff.2 hno)).subset
          (hconn.Icc_subset hy hx))]
    have h0 : ∀ r ∈ Ioo l u, deriv (level M c σ j) r = 0 := fun r hr => by
      have heq : level M c σ j =ᶠ[𝓝 r] fun _ => level M c σ j r :=
        eventually_of_mem (isOpen_Ioo.mem_nhds hr) fun v hv => hsingle
          (mem_image_of_mem _ (Ioo_subset_Icc_self hv))
          (mem_image_of_mem _ (Ioo_subset_Icc_self hr))
      rw [heq.deriv_eq]
      exact deriv_const _ _
    have hm : (l + u) / 2 ∈ Ioo l u := ⟨by linarith, by linarith⟩
    refine h.morse σ hσ j _ (hsub _ (Ioo_subset_Icc_self hm)).1 (h0 _ hm) ?_
    have h0' : deriv (level M c σ j) =ᶠ[𝓝 ((l + u) / 2)] fun _ => (0 : ℝ) :=
      eventually_of_mem (isOpen_Ioo.mem_nhds hm) h0
    rw [h0'.deriv_eq]
    exact deriv_const _ _
  refine ⟨η, (hsub η hη).2.trans_le (min_le_right _ _), hηE, fun r hr => ?_⟩
  obtain ⟨h₁, h₂⟩ := hsub r (uIcc_subset_Icc hθ hη hr)
  exact ⟨h₁, hball (by rw [Metric.mem_ball, Real.dist_eq]; exact h₂.trans_le (min_le_left _ _))⟩

end IsSweepRest

end FloerLinks.Sweep
