import Canon.Lemmas.DiscEmbedding.Grope.DualTori
import Canon.Lemmas.DiscEmbedding.Grope.SpareTorus
import Canon.Lemmas.DiscEmbedding.Grope.StageChart

/-!
# Low dual tori kill the meridians of stages

Below some level a dual torus misses the tubes, the punctured tori and the removed discs, so it
meets the stages only over its point `0`, in the kept part of its disc, and there it is itself a
chart of the stages.  Its puncture loop dies when its second line does, so the stage then has a
null-homotopic meridian.

## Main results

* `DiscEmbedding.TubedDiscs.exists_forall_notMem_stagedPart`: low tori avoid what tubing adds and
  removes.
* `DiscEmbedding.TubedDiscs.exists_hasNullMeridianAt_of_torus`: a null second line at one low
  level kills the meridian of the stage.
-/

open Set Metric Function Filter Complex Topology
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

namespace TubedDiscs

variable {ι : Type*} (T : TubedDiscs J M ι)

/-- What tubing changes: the tubes, the punctured tori, and the closed discs it removes. -/
def stagedPart : Set M :=
  ⋃ pq ∈ T.pairs, T.tube pq ∪ T.punctured pq ∪
    (fun a => T.toFun pq.1.1 (pq.1.2 + a, 0)) '' closedBall 0 T.tubeRadius

/-- What tubing changes is compact. -/
theorem isCompact_stagedPart : IsCompact T.stagedPart :=
  T.pairs.isCompact_biUnion fun pq h => ((T.isCompact_tube h).union (T.isCompact_punctured h)).union
    ((isCompact_closedBall 0 T.tubeRadius).image_of_continuousOn
      ((T.continuousOn_toFun pq.1.1).comp (by fun_prop) fun a ha => T.mk_mem_domain
        (PlumbedDiscs.add_mem_closedBall_fst h
          ((mem_closedBall_zero_iff.1 ha).trans_lt T.tubeRadius_lt_radius))
        (by simpa using T.radius_pos)))

/-- What tubing changes lies in the interior, off `X`. -/
theorem stagedPart_subset {X : Set M} (hX : T.AttachedTo X)
    (htube : ∀ pq ∈ T.pairs, Disjoint (T.tube pq ∪ T.punctured pq) X) :
    T.stagedPart ⊆ J.interior M \ X := by
  simp only [stagedPart, iUnion₂_subset_iff, union_subset_iff]
  refine fun pq h => ⟨⟨fun y hy => ⟨?_, ?_⟩, fun y hy => ⟨?_, ?_⟩⟩, ?_⟩
  · exact T.stage_subset_interior _ (T.mem_stage_iff.2 (Or.inr ⟨pq, h, rfl, Or.inl hy⟩))
  · exact disjoint_left.1 (htube pq h) (Or.inl hy)
  · exact T.stage_subset_interior _ (T.mem_stage_iff.2 (Or.inr ⟨pq, h, rfl, Or.inr hy⟩))
  · exact disjoint_left.1 (htube pq h) (Or.inr hy)
  · rintro _ ⟨a, ha, rfl⟩
    have ha' := (mem_closedBall_zero_iff.1 ha).trans_lt T.tubeRadius_lt_radius
    have h1 := PlumbedDiscs.add_mem_closedBall_fst h ha'
    refine ⟨T.mem_interior _ _ (T.mk_mem_domain h1 (by simpa using T.radius_pos)), fun hy => ?_⟩
    linarith [(hX pq.1.1 _ h1).1 hy, norm_add_le pq.1.2 a, (T.norm_pairs pq h).1]

/-- Low dual tori avoid what tubing changes. -/
theorem exists_forall_notMem_stagedPart {X : Set M} (hX : T.AttachedTo X)
    (htube : ∀ pq ∈ T.pairs, Disjoint (T.tube pq ∪ T.punctured pq) X)
    (R : DualTori J X T.toPlumbedDiscs) :
    ∃ N : ℝ, ∀ i z w, w.re < N → R.torus i (z, w) ∉ T.stagedPart :=
  R.thin _ (T.stagedPart_subset hX htube) T.isCompact_stagedPart

/-- Off what tubing changes a point of the stages is a point of the discs. -/
theorem mem_support_of_mem_stage {y : M} (hy : y ∈ ⋃ j, T.stage j) (hs : y ∉ T.stagedPart) :
    y ∈ T.support := by
  obtain ⟨j, x, hx, rfl⟩ | ⟨pq, h, hy⟩ := T.mem_iUnion_stage_iff.1 hy
  · exact mem_iUnion.2 ⟨j, x, T.kept_subset_closedBall j hx, rfl⟩
  · exact absurd (mem_iUnion₂.2 ⟨pq, h, Or.inl hy⟩) hs

/-- Off what tubing changes a point of a disc is a point of its stage. -/
theorem mem_stage_of_mem_disc {i : ι} {y : M} (hy : y ∈ T.disc i) (hs : y ∉ T.stagedPart) :
    y ∈ T.stage i := by
  obtain ⟨x, hx, rfl⟩ := hy
  refine T.mem_stage_iff.2 (Or.inl ⟨x, ⟨mem_closedBall_zero_iff.1 hx, fun pq h hi => ?_⟩, rfl⟩)
  by_contra hlt
  refine hs (mem_iUnion₂.2 ⟨pq, h, Or.inr ⟨x - pq.1.2,
    mem_closedBall_zero_iff.2 (not_le.1 hlt).le, ?_⟩⟩)
  subst hi
  simp

/-- The second line of a torus stays off the lattice. -/
theorem secondLine_notMem_gaussLattice (s : ℝ) :
    -(1 + Complex.I) / 2 + (s : ℂ) * Complex.I ∉ gaussLattice := fun h => by
  obtain ⟨⟨m, hm⟩, -⟩ := mem_gaussLattice.1 h
  have h2 : (2 : ℝ) * m = -1 := by
    have : (-(1 + Complex.I) / 2 + (s : ℂ) * Complex.I).re = -(1 / 2) := by simp; norm_num
    linarith [hm.symm.trans this]
  have : (2 * m : ℤ) = -1 := by exact_mod_cast h2
  omega

variable [IsManifold J ∞ M]

/-- **A null second line at a low level kills the meridian of a stage.**  Let `R` be a torus of
which the levels near `w₀` meet the discs only over the point `0`, there in the disc `i`, and miss
what tubing changes.  If its second line at level `w₀` is null-homotopic off `X` and the stages,
then the small loops round stage `i` about `R (0, w₀)` die there. -/
theorem exists_hasNullMeridianAt_of_torus {X : Set M} (hXc : IsClosed X) {i : ι}
    {R : ℂ × ℂ → M} (hR : IsTube J gaussLattice R) (hRX : ∀ p, R p ∉ X) {w₀ : ℂ}
    (hlow : ∀ᶠ w in 𝓝 w₀, (∀ z, R (z, w) ∈ T.support → z ∈ gaussLattice) ∧
      R (0, w) ∈ T.disc i ∧ ∀ z, R (z, w) ∉ T.stagedPart)
    {v : C(Circle, ↥((J.interior M \ X) \ ⋃ j, T.stage j))}
    (hv : ∀ s : ℝ, (v (Circle.exp (2 * Real.pi * s)) : M) =
      R (-(1 + Complex.I) / 2 + (s : ℂ) * Complex.I, w₀))
    (hnull : v.Nullhomotopic) :
    ∃ y ∈ T.stage i \ X, HasNullMeridianAt (J.interior M \ X) (⋃ j, T.stage j) y := by
  obtain ⟨hsupp, hdisc, hstaged⟩ := hlow.self_of_nhds
  refine ⟨R (0, w₀), ⟨T.mem_stage_of_mem_disc hdisc (hstaged 0), hRX _⟩, ?_⟩
  obtain ⟨e, hp, -, he⟩ := exists_openPartialHomeomorph isOpen_univ hR.contMDiff.contMDiffOn
    (mem_univ ((0 : ℂ), w₀)) (hR.bijective_mfderiv _) (hR.mem_interior _)
  obtain ⟨O, hO, hOo, hwO⟩ := _root_.eventually_nhds_iff.1 hlow
  set e' := (OpenPartialHomeomorph.ofSet (ball (0 : ℂ) 1 ×ˢ O) (isOpen_ball.prod hOo)).trans e
  have hplane : ∀ q ∈ e'.source, e' q ∈ ⋃ j, T.stage j ↔ q.1 = 0 := by
    rintro ⟨z, w⟩ ⟨⟨hz, hw⟩, hq⟩
    show e (z, w) ∈ _ ↔ z = 0
    rw [he hq]
    obtain ⟨h1, h2, h3⟩ := hO w hw
    refine ⟨fun hC => ?_, fun h0 => ?_⟩
    · by_contra h0
      linarith [one_le_norm_of_mem_gaussLattice (h1 z (T.mem_support_of_mem_stage hC (h3 z))) h0,
        mem_ball_zero_iff.1 hz]
    · subst h0
      exact mem_iUnion.2 ⟨i, T.mem_stage_of_mem_disc h2 (h3 0)⟩
  have h0 : ((0 : ℂ), w₀) ∈ e'.source := ⟨⟨mem_ball_self one_pos, hwO⟩, hp⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 e'.open_source _ h0
  set r := min (δ / 2) (1 / 4)
  have hr : 0 < r := lt_min (half_pos hδ) (by norm_num)
  have hW : IsOpen (J.interior M \ X) := (J.isOpen_interior (n := ∞) (by simp)).sdiff hXc
  have hsub : ∀ a : ℂ, ‖a‖ ≤ r → (a, w₀) ∈ e'.source ∧ e' (a, w₀) ∈ J.interior M \ X := fun a ha => by
    have hs : (a, w₀) ∈ e'.source := hball (by
      rw [mem_ball, dist_eq_norm, Prod.norm_def]
      simp [(ha.trans (min_le_left _ _)).trans_lt (half_lt_self hδ)])
    refine ⟨hs, ?_⟩
    show e (a, w₀) ∈ _
    rw [he hs.2]
    exact ⟨hR.mem_interior _, hRX _⟩
  -- the puncture loop of the torus at level `w₀`
  classical
  have hgood : ∀ z ∈ puncturedPlane r, R (z, w₀) ∈ (J.interior M \ X) \ ⋃ j, T.stage j :=
    fun z hz => ⟨⟨hR.mem_interior _, hRX _⟩, fun hC => by
      have h := hz z (hsupp z (T.mem_support_of_mem_stage hC (hstaged z)))
      simp at h
      linarith⟩
  set f : ℂ → ↥((J.interior M \ X) \ ⋃ j, T.stage j) := fun z =>
    if hz : z ∈ puncturedPlane r then ⟨R (z, w₀), hgood z hz⟩ else v 1
  have hf : ∀ z, z ∈ puncturedPlane r → (f z : M) = R (z, w₀) := fun z hz => by simp [f, hz]
  have hfc : ContinuousOn f (puncturedPlane r) := by
    rw [continuousOn_iff_continuous_domRestrict, IsInducing.subtypeVal.continuous_iff]
    exact (hR.contMDiff.continuous.comp (by fun_prop :
      Continuous fun z : puncturedPlane r => ((z : ℂ), w₀))).congr fun z => (hf z.1 z.2).symm
  have hcircle : ∀ u : Circle, (r : ℂ) * u ∈ puncturedPlane r := fun u => by
    refine mem_puncturedPlane (min_le_right _ _) ?_ ?_ <;>
      rw [norm_mul, norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg hr.le]
    linarith [min_le_right (δ / 2) (1 / 4 : ℝ)]
  let circ : C(Circle, ↥((J.interior M \ X) \ ⋃ j, T.stage j)) :=
    ⟨fun u => f ((r : ℂ) * u), hfc.comp_continuous (by fun_prop) hcircle⟩
  have hper : ∀ z ∈ puncturedPlane r, ∀ l ∈ gaussLattice, f (z + l) = f z := fun z hz l hl => by
    have hz' : z + l ∈ puncturedPlane r := fun m hm => by
      simpa [sub_sub_eq_add_sub] using hz (m - l) (sub_mem hm hl)
    exact Subtype.ext (by rw [hf _ hz', hf _ hz, hR.apply_add hl])
  have hline : ∀ s : ℝ, -(1 + Complex.I) / 2 + (s : ℂ) * Complex.I ∈ puncturedPlane r := fun s l hl => by
    obtain ⟨⟨m, hm⟩, -⟩ := mem_gaussLattice.1 hl
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    have hre : (-(1 + Complex.I) / 2 + (s : ℂ) * Complex.I - l).re = -(1 / 2) - (m : ℝ) := by
      simp [hm]; norm_num
    rw [hre]
    rcases le_or_gt 0 m with h0 | h0
    · have : (0 : ℝ) ≤ m := by exact_mod_cast h0
      rw [abs_of_neg (by linarith)]; linarith [min_le_right (δ / 2) (1 / 4 : ℝ)]
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h0
      rw [abs_of_pos (by linarith)]; linarith [min_le_right (δ / 2) (1 / 4 : ℝ)]
  have hcirc : circ.Nullhomotopic := nullhomotopic_puncture hr (min_le_right _ _) hfc hper
    (fun s => Subtype.ext ((hv s).trans (hf _ (hline s)).symm))
    (fun s => by
      show f _ = f _
      congr 2) hnull
  refine (show e' (0, w₀) = R (0, w₀) from he hp) ▸
    hasNullMeridianAt_of_circle e' hplane hr hW hsub circ (fun u => ?_) hcirc
  show (f ((r : ℂ) * u) : M) = e ((r : ℂ) * u, w₀)
  rw [hf _ (hcircle u), he (hsub _ (by
    rw [norm_mul, norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg hr.le])).1.2]

end TubedDiscs

end DiscEmbedding
