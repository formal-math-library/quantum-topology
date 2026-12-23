/-
A homeomorphism of space taking one polygonal picture of a link to another.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Assembly
import Canon.Lemmas.Diagram.MoveLink
import Canon.Lemmas.Diagram.PlaneNatural
import Canon.Lemmas.Diagram.PlaneUnique
import Canon.Lemmas.FloerAnalysis.BP.CircleDiffeotopy
import Canon.Lemmas.LowDimensionalTopology.Moves.CornerShear
import Canon.Lemmas.LowDimensionalTopology.Moves.RoundedPolygon
import Canon.Lemmas.LowDimensionalTopology.Tower.Unsplit
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Reidemeister.Regular

/-!
# Polygonal pictures of equivalent links differ by a homeomorphism of space

Rounding the corners of an embedded polygon is done by a homeomorphism of small support, and
isotopic links differ by one of compact support.  So the polygons of two pictures of equivalent
links differ by a homeomorphism that moves a bounded set.  No bound is claimed.

## Main results

* `LowDimensionalTopology.exists_homeomorph_polyCurve_eq_roundedCurve`: rounding by a homeomorphism.
* `LowDimensionalTopology.exists_diffeotopy_apply_of_isotopicB`,
  `LowDimensionalTopology.exists_homeomorph_apply_of_isotopicB`: isotopic links.
* `LowDimensionalTopology.IsRoundingOf.exists_isRoundedIsotopic`: roundings that are diagrams of equivalent
  links are isotopic after renumbering.
* `LowDimensionalTopology.IsRoundedIsotopic.exists_homeomorph_isImage`: polygons with isotopic roundings.
* `LowDimensionalTopology.exists_homeomorph_isImage_of_pictures`: the same for pictures a few moves away from
  the diagrams, in the form the assembly of the tower bound uses.
-/

open Set Diagram Reidemeister
open scoped Manifold ContDiff

noncomputable section

namespace LowDimensionalTopology

variable {k m : ℕ}

/-- Near a vertex there are only the two edges at it. -/
theorem exists_radius_of_isEmbedded [NeZero m]
    {v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)} (hv : IsEmbedded (cyclicNext (Fin k) m) v) :
    ∃ r > 0, (∀ a b, a ≠ b → 4 * r ≤ ‖v a - v b‖) ∧
      ∀ a b, ∀ s ∈ Icc (0 : ℝ) 1, ‖edgePoint (cyclicNext (Fin k) m) v b s - v a‖ < 2 * r →
        b = a ∧ s < 1 ∨ cyclicNext (Fin k) m b = a ∧ 0 < s := by
  set next := cyclicNext (Fin k) m with hnext
  have h1 : ∀ p : (Fin k × ZMod m) × (Fin k × ZMod m), ∃ r > 0,
      (p.1 ≠ p.2 → 4 * r ≤ ‖v p.1 - v p.2‖) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ‖edgePoint next v p.2 s - v p.1‖ < 2 * r →
        p.2 = p.1 ∧ s < 1 ∨ next p.2 = p.1 ∧ 0 < s := by
    rintro ⟨a, b⟩
    have hinj : ∀ c d, v c = v d → c = d := fun c d h =>
      (hv c d 0 ⟨le_rfl, zero_lt_one⟩ 0 ⟨le_rfl, zero_lt_one⟩
        (by rw [edgePoint_zero, edgePoint_zero, h])).1
    have hd : 0 < if a = b then 1 else ‖v a - v b‖ := by
      split
      · exact one_pos
      · exact norm_pos_iff.2 (sub_ne_zero.2 fun h => ‹¬a = b› (hinj _ _ h))
    have he : 0 < ‖v (next b) - v b‖ := norm_pos_iff.2 (sub_ne_zero.2 (hv.ne_next b).symm)
    by_cases h : b = a ∨ next b = a
    · refine ⟨min (if a = b then 1 else ‖v a - v b‖) ‖v (next b) - v b‖ / 4, by positivity,
        fun hab => ?_, fun s hs hlt => ?_⟩
      · rw [if_neg hab]
        linarith [min_le_left ‖v a - v b‖ ‖v (next b) - v b‖]
      · have hle := min_le_right (if a = b then 1 else ‖v a - v b‖) ‖v (next b) - v b‖
        rcases h with h | h
        · refine Or.inl ⟨h, lt_of_le_of_ne hs.2 fun hs1 => ?_⟩
          subst h
          simp only [hs1, edgePoint_one] at hlt hle
          linarith
        · refine Or.inr ⟨h, lt_of_le_of_ne hs.1 fun hs0 => ?_⟩
          subst h
          simp only [← hs0, edgePoint_zero] at hlt
          rw [norm_sub_rev] at hlt
          linarith
    · obtain ⟨hba, hnb⟩ := not_or.1 h
      have hnot : v a ∉ segment ℝ (v b) (v (next b)) := by
        intro hmem
        obtain ⟨s, hs, hse⟩ := exists_edgePoint_of_mem_segment next v b hmem
        rcases hs.2.eq_or_lt with h1 | h1
        · rw [h1, edgePoint_one] at hse
          exact hnb (hinj _ _ hse)
        · exact hba (hv b a s ⟨hs.1, h1⟩ 0 ⟨le_rfl, zero_lt_one⟩
            (hse.trans (edgePoint_zero next v a).symm)).1
      have hcl : IsClosed (segment ℝ (v b) (v (next b))) := by
        rw [segment_eq_image]
        exact (isCompact_Icc.image (by fun_prop)).isClosed
      obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl _ hnot
      refine ⟨min (if a = b then 1 else ‖v a - v b‖) ρ / 4, by positivity, fun hab => ?_,
        fun s hs hlt => ?_⟩
      · rw [if_neg hab]
        linarith [min_le_left ‖v a - v b‖ ρ]
      · refine absurd (edgePoint_mem_segment next v b hs) (hball ?_)
        rw [Metric.mem_ball, dist_eq_norm]
        linarith [min_le_right (if a = b then 1 else ‖v a - v b‖) ρ]
  choose r hr hsep hnear using h1
  have hne : ∀ p : (Fin k × ZMod m) × (Fin k × ZMod m), ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0),
      t ≤ r p := fun p => Filter.eventually_of_mem (Ioc_mem_nhdsGT (hr p)) fun t ht => ht.2
  obtain ⟨t, ht, ht0⟩ :=
    ((Filter.eventually_all.2 hne).and self_mem_nhdsWithin).exists
  refine ⟨t, ht0, fun a b hab => ?_, fun a b s hs hlt => hnear (a, b) s hs ?_⟩
  · exact le_trans (by linarith [ht (a, b)]) (hsep (a, b) hab)
  · exact hlt.trans_le (by linarith [ht (a, b)])

/-- **Rounding by a homeomorphism.**  For small `ε` a homeomorphism of space that moves a bounded
set takes embedded polygons onto the polygons rounded at scale `ε`, parameter by parameter. -/
theorem exists_homeomorph_polyCurve_eq_roundedCurve [NeZero m]
    {v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)} (hv : IsEmbedded (cyclicNext (Fin k) m) v) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      ∃ H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
        Bornology.IsBounded {p | H p ≠ p} ∧
          ∀ i x, H (polyCurve v i x) = roundedCurve ε v i x := by
  set next := cyclicNext (Fin k) m with hnext
  obtain ⟨r, hr, hsep, hnear⟩ := exists_radius_of_isEmbedded hv
  set prev : Fin k × ZMod m → Fin k × ZMod m := fun a => (a.1, a.2 - 1) with hprev
  have hnp : ∀ a, next (prev a) = a := fun a => by simp [hnext, hprev, cyclicNext]
  have hfold := ((isEmbedded_iff (cyclicNext_injective _ m) v).1 hv).2.2
  have hcorner : ∀ a, ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      ∃ H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
        (∀ p, 2 * r ≤ ‖p - v a‖ → H p = p) ∧
          ∀ x : ℝ, H (v a + x • (v a - v (prev a)) +
              max x 0 • ((v (next a) - v a) - (v a - v (prev a)))) =
            cornerArc ε (v a) (v a - v (prev a)) (v (next a) - v a) x := by
    intro a
    refine exists_corner_homeomorph (v a)
      (sub_ne_zero.2 fun h => hv.ne_next (prev a) (by rw [hnp]; exact h.symm))
      (sub_ne_zero.2 (hv.ne_next a).symm) (fun h => ?_) hr
    have h' := hfold (prev a)
    rw [← hnext, hnp] at h'
    apply h'
    rw [show v (prev a) - v a = -(v a - v (prev a)) by abel, smul_neg, h, neg_neg, norm_neg]
  choose e he hH using hcorner
  set M := ∑ a, ‖v (next a) - v a‖ with hM
  have hedge : ∀ a, ‖v (next a) - v a‖ ≤ M := fun a =>
    Finset.single_le_sum (f := fun a => ‖v (next a) - v a‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ a)
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), ∀ a, t < e a :=
    Filter.eventually_all.2 fun a =>
      Filter.eventually_of_mem (Ioo_mem_nhdsGT (he a)) fun t ht => ht.2
  obtain ⟨δ, hδe, hδ⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨min δ (min (r / (M + 1)) (1 / 2)), lt_min hδ (lt_min
    (div_pos hr (by positivity)) (by norm_num)), fun ε hε => ?_⟩
  obtain ⟨hε0, hεlt⟩ := hε
  obtain ⟨hεδ, hεlt⟩ := lt_min_iff.1 hεlt
  obtain ⟨hεr, hε2⟩ := lt_min_iff.1 hεlt
  rw [lt_div_iff₀ (by positivity)] at hεr
  choose Ha hout hin using fun a => hH a ε ⟨hε0, hεδ.trans (hδe a)⟩
  obtain ⟨G, hG, hGid⟩ := exists_homeomorph_forall_apply Ha
    (B := fun a => Metric.ball (v a) (2 * r))
    (fun a p hp => hout a p (by rwa [Metric.mem_ball, dist_eq_norm, not_lt] at hp))
    fun a b hab => Metric.ball_disjoint_ball (by
      rw [dist_eq_norm]; linarith [hsep a b hab])
  refine ⟨G, ?_, fun i x => ?_⟩
  · refine ((Bornology.isBounded_iUnion).2 fun a => (Metric.isBounded_ball (x := v a)
      (r := 2 * r))).subset fun p hp => ?_
    by_contra h
    exact hp (hGid p fun a ha => h (mem_iUnion.2 ⟨a, ha⟩))
  have hround := abs_le.1 (abs_sub_round x)
  rcases le_or_gt ε |x - round x| with hx | hx
  · -- away from the vertices nothing moves
    rw [roundedCurve_eq_polyCurve hε0 v i hx]
    by_cases hball : ∀ a, polyCurve v i x ∉ Metric.ball (v a) (2 * r)
    · exact hGid _ hball
    obtain ⟨a, ha⟩ := not_forall_not.1 hball
    rw [hG a _ ha]
    rw [Metric.mem_ball, dist_eq_norm, polyCurve_eq_edgePoint] at ha
    rw [polyCurve_eq_edgePoint]
    have hs : Int.fract x ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
    have hfr : ε ≤ Int.fract x ∧ ε ≤ 1 - Int.fract x := by
      rw [← le_min_iff, ← abs_sub_round_eq_min]
      exact hx
    rcases hnear a _ _ hs ha with ⟨hb, -⟩ | ⟨hb, -⟩
    · rw [hb]
      have h2 := hin a (Int.fract x)
      rw [cornerArc_of_ge hε0 hfr.1, max_eq_left (Int.fract_nonneg x)] at h2
      rw [edgePoint_eq_add]
      convert h2 using 2
      module
    · have hb' : (i, ((⌊x⌋ : ℤ) : ZMod m)) = prev a := by
        rw [← hb]; simp [hprev, cyclicNext]
      rw [hb'] at ha ⊢
      have h2 := hin a (Int.fract x - 1)
      rw [cornerArc_of_le hε0 (by linarith [hfr.2]),
        max_eq_right (by linarith [Int.fract_lt_one x]), zero_smul, add_zero] at h2
      rw [edgePoint_eq_add', ← hnext, hnp]
      convert h2 using 2 <;> module
  · -- at the nearest vertex the corner is rounded
    set a : Fin k × ZMod m := (i, ((round x : ℤ) : ZMod m)) with ha
    have hn : next a = (i, ((round x + 1 : ℤ) : ZMod m)) := by simp [hnext, ha, cyclicNext]
    have hp : prev a = (i, ((round x - 1 : ℤ) : ZMod m)) := by simp [hprev, ha]
    have hpt : polyCurve v i x = v a + (x - round x) • (v a - v (prev a)) +
        max (x - round x) 0 • ((v (next a) - v a) - (v a - v (prev a))) := by
      rcases le_total 0 (x - round x) with h | h
      · have e1 := polyCurve_intCast_add v i (round x) (s := x - round x) ⟨h, by linarith⟩
        rw [add_sub_cancel, edgePoint_eq_add] at e1
        rw [e1, max_eq_left h, ← hnext, ← ha]
        module
      · have e1 := polyCurve_intCast_add v i (round x - 1) (s := x - round x + 1)
          ⟨by linarith, by linarith⟩
        rw [show ((round x - 1 : ℤ) : ℝ) + (x - round x + 1) = x by push_cast; ring,
          edgePoint_eq_add', ← hp, ← hnext, hnp] at e1
        rw [e1, max_eq_right h, zero_smul, add_zero]
        module
    have hball : polyCurve v i x ∈ Metric.ball (v a) (2 * r) := by
      rw [Metric.mem_ball, dist_eq_norm, hpt]
      have h2 : ‖v a - v (prev a)‖ ≤ M := by
        have := hedge (prev a)
        rwa [hnp] at this
      have h3 := hedge a
      rcases le_total 0 (x - round x) with h | h
      · rw [abs_of_nonneg h] at hx
        rw [max_eq_left h, show v a + (x - round x) • (v a - v (prev a)) + (x - round x) •
            ((v (next a) - v a) - (v a - v (prev a))) - v a =
            (x - round x) • (v (next a) - v a) by module, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg h]
        nlinarith [norm_nonneg (v (next a) - v a)]
      · rw [abs_of_nonpos h] at hx
        rw [max_eq_right h, zero_smul, add_zero, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_nonpos h]
        nlinarith [norm_nonneg (v a - v (prev a))]
    rw [hG a _ hball, hpt, hin a, roundedCurve, ← ha, ← hn, ← hp]

/-- **Isotopic links are carried into each other by an isotopy of space.**  It is smooth with its
inverses, starts at the identity and moves a bounded set only. -/
theorem exists_diffeotopy_apply_of_isotopicB
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (h : L.IsotopicB L') :
    ∃ D D' : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => D p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => D' p.1 p.2) ∧
      (∀ u x, D' u (D u x) = x) ∧ (∀ u x, D u (D' u x) = x) ∧ (∀ x, D 0 x = x) ∧
      Bornology.IsBounded {p | D 1 p ≠ p} ∧ ∀ i t, D 1 (L i t) = L' i t := by
  obtain ⟨F, hF, rfl, rfl⟩ := h
  have hsm : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F (Real.smoothTransition p.1) i p.2 := fun i => by
    have h1 := hF i
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h1
    exact (contMDiff_iff_contDiff.1 h1).comp
      ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  have hlift : ∀ t i, ∃ g : Circle → EuclideanSpace ℝ (Fin 3),
      ∀ θ, g (Circle.exp θ) = F (Real.smoothTransition t) i θ := fun t i => by
    refine ⟨fun u => F (Real.smoothTransition t) i (Classical.choose (Circle.exp_surjective u)),
      fun θ => ?_⟩
    obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1
      (Classical.choose_spec (Circle.exp_surjective (Circle.exp θ)))
    dsimp only
    rw [hj]
    exact ((F _).periodic i).int_mul j θ
  choose g hg using hlift
  have hsheet : ∀ i, FloerAnalysis.BP.sheet (fun t => g t i) =
      fun p : ℝ × ℝ => F (Real.smoothTransition p.1) i p.2 := fun i => funext fun p => hg _ _ _
  set K : Set (EuclideanSpace ℝ (Fin 3)) :=
    ⋃ i, (fun p : ℝ × ℝ => F p.1 i p.2) '' (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi)) with hK
  have hKc : IsCompact K := isCompact_iUnion fun i =>
    (isCompact_Icc.prod isCompact_Icc).image (hF i).continuous
  obtain ⟨R, hR⟩ := hKc.isBounded.subset_ball 0
  obtain ⟨D, hD, hD', hD0, hfix, hcarry⟩ := FloerAnalysis.BP.exists_diffeotopy_of_movingCircles
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (F := fun i t => g t i)
    (A := (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R)ᶜ) (L := Metric.closedBall 0 R)
    Metric.isOpen_ball.isClosed_compl (isCompact_closedBall _ _)
    (by rw [compl_compl]; exact Metric.ball_subset_closedBall)
    (fun i => by rw [hsheet]; exact (hsm i).contMDiff)
    (fun i t θ => by
      rw [show (fun θ' => FloerAnalysis.BP.sheet (fun t => g t i) (t, θ')) =
        F (Real.smoothTransition t) i from funext fun θ' => hg _ _ _]
      intro h0
      exact (F (Real.smoothTransition t)).mfderiv_ne_zero i θ
        (ContinuousLinearMap.ext_ring h0))
    (fun t i j u w huw => by
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
      obtain ⟨θ', rfl⟩ := Circle.exp_surjective w
      rw [hg, hg] at huw
      obtain ⟨hij, l, hl⟩ := (F _).injective huw
      exact ⟨hij, Circle.exp_eq_exp.2 ⟨l, by linarith⟩⟩)
    fun i t u hmem => by
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
      obtain ⟨l, hl, e⟩ := ((F (Real.smoothTransition t)).periodic i).exists_mem_Ico₀
        Real.two_pi_pos θ
      exact hmem (hR (mem_iUnion.2 ⟨i, (Real.smoothTransition t, l),
        ⟨⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩, Ico_subset_Icc_self hl⟩,
        by rw [hg]; exact e.symm⟩))
  refine ⟨fun s x => D s x, fun s x => (D s).symm x, ?_, ?_, fun s x => (D s).symm_apply_apply x,
    fun s x => (D s).apply_symm_apply x, hD0,
    (Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin 3))) (r := R)).subset fun p hp =>
      by_contra fun h => hp (hfix 1 p h), fun i t => ?_⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hD
    exact contMDiff_iff_contDiff.1 hD
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hD'
    exact contMDiff_iff_contDiff.1 hD'
  have h1 := hcarry i 1 (Circle.exp t)
  rw [hg, hg, Real.smoothTransition.zero_of_nonpos le_rfl,
    Real.smoothTransition.one_of_one_le le_rfl, Real.smoothTransition.one_of_one_le le_rfl] at h1
  exact h1

/-- **Isotopic links.**  A homeomorphism of space that moves a bounded set takes a link onto an
isotopic one, parameter by parameter. -/
theorem exists_homeomorph_apply_of_isotopicB
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (h : L.IsotopicB L') :
    ∃ H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      Bornology.IsBounded {p | H p ≠ p} ∧ ∀ i t, H (L i t) = L' i t := by
  obtain ⟨D, D', hD, hD', hl, hr, -, hb, hL⟩ := exists_diffeotopy_apply_of_isotopicB h
  exact ⟨{ toFun := D 1, invFun := D' 1, left_inv := hl 1, right_inv := hr 1
           continuous_toFun := hD.continuous.comp (Continuous.prodMk_right 1)
           continuous_invFun := hD'.continuous.comp (Continuous.prodMk_right 1) }, hb, hL⟩

/-- Plane isotopic diagrams are diagrams of equivalent links. -/
theorem equivalent_of_planeIsotopic {D D' : PlaneDiagram k}
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (hL : D.IsDiagramOf L) (hL' : D'.IsProjectionOf L') (h : D.PlaneIsotopic D') :
    L.Equivalent L' :=
  PlaneDiagram.ReidemeisterEquivalent.equivalent (Relation.EqvGen.rel _ _ (Or.inl h)) hL
    ⟨L', Knot.Link.IsotopicB.refl L', hL'⟩

/-- Diagrams joined by moves are Reidemeister equivalent. -/
theorem JoinedWithin.reidemeisterEquivalent {b : ℕ} {A E : PlaneDiagram k}
    (h : JoinedWithin b A E) : A.ReidemeisterEquivalent E := by
  obtain ⟨l, -, G, rfl, hG, hlast⟩ := h
  refine Relation.EqvGen.trans _ _ _ ?_ (Relation.EqvGen.rel _ _ (Or.inl hlast))
  refine Fin.induction (motive := fun i => (G 0).ReidemeisterEquivalent (G i))
    (Relation.EqvGen.refl _) (fun i ih => ?_) (Fin.last l)
  obtain ⟨P, Q, hP, hPQ, hQ⟩ := hG i
  exact ((ih.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl hP))).trans _ _ _
    (Relation.EqvGen.rel _ _ (Or.inr hPQ))).trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl hQ))

/-- Polygons with permuted components have the rounding with permuted components. -/
theorem IsRoundingOf.reindex {E : PlaneDiagram k}
    {v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)} (h : IsRoundingOf E v)
    (σ : Equiv.Perm (Fin k)) : IsRoundingOf E fun p => v (σ p.1, p.2) := by
  obtain ⟨ε₀, hε₀, h⟩ := h
  refine ⟨ε₀, hε₀, fun ε hε => ?_⟩
  obtain ⟨L, D, hL, hD, hED⟩ := h ε hε
  exact ⟨L.reindex σ, D.reindex σ, fun i t => hL (σ i) t, hD.reindex σ,
    hED.trans (PlaneDiagram.planeIsotopic_reindex D σ)⟩

/-- For arbitrarily small scales the roundings of the polygons are isotopic links, component by
component. -/
def IsRoundedIsotopic {m' : ℕ} (v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3))
    (w : Fin k × ZMod m' → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0),
    ∃ L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k,
      (∀ i t, L i t = roundedCurve ε v i (t * (m / (2 * Real.pi)))) ∧
      (∀ i t, L' i t = roundedCurve ε w i (t * (m' / (2 * Real.pi)))) ∧ L.IsotopicB L'

/-- Sublinks of polygons with isotopic roundings have isotopic roundings. -/
theorem IsRoundedIsotopic.sublink {m' l : ℕ} {v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)}
    {w : Fin k × ZMod m' → EuclideanSpace ℝ (Fin 3)} (h : IsRoundedIsotopic v w)
    (ρ : Fin l ↪ Fin k) :
    IsRoundedIsotopic (fun a : Fin l × ZMod m => v (ρ a.1, a.2))
      fun a : Fin l × ZMod m' => w (ρ a.1, a.2) :=
  h.mono fun _ ⟨L, L', hL, hL', hiso⟩ => ⟨L.sublink ρ, L'.sublink ρ, fun i t => hL (ρ i) t,
    fun i t => hL' (ρ i) t, hiso.sublink ρ⟩

/-- **Roundings of pictures of equivalent links.**  If the diagrams `E` and `E'` of equivalent
links are roundings of the polygons `v` and `w`, then, the components of `v` renumbered suitably,
the roundings of `v` and `w` are isotopic at arbitrarily small scales. -/
theorem IsRoundingOf.exists_isRoundedIsotopic {m' : ℕ}
    {v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)}
    {w : Fin k × ZMod m' → EuclideanSpace ℝ (Fin 3)} {E E' : PlaneDiagram k}
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (hE : IsRoundingOf E v) (hE' : IsRoundingOf E' w)
    (hL : E.IsDiagramOf L) (hL' : E'.IsDiagramOf L') (h : L.Equivalent L') :
    ∃ σ : Equiv.Perm (Fin k), IsRoundedIsotopic (fun p => v (σ p.1, p.2)) w := by
  obtain ⟨ε₁, hε₁, h₁⟩ := hE
  obtain ⟨ε₂, hε₂, h₂⟩ := hE'
  by_contra hne
  push Not at hne
  obtain ⟨ε, hε, hno⟩ :=
    ((Filter.eventually_of_mem (Ioo_mem_nhdsGT (lt_min hε₁ hε₂)) fun _ h => h).and
      (Filter.eventually_all.2 fun σ => Filter.not_frequently.1 (hne σ))).exists
  obtain ⟨M, D, hM, hD, hED⟩ := h₁ ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  obtain ⟨M', D', hM', hD', hED'⟩ := h₂ ε ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩
  obtain ⟨σ, hσ⟩ := ((equivalent_of_planeIsotopic hL hD hED).symm.trans h).trans
    (equivalent_of_planeIsotopic hL' hD' hED')
  exact hno σ ⟨M.reindex σ, M', fun i t => hM (σ i) t, hM', hσ⟩

/-- **Polygons with isotopic roundings.**  A homeomorphism of space that moves a bounded set takes
embedded polygons onto polygons with isotopic roundings, keeping the directions. -/
theorem IsRoundedIsotopic.exists_homeomorph_isImage [NeZero m] {m' : ℕ} [NeZero m']
    {v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)}
    {w : Fin k × ZMod m' → EuclideanSpace ℝ (Fin 3)} (h : IsRoundedIsotopic v w)
    (hv : IsEmbedded (cyclicNext (Fin k) m) v) (hw : IsEmbedded (cyclicNext (Fin k) m') w) :
    ∃ H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      Bornology.IsBounded {p | H p ≠ p} ∧ Tower.IsImage H v w := by
  obtain ⟨ε₃, hε₃, h₃⟩ := exists_homeomorph_polyCurve_eq_roundedCurve hv
  obtain ⟨ε₄, hε₄, h₄⟩ := exists_homeomorph_polyCurve_eq_roundedCurve hw
  obtain ⟨ε, ⟨M, M', hM, hM', hσ⟩, hε⟩ :=
    (h.and_eventually
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT (lt_min hε₃ hε₄)) fun _ h => h)).exists
  obtain ⟨P, hPb, hP⟩ := h₃ ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  obtain ⟨Q, hQb, hQ⟩ := h₄ ε ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩
  obtain ⟨G, hGb, hG⟩ := exists_homeomorph_apply_of_isotopicB hσ
  refine ⟨P.trans (G.trans Q.symm), ((hPb.union hGb).union hQb).subset fun p hp => ?_,
    fun i => ⟨fun t => t * (m / m'), by fun_prop, ?_, fun t => ?_, fun t => ?_⟩⟩
  · by_contra hn
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hn
    exact hp (by simp only [Homeomorph.trans_apply, hn.1.1, hn.1.2]
                 exact Q.symm_apply_eq.2 hn.2.symm)
  · intro s t hst
    exact mul_lt_mul_of_pos_right hst (by
      have := Nat.pos_of_ne_zero (NeZero.ne m)
      have := Nat.pos_of_ne_zero (NeZero.ne m')
      positivity)
  · have : (m' : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m')
    field_simp
  · have : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
    have : (m' : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m')
    show polyCurve w i t = Q.symm (G (P (polyCurve v i (t * (m / m')))))
    set s := t * (2 * Real.pi / m') with hs
    rw [hP, show t * ((m : ℝ) / m') = s * (m / (2 * Real.pi)) by rw [hs]; field_simp, ← hM,
      hG, hM', Homeomorph.eq_symm_apply, hQ,
      show s * ((m' : ℝ) / (2 * Real.pi)) = t by rw [hs]; field_simp]

/-- Regular polygons with permuted components are regular. -/
theorem regular_permute {v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)}
    (hv : Regular (cyclicNext (Fin k) m) v) (σ : Equiv.Perm (Fin k)) :
    Regular (cyclicNext (Fin k) m) fun a => v (σ a.1, a.2) := by
  have hinj : ∀ a b : Fin k × ZMod m, (σ a.1, a.2) = (σ b.1, b.2) → a = b := fun a b h =>
    Prod.ext (σ.injective (congrArg Prod.fst h)) (congrArg Prod.snd h :)
  refine ⟨fun a b s hs t ht h => ?_, fun a b c s hs t ht u hu h h' => ?_⟩
  · rcases hv.pair (σ a.1, a.2) (σ b.1, b.2) s hs t ht h with ⟨hab, hst⟩ | h1
    · exact Or.inl ⟨hinj _ _ hab, hst⟩
    · exact Or.inr h1
  · rcases hv.triple (σ a.1, a.2) (σ b.1, b.2) (σ c.1, c.2) s hs t ht u hu h h' with h1 | h1 | h1
    · exact Or.inl (hinj _ _ h1)
    · exact Or.inr (Or.inl (hinj _ _ h1))
    · exact Or.inr (Or.inr (hinj _ _ h1))

/-- **Polygonal pictures of diagrams of equivalent links.**  Diagrams `A`, `A'` of equivalent
links are joined by moves to roundings of `v`, `w`; then a homeomorphism of space that moves a
bounded set takes `v`, with its components renumbered, onto `w`, and the renumbered polygons are
as good a picture. -/
theorem exists_homeomorph_isImage_of_pictures [NeZero m] {m' : ℕ} [NeZero m'] {b b' : ℕ}
    {v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)}
    {w : Fin k × ZMod m' → EuclideanSpace ℝ (Fin 3)} {A A' E E' : PlaneDiagram k}
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (hv : IsEmbedded (cyclicNext (Fin k) m) v) (hreg : Regular (cyclicNext (Fin k) m) v)
    (hw : IsEmbedded (cyclicNext (Fin k) m') w)
    (hE : IsRoundingOf E v) (hE' : IsRoundingOf E' w)
    (hAE : JoinedWithin b A E) (hAE' : JoinedWithin b' A' E')
    (hL : A.IsDiagramOf L) (hL' : A'.IsDiagramOf L') (h : L.Equivalent L') :
    ∃ (σ : Equiv.Perm (Fin k)) (H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)),
      Bornology.IsBounded {p | H p ≠ p} ∧ Tower.IsImage H (fun a => v (σ a.1, a.2)) w ∧
      Regular (cyclicNext (Fin k) m) (fun a => v (σ a.1, a.2)) ∧
      IsRoundingOf E (fun a => v (σ a.1, a.2)) ∧ IsRoundedIsotopic (fun a => v (σ a.1, a.2)) w := by
  obtain ⟨τ, hτ⟩ := hAE.reidemeisterEquivalent.exists_isDiagramOf_iff
  obtain ⟨τ', hτ'⟩ := hAE'.reidemeisterEquivalent.exists_isDiagramOf_iff
  obtain ⟨σ, hσ⟩ := hE.exists_isRoundedIsotopic hE' ((hτ L).1 hL) ((hτ' L').1 hL')
    (((Knot.Link.equivalent_reindex L τ).symm.trans h).trans
      (Knot.Link.equivalent_reindex L' τ'))
  obtain ⟨H, hH, himg⟩ := hσ.exists_homeomorph_isImage
    (Tower.isEmbedded_sublink hv σ.injective) hw
  exact ⟨σ, H, hH, himg, regular_permute hreg σ, hE.reindex σ, hσ⟩

end LowDimensionalTopology
