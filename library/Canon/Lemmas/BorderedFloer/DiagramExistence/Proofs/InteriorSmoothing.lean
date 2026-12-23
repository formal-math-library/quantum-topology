/-
Homeomorphisms of compact three-manifolds made smooth on the whole interior.
-/
import Canon.Lemmas.BordismPresentation.Model.Proofs.HomeoSmoothing
import Canon.Lemmas.Topology.NullSupports
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Smoothing on the interior

A homeomorphism of compact three-manifolds with boundary which matches interior points is changed,
keeping it on the boundary and on a given closed set of interior points at which it is smooth, to
one that is a local diffeomorphism at every interior point.  The interior is covered by compact
shells; those of one parity are straightened together by motions which are the smaller the nearer
they are to the boundary.

## Main results

* `BorderedFloer.exists_homeomorph_regular_interior`
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace BorderedFloer

open Canon.Smoothing BordismPresentation

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

section Compact

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N] [T2Space M]
  {X : Type*} [PseudoMetricSpace X] {j : M → X}

omit [IsManifold (𝓡 3) ∞ M] in
/-- A homeomorphism becomes regular on a ball of a parametrisation by a motion that is small,
measured by a map to a metric space. -/
theorem exists_regular_union_small {ι : E3 → M} (hι : IsOpenEmbedding ι)
    (hιd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ι) (F : M ≃ₜ N) {P : Set M} (hP : IsClosed P)
    (hPr : P ⊆ regularSet F) {R : ℝ} (hR : R < 1) (hj : Continuous j) {η : ℝ} (hη : 0 < η) :
    ∃ T : M ≃ₜ M, (∀ p ∉ ι '' closedBall 0 1, T p = p) ∧ EqOn T id P ∧
      (∀ p, dist (j (T p)) (j p) ≤ η) ∧
      P ∪ ι '' closedBall 0 R ⊆ regularSet (T.trans F) := by
  let e := ((F.isOpenEmbedding.comp hι).toOpenPartialHomeomorph (F ∘ ι)).restrOpen
    (ball 0 1) isOpen_ball
  have hball : closedBall (0 : E3) R ⊆ ball 0 1 := closedBall_subset_ball hR
  have hPc : IsCompact (closedBall (0 : E3) 1 ∩ ι ⁻¹' P) :=
    (isCompact_closedBall _ _).inter_right (hP.preimage hι.continuous)
  obtain ⟨r, hr, hrP⟩ := hPc.exists_cthickening_subset_open (isOpen_regularSet e)
    fun y hy => (hιd y).comp (K := 𝓡 3) (P := N) (hPr hy.2)
  obtain ⟨δ, hδ, hδj⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall (0 : E3) 2).uniformContinuousOn_of_continuous
      (hj.comp hι.continuous).continuousOn) η hη
  obtain ⟨τ, ⟨D, hD, hDs, hDeq⟩, hsmall, hfix, hreg⟩ := exists_regular_near_rel handleStraightens e
    (C := closedBall 0 R) (isCompact_closedBall _ _) (fun y hy => ⟨mem_univ y, hball hy⟩)
    (lt_min (half_pos hδ) one_pos) hr fun y hy => (closedBall_subset_cthickening hy r).trans hrP
  obtain ⟨T, hTι, hT⟩ := Canon.exists_homeomorph_extend hι τ hD fun x hx => hDeq hx
  have hD1 : D ⊆ closedBall 0 1 := fun y hy => ball_subset_closedBall (hDs hy).2
  have key : ∀ y ∈ regularSet (e ∘ τ), ι y ∈ regularSet (T.trans F) := fun y hy =>
    (hιd y).of_comp_right (J := 𝓡 3) (hy.congr_of_eventuallyEq
      (Eventually.of_forall fun z => congrArg F (hTι z)))
  refine ⟨T, fun p hp => hT p fun h => hp (image_mono hD1 h), fun p hp => ?_, fun p => ?_,
    union_subset (fun p hp => ?_) ?_⟩
  · by_cases hpD : p ∈ ι '' D
    · obtain ⟨y, hy, rfl⟩ := hpD
      show T (ι y) = ι y
      rw [hTι, (hfix y ⟨hD1 hy, hp⟩).1]
    · exact hT p hpD
  · by_cases hpD : p ∈ ι '' D
    · obtain ⟨y, hy, rfl⟩ := hpD
      have h1 : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.1 (hD1 hy)
      have h2 : dist (τ y) y ≤ δ / 2 := (hsmall y).trans (min_le_left _ _)
      have h3 : dist (τ y) y ≤ 1 := (hsmall y).trans (min_le_right _ _)
      rw [hTι]
      refine (hδj (τ y) (mem_closedBall.2 ?_) y (mem_closedBall_zero_iff.2 (by linarith))
        (by linarith)).le
      linarith [dist_triangle (τ y) y 0, dist_zero_right y]
    · rw [hT p hpD, dist_self]
      exact hη.le
  · by_cases hpD : p ∈ ι '' D
    · obtain ⟨y, hy, rfl⟩ := hpD
      exact key y (hfix y ⟨hD1 hy, hp⟩).2
    · exact mem_regularSet_of_eqOn (hD.image hι.continuous).isClosed
        (fun z hz => congrArg F (hT z hz)) (hPr hp) hpD
  · rintro _ ⟨y, hy, rfl⟩
    exact key y (hreg hy)

/-- A homeomorphism becomes regular on a compact set by a small motion supported in a compact
part of a given neighbourhood. -/
theorem exists_regular_compact_small (F : M ≃ₜ N) {P : Set M} (hP : IsClosed P)
    (hPr : P ⊆ regularSet F) {C U : Set M} (hC : IsCompact C) (hU : IsOpen U) (hCU : C ⊆ U)
    (hj : Continuous j) {η : ℝ} (hη : 0 < η) :
    ∃ (T : M ≃ₜ M) (K : Set M), IsCompact K ∧ K ⊆ U ∧ (∀ p ∉ K, T p = p) ∧ EqOn T id P ∧
      (∀ p, dist (j (T p)) (j p) ≤ η) ∧ P ∪ C ⊆ regularSet (T.trans F) := by
  classical
  have hchart : ∀ x : U, ∃ ι : E3 → M, IsOpenEmbedding ι ∧
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ι ∧ ι 0 = x ∧ ι '' closedBall 0 1 ⊆ U := fun x => by
    obtain ⟨ι, hι, hιd, hι0⟩ := exists_isOpenEmbedding_apply_zero (x : M)
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1
      ((hι.continuous.tendsto' 0 x hι0).eventually (hU.mem_nhds x.2))
    have hr2 : r / 2 ≠ 0 := (half_pos hr).ne'
    let L := (ContinuousLinearEquiv.smulLeft (M₁ := E3) (R₁ := ℝ)
      (Units.mk0 (r / 2) hr2)).toDiffeomorph
    refine ⟨ι ∘ L, hι.comp L.toHomeomorph.isOpenEmbedding,
      fun y => (L.isLocalDiffeomorph y).comp (K := 𝓡 3) (P := M) (hιd (L y)), ?_, ?_⟩
    · show ι ((r / 2) • (0 : E3)) = x
      rw [smul_zero, hι0]
    · rintro _ ⟨y, hy, rfl⟩
      show ι ((r / 2) • y) ∈ U
      refine hrU (mem_ball_zero_iff.2 ?_)
      rw [norm_smul, Real.norm_of_nonneg (half_pos hr).le]
      nlinarith [mem_closedBall_zero_iff.1 hy, norm_nonneg y]
  choose ι hι hιd hι0 hιU using hchart
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover (fun x : U => ι x '' ball 0 (1 / 2))
    (fun x => (hι x).isOpenMap _ isOpen_ball)
    fun x hx => mem_iUnion.2 ⟨⟨x, hCU hx⟩, 0, mem_ball_self (by norm_num), hι0 _⟩
  set b := η / (t.card + 1) with hb
  have hb0 : 0 < b := by positivity
  have key : ∀ s : Finset U, ∃ T : M ≃ₜ M,
      (∀ p ∉ ⋃ x ∈ s, ι x '' closedBall 0 1, T p = p) ∧ EqOn T id P ∧
      (∀ p, dist (j (T p)) (j p) ≤ s.card * b) ∧
      P ∪ ⋃ x ∈ s, ι x '' closedBall 0 (1 / 2) ⊆ regularSet (T.trans F) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨.refl M, fun _ _ => rfl, fun _ _ => rfl, fun p => by simp, union_subset hPr (by simp)⟩
    | @insert a s ha ih =>
      obtain ⟨T, hTK, hTP, hTj, hT⟩ := ih
      obtain ⟨T', hT'K, hT'P, hT'j, hT'⟩ := exists_regular_union_small (hι a) (hιd a) (T.trans F)
        (hP.union (s.finite_toSet.isClosed_biUnion fun x _ =>
          ((isCompact_closedBall _ _).image (hι x).continuous).isClosed)) hT
        (show (1 / 2 : ℝ) < 1 by norm_num) hj hb0
      refine ⟨T'.trans T, fun p hp => ?_, fun p hp => ?_, fun p => ?_, ?_⟩
      · rw [Finset.set_biUnion_insert, mem_union, not_or] at hp
        show T (T' p) = p
        rw [hT'K p hp.1, hTK p hp.2]
      · exact (congrArg T (hT'P (.inl hp))).trans (hTP hp)
      · rw [Finset.card_insert_of_notMem ha, Nat.cast_succ, add_mul, one_mul]
        exact (dist_triangle _ (j (T' p)) _).trans (add_le_add (hTj _) (hT'j p))
      · rw [Finset.set_biUnion_insert, union_comm (ι a '' _), ← union_assoc]
        exact hT'
  obtain ⟨T, hTK, hTP, hTj, hT⟩ := key t
  refine ⟨T, ⋃ x ∈ t, ι x '' closedBall 0 1,
    t.isCompact_biUnion fun x _ => (isCompact_closedBall _ _).image (hι x).continuous,
    iUnion₂_subset fun x _ => hιU x, hTK, hTP, fun p => (hTj p).trans ?_,
    (union_subset_union_right P (ht.trans (iUnion₂_mono fun x _ =>
      image_mono ball_subset_closedBall))).trans hT⟩
  rw [hb, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith

end Compact

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [CompactSpace M] [T2Space M]

/-- **Smoothing on the interior.**  A homeomorphism of compact three-manifolds which matches
interior points agrees on the boundary, and on a given closed set of interior points at which it
is a local diffeomorphism, with a homeomorphism which is one at every interior point. -/
theorem exists_homeomorph_regular_interior (hdim : Module.finrank ℝ E = 3) (F : M ≃ₜ N)
    (hF : ∀ x, I.IsInteriorPoint x ↔ I.IsInteriorPoint (F x)) {P : Set M} (hP : IsClosed P)
    (hPi : ∀ x ∈ P, I.IsInteriorPoint x) (hreg : ∀ x ∈ P, IsLocalDiffeomorphAt I I ∞ F x) :
    ∃ G : M ≃ₜ N, (∀ x, x ∈ P ∨ ¬ I.IsInteriorPoint x → G x = F x) ∧
      (∀ x, I.IsInteriorPoint x ↔ I.IsInteriorPoint (G x)) ∧
      ∀ x, I.IsInteriorPoint x → IsLocalDiffeomorphAt I I ∞ G x := by
  classical
  obtain ⟨L⟩ : Nonempty (E ≃L[ℝ] E3) :=
    ⟨ContinuousLinearEquiv.ofFinrankEq (by rw [hdim, finrank_euclideanSpace_fin])⟩
  let := interiorCharts (M := M) (I := I) L
  let := interiorCharts (M := N) (I := I) L
  have : IsManifold (𝓡 3) ∞ (InteriorSpace I M) := Canon.isManifold_rechartedSpace (I := I) _ _ L
  have : IsManifold (𝓡 3) ∞ (InteriorSpace I N) := Canon.isManifold_rechartedSpace (I := I) _ _ L
  have hκe := isOpenEmbedding_interiorIncl (I := I) (M := M)
  have : T2Space (InteriorSpace I M) := hκe.isEmbedding.t2Space
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let := TopologicalSpace.metrizableSpaceMetric M
  set κ : InteriorSpace I M → M := interiorIncl I M
  -- a measure of the distance to the boundary
  obtain ⟨u, huc, hu1, hu0⟩ : ∃ u : M → ℝ, Continuous u ∧ (∀ x, u x ≤ 1) ∧
      ∀ x, 0 < u x ↔ I.IsInteriorPoint x := by
    have hop : IsOpen (I.interior M) := I.isOpen_interior (n := ∞) (by simp)
    by_cases hB : (I.interior M)ᶜ = ∅
    · exact ⟨fun _ => 1, continuous_const, fun _ => le_rfl,
        fun x => iff_of_true one_pos (compl_empty_iff.1 hB ▸ mem_univ x : x ∈ I.interior M)⟩
    · refine ⟨fun x => min 1 (infDist x (I.interior M)ᶜ),
        continuous_const.min (continuous_infDist_pt _), fun x => min_le_left _ _, fun x => ?_⟩
      rw [lt_min_iff, ← hop.isClosed_compl.notMem_iff_infDist_pos (nonempty_iff_ne_empty.2 hB)]
      exact ⟨fun h => not_not.1 h.2, fun h => ⟨one_pos, not_not.2 h⟩⟩
  set C : ℕ → Set M := fun n => {x | 1 ≤ ((n : ℝ) + 2) * u x ∧ ((n : ℝ) + 1) * u x ≤ 1}
  set U : ℕ → Set M := fun n =>
    {x | 1 < ((n : ℝ) + 5 / 2) * u x ∧ ((n : ℝ) + 1 / 2) * u x < 1}
  have hUo : ∀ n, IsOpen (U n) := fun n => (isOpen_lt continuous_const (huc.const_smul
    ((n : ℝ) + 5 / 2))).inter (isOpen_lt (huc.const_smul ((n : ℝ) + 1 / 2)) continuous_const)
  have hCU : ∀ n, C n ⊆ U n := fun n x hx => by
    obtain ⟨h1, h2⟩ := hx
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have : 0 < u x := by nlinarith
    exact ⟨by nlinarith, by nlinarith⟩
  have hCi : ∀ n, C n ⊆ range κ := fun n x hx => by
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have : 0 < u x := by nlinarith [hx.1]
    exact ⟨⟨⟨x, (hu0 x).1 this⟩⟩, rfl⟩
  have hCc : ∀ n, IsCompact (κ ⁻¹' C n) := fun n =>
    hκe.isInducing.isCompact_preimage' ((isClosed_le continuous_const
      (huc.const_smul ((n : ℝ) + 2))).inter (isClosed_le (huc.const_smul ((n : ℝ) + 1))
        continuous_const)).isCompact (hCi n)
  -- near an interior point only finitely many shells are met
  have hfin : ∀ z : InteriorSpace I M, ∃ O ∈ 𝓝 z, ∃ N : ℕ, ∀ n, N ≤ n → ∀ w ∈ O, κ w ∉ U n := by
    intro z
    have hz : 0 < u (κ z) := (hu0 _).2 z.down.2
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / u (κ z))
    refine ⟨{w | u (κ z) / 2 < u (κ w)}, (isOpen_lt continuous_const
      (huc.comp hκe.continuous)).mem_nhds (half_lt_self hz), N, fun n hn w hw h => ?_⟩
    have hw' : u (κ z) / 2 < u (κ w) := hw
    have hn' : (N : ℝ) ≤ n := Nat.cast_le.2 hn
    have hN' := (div_lt_iff₀ hz).1 hN
    nlinarith [h.2, mul_le_mul_of_nonneg_right hn' hz.le]
  have hlf : ∀ {f : ℕ → ℕ}, StrictMono f → LocallyFinite fun n => κ ⁻¹' C (f n) := fun {f} hf z => by
    obtain ⟨O, hO, N, hN⟩ := hfin z
    exact ⟨O, hO, (finite_Iio N).subset fun n ⟨w, hw, hwO⟩ =>
      lt_of_not_ge fun h => hN (f n) (h.trans (hf.id_le n)) w hwO (hCU _ hw)⟩
  -- one parity
  have stage : ∀ (r : ℕ) (G : M ≃ₜ N), (∀ x, I.IsInteriorPoint x ↔ I.IsInteriorPoint (G x)) →
      ∀ Q : Set (InteriorSpace I M), IsClosed Q →
      (∀ z ∈ Q, IsLocalDiffeomorphAt I I ∞ G (κ z)) →
      ∃ S : M ≃ₜ M, (∀ x, ¬ I.IsInteriorPoint x → S x = x) ∧
        (∀ x, I.IsInteriorPoint x ↔ I.IsInteriorPoint (S x)) ∧
        (∀ z ∈ Q, S (κ z) = κ z) ∧
        ∀ z ∈ Q ∪ ⋃ n, κ ⁻¹' C (2 * n + r), IsLocalDiffeomorphAt I I ∞ (S.trans G) (κ z) := by
    intro r G hG Q hQ hGQ
    let G₀ : InteriorSpace I M ≃ₜ InteriorSpace I N :=
      Homeomorph.ulift.trans ((G.subtype fun x => hG x).trans Homeomorph.ulift.symm)
    have hκ := isLocalDiffeomorph_interiorIncl (M := M) (I := I) L
    have hκ' := isLocalDiffeomorph_interiorIncl (M := N) (I := I) L
    have hQr : Q ⊆ regularSet G₀ := fun z hz =>
      IsLocalDiffeomorphAt.of_comp_left G₀.continuous.continuousAt (hκ' (G₀ z))
        (IsLocalDiffeomorphAt.comp I N (hκ z) (hGQ z hz))
    choose T K hK hKU hTK hTQ hTd hT using fun n : ℕ => exists_regular_compact_small G₀ hQ hQr
      (hCc (2 * n + r)) ((hUo (2 * n + r)).preimage hκe.continuous) (preimage_mono (hCU _))
      hκe.continuous (show (0 : ℝ) < 1 / (n + 1) by positivity)
    choose T' hT' hT'out using fun n =>
      Canon.exists_homeomorph_extend hκe (T n) (hK n) (hTK n)
    have hdisj : Pairwise fun m n : ℕ => Disjoint (U (2 * m + r)) (U (2 * n + r)) := by
      have : ∀ {m n : ℕ}, m + 2 ≤ n → Disjoint (U m) (U n) := fun {m n} h =>
        disjoint_left.2 fun x hm hn => by
          have h' : (m : ℝ) + 2 ≤ n := by exact_mod_cast h
          have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
          have : 0 < u x := by nlinarith [hm.1]
          nlinarith [hm.1, hn.2]
      intro m n hmn
      rcases lt_or_gt_of_ne hmn with h | h
      exacts [this (by omega), (this (by omega)).symm]
    obtain ⟨S, hSU, hSid⟩ := Topology.exists_homeomorph_of_null_supports T'
      (fun n => hUo (2 * n + r)) hdisj
      (fun n x hx => hT'out n x fun ⟨z, hz, hzx⟩ => hx (hzx ▸ hKU n hz))
      tendsto_one_div_add_atTop_nhds_zero_nat fun n x => by
        by_cases hx : x ∈ range κ
        · obtain ⟨z, rfl⟩ := hx
          rw [hT']
          exact hTd n z
        · rw [hT'out n x fun ⟨z, _, hz⟩ => hx ⟨z, hz⟩, dist_self]
          positivity
    have hUi : ∀ n, U n ⊆ range κ := fun n x hx => by
      have hn : (0 : ℝ) ≤ n := n.cast_nonneg
      have : 0 < u x := by nlinarith [hx.1]
      exact ⟨⟨⟨x, (hu0 x).1 this⟩⟩, rfl⟩
    have hbd : ∀ x, ¬ I.IsInteriorPoint x → S x = x := fun x hx =>
      hSid x fun n hn => hx (by obtain ⟨z, rfl⟩ := hUi _ hn; exact z.down.2)
    have hSi : ∀ x, I.IsInteriorPoint x ↔ I.IsInteriorPoint (S x) := fun x => by
      by_cases hx : I.IsInteriorPoint x
      · refine iff_of_true hx (by_contra fun h => h ?_)
        rwa [S.injective (hbd _ h)]
      · rw [hbd x hx]
    -- near a point outside the supports nothing moves
    have hnear : ∀ z, (∀ n, κ z ∉ U (2 * n + r)) → ∀ᶠ w in 𝓝 z, S (κ w) = κ w := by
      intro z hz
      obtain ⟨O, hO, N, hN⟩ := hfin z
      have hO' : (O ∩ ⋂ n ∈ Finset.range N, (K n)ᶜ) ∈ 𝓝 z :=
        inter_mem hO ((Finset.iInter_mem_sets _).2 fun n _ =>
          (hK n).isClosed.isOpen_compl.mem_nhds fun h => hz n (hKU n h))
      filter_upwards [hO'] with w hw
      by_cases h : ∃ n, κ w ∈ U (2 * n + r)
      · obtain ⟨n, hn⟩ := h
        rw [hSU n hn, hT', hTK n w fun hwK => ?_]
        by_cases hnN : n < N
        · exact mem_iInter₂.1 hw.2 n (Finset.mem_range.2 hnN) hwK
        · exact hN (2 * n + r) (by omega) w hw.1 hn
      · exact hSid _ (not_exists.1 h)
    have hreg' : ∀ n, ∀ z, κ z ∈ U (2 * n + r) → z ∈ regularSet ((T n).trans G₀) →
        IsLocalDiffeomorphAt I I ∞ (S.trans G) (κ z) := fun n z hz h =>
      Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hκ z)
        (IsLocalDiffeomorphAt.comp I N h (hκ' _)) (by
          filter_upwards [((hUo (2 * n + r)).preimage hκe.continuous).mem_nhds hz] with w hw
          show G (S (κ w)) = interiorIncl I N (G₀ (T n w))
          rw [hSU n hw, hT']
          rfl)
    refine ⟨S, hbd, hSi, fun z hz => ?_, fun z hz => ?_⟩
    · by_cases h : ∃ n, κ z ∈ U (2 * n + r)
      · obtain ⟨n, hn⟩ := h
        rw [hSU n hn, hT', hTQ n hz, id]
      · exact (hnear z (not_exists.1 h)).self_of_nhds
    · rcases hz with hz | hz
      · by_cases h : ∃ n, κ z ∈ U (2 * n + r)
        · obtain ⟨n, hn⟩ := h
          exact hreg' n z hn (hT n (.inl hz))
        · refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hκ z)
            (IsLocalDiffeomorphAt.comp I N (hκ z) (hGQ z hz)) ?_
          filter_upwards [hnear z (not_exists.1 h)] with w hw
          exact congrArg G hw
      · obtain ⟨n, hn⟩ := mem_iUnion.1 hz
        exact hreg' n z (hCU _ hn) (hT n (.inr hn))
  obtain ⟨S₁, hS₁b, hS₁i, hS₁P, hS₁⟩ := stage 0 F hF (κ ⁻¹' P) (hP.preimage hκe.continuous)
    fun z hz => hreg _ hz
  have hQ : IsClosed (κ ⁻¹' P ∪ ⋃ n, κ ⁻¹' C (2 * n + 0)) :=
    (hP.preimage hκe.continuous).union ((hlf fun a b h => by omega).isClosed_iUnion
      fun n => (hCc _).isClosed)
  obtain ⟨S₂, hS₂b, hS₂i, hS₂P, hS₂⟩ := stage 1 (S₁.trans F) (fun x => (hS₁i x).trans (hF _)) _ hQ
    hS₁
  refine ⟨S₂.trans (S₁.trans F), fun x hx => ?_,
    fun x => (hS₂i x).trans ((hS₁i _).trans (hF _)), fun x hx => ?_⟩
  · show F (S₁ (S₂ x)) = F x
    rcases hx with hx | hx
    · have h := hS₂P ⟨⟨x, hPi x hx⟩⟩ (.inl hx)
      have h' := hS₁P ⟨⟨x, hPi x hx⟩⟩ hx
      exact congrArg F ((congrArg S₁ h).trans h')
    · rw [hS₂b x hx, hS₁b x hx]
  · have hux : 0 < u x := (hu0 x).2 hx
    obtain ⟨n, hn⟩ : ∃ n : ℕ, x ∈ C n := by
      have h1 : (1 : ℝ) ≤ 1 / u x := (one_le_div hux).2 (hu1 x)
      refine ⟨⌊1 / u x⌋₊ - 1, ?_, ?_⟩ <;>
        rw [Nat.cast_sub (Nat.le_floor (by exact_mod_cast h1)), Nat.cast_one]
      · have := (div_lt_iff₀ hux).1 (Nat.lt_floor_add_one (1 / u x))
        linarith
      · have := (le_div_iff₀ hux).1 (Nat.floor_le (zero_le_one.trans h1))
        linarith
    refine hS₂ ⟨⟨x, hx⟩⟩ ?_
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · exact .inl (.inr (mem_iUnion.2 ⟨n / 2, by rwa [show 2 * (n / 2) + 0 = n by omega]⟩))
    · exact .inr (mem_iUnion.2 ⟨n / 2, by rwa [show 2 * (n / 2) + 1 = n by omega]⟩)

end BorderedFloer
