/-
Homeomorphisms of three-manifolds are approximated by diffeomorphisms.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.RelativeDiffeomorph
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Approximation of homeomorphisms of three-manifolds by diffeomorphisms

A homeomorphism between smooth three-manifolds, compact or not, is as near as wished, with a
bound that may tend to zero at infinity, to a diffeomorphism.  So a homeomorphism of the
complement of a closed set can be made smooth without changing its behaviour towards that set.

## Main results

* `FiniteTypeFoundations.exists_diffeomorph_dist_lt`: the approximation.
-/

open Set Filter Topology Metric TopologicalSpace
open scoped Manifold ContDiff
open Canon Canon.Smoothing

noncomputable section

namespace FiniteTypeFoundations

/-- Euclidean 3-space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M]
  [MetricSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

omit [IsManifold (𝓡 3) ∞ M] in
/-- A homeomorphism regular on a closed set becomes regular on a ball of a parametrisation after
composition with a homeomorphism supported in a larger ball, fixed on the set, which changes the
values by no more than a given bound. -/
private theorem exists_regular_ball {ι : E3 → M} (hι : IsOpenEmbedding ι)
    (hιd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ι) (G : M ≃ₜ N) {P : Set M} (hP : IsClosed P)
    (hPr : P ⊆ regularSet G) {R : ℝ} (hR : R < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : M ≃ₜ M, (∀ p ∉ range ι, T p = p) ∧ EqOn T id P ∧
      P ∪ ι '' closedBall 0 R ⊆ regularSet (T.trans G) ∧ ∀ p, dist (G (T p)) (G p) ≤ δ := by
  let e := ((G.isOpenEmbedding.comp hι).toOpenPartialHomeomorph (G ∘ ι)).restrOpen
    (ball 0 1) isOpen_ball
  obtain ⟨η, hη, hηδ⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall (0 : E3) 1).uniformContinuousOn_of_continuous
      (G.continuous.comp hι.continuous).continuousOn) δ hδ
  have hball : closedBall (0 : E3) R ⊆ ball 0 1 := closedBall_subset_ball hR
  have hPc : IsCompact (closedBall (0 : E3) 1 ∩ ι ⁻¹' P) :=
    (isCompact_closedBall _ _).inter_right (hP.preimage hι.continuous)
  obtain ⟨r, hr, hrP⟩ := hPc.exists_cthickening_subset_open (isOpen_regularSet e)
    fun y hy => (hιd y).comp (K := 𝓡 3) (P := N) (hPr hy.2)
  obtain ⟨τ, ⟨D, hD, hDs, hDeq⟩, hmove, hfix, hreg⟩ := exists_regular_near_rel handleStraightens e
    (C := closedBall 0 R) (isCompact_closedBall _ _) (fun y hy => ⟨mem_univ y, hball hy⟩)
    (half_pos hη) hr fun y hy => (closedBall_subset_cthickening hy r).trans hrP
  obtain ⟨T, hTι, hT⟩ := exists_homeomorph_extend hι τ hD fun x hx => hDeq hx
  have hD1 : D ⊆ closedBall 0 1 := fun y hy => ball_subset_closedBall (hDs hy).2
  have key : ∀ y ∈ regularSet (e ∘ τ), ι y ∈ regularSet (T.trans G) := fun y hy =>
    (hιd y).of_comp_right (J := 𝓡 3) (hy.congr_of_eventuallyEq
      (Eventually.of_forall fun z => congrArg G (hTι z)))
  refine ⟨T, fun p hp => hT p fun h => hp (image_subset_range _ _ h), fun p hp => ?_,
    union_subset (fun p hp => ?_) ?_, fun p => ?_⟩
  · by_cases hpD : p ∈ ι '' D
    · obtain ⟨y, hy, rfl⟩ := hpD
      rw [hTι, (hfix y ⟨hD1 hy, hp⟩).1, id_eq]
    · exact hT p hpD
  · by_cases hpD : p ∈ ι '' D
    · obtain ⟨y, hy, rfl⟩ := hpD
      exact key y (hfix y ⟨hD1 hy, hp⟩).2
    · exact mem_regularSet_of_eqOn (hD.image hι.continuous).isClosed
        (fun z hz => congrArg G (hT z hz)) (hPr hp) hpD
  · rintro _ ⟨y, hy, rfl⟩
    exact key y (hreg hy)
  · by_cases hpD : p ∈ ι '' D
    · obtain ⟨y, hy, rfl⟩ := hpD
      have hτy : τ y ∈ D := by
        by_contra h
        have h1 : τ y = y := τ.injective (hDeq h)
        exact h (h1.symm ▸ hy)
      rw [hTι]
      exact (hηδ _ (hD1 hτy) _ (hD1 hy) ((hmove y).trans_lt (half_lt_self hη))).le
    · rw [hT p hpD, dist_self]
      exact hδ.le

/-- A homeomorphism regular on a closed set becomes regular near a compact set after composition
with a homeomorphism supported in a given neighbourhood of it which changes the values little. -/
private theorem exists_regular_compact (G : M ≃ₜ N) {P : Set M} (hP : IsClosed P)
    (hPr : P ⊆ regularSet G) {K O : Set M} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : M ≃ₜ M, (∀ p ∉ O, T p = p) ∧ EqOn T id P ∧
      P ∪ K ⊆ regularSet (T.trans G) ∧ ∀ p, dist (G (T p)) (G p) ≤ δ := by
  classical
  have hι : ∀ x : K, ∃ ι : E3 → M, IsOpenEmbedding ι ∧ IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ι ∧
      ι 0 = x ∧ range ι ⊆ O := fun x => by
    obtain ⟨ι, h1, h2, h3⟩ := exists_isOpenEmbedding_apply_zero
      (⟨(x : M), hKO x.2⟩ : (⟨O, hO⟩ : Opens M))
    exact ⟨Subtype.val ∘ ι, hO.isOpenEmbedding_subtypeVal.comp h1, fun y =>
      (h2 y).comp (K := 𝓡 3) (P := M) ((⟨O, hO⟩ : Opens M).isLocalDiffeomorph_val _),
      congrArg Subtype.val h3, by rintro _ ⟨y, rfl⟩; exact (ι y).2⟩
  choose ι hι hιd hι0 hιO using hι
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K => ι x '' ball 0 (1 / 2))
    (fun x => (hι x).isOpenMap _ isOpen_ball)
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, 0, mem_ball_self (by norm_num), hι0 _⟩
  have key : ∀ (t : Finset K), ∀ δ > (0 : ℝ), ∃ T : M ≃ₜ M, (∀ p ∉ O, T p = p) ∧ EqOn T id P ∧
      (P ∪ ⋃ x ∈ t, ι x '' closedBall 0 (1 / 2)) ⊆ regularSet (T.trans G) ∧
      ∀ p, dist (G (T p)) (G p) ≤ δ := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro δ hδ
      exact ⟨.refl M, fun _ _ => rfl, fun _ _ => rfl,
        by rw [show ⇑((Homeomorph.refl M).trans G) = ⇑G from rfl]; simpa using hPr,
        fun p => by simpa using hδ.le⟩
    | @insert a t _ ih =>
      intro δ hδ
      obtain ⟨T, hTO, hTP, hT, hTd⟩ := ih (δ / 2) (half_pos hδ)
      obtain ⟨S, hSO, hSP, hS, hSd⟩ := exists_regular_ball (hι a) (hιd a) (T.trans G)
        (hP.union (t.finite_toSet.isClosed_biUnion fun x _ =>
          ((isCompact_closedBall _ _).image (hι x).continuous).isClosed)) hT
        (show (1 / 2 : ℝ) < 1 by norm_num) (half_pos hδ)
      refine ⟨S.trans T, fun p hp => ?_, fun p hp => ?_, ?_, fun p => ?_⟩
      · rw [Homeomorph.trans_apply, hSO p fun h => hp (hιO a h), hTO p hp]
      · rw [Homeomorph.trans_apply, show S p = p from hSP (.inl hp), hTP hp]
      · rw [Finset.set_biUnion_insert, union_comm (ι a '' _), ← union_assoc]
        exact hS
      · exact (dist_triangle _ (G (T p)) _).trans
          ((le_trans (add_le_add (hSd p : dist (G (T (S p))) (G (T p)) ≤ δ / 2) (hTd p))
            (add_halves δ).le))
  obtain ⟨T, hTO, hTP, hT, hTd⟩ := key t δ hδ
  refine ⟨T, hTO, hTP, union_subset (fun p hp => hT (.inl hp)) fun p hp => ?_, hTd⟩
  obtain ⟨x, hx, hpx⟩ := mem_iUnion₂.1 (ht hp)
  exact hT (.inr (mem_iUnion₂.2 ⟨x, hx, image_mono ball_subset_closedBall hpx⟩))

/-- One stage: the steps so far, and what the next one keeps. -/
private def IsStage (L : ℕ → Set M) (δ : ℕ → ℝ) (F : M ≃ₜ N) (G : ℕ → M ≃ₜ N) : Prop :=
  G 0 = F ∧ ∀ n, L (n + 2) ⊆ regularSet (G (n + 1)) ∧
    (∀ p, p ∈ L n ∨ p ∉ L (n + 3) → G (n + 1) p = G n p) ∧
    ∀ p, dist (G (n + 1) p) (G n p) ≤ δ n

/-- The stages exist along an exhaustion. -/
private theorem exists_isStage (F : M ≃ₜ N) {L : ℕ → Set M} (hL : ∀ n, IsCompact (L n))
    (hL1 : L 1 = ∅) (hmono : ∀ n, L n ⊆ interior (L (n + 1))) {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) :
    ∃ G, IsStage L δ F G := by
  have step : ∀ n (G : M ≃ₜ N), L (n + 1) ⊆ regularSet G → ∃ G' : M ≃ₜ N,
      L (n + 2) ⊆ regularSet G' ∧ (∀ p, p ∈ L n ∨ p ∉ L (n + 3) → G' p = G p) ∧
      ∀ p, dist (G' p) (G p) ≤ δ n := by
    intro n G hG
    obtain ⟨T, hTO, hTP, hT, hTd⟩ := exists_regular_compact G (hL (n + 1)).isClosed hG
      (K := L (n + 2) \ interior (L (n + 1))) (O := interior (L (n + 3)) \ L n)
      ((hL _).diff isOpen_interior) (isOpen_interior.sdiff (hL n).isClosed)
      (fun p hp => ⟨hmono (n + 2) hp.1, fun h => hp.2 (hmono n h)⟩) (hδ n)
    refine ⟨T.trans G, fun p hp => ?_, fun p hp => ?_, hTd⟩
    · by_cases h : p ∈ interior (L (n + 1))
      · exact hT (.inl (interior_subset h))
      · exact hT (.inr ⟨hp, h⟩)
    · exact congrArg G (hTO p fun h => hp.elim h.2 fun h' => h' (interior_subset h.1))
  choose! next h₁ h₂ h₃ using step
  let G : ℕ → M ≃ₜ N := fun n => Nat.rec F (fun k H => next k H) n
  have hreg : ∀ n, L (n + 1) ⊆ regularSet (G n) := fun n => by
    induction n with
    | zero => simp [hL1]
    | succ k ih => exact h₁ k _ ih
  exact ⟨G, rfl, fun n => ⟨h₁ n _ (hreg n), h₂ n _ (hreg n), h₃ n _ (hreg n)⟩⟩

/-- **Approximation.**  A homeomorphism of smooth three-manifolds is within any positive
continuous bound of a diffeomorphism. -/
theorem exists_diffeomorph_dist_lt [SigmaCompactSpace M] (F : M ≃ₜ N) {ε : M → ℝ}
    (hε : Continuous ε) (hε0 : ∀ p, 0 < ε p) :
    ∃ Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, ∀ p, dist (Φ p) (F p) < ε p := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E3 M
  let K : CompactExhaustion M := default
  let L : ℕ → Set M := fun n => Nat.rec ∅ (fun k _ => Nat.rec ∅ (fun j _ => K j) k) n
  have hL : ∀ n, IsCompact (L n)
    | 0 => isCompact_empty
    | 1 => isCompact_empty
    | j + 2 => K.isCompact j
  have hmono : ∀ n, L n ⊆ interior (L (n + 1))
    | 0 => empty_subset _
    | 1 => empty_subset _
    | j + 2 => K.subset_interior_succ j
  have hmono' : ∀ {a b}, a ≤ b → L a ⊆ L b := fun {a b} h =>
    monotone_nat_of_le_succ (f := L) (fun n => (hmono n).trans interior_subset) h
  have hcover : ∀ p : M, ∃ n, p ∈ interior (L n) := fun p =>
    ⟨K.find p + 3, hmono (K.find p + 2) (K.mem_find p)⟩
  have hlow : ∀ n, ∃ c > (0 : ℝ), c ≤ 1 ∧ ∀ p ∈ L n, c ≤ ε p := fun n => by
    obtain ⟨c, hc, hc'⟩ := (hL n).exists_forall_le' hε.continuousOn fun p _ => hε0 p
    exact ⟨min c 1, lt_min hc one_pos, min_le_right _ _,
      fun p hp => (min_le_left _ _).trans (hc' p hp)⟩
  choose c hc hc1 hcε using hlow
  obtain ⟨G, hG0, hG⟩ := exists_isStage F hL rfl hmono
    (δ := fun n => c (n + 3) * (1 / 2 : ℝ) ^ (n + 2)) fun n => mul_pos (hc _) (by positivity)
  -- changes start at the step `a` and are bounded by `b` times a geometric series
  have hsum : ∀ (p : M) (a : ℕ) (b : ℝ), (∀ k < a, p ∉ L (k + 3)) →
      (∀ k, p ∈ L (k + 3) → c (k + 3) ≤ b) → 0 ≤ b →
      ∀ n, dist (G n p) (F p) ≤ b * ((1 / 2 : ℝ) ^ (a + 1) - (1 / 2) ^ (max n a + 1)) := by
    intro p a b ha hb hb0 n
    induction n with
    | zero => simp [hG0]
    | succ k ih =>
      rcases lt_or_ge k a with hk | hk
      · rw [(hG k).2.1 p (.inr (ha k hk)), max_eq_right hk]
        rw [max_eq_right hk.le] at ih
        exact ih
      · rw [max_eq_left (hk.trans (Nat.le_add_right k 1))]
        rw [max_eq_left hk] at ih
        have hstep : dist (G (k + 1) p) (G k p) ≤ b * (1 / 2 : ℝ) ^ (k + 2) := by
          by_cases h : p ∈ L (k + 3)
          · exact ((hG k).2.2 p).trans (mul_le_mul_of_nonneg_right (hb k h) (by positivity))
          · rw [(hG k).2.1 p (.inr h), dist_self]
            positivity
        refine (dist_triangle _ (G k p) _).trans ((add_le_add hstep ih).trans (le_of_eq ?_))
        simp only [pow_succ]
        ring
  have hfix : ∀ {n m p}, n ≤ m → p ∈ L n → G m p = G n p := fun {n m p} h hp => by
    induction m, h using Nat.le_induction with
    | base => rfl
    | succ k hk ih => rw [(hG k).2.1 p (.inl (hmono' hk hp)), ih]
  choose ν hν using hcover
  let Φ : M → N := fun p => G (ν p) p
  have hΦ : ∀ {n p}, p ∈ L n → Φ p = G n p := fun {n p} hp => by
    rw [← hfix (le_max_left n (ν p)) hp, hfix (le_max_right n (ν p)) (interior_subset (hν p))]
  have hΦreg : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ Φ := fun p => by
    obtain ⟨n, hn⟩ : ∃ n, p ∈ interior (L (n + 1)) :=
      ⟨ν p, interior_mono (hmono' (Nat.le_succ _)) (hν p)⟩
    have hev : Φ =ᶠ[𝓝 p] G (n + 1) :=
      Filter.eventuallyEq_of_mem (isOpen_interior.mem_nhds hn) fun q hq => hΦ (interior_subset hq)
    exact ((hG n).1 (hmono' (Nat.le_succ (n + 1)) (interior_subset hn))).congr_of_eventuallyEq hev
  have hinj : Function.Injective Φ := fun p q h => by
    rw [hΦ (hmono' (le_max_left (ν p) (ν q)) (interior_subset (hν p))),
      hΦ (hmono' (le_max_right (ν p) (ν q)) (interior_subset (hν q)))] at h
    exact (G _).injective h
  have hsurj : Function.Surjective Φ := fun y => by
    by_contra hy
    push Not at hy
    let q := fun n => (G n).symm y
    have hout : ∀ n, q n ∉ L n := fun n hn => hy (q n) ((hΦ hn).trans ((G n).apply_symm_apply y))
    have hlim : Tendsto (fun n => F (q n)) atTop (𝓝 y) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_)
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num)
          (by norm_num)).comp (tendsto_sub_atTop_nat 2))
      have := hsum (q n) (n - 2) 1
        (fun k hk h => hout n (hmono' (show k + 3 ≤ n by omega) h)) (fun k _ => hc1 _) zero_le_one n
      rw [show G n (q n) = y from (G n).apply_symm_apply y, dist_comm] at this
      refine this.trans ?_
      rw [one_mul, pow_succ]
      have h2 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n - 2) := by positivity
      have h3 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (max n (n - 2) + 1) := by positivity
      simp only [Function.comp_apply]
      linarith
    have hlim' : Tendsto q atTop (𝓝 (F.symm y)) := by
      simpa [Function.comp_def] using (F.symm.continuous.tendsto y).comp hlim
    obtain ⟨n, hn, hn'⟩ := ((hlim'.eventually_mem (isOpen_interior.mem_nhds
      (hν (F.symm y)))).and (eventually_ge_atTop (ν (F.symm y)))).exists
    exact hout n (hmono' hn' (interior_subset hn))
  refine ⟨hΦreg.diffeomorphOfBijective ⟨hinj, hsurj⟩, fun p => ?_⟩
  show dist (Φ p) (F p) < ε p
  refine (hsum p 0 (ε p) (fun k hk => absurd hk (Nat.not_lt_zero _)) (fun k hk => hcε _ p hk)
    (hε0 p).le (ν p)).trans_lt ?_
  have h1 : (0 : ℝ) < (1 / 2 : ℝ) ^ (max (ν p) 0 + 1) := by positivity
  nlinarith [hε0 p]

end FiniteTypeFoundations
