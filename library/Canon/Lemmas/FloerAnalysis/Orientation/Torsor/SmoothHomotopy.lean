/-
Smoothing maps and homotopies of maps of the strip with edges in two flat sets.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.FlatCharts
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Smoothing with constraints in flat sets

A continuous map on a closed set of a vector space that sends some closed sets into given sets,
each convex in suitable charts, is deformed to a smooth one with the same property, fixed on a
closed set near which it is smooth.  The deformation is made chart by chart: there the map is
moved along segments to a smooth approximation with values in the convex sets, chosen by a
partition of unity.  So maps of the strip with edges in two sets with flat charts, constant
beyond some time, and homotopies of such maps can be made smooth.

## Main results

* `FloerAnalysis.Orientation.exists_smoothingHomotopy`: smoothing on a closed set of a space.
* `FloerAnalysis.Orientation.exists_smooth_map`: smoothing a map of the strip.
* `FloerAnalysis.Orientation.exists_smooth_homotopy`: smoothing a homotopy of maps of the strip.
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis.Orientation

section General

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V] {X : Type*} [TopologicalSpace X] [ChartedSpace V X]
  {ι : Type*} {D A : Set P} {S : ι → Set P} {T : ι → Set X} {f : P → X} {H H' : ℝ → P → X}

variable (V) in
/-- On the domain `D` the map is smooth at all points near each point of `A`. -/
def IsSmoothNear (D A : Set P) (f : P → X) : Prop :=
  ∀ p ∈ A ∩ D, ∀ᶠ q in 𝓝[D] p, ContMDiffWithinAt 𝓘(ℝ, P) 𝓘(ℝ, V) ∞ f D q

/-- `H` is a homotopy of `f` on `D` through maps that send `S i` to `T i`, fixed on `A`. -/
structure IsFlatHomotopy (D A : Set P) (S : ι → Set P) (T : ι → Set X) (f : P → X)
    (H : ℝ → P → X) : Prop where
  /-- The homotopy is continuous. -/
  continuousOn : ContinuousOn (fun q : ℝ × P => H q.1 q.2) (Icc 0 1 ×ˢ D)
  /-- It starts at `f`. -/
  zero : EqOn (H 0) f D
  /-- The constraints hold throughout. -/
  mapsTo : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ i, MapsTo (H σ) (S i ∩ D) (T i)
  /-- It is fixed on `A`. -/
  fixed : ∀ σ ∈ Icc (0 : ℝ) 1, EqOn (H σ) f (A ∩ D)

omit [NormedSpace ℝ P] in
/-- The final map of a homotopy is continuous. -/
theorem IsFlatHomotopy.continuousOn_one (h : IsFlatHomotopy D A S T f H) :
    ContinuousOn (H 1) D :=
  h.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
    fun _ hp => ⟨⟨zero_le_one, le_rfl⟩, hp⟩

omit [NormedSpace ℝ P] in
/-- Two homotopies, one after the other. -/
theorem IsFlatHomotopy.trans {A' : Set P} (h : IsFlatHomotopy D A S T f H)
    (h' : IsFlatHomotopy D A' S T (H 1) H') (hA : A ⊆ A') :
    ∃ G, IsFlatHomotopy D A S T f G ∧ G 1 = H' 1 := by
  refine ⟨fun σ p => if σ ≤ 1 / 2 then H (2 * σ) p else H' (2 * σ - 1) p, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · refine ContinuousOn.if (fun q hq => ?_) ?_ ?_
    · have hs : q.1 = 1 / 2 := frontier_le_subset_eq continuous_fst continuous_const hq.2
      rw [hs, show (2 : ℝ) * (1 / 2) = 1 by norm_num, sub_self, h'.zero hq.1.2]
    · refine h.continuousOn.comp (f := fun q : ℝ × P => (2 * q.1, q.2)) (by fun_prop)
        fun q hq => ?_
      have : q.1 ≤ 1 / 2 := (isClosed_le continuous_fst continuous_const).closure_subset hq.2
      exact ⟨⟨by linarith [hq.1.1.1], by linarith⟩, hq.1.2⟩
    · refine h'.continuousOn.comp (f := fun q : ℝ × P => (2 * q.1 - 1, q.2)) (by fun_prop)
        fun q hq => ?_
      have : (1 : ℝ) / 2 ≤ q.1 := closure_lt_subset_le continuous_const continuous_fst (by
        simpa only [not_le] using hq.2)
      exact ⟨⟨by linarith, by linarith [hq.1.1.2]⟩, hq.1.2⟩
  · intro p hp
    simp [h.zero hp]
  · intro σ hσ i p hp
    dsimp only
    split_ifs with hs
    · exact h.mapsTo _ ⟨by linarith [hσ.1], by linarith⟩ i hp
    · exact h'.mapsTo _ ⟨by linarith, by linarith [hσ.2]⟩ i hp
  · intro σ hσ p hp
    dsimp only
    split_ifs with hs
    · exact h.fixed _ ⟨by linarith [hσ.1], by linarith⟩ hp
    · rw [h'.fixed _ ⟨by linarith, by linarith [hσ.2]⟩ ⟨hA hp.1, hp.2⟩]
      exact h.fixed 1 ⟨zero_le_one, le_rfl⟩ hp
  · funext p
    norm_num

variable [FiniteDimensional ℝ P] [Finite ι]

/-- **One step.**  In a chart in which the targets of the constraints are convex a map is deformed
to one smooth also near a compact set, keeping finitely many open conditions on compact sets. -/
theorem exists_smoothingStep (hD : IsClosed D) (hS : ∀ i, IsClosed (S i)) (hA : IsClosed A)
    (hf : ContinuousOn f D) (hfS : ∀ i, MapsTo f (S i ∩ D) (T i)) (hfA : IsSmoothNear V D A f)
    {χ : OpenPartialHomeomorph X V} (hχ : χ ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ X)
    (hflat : ∀ i, ∃ L : Set V, Convex ℝ L ∧ ∀ z ∈ χ.source, z ∈ T i ↔ χ z ∈ L)
    {C : Set P} (hC : IsCompact C) (hfC : MapsTo f (C ∩ D) χ.source)
    {κ : Type*} [Finite κ] {K : κ → Set P} (hK : ∀ j, IsCompact (K j)) {O : κ → Set X}
    (hO : ∀ j, IsOpen (O j)) (hfK : ∀ j, MapsTo f (K j ∩ D) (O j)) :
    ∃ H, IsFlatHomotopy D A S T f H ∧ IsSmoothNear V D (A ∪ C) (H 1) ∧
      ∀ j, MapsTo (H 1) (K j ∩ D) (O j) := by
  classical
  choose L hL hLT using hflat
  -- where the map is smooth and where it is moved
  set N : Set P := {p | ∀ᶠ q in 𝓝 p, q ∈ D → ContMDiffWithinAt 𝓘(ℝ, P) 𝓘(ℝ, V) ∞ f D q} with hN
  have hNo : IsOpen N := isOpen_setOfPred_eventually_nhds
  have hAN : A ⊆ N := fun p hp => by
    by_cases hpD : p ∈ D
    · exact eventually_nhdsWithin_iff.1 (hfA p ⟨hp, hpD⟩)
    · filter_upwards [hD.isOpen_compl.mem_nhds hpD] with q hq hqD using absurd hqD hq
  obtain ⟨u, hu, hAu, huN⟩ := normal_exists_closure_subset hA hNo hAN
  obtain ⟨W, hW, hWeq⟩ := continuousOn_iff'.1 hf _ χ.open_source
  set C' := (C ∩ D) \ u
  have hC' : IsCompact C' := (hC.inter_right hD).diff hu
  obtain ⟨M, hM, hCM, hMW⟩ := exists_compact_between hC' (hW.inter hA.isOpen_compl)
    fun p hp => ⟨(hWeq ▸ (⟨hfC hp.1, hp.1.2⟩ : p ∈ f ⁻¹' χ.source ∩ D) : p ∈ W ∩ D).1,
      fun hpA => hp.2 (hAu hpA)⟩
  have hsrc : ∀ p ∈ M ∩ D, f p ∈ χ.source := fun p hp =>
    (hWeq.symm ▸ (⟨(hMW hp.1).1, hp.2⟩ : p ∈ W ∩ D) : p ∈ f ⁻¹' χ.source ∩ D).1
  obtain ⟨θ, hθ0, hθ1, hθI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) 𝓘(ℝ, P)
    isOpen_interior.isClosed_compl hC'.isClosed (disjoint_left.2 fun p hp hp' => hp (hCM hp'))
  -- the size of the approximation
  have hK₀ : IsCompact (M ∩ D) := hM.inter_right hD
  have hφc : ContinuousOn (fun p => χ (f p)) (M ∩ D) :=
    χ.continuousOn.comp (hf.mono inter_subset_right) fun p hp => hsrc p hp
  obtain ⟨ε₀, hε₀, hsub⟩ := (hK₀.image_of_continuousOn hφc).exists_thickening_subset_open
    χ.open_target (image_subset_iff.2 fun p hp => χ.map_source (hsrc p hp))
  have hj : ∀ j, ∃ ε > 0, ∀ p ∈ K j ∩ (M ∩ D),
      ball (χ (f p)) ε ⊆ χ.target ∩ χ.symm ⁻¹' O j := fun j => by
    obtain ⟨ε, hε, h⟩ := (((hK j).inter_right hK₀.isClosed).image_of_continuousOn
      (hφc.mono inter_subset_right)).exists_thickening_subset_open
        (χ.isOpen_inter_preimage_symm (hO j)) (image_subset_iff.2 fun p hp =>
          ⟨χ.map_source (hsrc p hp.2), show χ.symm (χ (f p)) ∈ O j by
            rw [χ.left_inv (hsrc p hp.2)]; exact hfK j ⟨hp.1, hp.2.2⟩⟩)
    exact ⟨ε, hε, fun p hp => (ball_subset_thickening (mem_image_of_mem _ hp) ε).trans h⟩
  choose ε hε hεO using hj
  obtain ⟨δ, hδ, hδ₀, hδj⟩ : ∃ δ > 0, δ ≤ ε₀ ∧ ∀ j, δ ≤ ε j := by
    have h : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ≤ ε₀ ∧ ∀ j, δ ≤ ε j :=
      ((eventually_le_nhds hε₀).filter_mono nhdsWithin_le_nhds).and
        (eventually_all.2 fun j => (eventually_le_nhds (hε j)).filter_mono nhdsWithin_le_nhds)
    obtain ⟨δ, hδ, h'⟩ := (h.and self_mem_nhdsWithin).exists
    exact ⟨δ, h', hδ⟩
  -- the approximation
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (n := ⊤) 𝓘(ℝ, P)
    (t := fun p => {c : V | p ∈ M ∩ D → c ∈ ball (χ (f p)) δ ∧ ∀ i, p ∈ S i → c ∈ L i})
    (fun p a ha b hb s t hs ht hst hp => ⟨convex_ball _ _ (ha hp).1 (hb hp).1 hs ht hst,
      fun i hi => hL i ((ha hp).2 i hi) ((hb hp).2 i hi) hs ht hst⟩)
    fun p => by
      by_cases hp : p ∈ M ∩ D
      · refine ⟨χ (f p), ?_⟩
        have hd : ∀ᶠ q in 𝓝 p, q ∈ M ∩ D → χ (f p) ∈ ball (χ (f q)) δ :=
          eventually_nhdsWithin_iff.1 (((hφc p hp).eventually (ball_mem_nhds _ hδ)).mono
            fun q hq => mem_ball_comm.1 hq)
        have hi : ∀ᶠ q in 𝓝 p, ∀ i, q ∈ S i → χ (f p) ∈ L i := eventually_all.2 fun i => by
          by_cases hpi : p ∈ S i
          · exact Eventually.of_forall fun q _ =>
              (hLT i _ (hsrc p hp)).1 (hfS i ⟨hpi, hp.2⟩)
          · filter_upwards [(hS i).isOpen_compl.mem_nhds hpi] with q hq hqi using absurd hqi hq
        filter_upwards [hd, hi] with q h₁ h₂ hq using ⟨h₁ hq, h₂⟩
      · refine ⟨0, ?_⟩
        filter_upwards [hK₀.isClosed.isOpen_compl.mem_nhds hp] with q hq hq'
        exact absurd hq' hq
  -- the homotopy
  set m : ℝ → P → V := fun σ p => χ (f p) + (σ * θ p) • (g p - χ (f p))
  have hm : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ p ∈ M ∩ D,
      m σ p ∈ ball (χ (f p)) δ ∧ m σ p ∈ χ.target ∧
        ∀ i, p ∈ S i → m σ p ∈ L i := fun σ hσ p hp => by
    obtain ⟨hb, hLi⟩ := hg p hp
    have hc : σ * θ p ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hσ.1 (hθI p).1, mul_le_one₀ hσ.2 (hθI p).1 (hθI p).2⟩
    have h₁ := (convex_ball (χ (f p)) δ).add_smul_sub_mem (mem_ball_self hδ) hb hc
    exact ⟨h₁, hsub (ball_subset_thickening (mem_image_of_mem _ hp) ε₀
      (ball_subset_ball hδ₀ h₁)), fun i hi =>
        (hL i).add_smul_sub_mem ((hLT i _ (hsrc p hp)).1 (hfS i ⟨hi, hp.2⟩)) (hLi i hi) hc⟩
  set H : ℝ → P → X := fun σ p => if p ∈ M then χ.symm (m σ p) else f p with hH
  have hzero : ∀ σ : ℝ, ∀ p ∈ D, θ p = 0 → H σ p = f p := fun σ p hpD hp => by
    by_cases hpM : p ∈ M
    · simp [hH, m, hpM, hp, χ.left_inv (hsrc p ⟨hpM, hpD⟩)]
    · simp [hH, hpM]
  have hout : ∀ p, p ∉ interior M → θ p = 0 := fun p hp => hθ0.self_of_nhdsSet p hp
  refine ⟨H, ⟨?_, fun p hp => ?_, fun σ hσ i p hp => ?_, fun σ hσ p hp => ?_⟩, ?_, fun j p hp => ?_⟩
  · have hcover : Icc (0 : ℝ) 1 ×ˢ D ⊆
        Icc (0 : ℝ) 1 ×ˢ (M ∩ D) ∪ Icc (0 : ℝ) 1 ×ˢ ((interior M)ᶜ ∩ D) := fun q hq => by
      by_cases h : q.2 ∈ M
      · exact Or.inl ⟨hq.1, h, hq.2⟩
      · exact Or.inr ⟨hq.1, fun h' => h (interior_subset h'), hq.2⟩
    refine ContinuousOn.mono (ContinuousOn.union_of_isClosed ?_ ?_
      (isClosed_Icc.prod hK₀.isClosed)
      (isClosed_Icc.prod (isOpen_interior.isClosed_compl.inter hD))) hcover
    · have hmc : ContinuousOn (fun q : ℝ × P => m q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ (M ∩ D)) := by
        have hc := hφc.comp continuousOn_snd fun q (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ (M ∩ D)) => hq.2
        exact hc.add ((continuousOn_fst.mul ((θ.contMDiff.continuous.comp continuous_snd)
          |>.continuousOn)).smul (((g.contMDiff.continuous.comp continuous_snd)
            |>.continuousOn).sub hc))
      exact (χ.continuousOn_symm.comp hmc fun q hq => (hm q.1 hq.1 q.2 hq.2).2.1).congr
        fun q hq => if_pos hq.2.1
    · exact (hf.comp continuousOn_snd fun q hq => hq.2.2).congr
        fun q hq => hzero q.1 q.2 hq.2.2 (hout q.2 hq.2.1)
  · by_cases hpM : p ∈ M
    · simp [hH, m, hpM, χ.left_inv (hsrc p ⟨hpM, hp⟩)]
    · simp [hH, hpM]
  · by_cases hpM : p ∈ M
    · obtain ⟨-, hmt, hmL⟩ := hm σ hσ p ⟨hpM, hp.2⟩
      simp only [hH, if_pos hpM]
      refine (hLT i _ (χ.map_target hmt)).2 ?_
      rw [χ.right_inv hmt]
      exact hmL i hp.1
    · simp only [hH, if_neg hpM]
      exact hfS i hp
  · exact hzero σ p hp.2 (hout p fun h => (hMW (interior_subset h)).2 hp.1)
  · -- smoothness
    have hin : ∀ p ∈ D, p ∈ interior M → H 1 =ᶠ[𝓝[D] p] fun q => χ.symm (m 1 q) := fun p _ hp =>
      mem_of_superset (mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds hp))
        fun q hq => if_pos (interior_subset hq)
    have hoff : ∀ p ∈ D, p ∉ interior M → H 1 =ᶠ[𝓝[D] p] f := fun p _ hp => by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hθ0.filter_mono (nhds_le_nhdsSet hp)),
        self_mem_nhdsWithin] with q hq hqD using hzero 1 q hqD hq
    have hsymm : ∀ p ∈ D, p ∈ interior M →
        ContMDiffWithinAt 𝓘(ℝ, P) 𝓘(ℝ, V) ∞ (m 1) D p →
        ContMDiffWithinAt 𝓘(ℝ, P) 𝓘(ℝ, V) ∞ (H 1) D p := fun p hpD hp hms => by
      refine ContMDiffWithinAt.congr_of_eventuallyEq ?_ (hin p hpD hp) (if_pos (interior_subset hp))
      exact ((contMDiffOn_symm_of_mem_maximalAtlas hχ).contMDiffAt
        (χ.open_target.mem_nhds (hm 1 ⟨zero_le_one, le_rfl⟩ p
          ⟨interior_subset hp, hpD⟩).2.1)).comp_contMDiffWithinAt p hms
    rintro p ⟨hp, hpD⟩
    by_cases hC : p ∈ C'
    · -- near the new compact set the value is the approximation
      have hev : ∀ᶠ q in 𝓝[D] p, q ∈ interior M ∧ ∀ᶠ q' in 𝓝 q, θ q' = 1 :=
        ((isOpen_interior.eventually_mem (hCM hC)).and
          (hθ1.filter_mono (nhds_le_nhdsSet hC)).eventually_nhds).filter_mono nhdsWithin_le_nhds
      filter_upwards [hev, self_mem_nhdsWithin] with q hq hqD
      refine hsymm q hqD hq.1 ((g.contMDiff q).contMDiffWithinAt.congr_of_eventuallyEq ?_ ?_)
      · filter_upwards [nhdsWithin_le_nhds hq.2] with q' hq'
        simp [m, hq']
      · simp [m, hq.2.self_of_nhds]
    · have hpN : p ∈ N := by
        rcases hp with hp | hp
        · exact hAN hp
        · exact huN (subset_closure (by_contra fun h => hC ⟨⟨hp, hpD⟩, h⟩))
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hNo.mem_nhds hpN), self_mem_nhdsWithin]
        with q hq hqD
      have hfq : ContMDiffWithinAt 𝓘(ℝ, P) 𝓘(ℝ, V) ∞ f D q := (hq.self_of_nhds) hqD
      by_cases hqM : q ∈ interior M
      · have hχf : ContMDiffWithinAt 𝓘(ℝ, P) 𝓘(ℝ, V) ∞ (fun q => χ (f q)) D q :=
          ((contMDiffOn_of_mem_maximalAtlas hχ).contMDiffAt (χ.open_source.mem_nhds
            (hsrc q ⟨interior_subset hqM, hqD⟩))).comp_contMDiffWithinAt q hfq
        refine hsymm q hqD hqM ?_
        exact hχf.add (((contMDiffWithinAt_const.mul (θ.contMDiff q).contMDiffWithinAt)).smul
          ((g.contMDiff q).contMDiffWithinAt.sub hχf))
      · exact hfq.congr_of_eventuallyEq (hoff q hqD hqM) (hzero 1 q hqD (hout q hqM))
  · by_cases hpM : p ∈ M
    · simp only [hH, if_pos hpM]
      exact (hεO j p ⟨hp.1, hpM, hp.2⟩ (ball_subset_ball (hδj j)
        (hm 1 ⟨zero_le_one, le_rfl⟩ p ⟨hpM, hp.2⟩).1)).2
    · simp only [hH, if_neg hpM]
      exact hfK j hp

/-- **Smoothing.**  If every point has a chart in which the targets are convex, a continuous map
that satisfies the constraints and is smooth near a closed set, outside which the domain is
bounded, is homotopic to a smooth one within the constraints and fixed on that set. -/
theorem exists_smoothingHomotopy (hD : IsClosed D) (hS : ∀ i, IsClosed (S i)) (hA : IsClosed A)
    (hflat : ∀ x : X, ∃ χ ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ X, x ∈ χ.source ∧
      ∀ i, ∃ L : Set V, Convex ℝ L ∧ ∀ z ∈ χ.source, z ∈ T i ↔ χ z ∈ L)
    (hf : ContinuousOn f D) (hfS : ∀ i, MapsTo f (S i ∩ D) (T i)) (hfA : IsSmoothNear V D A f)
    {B : Set P} (hB : IsCompact B) (hDB : D ⊆ A ∪ B) :
    ∃ H, IsFlatHomotopy D A S T f H ∧ ContMDiffOn 𝓘(ℝ, P) 𝓘(ℝ, V) ∞ (H 1) D := by
  classical
  choose χ hχ hmem hflat using hflat
  have hloc : ∀ p ∈ B ∩ D, ∃ r > 0, MapsTo f (closedBall p r ∩ D) (χ (f p)).source := fun p hp => by
    have h := hf p hp.2 ((χ (f p)).open_source.mem_nhds (hmem (f p)))
    obtain ⟨r, hr, hsub⟩ := (nhdsWithin_hasBasis Metric.nhds_basis_closedBall D).mem_iff.1 h
    exact ⟨r, hr, fun q hq => hsub hq⟩
  choose! r hr hrsrc using hloc
  obtain ⟨t, htB, ht⟩ := (hB.inter_right hD).elim_nhds_subcover (fun p => closedBall p (r p))
    fun p hp => closedBall_mem_nhds p (hr p hp)
  suffices h : ∀ s : Finset P, s ⊆ t → ∃ H, IsFlatHomotopy D A S T f H ∧
      IsSmoothNear V D (A ∪ ⋃ p ∈ s, closedBall p (r p)) (H 1) ∧
      ∀ j : t, MapsTo (H 1) (closedBall (j : P) (r j) ∩ D) (χ (f j)).source by
    obtain ⟨H, hH, hsm, -⟩ := h t subset_rfl
    refine ⟨H, hH, fun p hp => ?_⟩
    refine (hsm p ⟨?_, hp⟩).self_of_nhdsWithin hp
    exact (hDB hp).imp id fun hpB => ht ⟨hpB, hp⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine fun _ => ⟨fun _ => f, ⟨hf.comp continuousOn_snd fun q hq => hq.2, fun _ _ => rfl,
      fun _ _ i => hfS i, fun _ _ _ _ => rfl⟩, ?_, fun j => hrsrc j (htB j j.2)⟩
    simpa using hfA
  | insert p s _ ih =>
    intro hs
    obtain ⟨hp, hs⟩ := Finset.insert_subset_iff.1 hs
    obtain ⟨H, hH, hsm, hmaps⟩ := ih hs
    obtain ⟨H', hH', hsm', hmaps'⟩ := exists_smoothingStep (K := fun j : t => closedBall (j : P) (r j))
      (O := fun j : t => (χ (f j)).source) hD hS
      (hA.union (isClosed_biUnion_finset fun q _ => isClosed_closedBall))
      hH.continuousOn_one (hH.mapsTo 1 ⟨zero_le_one, le_rfl⟩) hsm (hχ (f p)) (hflat (f p))
      (isCompact_closedBall p (r p)) (hmaps ⟨p, hp⟩) (fun j => isCompact_closedBall _ _)
      (fun j => (χ (f j)).open_source) hmaps
    obtain ⟨G, hG, hG1⟩ := hH.trans hH' subset_union_left
    refine ⟨G, hG, ?_, hG1 ▸ hmaps'⟩
    rw [hG1, Finset.set_biUnion_insert, union_comm (closedBall p _), ← union_assoc]
    exact hsm'

end General

section Strip

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Tα Tβ : Set X} {x y : X} {R : ℝ}

/-- Flat charts are charts in which both sets are convex. -/
theorem HasFlatCharts.exists_convex (hfl : HasFlatCharts (d := d) Tα Tβ) (z : X) :
    ∃ χ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d → ℂ) ∞ X, z ∈ χ.source ∧
      ∀ i : Bool, ∃ L : Set (Fin d → ℂ), Convex ℝ L ∧
        ∀ w ∈ χ.source, w ∈ cond i Tα Tβ ↔ χ w ∈ L := by
  obtain ⟨χ, hχ, hz, hα, hβ, -⟩ := hfl z
  have key : ∀ {T : Set X}, IsFlatIn T χ →
      ∃ L : Set (Fin d → ℂ), Convex ℝ L ∧ ∀ w ∈ χ.source, w ∈ T ↔ χ w ∈ L := by
    rintro T (h | ⟨L, hL⟩)
    · exact ⟨∅, convex_empty, fun w hw => iff_of_false (disjoint_right.1 h hw) id⟩
    · exact ⟨L, L.convex, hL⟩
  exact ⟨χ, hχ, hz, fun i => by cases i <;> exact key ‹_›⟩

/-- The two edges of the strip, the right one at `true`. -/
def stripEdge : Bool → Set (ℝ × ℝ)
  | true => {p | p.1 = 1}
  | false => {p | p.1 = 0}

/-- The edges are closed. -/
theorem isClosed_stripEdge : ∀ i, IsClosed (stripEdge i)
  | true => isClosed_eq continuous_fst continuous_const
  | false => isClosed_eq continuous_fst continuous_const

/-- The strip is closed. -/
theorem isClosed_strip : IsClosed HeegaardFloer.strip :=
  isClosed_Icc.prod isClosed_univ

/-- **Smoothing a map of the strip.**  A map with edges in sets with flat charts, constant beyond
some time, is homotopic through such maps to a smooth one, fixed on a closed set near which it is
smooth. -/
theorem exists_smooth_map (hfl : HasFlatCharts (d := d) Tα Tβ) {u : ℝ × ℝ → X}
    (hu : ContinuousOn u HeegaardFloer.strip) (hα : ∀ t, u (1, t) ∈ Tα)
    (hβ : ∀ t, u (0, t) ∈ Tβ) (hneg : ∀ p ∈ HeegaardFloer.strip, p.2 ≤ -R → u p = x)
    (hpos : ∀ p ∈ HeegaardFloer.strip, R ≤ p.2 → u p = y) {K : Set (ℝ × ℝ)} (hK : IsClosed K)
    (hsm : ∀ p ∈ K ∩ HeegaardFloer.strip, ∀ᶠ q in 𝓝[HeegaardFloer.strip] p,
      ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ u HeegaardFloer.strip q) :
    ∃ (H : ℝ → ℝ × ℝ → X) (R' : ℝ),
      ContinuousOn (fun q : ℝ × (ℝ × ℝ) => H q.1 q.2) (Icc 0 1 ×ˢ HeegaardFloer.strip) ∧
      EqOn (H 0) u HeegaardFloer.strip ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ (H 1) HeegaardFloer.strip ∧
      ∀ σ ∈ Icc (0 : ℝ) 1, (∀ t, H σ (1, t) ∈ Tα ∧ H σ (0, t) ∈ Tβ) ∧
        (∀ p ∈ HeegaardFloer.strip, p.2 ≤ -R' → H σ p = x) ∧
        (∀ p ∈ HeegaardFloer.strip, R' ≤ p.2 → H σ p = y) ∧
        EqOn (H σ) u (K ∩ HeegaardFloer.strip) := by
  set D := HeegaardFloer.strip
  set A : Set (ℝ × ℝ) := K ∪ ({p | p.2 ≤ -(R + 1)} ∪ {p | R + 1 ≤ p.2})
  have hA : IsClosed A := hK.union ((isClosed_le continuous_snd continuous_const).union
    (isClosed_le continuous_const continuous_snd))
  have hconst : ∀ (c : X) (O : Set (ℝ × ℝ)), IsOpen O → (∀ q ∈ D ∩ O, u q = c) →
      ∀ p ∈ O, ∀ᶠ q in 𝓝[D] p,
        ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ u D q := by
    intro c O hO hc p hp
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hp), self_mem_nhdsWithin]
      with q hq hqD
    refine contMDiffWithinAt_const.congr_of_eventuallyEq (f := fun _ => c) ?_ (hc q ⟨hqD, hq⟩)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hq), self_mem_nhdsWithin]
      with q' hq' hqD' using hc q' ⟨hqD', hq'⟩
  obtain ⟨H, hH, hH1⟩ := exists_smoothingHomotopy (V := Fin d → ℂ) (S := stripEdge)
    (T := fun i => cond i Tα Tβ) isClosed_strip isClosed_stripEdge hA hfl.exists_convex hu
    (by
      rintro (_ | _) ⟨s, t⟩ ⟨hs, -⟩ <;> obtain rfl : s = _ := hs
      exacts [hβ t, hα t])
    (by
      rintro p ⟨hp | hp | hp, hpD⟩
      · exact hsm p ⟨hp, hpD⟩
      · exact hconst x {q | q.2 < -R} (isOpen_lt continuous_snd continuous_const)
          (fun q hq => hneg q hq.1 (le_of_lt hq.2)) p (show p.2 < -R by
            linarith [show p.2 ≤ -(R + 1) from hp])
      · exact hconst y {q | R < q.2} (isOpen_lt continuous_const continuous_snd)
          (fun q hq => hpos q hq.1 (le_of_lt hq.2)) p (show R < p.2 by
            linarith [show R + 1 ≤ p.2 from hp]))
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      (isCompact_Icc (a := -(R + 1)) (b := R + 1)))
    fun p hp => by
      rcases le_total p.2 (-(R + 1)) with h | h
      · exact Or.inl (Or.inr (Or.inl h))
      rcases le_total (R + 1) p.2 with h' | h'
      · exact Or.inl (Or.inr (Or.inr h'))
      · exact Or.inr ⟨hp.1, h, h'⟩
  have h01 : ∀ t : ℝ, ((1, t) : ℝ × ℝ) ∈ D ∧ ((0, t) : ℝ × ℝ) ∈ D := fun t =>
    ⟨⟨⟨zero_le_one, le_rfl⟩, trivial⟩, ⟨⟨le_rfl, zero_le_one⟩, trivial⟩⟩
  refine ⟨H, R + 1, hH.continuousOn, hH.zero, hH1, fun σ hσ => ⟨fun t =>
    ⟨hH.mapsTo σ hσ true ⟨rfl, (h01 t).1⟩, hH.mapsTo σ hσ false ⟨rfl, (h01 t).2⟩⟩,
    fun p hp ht => ?_, fun p hp ht => ?_, fun p hp => hH.fixed σ hσ ⟨Or.inl hp.1, hp.2⟩⟩⟩
  · rw [hH.fixed σ hσ ⟨Or.inr (Or.inl ht), hp⟩, hneg p hp (by linarith)]
  · rw [hH.fixed σ hσ ⟨Or.inr (Or.inr ht), hp⟩, hpos p hp (by linarith)]

/-- **Smoothing a homotopy.**  Two smooth maps of the strip with edges in sets with flat charts,
constant beyond some time, that are homotopic through such maps are so smoothly. -/
theorem exists_smooth_homotopy (hfl : HasFlatCharts (d := d) Tα Tβ) {H : ℝ → ℝ × ℝ → X}
    (hH : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => H q.1 q.2) (Icc 0 1 ×ˢ HeegaardFloer.strip))
    (hedge : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ t, H τ (1, t) ∈ Tα ∧ H τ (0, t) ∈ Tβ)
    (hneg : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ HeegaardFloer.strip, p.2 ≤ -R → H τ p = x)
    (hpos : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ HeegaardFloer.strip, R ≤ p.2 → H τ p = y)
    (h0 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ (H 0) HeegaardFloer.strip)
    (h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ (H 1) HeegaardFloer.strip) :
    ∃ (H' : ℝ → ℝ × ℝ → X) (R' : ℝ),
      ContMDiffOn 𝓘(ℝ, ℝ × (ℝ × ℝ)) 𝓘(ℝ, Fin d → ℂ) ∞ (fun q : ℝ × (ℝ × ℝ) => H' q.1 q.2)
        (Icc 0 1 ×ˢ HeegaardFloer.strip) ∧
      EqOn (H' 0) (H 0) HeegaardFloer.strip ∧ EqOn (H' 1) (H 1) HeegaardFloer.strip ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, (∀ t, H' τ (1, t) ∈ Tα ∧ H' τ (0, t) ∈ Tβ) ∧
        (∀ p ∈ HeegaardFloer.strip, p.2 ≤ -R' → H' τ p = x) ∧
        ∀ p ∈ HeegaardFloer.strip, R' ≤ p.2 → H' τ p = y := by
  set D : Set (ℝ × (ℝ × ℝ)) := Icc 0 1 ×ˢ HeegaardFloer.strip with hD
  set ρ : ℝ → ℝ := fun τ => Real.smoothTransition (3 * τ - 1)
  have hρI : ∀ τ, ρ τ ∈ Icc (0 : ℝ) 1 := fun τ =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  set f : ℝ × (ℝ × ℝ) → X := fun q => H (ρ q.1) q.2
  have hf : ContinuousOn f D := hH.comp (f := fun q : ℝ × (ℝ × ℝ) => (ρ q.1, q.2))
    (((Real.smoothTransition.continuous.comp
      (by fun_prop : Continuous fun τ : ℝ => 3 * τ - 1)).comp continuous_fst).prodMk
      continuous_snd).continuousOn fun q hq => ⟨hρI _, hq.2⟩
  set A : Set (ℝ × (ℝ × ℝ)) :=
    ({q | q.1 ≤ 0} ∪ {q | 1 ≤ q.1}) ∪ ({q | q.2.2 ≤ -(R + 1)} ∪ {q | R + 1 ≤ q.2.2})
  have hA : IsClosed A := ((isClosed_le continuous_fst continuous_const).union
    (isClosed_le continuous_const continuous_fst)).union
      ((isClosed_le (continuous_snd.comp continuous_snd) continuous_const).union
        (isClosed_le continuous_const (continuous_snd.comp continuous_snd)))
  have hev : ∀ (v : ℝ × ℝ → X), ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ v HeegaardFloer.strip →
      ∀ O : Set (ℝ × (ℝ × ℝ)), IsOpen O → (∀ q ∈ D ∩ O, f q = v q.2) → ∀ q₀ ∈ O,
      ∀ᶠ q in 𝓝[D] q₀, ContMDiffWithinAt 𝓘(ℝ, ℝ × (ℝ × ℝ)) 𝓘(ℝ, Fin d → ℂ) ∞ f D q := by
    intro v hv O hO hfv q₀ hq₀
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hq₀), self_mem_nhdsWithin]
      with q hq hqD
    have hs : ContMDiff 𝓘(ℝ, ℝ × (ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ (Prod.snd : ℝ × (ℝ × ℝ) → ℝ × ℝ) :=
      contDiff_snd.contMDiff
    refine ((hv q.2 hqD.2).comp (s := D) q (hs q).contMDiffWithinAt
      fun q' hq' => hq'.2).congr_of_eventuallyEq ?_ (hfv q ⟨hqD, hq⟩)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hq), self_mem_nhdsWithin]
      with q' hq' hqD' using hfv q' ⟨hqD', hq'⟩
  obtain ⟨G, hG, hG1⟩ := exists_smoothingHomotopy (V := Fin d → ℂ)
    (S := fun i => Prod.snd ⁻¹' stripEdge i) (T := fun i => cond i Tα Tβ)
    (isClosed_Icc.prod isClosed_strip) (fun i => (isClosed_stripEdge i).preimage continuous_snd)
    hA hfl.exists_convex hf
    (by
      rintro (_ | _) ⟨τ, s, t⟩ ⟨hs, -⟩ <;> obtain rfl : s = _ := hs
      exacts [(hedge _ (hρI τ) t).2, (hedge _ (hρI τ) t).1])
    (by
      rintro q ⟨(hq | hq) | hq | hq, hqD⟩
      · exact hev _ h0 {q | q.1 < 1 / 3} (isOpen_lt continuous_fst continuous_const)
          (fun q hq => by
            show H (ρ q.1) q.2 = _
            rw [show ρ q.1 = 0 from Real.smoothTransition.zero_of_nonpos (by
              linarith [show q.1 < 1 / 3 from hq.2])]) q
          (show q.1 < 1 / 3 by linarith [show q.1 ≤ 0 from hq])
      · exact hev _ h1 {q | 2 / 3 < q.1} (isOpen_lt continuous_const continuous_fst)
          (fun q hq => by
            show H (ρ q.1) q.2 = _
            rw [show ρ q.1 = 1 from Real.smoothTransition.one_of_one_le (by
              linarith [show 2 / 3 < q.1 from hq.2])]) q
          (show 2 / 3 < q.1 by linarith [show 1 ≤ q.1 from hq])
      · exact hev (fun _ => x) contMDiffOn_const {q | q.2.2 < -R}
          (isOpen_lt (continuous_snd.comp continuous_snd) continuous_const)
          (fun q hq => hneg _ (hρI _) q.2 hq.1.2 (le_of_lt hq.2)) q
          (show q.2.2 < -R by linarith [show q.2.2 ≤ -(R + 1) from hq])
      · exact hev (fun _ => y) contMDiffOn_const {q | R < q.2.2}
          (isOpen_lt continuous_const (continuous_snd.comp continuous_snd))
          (fun q hq => hpos _ (hρI _) q.2 hq.1.2 (le_of_lt hq.2)) q
          (show R < q.2.2 by linarith [show R + 1 ≤ q.2.2 from hq]))
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      (isCompact_Icc (a := -(R + 1)) (b := R + 1))))
    fun q hq => by
      rcases le_total q.2.2 (-(R + 1)) with h | h
      · exact Or.inl (Or.inr (Or.inl h))
      rcases le_total (R + 1) q.2.2 with h' | h'
      · exact Or.inl (Or.inr (Or.inr h'))
      · exact Or.inr ⟨hq.1, hq.2.1, h, h'⟩
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hfix := hG.fixed 1 hone
  refine ⟨fun τ p => G 1 (τ, p), R + 1, hG1, fun p hp => ?_, fun p hp => ?_,
    fun τ hτ => ⟨fun t => ⟨?_, ?_⟩, fun p hp ht => ?_, fun p hp ht => ?_⟩⟩
  · refine (hfix ⟨Or.inl (Or.inl (le_refl (0 : ℝ))), ⟨le_rfl, zero_le_one⟩, hp⟩).trans ?_
    show H (ρ 0) p = _
    rw [show ρ 0 = 0 from Real.smoothTransition.zero_of_nonpos (by norm_num)]
  · refine (hfix ⟨Or.inl (Or.inr (le_refl (1 : ℝ))), hone, hp⟩).trans ?_
    show H (ρ 1) p = _
    rw [show ρ 1 = 1 from Real.smoothTransition.one_of_one_le (by norm_num)]
  · exact hG.mapsTo 1 hone true ⟨rfl, hτ, hone, trivial⟩
  · exact hG.mapsTo 1 hone false ⟨rfl, hτ, ⟨le_rfl, zero_le_one⟩, trivial⟩
  · exact (hfix ⟨Or.inr (Or.inl ht), hτ, hp⟩).trans (hneg _ (hρI τ) p hp (by linarith))
  · exact (hfix ⟨Or.inr (Or.inr ht), hτ, hp⟩).trans (hpos _ (hρI τ) p hp (by linarith))

end Strip

end FloerAnalysis.Orientation
