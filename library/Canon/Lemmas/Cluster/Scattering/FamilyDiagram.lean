/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Scattering.PathTransport
import Canon.Lemmas.Cluster.TransversalZeros

/-!
# A diagram with a consistent family of wall functions is consistent

The transport of a consistent family is trivial in a convex open set that meets no wall and is one
crossing across a piece of hyperplane through a point off the singular locus. So along an
admissible path it is the path-ordered product, and this depends only on the end points. This is
the converse of `Cluster.ScatteringDiagram.isConsistentFamily_wallFunctionAt`.

## Main statements

* `Cluster.ScatteringDiagram.exists_agreeTo_pathOrderedProduct`;
* `Cluster.ScatteringDiagram.isQuantumConsistent_of_isConsistentFamily`.
-/

noncomputable section

open Matrix Finset Filter Topology

namespace Cluster

variable {ι : Type*} [Fintype ι] {ex : Finset ι} {B : Matrix ι ex ℤ} {k : Type*} [CommRing k]

/-- An open set with a point has a point on no rational hyperplane. -/
theorem exists_isGenericOn_zero_mem {U : Set (ι → ℝ)} (hU : IsOpen U) {x : ι → ℝ} (hx : x ∈ U) :
    ∃ z ∈ U, IsGenericOn 0 z :=
  exists_isGenericOn_nhds 0 (intPairing_zero_left x) (hU.mem_nhds hx)

namespace ScatteringDiagram

variable (𝔇 : ScatteringDiagram B k)

/-- A point has a convex neighbourhood that meets, to each order, no other walls than those
through it, and that lies in every wall through it off its relative boundary where it meets the
hyperplane of the wall. -/
theorem exists_convex_nhds (N : ℕ) (x : ι → ℝ) :
    ∃ V : Set (ι → ℝ), IsOpen V ∧ Convex ℝ V ∧ x ∈ V ∧
      (∀ z ∈ V, 𝔇.wallsAt N z ⊆ 𝔇.wallsAt N x) ∧
      ∀ z ∈ V, x ∉ 𝔇.singularLocus → ∀ W ∈ 𝔇.wallsAt N x,
        intPairing (wallNormal W.normal) z = 0 → z ∈ W.support := by
  classical
  have h1 : ∀ W ∈ (𝔇.finite_nontrivialAt N).toFinset, ∀ᶠ z in 𝓝 x,
      z ∈ W.support → x ∈ W.support := by
    intro W _
    by_cases hx : x ∈ W.support
    · exact Eventually.of_forall fun _ _ => hx
    · filter_upwards [W.isClosed_support'.isOpen_compl.mem_nhds hx] with z hz h
      exact absurd h hz
  have h2 : ∀ W ∈ 𝔇.wallsAt N x, ∀ᶠ z in 𝓝 x,
      x ∉ 𝔇.singularLocus → intPairing (wallNormal W.normal) z = 0 → z ∈ W.support := by
    intro W hW
    by_cases hx : x ∈ 𝔇.singularLocus
    · exact Eventually.of_forall fun _ h => absurd hx h
    · obtain ⟨h1, h2, -⟩ := mem_wallsAt.1 hW
      obtain ⟨U, hU, hUs⟩ := W.exists_nhds_of_notMem_intrinsicFrontier h2 fun hf =>
        hx (Or.inl (Set.mem_iUnion₂.2 ⟨W, h1, hf⟩))
      filter_upwards [hU] with z hz _ hz0
      exact hUs z hz hz0
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (((Finset.eventually_all _).2 h1).and ((Finset.eventually_all _).2 h2))
  refine ⟨Metric.ball x ε, Metric.isOpen_ball, convex_ball x ε, Metric.mem_ball_self hε,
    fun z hz W hW => ?_, fun z hz hx W hW => (hball z hz).2 W hW hx⟩
  obtain ⟨hW1, hW2, hW3⟩ := mem_wallsAt.1 hW
  exact mem_wallsAt.2
    ⟨hW1, (hball z hz).1 W ((Set.Finite.mem_toFinset _).2 ⟨hW1, hW3⟩) hW2, hW3⟩

variable {𝔇} [DecidableEq ι] {q : kˣ}

/-- In a convex open set that meets no wall to the order `N` the transport of the wall functions
is trivial up to `N`. -/
theorem agreeTo_pathTransport_of_wallsAt_eq_empty
    (hF : IsConsistentFamily B q 𝔇.wallFunctionAt) {N : ℕ} {V : Set (ι → ℝ)} (hV : IsOpen V)
    (hVc : Convex ℝ V) (hnone : ∀ z ∈ V, 𝔇.wallsAt N z = ∅) {a b : ι → ℝ} (ha : a ∈ V)
    (hb : b ∈ V) (hga : IsGenericOn 0 a) (hgb : IsGenericOn 0 b) :
    AgreeTo N (pathTransport B q 𝔇.wallFunctionAt a b) fun _ => 1 := by
  classical
  rcases eq_or_ne a b with rfl | hne
  · rw [pathTransport_self]
    exact AgreeTo.refl N _
  intro m ν hν
  obtain ⟨γ, hγ, rfl, rfl, hγV⟩ := exists_isGenericPath_segment hne hga hgb hV fun t ht =>
    hVc.add_smul_sub_mem ha hb ht
  obtain ⟨ts, n, hts⟩ := hγ.exists_isCrossingTimes (ex := ex) N
  rw [hF.coeff_pathTransport_eq hγ hne hts hν,
    coeff_eventProduct_congr q (isEventSeq_crossingEvent hF.1 hts) (fun _ _ => 1)
      (fun _ _ => map_one _) (fun e he j hj => ?_) m hν]
  · rw [List.map_map]
    suffices h : ∀ l : List ℝ, (∀ t ∈ l, n t ≠ 0) →
        eventProduct B q (l.map ((fun e : (ex →₀ ℕ) × PowerSeries k × SignType =>
          (e.1, (1 : PowerSeries k), e.2.2)) ∘ crossingEvent 𝔇.wallFunctionAt γ n)) =
          fun _ => 1 by
      rw [h ts fun t ht => ne_zero_of_gcd_eq_one (hts.2.1 t ht).2.1]
    intro l hl
    induction l with
    | nil => rfl
    | cons t l ih =>
      rw [List.map_cons, eventProduct, ih fun s hs => hl s (List.mem_cons_of_mem t hs)]
      simp only [Function.comp_apply, crossingEvent]
      rw [wallAutomorphism_one q (hl t List.mem_cons_self), crossingComp_one_left]
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he
    obtain ⟨⟨h0, h1⟩, hp, -, hz⟩ := hts.2.1 t ht
    have hgen := (hγ.2.2.2.2 t ⟨h0.le, h1.le⟩ _ (wallNormal_ne_zero (ne_zero_of_gcd_eq_one hp))
      hz).1
    simp only [crossingEvent] at hj ⊢
    rw [𝔇.coeff_wallFunctionAt hp hgen hj, wallProductAt, hnone _ (hγV t ⟨h0.le, h1.le⟩),
      Finset.prod_empty]

/-- Across the hyperplane of the walls through a point off the singular locus the transport of
the wall functions is the crossing of their product. -/
theorem agreeTo_pathTransport_cross (hB : ∀ i j : ex, B i j = -B j i)
    (hF : IsConsistentFamily B q 𝔇.wallFunctionAt) {N : ℕ} {x : ι → ℝ}
    (hx : x ∉ 𝔇.singularLocus) {n : ex →₀ ℕ} (hn : Finset.univ.gcd n = 1)
    (hxn : intPairing (wallNormal n) x = 0) (hnormal : ∀ W ∈ 𝔇.wallsAt N x, W.normal = n)
    {V : Set (ι → ℝ)} (hV : IsOpen V) (hVc : Convex ℝ V) (hxV : x ∈ V)
    (hsub : ∀ z ∈ V, 𝔇.wallsAt N z ⊆ 𝔇.wallsAt N x)
    (hin : ∀ z ∈ V, x ∉ 𝔇.singularLocus → ∀ W ∈ 𝔇.wallsAt N x,
      intPairing (wallNormal W.normal) z = 0 → z ∈ W.support)
    {σ : SignType} (hσ : σ ≠ 0) {a b : ι → ℝ} (ha : a ∈ V) (hb : b ∈ V) (hga : IsGenericOn 0 a)
    (hgb : IsGenericOn 0 b) (has : SignType.sign (intPairing (wallNormal n) a) = -σ)
    (hbs : SignType.sign (intPairing (wallNormal n) b) = σ) :
    AgreeTo N (pathTransport B q 𝔇.wallFunctionAt a b)
      (wallAutomorphism q n (𝔇.wallProductAt N x) σ) := by
  classical
  obtain ⟨z, hzV, hz⟩ := exists_isGenericOn_nhds (wallNormal n) hxn (hV.mem_nhds hxV)
  have hwalls : 𝔇.wallsAt N z = 𝔇.wallsAt N x := (hsub z hzV).antisymm fun W hW =>
    mem_wallsAt.2 ⟨(mem_wallsAt.1 hW).1, hin z hzV hx W hW (hnormal W hW ▸ hz.1),
      (mem_wallsAt.1 hW).2.2⟩
  -- a side of the hyperplane in `V` meets no wall
  have hside : ∀ τ : SignType, τ ≠ 0 →
      IsOpen (V ∩ {w | 0 < ((τ : ℤ) : ℝ) * intPairing (wallNormal n) w}) ∧
      Convex ℝ (V ∩ {w | 0 < ((τ : ℤ) : ℝ) * intPairing (wallNormal n) w}) ∧
      ∀ w ∈ V ∩ {w | 0 < ((τ : ℤ) : ℝ) * intPairing (wallNormal n) w}, 𝔇.wallsAt N w = ∅ := by
    intro τ _
    refine ⟨hV.inter (isOpen_lt continuous_const
      (continuous_const.mul (continuous_intPairing _))), ?_, fun w hw => ?_⟩
    · refine hVc.inter (convex_halfSpace_gt ⟨fun p r => ?_, fun c p => ?_⟩ _)
      · rw [intPairing_add_right, mul_add]
      · rw [intPairing_smul_right, smul_eq_mul, mul_left_comm]
    · refine Finset.eq_empty_of_forall_notMem fun W hW => ?_
      have h0 := hnormal W (hsub w hw.1 hW) ▸ W.intPairing_eq_zero (mem_wallsAt.1 hW).2.1
      have h := hw.2
      rw [Set.mem_ofPred_eq, h0, mul_zero] at h
      exact lt_irrefl _ h
  have hmem : ∀ (w : ι → ℝ) (τ : SignType), τ ≠ 0 → w ∈ V →
      SignType.sign (intPairing (wallNormal n) w) = τ →
      w ∈ V ∩ {w | 0 < ((τ : ℤ) : ℝ) * intPairing (wallNormal n) w} := by
    intro w τ hτ hw hs
    refine ⟨hw, ?_⟩
    rw [Set.mem_ofPred_eq]
    rcases SignType.trichotomy τ with rfl | rfl | rfl
    · simpa using sign_eq_neg_one_iff.1 hs
    · exact absurd rfl hτ
    · simpa using sign_eq_one_iff.1 hs
  -- points next to `z` with prescribed signs
  have hclose : ∀ τ : SignType, τ ≠ 0 → ∃ w ∈ V, IsGenericOn 0 w ∧
      SignType.sign (intPairing (wallNormal n) w) = τ ∧
      ∀ p : ex →₀ ℕ, p.degree ≤ N → p ≠ 0 →
        (intPairing (wallNormal p) z ≠ 0 →
          0 < intPairing (wallNormal p) w * intPairing (wallNormal p) z) ∧
        (intPairing (wallNormal p) z = 0 →
          SignType.sign (intPairing (wallNormal p) w) = τ) := by
    intro τ hτ
    set P := (Finsupp.finite_of_degree_le (σ := ex) N).toFinset
    let U : Set (ι → ℝ) := (V ∩ ⋂ p ∈ P.filter fun p => intPairing (wallNormal p) z ≠ 0,
      {w | 0 < intPairing (wallNormal p) w * intPairing (wallNormal p) z}) ∩
        {w | 0 < ((τ : ℤ) : ℝ) * intPairing (wallNormal n) w}
    have hU₀ : V ∩ ⋂ p ∈ P.filter fun p => intPairing (wallNormal p) z ≠ 0,
        {w | 0 < intPairing (wallNormal p) w * intPairing (wallNormal p) z} ∈ 𝓝 z := by
      refine inter_mem (hV.mem_nhds hzV) ((Filter.biInter_finset_mem _).2 fun p hp => ?_)
      exact (isOpen_lt continuous_const ((continuous_intPairing _).mul continuous_const)).mem_nhds
        (mul_self_pos.2 (Finset.mem_filter.1 hp).2)
    have hUne : ∃ w, w ∈ U := by
      set c : ι → ℝ := Int.cast ∘ wallNormal n
      have hc : 0 < intPairing (wallNormal n) c := by
        refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) fun h => ?_
        exact wallNormal_ne_zero (ne_zero_of_gcd_eq_one hn)
          (funext fun i => by simpa [c] using congrFun (dotProduct_self_eq_zero.1 h.symm) i)
      have hlim : Tendsto (fun s : ℝ => z + (s * ((τ : ℤ) : ℝ)) • c) (𝓝[>] 0) (𝓝 z) := by
        have hcont : Continuous fun s : ℝ => z + (s * ((τ : ℤ) : ℝ)) • c := by fun_prop
        simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      obtain ⟨s, hs, hs0⟩ := ((hlim.eventually hU₀).and (self_mem_nhdsWithin
        (a := (0 : ℝ)) (s := Set.Ioi 0))).exists
      refine ⟨_, hs, ?_⟩
      rw [Set.mem_ofPred_eq, intPairing_add_right, intPairing_smul_right, hz.1, zero_add]
      have hτ2 : (0 : ℝ) < ((τ : ℤ) : ℝ) * ((τ : ℤ) : ℝ) := by
        rcases SignType.trichotomy τ with rfl | rfl | rfl
        · simp
        · exact absurd rfl hτ
        · simp
      have := mul_pos (mul_pos (Set.mem_Ioi.1 hs0) hτ2) hc
      linarith
    have hUo : IsOpen U := (hV.inter (isOpen_biInter_finset fun p _ => isOpen_lt continuous_const
      ((continuous_intPairing _).mul continuous_const))).inter
        (isOpen_lt continuous_const (continuous_const.mul (continuous_intPairing _)))
    obtain ⟨w, ⟨⟨hw, hwp⟩, hwn⟩, hwg⟩ := exists_isGenericOn_zero_mem hUo hUne.choose_spec
    have hsign : SignType.sign (intPairing (wallNormal n) w) = τ := by
      rw [Set.mem_ofPred_eq] at hwn
      rcases SignType.trichotomy τ with rfl | rfl | rfl
      · exact sign_eq_neg_one_iff.2 (by simpa using hwn)
      · exact absurd rfl hτ
      · exact sign_eq_one_iff.2 (by simpa using hwn)
    refine ⟨w, hw, hwg, hsign, fun p hp hp0 => ⟨fun h => Set.mem_iInter₂.1 hwp p
      (Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 hp, h⟩), fun h => ?_⟩⟩
    obtain ⟨c, rfl⟩ := hz.exists_eq_nsmul hn h
    have hc0 : (0 : ℝ) < c := Nat.cast_pos.2 (Nat.pos_of_ne_zero fun e => hp0 (by simp [e]))
    rw [wallNormal_nsmul, intPairing_zsmul_left, Int.cast_natCast, sign_mul, sign_pos hc0,
      one_mul, hsign]
  obtain ⟨a₀, ha₀, hga₀, has₀, haz⟩ := hclose (-σ) (by simpa using hσ)
  obtain ⟨b₀, hb₀, hgb₀, hbs₀, hbz⟩ := hclose σ hσ
  obtain ⟨hAo, hAc, hAn⟩ := hside (-σ) (by simpa using hσ)
  obtain ⟨hBo, hBc, hBn⟩ := hside σ hσ
  have hA := agreeTo_pathTransport_of_wallsAt_eq_empty hF hAo hAc hAn
    (hmem a _ (by simpa using hσ) ha has) (hmem a₀ _ (by simpa using hσ) ha₀ has₀) hga hga₀
  have hB' := agreeTo_pathTransport_of_wallsAt_eq_empty hF hBo hBc hBn
    (hmem b₀ _ hσ hb₀ hbs₀) (hmem b _ hσ hb hbs) hgb₀ hgb
  have hC : AgreeTo N (pathTransport B q 𝔇.wallFunctionAt a₀ b₀)
      (wallAutomorphism q n (𝔇.wallProductAt N x) σ) := by
    intro m μ hμ
    rw [hF.coeff_pathTransport_cross hB hn hz hga₀ hgb₀ hσ (ν := μ)
      (fun p hp hp0 => haz p ((Finsupp.degree_mono hp).trans hμ) hp0)
      (fun p hp hp0 => hbz p ((Finsupp.degree_mono hp).trans hμ) hp0) m le_rfl]
    refine coeff_wallAutomorphism_congr q (ne_zero_of_gcd_eq_one hn)
      (hF.1 n z) (𝔇.constantCoeff_wallProductAt N x) σ m fun j hj => ?_
    rw [𝔇.coeff_wallFunctionAt hn hz (hj.trans hμ), wallProductAt, hwalls, ← wallProductAt]
  have h := AgreeTo.crossingComp (B := B) hB' (AgreeTo.crossingComp (B := B) hC hA)
  rwa [hF.crossingComp_pathTransport hB hga hga₀ hgb₀,
    hF.crossingComp_pathTransport hB hga hgb₀ hgb, crossingComp_one_right,
    crossingComp_one_left] at h

/-- Next to the end points of an admissible path the transport of the wall functions is the
path-ordered product. -/
theorem exists_agreeTo_pathOrderedProduct (hB : ∀ i j : ex, B i j = -B j i)
    (hF : IsConsistentFamily B q 𝔇.wallFunctionAt) {γ : ℝ → ι → ℝ} (hγ : 𝔇.IsAdmissiblePath γ)
    {N : ℕ} {l : List (ℝ × Wall B k)} (hl : 𝔇.IsCrossingList γ N l) :
    ∃ U₀ U₁ : Set (ι → ℝ), IsOpen U₀ ∧ IsOpen U₁ ∧ γ 0 ∈ U₀ ∧ γ 1 ∈ U₁ ∧
      ∀ a ∈ U₀, ∀ b ∈ U₁, IsGenericOn 0 a → IsGenericOn 0 b →
        AgreeTo N (pathTransport B q 𝔇.wallFunctionAt a b) (pathOrderedProduct q γ l) := by
  classical
  obtain ⟨hsmooth, -, hsing, hend0, hend1, htrans⟩ := hγ
  set T := pathTransport B q 𝔇.wallFunctionAt
  choose V hVo hVc hVx hVsub hVin using 𝔇.exists_convex_nhds N
  choose P hPV hPg using fun x => exists_isGenericOn_zero_mem (hVo x) (hVx x)
  have hdiff : Differentiable ℝ γ := hsmooth.differentiable (by simp)
  set ts := (l.map Prod.fst).dedup with htsdef
  have hmem : ∀ t, t ∈ ts ↔ ∃ W, (t, W) ∈ l := fun t => by simp [htsdef]
  have hts : ts.Pairwise (· < ·) :=
    List.Pairwise.imp₂ (fun a b hle hne => lt_of_le_of_ne hle hne)
      ((List.pairwise_map.2 hl.2.1).sublist (List.dedup_sublist _)) (List.nodup_dedup _)
  have hexn : ∀ t, ∃ n : ex →₀ ℕ, t ∈ ts → ∃ W, (t, W) ∈ l ∧ W.normal = n := fun t => by
    by_cases ht : t ∈ ts
    · obtain ⟨W, hW⟩ := (hmem t).1 ht
      exact ⟨W.normal, fun _ => ⟨W, hW, rfl⟩⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose n hn using hexn
  have hat : ∀ t ∈ ts, (0 < t ∧ t < 1) ∧ ∃ W ∈ 𝔇.wallsAt N (γ t), W.normal = n t :=
    fun t ht => by
      obtain ⟨W, hW, hWn⟩ := hn t ht
      obtain ⟨ht0, ht1, hw1, hw2, hw3⟩ := (hl.2.2 (t, W)).1 hW
      exact ⟨⟨ht0, ht1⟩, W, mem_wallsAt.2 ⟨hw1, hw3, hw2⟩, hWn⟩
  have hnormal : ∀ t ∈ ts, ∀ W ∈ 𝔇.wallsAt N (γ t), W.normal = n t := fun t ht W hW => by
    obtain ⟨⟨ht0, ht1⟩, W₀, hW₀, hW₀n⟩ := hat t ht
    exact hW₀n ▸ normal_eq_of_notMem (hsing t ⟨ht0.le, ht1.le⟩) (mem_wallsAt.1 hW₀).1
      (mem_wallsAt.1 hW).1 (mem_wallsAt.1 hW₀).2.1 (mem_wallsAt.1 hW).2.1
  have hnone : ∀ s ∈ Set.Icc (0 : ℝ) 1, s ∉ ts → 𝔇.wallsAt N (γ s) = ∅ := by
    intro s hs hts'
    refine Finset.eq_empty_of_forall_notMem fun W hW => ?_
    obtain ⟨hw1, hw2, hw3⟩ := mem_wallsAt.1 hW
    rcases hs.1.lt_or_eq with hs0 | hs0
    · rcases hs.2.lt_or_eq with hs1 | hs1
      · exact hts' ((hmem s).2 ⟨W, (hl.2.2 (s, W)).2 ⟨hs0, hs1, hw1, hw3, hw2⟩⟩)
      · exact hend1 (hs1 ▸ Set.mem_biUnion hw1 hw2)
    · exact hend0 (hs0.symm ▸ Set.mem_biUnion hw1 hw2)
  -- near a point without walls all choices of points agree
  have hfree : ∀ x y : ι → ℝ, 𝔇.wallsAt N x = ∅ → ∀ w ∈ V x ∩ V y, IsGenericOn 0 w →
      AgreeTo N (T (P x) w) (fun _ => 1) ∧ AgreeTo N (T w (P x)) (fun _ => 1) := by
    intro x y hx w hw hwg
    have hV : ∀ z ∈ V x, 𝔇.wallsAt N z = ∅ := fun z hz =>
      Finset.subset_empty.1 (hx ▸ hVsub x z hz)
    exact ⟨agreeTo_pathTransport_of_wallsAt_eq_empty hF (hVo x) (hVc x) hV (hPV x) hw.1 (hPg x)
      hwg, agreeTo_pathTransport_of_wallsAt_eq_empty hF (hVo x) (hVc x) hV hw.1 (hPV x) hwg
        (hPg x)⟩
  have hstep : ∀ x y w : ι → ℝ, IsGenericOn 0 w → ∀ E : (ι → ℤ) → MvPowerSeries ex k,
      AgreeTo N (T (P x) w) (fun _ => 1) → AgreeTo N (T w (P y)) E →
      AgreeTo N (T (P x) (P y)) E := by
    intro x y w hw E h₁ h₂
    have h := AgreeTo.crossingComp (B := B) h₂ h₁
    rwa [hF.crossingComp_pathTransport hB (hPg x) hw (hPg y), crossingComp_one_right] at h
  suffices key : AgreeTo N (T (P (γ 0)) (P (γ 1))) (pathOrderedProduct q γ l) by
    refine ⟨V (γ 0), V (γ 1), hVo _, hVo _, hVx _, hVx _, fun a ha b hb hag hbg => ?_⟩
    have hnil : ∀ x, x ∉ 𝔇.support → 𝔇.wallsAt N x = ∅ := fun x hx =>
      Finset.eq_empty_of_forall_notMem fun W hW =>
        hx (Set.mem_biUnion (mem_wallsAt.1 hW).1 (mem_wallsAt.1 hW).2.1)
    have h₀ := (hfree _ (γ 0) (hnil _ hend0) a ⟨ha, ha⟩ hag).2
    have h₁ := (hfree _ (γ 1) (hnil _ hend1) b ⟨hb, hb⟩ hbg).1
    have h := AgreeTo.crossingComp (B := B) h₁ (AgreeTo.crossingComp (B := B) key h₀)
    rwa [hF.crossingComp_pathTransport hB hag (hPg _) (hPg _),
      hF.crossingComp_pathTransport hB hag (hPg _) hbg, crossingComp_one_right,
      crossingComp_one_left] at h
  set base := P (γ 0)
  set G : ℝ → (ι → ℤ) → MvPowerSeries ex k := fun t => T base (P (γ t)) with hG
  have hGstep : ∀ u v : ℝ, ∀ E : (ι → ℤ) → MvPowerSeries ex k,
      AgreeTo N (T (P (γ u)) (P (γ v))) E →
      AgreeTo N (G v) (crossingComp B E (G u)) := by
    intro u v E h
    have h' := AgreeTo.crossingComp (B := B) h (AgreeTo.refl N (G u))
    rwa [hG, hF.crossingComp_pathTransport hB (hPg _) (hPg _) (hPg _)] at h'
  have hmain := agreeTo_eventProduct (B := B) q N G
    (fun t => (n t, 𝔇.wallProductAt N (γ t),
      SignType.sign (intPairing (wallNormal (n t)) (deriv γ t)))) hts zero_le_one
    (fun t ht => (hat t ht).1) (fun u v hu huv hv hno => ?_) (fun t ht => ?_)
  · have hG0 : G 0 = fun _ => 1 := pathTransport_self _
    rw [hG0, crossingComp_one_right] at hmain
    refine hmain.trans ?_
    have hn0 : ∀ t ∈ ts, n t ≠ 0 := fun t ht => by
      obtain ⟨-, W, -, hWn⟩ := hat t ht
      exact hWn ▸ W.normal_ne_zero'
    have hl2 : ∀ x ∈ l, x.1 ∈ ts ∧ x.2.normal = n x.1 := fun x hx => by
      obtain ⟨hx0, hx1, hw1, hw2, hw3⟩ := (hl.2.2 x).1 hx
      have ht : x.1 ∈ ts := (hmem _).2 ⟨x.2, hx⟩
      exact ⟨ht, hnormal _ ht _ (mem_wallsAt.2 ⟨hw1, hw3, hw2⟩)⟩
    rw [pathOrderedProduct_eq_eventProduct hB q γ hts hn0 hl.2.1 hl2, blockEvents]
    intro m μ _
    refine congrArg (fun L => MvPowerSeries.coeff μ (eventProduct B q L m))
      (List.map_congr_left fun t ht => ?_)
    simp only [Prod.mk.injEq, true_and, and_true]
    rw [hl.prod_filter_eq (hat t ht).1.1 (hat t ht).1.2]
  · -- no wall between `u` and `v`
    refine isPreconnected_Icc.induction₂'
      (fun a b : ℝ => AgreeTo N (G a) (G b)) (fun s hs => ?_) (fun a b c _ _ _ => AgreeTo.trans)
      ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩
    have hs' : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.trans hs.1, hs.2.trans hv⟩
    have hes := hnone s hs' (hno s hs)
    filter_upwards [((hdiff.continuous.tendsto s).eventually
      ((hVo _).mem_nhds (hVx (γ s)))).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with w hw hwI
    have hew := hnone w ⟨hu.trans hwI.1, hwI.2.trans hv⟩ (hno w hwI)
    obtain ⟨c, hc, hcg⟩ := exists_isGenericOn_zero_mem ((hVo (γ s)).inter (hVo (γ w)))
      (show γ w ∈ V (γ s) ∩ V (γ w) from ⟨hw, hVx _⟩)
    have h₁ := hfree _ (γ w) hes c hc hcg
    have h₂ := hfree _ (γ s) hew c hc.symm hcg
    have e : ∀ a b : ℝ, AgreeTo N (T (P (γ a)) (P (γ b))) (fun _ => 1) →
        AgreeTo N (G a) (G b) := fun a b h => by
      have h' := hGstep a b _ h
      rw [crossingComp_one_left] at h'
      exact h'.symm
    exact ⟨e _ _ (hstep _ _ c hcg _ h₁.1 h₂.2), e _ _ (hstep _ _ c hcg _ h₂.1 h₁.2)⟩
  · -- one crossing
    obtain ⟨⟨ht0, ht1⟩, W₀, hW₀, hW₀n⟩ := hat t ht
    have hIcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht0.le, ht1.le⟩
    have hzero : intPairing (wallNormal (n t)) (γ t) = 0 :=
      hW₀n ▸ W₀.intPairing_eq_zero (mem_wallsAt.1 hW₀).2.1
    have hv0 : intPairing (wallNormal (n t)) (deriv γ t) ≠ 0 :=
      hW₀n ▸ htrans t hIcc W₀ (mem_wallsAt.1 hW₀).1 (mem_wallsAt.1 hW₀).2.1
    have hd := hasDerivAt_intPairing_comp (wallNormal (n t)) (hdiff t)
    have hnear : ∀ᶠ s in 𝓝 t, γ s ∈ V (γ t) :=
      (hdiff.continuous.tendsto t).eventually ((hVo _).mem_nhds (hVx _))
    obtain ⟨δ, hδ, hL, hR⟩ := exists_delta_of_eventually
      ((hnear.filter_mono nhdsWithin_le_nhds).and
        (TransversalZeros.eventually_sign_eq_left hd hzero hv0))
      ((hnear.filter_mono nhdsWithin_le_nhds).and
        (TransversalZeros.eventually_sign_eq_right hd hzero hv0))
    refine ⟨δ, hδ, fun u w hu hut htw hw => hGstep u w _ ?_⟩
    obtain ⟨hpu, hsu⟩ := hL u hu hut
    obtain ⟨hpw, hsw⟩ := hR w htw hw
    set σ := SignType.sign (intPairing (wallNormal (n t)) (deriv γ t)) with hσdef
    have hσ : σ ≠ 0 := sign_ne_zero.2 hv0
    have hprim : Finset.univ.gcd (n t) = 1 := hW₀n ▸ W₀.normal_primitive
    have hempty : ∀ s, γ s ∈ V (γ t) →
        intPairing (wallNormal (n t)) (γ s) ≠ 0 → 𝔇.wallsAt N (γ s) = ∅ := fun s hs h =>
      Finset.eq_empty_of_forall_notMem fun W hW =>
        h (hnormal t ht W (hVsub _ _ hs hW) ▸ W.intPairing_eq_zero (mem_wallsAt.1 hW).2.1)
    have hside : ∀ (s : ℝ) (τ : SignType), τ ≠ 0 → γ s ∈ V (γ t) →
        SignType.sign (intPairing (wallNormal (n t)) (γ s)) = τ →
        ∃ c, IsGenericOn 0 c ∧ c ∈ V (γ t) ∧
          SignType.sign (intPairing (wallNormal (n t)) c) = τ ∧
          AgreeTo N (T (P (γ s)) c) (fun _ => 1) ∧ AgreeTo N (T c (P (γ s))) (fun _ => 1) := by
      intro s τ hτ hs hsign
      have hne : intPairing (wallNormal (n t)) (γ s) ≠ 0 := fun h => hτ (by
        rw [← hsign, h, sign_zero])
      obtain ⟨c, ⟨⟨hc1, hc2⟩, hc3⟩, hcg⟩ := exists_isGenericOn_zero_mem
        (((hVo (γ s)).inter (hVo (γ t))).inter (isOpen_lt continuous_const
          (continuous_const.mul (continuous_intPairing (wallNormal (n t))))))
        (show γ s ∈ (V (γ s) ∩ V (γ t)) ∩ {c | (0 : ℝ) < intPairing (wallNormal (n t)) (γ s) *
            intPairing (wallNormal (n t)) c} from ⟨⟨hVx _, hs⟩, mul_self_pos.2 hne⟩)
      refine ⟨c, hcg, hc2, ?_, hfree _ (γ t) (hempty s hs hne) c ⟨hc1, hc2⟩ hcg⟩
      rw [← hsign]
      rw [Set.mem_ofPred_eq] at hc3
      rcases lt_or_gt_of_ne hne with h | h
      · rw [sign_neg h, sign_neg (neg_of_mul_pos_right hc3 h.le)]
      · rw [sign_pos h, sign_pos ((mul_pos_iff_of_pos_left h).1 hc3)]
    obtain ⟨c, hcg, hc, hcs, hPc, -⟩ := hside u _ (by simpa using hσ) hpu hsu
    obtain ⟨c', hcg', hc', hcs', -, hPc'⟩ := hside w _ hσ hpw hsw
    have h := agreeTo_pathTransport_cross hB hF (hsing t hIcc) hprim hzero (hnormal t ht)
      (hVo _) (hVc _) (hVx _) (hVsub _) (hVin _) hσ hc hc' hcg hcg' hcs hcs'
    have h' := AgreeTo.crossingComp (B := B) hPc' h
    rw [hF.crossingComp_pathTransport hB hcg hcg' (hPg _), crossingComp_one_left] at h'
    exact hstep _ _ c hcg _ hPc h'

/-- A diagram whose wall functions form a consistent family is consistent. -/
theorem isQuantumConsistent_of_isConsistentFamily (hB : ∀ i j : ex, B i j = -B j i)
    (hF : IsConsistentFamily B q 𝔇.wallFunctionAt) : 𝔇.IsQuantumConsistent q := by
  intro γ γ' hγ hγ' h0 h1 ν l l' hl hl' m
  obtain ⟨U₀, U₁, hU₀, hU₁, hx₀, hx₁, h⟩ := exists_agreeTo_pathOrderedProduct hB hF hγ hl
  obtain ⟨U₀', U₁', hU₀', hU₁', hx₀', hx₁', h'⟩ := exists_agreeTo_pathOrderedProduct hB hF hγ' hl'
  obtain ⟨a, ha, hag⟩ := exists_isGenericOn_zero_mem (hU₀.inter hU₀')
    (show γ 0 ∈ U₀ ∩ U₀' from ⟨hx₀, h0 ▸ hx₀'⟩)
  obtain ⟨b, hb, hbg⟩ := exists_isGenericOn_zero_mem (hU₁.inter hU₁')
    (show γ 1 ∈ U₁ ∩ U₁' from ⟨hx₁, h1 ▸ hx₁'⟩)
  rw [← h a ha.1 b hb.1 hag hbg m ν le_rfl, h' a ha.2 b hb.2 hag hbg m ν le_rfl]

end ScatteringDiagram

end Cluster
