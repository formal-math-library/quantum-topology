/-
A component of a surface cut along circles, as the interior of a compact surface.
-/
import Canon.Bridge.Proofs.Surface.RiemannSurfaceOrientable
import Canon.Lemmas.BordismPresentation.Markings.Proofs.CollaredType
import Canon.Lemmas.HeegaardFloer.SmoothEmbedding
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Lemmas.Surface.CircleBands
import Canon.Lemmas.Surface.EulerType
import Canon.Lemmas.Surface.InteriorType
import Canon.Lemmas.Sutured.NotTaut.PieceSides

/-!
# A piece as a compact surface

Let finitely many disjoint circles lie in a Riemann surface and let a component of the rest have
compact closure.  Without thin open bands about the circles it is a compact surface; stretching
the bands maps this surface onto the closure, one to one away from the boundary, the boundary
into the circles.  So the component has the Euler characteristic `2 - 2 g - n`, and its ends at
the circles are the `n` boundary circles.

## Main results

* `Sutured.exists_pieceCore`: the compact surface and the map.
-/

open Set Filter Topology Function
open Surface (oddExt bandMap bandMap_band bandMap_of_notMem continuousAt_oddExt
  continuousAt_bandMap exists_bands)
open scoped Manifold ContDiff

noncomputable section

namespace Sutured

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [SecondCountableTopology S]

open Classical in
/-- **The compact core of a piece.**  A component of the complement of disjoint circles with
compact closure is the interior of a compact surface, mapped into its closure with the boundary
on the circles, and has one end for each boundary circle of that surface. -/
theorem exists_pieceCore {K : Type} [Fintype K] {c : K → Circle → S}
    (hc : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c k))
    (hd : Pairwise fun i j => Disjoint (range (c i)) (range (c j))) {x : S}
    (hx : x ∉ ⋃ k, range (c k))
    (hcpt : IsCompact (closure (connectedComponentIn (⋃ k, range (c k))ᶜ x))) :
    ∃ (Q : Set S) (g n : ℕ) (G : C(Q, S)), Surface.IsOfType ↥Q g n 0 ∧
      (∀ y y' : Q, Surface.IsPlanarAt y → G y = G y' → y = y') ∧
      (∀ y : Q, ¬ Surface.IsPlanarAt y → G y ∈ ⋃ k, range (c k)) ∧
      AlgebraicTopology.eulerCharacteristic
        ↥(connectedComponentIn (⋃ k, range (c k))ᶜ x) = 2 - 2 * g - n ∧
      ∑ k, circleEnds (connectedComponentIn (⋃ k, range (c k))ᶜ x) (range (c k)) = n := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  obtain ⟨e, he, hed, he0⟩ := exists_bands hc hd
  set W := ⋃ k, range (c k)
  set C := connectedComponentIn Wᶜ x
  have hinj : Injective fun q : K × Circle × ℝ => e q.1 q.2 := fun a b h => by
    have hk : a.1 = b.1 := by_contra fun hne =>
      disjoint_left.1 (hed hne) (mem_range_self a.2) ⟨b.2, h.symm⟩
    exact Prod.ext hk ((he b.1).injective (by rw [← hk]; simpa [hk] using h))
  have hW : ∀ k p, e k p ∈ W ↔ p.2 = 0 := fun k p => by
    refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨k, p.1, by rw [← he0, ← h]⟩⟩
    obtain ⟨l, z, hz⟩ := mem_iUnion.1 h
    rw [← he0] at hz
    have h' := hinj (a₁ := (l, (z, (0 : ℝ)))) (a₂ := (k, p)) hz
    exact (congrArg (fun q : K × Circle × ℝ => q.2.2) h').symm
  have hWc : IsClosed W :=
    isClosed_iUnion_of_finite fun k => (isCompact_range (hc k).isEmbedding.continuous).isClosed
  have hCo : IsOpen C := hWc.isOpen_compl.connectedComponentIn
  have hCW : C ⊆ Wᶜ := connectedComponentIn_subset _ _
  -- the two signs
  let σ : Bool → ℝ := fun b => if b then 1 else -1
  have hσ : ∀ b, σ b ≠ 0 := fun b => by cases b <;> simp [σ]
  have hσabs : ∀ b, |σ b| = 1 := fun b => by cases b <;> simp [σ]
  have hσinj : ∀ b b' : Bool, ∀ u v : ℝ, 0 < u → 0 < v → σ b * u = σ b' * v → b = b' :=
    fun b b' u v hu hv h => by cases b <;> cases b' <;> simp [σ] at h ⊢ <;> linarith
  have hsgn : ∀ t : ℝ, t ≠ 0 → ∃ b, t = σ b * |t| := fun t ht => by
    rcases lt_or_gt_of_ne ht with h | h
    · exact ⟨false, by simp [σ, abs_of_neg h]⟩
    · exact ⟨true, by simp [σ, abs_of_pos h]⟩
  -- each half of a band is on one side
  have hhalf : ∀ k b z u, 0 < u → (e k (z, σ b * u) ∈ C ↔ e k (1, σ b) ∈ C) := by
    intro k b z u hu
    set H := (fun p : Circle × ℝ => e k (p.1, σ b * p.2)) '' univ ×ˢ Ioi (0 : ℝ)
    have hH : IsPreconnected H := (isPreconnected_univ.prod isPreconnected_Ioi).image _
      ((he k).continuous.comp (by fun_prop)).continuousOn
    have hsub : H ⊆ Wᶜ := by
      rintro _ ⟨p, hp, rfl⟩ hpW
      exact mul_ne_zero (hσ b) hp.2.ne' ((hW _ _).1 hpW)
    have h1 : e k (z, σ b * u) ∈ H := ⟨(z, u), ⟨mem_univ _, hu⟩, rfl⟩
    have h2 : e k (1, σ b) ∈ H := ⟨(1, 1), ⟨mem_univ _, mem_Ioi.2 one_pos⟩, by simp⟩
    constructor <;> intro h <;> show _ ∈ C <;>
      simp only [C, connectedComponentIn_eq h]
    exacts [hH.subset_connectedComponentIn h1 hsub h2, hH.subset_connectedComponentIn h2 hsub h1]
  -- the ends
  have hends : ∀ k, circleEnds C (range (c k)) =
      (if e k (1, σ true) ∈ C then (1 : ℤ) else 0) + if e k (1, σ false) ∈ C then 1 else 0 := by
    intro k
    have hband : ∀ p : Circle × ℝ, e k p ∈ C → ∃ b, e k (1, σ b) ∈ C ∧ p.2 = σ b * |p.2| :=
      fun p hp => by
        have hp0 : p.2 ≠ 0 := fun h => hCW hp ((hW k p).2 h)
        obtain ⟨b, hb⟩ := hsgn p.2 hp0
        exact ⟨b, (hhalf k b p.1 _ (abs_pos.2 hp0)).1 (hb ▸ hp), hb⟩
    have hlim : ∀ b, e k (1, σ b) ∈ C → ∀ p : Circle × ℝ, p.2 = 0 ∨ p.2 = σ b * |p.2| →
        e k p ∈ closure C := by
      intro b hb p hp
      by_cases h0 : p.2 = 0
      · have hlim : Tendsto (fun u : ℝ => e k (p.1, σ b * u)) (𝓝[>] 0) (𝓝 (e k p)) := by
          refine (((he k).continuous.comp (by fun_prop : Continuous fun u : ℝ =>
            ((p.1, σ b * u) : Circle × ℝ))).tendsto' 0 _ ?_).mono_left nhdsWithin_le_nhds
          exact congrArg (e k) (Prod.ext rfl (by simp [h0]))
        exact mem_closure_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun u hu =>
          (hhalf k b p.1 u hu).2 hb)
      · refine subset_closure ?_
        have := (hhalf k b p.1 _ (abs_pos.2 h0)).2 hb
        rwa [← hp.resolve_left h0] at this
    have hcl : range (c k) ⊆ closure C ↔ e k (1, σ true) ∈ C ∨ e k (1, σ false) ∈ C := by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨_, ⟨p, rfl⟩, hp⟩ := mem_closure_iff.1 (h (mem_range_self 1)) (range (e k))
          (he k).isOpen_range ⟨(1, 0), he0 k 1⟩
        obtain ⟨b, hb, -⟩ := hband p hp
        cases b
        exacts [Or.inr hb, Or.inl hb]
      · rintro _ ⟨z, rfl⟩
        rw [← he0]
        exact h.elim (fun hb => hlim true hb _ (Or.inl rfl))
          fun hb => hlim false hb _ (Or.inl rfl)
    have hint : range (c k) ⊆ interior (closure C) ↔
        e k (1, σ true) ∈ C ∧ e k (1, σ false) ∈ C := by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have hev : ∀ b, e k (1, σ b) ∈ C := fun b => by
          have hlim : Tendsto (fun u : ℝ => e k (1, σ b * u)) (𝓝[>] 0) (𝓝 (c k 1)) := by
            refine (((he k).continuous.comp (by fun_prop : Continuous fun u : ℝ =>
              ((1, σ b * u) : Circle × ℝ))).tendsto' 0 _ ?_).mono_left nhdsWithin_le_nhds
            simp [he0]
          obtain ⟨u, hu, hu0 : (0 : ℝ) < u⟩ := ((hlim.eventually
            (isOpen_interior.mem_nhds (h (mem_range_self 1)))).and self_mem_nhdsWithin).exists
          refine (hhalf k b 1 u hu0).1 (mem_component_of_mem_closure hWc (interior_subset hu) ?_)
          exact fun hw => mul_ne_zero (hσ b) hu0.ne' ((hW _ _).1 hw)
        exact ⟨hev true, hev false⟩
      · rintro _ ⟨z, rfl⟩
        refine mem_interior.2 ⟨range (e k), ?_, (he k).isOpen_range, (z, 0), he0 k z⟩
        rintro _ ⟨p, rfl⟩
        by_cases h0 : p.2 = 0
        · exact hlim true h.1 p (Or.inl h0)
        · obtain ⟨b, hb⟩ := hsgn p.2 h0
          exact hlim b (by cases b; exacts [h.2, h.1]) p (Or.inr hb)
    simp only [circleEnds, hcl, hint]
    by_cases h1 : e k (1, σ true) ∈ C <;> by_cases h2 : e k (1, σ false) ∈ C <;> simp [h1, h2]
  -- the core
  set Q := C \ ⋃ k, e k '' univ ×ˢ Ioo (-1 : ℝ) 1
  have hband : ∀ k p, e k p ∈ Q ↔ e k p ∈ C ∧ 1 ≤ |p.2| := fun k p => by
    refine ⟨fun h => ⟨h.1, le_of_not_gt fun hlt => h.2 (mem_iUnion.2
      ⟨k, p, ⟨mem_univ _, abs_lt.1 hlt⟩, rfl⟩)⟩, fun h => ⟨h.1, fun hmem => ?_⟩⟩
    obtain ⟨l, q, hq, hqp⟩ := mem_iUnion.1 hmem
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (hinj (a₁ := (l, q)) (a₂ := (k, p)) hqp)
    exact h.2.not_gt (abs_lt.2 hq.2)
  have hout : ∀ y ∈ C, (∀ k, y ∉ range (e k)) → y ∈ Q := fun y hy h =>
    ⟨hy, fun hmem => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 hmem
      exact h k (image_subset_range _ _ hk)⟩
  have hQcpt : IsCompact Q := by
    have hQ : Q = closure C \ ⋃ k, e k '' univ ×ˢ Ioo (-1 : ℝ) 1 := by
      refine (sdiff_subset_sdiff_left subset_closure).antisymm fun y hy => ⟨?_, hy.2⟩
      by_contra hyC
      obtain ⟨k, z, rfl⟩ := mem_iUnion.1
        (not_not.1 fun hyW => hyC (mem_component_of_mem_closure hWc hy.1 hyW))
      exact hy.2 (mem_iUnion.2 ⟨k, (z, 0), ⟨mem_univ _, by norm_num⟩, he0 k z⟩)
    rw [hQ]
    exact hcpt.diff (isOpen_iUnion fun k => (he k).isOpenMap _ (isOpen_univ.prod isOpen_Ioo))
  -- the maps
  let φG : ℝ → ℝ := oddExt fun t => min t (2 * t - 2)
  let φh : ℝ → ℝ := oddExt fun t => max t (t / 2 + 1)
  let φr : ℝ → ℝ := oddExt fun t => max t 1
  have hφ2 : ∀ t : ℝ, 2 ≤ |t| → φG t = t ∧ φh t = t ∧ φr t = t := fun t ht => by
    simp only [φG, φh, φr, oddExt]
    rcases le_abs.1 ht with h | h
    · simp only [if_neg (show ¬ t < 0 by linarith)]
      refine ⟨min_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)⟩
    · simp only [if_pos (show t < 0 by linarith)]
      rw [min_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
      simp
  have hcont : ∀ f : ℝ → ℝ, Continuous f → (∀ t, 2 ≤ |t| → oddExt f t = t) →
      ∀ y ∈ C, ContinuousAt (bandMap e (oddExt f)) y := fun f hf h2 y hy =>
    continuousAt_bandMap he hinj h2 fun k p hp =>
      continuousAt_oddExt hf fun h0 => hCW hy (hp ▸ (hW k p).2 h0)
  have hside : ∀ k z t u, t ≠ 0 → u ≠ 0 → (0 < u ↔ 0 < t) → e k (z, t) ∈ C →
      e k (z, u) ∈ C := by
    intro k z t u ht hu htu h
    obtain ⟨b, hb⟩ := hsgn t ht
    have hub : u = σ b * |u| := by
      cases b <;> simp only [σ, Bool.false_eq_true, if_false, if_true] at hb ⊢
      · rw [abs_of_neg (lt_of_le_of_ne (not_lt.1 fun h' => by
          linarith [htu.1 h', abs_nonneg t]) hu)]
        ring
      · rw [abs_of_pos (htu.2 (by linarith [abs_pos.2 ht]))]
        ring
    rw [hub]
    exact (hhalf k b z _ (abs_pos.2 hu)).2 ((hhalf k b z _ (abs_pos.2 ht)).1 (hb ▸ h))
  have hrQ : ∀ y ∈ C, bandMap e φr y ∈ Q := fun y hy => by
    by_cases hmem : ∃ k, y ∈ range (e k)
    · obtain ⟨k, ⟨z, t⟩, rfl⟩ := hmem
      have ht : t ≠ 0 := fun h => hCW hy ((hW k (z, t)).2 h)
      rw [bandMap_band hinj]
      have h1 : 1 ≤ |φr t| ∧ φr t ≠ 0 ∧ (0 < φr t ↔ 0 < t) := by
        simp only [φr, oddExt]
        rcases lt_or_gt_of_ne ht with h | h
        · have h1 : 1 ≤ max (-t) 1 := le_max_right _ _
          rw [if_pos h, abs_neg, abs_of_pos (one_pos.trans_le h1)]
          exact ⟨h1, by linarith, by constructor <;> intro <;> linarith⟩
        · have h1 : 1 ≤ max t 1 := le_max_right _ _
          rw [if_neg h.not_gt, abs_of_pos (one_pos.trans_le h1)]
          exact ⟨h1, by linarith, by constructor <;> intro <;> linarith⟩
      exact (hband _ _).2 ⟨hside k z t _ ht h1.2.1 h1.2.2 hy, h1.1⟩
    · push Not at hmem
      exact (bandMap_of_notMem φr hmem).symm ▸ hout y hy hmem
  have hrid : ∀ y ∈ Q, bandMap e φr y = y := fun y hy => by
    by_cases hmem : ∃ k, y ∈ range (e k)
    · obtain ⟨k, ⟨z, t⟩, rfl⟩ := hmem
      have h1 := ((hband _ _).1 hy).2
      rw [bandMap_band hinj]
      refine congrArg (e k) (Prod.ext rfl ?_)
      simp only [φr, oddExt]
      rcases le_abs.1 h1 with h | h
      · rw [if_neg (by linarith), max_eq_left h]
      · rw [if_pos (by linarith), max_eq_left h, neg_neg]
    · push Not at hmem
      exact bandMap_of_notMem φr hmem
  have hQconn : IsConnected Q := by
    have hQr : bandMap e φr '' C = Q :=
      (image_subset_iff.2 hrQ).antisymm fun y hy => ⟨y, hy.1, hrid y hy⟩
    rw [← hQr]
    exact (isConnected_connectedComponentIn_iff.2 hx).image _ fun y hy =>
      (hcont _ (by fun_prop) (fun t ht => (hφ2 t ht).2.2) y hy).continuousWithinAt
  -- the type
  let ι := {kb : K × Bool // e kb.1 (1, σ kb.2) ∈ C}
  let κ : ι → Circle × ℝ → S := fun i p => e i.1.1 (p.1, σ i.1.2 * Real.exp p.2)
  have hκ : ∀ i, IsOpenEmbedding (κ i) := fun i => (he i.1.1).comp
    ((Homeomorph.refl Circle).isOpenEmbedding.prodMap
      ((Homeomorph.mulLeft₀ (σ i.1.2) (hσ _)).isOpenEmbedding.comp Real.isOpenEmbedding_exp))
  have hκd : Pairwise fun i j => Disjoint (range (κ i)) (range (κ j)) := fun i j hij =>
    disjoint_left.2 fun y ⟨p, hp⟩ ⟨q, hq⟩ => hij (Subtype.ext (by
      have h := hinj (a₁ := (i.1.1, (p.1, σ i.1.2 * Real.exp p.2)))
        (a₂ := (j.1.1, (q.1, σ j.1.2 * Real.exp q.2))) (hp.trans hq.symm)
      exact Prod.ext (congrArg (fun r : K × Circle × ℝ => r.1) h)
        (hσinj _ _ _ _ (Real.exp_pos _) (Real.exp_pos _)
          (congrArg (fun r : K × Circle × ℝ => r.2.2) h))))
  have hκQ : ∀ i p, κ i p ∈ Q ↔ 0 ≤ p.2 := fun i p => by
    refine (hband _ _).trans ?_
    simp only [abs_mul, hσabs, one_mul, Real.abs_exp, Real.one_le_exp_iff]
    exact and_iff_right ((hhalf _ _ _ _ (Real.exp_pos _)).2 i.2)
  have hor : ∀ y ∈ Q, y ∈ interior Q ∨ ∃ i z, κ i (z, 0) = y := fun y hy => by
    by_cases hex : ∃ k z t, e k (z, t) = y ∧ |t| = 1
    · obtain ⟨k, z, t, rfl, ht⟩ := hex
      obtain ⟨b, hb⟩ := hsgn t (by intro h; simp [h] at ht)
      rw [ht, mul_one] at hb
      subst hb
      refine Or.inr ⟨⟨(k, b), (hhalf k b z 1 one_pos).1 (by simpa using hy.1)⟩, z, ?_⟩
      simp [κ]
    · refine Or.inl (mem_interior.2 ⟨C ∩ (⋃ k, e k '' univ ×ˢ Icc (-1 : ℝ) 1)ᶜ, ?_,
        hCo.inter (isClosed_iUnion_of_finite fun k =>
          ((isCompact_univ.prod isCompact_Icc).image (he k).continuous).isClosed).isOpen_compl,
        hy.1, fun hmem => ?_⟩)
      · exact fun w hw => ⟨hw.1, fun h => hw.2 (iUnion_mono
          (fun k => image_mono (prod_mono subset_rfl Ioo_subset_Icc_self)) h)⟩
      · obtain ⟨k, ⟨z, t⟩, ht, rfl⟩ := mem_iUnion.1 hmem
        exact hex ⟨k, z, t, rfl, le_antisymm (abs_le.2 ht.2) ((hband _ _).1 hy).2⟩
  obtain ⟨g, n, hgn, hnp⟩ := BordismPresentation.Markings.exists_isOfType_of_collars
    (Y := S) (fun p => ⟨chartAt ℂ p, mem_chart_source ℂ p⟩)
    Surface.isOrientableManifold_of_riemannSurface
    hκ hκd hQcpt hQconn hκQ hor
  have hn : n = Nat.card ι := by
    obtain ⟨Δ, P, hΔ, hΔd, hΔP, -, ⟨ε⟩⟩ := id hgn
    have h1 := Surface.card_connectedComponents_not_isPlanarAt_of_homeomorph Δ
      (P : Set (Surface.standard g)) (Surface.StandardModel.exists_chart g)
      (fun j => (hΔ j).continuous) (fun j => (hΔ j).injective) hΔd P.finite_toSet hΔP ε
    let U : Set S := ⋃ i, range fun z => κ i (z, 0)
    let eU : {y : Q // ¬ Surface.IsPlanarAt y} ≃ₜ U :=
      { toFun := fun b => ⟨b.1.1, by
          obtain ⟨i, z, hz⟩ := (hnp b.1).1 b.2
          exact mem_iUnion.2 ⟨i, z, hz⟩⟩
        invFun := fun w => ⟨⟨w.1, by
          obtain ⟨i, z, hz⟩ := mem_iUnion.1 w.2
          exact hz ▸ (hκQ i (z, 0)).2 le_rfl⟩, (hnp _).2 (by
          obtain ⟨i, z, hz⟩ := mem_iUnion.1 w.2
          exact ⟨i, z, hz⟩)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    have hcc : ∀ i : ι, Continuous fun z => κ i (z, 0) := fun i =>
      (hκ i).continuous.comp (by fun_prop)
    rw [FinitePieces.card_connectedComponents_congr eU,
      FinitePieces.card_connectedComponents (fun i => isConnected_range (hcc i))
        (fun i => (isCompact_range (hcc i)).isClosed)
        (fun i j hij => (hκd hij).mono (range_subset_iff.2 fun z => mem_range_self _)
          (range_subset_iff.2 fun z => mem_range_self _))] at h1
    exact h1.symm
  have hsum : ∑ k, circleEnds C (range (c k)) = n := by
    rw [hn, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
      Fintype.sum_prod_type, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hends, Fintype.sum_bool]
    push_cast
    ring
  -- the stretched map
  have hplanar : ∀ y : Q, Surface.IsPlanarAt y ↔ ∀ k p, e k p = y → |p.2| ≠ 1 := fun y => by
    refine ⟨fun h k p hp h1 => ?_, fun h => by_contra fun hy => ?_⟩
    · obtain ⟨b, hb⟩ := hsgn p.2 (by intro h0; simp [h0] at h1)
      rw [h1, mul_one] at hb
      have hC : e k (p.1, σ b * 1) ∈ C := by
        rw [mul_one, ← hb]
        exact hp.symm ▸ y.2.1
      exact (hnp y).2 ⟨⟨(k, b), (hhalf k b p.1 1 one_pos).1 hC⟩, p.1, by
        simp [κ, ← hb, hp]⟩ h
    · obtain ⟨i, z, hz⟩ := (hnp y).1 hy
      exact h i.1.1 (z, σ i.1.2 * Real.exp 0) hz (by simp [hσabs])
  let G : C(Q, S) := ⟨fun y => bandMap e φG y, continuous_iff_continuousAt.2 fun y =>
    (hcont _ (by fun_prop) (fun t ht => (hφ2 t ht).1) _ y.2.1).comp
      continuous_subtype_val.continuousAt⟩
  have hGC : ∀ y : Q, Surface.IsPlanarAt y →
      bandMap e φG y ∈ C ∧ bandMap e φh (bandMap e φG y) = y := fun y hy => by
    by_cases hmem : ∃ k, (y : S) ∈ range (e k)
    · obtain ⟨k, ⟨z, t⟩, hkt⟩ := hmem
      obtain ⟨hC, h1⟩ := (hband k (z, t)).1 (hkt ▸ y.2)
      have h1' : 1 < |t| := lt_of_le_of_ne h1 ((hplanar y).1 hy k _ hkt).symm
      rw [← hkt, bandMap_band hinj, bandMap_band hinj]
      simp only [φG, φh, oddExt]
      rcases lt_abs.1 h1' with h | h
      · have hpos : 0 < min t (2 * t - 2) := lt_min (by linarith) (by linarith)
        have hG0 : (if t < 0 then -min (-t) (2 * -t - 2) else min t (2 * t - 2)) =
            min t (2 * t - 2) := if_neg (by linarith)
        rw [hG0, if_neg hpos.not_gt]
        refine ⟨hside k z t _ (by linarith) hpos.ne' (iff_of_true hpos (by linarith)) hC,
          congrArg (e k) (Prod.ext rfl ?_)⟩
        show max (min t (2 * t - 2)) _ = t
        rcases le_total t 2 with h2 | h2
        · rw [min_eq_right (by linarith), max_eq_right (by linarith)]; ring
        · rw [min_eq_left (by linarith), max_eq_left (by linarith)]
      · have hpos : 0 < min (-t) (2 * -t - 2) := lt_min (by linarith) (by linarith)
        have hG0 : (if t < 0 then -min (-t) (2 * -t - 2) else min t (2 * t - 2)) =
            -min (-t) (2 * -t - 2) := if_pos (by linarith)
        rw [hG0, if_pos (neg_neg_of_pos hpos), neg_neg]
        refine ⟨hside k z t _ (by linarith) (by linarith)
          (iff_of_false (by linarith) (by linarith)) hC, congrArg (e k) (Prod.ext rfl ?_)⟩
        show -max (min (-t) (2 * -t - 2)) _ = t
        rcases le_total (-t) 2 with h2 | h2
        · rw [min_eq_right (by linarith), max_eq_right (by linarith)]; ring
        · rw [min_eq_left (by linarith), max_eq_left (by linarith), neg_neg]
    · push Not at hmem
      rw [bandMap_of_notMem φG hmem, bandMap_of_notMem φh hmem]
      exact ⟨y.2.1, rfl⟩
  have hGW : ∀ y : Q, ¬ Surface.IsPlanarAt y → G y ∈ W := fun y hy => by
    obtain ⟨i, z, hz⟩ := (hnp y).1 hy
    show bandMap e φG y ∈ W
    rw [← hz, bandMap_band hinj, hW]
    obtain ⟨⟨k, b⟩, hi⟩ := i
    cases b <;> norm_num [φG, σ, oddExt]
  have hinv : ∀ w ∈ C, ∃ h : bandMap e φh w ∈ Q, Surface.IsPlanarAt (⟨_, h⟩ : Q) ∧
      bandMap e φG (bandMap e φh w) = w := fun w hw => by
    by_cases hmem : ∃ k, w ∈ range (e k)
    · obtain ⟨k, ⟨z, t⟩, rfl⟩ := hmem
      have ht : t ≠ 0 := fun h => hCW hw ((hW k (z, t)).2 h)
      have key : 1 < |φh t| ∧ φh t ≠ 0 ∧ (0 < φh t ↔ 0 < t) ∧ φG (φh t) = t := by
        simp only [φG, φh, oddExt]
        rcases lt_or_gt_of_ne ht with h | h
        · have hm : 1 < max (-t) (-t / 2 + 1) := lt_max_of_lt_right (by linarith)
          rw [if_pos h, if_pos (by linarith), abs_neg, abs_of_pos (one_pos.trans hm), neg_neg]
          refine ⟨hm, by linarith, iff_of_false (by linarith) (by linarith), ?_⟩
          rcases le_total (-t) 2 with h2 | h2
          · rw [max_eq_right (by linarith), min_eq_right (by linarith)]; ring
          · rw [max_eq_left (by linarith), min_eq_left (by linarith), neg_neg]
        · have hm : 1 < max t (t / 2 + 1) := lt_max_of_lt_right (by linarith)
          rw [if_neg h.not_gt, if_neg (by linarith), abs_of_pos (one_pos.trans hm)]
          refine ⟨hm, by linarith, iff_of_true (by linarith) h, ?_⟩
          rcases le_total t 2 with h2 | h2
          · rw [max_eq_right (by linarith), min_eq_right (by linarith)]; ring
          · rw [max_eq_left (by linarith), min_eq_left (by linarith)]
      simp only [bandMap_band hinj]
      refine ⟨(hband _ _).2 ⟨hside k z t _ ht key.2.1 key.2.2.1 hw, key.1.le⟩,
        (hplanar _).2 fun l p hp => ?_, by rw [key.2.2.2]⟩
      obtain rfl : p = (z, φh t) :=
        congrArg Prod.snd (hinj (a₁ := (l, p)) (a₂ := (k, (z, φh t))) hp)
      exact key.1.ne'
    · push Not at hmem
      simp only [bandMap_of_notMem φh hmem, bandMap_of_notMem φG hmem]
      exact ⟨hout w hw hmem, (hplanar _).2 fun k p hp => absurd ⟨p, hp⟩ (hmem k), trivial⟩
  let θ : {y : Q // Surface.IsPlanarAt y} ≃ₜ C :=
    { toFun := fun y => ⟨bandMap e φG y.1, (hGC y.1 y.2).1⟩
      invFun := fun w => ⟨⟨_, (hinv w w.2).1⟩, (hinv w w.2).2.1⟩
      left_inv := fun y => Subtype.ext (Subtype.ext (hGC y.1 y.2).2)
      right_inv := fun w => Subtype.ext (hinv w w.2).2.2
      continuous_toFun := (G.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := ((continuous_iff_continuousAt.2 fun w : C =>
        (hcont _ (by fun_prop) (fun t ht => (hφ2 t ht).2.1) _ w.2).comp
          continuous_subtype_val.continuousAt).subtype_mk _).subtype_mk _ }
  refine ⟨Q, g, n, G, hgn, fun y y' hy h => ?_, hGW, ?_, hsum⟩
  · have hy' : Surface.IsPlanarAt y' := by_contra fun hn' => hCW (hGC y hy).1
      ((show bandMap e φG y = G y' from h) ▸ hGW y' hn')
    exact Subtype.ext ((hGC y hy).2.symm.trans
      ((congrArg (bandMap e φh) h).trans (hGC y' hy').2))
  · rw [(hgn.setOf_isPlanarAt.of_homeomorph θ).eulerCharacteristic_eq_of_punctured]
    simp

end Sutured

end
