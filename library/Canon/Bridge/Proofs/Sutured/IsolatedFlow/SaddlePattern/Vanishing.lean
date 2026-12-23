/-
Subdivided sheet flows have the vanishing pattern.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SaddlePattern.BoundaryValue
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SaddlePattern.Reverse

/-!
# Vanishing of domains on a subdivided sheet

The corners of a domain sum to the jumps of its entry value along the rim, so to zero; corners of
one sign then vanish.  In a triple the quadrants that reach sutures are zero, so positivity makes
the two sides of every arc out of a saddle equal.  The exit value, which is the entry value of the
reversed flow, then has no jumps, so it is zero, and every regular orbit leaves through the rim.

## Main results

* `Canon.Sutured.SheetFlow.sum_corners_eq_zero`
* `Canon.Sutured.SheetFlow.IsSubdivided.hasVanishingPattern`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured.SheetFlow

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {o : Manifold.Orientation (𝓡 3) N} {P : Piece N} {s : N → ℝ} {φ : N → ℂ}
  (G : SheetFlow o P.height s φ) {d : N → ℤ}

/-- **The corners of a domain sum to zero.** -/
theorem sum_corners_eq_zero (hφ : P.IsSheet φ) (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s)
    (hd : ∀ q ∈ G.regular, ∀ᶠ r in 𝓝[G.regular] q, d r = d q)
    (hd0 : ∀ q, P.height q = 0 → φ q = 1 → s q = 0 → ∀ᶠ r in 𝓝[G.regular] q, d r = 0)
    {v : Fin G.size → Bool → Bool → ℤ} (hv : ∀ z, G.HasQuadrants d z (v z)) :
    ∑ z, (v z true true - v z false true - v z true false + v z false false) = 0 := by
  classical
  obtain ⟨θ, hθ⟩ := exists_isFlowOf G.contMDiff_field
  obtain ⟨ψ, T, hψ⟩ := hφ.exists_rimFlow o
  choose foot hfoot using fun p : Fin G.size × Bool => G.exists_isFootAt hφ hs hθ p.1 p.2
  have hinj : Injective foot := fun p p' h => by
    have h' := hfoot p'
    rw [← h] at h'
    have hz : p.1 = p'.1 :=
      G.injective (tendsto_nhds_unique (hfoot p).1.2.2.2 h'.1.2.2.2)
    obtain ⟨t, ht, ht'⟩ := ((hfoot p).2.and h'.2).exists
    rw [← hz] at ht'
    exact Prod.ext hz (ht.2.2.2.symm.trans ht'.2.2.2)
  let F : Finset N := Finset.univ.image foot
  have hF : ∀ q, q ∈ F ↔ ∃ z, G.IsFoot θ z q := fun q => by
    refine ⟨fun h => ?_, fun ⟨z, hz⟩ => ?_⟩
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 h
      exact ⟨p.1, (hfoot p).1⟩
    · obtain ⟨σ, hσ⟩ := hz.exists_side G hφ hθ
      exact Finset.mem_image.2 ⟨(z, σ), Finset.mem_univ _, (hfoot (z, σ)).eq G hφ hθ hσ⟩
  let R : N → ℤ := Function.extend foot (fun p => v p.1 p.2 p.2) 0
  let L : N → ℤ := Function.extend foot (fun p => v p.1 (!p.2) p.2) 0
  have hside : ∀ p, ∀ᶠ r in 𝓝[≠] (0 : ℝ),
      G.entryValue θ d (ψ r (foot p)) = v p.1 (if 0 < r then p.2 else !p.2) p.2 := fun p =>
    G.eventually_entryValue_foot hφ hs.continuous hθ hψ hd (hv p.1) (hfoot p)
  have h := G.sum_jump_eq_zero hφ hs.continuous hθ hψ hd hd0 hF (R := R) (L := L)
    (fun a ha => by
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 ha
      filter_upwards [nhdsWithin_mono 0 (fun r (hr : r ∈ Ioi (0 : ℝ)) => hr.ne') (hside p),
        self_mem_nhdsWithin] with r hr (hr0 : 0 < r)
      rw [show R (foot p) = _ from hinj.extend_apply _ _ p, hr, if_pos hr0])
    (fun a ha => by
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 ha
      filter_upwards [nhdsWithin_mono 0 (fun r (hr : r ∈ Iio (0 : ℝ)) => hr.ne) (hside p),
        self_mem_nhdsWithin] with r hr (hr0 : r < 0)
      rw [show L (foot p) = _ from hinj.extend_apply _ _ p, hr, if_neg hr0.not_gt])
  rw [Finset.sum_image hinj.injOn, Fintype.sum_prod_type] at h
  refine Eq.trans (Finset.sum_congr rfl fun z _ => ?_) h
  simp only [Fintype.sum_bool, R, L, hinj.extend_apply]
  simp only [Bool.not_true, Bool.not_false]
  ring

/-- Every quadrant at a saddle has regular points arbitrarily near it. -/
theorem neBot_quadrant (hφ : P.IsSheet φ) (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) (z : Fin G.size)
    (a b : Bool) : (G.quadrant z a b).NeBot := by
  obtain ⟨θ, hθ⟩ := exists_isFlowOf G.contMDiff_field
  obtain ⟨ψ, T, hψ⟩ := hφ.exists_rimFlow o
  obtain ⟨q, hq⟩ := G.exists_isFootAt hφ hs hθ z b
  refine mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_iff_nhds.2 fun U hU => ?_)
  obtain ⟨t, ht, hev⟩ := hq.eventually_quadrant G hφ hs.continuous hθ hψ hU
  have hev' : ∀ᶠ r in 𝓝[if a = b then Ioi (0 : ℝ) else Iio 0] (0 : ℝ),
      θ t (ψ r q) ∈ U ∧ θ t (ψ r q) ∈ G.regular ∩
        {x | (G.chart z x 0 ≠ 0 ∧ decide (0 < G.chart z x 0) = a) ∧
          (G.chart z x 1 ≠ 0 ∧ decide (0 < G.chart z x 1) = b)} := by
    have hsub : (if a = b then Ioi (0 : ℝ) else Iio 0) ⊆ {0}ᶜ := by
      split_ifs
      · exact fun r hr => ne_of_gt hr
      · exact fun r hr => ne_of_lt hr
    filter_upwards [nhdsWithin_le_nhds hev,
      nhdsWithin_mono 0 hsub (G.eventually_not_isFoot hφ hθ hψ hq.1.1), self_mem_nhdsWithin]
      with r ⟨hrs, hrin, hrU, h1, h1b, h0⟩ hrf hr
    obtain ⟨h0ne, h0a⟩ := h0 (hsub hr)
    refine ⟨hrU.1, G.flow_mem_regular hφ hθ (hψ.mem_rim q hq.1.1 r) hrs hrf ht hrin,
      ⟨h0ne, h0a.trans ?_⟩, h1, h1b⟩
    split_ifs at hr with hab
    · rw [if_pos (show 0 < r from hr), hab]
    · rw [if_neg (show r < 0 from hr).not_gt]
      cases a <;> cases b <;> simp_all
  have : (𝓝[if a = b then Ioi (0 : ℝ) else Iio 0] (0 : ℝ)).NeBot := by
    split_ifs <;> infer_instance
  obtain ⟨r, hrU, hr⟩ := hev'.exists
  exact ⟨_, hrU, hr⟩

variable {G}

omit [T2Space N] [CompactSpace N] in
/-- In a quadrant a function has the value of that quadrant. -/
theorem HasQuadrants.eventually_eq {z : Fin G.size} {v : Bool → Bool → ℤ}
    (hv : G.HasQuadrants d z v) (a b : Bool) : ∀ᶠ q in G.quadrant z a b, d q = v a b := by
  filter_upwards [nhdsWithin_mono _ inter_subset_left hv, self_mem_nhdsWithin] with q hq hqm
  obtain ⟨-, ⟨h0, ha⟩, h1, hb⟩ := hqm
  rw [hq h0 h1, ha, hb]

omit [T2Space N] [CompactSpace N] in
/-- A domain is zero at the regular points that reach sutures. -/
theorem eq_zero_of_mem_reachesSuture
    (hd : ∀ q ∈ G.regular, ∀ᶠ r in 𝓝[G.regular] q, d r = d q)
    (hd0 : ∀ q, P.height q = 0 → φ q = 1 → s q = 0 → ∀ᶠ r in 𝓝[G.regular] q, d r = 0) {r : N}
    (hr : r ∈ G.reachesSuture) : d r = 0 := by
  obtain ⟨hr, q, hq, hq1, hsq, hcl⟩ := hr
  obtain ⟨U, hU, hUo, hqU⟩ :=
    eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 (hd0 q hq hq1 hsq))
  obtain ⟨y, hyU, hy⟩ := mem_closure_iff.1 hcl U hUo hqU
  have hyr := connectedComponentIn_subset _ _ hy
  rw [G.eq_of_isPreconnected hd isPreconnected_connectedComponentIn
    (connectedComponentIn_subset _ _) (mem_connectedComponentIn hr) hy]
  exact hU y hyU hyr

/-- Quadrants are exchanged in the reversed flow. -/
theorem HasQuadrants.reverse {z : Fin G.size} {v : Bool → Bool → ℤ}
    (hv : G.HasQuadrants d z v) (hsd : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ) s) :
    (G.reverse hsd).HasQuadrants d z fun a b => v b a := by
  unfold HasQuadrants
  rw [regular_reverse]
  refine hv.mono fun q hq ha hb => ?_
  change swapPlane (G.chart z q) 0 ≠ 0 at ha
  change swapPlane (G.chart z q) 1 ≠ 0 at hb
  show d q = v (decide (0 < swapPlane (G.chart z q) 1)) (decide (0 < swapPlane (G.chart z q) 0))
  simp only [swapPlane_zero, swapPlane_one] at ha hb ⊢
  exact hq hb ha

/-- In a triple without corners the two sides of every arc out of a saddle have equal values. -/
theorem IsTriple.sides_eq (hφ : P.IsSheet φ) (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s)
    (hd : ∀ q ∈ G.regular, ∀ᶠ r in 𝓝[G.regular] q, d r = d q)
    (hd0 : ∀ q, P.height q = 0 → φ q = 1 → s q = 0 → ∀ᶠ r in 𝓝[G.regular] q, d r = 0)
    (hnn : ∀ q ∈ G.regular, 0 ≤ d q) {v : Fin G.size → Bool → Bool → ℤ}
    (hv : ∀ z, G.HasQuadrants d z (v z))
    (hk : ∀ z, v z true true - v z false true - v z true false + v z false false = 0)
    {z₁ z₂ z₃ : Fin G.size} (h : G.IsTriple z₁ z₂ z₃) {z : Fin G.size}
    (hz : z = z₁ ∨ z = z₂ ∨ z = z₃) :
    v z true true = v z true false ∧ v z false true = v z false false := by
  have hval : ∀ z a b, (∀ᶠ q in G.quadrant z a b, q ∈ G.reachesSuture) → v z a b = 0 := by
    intro z a b hev
    have := G.neBot_quadrant hφ hs z a b
    obtain ⟨q, hq, hq'⟩ := (((hv z).eventually_eq a b).and hev).exists
    rw [← hq, eq_zero_of_mem_reachesSuture hd hd0 hq']
  have hpos : ∀ z a b, 0 ≤ v z a b := by
    intro z a b
    have := G.neBot_quadrant hφ hs z a b
    have hreg : ∀ᶠ q in G.quadrant z a b, q ∈ G.regular :=
      mem_of_superset self_mem_nhdsWithin inter_subset_left
    obtain ⟨q, hq, hq'⟩ := (((hv z).eventually_eq a b).and hreg).exists
    rw [← hq]
    exact hnn q hq'
  have hjoin : ∀ z z' a b a' b', (∀ᶠ q in G.quadrant z a b,
      ∀ᶠ r in G.quadrant z' a' b', r ∈ connectedComponentIn G.regular q) →
      v z a b = v z' a' b' := by
    intro z z' a b a' b' hev
    have := G.neBot_quadrant hφ hs z a b
    have := G.neBot_quadrant hφ hs z' a' b'
    have hreg : ∀ᶠ q in G.quadrant z a b, q ∈ G.regular :=
      mem_of_superset self_mem_nhdsWithin inter_subset_left
    obtain ⟨q, ⟨hq, hqr⟩, hev'⟩ := ((((hv z).eventually_eq a b).and hreg).and hev).exists
    obtain ⟨r, hr, hr'⟩ := (((hv z').eventually_eq a' b').and hev').exists
    rw [← hq, ← hr]
    exact G.eq_of_isPreconnected hd isPreconnected_connectedComponentIn
      (connectedComponentIn_subset _ _) (mem_connectedComponentIn hqr) hr'
  have e1 := hval z₂ false true h.middle_first
  have e2 := hval z₂ true false h.middle_second
  have e3 := hval z₁ true true h.first
  have e4 := hval z₃ false false h.last
  have e5 := hjoin _ _ _ _ _ _ h.join_first
  have e6 := hjoin _ _ _ _ _ _ h.join_last
  have k1 := hk z₁
  have k2 := hk z₂
  have k3 := hk z₃
  have p1 := hpos z₂ true true
  have p2 := hpos z₂ false false
  rcases hz with rfl | rfl | rfl <;> constructor <;> linarith

/-- **A subdivided sheet flow has the vanishing pattern.** -/
theorem IsSubdivided.hasVanishingPattern (hG : G.IsSubdivided) (hφ : P.IsSheet φ)
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s)
    (hzero : ∀ q ∈ P.rim φ, ∃ y ∈ connectedComponentIn (P.rim φ) q, s y = 0) :
    G.HasVanishingPattern := by
  intro d k ⟨hd, hd0, hquad⟩ hnn hsign
  choose v hv hk using hquad
  have hsum : ∑ z, k z = 0 := by
    rw [← G.sum_corners_eq_zero hφ hs hd hd0 hv]
    exact Finset.sum_congr rfl fun z _ => (hk z).symm
  have hk0 : ∀ z, k z = 0 := fun z => by
    rcases hsign with h | h
    · exact (Finset.sum_eq_zero_iff_of_nonpos fun z _ => h z).1 hsum z (Finset.mem_univ z)
    · exact (Finset.sum_eq_zero_iff_of_nonneg fun z _ => h z).1 hsum z (Finset.mem_univ z)
  refine ⟨hk0, fun r hr => ?_⟩
  have hsides : ∀ z, v z true true = v z true false ∧ v z false true = v z false false :=
    fun z => by
      obtain ⟨z₁, z₂, z₃, h, hz⟩ := hG z
      exact h.sides_eq hφ hs hd hd0 hnn hv (fun z => (hk z).trans (hk0 z)) hz
  -- the exit value
  set G' := G.reverse (hs.mdifferentiable (by simp))
  obtain ⟨θ, hθ⟩ := exists_isFlowOf G.contMDiff_field
  obtain ⟨ψ, T, hψ⟩ := hφ.exists_rimFlow (-o)
  have hreg : G'.regular = G.regular := G.regular_reverse _
  have hd' : ∀ q ∈ G'.regular, ∀ᶠ r in 𝓝[G'.regular] q, d r = d q := hreg ▸ hd
  have hd0' : ∀ q, P.height q = 0 → φ q = 1 → -s q = 0 → ∀ᶠ r in 𝓝[G'.regular] q, d r = 0 :=
    fun q hq hq1 hsq => hreg ▸ hd0 q hq hq1 (neg_eq_zero.1 hsq)
  have hθ' : IsFlowOf (fun t => θ (-t)) G'.field := hθ.reverse
  obtain ⟨⟨hr0, hr1⟩, hrno⟩ := hr
  simp only [mem_iUnion, not_exists, mem_union, not_or] at hrno
  obtain ⟨τ, hτ, hq, hq1, hqs, hin⟩ :=
    G.exists_rim_forward hφ hs hθ hr0 hr1 fun z => (hrno z).2
  set q := θ τ r
  have hback : θ (-τ) q = r := by rw [← hθ.map_add, neg_add_cancel, hθ.map_zero]
  have hin' : ∀ u ∈ Ioc 0 τ, 0 < P.height (θ (-u) q) := fun u hu => by
    rw [← hθ.map_add]
    exact hin _ ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hnofoot : ∀ z, ¬ G'.IsFoot (fun t => θ (-t)) z q := fun z hz => by
    have h : θ (-τ) q ∈ stableIn P.height G'.field (G'.saddle z) :=
      (G'.flow_mem_stableIn_iff hθ' ⟨hq, hq1⟩ (neg_neg_of_pos hqs) hτ hin' z).2 hz
    rw [hback] at h
    change r ∈ stableIn P.height (fun y => -G.field y) (G.saddle z) at h
    rw [stableIn_neg] at h
    exact (hrno z).1 h
  rw [← hback, ← G'.entryValue_eq hφ hθ' hd' ⟨hq, hq1⟩ (neg_neg_of_pos hqs) hnofoot hτ hin']
  refine G'.entryValue_eq_zero hφ hs.neg.continuous hθ' hψ hd' hd0'
    (fun q hq => (hzero q hq).imp fun y hy => ⟨hy.1, neg_eq_zero.2 hy.2⟩)
    (fun a z ha => ?_) ⟨hq, hq1⟩ hnofoot
  obtain ⟨σ, hσ⟩ := ha.exists_side G' hφ hθ'
  refine ⟨v z σ σ, (G'.eventually_entryValue_foot hφ hs.neg.continuous hθ' hψ hd'
    (HasQuadrants.reverse (hv z) _) hσ).mono fun u hu => hu.trans ?_⟩
  obtain ⟨h1, h2⟩ := hsides z
  cases σ <;> split_ifs <;> simp [h1, h2]

end Canon.Sutured.SheetFlow

end
