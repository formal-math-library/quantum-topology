/-
Small translates of a family in bands meet a transverse family once in each window.
-/
import Canon.Lemmas.FloerAnalysis.HS.BandCrossing
import Canon.Lemmas.FloerAnalysis.HS.FarData
import Canon.Lemmas.FloerAnalysis.HS.Windows

/-!
# The crossings of a small translate

The curves of `b` are cores of disjoint bands and `c` consists of graphs in the bands.  For graphs
that are small with their derivatives `c` misses the compact set of far data of `a` and `b`, and
each window holds one point of `a` and `c`.  So the points of `(a, c)` correspond to those of
`(a, b)`, with the same circles and in the same windows.

## Main results

* `FloerAnalysis.HS.exists_pos_forall_notMem`: thin bands miss a closed set off the core.
* `FloerAnalysis.HS.exists_translate`: the correspondence of the points.
-/

noncomputable section

open Set Filter Topology Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open scoped Manifold ContDiff Real

namespace FloerAnalysis.HS

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {d : ℕ} {a b : Fin d → Circle → S}

omit [RiemannSurface S] in
/-- A closed set off the core misses a thin band. -/
theorem exists_pos_forall_notMem {G : ℝ × ℝ → S} (hG : Isotopy.IsBand G) {C : Set S}
    (hC : IsClosed C) (h0 : ∀ s, G (s, 0) ∉ C) :
    ∃ τ > 0, ∀ s t, |t| < τ → G (s, t) ∉ C := by
  have h : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) (2 * π), G (s, t) ∉ C :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun s _ =>
      (hG.contMDiff.continuous.comp continuous_swap).continuousAt.preimage_mem_nhds
        (hC.isOpen_compl.mem_nhds (show (G ∘ Prod.swap) ((0 : ℝ), s) ∈ Cᶜ from h0 s))
  obtain ⟨τ, hτ, hτ'⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨τ, hτ, fun s t ht => ?_⟩
  have hmod := toIcoMod_mem_Ico Real.two_pi_pos 0 s
  have he : G (toIcoMod Real.two_pi_pos 0 s, t) = G (s, t) := by
    have := hG.periodic_int (-toIcoDiv Real.two_pi_pos 0 s) s t
    rw [toIcoMod, zsmul_eq_mul]
    push_cast at this
    rw [sub_eq_add_neg, ← neg_mul]
    exact this
  rw [← he]
  exact hτ' (by rwa [Real.dist_eq, sub_zero]) _ ⟨hmod.1, by linarith [hmod.2]⟩

omit [RiemannSurface S] in
/-- A point on a circle is on that circle. -/
theorem circ_eq {Q K : Set S} {circ : S → Fin d} {lo hi : S → ℝ}
    {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}
    (ha : IsCurveFamily a) (hfar : IsFarData a b Q K circ lo hi ch q) {p : S}
    (hp : p ∈ circleSet a ∩ circleSet b) {k : Fin d} (hk : p ∈ range (a k)) : circ p = k := by
  obtain ⟨-, θ, -, hθ⟩ := hfar.window p hp
  by_contra hne
  exact disjoint_left.1 (ha.disjoint hne) ⟨_, hθ⟩ hk

omit [RiemannSurface S] in
/-- **Angles of one window.**  An angle in the window of a point and the angle of the point count
alike in all the windows of that circle. -/
theorem windowCount_eq_of_mem {Q K : Set S} {circ : S → Fin d} {lo hi : S → ℝ}
    {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}
    (hfar : IsFarData a b Q K circ lo hi ch q) {p p' : S}
    (hp : p ∈ circleSet a ∩ circleSet b) (hp' : p' ∈ circleSet a ∩ circleSet b)
    (hc : circ p' = circ p) {s t : ℝ} (hs : s ∈ Ioo (lo p) (hi p))
    (ht : t ∈ Ioo (lo p) (hi p)) :
    windowCount (lo p') (hi p') s = windowCount (lo p') (hi p') t := by
  obtain ⟨hlen, θ, hθ, -⟩ := hfar.window p' hp'
  by_cases he : p' = p
  · subst he
    rw [windowCount_eq_one hlen (Ioo_subset_Ico_self hs),
      windowCount_eq_one hlen (Ioo_subset_Ico_self ht)]
  have key : ∀ x ∈ Ioo (lo p) (hi p), windowCount (lo p') (hi p') x = 0 := by
    intro x hx
    have hmod := toIcoMod_mem_Ico Real.two_pi_pos (lo p') x
    have hex : Circle.exp (toIcoMod Real.two_pi_pos (lo p') x) = Circle.exp x :=
      Circle.exp_eq_exp.2 ⟨-toIcoDiv Real.two_pi_pos (lo p') x, by
        rw [toIcoMod, zsmul_eq_mul]
        push_cast
        ring⟩
    rw [← windowCount_eq_of_exp_eq hex]
    refine windowCount_eq_zero (hθ.1.trans hθ.2).le ⟨le_of_not_gt fun hlt => he ?_, hmod.2⟩
    exact hfar.separated p' hp' p hp hc _ ⟨hmod.1, hlt.le⟩ x (Ioo_subset_Icc_self hx) hex
  rw [key s hs, key t ht]

/-- **The points of a small translate.**  For graphs `c` in the bands that are small with their
derivatives, `c` misses `K`, and there is a bijection of the points of `(a, b)` with those of
`(a, c)` which keeps the circle of `a`, carries the circle of `b` to the circle of `c` with the
same index, keeps the windows and moves every point within the neighbourhood given about it. -/
theorem exists_translate [Nonempty (Fin d)] (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hab : Crosses a b)
    {G : Fin d → ℝ × ℝ → S} (hG : ∀ i, Isotopy.IsBand (G i))
    (hGb : ∀ i s, b i (Circle.exp s) = G i (s, 0))
    (hGd : ∀ i j (p r : ℝ × ℝ), |p.2| < 1 → |r.2| < 1 → G i p = G j r → i = j)
    {Q K : Set S} {circ : S → Fin d} {lo hi : S → ℝ}
    {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}
    (hfar : IsFarData a b Q K circ lo hi ch q) {U : S → Set S}
    (hU : ∀ p ∈ circleSet a ∩ circleSet b, U p ∈ 𝓝 p) :
    ∃ τ > 0, ∀ h : Fin d → ℝ → ℝ, (∀ i, Differentiable ℝ (h i)) →
      (∀ i, Periodic (h i) (2 * π)) → (∀ i s, |h i s| < τ) → (∀ i s, |deriv (h i) s| < τ) →
      ∀ c : Fin d → Circle → S, IsCurveFamily c →
        (∀ i s, c i (Circle.exp s) = G i (s, h i s)) →
        Disjoint (circleSet c) K ∧ ∃ T : S → S,
          BijOn T (circleSet a ∩ circleSet b) (circleSet a ∩ circleSet c) ∧
          (∀ p ∈ circleSet a ∩ circleSet b, T p ∈ U p) ∧
          ∀ p ∈ circleSet a ∩ circleSet b, ∀ k,
            (p ∈ range (a k) → T p ∈ range (a k)) ∧ (p ∈ range (b k) → T p ∈ range (c k)) ∧
            ∀ θ θ', a k (Circle.exp θ) = p → a k (Circle.exp θ') = T p →
              ∀ p' ∈ circleSet a ∩ circleSet b, circ p' = k →
                windowCount (lo p') (hi p') θ' = windowCount (lo p') (hi p') θ := by
  classical
  have hfin : (circleSet a ∩ circleSet b).Finite := finite_curves_inter ha hb hab
  set X := circleSet a ∩ circleSet b with hX
  -- the crossing of every point and its small interval
  have hloc : ∀ p ∈ X, ∃ j, p ∈ range (b j) ∧ ∃ θ ∈ Ioo (lo p) (hi p),
      a (circ p) (Circle.exp θ) = p ∧ ∃ ρ > 0, Icc (θ - ρ) (θ + ρ) ⊆ Ioo (lo p) (hi p) ∧
      (∀ t ∈ Icc (θ - ρ) (θ + ρ), a (circ p) (Circle.exp t) ∈ U p) ∧
      (∀ t ∈ Icc (θ - ρ) (θ + ρ), ∃ r : ℝ × ℝ, |r.2| < 1 ∧
        G j r = a (circ p) (Circle.exp t)) ∧
      ∃ τ > 0, ∀ h : ℝ → ℝ, Differentiable ℝ h → Periodic h (2 * π) → (∀ s, |h s| < τ) →
        (∀ s, |deriv h s| < τ) →
        ∃ t ∈ Ioo (θ - ρ) (θ + ρ), a (circ p) (Circle.exp t) ∈ range (fun s => G j (s, h s)) ∧
          ∀ t' ∈ Icc (θ - ρ) (θ + ρ),
            a (circ p) (Circle.exp t') ∈ range (fun s => G j (s, h s)) → t' = t := by
    rintro p ⟨hpa, hpb⟩
    obtain ⟨j, w, hw⟩ := mem_iUnion.1 hpb
    obtain ⟨s₀, rfl⟩ := Circle.exp_surjective w
    obtain ⟨-, θ, hθ, hθp⟩ := hfar.window p ⟨hpa, hpb⟩
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1
      (((ha.contMDiff (circ p)).continuous.continuousAt (x := θ)).preimage_mem_nhds
        (show U p ∈ 𝓝 (a (circ p) (Circle.exp θ)) from hθp.symm ▸ hU p ⟨hpa, hpb⟩))
    obtain ⟨ρ, hρ, hstrip, hone⟩ := exists_unique_crossing (hG j) (ha.contMDiff (circ p))
      (hb.contMDiff j) (hGb j) (θ₀ := θ) (s₀ := s₀) (by rw [hθp, ← hGb, hw])
      (hab _ _ _ _ (hθp.trans hw.symm))
      (δ := min (min (θ - lo p) (hi p - θ)) δ / 2)
      (half_pos (lt_min (lt_min (sub_pos.2 hθ.1) (sub_pos.2 hθ.2)) hδ))
    have h1 := min_le_left (min (θ - lo p) (hi p - θ)) δ
    have h2 := min_le_right (min (θ - lo p) (hi p - θ)) δ
    have h3 := min_le_left (θ - lo p) (hi p - θ)
    have h4 := min_le_right (θ - lo p) (hi p - θ)
    refine ⟨j, ⟨_, hw⟩, θ, hθ, hθp, ρ, hρ.1, fun t ht => ?_, fun t ht => hδ' ?_, hstrip, hone⟩
    · constructor <;> linarith [ht.1, ht.2, hρ.1, hρ.2]
    · rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2, hρ.1, hρ.2]
  choose! J hJ θ₀ hθ₀ hθ₀p ρ hρ hsub hin hstrip τp hτp hone using hloc
  -- off the small arcs `a` keeps away from `b`
  set C := K ∪ (circleSet a \ ⋃ p ∈ X,
    (a (circ p) ∘ Circle.exp) '' Ioo (θ₀ p - ρ p) (θ₀ p + ρ p)) with hC
  have hCc : IsClosed C := by
    refine hfar.isCompact.isClosed.union ?_
    have hrest : circleSet a \ (⋃ p ∈ X,
        (a (circ p) ∘ Circle.exp) '' Ioo (θ₀ p - ρ p) (θ₀ p + ρ p)) =
        ⋃ k, a k '' (⋃ p ∈ {p | p ∈ X ∧ circ p = k},
          Circle.exp '' Ioo (θ₀ p - ρ p) (θ₀ p + ρ p))ᶜ := by
      ext x
      simp only [circleSet_eq_iUnion, Set.mem_sdiff, mem_iUnion, mem_range, Function.comp_apply,
        mem_image, mem_compl_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨⟨k, s, rfl⟩, hn⟩
        refine ⟨k, s, fun hs => hn ?_, rfl⟩
        obtain ⟨p, ⟨hp, rfl⟩, t, ht, rfl⟩ := hs
        exact ⟨p, hp, t, ht, rfl⟩
      · rintro ⟨k, s, hs, rfl⟩
        refine ⟨⟨k, s, rfl⟩, fun ⟨p, hp, t, ht, he⟩ => hs ?_⟩
        have hk : circ p = k := by
          by_contra hne
          exact disjoint_left.1 (ha.disjoint hne) ⟨_, rfl⟩ ⟨s, he.symm⟩
        subst hk
        exact ⟨p, ⟨hp, rfl⟩, t, ht, ha.injective _ he⟩
    rw [hrest]
    refine isClosed_iUnion_of_finite fun k => ((IsOpen.isClosed_compl ?_).isCompact.image
      (ha.continuous k)).isClosed
    exact isOpen_biUnion fun p _ => isLocalHomeomorph_circleExp.isOpenMap _ isOpen_Ioo
  have h0 : ∀ i s, G i (s, 0) ∉ C := by
    intro i s
    rw [← hGb]
    have hmem : b i (Circle.exp s) ∈ circleSet b := mem_iUnion.2 ⟨i, _, rfl⟩
    rintro (hK | ⟨hA, hn⟩)
    · exact disjoint_left.1 hfar.disjoint hK hmem
    · refine hn (mem_iUnion₂.2 ⟨_, ⟨hA, hmem⟩, θ₀ _, ?_, hθ₀p _ ⟨hA, hmem⟩⟩)
      constructor <;> linarith [hρ _ (⟨hA, hmem⟩ : b i (Circle.exp s) ∈ X)]
  choose τband hτband hband using fun i => exists_pos_forall_notMem (hG i) hCc (h0 i)
  obtain ⟨τ, hτ, hτle⟩ : ∃ τ > 0, (∀ i, τ ≤ τband i) ∧ ∀ p ∈ X, τ ≤ τp p ∧ τ ≤ 1 := by
    have h1 : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ i, τ ≤ τband i :=
      eventually_all.2 fun i => nhdsWithin_le_nhds (eventually_le_nhds (hτband i))
    have h2 : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ p ∈ X, τ ≤ τp p ∧ τ ≤ 1 :=
      hfin.eventually_all.2 fun p hp =>
        Filter.Eventually.and (nhdsWithin_le_nhds (eventually_le_nhds (hτp p hp)))
          (nhdsWithin_le_nhds (eventually_le_nhds one_pos))
    obtain ⟨τ, h, hpos⟩ := ((h1.and h2).and eventually_mem_nhdsWithin).exists
    exact ⟨τ, hpos, h⟩
  obtain ⟨hτband', hτp'⟩ := hτle
  refine ⟨τ, hτ, fun h hdiff hper hval hder c hc hch => ?_⟩
  have hoff : ∀ x ∈ circleSet c, x ∉ C := by
    intro x hx
    obtain ⟨i, w, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨s, rfl⟩ := Circle.exp_surjective w
    rw [hch]
    exact hband i s _ ((hval i s).trans_le (hτband' i))
  refine ⟨disjoint_left.2 fun x hx hK => hoff x hx (Or.inl hK), ?_⟩
  have hval1 : ∀ p ∈ X, ∀ i s, |h i s| < 1 := fun p hp i s =>
    (hval i s).trans_le (hτp' p hp).2
  have hgraph : ∀ i, range (fun s => G i (s, h i s)) = range (c i) := fun i => by
    ext x
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨_, hch i s⟩
    · rintro ⟨w, rfl⟩
      obtain ⟨s, rfl⟩ := Circle.exp_surjective w
      exact ⟨s, (hch i s).symm⟩
  have hone' : ∀ p ∈ X, ∃ t ∈ Ioo (θ₀ p - ρ p) (θ₀ p + ρ p),
      a (circ p) (Circle.exp t) ∈ range (c (J p)) ∧
      ∀ t' ∈ Icc (θ₀ p - ρ p) (θ₀ p + ρ p),
        a (circ p) (Circle.exp t') ∈ circleSet c → t' = t := by
    intro p hp
    obtain ⟨t, ht, hmem, huniq⟩ := hone p hp (h (J p)) (hdiff _) (hper _)
      (fun s => (hval _ s).trans_le (hτp' p hp).1) fun s => (hder _ s).trans_le (hτp' p hp).1
    refine ⟨t, ht, hgraph (J p) ▸ hmem, fun t' ht' hc' => huniq t' ht' ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hc'
    rw [← hgraph] at hi
    obtain ⟨s, hs⟩ := hi
    obtain ⟨r, hr, hre⟩ := hstrip p hp t' ht'
    obtain rfl := hGd i (J p) (s, h i s) r (hval1 p hp i s) hr (hs.trans hre.symm)
    exact ⟨s, hs⟩
  choose! t ht htc htu using hone'
  have hkeep : ∀ p ∈ X, ∀ k, p ∈ range (a k) → circ p = k := fun p hp k =>
    circ_eq ha hfar hp
  -- two windows sharing an angle of one circle belong to one point
  have hsame : ∀ p ∈ X, ∀ p' ∈ X, a (circ p) (Circle.exp (t p)) =
      a (circ p') (Circle.exp (t p')) → p = p' := by
    intro p hp p' hp' he
    have hk : circ p = circ p' := by
      by_contra hne
      exact disjoint_left.1 (ha.disjoint hne) ⟨_, rfl⟩ ⟨_, he.symm⟩
    rw [hk] at he
    exact hfar.separated p hp p' hp' hk _
      (Ioo_subset_Icc_self (hsub p hp (Ioo_subset_Icc_self (ht p hp)))) _
      (Ioo_subset_Icc_self (hsub p' hp' (Ioo_subset_Icc_self (ht p' hp')))) (ha.injective _ he)
  refine ⟨fun p => a (circ p) (Circle.exp (t p)),
    ⟨fun p hp => ⟨mem_iUnion.2 ⟨_, _, rfl⟩, mem_iUnion.2 ⟨J p, htc p hp⟩⟩,
      fun p hp p' hp' => hsame p hp p' hp', ?_⟩,
    fun p hp => hin p hp _ (Ioo_subset_Icc_self (ht p hp)), ?_⟩
  · rintro y ⟨hya, hyc⟩
    have hy : y ∈ ⋃ p ∈ X, (a (circ p) ∘ Circle.exp) '' Ioo (θ₀ p - ρ p) (θ₀ p + ρ p) := by
      by_contra hn
      exact hoff y hyc (Or.inr ⟨hya, hn⟩)
    obtain ⟨p, hp, u, hu, rfl⟩ := mem_iUnion₂.1 hy
    exact ⟨p, hp, by rw [Function.comp_apply, htu p hp u (Ioo_subset_Icc_self hu) hyc]⟩
  · intro p hp k
    refine ⟨fun hk => ?_, fun hk => ?_, fun θ θ' hθ hθ' p' hp' hcp' => ?_⟩
    · obtain rfl := hkeep p hp k hk
      exact ⟨_, rfl⟩
    · obtain rfl : J p = k := by
        by_contra hne
        exact disjoint_left.1 (hb.disjoint hne) (hJ p hp) hk
      exact htc p hp
    · obtain rfl := hkeep p hp k ⟨_, hθ⟩
      have e1 : Circle.exp θ = Circle.exp (θ₀ p) :=
        ha.injective _ (hθ.trans (hθ₀p p hp).symm)
      have e2 : Circle.exp θ' = Circle.exp (t p) := ha.injective _ hθ'
      rw [windowCount_eq_of_exp_eq e1, windowCount_eq_of_exp_eq e2]
      exact windowCount_eq_of_mem hfar hp hp' hcp' (hsub p hp (Ioo_subset_Icc_self (ht p hp)))
        (hθ₀ p hp)

end FloerAnalysis.HS
