/-
A handle cut at a level turns one tube near the boundary of a tetrahedron into a disc.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscPieces.LevelCut
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscPieces.SwapMesh

/-!
# Cutting a tube by a handle cut at a level

While the tubes near the boundary of a tetrahedron are cut at levels, a handle cut at a circle
closes the lower part of one tube by the lower cap to a disc with rim on the boundary; what is
above that level is left to float.  The band and the cap disc are those of a disc swap at a level,
stated here for themselves.

* `Canon.Chartwise.IsShellPart.exists_band`, `Canon.Chartwise.areDiscs_tube_union_capMap`
* `Canon.Chartwise.IsShellPart.exists_handleCut`
* `Canon.Chartwise.IsShellPart.exists_kernel_vector`, `Canon.Chartwise.isShellPart_univ`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Chartwise

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {X : Type*} [TopologicalSpace X] {ε : ℝ} {G : X × Icc (0 : ℝ) ε → E3}
  {b : AffineBasis (Fin 4) ℝ E3} {f f₀ : E3 → ℝ} {A : Set (ConnectedComponents X)} {lo hi : ℝ}

/-- The band of a meridian chart at a level between the finished discs and the top is the part of
one tube at these heights, and the tubes meet the slab there alone. -/
theorem IsShellPart.exists_band [CompactSpace X] [Finite (ConnectedComponents X)]
    (hp : IsShellPart b G f f₀ lo hi A) (hG : IsEmbedding G)
    (hht : ∀ q, baryHeight b (G q) = q.2) {σ : ℝ}
    (hσ0 : σ ≠ 0) {e : OpenPartialHomeomorph (ℂ × ℝ) E3}
    (he : IsMeridianChart (fun x => σ * f x) e) {m : ℝ}
    (hheight : ∀ p ∈ e.source, baryHeight b (e p) = m + p.2)
    (hint : e.target ⊆ interior (convexHull ℝ (range b))) {τ : ℝ} (hτ : 0 < τ)
    (hsrc : slab (2 * τ) ⊆ e.source) (hm₁ : lo < m - 2 * τ) (hm₂ : m + 2 * τ < hi) :
    ∃ c ∈ A,
      (∀ u : ℂ, ∀ t : ℝ, ‖u‖ = 1 → |t| ≤ 2 * τ → ∃ q : X × Icc (0 : ℝ) ε,
        ConnectedComponents.mk q.1 = c ∧ (q.2 : ℝ) = m + t ∧ G q = e (u, t)) ∧
      (∀ x : X, ConnectedComponents.mk x = c → ∀ r : Icc (0 : ℝ) ε, |(r : ℝ) - m| ≤ 2 * τ →
        ∃ u : ℂ, ‖u‖ = 1 ∧ G (x, r) = e (u, (r : ℝ) - m)) ∧
      ∀ q : X × Icc (0 : ℝ) ε, ConnectedComponents.mk q.1 ∈ A → (q.2 : ℝ) ≤ hi →
        G q ∈ e '' slab τ → ConnectedComponents.mk q.1 = c ∧ |(q.2 : ℝ) - m| ≤ τ := by
  obtain ⟨D, -, hDlo, -, -, heq⟩ := hp.exists_discs
  have : T1Space (ConnectedComponents X) :=
    ⟨fun x => connectedComponent_eq_singleton x ▸ isClosed_connectedComponent⟩
  have hmem : ∀ q, ConnectedComponents.mk q.1 ∈ A → (q.2 : ℝ) ≤ hi →
      f (G q) = 0 ∧ G q ∈ convexHull ℝ (range b) :=
    fun q h1 h2 => (heq.symm.subset (.inr ⟨q, ⟨h1, h2⟩, rfl⟩)).1
  have hsub : slab τ ⊆ e.source := fun p hp' => hsrc
    ⟨closedBall_subset_closedBall (by linarith) hp'.1,
      Icc_subset_Icc (by linarith) (by linarith) hp'.2⟩
  have hsrc' : ∀ {u : ℂ} {t : ℝ}, ‖u‖ = 1 → |t| ≤ 2 * τ → (u, t) ∈ e.source := fun hu ht =>
    hsrc ⟨mem_closedBall_zero_iff.2 (by linarith), abs_le.1 ht⟩
  -- the band is a part of one tube
  have hband : ∀ u : ℂ, ∀ t : ℝ, ‖u‖ = 1 → |t| ≤ 2 * τ → ∃ q : X × Icc (0 : ℝ) ε,
      ConnectedComponents.mk q.1 ∈ A ∧ (q.2 : ℝ) = m + t ∧ G q = e (u, t) := by
    intro u t hu ht
    obtain ⟨ht1, ht2⟩ := abs_le.1 ht
    have hh : baryHeight b (e (u, t)) = m + t := hheight _ (hsrc' hu ht)
    have hz : f (e (u, t)) = 0 :=
      (mul_eq_zero.1 ((he.eq_zero_iff _ (hsrc' hu ht)).2 hu)).resolve_left hσ0
    rcases heq.subset ⟨⟨hz, interior_subset (hint (e.map_source (hsrc' hu ht)))⟩,
      show baryHeight b (e (u, t)) ≤ hi by linarith⟩ with h | ⟨q, hq, hqe⟩
    · linarith [hDlo _ h]
    · exact ⟨q, hq.1, by rw [← hht q, hqe, hh], hqe⟩
  choose Q hQA hQt hQe using hband
  have hu1 : ‖(1 : ℂ)‖ = 1 := norm_one
  have ht0 : |(0 : ℝ)| ≤ 2 * τ := by simp [hτ.le]
  set c := ConnectedComponents.mk (Q 1 0 hu1 ht0).1
  have hcA : c ∈ A := hQA 1 0 hu1 ht0
  set S := sphere (0 : ℂ) 1 ×ˢ Icc (-(2 * τ)) (2 * τ)
  let Qf : S → X × Icc (0 : ℝ) ε := fun p =>
    Q p.1.1 p.1.2 (mem_sphere_zero_iff_norm.1 p.2.1) (abs_le.2 p.2.2)
  have hQc : Continuous Qf := hG.continuous_iff.2 <| by
    rw [show G ∘ Qf = fun p : S => e p.1 from funext fun p => hQe _ _ _ _]
    exact e.continuousOn.comp_continuous continuous_subtype_val fun p =>
      hsrc' (mem_sphere_zero_iff_norm.1 p.2.1) (abs_le.2 p.2.2)
  have hQcl : ∀ u t hu ht, ConnectedComponents.mk (Q u t hu ht).1 = c := fun u t hu ht => by
    have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1
      ((isPreconnected_sphere (by simp [Complex.rank_real_complex]) 0 1).prod isPreconnected_Icc)
    exact PreconnectedSpace.constant inferInstance
      (f := fun p => ConnectedComponents.mk (Qf p).1)
      (ConnectedComponents.continuous_coe.comp (continuous_fst.comp hQc))
      (x := ⟨(u, t), mem_sphere_zero_iff_norm.2 hu, abs_le.1 ht⟩)
      (y := ⟨((1 : ℂ), (0 : ℝ)), mem_sphere_zero_iff_norm.2 hu1, abs_le.1 ht0⟩)
  -- conversely that tube is a band at these heights
  have hline : ∀ x : X, ConnectedComponents.mk x = c → ∀ r : Icc (0 : ℝ) ε, |(r : ℝ) - m| ≤ 2 * τ →
      ∃ u : ℂ, ‖u‖ = 1 ∧ G (x, r) = e (u, (r : ℝ) - m) := by
    intro x hx r hr
    set T : Set X := {y | ∃ u : ℂ, ‖u‖ = 1 ∧ G (y, r) = e (u, (r : ℝ) - m)}
    have hcont : Continuous fun y => G (y, r) := hG.continuous.comp (by fun_prop)
    have hTc : IsClosed T := by
      have h1 : IsCompact ((fun u => e (u, (r : ℝ) - m)) '' sphere 0 1) :=
        (isCompact_sphere _ _).image_of_continuousOn (e.continuousOn.comp (by fun_prop) fun u hu =>
          hsrc' (mem_sphere_zero_iff_norm.1 hu) hr)
      rw [show T = (fun y => G (y, r)) ⁻¹' ((fun u => e (u, (r : ℝ) - m)) '' sphere 0 1) from
        Set.ext fun y => ⟨fun ⟨u, hu, h⟩ => ⟨u, mem_sphere_zero_iff_norm.2 hu, h.symm⟩,
          fun ⟨u, hu, h⟩ => ⟨u, mem_sphere_zero_iff_norm.1 hu, h.symm⟩⟩]
      exact h1.isClosed.preimage hcont
    have hPeq : ConnectedComponents.mk ⁻¹' {c} = connectedComponent x := by
      ext y
      rw [mem_preimage, mem_singleton_iff, ← hx, ConnectedComponents.coe_eq_coe']
    obtain ⟨ht1, ht2⟩ := abs_le.1 hr
    have hq0 := hQt 1 ((r : ℝ) - m) hu1 hr
    set x₁ := (Q 1 ((r : ℝ) - m) hu1 hr).1
    have hx₁ : x₁ ∈ connectedComponent x := hPeq ▸ hQcl 1 _ hu1 hr
    have hx₁T : x₁ ∈ T := ⟨1, hu1, by
      rw [← hQe 1 ((r : ℝ) - m) hu1 hr]
      exact congrArg G (Prod.ext rfl (Subtype.ext (show (r : ℝ) = _ by rw [hq0]; ring)))⟩
    by_contra hno
    obtain ⟨y, hyx, hyT, hy⟩ := isPreconnected_connectedComponent
      ((fun y => G (y, r)) ⁻¹' e.target) Tᶜ (e.open_target.preimage hcont) hTc.isOpen_compl
      (fun y _ => (em (y ∈ T)).imp (fun ⟨u, hu, h⟩ => show G (y, r) ∈ e.target from
        h ▸ e.map_source (hsrc' hu hr)) id)
      ⟨x₁, hx₁, by
        obtain ⟨u, hu, h⟩ := hx₁T
        exact show G (x₁, r) ∈ e.target from h ▸ e.map_source (hsrc' hu hr)⟩
      ⟨x, mem_connectedComponent, fun ⟨u, hu, h⟩ => hno ⟨u, hu, h⟩⟩
    have hz : f (G (y, r)) = 0 := (hmem (y, r) (by
      have : ConnectedComponents.mk y = c := by rwa [← hPeq] at hyx
      rw [this]; exact hcA) (show (r : ℝ) ≤ hi by linarith)).1
    have hp' := e.map_target hyT
    refine hy ⟨(e.symm (G (y, r))).1, (he.eq_zero_iff _ hp').1 ?_, ?_⟩
    · rw [e.right_inv hyT]
      exact mul_eq_zero.2 (.inr hz)
    · have h2 : (e.symm (G (y, r))).2 = (r : ℝ) - m := by
        have := hheight _ hp'
        rw [e.right_inv hyT, hht] at this
        exact eq_sub_of_add_eq' this.symm
      exact (e.right_inv hyT).symm.trans (congrArg e (Prod.ext rfl h2))
  -- zeros of the edge in the slab lie on that tube
  have hslab : ∀ q : X × Icc (0 : ℝ) ε, ConnectedComponents.mk q.1 ∈ A → (q.2 : ℝ) ≤ hi →
      G q ∈ e '' slab τ → ConnectedComponents.mk q.1 = c ∧ |(q.2 : ℝ) - m| ≤ τ := by
    rintro q hqA hqh ⟨⟨u, t⟩, hp', hpq⟩
    have hu : ‖u‖ = 1 := (he.eq_zero_iff _ (hsub hp')).1 (by
      rw [hpq]; exact mul_eq_zero.2 (.inr (hmem q hqA hqh).1))
    have ht : |t| ≤ τ := abs_le.2 hp'.2
    have hq : q = Q u t hu (by linarith) := hG.injective (hpq.symm.trans (hQe _ _ _ _).symm)
    refine ⟨hq ▸ hQcl _ _ _ _, ?_⟩
    rw [hq, hQt, add_sub_cancel_left]
    exact ht
  exact ⟨c, hcA, fun u t hu ht => ⟨_, hQcl u t hu ht, hQt u t hu ht, hQe u t hu ht⟩, hline, hslab⟩

/-- The lower part of the tube of the band with the cap on it is a disc that meets the boundary
exactly in its rim. -/
theorem areDiscs_tube_union_capMap {c : ConnectedComponents X} (hG : IsEmbedding G)
    (hht : ∀ q, baryHeight b (G q) = q.2) {e : OpenPartialHomeomorph (ℂ × ℝ) E3} {m : ℝ}
    (hheight : ∀ p ∈ e.source, baryHeight b (e p) = m + p.2)
    (hint : e.target ⊆ interior (convexHull ℝ (range b))) {τ : ℝ} (hτ : 0 < τ)
    (hsrc : slab (2 * τ) ⊆ e.source) (hτm : 2 * τ < m) (hmε : m - τ ≤ ε)
    (hband : ∀ u : ℂ, ∀ t : ℝ, ‖u‖ = 1 → |t| ≤ 2 * τ → ∃ q : X × Icc (0 : ℝ) ε,
      ConnectedComponents.mk q.1 = c ∧ (q.2 : ℝ) = m + t ∧ G q = e (u, t))
    (hline : ∀ x : X, ConnectedComponents.mk x = c → ∀ r : Icc (0 : ℝ) ε, |(r : ℝ) - m| ≤ 2 * τ →
      ∃ u : ℂ, ‖u‖ = 1 ∧ G (x, r) = e (u, (r : ℝ) - m))
    (htube : tube G {c} (m - τ) ⊆ convexHull ℝ (range b)) :
    AreDiscs (frontier (convexHull ℝ (range b)))
      (tube G {c} (m - τ) ∪ capMap e τ (-1) '' closedBall 0 1) := by
  choose Q hQcl hQt hQe using hband
  set Δ := convexHull ℝ (range b)
  have hΔ : IsClosed Δ := ((finite_range b).isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hsub : slab τ ⊆ e.source := fun p hp' => hsrc
    ⟨closedBall_subset_closedBall (by linarith) hp'.1,
      Icc_subset_Icc (by linarith) (by linarith) hp'.2⟩
  have hsrc' : ∀ {u : ℂ} {t : ℝ}, ‖u‖ = 1 → |t| ≤ 2 * τ → (u, t) ∈ e.source := fun hu ht =>
    hsrc ⟨mem_closedBall_zero_iff.2 (by linarith), abs_le.1 ht⟩
  have hcapH : ∀ w ∈ closedBall (0 : ℂ) 1, capMap e τ (-1) w ∈ interior Δ ∧
      baryHeight b (capMap e τ (-1) w) = m - handleHeight τ w := fun w hw => by
    have hp' := hsub (mem_slab_of_height hτ (mem_closedBall_zero_iff.1 hw) (u := -1) (by simp))
    refine ⟨hint (e.map_source hp'), (hheight _ hp').trans ?_⟩
    ring
  have hcap := isDiscMap_capMap (e := e) hτ hsub (s := -1) (by simp)
  have hmτ : m - τ ∈ Icc (0 : ℝ) ε := ⟨by linarith, hmε⟩
  have hfrontier : ∀ q : X × Icc (0 : ℝ) ε, G q ∈ Δ → (G q ∈ frontier Δ ↔ (q.2 : ℝ) = 0) := by
    intro q hq
    rw [hΔ.frontier_eq, Set.mem_sdiff, and_iff_right hq,
      mem_interior_convexHull_iff_baryHeight_pos, and_iff_right hq, hht]
    exact ⟨fun h => le_antisymm (not_lt.1 h) q.2.2.1, fun h => h.le.not_gt⟩
  have hγ : ∀ u : ℂ, ‖u‖ = 1 → ∃ x : X, ConnectedComponents.mk x = c ∧
      G (x, ⟨m - τ, hmτ⟩) = e (u, -τ) := fun u hu => by
    have ht : |(-τ : ℝ)| ≤ 2 * τ := by rw [abs_neg, abs_of_pos hτ]; linarith
    refine ⟨(Q u (-τ) hu ht).1, hQcl _ _ _ _, ?_⟩
    rw [← hQe u (-τ) hu ht]
    exact congrArg G (Prod.ext rfl (Subtype.ext (show m - τ = _ by rw [hQt]; ring)))
  choose γ hγc hγe using hγ
  -- the disc: the cap inside, the tube outside
  set a₁ := {z : ℂ | ‖z‖ ≤ 1 / 2}
  set a₂ := {z : ℂ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1}
  have hdir : ∀ z : ℂ, z ≠ 0 → ‖‖z‖⁻¹ • z‖ = 1 := fun z hz => by simp [hz]
  have hne₂ : ∀ z ∈ a₂, z ≠ 0 := fun z hz h => by
    have := hz.1
    rw [h, norm_zero] at this
    norm_num at this
  have htime : ∀ z : ℂ, 1 / 2 ≤ ‖z‖ → ‖z‖ ≤ 1 → (m - τ) * (2 - 2 * ‖z‖) ∈ Icc (0 : ℝ) ε :=
    fun z h1 h2 => ⟨mul_nonneg hmτ.1 (by linarith),
      (mul_le_of_le_one_right hmτ.1 (by linarith)).trans hmτ.2⟩
  let d : ℂ → E3 := fun z =>
    if h : 1 / 2 < ‖z‖ ∧ ‖z‖ ≤ 1 then
      G (γ (‖z‖⁻¹ • z) (hdir z (fun h0 => by rw [h0, norm_zero] at h; linarith [h.1])),
        ⟨(m - τ) * (2 - 2 * ‖z‖), htime z h.1.le h.2⟩)
    else capMap e τ (-1) ((2 : ℝ) • z)
  have hd₁ : ∀ z ∈ a₁, d z = capMap e τ (-1) ((2 : ℝ) • z) := fun z hz =>
    dif_neg fun h => (lt_irrefl (1 / 2 : ℝ)) (h.1.trans_le hz)
  have hd₂ : ∀ z (hz : z ∈ a₂), d z = G (γ (‖z‖⁻¹ • z) (hdir z (hne₂ z hz)),
      ⟨(m - τ) * (2 - 2 * ‖z‖), htime z hz.1 hz.2⟩) := fun z hz => by
    by_cases h : 1 / 2 < ‖z‖
    · exact dif_pos ⟨h, hz.2⟩
    have hh : ‖z‖ = 1 / 2 := le_antisymm (not_lt.1 h) hz.1
    rw [hd₁ z hh.le]
    have h2 : ‖z‖⁻¹ • z = (2 : ℝ) • z := by rw [hh]; norm_num
    have ht : (⟨(m - τ) * (2 - 2 * ‖z‖), htime z hz.1 hz.2⟩ : Icc (0 : ℝ) ε) = ⟨m - τ, hmτ⟩ :=
      Subtype.ext (show (m - τ) * (2 - 2 * ‖z‖) = m - τ by rw [hh]; ring)
    rw [ht, hγe, h2, capMap,
      handleHeight_of_norm_eq (show ‖(2 : ℝ) • z‖ = 1 from h2 ▸ hdir z (hne₂ z hz)), neg_one_mul]
  have hcov : closedBall (0 : ℂ) 1 = a₁ ∪ a₂ := by
    ext z
    simp only [mem_closedBall_zero_iff, a₁, a₂, mem_union, mem_ofPred_eq]
    constructor
    · exact fun h => (le_total ‖z‖ (1 / 2)).imp_right fun h' => ⟨h', h⟩
    · rintro (h | h) <;> [linarith; exact h.2]
  have h₁ : MapsTo (fun z : ℂ => (2 : ℝ) • z) a₁ (closedBall 0 1) :=
    fun z (hz : ‖z‖ ≤ 1 / 2) => by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have hdc : ContinuousOn d (closedBall 0 1) := by
    rw [hcov]
    refine ((hcap.continuousOn.comp (by fun_prop) h₁).congr hd₁).union_of_isClosed ?_
      (isClosed_le continuous_norm continuous_const)
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
    rw [continuousOn_iff_continuous_domRestrict]
    have hγc' : Continuous fun u : sphere (0 : ℂ) 1 => γ u (mem_sphere_zero_iff_norm.1 u.2) := by
      have : Continuous fun u : sphere (0 : ℂ) 1 =>
          ((γ u (mem_sphere_zero_iff_norm.1 u.2), ⟨m - τ, hmτ⟩) : X × Icc (0 : ℝ) ε) :=
        hG.continuous_iff.2 <| by
          simp only [comp_def, hγe]
          exact e.continuousOn.comp_continuous (by fun_prop) fun u =>
            hsrc' (mem_sphere_zero_iff_norm.1 u.2) (by rw [abs_neg, abs_of_pos hτ]; linarith)
      exact continuous_fst.comp this
    have hdirc : Continuous fun z : a₂ =>
        (⟨‖(z : ℂ)‖⁻¹ • (z : ℂ), mem_sphere_zero_iff_norm.2 (hdir _ (hne₂ _ z.2))⟩ :
          sphere (0 : ℂ) 1) :=
      Continuous.subtype_mk ((continuous_subtype_val.norm.inv₀ fun z =>
        norm_ne_zero_iff.2 (hne₂ _ z.2)).smul continuous_subtype_val) _
    refine (hG.continuous.comp ((hγc'.comp hdirc).prodMk (Continuous.subtype_mk
      (f := fun z : a₂ => (m - τ) * (2 - 2 * ‖(z : ℂ)‖)) (by fun_prop)
        fun z => htime _ z.2.1 z.2.2))).congr fun z => ?_
    exact (hd₂ z z.2).symm
  have hkey : ∀ z ∈ a₁, ∀ z' ∈ a₂, d z = d z' → z = z' := by
    intro z hz z' hz' h
    rw [hd₁ z hz, hd₂ z' hz'] at h
    have hw := mem_closedBall_zero_iff.1 (h₁ hz)
    have h1 := (hcapH _ (h₁ hz)).2
    rw [h, hht] at h1
    have h1' : (m - τ) * (2 - 2 * ‖z'‖) = m - handleHeight τ ((2 : ℝ) • z) := h1
    have hH := handleHeight_mem hτ hw
    have hz'' : ‖z'‖ = 1 / 2 := by nlinarith [hz'.1, hH.2, hmτ.1, hτm]
    have ht : (⟨(m - τ) * (2 - 2 * ‖z'‖), htime z' hz'.1 hz'.2⟩ : Icc (0 : ℝ) ε) = ⟨m - τ, hmτ⟩ :=
      Subtype.ext (show (m - τ) * (2 - 2 * ‖z'‖) = m - τ by rw [hz'']; ring)
    rw [ht, hγe, hz''] at h
    have h' := Prod.ext_iff.1 (e.injOn (hsub (mem_slab_of_height hτ hw (by simp)))
      (hsrc' (by
        rw [← hz'']
        exact hdir z' (hne₂ z' hz')) (by rw [abs_neg, abs_of_pos hτ]; linarith)) h)
    have h3 : (2 : ℝ) • z = ((1 / 2 : ℝ))⁻¹ • z' := h'.1
    rw [show ((1 / 2 : ℝ))⁻¹ = 2 by norm_num] at h3
    exact smul_right_injective ℂ (two_ne_zero (α := ℝ)) h3
  have hdi : InjOn d (closedBall 0 1) := by
    rw [hcov]
    rintro z (hz | hz) z' (hz' | hz') h
    · rw [hd₁ z hz, hd₁ z' hz'] at h
      exact smul_right_injective ℂ (two_ne_zero (α := ℝ)) (hcap.injOn (h₁ hz) (h₁ hz') h)
    · exact hkey z hz z' hz' h
    · exact (hkey z' hz' z hz h.symm).symm
    · rw [hd₂ z hz, hd₂ z' hz'] at h
      obtain ⟨hx, ht⟩ := Prod.ext_iff.1 (hG.injective h)
      have ht' : (m - τ) * (2 - 2 * ‖z‖) = (m - τ) * (2 - 2 * ‖z'‖) := congrArg Subtype.val ht
      have hn : ‖z‖ = ‖z'‖ := by
        have := mul_left_cancel₀ (show m - τ ≠ 0 by linarith) ht'
        linarith
      have hu : e (‖z‖⁻¹ • z, -τ) = e (‖z'‖⁻¹ • z', -τ) := by
        rw [← hγe _ (hdir z (hne₂ z hz)), ← hγe _ (hdir z' (hne₂ z' hz'))]
        exact congrArg (fun x => G (x, ⟨m - τ, hmτ⟩)) hx
      have habs : |(-τ : ℝ)| ≤ 2 * τ := by rw [abs_neg, abs_of_pos hτ]; linarith
      have h3 : ‖z‖⁻¹ • z = ‖z'‖⁻¹ • z' := congrArg Prod.fst
        (e.injOn (hsrc' (hdir z (hne₂ z hz)) habs) (hsrc' (hdir z' (hne₂ z' hz')) habs) hu)
      rw [hn] at h3
      exact smul_right_injective ℂ (inv_ne_zero (norm_ne_zero_iff.2 (hne₂ z' hz'))) h3
  have hP : d '' closedBall 0 1 =
      tube G {c} (m - τ) ∪ capMap e τ (-1) '' closedBall 0 1 := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz', rfl⟩
      rcases hcov.subset hz' with hz | hz
      · exact .inr ⟨_, h₁ hz, (hd₁ z hz).symm⟩
      · refine .inl ⟨_, ⟨mem_singleton_iff.2 (hγc _ _), ?_⟩, (hd₂ z hz).symm⟩
        show (m - τ) * (2 - 2 * ‖z‖) ≤ m - τ
        exact mul_le_of_le_one_right hmτ.1 (by linarith [hz.1])
    · rintro _ (⟨⟨x, r⟩, ⟨hx, hr⟩, rfl⟩ | ⟨w, hw, rfl⟩)
      · have hr' : (r : ℝ) ≤ m - τ := hr
        obtain ⟨u, hu, hue⟩ := hline x hx ⟨m - τ, hmτ⟩
          (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hτ]; linarith)
        have hxu : γ u hu = x := (congrArg Prod.fst (hG.injective ((hγe u hu).trans
          (by rw [hue, sub_sub_cancel_left]))) :)
        set ρ := 1 - (r : ℝ) / (2 * (m - τ))
        have hmτ0 : 0 < m - τ := by linarith
        have hρ : 1 / 2 ≤ ρ ∧ ρ ≤ 1 := by
          have h1 : (r : ℝ) / (2 * (m - τ)) ≤ 1 / 2 :=
            (div_le_div_iff₀ (by positivity) two_pos).2 (by linarith)
          have h2 : 0 ≤ (r : ℝ) / (2 * (m - τ)) := div_nonneg r.2.1 (by positivity)
          constructor <;> simp only [ρ] <;> linarith
        have hn : ‖ρ • u‖ = ρ := by
          rw [norm_smul, hu, mul_one, Real.norm_of_nonneg (by linarith)]
        have hz : ρ • u ∈ a₂ := ⟨hn.symm ▸ hρ.1, hn.symm ▸ hρ.2⟩
        refine ⟨ρ • u, mem_closedBall_zero_iff.2 (hn.trans_le hρ.2), ?_⟩
        rw [hd₂ _ hz]
        have hdir' : ‖ρ • u‖⁻¹ • ρ • u = u := by rw [hn, inv_smul_smul₀ (by linarith)]
        refine congrArg G (Prod.ext ?_ (Subtype.ext ?_))
        · have : ∀ v (hv : ‖v‖ = 1), v = u → γ v hv = x := fun v hv h => by subst h; exact hxu
          exact this _ _ hdir'
        · show (m - τ) * (2 - 2 * ‖ρ • u‖) = r
          rw [hn]
          simp only [ρ]
          field_simp
          ring
      · have hw' := mem_closedBall_zero_iff.1 hw
        have hn : ‖(1 / 2 : ℝ) • w‖ ≤ 1 / 2 := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          linarith
        refine ⟨(1 / 2 : ℝ) • w, mem_closedBall_zero_iff.2 (by linarith), ?_⟩
        rw [hd₁ _ hn, smul_smul]
        norm_num
  have hΓ : ∀ z ∈ closedBall (0 : ℂ) 1, d z ∈ frontier Δ ↔ ‖z‖ = 1 := fun z hz => by
    rcases hcov.subset hz with h | h
    · rw [hd₁ z h]
      refine iff_of_false (fun hf => hf.2 (hcapH _ (h₁ h)).1) fun h' => ?_
      linarith [show ‖z‖ ≤ 1 / 2 from h]
    · rw [hd₂ z h, hfrontier _ (htube ⟨_, ⟨mem_singleton_iff.2 (hγc _ _), ?_⟩, rfl⟩)]
      swap
      · show (m - τ) * (2 - 2 * ‖z‖) ≤ m - τ
        exact mul_le_of_le_one_right hmτ.1 (by linarith [h.1])
      show (m - τ) * (2 - 2 * ‖z‖) = 0 ↔ _
      rw [mul_eq_zero, or_iff_right (by linarith)]
      constructor <;> intro h' <;> linarith
  rw [← hP]
  exact areDiscs_image hdc hdi hΓ

/-- A handle cut at a circle at a height between finished discs and the top keeps the form of the
edge below that height, with one tube fewer. -/
theorem IsShellPart.exists_handleCut [CompactSpace X] [Finite (ConnectedComponents X)]
    (hp : IsShellPart b G f f₀ lo hi A) (hG : IsEmbedding G)
    (hht : ∀ q, baryHeight b (G q) = q.2) (hlo : 0 < lo) (hhi : hi ≤ ε) {σ : ℝ} (hσ : σ ≠ 0)
    {e : OpenPartialHomeomorph (ℂ × ℝ) E3} (he : IsMeridianChart (fun x => σ * f x) e) {m : ℝ}
    (hheight : ∀ p ∈ e.source, baryHeight b (e p) = m + p.2)
    (hint : e.target ⊆ interior (convexHull ℝ (range b))) {τ : ℝ} (hτ : 0 < τ)
    (hsrc : slab (2 * τ) ⊆ e.source) (hm₁ : lo < m - 2 * τ) (hm₂ : m + 2 * τ < hi) {k : E3 → ℝ}
    (hsign : ∀ x ∈ convexHull ℝ (range b), x ∉ e '' slab τ →
      (0 < k x ↔ 0 < f x) ∧ (k x = 0 ↔ f x = 0))
    (hmodel : ∀ p ∈ slab τ, k (e p) = 0 ↔ handleModel τ p = 0) :
    ∃ lo' hi' A', lo ≤ lo' ∧ lo' < hi' ∧ hi' ≤ hi ∧ A' ⊂ A ∧
      IsShellPart b G k f₀ lo' hi' A' := by
  obtain ⟨c, hcA, hband, hline, hslab⟩ :=
    hp.exists_band hG hht hσ he hheight hint hτ hsrc hm₁ hm₂
  obtain ⟨D, hDc, hDlo, hD, hdisj, heq⟩ := hp.exists_discs
  set Δ := convexHull ℝ (range b)
  have hΔ : IsCompact Δ := (finite_range b).isCompact_convexHull (𝕜 := ℝ)
  have hsub : slab τ ⊆ e.source := fun p hp' => hsrc
    ⟨closedBall_subset_closedBall (by linarith) hp'.1,
      Icc_subset_Icc (by linarith) (by linarith) hp'.2⟩
  have hmem : ∀ q, ConnectedComponents.mk q.1 ∈ A → (q.2 : ℝ) ≤ hi → f (G q) = 0 ∧ G q ∈ Δ :=
    fun q h1 h2 => (heq.symm.subset (.inr ⟨q, ⟨h1, h2⟩, rfl⟩)).1
  have hhts : ∀ p ∈ slab τ, baryHeight b (e p) = m + p.2 ∧ e p ∈ Δ := fun p hp' =>
    ⟨hheight p (hsub hp'), interior_subset (hint (e.map_source (hsub hp')))⟩
  have hDs : Disjoint D (e '' slab τ) := disjoint_left.2 fun x hx ⟨p, hp', hpx⟩ => by
    have h1 := (hhts p hp').1
    rw [hpx] at h1
    linarith [hDlo x hx, hp'.2.1]
  -- the disc: the tube below the cut and the lower cap
  set P := tube G {c} (m - τ) ∪ capMap e τ (-1) '' closedBall 0 1
  have htube : tube G {c} (m - τ) ⊆ Δ := fun x ⟨q, hq, h⟩ => h ▸ (hmem q
    ((show _ = c from hq.1).symm ▸ hcA) ((show (q.2 : ℝ) ≤ m - τ from hq.2).trans (by linarith))).2
  have hPd : AreDiscs (frontier Δ) P :=
    areDiscs_tube_union_capMap hG hht hheight hint hτ hsrc (by linarith) (by linarith)
      hband hline htube
  have hcap : ∀ w ∈ closedBall (0 : ℂ) 1,
      ((w, (-1) * handleHeight τ w) : ℂ × ℝ) ∈ slab τ := fun w hw =>
    mem_slab_of_height hτ (mem_closedBall_zero_iff.1 hw) (by simp)
  have hPlow : ∀ x ∈ P, baryHeight b x < m := by
    rintro x (⟨q, hq, rfl⟩ | ⟨w, hw, rfl⟩)
    · rw [hht]
      linarith [show (q.2 : ℝ) ≤ m - τ from hq.2]
    · rw [capMap, (hhts _ (hcap w hw)).1]
      linarith [(handleHeight_mem hτ (mem_closedBall_zero_iff.1 hw)).1]
  have hPΔ : P ⊆ Δ := union_subset htube (by
    rintro _ ⟨w, hw, rfl⟩
    exact (hhts _ (hcap w hw)).2)
  have : T1Space (ConnectedComponents X) :=
    ⟨fun x => connectedComponent_eq_singleton x ▸ isClosed_connectedComponent⟩
  have hPc : IsClosed P := (isClosed_tube hG.continuous ((isClosed_discrete _).preimage
    ConnectedComponents.continuous_coe) _).union ((isCompact_closedBall 0 1).image_of_continuousOn
      (isDiscMap_capMap (e := e) hτ hsub (s := -1) (by simp)).continuousOn).isClosed
  have hDP : IsCompact (D ∪ P) := hΔ.of_isClosed_subset (hDc.union hPc)
    (union_subset (fun x hx => (heq.symm.subset (.inl hx)).1.2) hPΔ)
  obtain ⟨x₀, hx₀, hmax⟩ := hDP.exists_isMaxOn
    ⟨_, .inr (.inr (mem_image_of_mem _ (mem_closedBall_self zero_le_one)))⟩
    (continuous_baryHeight b).continuousOn
  have hx₀m : baryHeight b x₀ < m := hx₀.elim (fun h => by linarith [hDlo x₀ h]) (hPlow x₀)
  set lo' := (max lo (baryHeight b x₀) + m) / 2 with hlo'
  have hlo'₁ : max lo (baryHeight b x₀) < lo' ∧ lo' < m := by
    have : max lo (baryHeight b x₀) < m := max_lt (by linarith) hx₀m
    constructor <;> linarith
  have hoff : ∀ q : X × Icc (0 : ℝ) ε, ConnectedComponents.mk q.1 ∈ A \ {c} → (q.2 : ℝ) ≤ m →
      G q ∉ e '' slab τ := fun q hq hqm hs =>
    hq.2 (hslab q hq.1 (by linarith) hs).1
  refine ⟨lo', m, A \ {c}, by linarith [le_max_left lo (baryHeight b x₀), hlo'₁.1], hlo'₁.2,
    by linarith, sdiff_singleton_ssubset.2 hcA, ⟨D ∪ P, hDc.union hPc, fun x hx => ?_,
      hD.union hPd hDc hPc ?_, ?_, ?_⟩, fun x hx hl => ?_⟩
  · exact ((isMaxOn_iff.1 hmax x hx).trans (le_max_right lo _)).trans_lt hlo'₁.1
  · refine disjoint_left.2 fun x hxD => ?_
    rintro (⟨q, hq, rfl⟩ | ⟨w, hw, rfl⟩)
    · exact disjoint_left.1 hdisj hxD ⟨q, ⟨(show _ = c from hq.1).symm ▸ hcA,
        (show (q.2 : ℝ) ≤ m - τ from hq.2).trans (by linarith)⟩, rfl⟩
    · exact disjoint_left.1 hDs hxD (mem_image_of_mem e (hcap w hw))
  · refine disjoint_left.2 ?_
    rintro x hx ⟨q, hq, rfl⟩
    rcases hx with h | ⟨q', hq', h⟩ | ⟨w, hw, h⟩
    · exact disjoint_left.1 hdisj h ⟨q, ⟨hq.1.1, hq.2.trans (by linarith)⟩, rfl⟩
    · obtain rfl := hG.injective h
      exact hq.1.2 hq'.1
    · exact hoff q hq.1 hq.2 ⟨_, hcap w hw, h⟩
  · refine Subset.antisymm ?_ ?_
    · rintro x ⟨⟨hx0, hxΔ⟩, hxm⟩
      by_cases hxs : x ∈ e '' slab τ
      · -- in the slab the zeros are the caps, and the upper one is above the level
        obtain ⟨p, hp', rfl⟩ := hxs
        have hm0 := (hmodel p hp').1 hx0
        have hw : ‖p.1‖ ≤ 1 := by
          have h := handleModel_le τ p
          rw [hm0] at h
          nlinarith [norm_nonneg p.1]
        have ht := (handleModel_eq_zero_iff hτ hw (abs_le.2 hp'.2)).1 hm0
        have hp2 : p.2 ≤ 0 := by
          have h : m + p.2 ≤ m := (hhts p hp').1 ▸ hxm
          linarith
        rw [abs_of_nonpos hp2] at ht
        refine .inl (.inr (.inr ⟨p.1, mem_closedBall_zero_iff.2 hw, ?_⟩))
        exact congrArg e (Prod.ext rfl (show (-1) * handleHeight τ p.1 = p.2 by linarith))
      rcases heq.subset ⟨⟨(hsign x hxΔ hxs).2.1 hx0, hxΔ⟩,
          (show baryHeight b x ≤ m from hxm).trans (by linarith)⟩ with h | ⟨q, hq, rfl⟩
      · exact .inl (.inl h)
      have hqm : (q.2 : ℝ) ≤ m := hht q ▸ hxm
      by_cases hqc : ConnectedComponents.mk q.1 = c
      · refine .inl (.inr (.inl ⟨q, ⟨hqc, not_lt.1 fun hlt => hxs ?_⟩, rfl⟩))
        have habs : |(q.2 : ℝ) - m| ≤ τ := abs_le.2 ⟨by linarith, by linarith⟩
        obtain ⟨u, hu, hue⟩ := hline q.1 hqc q.2 (by linarith)
        exact ⟨(u, (q.2 : ℝ) - m), ⟨mem_closedBall_zero_iff.2 (by linarith), abs_le.1 habs⟩,
          hue.symm⟩
      · exact .inr ⟨q, ⟨⟨hq.1, hqc⟩, hqm⟩, rfl⟩
    · rintro x ((hx | ⟨q, hq, rfl⟩ | ⟨w, hw, rfl⟩) | ⟨q, hq, rfl⟩)
      · obtain ⟨⟨h0, hxΔ⟩, -⟩ := heq.symm.subset (.inl hx)
        exact ⟨⟨(hsign x hxΔ (disjoint_left.1 hDs hx)).2.2 h0, hxΔ⟩,
          show baryHeight b x ≤ m by linarith [hDlo x hx]⟩
      · have hqc : ConnectedComponents.mk q.1 = c := hq.1
        have hq2 : (q.2 : ℝ) ≤ m - τ := hq.2
        obtain ⟨h0, hqΔ⟩ := hmem q (hqc ▸ hcA) (by linarith)
        refine ⟨⟨?_, hqΔ⟩, show baryHeight b (G q) ≤ m by rw [hht]; linarith⟩
        by_cases hs : G q ∈ e '' slab τ
        · have hτq := abs_le.1 (hslab q (hqc ▸ hcA) (by linarith) hs).2
          obtain ⟨u, hu, hue⟩ := hline q.1 hqc q.2 (abs_le.2 ⟨by linarith, by linarith⟩)
          show k (G (q.1, q.2)) = 0
          rw [hue, show (q.2 : ℝ) - m = -τ by linarith]
          refine (hmodel _ ⟨mem_closedBall_zero_iff.2 (by linarith), by constructor <;> linarith⟩).2
            ?_
          rw [handleModel_of_le hτ (show τ ≤ |(-τ : ℝ)| by rw [abs_neg, abs_of_pos hτ]), hu]
          norm_num
        · exact (hsign _ hqΔ hs).2.2 h0
      · refine ⟨⟨(hmodel _ (hcap w hw)).2 ?_, (hhts _ (hcap w hw)).2⟩,
          (hPlow _ (.inr (mem_image_of_mem _ hw))).le⟩
        have hw' := mem_closedBall_zero_iff.1 hw
        refine (handleModel_eq_zero_iff hτ hw' (abs_le.2 (hcap w hw).2)).2 ?_
        rw [abs_mul, abs_neg, abs_one, one_mul, abs_of_pos (handleHeight_mem hτ hw').1]
      · have hq2 : (q.2 : ℝ) ≤ m := hq.2
        obtain ⟨h0, hqΔ⟩ := hmem q hq.1.1 (by linarith)
        exact ⟨⟨(hsign _ hqΔ (hoff q hq.1 hq2)).2.2 h0, hqΔ⟩,
          show baryHeight b (G q) ≤ m by rw [hht]; exact hq2⟩
  · -- away from the slab the signs are the old ones
    obtain ⟨q, hq, rfl⟩ := hx
    have hq2 : (q.2 : ℝ) ≤ m := hq.2
    have hqs := hoff q hq.1 hq2
    have hl' : lo ≤ baryHeight b (G q) := by linarith [le_max_left lo (baryHeight b x₀), hlo'₁.1]
    have hqi : G q ∈ interior Δ := (mem_interior_convexHull_iff_baryHeight_pos b _).2
      ⟨(hmem q hq.1.1 (by linarith)).2, hlo.trans_le hl'⟩
    filter_upwards [hp.eventually_sign _ ⟨q, ⟨hq.1.1, by linarith⟩, rfl⟩ hl',
      ((isCompact_slab τ).image_of_continuousOn
        (e.continuousOn.mono hsub)).isClosed.isOpen_compl.eventually_mem hqs,
      isOpen_interior.mem_nhds hqi] with y hy hys hyi
    have := hsign y (interior_subset hyi) hys
    exact ⟨this.1.trans hy.1, this.2.trans hy.2⟩

/-- At a level above the finished discs a function with the zeros of a shell part is transverse to
the height, since the function it came from is. -/
theorem IsShellPart.exists_kernel_vector {m : ℝ} {H : E3 → ℝ}
    (hp : IsShellPart b G f f₀ lo hi A) (hH : ContDiff ℝ ∞ H)
    (hHe : H =ᶠ[𝓝ˢ (convexHull ℝ (range b))] f) (hd₀ : ContDiff ℝ ∞ f₀)
    (hreg₀ : ∀ x ∈ convexHull ℝ (range b), f₀ x = 0 → fderiv ℝ f₀ x ≠ 0)
    (hker : ∀ x ∈ convexHull ℝ (range b), f₀ x = 0 → baryHeight b x = m →
      ∃ v, fderiv ℝ f₀ x v = 0 ∧ fderiv ℝ (baryHeight b) x v ≠ 0)
    (hlo : lo ≤ m) (hhi : m ≤ hi) :
    ∀ x ∈ convexHull ℝ (range b), H x = 0 → baryHeight b x = m →
      ∃ v, fderiv ℝ H x v = 0 ∧ fderiv ℝ (baryHeight b) x v ≠ 0 := by
  intro x hxΔ hx0' hxm
  have hx0 : f x = 0 := (hHe.self_of_nhdsSet hxΔ).symm.trans hx0'
  obtain ⟨D, -, hDlo, -, -, heq⟩ := hp.exists_discs
  have hxt : x ∈ tube G A hi := by
    rcases heq.subset ⟨⟨hx0, hxΔ⟩, show baryHeight b x ≤ hi by linarith⟩ with h | h
    · linarith [hDlo x h]
    · exact h
  have hev := hp.eventually_sign x hxt (by linarith)
  have hx₀ : f₀ x = 0 := hev.self_of_nhds.2.1 hx0
  obtain ⟨v, hv, hv'⟩ := hker x hxΔ hx₀ hxm
  refine ⟨v, by_contra fun hne => ?_, hv'⟩
  refine fderiv_apply_ne_zero_of_eventually_pos (hH.differentiable (by simp) x)
    (hd₀.differentiable (by simp) x) hx0' hx₀ (hreg₀ x hxΔ hx₀) ?_ hne hv
  filter_upwards [hev, hHe.filter_mono (nhds_le_nhdsSet hxΔ)] with y hy hy'
  exact fun hp => hy.1.1 (show 0 < f y by rwa [hy'] at hp)

/-- Tubes over all circles at a level are a shell part without discs. -/
theorem isShellPart_univ (lo : ℝ)
    (hGr : range G = {x | f x = 0} ∩ convexHull ℝ (range b) ∩ {x | baryHeight b x ≤ ε})
    (hf : f₀ =ᶠ[𝓝ˢ (convexHull ℝ (range b))] f) : IsShellPart b G f f₀ lo ε univ := by
  refine ⟨⟨∅, isClosed_empty, fun x hx => hx.elim, fun x hx => hx.elim, empty_disjoint _, ?_⟩,
    fun x hx _ => ?_⟩
  · rw [empty_union, tube, ← hGr, ← image_univ]
    exact congrArg (G '' ·) (Set.ext fun q => iff_of_true trivial ⟨mem_univ _, q.2.2.2⟩)
  · obtain ⟨q, -, rfl⟩ := hx
    filter_upwards [hf.filter_mono (nhds_le_nhdsSet (hGr.subset (mem_range_self q)).1.2)] with y hy
    exact ⟨iff_of_eq (congrArg (0 < ·) hy.symm), iff_of_eq (congrArg (· = 0) hy.symm)⟩

end Canon.Chartwise
