/-
Lemmas only: the components of bare maps and those of their limit.
-/
import Canon.Lemmas.BareCurves.CompactSolutions
import Canon.Lemmas.BareCurves.Linear.FormRange

/-!
# Components of bare maps and of their limit

Let bare maps without small components tend to `v` off finitely many points.  If all components of
`v` meet an open set, so do in the end all components of these maps.

## Main results

* `BareCurves.eventually_forall_exists_mem`: the components of maps that tend to `v`.
* `BareCurves.exists_isClosed_forall_exists_mem`: the components of holomorphic curves for
  structures near a given one.
-/

open AlgebraicTopology Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] {L : Set X}

/-- A component of a map near `v` that is not small contains values of the parametrisation `ψ`. -/
theorem exists_forall_exists_mem_connectedComponent {w : X → V} (hw : Continuous w) {δ : ℝ}
    (hδ : 0 < δ) (v : BareMap L) (P : Finset v.carrier) :
    ∃ W : Set v.carrier, IsOpen W ∧ ↑P ⊆ W ∧
      ∃ U : Set (v.carrier × X), IsOpen U ∧ (∀ p, (p, v.toFun p) ∈ U) ∧
        ∀ (u : BareMap L) (ψ : v.carrier → u.carrier), BareMap.IsExactOff W U ψ →
          ∀ p, (∃ q ∈ connectedComponent p, δ ≤ ‖w (u.toFun q) - w (u.toFun p)‖) →
            ∃ x ∉ W, ψ x ∈ connectedComponent p := by
  obtain ⟨s, hs, hsδ⟩ : ∃ s > 0, 2 * P.card * s < δ := by
    refine ⟨δ / (2 * P.card + 1), by positivity, ?_⟩
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    linarith
  have hwv : Continuous fun p => w (v.toFun p) := hw.comp v.continuous_toFun
  let y : Fin P.card → V := fun i => w (v.toFun (P.equivFin.symm i))
  refine ⟨⋃ i, {x | ‖w (v.toFun x) - y i‖ < s / 2}, isOpen_iUnion fun i =>
    isOpen_lt (hwv.sub continuous_const).norm continuous_const, fun x hx => mem_iUnion.2
      ⟨P.equivFin ⟨x, hx⟩, by simpa [y] using hs⟩, {x | ‖w x.2 - w (v.toFun x.1)‖ < s / 2},
      isOpen_lt ((hw.comp continuous_snd).sub (hwv.comp continuous_fst)).norm continuous_const,
      fun p => by simpa using hs, fun u ψ hψ p ⟨q, hq, hpq⟩ => ?_⟩
  by_contra! h
  have h1 : ∀ z ∈ (fun q => w (u.toFun q)) '' connectedComponent p, ∃ i, ‖z - y i‖ ≤ s := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hx, hxz⟩ := hψ.2.2 z fun ⟨x, hx, hxz⟩ => h x hx (hxz ▸ hz)
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    have hi : ‖w (v.toFun x) - y i‖ < s / 2 := hi
    have hxz : ‖w (u.toFun z) - w (v.toFun x)‖ < s / 2 := hxz
    exact ⟨i, (norm_sub_le_norm_sub_add_norm_sub _ (w (v.toFun x)) _).trans (by linarith)⟩
  have h2 := norm_sub_le_of_isPreconnected (isPreconnected_connectedComponent.image _
    (hw.comp u.continuous_toFun).continuousOn) h1 (mem_image_of_mem _ hq)
      (mem_image_of_mem _ mem_connectedComponent)
  exact (hpq.trans h2).not_gt hsδ

variable {α : Type*} {u : α → BareMap L} {v : BareMap L} {P : Finset v.carrier}
  {ψ : ∀ k, v.carrier → (u k).carrier}

/-- The parametrisations `ψ k` map all points near `x` to the same component. -/
theorem exists_mem_nhds_forall_mem {l : Filter α}
    (h : Tendsto (fun k => (⟨u k, ψ k⟩ : Σ v' : BareMap L, v.carrier → v'.carrier)) l
      (v.exactApproach P)) {x : v.carrier} (hx : x ∉ P) :
    ∃ N ∈ 𝓝 x, ∀ᶠ k in l, ∀ y ∈ N, ∀ z ∈ N, ψ k z ∈ connectedComponent (ψ k y) := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) v.carrier
  obtain ⟨A, W, hA, hW, hxA, hPW, hAW⟩ := SeparatedNhds.of_isCompact_isCompact
    (isCompact_singleton (x := x)) P.finite_toSet.isCompact (disjoint_singleton_left.2 hx)
  refine ⟨connectedComponentIn A x, hA.connectedComponentIn.mem_nhds
    (mem_connectedComponentIn (hxA rfl)), ?_⟩
  filter_upwards [eventually_isCloseOff h hW hPW isOpen_univ fun _ => trivial] with k hk y hy z hz
  obtain ⟨⟨O, hO, hψ, -⟩, -⟩ := hk
  have h1 : ContinuousOn (ψ k) O := continuousOn_iff_continuous_domRestrict.2 hψ.continuous
  exact (isPreconnected_connectedComponentIn.image _ (h1.mono fun q hq => hO
    (disjoint_left.1 hAW (connectedComponentIn_subset _ _ hq)))).subset_connectedComponent
      (mem_image_of_mem _ hy) (mem_image_of_mem _ hz)

/-- **The components of nearby maps** meet an open set that all components of their limit meet. -/
theorem eventually_forall_exists_mem {l : Filter α}
    (h : Tendsto (fun k => (⟨u k, ψ k⟩ : Σ v' : BareMap L, v.carrier → v'.carrier)) l
      (v.exactApproach P)) {w : X → V} (hw : Continuous w) {δ : ℝ} (hδ : 0 < δ)
    (hu : ∀ᶠ k in l, ∀ p, ∃ q ∈ connectedComponent p,
      δ ≤ ‖w ((u k).toFun q) - w ((u k).toFun p)‖) {O : Set X} (hO : IsOpen O)
    (hv : ∀ p, ∃ q ∈ connectedComponent p, v.toFun q ∈ O) :
    ∀ᶠ k in l, ∀ p, ∃ q ∈ connectedComponent p, (u k).toFun q ∈ O := by
  by_contra hcon
  obtain ⟨W, hW, hPW, U, hU, hvU, hWU⟩ := exists_forall_exists_mem_connectedComponent hw hδ v P
  have h1 : ∃ᶠ k in l, ∃ x ∉ W, ∀ q ∈ connectedComponent (ψ k x), (u k).toFun q ∉ O := by
    refine (not_eventually.1 hcon).and_eventually
      (hu.and (eventually_isCloseOff h hW hPW hU hvU)) |>.mono fun k ⟨h2, h3, h4⟩ => ?_
    push Not at h2
    obtain ⟨p, hp⟩ := h2
    obtain ⟨x, hx, hxp⟩ := hWU (u k) (ψ k) h4 p (h3 p)
    exact ⟨x, hx, connectedComponent_eq hxp ▸ hp⟩
  -- the points `x k` on such components tend to a point
  have := frequently_iff_neBot.1 h1
  obtain ⟨l', hl', h2⟩ : ∃ l' : Ultrafilter α, ↑l' ≤ l ∧
      ∀ᶠ k in l', ∃ x ∉ W, ∀ q ∈ connectedComponent (ψ k x), (u k).toFun q ∉ O :=
    ⟨_, (Ultrafilter.of_le _).trans inf_le_left,
      (Ultrafilter.of_le _).trans inf_le_right (mem_principal_self _)⟩
  have : Nonempty v.carrier := let ⟨_, x, _⟩ := h2.exists; ⟨x⟩
  obtain ⟨x, hx⟩ := h2.choice
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.ultrafilter_le_nhds (l'.map x) (by simp)
  have hx₀ : Tendsto x l' (𝓝 x₀) := hx₀
  have hx₀P : x₀ ∉ P := fun hP => by
    obtain ⟨k, hk, hk'⟩ := ((hx₀.eventually_mem (hW.mem_nhds (hPW hP))).and hx).exists
    exact hk'.1 hk
  let D : Set v.carrier := {y | ∀ᶠ k in l', ∀ q ∈ connectedComponent (ψ k y), (u k).toFun q ∉ O}
  have hD {y : v.carrier} (hy : y ∉ P) : ∃ N ∈ 𝓝 y, ∀ z ∈ N, z ∈ D ↔ y ∈ D := by
    obtain ⟨N, hN, h3⟩ := exists_mem_nhds_forall_mem (h.mono_left hl') hy
    refine ⟨N, hN, fun z hz => eventually_congr (h3.mono fun k hk => ?_)⟩
    rw [connectedComponent_eq (hk z hz y (mem_of_mem_nhds hN))]
  have hx₀D : x₀ ∈ D := by
    obtain ⟨N, hN, h3⟩ := exists_mem_nhds_forall_mem (h.mono_left hl') hx₀P
    filter_upwards [h3, hx, hx₀.eventually_mem hN] with k h4 h5 h6
    rw [← connectedComponent_eq (h4 _ h6 x₀ (mem_of_mem_nhds hN))]
    exact h5.2
  -- so are all points of the component off `P`
  have hC := (BorderedRiemannSurface.isOpen_connectedComponent x₀).inter
    ((𝓡∂ 2).isOpen_interior (M := v.carrier) (n := ∞) (by simp))
  have hdense {G : Set v.carrier} (hG : IsOpen G) {y : v.carrier} (hy : y ∈ connectedComponent x₀)
      (hyG : y ∈ G) : ∃ z ∈ (connectedComponent x₀ ∩ (𝓡∂ 2).interior v.carrier) \ P, z ∈ G := by
    obtain ⟨z, ⟨hz, hzG⟩, hzi⟩ := mem_closure_iff.1 ((𝓡∂ 2).dense_interior (M := v.carrier) y) _
      ((BorderedRiemannSurface.isOpen_connectedComponent x₀).inter hG) ⟨hy, hyG⟩
    obtain ⟨t, ht, htP⟩ := nonempty_sdiff_of_finite (hC.inter hG) ⟨z, ⟨hz, hzi⟩, hzG⟩
      P.finite_toSet
    exact ⟨t, ⟨ht.1, htP⟩, ht.2⟩
  have key : (connectedComponent x₀ ∩ (𝓡∂ 2).interior v.carrier) \ P ⊆ interior D := by
    refine (Manifold.isPreconnected_diff_finite (I := 𝓡∂ 2)
      (Module.one_lt_rank_of_one_lt_finrank (by simp)) hC
        (BorderedRiemannSurface.isPreconnected_connectedComponent_inter_interior x₀)
          (fun _ h => h.2) P.finite_toSet).subset_of_closure_inter_subset isOpen_interior ?_
            fun y ⟨hy, hyA⟩ => ?_
    · obtain ⟨N, hN, h3⟩ := hD hx₀P
      exact hdense isOpen_interior mem_connectedComponent
        (mem_interior_iff_mem_nhds.2 (mem_of_superset hN fun z hz => (h3 z hz).2 hx₀D))
    · obtain ⟨N, hN, h3⟩ := hD hyA.2
      obtain ⟨z, hz, hzD⟩ := mem_closure_iff_nhds.1 hy N hN
      have h4 := (h3 z hz).1 (interior_subset hzD)
      exact mem_interior_iff_mem_nhds.2 (mem_of_superset hN fun z hz => (h3 z hz).2 h4)
  obtain ⟨q, hq, hqO⟩ := hv x₀
  obtain ⟨t, ht, htO⟩ := hdense (hO.preimage v.continuous_toFun) hq hqO
  have h3 : ∀ᶠ k in l', (u k).toFun (ψ k t) ∈ O := by
    filter_upwards [eventually_isCloseOff (h.mono_left hl') (isOpen_compl_singleton (x := t))
      (fun y hy (hyt : y = t) => ht.2 (hyt ▸ hy)) (U := {y | y.1 ≠ t ∨ y.2 ∈ O})
        ((isOpen_compl_singleton.preimage continuous_fst).union (hO.preimage continuous_snd))
          fun y => (ne_or_eq y t).imp_right fun hy : y = t => hy ▸ htO] with k hk
    exact (hk.2.1 t (by simp)).resolve_left (by simp)
  have h4 : t ∈ D := interior_subset (key ht)
  obtain ⟨k, h5, h6⟩ := (h3.and h4).exists
  exact h6 _ mem_connectedComponent h5

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
  {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}
  {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {n : ℤ} {K : Set X}
  {a ε₀ : ℝ} [NormedSpace ℝ V] [FiniteDimensional ℝ V] {w : X → V}

/-- **Components for small perturbations**: if all components of the curves for `J` meet an open
set `O`, those of the curves for structures near `J` meet the interior of a closed part of `O`. -/
theorem exists_isClosed_forall_exists_mem (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J) (hi : σ.IsLagrangianEmbedding (𝓡 3) i)
    (hc : IsClosed (range i)) (hK : IsCompact K) (hε₀ : 0 < ε₀) (hA : IsConfined σ J 𝒜 n K a ε₀)
    {O : Set X} (hO : IsOpen O)
    (hmeet : ∀ u : BareMap (range i), u.IsHolomorphic (fun _ => J) →
      n ≤ eulerCharacteristic u.carrier → (∃ A ∈ 𝒜, HasClass (range i) u.toFun A) →
        ∀ p, ∃ q ∈ connectedComponent p, u.toFun q ∈ O) :
    ∃ C ⊆ O, IsClosed C ∧ ∃ ε > 0, ∀ (u : BareMap (range i)) (J' : u.carrier → EndoField E X),
      (∀ p x, (J' p x).comp (J' p x) = -ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) x)) →
      (∀ p, IsWithin σ J ε (u.toFun p) (J' p (u.toFun p)) (J (u.toFun p))) → u.IsHolomorphic J' →
      n ≤ eulerCharacteristic u.carrier → (∃ A ∈ 𝒜, HasClass (range i) u.toFun A) →
        ∀ p, ∃ q ∈ connectedComponent p, u.toFun q ∈ interior C := by
  have hσ' : IsContinuousFamily (fun _ : ℝ => σ) fun _ => J := fun t K _ ε hε =>
    .of_forall fun s x _ v w => by
      rw [sub_self, abs_zero]
      exact mul_nonneg hε.le (add_nonneg (apply_nonneg_of_isTamed σ hσ x v)
        (apply_nonneg_of_isTamed σ hσ x w))
  obtain ⟨ε₁, hε₁, h₁⟩ := exists_forall_exists_limit hw (J := fun _ => J) (fun _ =>
    ⟨univ, univ_mem, fun _ _ => hJ, (hJ.contMDiff.comp contMDiff_snd).contMDiffOn⟩) (fun _ => hσ)
      hσ' (fun _ => hi) hc hK hε₀ fun _ _ => hA
  obtain ⟨ε₂, hε₂, C, h₂⟩ := exists_forall_isTameMap σ hJ hσ hw.contMDiff hK
  obtain ⟨δ, hδ, h₃⟩ := exists_le_norm_sub hw hi hc hK C
  -- closed sets that exhaust `O`
  have hwc := hw.contMDiff.continuous
  let F (k : ℕ) : Set X := (w ⁻¹' Metric.thickening (1 / (k + 1)) (w '' Oᶜ))ᶜ
  have hF (k) : IsClosed (F k) := (Metric.isOpen_thickening.preimage hwc).isClosed_compl
  have hFO (k) : F k ⊆ O := compl_subset_comm.1 fun x hx =>
    Metric.self_subset_thickening Nat.one_div_pos_of_nat _ (mem_image_of_mem w hx)
  have hFm {j k : ℕ} (h : j ≤ k) : interior (F j) ⊆ interior (F k) := interior_mono
    (compl_subset_compl.2 (preimage_mono (Metric.thickening_mono (Nat.one_div_le_one_div h) _)))
  have hFx {x} (hx : x ∈ O) : ∃ k, x ∈ interior (F k) := by
    obtain ⟨U, hU, rfl⟩ := hw.isEmbedding.isOpen_iff.1 hO
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU _ hx
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hr)
    refine ⟨k, mem_interior.2 ⟨w ⁻¹' Metric.ball (w x) (r / 2), fun y hy hyk => ?_,
      Metric.isOpen_ball.preimage hwc, by simp [hr]⟩⟩
    obtain ⟨_, ⟨z, hz, rfl⟩, hyz⟩ := Metric.mem_thickening_iff.1 hyk
    exact hz (hrU (Metric.mem_ball'.2 (by
      linarith [dist_triangle (w x) (w y) (w z), Metric.mem_ball'.1 hy])))
  by_contra! hcon
  let ε (k : ℕ) : ℝ := min (min ε₀ (min ε₁ ε₂)) (1 / (k + 1))
  have hε (k : ℕ) : 0 < ε k := lt_min (lt_min hε₀ (lt_min hε₁ hε₂)) (by positivity)
  choose u J' hJ' hwi hu hn hcl p hp using fun k => hcon (F k) (hFO k) (hF k) (ε k) (hε k)
  have (k : ℕ) : Nonempty (u k).carrier := ⟨p k⟩
  have hle (k : ℕ) {r : ℝ} (h : ε k ≤ r) (q) := isWithin_mono hσ (hε k).le h (hwi k q)
  obtain ⟨N, hN, h₄⟩ := h₁ 0 (by simp)
  obtain ⟨v, P, ψ, hψ, hvn, hvA, hv⟩ := h₄ (hyperfilter ℕ) (fun _ => 0) u J'
    (fun _ => ⟨by simp, mem_of_mem_nhds hN⟩) tendsto_const_nhds hJ'
      (fun k => hle k (by simp [ε])) hu hn hcl
  have hvJ : v.IsHolomorphic fun _ => J := hv (fun _ => J) (fun _ => hJ.comp_self)
    (hJ.contMDiff.comp contMDiff_snd) fun O _ _ δ hδ => Nat.hyperfilter_le_atTop (by
      filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const hδ]
        with k hk q _ _ _ using hle k ((min_le_right _ _).trans hk) _)
  have huK (k : ℕ) := (hA (u k) (J' k) (hle k (by simp [ε])) (hu k) (hn k) (hcl k)).1
  -- all components of the limit meet one of them
  obtain ⟨j, hj⟩ : ∃ j, ∀ p, ∃ q ∈ connectedComponent p, v.toFun q ∈ interior (F j) := by
    obtain ⟨j, hj⟩ := isCompact_univ.elim_directed_cover
      (fun j => {p | ∃ q ∈ connectedComponent p, v.toFun q ∈ interior (F j)})
      (fun j => isOpen_iff_mem_nhds.2 fun p hp => mem_of_superset
        ((BorderedRiemannSurface.isOpen_connectedComponent p).mem_nhds mem_connectedComponent)
          fun y hy => by rwa [mem_ofPred_eq, ← connectedComponent_eq hy])
      (fun p _ => by
        obtain ⟨q, hq, hqO⟩ := hmeet v hvJ hvn hvA p
        exact mem_iUnion.2 ((hFx hqO).imp fun j hj => ⟨q, hq, hj⟩))
      (Monotone.directed_le fun j k h p ⟨q, hq, hqj⟩ => ⟨q, hq, hFm h hqj⟩)
    exact ⟨j, fun p => hj (mem_univ p)⟩
  obtain ⟨k, hk, hjk⟩ := ((eventually_forall_exists_mem (hψ.mono_right inf_le_left)
    hwc hδ (.of_forall fun k => h₃ (u k) (h₂ (u k) (J' k) (hle k (by simp [ε])) (hu k) (huK k))
      (huK k)) isOpen_interior hj).and (Nat.hyperfilter_le_atTop (eventually_ge_atTop j))).exists
  obtain ⟨q, hq, hqO⟩ := hk (p k)
  exact hp k q hq (hFm hjk hqO)

end BareCurves
