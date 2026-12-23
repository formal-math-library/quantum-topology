/-
Periodic domains of a family of cuts and a closed set.
-/
import Canon.Lemmas.FloerAnalysis.ISO.PeriodicBridge

/-!
# Periodic domains relative to a closed set

For a family of cuts and a closed set `A` which is nowhere a neighbourhood in a cut, a function
that splits along the two has one coefficient for each cut, and plus that combination of the cut
functions it is continuous off `A`.  So its change along a path off `A` is read from the crossing
numbers of the path.  No structure is asked of `A`: for a bordered diagram it is the wedge of the
arcs with the circles.

## Main results

* `FloerAnalysis.Isotopy.exists_coeff_of_isSplit`: the change along paths off the closed set.
* `FloerAnalysis.Isotopy.periodicDomain_eq_zero_of_crossing`: paths of crossing numbers `±1`
  from a base point kill non-negative periodic domains.
-/

open Set Filter Topology
open Manifold3 (IsPeriodicDomain IsCrossingChart)

noncomputable section

namespace FloerAnalysis.Isotopy

variable {X : Type*} [TopologicalSpace X] {ι : Type*} [Fintype ι] {F : CutFamily X ι} {A : Set X}

/-- Cuts that cross a closed set in crossing charts are dense in themselves off it. -/
theorem subset_closure_sdiff_of_crossingChart
    (hX : ∀ p ∈ A ∩ F.union, ∃ c, IsCrossingChart univ A F.union p c) (i : ι) :
    F.curve i ⊆ closure (F.curve i \ A) := by
  intro p hp
  by_cases hA : p ∈ A
  · obtain ⟨c, hc⟩ := hX p ⟨hA, F.mem_union.2 ⟨i, hp⟩⟩
    refine mem_closure_iff_nhds.2 fun N hN => ?_
    obtain ⟨r, hr, hr1, hmap⟩ := exists_ball_subset hc (inter_mem hN (F.others_compl_mem_nhds hp))
    have hz : ((r / 2 : ℝ) : ℂ) * Complex.I ∈ Metric.ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
      linarith
    obtain ⟨hA', hB⟩ := hc.2.2 _ (Metric.ball_subset_ball hr1 hz)
    obtain ⟨l, hl⟩ := F.mem_union.1 (hB.2 (by simp))
    refine ⟨chartPoint c (((r / 2 : ℝ) : ℂ) * Complex.I), (hmap hz).1, ?_, fun h => ?_⟩
    · rcases eq_or_ne l i with rfl | hne
      · exact hl
      · exact absurd (mem_iUnion₂.2 ⟨l, hne, hl⟩) (hmap hz).2
    · have h0 := hA'.1 h
      simp at h0
      exact hr.ne' h0
  · exact subset_closure ⟨hp, hA⟩

/-- **One coefficient for each cut.**  The change of a split function along a path off the
closed set is the sum of the crossing numbers weighted by the coefficients. -/
theorem exists_coeff_of_isSplit (hA : IsClosed A) {φ : X → ℤ} (hφ : IsSplit A F.union φ)
    (hd : ∀ i, F.curve i ⊆ closure (F.curve i \ A)) :
    ∃ N : ι → ℤ, ∀ {x y : X}, x ∉ F.union → y ∉ F.union → ∀ γ : Path x y, (∀ t, γ t ∉ A) →
      ((φ y : ℝ) - φ x) = ∑ i, (N i : ℝ) * crossing (F.isCut i) γ := by
  choose U hU hpU f g hf hg hfg using id hφ
  choose W n E hW hpW hWU hE h using fun p => F.exists_localLift (hU p) (hg p) (hpU p)
  set S : (ι → ℤ) → X → ℝ := fun m x => (φ x : ℝ) + F.combo m x with hS
  set D : Set X := (A ∪ F.union)ᶜ with hD
  set T : X → X → ℝ := fun p x => E p x + f p x with hT
  have hTc : ∀ p, ∀ x ∈ W p, x ∉ A → ContinuousAt (T p) x := fun p x hx hxA =>
    ((hE p).continuousAt ((hW p).mem_nhds hx)).add
      (continuous_of_discreteTopology.continuousAt.comp ((hf p).continuousAt
        (((hU p).sdiff hA).mem_nhds ⟨hWU p hx, hxA⟩)))
  have hTS : ∀ p, ∀ x ∈ W p, x ∈ D → S (n p) x = T p x := fun p x hx hxD => by
    have h1 := h p x hx fun hm => hxD (Or.inr hm)
    simp only [hS, hT, hfg p x ⟨hWU p hx, hxD⟩, ← h1]
    push_cast
    ring
  have heq : ∀ i, ∀ p q z, z ∈ W p → z ∈ W q → z ∈ F.curve i → z ∉ A → n p i = n q i := by
    intro i p q z hzp hzq hzi hzA
    refine sub_eq_zero.1 (F.eq_zero_of_tendsto_combo (n p - n q) hzi hA hzA
      (L := T p z - T q z) ?_)
    refine (((hTc p z hzp hzA).sub (hTc q z hzq hzA)).tendsto.mono_left
      nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (inter_mem ((hW p).mem_nhds hzp) ((hW q).mem_nhds hzq))] with x hxD hx
    have hx' : x ∈ D := fun h' => hxD h'.symm
    show T p x - T q x = _
    rw [F.combo_sub, ← hTS p x hx.1 hx', ← hTS q x hx.2 hx']
    simp only [hS]
    ring
  have hN : ∀ i, ∃ N, ∀ p ∈ F.curve i, n p i = N := fun i => by
    obtain ⟨p₀, hp₀⟩ := (F.isConnected i).nonempty
    refine ⟨n p₀ i, fun p hp => (F.isConnected i).isPreconnected.constant (f := fun q => n q i)
      (fun q hq => ?_) hp hp₀⟩
    refine (continuousWithinAt_const (b := n q i)).congr_of_eventuallyEq ?_ rfl
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((hW q).mem_nhds (hpW q))]
      with y hy hyW
    obtain ⟨z, ⟨hzy, hzq⟩, hzi, hzA⟩ :=
      mem_closure_iff.1 (hd i hy) _ ((hW y).inter (hW q)) ⟨hpW y, hyW⟩
    exact heq i y q z hzy hzq hzi hzA
  choose N hN using hN
  refine ⟨N, fun {x y} hxF hyF γ hγ => ?_⟩
  have hDd : Aᶜ ⊆ closure D := by
    rw [hD, compl_union]
    exact F.dense_compl_union.open_subset_closure_inter hA.isOpen_compl
  have hlim : ∀ p ∈ Aᶜ, ∃ L, Tendsto (S N) (𝓝[D] p) (𝓝 L) := fun p hp => by
    have hc : ContinuousAt (fun z => T p z + F.combo (N - n p) z) p :=
      (hTc p p (hpW p) hp).add (F.continuousAt_combo _ fun i hi => by simp [hN i p hi])
    refine ⟨_, (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((hW p).mem_nhds (hpW p))]
      with z hz hzW
    rw [F.combo_sub, ← hTS p z hzW hz]
    simp only [hS]
    ring
  set Ψ := extendFrom D (S N) with hΨ
  have hΨc : ContinuousOn Ψ Aᶜ := continuousOn_extendFrom hDd hlim
  have hDo : IsOpen D := (hA.union F.isClosed_union).isOpen_compl
  have hval : ∀ z ∈ D, Ψ z = S N z := fun z hz => extendFrom_eq (subset_closure hz)
    (((continuous_of_discreteTopology.continuousAt.comp
      (hφ.continuousOn.continuousAt (hDo.mem_nhds hz))).add
      (F.continuousAt_combo_of_notMem N fun h' => hz (Or.inr h'))).tendsto.mono_left
        nhdsWithin_le_nhds)
  let h' : C(unitInterval, ℝ) := ⟨fun t => Ψ (γ t), hΨc.comp_continuous γ.continuous hγ⟩
  have hh : ∀ t, (h' t : AddCircle (1 : ℝ)) = (F.combo N (γ t) : AddCircle (1 : ℝ)) := by
    intro t
    have : (𝓝[D] γ t).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hDd (hγ t))
    refine tendsto_nhds_unique_of_eventuallyEq
      (f := fun z => (Ψ z : AddCircle (1 : ℝ)))
      (g := fun z => (F.combo N z : AddCircle (1 : ℝ))) (l := 𝓝[D] γ t) ?_ ?_ ?_
    · exact (((AddCircle.continuous_mk' 1).continuousAt.comp
        (hΨc.continuousAt (hA.isOpen_compl.mem_nhds (hγ t)))).tendsto).mono_left nhdsWithin_le_nhds
    · exact ((F.continuous_coe_combo N).tendsto _).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have h0 : (((φ z : ℤ) : ℝ) : AddCircle (1 : ℝ)) = 0 :=
        (AddCircle.coe_eq_zero_iff 1).2 ⟨φ z, by simp⟩
      rw [hval z hz]
      simp only [hS, AddCircle.coe_add, h0, zero_add]
  rw [sum_mul_crossing F N γ h' hh]
  have hx : x ∈ D := fun h => h.elim (γ.source ▸ hγ 0) hxF
  have hy : y ∈ D := fun h => h.elim (γ.target ▸ hγ 1) hyF
  simp only [h', ContinuousMap.coe_mk, γ.source, γ.target, hval x hx, hval y hy, hS]
  ring

/-- **Non-negative periodic domains vanish** when for each cut and each sign a path off the
closed set from the base point crosses that cut once with that sign and no other, and every point
off the closed set is joined to the base point there. -/
theorem periodicDomain_eq_zero_of_crossing [LocallyConnectedSpace X] (hA : IsClosed A) {w : X}
    (hw : w ∉ F.union)
    (hX : ∀ p ∈ A ∩ F.union, ∃ c, IsCrossingChart univ A F.union p c)
    (hcross : ∀ i, ∀ e : ℝ, e = 1 ∨ e = -1 → ∃ y, y ∉ F.union ∧ ∃ γ : Path w y,
      (∀ t, γ t ∉ A) ∧ crossing (F.isCut i) γ = e ∧ ∀ j, j ≠ i → crossing (F.isCut j) γ = 0)
    (hjoin : ∀ x, x ∉ A → JoinedIn Aᶜ w x)
    {b : Set X} {φ : X → ℤ} (hφ : IsPeriodicDomain univ A F.union b φ) (hφw : φ w = 0)
    (hpos : ∀ x ∉ A ∪ F.union, 0 ≤ φ x) {x : X} (hx : x ∉ A ∪ F.union) : φ x = 0 := by
  obtain ⟨N, hN⟩ := exists_coeff_of_isSplit hA
    (isSplit_of_isPeriodicDomain hA F.isClosed_union hX hφ)
    (subset_closure_sdiff_of_crossingChart hX)
  have hN0 : ∀ i, N i = 0 := fun i => by
    have key : ∀ e : ℝ, e = 1 ∨ e = -1 → 0 ≤ (N i : ℝ) * e := fun e he => by
      obtain ⟨y, hy, γ, hγ, hγi, hγj⟩ := hcross i e he
      have h := hN hw hy γ hγ
      rw [hφw, Int.cast_zero, sub_zero, Finset.sum_eq_single i
        (fun j _ hj => by rw [hγj j hj, mul_zero]) (fun h => absurd (Finset.mem_univ i) h),
        hγi] at h
      have := hpos y fun h' => h'.elim (γ.target ▸ hγ 1) hy
      rw [← h]
      exact_mod_cast this
    have h1 := key 1 (Or.inl rfl)
    have h2 := key (-1) (Or.inr rfl)
    have : (N i : ℝ) = 0 := by linarith
    exact_mod_cast this
  have hj := hjoin x fun h => hx (Or.inl h)
  have h := hN hw (fun h => hx (Or.inr h)) hj.somePath hj.somePath_mem
  rw [hφw] at h
  simp [hN0] at h
  exact_mod_cast h

end FloerAnalysis.Isotopy

end
