/-
Periodic domains and split functions are the values of periodic lifts.
-/
import Canon.Lemmas.FloerAnalysis.ISO.LocalLift
import Mathlib.Topology.ExtendFrom

/-!
# Periodic domains and periodic lifts

For two families of cuts, each of which is dense in itself off the other, the functions that
split along the two families and vanish at the base points are exactly the values of the periodic
lifts: the local lifts of a split function fit together because the coefficient of a cut is
locally constant along it.  For families that cross in crossing charts these are the periodic
domains.  Hence the diagram is admissible exactly when a set with a point in every region is a
witness, and a witness kills the multi-periodic domains in bands around one of the families.

## Main results

* `FloerAnalysis.Isotopy.exists_periodicLift_of_isSplit`
* `FloerAnalysis.Isotopy.IsWitness.split_eq_zero`: a witness for split functions.
* `FloerAnalysis.Isotopy.IsPeriodicLift.exists_isPeriodicDomain`
* `FloerAnalysis.Isotopy.IsWitness.periodicDomain_eq_zero`: a witness proves admissibility.
* `FloerAnalysis.Isotopy.isWitness_of_periodicDomain_eq_zero`: an admissible diagram has a
  witness.
-/

open Set Filter Topology Metric Manifold3

namespace FloerAnalysis.Isotopy

variable {X : Type*} [TopologicalSpace X] {ι κ : Type*} [Fintype ι] [Fintype κ]
  {F : CutFamily X ι} {G : CutFamily X κ}

/-- A periodic domain is constant on preconnected sets off the two sets of curves. -/
theorem eq_of_isPeriodicDomain {A B b : Set X} {φ : X → ℤ}
    (hφ : IsPeriodicDomain univ A B b φ) {T : Set X} (hT : IsPreconnected T)
    (hTD : T ⊆ (A ∪ B)ᶜ) {x y : X} (hx : x ∈ T) (hy : y ∈ T) : φ y = φ x :=
  hφ.1 x ⟨mem_univ x, hTD hx⟩ y
    (hT.subset_connectedComponentIn (F := univ \ (A ∪ B)) hx
      (fun z hz => ⟨mem_univ z, hTD hz⟩) hy)

omit [Fintype κ] in
/-- Cuts that cross in crossing charts are dense in themselves off the other family. -/
theorem subset_closure_sdiff_union
    (hX : ∀ p ∈ F.union ∩ G.union, ∃ c, IsCrossingChart univ F.union G.union p c) (i : ι) :
    F.curve i ⊆ closure (F.curve i \ G.union) := by
  intro p hp
  by_cases hB : p ∈ G.union
  · obtain ⟨c, hc⟩ := hX p ⟨F.mem_union.2 ⟨i, hp⟩, hB⟩
    refine mem_closure_iff_nhds.2 fun N hN => ?_
    obtain ⟨r, hr, hr1, hmap⟩ := exists_ball_subset hc (inter_mem hN (F.others_compl_mem_nhds hp))
    have hz : ((r / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    obtain ⟨hA, hB'⟩ := hc.2.2 _ (ball_subset_ball hr1 hz)
    obtain ⟨k, hk⟩ := F.mem_union.1 (hA.2 (by simp))
    refine ⟨chartPoint c ((r / 2 : ℝ) : ℂ), (hmap hz).1, ?_, fun h => ?_⟩
    · rcases eq_or_ne k i with rfl | hne
      · exact hk
      · exact absurd (mem_iUnion₂.2 ⟨k, hne, hk⟩) (hmap hz).2
    · have := hB'.1 h
      simp at this
      exact hr.ne' this
  · exact subset_closure ⟨hp, hB⟩

/-- Two local lifts of one function near a point of a cut off the other family have the same
coefficient on it. -/
theorem coeff_eq_of_localLift {n n' : ι → ℤ} {m m' : κ → ℤ} {W : Set X} (hW : IsOpen W)
    {φ : X → ℤ} {E E' : X → ℝ} (hE : ContinuousOn E W) (hE' : ContinuousOn E' W)
    (h : ∀ x ∈ W, x ∉ F.union ∪ G.union → (φ x : ℝ) + (F.combo n x + G.combo m x) = E x)
    (h' : ∀ x ∈ W, x ∉ F.union ∪ G.union → (φ x : ℝ) + (F.combo n' x + G.combo m' x) = E' x)
    {i : ι} {q : X} (hq : q ∈ F.curve i) (hqW : q ∈ W) (hqG : q ∉ G.union) : n i = n' i := by
  have hc : ContinuousAt (fun x => E x - E' x - G.combo (m - m') x) q :=
    ((hE.continuousAt (hW.mem_nhds hqW)).sub (hE'.continuousAt (hW.mem_nhds hqW))).sub
      (G.continuousAt_combo_of_notMem _ hqG)
  have := F.eq_zero_of_tendsto_combo (n - n') hq G.isClosed_union hqG
    ((hc.tendsto.mono_left nhdsWithin_le_nhds).congr' (by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hW.mem_nhds hqW)] with x hx hxW
      have e := h x hxW hx
      have e' := h' x hxW hx
      rw [F.combo_sub, G.combo_sub]
      linarith))
  exact sub_eq_zero.1 this

/-- The coefficient of the local lifts is constant along a cut of the first family. -/
theorem exists_coeff {φ : X → ℤ} (hF : ∀ i, F.curve i ⊆ closure (F.curve i \ G.union))
    (W : X → Set X) (n : X → ι → ℤ) (m : X → κ → ℤ) (E : X → X → ℝ)
    (hW : ∀ p, IsOpen (W p)) (hmem : ∀ p, p ∈ W p) (hE : ∀ p, ContinuousOn (E p) (W p))
    (h : ∀ p, ∀ x ∈ W p, x ∉ F.union ∪ G.union →
      (φ x : ℝ) + (F.combo (n p) x + G.combo (m p) x) = E p x) (i : ι) :
    ∃ N : ℤ, ∀ p ∈ F.curve i, n p i = N := by
  obtain ⟨p₀, hp₀⟩ := (F.isConnected i).nonempty
  refine ⟨n p₀ i, fun p hp => (F.isConnected i).isPreconnected.constant (f := fun q => n q i)
    (fun q hq => ?_) hp hp₀⟩
  refine (continuousWithinAt_const (b := n q i)).congr_of_eventuallyEq ?_ rfl
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((hW q).mem_nhds (hmem q))] with y hy hyW
  obtain ⟨z, ⟨hzy, hzq⟩, hzi, hzG⟩ :=
    mem_closure_iff.1 (hF i hy) _ ((hW y).inter (hW q)) ⟨hmem y, hyW⟩
  exact coeff_eq_of_localLift ((hW y).inter (hW q)) ((hE y).mono inter_subset_left)
    ((hE q).mono inter_subset_right) (fun x hx => h y x hx.1) (fun x hx => h q x hx.2) hzi
    ⟨hzy, hzq⟩ hzG

omit [Fintype ι] [Fintype κ] in
/-- The crossing charts of two families, read with the families exchanged. -/
theorem exists_crossingChart_swap
    (hX : ∀ p ∈ F.union ∩ G.union, ∃ c, IsCrossingChart univ F.union G.union p c) :
    ∀ p ∈ G.union ∩ F.union, ∃ c, IsCrossingChart univ G.union F.union p c := by
  intro p hp
  obtain ⟨c, hc⟩ := hX p ⟨hp.2, hp.1⟩
  let e : ℂ ≃ₜ ℂ := Homeomorph.mulRight₀ Complex.I Complex.I_ne_zero
  refine ⟨c.transHomeomorph e, ?_, ?_, fun z hz => ?_⟩
  · show e.symm ⁻¹' c.target = ball 0 1
    rw [hc.1]
    ext z
    simp [e]
  · show ((c.symm (e.symm 0) : (univ : Set X)) : X) = p
    rw [show e.symm 0 = 0 by simp [e]]
    exact hc.2.1
  · have hz' : e.symm z ∈ ball (0 : ℂ) 1 := by
      simp [e] at hz ⊢
      exact hz
    have h := hc.2.2 (e.symm z) hz'
    have hre : (e.symm z).re = z.im := by simp [e]
    have him : (e.symm z).im = -z.re := by simp [e]
    refine ⟨h.2.trans (by rw [hre]), h.1.trans (by rw [him, neg_eq_zero])⟩

/-- **Split functions have lifts.** -/
theorem exists_periodicLift_of_isSplit {b : Set X} (hb : b ⊆ (F.union ∪ G.union)ᶜ) {φ : X → ℤ}
    (hφ : IsSplit F.union G.union φ) (hφb : ∀ y ∈ b, φ y = 0)
    (hF : ∀ i, F.curve i ⊆ closure (F.curve i \ G.union))
    (hG : ∀ j, G.curve j ⊆ closure (G.curve j \ F.union)) :
    ∃ n m L, IsPeriodicLift F G b n m L ∧
      ∀ x ∉ F.union ∪ G.union, liftValue F G n m L x = φ x := by
  choose W n m E hW hmem hE h using exists_localLift hφ
  choose N hN using exists_coeff hF W n m E hW hmem hE h
  choose M hM using exists_coeff (F := G) (G := F) hG W m n E hW hmem hE fun p x hx hx' => by
      rw [add_comm (G.combo (m p) x)]
      exact h p x hx (by rwa [union_comm])
  set D := (F.union ∪ G.union)ᶜ with hD
  set S : X → ℝ := fun x => (φ x : ℝ) + (F.combo N x + G.combo M x) with hS
  have hlim : ∀ p, ∃ y, Tendsto S (𝓝[D] p) (𝓝 y) := by
    intro p
    have hc : ContinuousAt (fun x => E p x + (F.combo (N - n p) x + G.combo (M - m p) x)) p := by
      refine ((hE p).continuousAt ((hW p).mem_nhds (hmem p))).add
        ((F.continuousAt_combo _ fun i hi => ?_).add (G.continuousAt_combo _ fun j hj => ?_))
      · simp [hN i p hi]
      · simp [hM j p hj]
    refine ⟨_, (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((hW p).mem_nhds (hmem p))]
      with x hx hxW
    simp only [hS, F.combo_sub, G.combo_sub, ← h p x hxW hx]
    ring
  have hdense : Dense D := dense_compl_unions
  let L : C(X, ℝ) := ⟨extendFrom D S, continuous_extendFrom hdense fun p => hlim p⟩
  have hLD : ∀ x ∈ D, L x = S x := by
    intro x hx
    have hDo : IsOpen D := (F.isClosed_union.union G.isClosed_union).isOpen_compl
    obtain ⟨y, hy⟩ := hlim x
    have h1 : extendFrom D S x = y := extendFrom_eq (hdense x) hy
    have h2 : ContinuousAt S x := by
      have h3 : ContinuousAt (fun z => (φ z : ℝ)) x :=
        continuous_of_discreteTopology.continuousAt.comp
          (hφ.continuousOn.continuousAt (hDo.mem_nhds hx))
      exact h3.add ((F.continuousAt_combo_of_notMem N fun h' => hx (Or.inl h')).add
        (G.continuousAt_combo_of_notMem M fun h' => hx (Or.inr h')))
    rw [nhdsWithin_eq_nhds.2 (hDo.mem_nhds hx)] at hy
    exact h1.trans (tendsto_nhds_unique hy h2.tendsto)
  have hv : ∀ x ∈ D, liftValue F G N M L x = φ x := fun x hx => by
    rw [liftValue, hLD x hx]
    simp [hS]
  refine ⟨N, M, L, ⟨fun x => ?_, fun y hy => ?_⟩, fun x hx => hv x hx⟩
  · have heq : (fun x => ((F.combo N x + G.combo M x : ℝ) : AddCircle (1 : ℝ))) =
        fun x => (L x : AddCircle (1 : ℝ)) := by
      refine Continuous.ext_on hdense ?_ ((AddCircle.continuous_mk' 1).comp L.continuous)
        fun x hx => ?_
      · simp only [AddCircle.coe_add]
        exact (F.continuous_coe_combo N).add (G.continuous_coe_combo M)
      · show _ = ((L x : ℝ) : AddCircle (1 : ℝ))
        rw [hLD x hx, hS, AddCircle.coe_add]
        have h0 : (((φ x : ℤ) : ℝ) : AddCircle (1 : ℝ)) = 0 :=
          (AddCircle.coe_eq_zero_iff 1).2 ⟨φ x, by simp⟩
        simp [h0]
    exact congrFun heq x
  · rw [hv y (hb hy), hφb y hy, Int.cast_zero]

/-- **A witness kills split functions** that vanish at the base points. -/
theorem IsWitness.split_eq_zero [PreconnectedSpace X] {b Q : Set X}
    (hw : IsWitness F G b Q) (hb : b ⊆ (F.union ∪ G.union)ᶜ) (hb0 : b.Nonempty)
    (hQ : Q ⊆ (F.union ∪ G.union)ᶜ) (hF : ∀ i, F.curve i ⊆ closure (F.curve i \ G.union))
    (hG : ∀ j, G.curve j ⊆ closure (G.curve j \ F.union)) {φ : X → ℤ}
    (hφ : IsSplit F.union G.union φ) (hφb : ∀ y ∈ b, φ y = 0) (hpos : ∀ q ∈ Q, 0 ≤ φ q) {x : X}
    (hx : x ∉ F.union ∪ G.union) : φ x = 0 := by
  obtain ⟨n, m, L, hL, hv⟩ := exists_periodicLift_of_isSplit hb hφ hφb hF hG
  obtain ⟨rfl, rfl⟩ := hw n m L hL fun q hq => by
    rw [hv q (hQ hq)]
    exact_mod_cast hpos q hq
  have := hL.value_eq_zero hb0 x
  rw [hv x hx] at this
  exact_mod_cast this

/-- **Periodic domains have lifts.** -/
theorem exists_periodicLift_of_isPeriodicDomain [LocallyConnectedSpace X] {b : Set X}
    (hb : b ⊆ (F.union ∪ G.union)ᶜ) {φ : X → ℤ}
    (hφ : IsPeriodicDomain univ F.union G.union b φ)
    (hX : ∀ p ∈ F.union ∩ G.union, ∃ c, IsCrossingChart univ F.union G.union p c) :
    ∃ n m L, IsPeriodicLift F G b n m L ∧
      ∀ x ∉ F.union ∪ G.union, liftValue F G n m L x = φ x :=
  exists_periodicLift_of_isSplit hb
    (isSplit_of_isPeriodicDomain F.isClosed_union G.isClosed_union hX hφ) hφ.2.1
    (subset_closure_sdiff_union hX) (subset_closure_sdiff_union (exists_crossingChart_swap hX))

/-- **Lifts give periodic domains.** -/
theorem IsPeriodicLift.exists_isPeriodicDomain {b : Set X} {n : ι → ℤ} {m : κ → ℤ}
    {L : C(X, ℝ)} (hL : IsPeriodicLift F G b n m L) :
    ∃ φ : X → ℤ, IsPeriodicDomain univ F.union G.union b φ ∧
      ∀ x, liftValue F G n m L x = φ x := by
  obtain ⟨φ, hφ, hv⟩ := hL.exists_isSplit
  refine ⟨φ, isPeriodicDomain_of_isSplit hφ fun y hy => ?_, hv⟩
  have := hL.2 y hy
  rw [hv] at this
  exact_mod_cast this

/-- **A witness proves admissibility.** -/
theorem IsWitness.periodicDomain_eq_zero [LocallyConnectedSpace X] [PreconnectedSpace X]
    {b Q : Set X} (hw : IsWitness F G b Q) (hb : b ⊆ (F.union ∪ G.union)ᶜ) (hb0 : b.Nonempty)
    (hQ : Q ⊆ (F.union ∪ G.union)ᶜ)
    (hX : ∀ p ∈ F.union ∩ G.union, ∃ c, IsCrossingChart univ F.union G.union p c) {φ : X → ℤ}
    (hφ : IsPeriodicDomain univ F.union G.union b φ) (hpos : ∀ q ∈ Q, 0 ≤ φ q) {x : X}
    (hx : x ∉ F.union ∪ G.union) : φ x = 0 :=
  hw.split_eq_zero hb hb0 hQ (subset_closure_sdiff_union hX)
    (subset_closure_sdiff_union (exists_crossingChart_swap hX))
    (isSplit_of_isPeriodicDomain F.isClosed_union G.isClosed_union hX hφ) hφ.2.1 hpos hx

/-- **An admissible diagram has a witness**: any set with a point in every region. -/
theorem isWitness_of_periodicDomain_eq_zero [LocallyConnectedSpace X] {b Q : Set X}
    (hX : ∀ p ∈ F.union ∩ G.union, ∃ c, IsCrossingChart univ F.union G.union p c)
    (hQ : ∀ x ∉ F.union ∪ G.union,
      ∃ q ∈ Q, q ∈ connectedComponentIn (univ \ (F.union ∪ G.union)) x)
    (hadm : ∀ φ : X → ℤ, IsPeriodicDomain univ F.union G.union b φ →
      (∀ x ∉ F.union ∪ G.union, 0 ≤ φ x) → ∀ x ∉ F.union ∪ G.union, φ x = 0) :
    IsWitness F G b Q := by
  intro n m L hL hpos
  obtain ⟨φ, hφ, hv⟩ := hL.exists_isPeriodicDomain
  have hzero := hadm φ hφ fun x hx => by
    obtain ⟨q, hqQ, hq⟩ := hQ x hx
    rw [← hφ.1 x ⟨mem_univ x, hx⟩ q hq]
    have := hpos q hqQ
    rw [hv] at this
    exact_mod_cast this
  have hLeq : ∀ x ∉ F.union ∪ G.union, F.combo n x + G.combo m x = L x := fun x hx => by
    have h1 := hv x
    rw [hzero x hx, liftValue] at h1
    push_cast at h1
    linarith
  refine ⟨funext fun i => ?_, funext fun j => ?_⟩
  · obtain ⟨p, hp⟩ := (F.isConnected i).nonempty
    obtain ⟨q, -, hq, hqG⟩ :=
      mem_closure_iff.1 (subset_closure_sdiff_union hX i hp) univ isOpen_univ (mem_univ p)
    have hc : ContinuousAt (fun x => L x - G.combo m x) q :=
      L.continuous.continuousAt.sub (G.continuousAt_combo_of_notMem m hqG)
    refine F.eq_zero_of_tendsto_combo n hq G.isClosed_union hqG
      ((hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with x hx
    linarith [hLeq x hx]
  · obtain ⟨p, hp⟩ := (G.isConnected j).nonempty
    obtain ⟨q, -, hq, hqF⟩ := mem_closure_iff.1
      (subset_closure_sdiff_union (exists_crossingChart_swap hX) j hp) univ isOpen_univ (mem_univ p)
    have hc : ContinuousAt (fun x => L x - F.combo n x) q :=
      L.continuous.continuousAt.sub (F.continuousAt_combo_of_notMem n hqF)
    refine G.eq_zero_of_tendsto_combo m hq F.isClosed_union hqF
      ((hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with x hx
    linarith [hLeq x fun h => hx h.symm]

end FloerAnalysis.Isotopy
