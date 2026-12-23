/-
Arcs between two parts of a compact set.
-/
import Canon.Lemmas.Jordan.Access

/-!
# Arcs between two parts of a compact set

An arc between two disjoint compact sets of the plane which otherwise runs in a component of the
complement does not cut this component.  There is always a component that touches both sets.

## Main results

* `Jordan.mem_connectedComponentIn_union_bridge`: the bridge between two sets cuts no component.
* `Jordan.exists_connectedComponentIn_touching`: a component that touches both sets.
* `Jordan.exists_mem_closure_diff`: a component that touches a connected part of a compact set
  touches it off the arcs in it.
-/

open Set Metric Filter Topology

namespace Jordan

/-- An arc that joins two disjoint compact sets, and meets each of them in an end only, separates no
points. -/
theorem mem_connectedComponentIn_union_bridge {K₀ K₁ L : Set ℂ} {p q a b : ℂ} (h₀ : IsCompact K₀)
    (h₁ : IsCompact K₁) (hd : Disjoint K₀ K₁) (hL : IsArc L p q) (hp : K₀ ∩ L = {p})
    (hq : K₁ ∩ L = {q}) (ha : a ∉ L) (hb : b ∉ L) (h : b ∈ connectedComponentIn (K₀ ∪ K₁)ᶜ a) :
    b ∈ connectedComponentIn (K₀ ∪ K₁ ∪ L)ᶜ a := by
  have hLc : b ∈ connectedComponentIn Lᶜ a :=
    hL.isPreconnected_compl.subset_connectedComponentIn ha Subset.rfl hb
  have h1 := mem_connectedComponentIn_union h₀ hL.isCompact
    (by rw [hp]; exact isPreconnected_singleton)
    (connectedComponentIn_mono a (compl_subset_compl.2 subset_union_left) h) hLc
  have h2 := mem_connectedComponentIn_union (h₀.union hL.isCompact) h₁
    (by
      rw [union_inter_distrib_right, hd.inter_eq, empty_union, inter_comm, hq]
      exact isPreconnected_singleton) h1
    (connectedComponentIn_mono a (compl_subset_compl.2 subset_union_right) h)
  rwa [union_right_comm]

/-- A set `T` in the closure of an open set `U` joins no components of `U`, provided `U` is locally
connected at the points of `T`. -/
theorem mem_connectedComponentIn_of_forall_exists {X : Type*} [TopologicalSpace X] {U T : Set X}
    (hT : T ⊆ closure U)
    (h : ∀ p ∈ T, ∃ W, IsPreconnected W ∧ W ⊆ U ∧ W ∈ 𝓝[U] p) {z w : X} (hz : z ∈ U)
    (hw : w ∈ U) (hwT : w ∈ connectedComponentIn T z) : w ∈ connectedComponentIn U z := by
  set C := connectedComponentIn U z
  have hzT : z ∈ T := connectedComponentIn_nonempty_iff.1 ⟨w, hwT⟩
  have hzC : z ∈ C := mem_connectedComponentIn hz
  set O₁ := ⋃₀ {N : Set X | IsOpen N ∧ N ∩ U ⊆ C}
  set O₂ := ⋃₀ {N : Set X | IsOpen N ∧ N ∩ U ⊆ Cᶜ}
  have hO₁ : IsOpen O₁ := isOpen_sUnion fun N hN => hN.1
  have hO₂ : IsOpen O₂ := isOpen_sUnion fun N hN => hN.1
  have hcov : T ⊆ O₁ ∪ O₂ := by
    intro p hp
    obtain ⟨W, hW, hWU, hWp⟩ := h p hp
    obtain ⟨N, hN, hpN, hNW⟩ := mem_nhdsWithin.1 hWp
    by_cases hWC : (W ∩ C).Nonempty
    · obtain ⟨y, hyW, hyC⟩ := hWC
      refine Or.inl ⟨N, ⟨hN, hNW.trans ?_⟩, hpN⟩
      rw [show C = connectedComponentIn U y from connectedComponentIn_eq hyC]
      exact hW.subset_connectedComponentIn hyW hWU
    · exact Or.inr ⟨N, ⟨hN, hNW.trans fun y hy hyC => hWC ⟨y, hy, hyC⟩⟩, hpN⟩
  have hdis : T ∩ (O₁ ∩ O₂) = ∅ := by
    refine eq_empty_of_forall_notMem fun p hp => ?_
    obtain ⟨hpT, ⟨N₁, ⟨hN₁, h₁⟩, hp₁⟩, N₂, ⟨hN₂, h₂⟩, hp₂⟩ := hp
    obtain ⟨y, hy, hyU⟩ := mem_closure_iff.1 (hT hpT) _ (hN₁.inter hN₂) ⟨hp₁, hp₂⟩
    exact h₂ ⟨hy.2, hyU⟩ (h₁ ⟨hy.1, hyU⟩)
  have hsub : connectedComponentIn T z ⊆ O₁ := by
    have hTz := connectedComponentIn_subset T z
    rcases isPreconnected_iff_subset_of_disjoint.1 (isPreconnected_connectedComponentIn (F := T)
      (x := z)) O₁ O₂ hO₁ hO₂ (hTz.trans hcov)
      (subset_empty_iff.1 ((inter_subset_inter_left _ hTz).trans hdis.subset)) with h' | h'
    · exact h'
    · obtain ⟨N, ⟨hN, hNC⟩, hzN⟩ := h' (mem_connectedComponentIn hzT)
      exact absurd hzC (hNC ⟨hzN, hz⟩)
  obtain ⟨N, ⟨hN, hNC⟩, hwN⟩ := hsub hwT
  exact hNC ⟨hwN, hw⟩

/-- Some component of the complement of two disjoint compact sets touches both. -/
theorem exists_connectedComponentIn_touching {K₀ K₁ : Set ℂ} (h₀ : IsCompact K₀)
    (h₁ : IsCompact K₁) (hd : Disjoint K₀ K₁) (hn₀ : K₀.Nonempty) (hn₁ : K₁.Nonempty) :
    ∃ c ∉ K₀ ∪ K₁, (closure (connectedComponentIn (K₀ ∪ K₁)ᶜ c) ∩ K₀).Nonempty ∧
      (closure (connectedComponentIn (K₀ ∪ K₁)ᶜ c) ∩ K₁).Nonempty := by
  obtain ⟨p, hp⟩ := hn₀
  obtain ⟨q, hq⟩ := hn₁
  set γ : ℝ → ℂ := fun r => AffineMap.lineMap p q r
  have hγ : Continuous γ := AffineMap.lineMap_continuous
  have h0 : γ 0 = p := AffineMap.lineMap_apply_zero p q
  have h1 : γ 1 = q := AffineMap.lineMap_apply_one p q
  obtain ⟨s, ⟨hs, hsK⟩, hsm⟩ := (isCompact_Icc.inter_right (h₀.isClosed.preimage hγ) :
    IsCompact (Icc (0 : ℝ) 1 ∩ γ ⁻¹' K₀)).exists_isGreatest
    ⟨0, left_mem_Icc.2 zero_le_one, by rwa [mem_preimage, h0]⟩
  obtain ⟨t, ⟨ht, htK⟩, htm⟩ := (isCompact_Icc.inter_right (h₁.isClosed.preimage hγ) :
    IsCompact (Icc s 1 ∩ γ ⁻¹' K₁)).exists_isLeast
    ⟨1, right_mem_Icc.2 hs.2, by rwa [mem_preimage, h1]⟩
  have hst : s < t := lt_of_le_of_ne ht.1 fun e => disjoint_left.1 hd hsK (e ▸ htK)
  have hsub : γ '' Ioo s t ⊆ (K₀ ∪ K₁)ᶜ := by
    rintro _ ⟨r, hr, rfl⟩ (h | h)
    · exact (hsm ⟨⟨hs.1.trans hr.1.le, hr.2.le.trans ht.2⟩, h⟩).not_gt hr.1
    · exact (htm ⟨⟨hr.1.le, hr.2.le.trans ht.2⟩, h⟩).not_gt hr.2
  obtain ⟨r, hr⟩ := nonempty_Ioo.2 hst
  have hC : γ '' Ioo s t ⊆ connectedComponentIn (K₀ ∪ K₁)ᶜ (γ r) :=
    (isPreconnected_Ioo.image γ hγ.continuousOn).subset_connectedComponentIn ⟨r, hr, rfl⟩ hsub
  have hcl : ∀ u ∈ Icc s t, γ u ∈ closure (connectedComponentIn (K₀ ∪ K₁)ᶜ (γ r)) := fun u hu =>
    closure_mono hC (image_closure_subset_closure_image hγ
      ⟨u, by rwa [closure_Ioo hst.ne], rfl⟩)
  exact ⟨γ r, hsub ⟨r, hr, rfl⟩, ⟨γ s, hcl s (left_mem_Icc.2 hst.le), hsK⟩,
    ⟨γ t, hcl t (right_mem_Icc.2 hst.le), htK⟩⟩

/-- A point of a finite union of compact connected sets has a compact connected neighbourhood in it
which contains every one of the sets that it meets. -/
theorem exists_isPreconnected_isCompact {ι : Type*} [Finite ι] {X : ι → Set ℂ}
    (hX : ∀ i, IsCompact (X i)) (hXc : ∀ i, IsPreconnected (X i)) {p : ℂ} (hp : p ∈ ⋃ i, X i) :
    ∃ P Q, IsCompact P ∧ IsPreconnected P ∧ IsCompact Q ∧ Disjoint P Q ∧ P ∪ Q = ⋃ i, X i ∧ p ∈ P ∧
      ∀ i, (X i ∩ P).Nonempty → X i ⊆ P := by
  set P := connectedComponentIn (⋃ i, X i) p
  have hPX : P ⊆ ⋃ i, X i := connectedComponentIn_subset _ _
  have hsub : ∀ i, (X i ∩ P).Nonempty → X i ⊆ P := fun i ⟨z, hz, hzP⟩ => by
    rw [show P = connectedComponentIn (⋃ i, X i) z from connectedComponentIn_eq hzP]
    exact (hXc i).subset_connectedComponentIn hz (subset_iUnion X i)
  have hP : P = ⋃ i ∈ {i | (X i ∩ P).Nonempty}, X i := by
    refine Subset.antisymm (fun z hz => ?_) (iUnion₂_subset hsub)
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hPX hz)
    exact mem_iUnion₂.2 ⟨i, ⟨z, hi, hz⟩, hi⟩
  refine ⟨P, ⋃ i ∈ {i | ¬(X i ∩ P).Nonempty}, X i, ?_, isPreconnected_connectedComponentIn,
    (toFinite _).isCompact_biUnion fun i _ => hX i, ?_, ?_, mem_connectedComponentIn hp, hsub⟩
  · rw [hP]
    exact (toFinite _).isCompact_biUnion fun i _ => hX i
  · refine disjoint_left.2 fun z hz hz' => ?_
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 hz'
    exact hi ⟨z, hzi, hz⟩
  · refine Subset.antisymm (union_subset hPX (iUnion₂_subset fun i _ => subset_iUnion X i))
      fun z hz => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    by_cases hiP : (X i ∩ P).Nonempty
    exacts [Or.inl (hsub i hiP hi), Or.inr (mem_iUnion₂.2 ⟨i, hiP, hi⟩)]

/-- A component of the complement of a compact set which touches a connected part `P` of it touches
`P` off any set `N` that does not separate the plane and does not contain `P`. -/
theorem exists_mem_closure_diff {P Q N : Set ℂ} (hP : IsCompact P) (hPc : IsPreconnected P)
    (hQ : IsCompact Q) (hd : Disjoint P Q) (hN : IsPreconnected Nᶜ) (hPN : (P \ N).Nonempty) {c : ℂ}
    (hc : c ∉ P ∪ Q) (hcN : c ∉ N)
    (h : (closure (connectedComponentIn (P ∪ Q)ᶜ c) ∩ P).Nonempty) :
    (closure (connectedComponentIn (P ∪ Q)ᶜ c) ∩ (P \ N)).Nonempty := by
  set C := connectedComponentIn (P ∪ Q)ᶜ c
  by_contra hne
  obtain ⟨p, hpC, hpP⟩ := h
  obtain ⟨w, hwP, hwN⟩ := hPN
  have hcC : c ∈ C := mem_connectedComponentIn hc
  have hCsub : C ⊆ (P ∪ Q)ᶜ := connectedComponentIn_subset _ _
  have hF₀ : closure C ∩ P ⊆ N := fun z hz => by_contra fun hzN => hne ⟨z, hz.1, hz.2, hzN⟩
  have h1 : w ∈ connectedComponentIn (closure C ∩ P)ᶜ c :=
    hN.subset_connectedComponentIn hcN (compl_subset_compl.2 hF₀) hwN
  have h2 : w ∈ connectedComponentIn (closure C ∩ Q)ᶜ c := by
    have hpre : IsPreconnected (insert p C ∪ P) :=
      (isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
        (insert_subset hpC subset_closure)).union p (mem_insert _ _) hpP hPc
    refine hpre.subset_connectedComponentIn (Or.inl (mem_insert_of_mem _ hcC)) ?_ (Or.inr hwP)
    rintro z ((rfl | hz) | hz) ⟨-, hzQ⟩
    · exact disjoint_left.1 hd hpP hzQ
    · exact hCsub hz (Or.inr hzQ)
    · exact disjoint_left.1 hd hz hzQ
  have h3 := mem_connectedComponentIn_union (hP.inter_left isClosed_closure)
    (hQ.inter_left isClosed_closure)
    (by
      rw [(hd.mono inter_subset_right inter_subset_right).inter_eq]
      exact isPreconnected_empty) h1 h2
  have hcl : closure C ⊆ C ∪ (P ∪ Q) :=
    closure_connectedComponentIn_compl_subset (hP.union hQ).isClosed c
  have hsub : connectedComponentIn (closure C ∩ P ∪ closure C ∩ Q)ᶜ c ⊆ C := by
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
      (isOpen_connectedComponentIn_compl (hP.union hQ).isClosed c) isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) (fun z hz => ?_)
      ⟨c, mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨w, h3⟩), hcC⟩
    have hz' := connectedComponentIn_subset _ _ hz
    by_cases hzC : z ∈ closure C
    · refine (hcl hzC).imp_right fun h => absurd ?_ hz'
      exact h.imp (fun h => ⟨hzC, h⟩) fun h => ⟨hzC, h⟩
    · exact Or.inr hzC
  exact hCsub (hsub h3) (Or.inl hwP)

end Jordan
