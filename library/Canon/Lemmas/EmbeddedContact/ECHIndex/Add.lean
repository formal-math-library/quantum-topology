/-
The index of embedded contact homology is additive.
-/
import Canon.Lemmas.EmbeddedContact.FrameChoice
import Canon.Lemmas.EmbeddedContact.Intersection.Disjoint

/-!
# Additivity of the ECH index

Two currents without common orbits and without common points have one trivialisation for both.  In
it the relative first Chern numbers, the relative intersection numbers and the sums of the
Conley–Zehnder indices add up, and different currents do not meet.

## Main results

* `EmbeddedContact.HasECHIndex.add`: the index of the sum is the sum of the indices.
-/

universe u

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {ψ ψ' : (x : M) → TangentSpace (𝓡 3) x} {p m p' m' : Set M →₀ ℕ} {𝒞 𝒞' : Set (ℝ × M) →₀ ℕ}
  {I I' : ℤ}

/-- The ends of the components of a current lie at the orbits that it joins. -/
theorem Parametrises.mem_support [T2Space M] {u : ↥𝒞.support → Parametrisation M}
    (hu : Parametrises α J p m 𝒞 u) {i : ↥𝒞.support} {z : (u i).Domain}
    (hz : z ∈ (u i).punctures) {σ : ℤˣ} {C : Set M} {k : ℕ} (h : (u i).IsEnd α z σ C k) :
    C ∈ p.support ∨ C ∈ m.support := by
  obtain ⟨P, N, hPN, hp, hm⟩ := hu.exists_ends
  obtain ⟨σ', C', k', he, hP, hN⟩ := hPN i
  obtain ⟨rfl, rfl, rfl⟩ := h.unique (he z hz)
  have h1 : 0 < 𝒞 (i : Set (ℝ × M)) := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 i.2)
  have h2 : ∀ (s : ℤˣ) (Q : Set M →₀ ℕ) (F : ↥𝒞.support → (Set M →₀ ℕ)), σ' z = s →
      Q = ∑ k : ↥𝒞.support, 𝒞 (k : Set (ℝ × M)) • F k →
      F i = ∑ z ∈ (u i).punctures with σ' z = s, Finsupp.single (C' z) (k' z) →
      C' z ∈ Q.support := fun s Q F hs hQ hF => by
    rw [Finsupp.mem_support_iff, hQ, Finsupp.finsetSum_apply]
    refine (Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨i, Finset.mem_univ _, ?_⟩).ne'
    rw [Finsupp.smul_apply, smul_eq_mul, hF, Finsupp.finsetSum_apply]
    refine Nat.mul_pos h1 (Finset.sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨z, Finset.mem_filter.2 ⟨hz, hs⟩, ?_⟩)
    rw [Finsupp.single_eq_same]
    exact h.1
  rcases Int.units_eq_one_or (σ' z) with h | h
  exacts [.inl (h2 1 p P h hp hP), .inr (h2 (-1) m N h hm hN)]

/-- Different closed orbits are disjoint. -/
theorem disjoint_of_mem_reebOrbits [T2Space M] [CompactSpace M]
    (hα : Manifold3.IsContactForm o α) {C C' : Set M} (hC : C ∈ Manifold3.reebOrbits α)
    (hC' : C' ∈ Manifold3.reebOrbits α) (h : C ≠ C') : Disjoint C C' := by
  have h1 : ∀ {γ γ' : ℝ → M} {t t' : ℝ}, Manifold3.IsReebTrajectory α γ →
      Manifold3.IsReebTrajectory α γ' → γ t = γ' t' → range γ ⊆ range γ' := by
    rintro γ γ' t t' hγ hγ' ht _ ⟨r, rfl⟩
    have := Manifold3.Reeb.trajectory_add_eq hα hγ hγ' ht (r - t)
    rw [add_sub_cancel] at this
    exact ⟨_, this.symm⟩
  obtain ⟨γ, T, hγ, rfl⟩ := hC
  obtain ⟨γ', T', hγ', rfl⟩ := hC'
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨t, rfl⟩ ⟨t', ht⟩
  exact h (Subset.antisymm (h1 hγ.2.1 hγ'.2.1 ht.symm) (h1 hγ'.2.1 hγ.2.1 ht))

/-- The orbit sets that a current joins consist of closed orbits. -/
theorem Parametrises.mem_reebOrbits {u : ↥𝒞.support → Parametrisation M}
    (hu : Parametrises α J p m 𝒞 u) {C : Set M} (hC : C ∈ p.support ∪ m.support) :
    C ∈ Manifold3.reebOrbits α := by
  obtain ⟨P, N, hPN, rfl, rfl⟩ := hu.exists_ends
  have h1 : ∀ F : ↥𝒞.support → (Set M →₀ ℕ), C ∈ (∑ k : ↥𝒞.support,
      𝒞 (k : Set (ℝ × M)) • F k).support → ∃ k, F k C ≠ 0 := fun F hF => by
    by_contra! h
    rw [Finsupp.mem_support_iff, Finsupp.finsetSum_apply] at hF
    exact hF (Finset.sum_eq_zero fun k _ => by rw [Finsupp.smul_apply, h, smul_zero])
  have h2 : ∀ k, P k C ≠ 0 ∨ N k C ≠ 0 → C ∈ Manifold3.reebOrbits α := fun k hk => by
    obtain ⟨σ, C', l, he, hP, hN⟩ := hPN k
    have h3 : ∃ z ∈ (u k).punctures, C' z = C := by
      by_contra! h
      refine hk.elim (fun h4 => h4 ?_) fun h4 => h4 ?_
      · rw [hP, Finsupp.finsetSum_apply]
        exact Finset.sum_eq_zero fun z hz =>
          Finsupp.single_eq_of_ne (h z (Finset.mem_filter.1 hz).1).symm
      · rw [hN, Finsupp.finsetSum_apply]
        exact Finset.sum_eq_zero fun z hz =>
          Finsupp.single_eq_of_ne (h z (Finset.mem_filter.1 hz).1).symm
    obtain ⟨z, hz, rfl⟩ := h3
    obtain ⟨-, γ, T, -, hγ, hC', -⟩ := he z hz
    exact ⟨γ, T, hγ, hC'⟩
  rcases Finset.mem_union.1 hC with h | h
  · obtain ⟨k, hk⟩ := h1 P h
    exact h2 k (.inl hk)
  · obtain ⟨k, hk⟩ := h1 N h
    exact h2 k (.inr hk)

/-- The invariants of a current in a field stay when the field is changed away from the orbits. -/
theorem Parametrises.congr_frame [T2Space M] [CompactSpace M] (hα : Manifold3.IsContactForm o α)
    {u : ↥𝒞.support → Parametrisation M} (hu : Parametrises α J p m 𝒞 u)
    {c : ↥𝒞.support → ℤ} {q : ↥𝒞.support → ↥𝒞.support → ℤ} {n : Set M → ℕ → ℤ}
    (hc : ∀ i, HasRelativeChernNumber α ψ (u i) (c i))
    (hq : ∀ i j, HasRelativeIntersection α ψ (u i) (u j) (q i j))
    (hn : ∀ C ∈ p.support ∪ m.support, ∀ k ∈ Finset.Icc 1 (max (p C) (m C)),
      HasOrbitIndex α J ψ C k (n C k))
    (hψ' : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ' x⟩ : TangentBundle (𝓡 3) M))
    (he : ∀ C ∈ p.support ∪ m.support, ∀ᶠ x in 𝓝ˢ C, ψ' x = ψ x) :
    (∀ i, HasRelativeChernNumber α ψ' (u i) (c i)) ∧
    (∀ i j, HasRelativeIntersection α ψ' (u i) (u j) (q i j)) ∧
    ∀ C ∈ p.support ∪ m.support, ∀ k ∈ Finset.Icc 1 (max (p C) (m C)),
      HasOrbitIndex α J ψ' C k (n C k) := by
  have h1 : ∀ i, ∀ p ∈ (u i).punctures, ∀ σ C m, (u i).IsEnd α p σ C m →
      ∀ᶠ x in 𝓝ˢ C, ψ' x = ψ x := fun i p hp σ C m h =>
    he C (Finset.mem_union.2 (hu.mem_support hp h))
  have h2 : ∀ i, ∀ p ∈ (u i).punctures, ∀ σ C m, (u i).IsEnd α p σ C m →
      ∀ x ∈ C, ψ' x = ψ x := fun i p hp σ C m h => (h1 i p hp σ C m h).self_of_nhdsSet
  have h3 : ∀ i, IsFramedSurface α ψ' (u i) := fun i =>
    (hc i).1.congr_frame hψ'.continuous (h2 i)
  exact ⟨fun i => (hc i).congr_frame (h3 i) (h1 i),
    fun i j => (hq i j).congr_frame hα hψ' (h3 i) (h3 j) (h2 j),
    fun C hC k hk => (hn C hC k hk).congr_frame hα (he C hC).self_of_nhdsSet⟩

/-- The sum over the covers is additive for disjoint orbit sets. -/
theorem coverSum_add {A : Type*} {n n' l : A → ℕ → ℤ} {p p' : A →₀ ℕ}
    (h : Disjoint p.support p'.support) (hn : ∀ a ∈ p.support, l a = n a)
    (hn' : ∀ a ∈ p'.support, l a = n' a) : coverSum l (p + p') = coverSum n p + coverSum n' p' := by
  classical
  rw [coverSum, Finsupp.support_add_eq h, Finset.sum_union h]
  refine congrArg₂ _ (Finset.sum_congr rfl fun a ha => ?_) (Finset.sum_congr rfl fun a ha => ?_)
  · rw [hn a ha, Finsupp.add_apply, Finsupp.notMem_support_iff.1 (Finset.disjoint_left.1 h ha),
      add_zero]
  · rw [hn' a ha, Finsupp.add_apply, Finsupp.notMem_support_iff.1 (Finset.disjoint_right.1 h ha),
      zero_add]

/-- **The ECH index is additive** for currents without common orbits and common points. -/
theorem HasECHIndex.add [T2Space M] [CompactSpace M] (hα : Manifold3.IsContactForm o α)
    (h : HasECHIndex α J p m 𝒞 I) (h' : HasECHIndex α J p' m' 𝒞' I')
    (ho : Disjoint (p.support ∪ m.support) (p'.support ∪ m'.support))
    (hd : ∀ S ∈ 𝒞.support, ∀ S' ∈ 𝒞'.support, Disjoint S S') :
    HasECHIndex α J (p + p') (m + m') (𝒞 + 𝒞') (I + I') := by
  classical
  obtain ⟨hJ, ψ, hψ, hψα, u, hu, c, q, n, hc, hq, hn, rfl⟩ := h
  obtain ⟨-, ψ', hψ', hψα', u', hu', c', q', n', hc', hq', hn', rfl⟩ := h'
  have hdis : ∀ C ∈ p.support ∪ m.support, ∀ C' ∈ p'.support ∪ m'.support, Disjoint C C' :=
    fun C hC C' hC' => disjoint_of_mem_reebOrbits hα (hu.mem_reebOrbits hC)
      (hu'.mem_reebOrbits hC') fun e => Finset.disjoint_left.1 ho hC (e ▸ hC')
  have hclosed : ∀ {s : Finset (Set M)}, (∀ C ∈ s, C ∈ Manifold3.reebOrbits α) →
      IsClosed (⋃ C ∈ s, C) := fun hs => by
    refine (Finset.isCompact_biUnion _ fun C hC => ?_).isClosed
    obtain ⟨γ, T, hγ, rfl⟩ := hs C hC
    exact isCompact_range_of_isReebOrbit hγ
  obtain ⟨X, hX, hXα, h0, h1⟩ := exists_joined_field
    (hclosed fun C => hu.mem_reebOrbits)
    (hclosed fun C => hu'.mem_reebOrbits)
    (by simpa only [disjoint_iUnion_left, disjoint_iUnion_right] using
      fun C' hC' C hC => hdis C hC C' hC') hψ hψ' hψα hψα'
  obtain ⟨hc, hq, hn⟩ := hu.congr_frame hα hc hq hn hX fun C hC =>
    h0.filter_mono (nhdsSet_mono (subset_biUnion_of_mem (u := fun C => C) hC))
  obtain ⟨hc', hq', hn'⟩ := hu'.congr_frame hα hc' hq' hn' hX fun C hC =>
    h1.filter_mono (nhdsSet_mono (subset_biUnion_of_mem (u := fun C => C) hC))
  have hz : ∀ i j, HasRelativeIntersection α X (u i) (u' j) 0 ∧
      HasRelativeIntersection α X (u' j) (u i) 0 := fun i j => by
    have h2 : Disjoint (u i).image (u' j).image := by
      rw [hu.image_eq, hu'.image_eq]
      exact hd _ i.2 _ j.2
    have h3 : ∀ p ∈ (u i).punctures, ∀ r ∈ (u' j).punctures, ∀ σ C m σ' C' m',
        (u i).IsEnd α p σ C m → (u' j).IsEnd α r σ' C' m' → Disjoint C C' :=
      fun p hp r hr σ C m σ' C' m' h h' => hdis _ (Finset.mem_union.2 (hu.mem_support hp h)) _
        (Finset.mem_union.2 (hu'.mem_support hr h'))
    exact ⟨hasRelativeIntersection_zero hX (hc i).1 (hc' j).1 h2 h3,
      hasRelativeIntersection_zero hX (hc' j).1 (hc i).1 h2.symm
        fun p hp r hr σ C m σ' C' m' h h' => (h3 r hr p hp σ' C' m' σ C m h' h).symm⟩
  have hs : Disjoint 𝒞.support 𝒞'.support := Finset.disjoint_left.2 fun S hS hS' => by
    obtain ⟨-, -, -, -, -, -, -, z, hz, -⟩ := hu.isCurve ⟨S, hS⟩
    have h2 : (u ⟨S, hS⟩).map z ∈ S := (hu.image_eq ⟨S, hS⟩).subset ⟨z, hz, rfl⟩
    exact Set.disjoint_left.1 (hd S hS S hS') h2 h2
  let e : ↥𝒞.support ⊕ ↥𝒞'.support ≃ ↥(𝒞 + 𝒞').support := (Equiv.Finset.union _ _ hs).trans
    (Equiv.subtypeEquivRight fun S => by rw [Finsupp.support_add_eq hs])
  have hel : ∀ i, (e (Sum.inl i) : Set (ℝ × M)) = i := fun i => rfl
  have her : ∀ j, (e (Sum.inr j) : Set (ℝ × M)) = j := fun j => rfl
  have hdl : ∀ i : ↥𝒞.support, (𝒞 + 𝒞') (i : Set (ℝ × M)) = 𝒞 i := fun i => by
    rw [Finsupp.add_apply, Finsupp.notMem_support_iff.1 (Finset.disjoint_left.1 hs i.2), add_zero]
  have hdr : ∀ j : ↥𝒞'.support, (𝒞 + 𝒞') (j : Set (ℝ × M)) = 𝒞' j := fun j => by
    rw [Finsupp.add_apply, Finsupp.notMem_support_iff.1 (Finset.disjoint_right.1 hs j.2), zero_add]
  have hsum : ∀ {A : Type u} [AddCommMonoid A] (F : ↥(𝒞 + 𝒞').support → A),
      ∑ k, F k = ∑ i, F (e (Sum.inl i)) + ∑ j, F (e (Sum.inr j)) := fun F =>
    (Equiv.sum_comp e F).symm.trans (Fintype.sum_sum_type _)
  obtain ⟨P, N, hPN, hp, hm⟩ := hu.exists_ends
  obtain ⟨P', N', hPN', hp', hm'⟩ := hu'.exists_ends
  refine ⟨hJ, X, hX, hXα, fun k => Sum.elim u u' (e.symm k), ⟨?_, ?_, ?_⟩,
    fun k => Sum.elim c c' (e.symm k), fun k l =>
      Sum.elim (fun i => Sum.elim (q i) 0) (fun j => Sum.elim 0 (q' j)) (e.symm k) (e.symm l),
    fun C => if C ∈ p.support ∪ m.support then n C else n' C, ?_, ?_, ?_, ?_⟩
  · rw [e.surjective.forall]
    rintro (i | j) <;> rw [e.symm_apply_apply]
    exacts [hu.isCurve i, hu'.isCurve j]
  · rw [e.surjective.forall]
    rintro (i | j) <;> rw [e.symm_apply_apply]
    exacts [hu.image_eq i, hu'.image_eq j]
  · refine ⟨fun k => Sum.elim P P' (e.symm k), fun k => Sum.elim N N' (e.symm k), ?_, ?_, ?_⟩
    · rw [e.surjective.forall]
      rintro (i | j) <;> beta_reduce <;> rw [e.symm_apply_apply]
      exacts [hPN i, hPN' j]
    · rw [hsum]
      simp only [e.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, hel, her, hdl, hdr]
      rw [← hp, ← hp']
    · rw [hsum]
      simp only [e.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, hel, her, hdl, hdr]
      rw [← hm, ← hm']
  · rw [e.surjective.forall]
    rintro (i | j) <;> beta_reduce <;> rw [e.symm_apply_apply]
    exacts [hc i, hc' j]
  · rw [e.surjective.forall]
    rintro (i | j) <;> rw [e.surjective.forall] <;> rintro (k | l) <;> beta_reduce <;>
      rw [e.symm_apply_apply, e.symm_apply_apply]
    exacts [hq i k, (hz i l).1, (hz k j).2, hq' j l]
  · intro C hC k hk
    beta_reduce
    have h2 : ∀ {s t : Set M →₀ ℕ}, C ∉ s.support ∪ t.support → s C = 0 ∧ t C = 0 := fun h => by
      simpa using h
    split_ifs with h
    · obtain ⟨h3, h4⟩ := h2 (Finset.disjoint_left.1 ho h)
      rw [Finsupp.add_apply, Finsupp.add_apply, h3, h4, add_zero, add_zero] at hk
      exact hn C h k hk
    · obtain ⟨h3, h4⟩ := h2 h
      rw [Finsupp.add_apply, Finsupp.add_apply, h3, h4, zero_add, zero_add] at hk
      refine hn' C (by_contra fun h => ?_) k hk
      obtain ⟨h5, h6⟩ := h2 h
      rw [h5, h6] at hk
      simp at hk
  · have h2 := Finset.disjoint_union_left.1 ho
    have h3 := Finset.disjoint_union_right.1 h2.1
    have h4 := Finset.disjoint_union_right.1 h2.2
    have h5 : ∀ s ⊆ p'.support ∪ m'.support, ∀ C ∈ s,
        (if C ∈ p.support ∪ m.support then n C else n' C) = n' C := fun s hs C hC =>
      if_neg (Finset.disjoint_right.1 ho (hs hC))
    rw [indexValue, indexValue, indexValue, coverSum_add (n := n) (n' := n') h3.1
      (fun C hC => if_pos (Finset.mem_union_left _ hC)) (h5 _ Finset.subset_union_left),
      coverSum_add (n := n) (n' := n') h4.2 (fun C hC => if_pos (Finset.mem_union_right _ hC))
      (h5 _ Finset.subset_union_right)]
    simp only [(Equiv.sum_comp e _).symm, Fintype.sum_sum_type, e.symm_apply_apply, Sum.elim_inl,
      Sum.elim_inr, hel, her, hdl, hdr, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero,
      zero_add]
    ring

end EmbeddedContact
