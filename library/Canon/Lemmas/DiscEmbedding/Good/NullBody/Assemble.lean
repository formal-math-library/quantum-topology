/-
One sectioned neighbourhood for the null homotopies of several bodies.
-/
import Canon.Lemmas.DiscEmbedding.Good.NullBody.Avoid
import Canon.Lemmas.DiscEmbedding.Good.SectionedNbhd

/-!
# Assembling sectioned regions

Let a compact set `G₀` have a section of a quotient covering and let finitely many nodes each
have curves in it, a part of it and compact pieces outside.  Suppose that whatever closed set the
pieces, curves and part of one node miss can be avoided by a compact set upstairs on which the
covering is injective, which agrees with the section over `G₀`, meets it in the curves of that
node alone and carries the wanted null homotopies.  Taking the nodes one after another, each
avoiding what was built before and the nodes still to come, gives one open set round `G₀` with a
section holding the null homotopies of all nodes.

## Main results

* `DiscEmbedding.exists_sectioned_region`.
-/

open Set
open scoped Pointwise

namespace DiscEmbedding

variable {G E M : Type*} [Group G] [TopologicalSpace E] [TopologicalSpace M] [MulAction G E]
  [T2Space M] {p : E → M}

/-- **Null homotopies of several nodes in one sectioned open set.** -/
theorem exists_sectioned_region (hp : IsQuotientCoveringMap p G) [Nonempty E] {W : Set M}
    (hW : IsOpen W) {G₀ : Set M} (hG₀ : IsCompact G₀) (hGW : G₀ ⊆ W) {s : M → E}
    (hs : ContinuousOn s G₀) (hps : ∀ a ∈ G₀, p (s a) = a) {X : Set M} (hX : IsClosed X)
    {ν : Type*} [Finite ν] (S P : ν → Set M) (hS : ∀ j, IsCompact (S j))
    (hP : ∀ j, IsCompact (P j)) (hdisj : Pairwise fun i j => Disjoint (S i ∪ P i) (S j ∪ P j))
    (hXP : ∀ j, Disjoint X (S j ∪ P j)) (R : ν → Set M) (hRG : ∀ j, R j ⊆ G₀)
    (hXR : ∀ j, Disjoint X (R j)) (hR : Pairwise fun i j => Disjoint (R i) (S j ∪ P j))
    (Null : ν → Set M → Prop)
    (hmono : ∀ j T T', T ⊆ T' → Null j T → Null j T')
    (step : ∀ j (Z : Set M), IsClosed Z → Disjoint Z (S j ∪ P j) → Disjoint Z (R j) → ∃ K : Set E, IsCompact K ∧
      InjOn p K ∧ p '' K ⊆ W ∧ Disjoint (p '' K) Z ∧
      (∀ e ∈ K, p e ∈ G₀ → p e ∈ S j ∧ e = s (p e)) ∧ Null j (p '' K)) :
    ∃ (U : Set M) (s' : M → E), IsOpen U ∧ G₀ ⊆ U ∧ U ⊆ W ∧ ContinuousOn s' U ∧
      (∀ a ∈ U, p (s' a) = a) ∧ EqOn s' s G₀ ∧
      ∃ D : Set M, IsCompact D ∧ D ⊆ U \ X ∧ ∀ j, Null j D := by
  classical
  cases nonempty_fintype ν
  suffices h : ∀ t : Finset ν, ∃ (C : Set E) (D : Set M), IsCompact C ∧ IsClosed D ∧ InjOn p C ∧
      s '' G₀ ⊆ C ∧ p '' C = G₀ ∪ D ∧ D ⊆ W ∧ Disjoint D X ∧
      (∀ e ∈ C, p e ∈ G₀ → e = s (p e)) ∧
      (∀ j ∉ t, Disjoint D (S j ∪ P j) ∧ Disjoint D (R j)) ∧
      ∀ j ∈ t, Null j D by
    obtain ⟨C, D, hC, hD, hinj, hsC, hpC, hDW, hDX, heq, -, hnull⟩ := h Finset.univ
    obtain ⟨U, s', hU, hCU, hUW, hs'c, hps', hs'⟩ := exists_section_of_disjoint_translates hp hC
      (fun x hx => disjoint_smul_of_injOn hp hinj hx) hW (hpC ▸ union_subset hGW hDW)
    refine ⟨U, s', hU, fun a ha => hCU (hpC ▸ Or.inl ha), hUW, hs'c, hps', fun a ha => ?_,
      D, (hC.image hp.isCoveringMap.continuous).of_isClosed_subset hD (hpC ▸ subset_union_right),
      fun a ha => ⟨hCU (hpC ▸ Or.inr ha), disjoint_left.1 hDX ha⟩,
      fun j => hnull j (Finset.mem_univ j)⟩
    have h1 := hs' (s a) (hsC ⟨a, ha, rfl⟩)
    rwa [hps a ha] at h1
  intro t
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨s '' G₀, ∅, hG₀.image_of_continuousOn hs, isClosed_empty, ?_, subset_rfl, ?_,
      empty_subset W, empty_disjoint X, ?_, fun j _ => ⟨empty_disjoint _, empty_disjoint _⟩, by simp⟩
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ he
      rw [hps a ha, hps b hb] at he
      rw [he]
    · rw [union_empty, image_image]
      exact (image_congr hps).trans (image_id' G₀)
    · rintro _ ⟨a, ha, rfl⟩ -
      rw [hps a ha]
  | @insert j t hj ih =>
    obtain ⟨C, D, hC, hD, hinj, hsC, hpC, hDW, hDX, heq, hfree, hnull⟩ := ih
    set Z := X ∪ D ∪ ⋃ i ∈ {i | i ∉ insert j t}, S i ∪ P i
    have hZ : IsClosed Z := (hX.union hD).union
      ((Set.toFinite _).isClosed_biUnion fun i _ => ((hS i).union (hP i)).isClosed)
    have hZj : Disjoint Z (S j ∪ P j) := by
      refine disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨hXP j, (hfree j hj).1⟩,
        disjoint_iUnion₂_left.2 fun i hi => hdisj fun h => ?_⟩
      exact hi (h ▸ Finset.mem_insert_self j t)
    have hZR : Disjoint Z (R j) := by
      refine disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨hXR j, (hfree j hj).2⟩,
        disjoint_iUnion₂_left.2 fun i hi => (hR fun h => ?_).symm⟩
      exact hi (h ▸ Finset.mem_insert_self j t)
    obtain ⟨K, hK, hKinj, hKW, hKZ, hKG, hKnull⟩ := step j Z hZ hZj hZR
    have hKD : Disjoint (p '' K) D :=
      hKZ.mono_right (subset_union_right.trans subset_union_left)
    refine ⟨C ∪ K, D ∪ p '' K, hC.union hK,
      hD.union (hK.image hp.isCoveringMap.continuous).isClosed, ?_,
      hsC.trans subset_union_left, by rw [image_union, hpC, union_assoc], union_subset hDW hKW,
      disjoint_union_left.2 ⟨hDX, hKZ.mono_right (subset_union_left.trans subset_union_left)⟩,
      ?_, fun i hi => ⟨disjoint_union_left.2 ⟨(hfree i fun h => hi (Finset.mem_insert_of_mem h)).1,
        hKZ.mono_right fun a ha => Or.inr (mem_biUnion (show i ∈ {i | i ∉ insert j t} from hi) ha)⟩,
        disjoint_union_left.2 ⟨(hfree i fun h => hi (Finset.mem_insert_of_mem h)).2, ?_⟩⟩,
      fun i hi => ?_⟩
    · have key : ∀ a ∈ C, ∀ b ∈ K, p a = p b → a = b := fun a ha b hb he => by
        rcases hpC ▸ mem_image_of_mem p ha with hG | hD'
        · rw [heq a ha hG, (hKG b hb (he ▸ hG)).2, he]
        · exact absurd (he ▸ hD') (disjoint_left.1 hKD (mem_image_of_mem p hb))
      rintro a (ha | ha) b (hb | hb) he
      exacts [hinj ha hb he, key a ha b hb he, (key b hb a ha he.symm).symm, hKinj ha hb he]
    · rintro e (he | he) heG
      exacts [heq e he heG, (hKG e he heG).2]
    · refine disjoint_left.2 fun a ⟨e, he, hea⟩ haR => ?_
      have hS' := (hKG e he (hea ▸ hRG i haR)).1
      exact disjoint_left.1 (@hR i j fun h => hi (h ▸ Finset.mem_insert_self j t)) haR
        (Or.inl (hea ▸ hS'))
    · rcases Finset.mem_insert.1 hi with rfl | hi
      exacts [hmono i _ _ subset_union_right hKnull,
        hmono i _ _ subset_union_left (hnull i hi)]

end DiscEmbedding
