import Canon.Lemmas.Cluster.FiniteType.SourceVertex

/-!
# Reaching an acyclic exchange matrix

Suppose that in every matrix reached from an exchange matrix each acyclic part is dominant, and
that, whenever a part `T` is acyclic and dominant and `v` lies outside it, some mutations inside
`T` make the entries from `v` to `T` nonnegative.  Then, for every part `S` and every set `U` of
indices of `S` of which no two are joined within `S`, some mutations at indices of `S` outside
`U` make the matrix acyclic on `S`.  In particular the matrix reaches an acyclic one.
-/

namespace Cluster.FiniteType

open Matrix

variable {ι : Type*} [DecidableEq ι] {d : ι → ℤ} {B : Matrix ι ι ℤ}

/-- In every matrix reached from `B` each acyclic part is dominant. -/
def Hereditary (B : Matrix ι ι ℤ) : Prop :=
  ∀ B', Quiv.Reach B B' → ∀ S, AcyclicOn B' S → DominantOn B' S

/-- Whenever a part `T` is acyclic and dominant and `v` lies outside it, some mutations inside `T`
make the entries from `v` to `T` nonnegative. -/
def CanMakeSource (B : Matrix ι ι ℤ) : Prop :=
  ∀ B', Quiv.Reach B B' → ∀ (T : Finset ι) (v : ι), v ∉ T → AcyclicOn B' T → DominantOn B' T →
    ∃ ks : List ι, (∀ k ∈ ks, k ∈ T) ∧ ∀ j ∈ T, 0 ≤ Quiv.mutateList B' ks v j

/-- A condition on all reachable matrices passes along reachability. -/
theorem Hereditary.of_reach {B' : Matrix ι ι ℤ} (h : Hereditary B) (hB : Quiv.Reach B B') :
    Hereditary B' :=
  fun B'' h'' => h B'' (hB.trans h'')

/-- The possibility of making a source passes along reachability. -/
theorem CanMakeSource.of_reach {B' : Matrix ι ι ℤ} (h : CanMakeSource B)
    (hB : Quiv.Reach B B') : CanMakeSource B' :=
  fun B'' h'' => h B'' (hB.trans h'')

/-- A part without entries to the rest of `S` keeps the entries of that rest and stays without
entries to it, under mutations at its indices. -/
theorem mutateList_separated {S K : Finset ι} (ks : List ι) (hks : ∀ k ∈ ks, k ∈ K)
    (hsep : ∀ i ∈ K, ∀ j ∈ S, j ∉ K → B i j = 0 ∧ B j i = 0) :
    (∀ i ∈ S, i ∉ K → ∀ j ∈ S, Quiv.mutateList B ks i j = B i j) ∧
      (∀ i ∈ S, ∀ j ∈ S, j ∉ K → Quiv.mutateList B ks i j = B i j) := by
  induction ks generalizing B with
  | nil => exact ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  | cons k ks ih =>
    have hk : k ∈ K := hks k List.mem_cons_self
    have h1 : ∀ i ∈ S, i ∉ K → ∀ j, matrixMutation id B k i j = B i j := by
      intro i hi hiK j
      refine mutate_apply_of_unlinked (fun h => hiK (h ▸ hk)) (hsep k hk i hi hiK).2 fun h => ?_
      exact h ▸ (hsep k hk i hi hiK).2
    have h2 : ∀ j ∈ S, j ∉ K → ∀ i, matrixMutation id B k i j = B i j := by
      intro j hj hjK i
      refine mutate_apply_of_unlinked' (fun h => hjK (h ▸ hk)) (hsep k hk j hj hjK).1 fun h => ?_
      exact h ▸ (hsep k hk j hj hjK).1
    have := ih (B := matrixMutation id B k) (fun l hl => hks l (List.mem_cons_of_mem _ hl))
      (fun i hi j hj hjK => ⟨(h2 j hj hjK i).trans (hsep i hi j hj hjK).1,
        (h1 j hj hjK i).trans (hsep i hi j hj hjK).2⟩)
    exact ⟨fun i hi hiK j hj => (this.1 i hi hiK j hj).trans (h1 i hi hiK j),
      fun i hi j hj hjK => (this.2 i hi j hj hjK).trans (h2 j hj hjK i)⟩

/-- Mutations at indices of `T` not linked to the relative source `v` keep its entries to
`T`. -/
theorem mutateList_source {T : Finset ι} {v : ι} (hv : v ∉ T) (hB : Symmetrizes d B)
    (ks : List ι) (hks : ∀ k ∈ ks, k ∈ T ∧ B v k = 0) :
    ∀ j, Quiv.mutateList B ks v j = B v j := by
  induction ks generalizing B with
  | nil => exact fun _ => rfl
  | cons k ks ih =>
    obtain ⟨hk, hvk⟩ := hks k List.mem_cons_self
    have h1 : ∀ j, matrixMutation id B k v j = B v j := fun j =>
      mutate_apply_of_unlinked (fun h => hv (h ▸ hk)) hvk fun h => h ▸ hvk
    intro j
    refine (ih (hB.mutate k) (fun l hl => ?_) j).trans (h1 j)
    exact ⟨(hks l (List.mem_cons_of_mem _ hl)).1,
      (h1 l).trans (hks l (List.mem_cons_of_mem _ hl)).2⟩

omit [DecidableEq ι] in
/-- Being acyclic on `S` depends only on the entries in `S`. -/
theorem AcyclicOn.congr {B' : Matrix ι ι ℤ} {S : Finset ι} (h : AcyclicOn B S)
    (hBB' : ∀ i ∈ S, ∀ j ∈ S, B' i j = B i j) : AcyclicOn B' S := by
  obtain ⟨r, hr⟩ := h
  exact ⟨r, fun i hi j hj hp => hr i hi j hj (hBB' i hi j hj ▸ hp)⟩

/-- An acyclic part with a source added is acyclic. -/
theorem AcyclicOn.insert_source (hB : Symmetrizes d B) {T : Finset ι} {v : ι} (hv : v ∉ T)
    (h : AcyclicOn B T) (hsrc : ∀ j ∈ T, 0 ≤ B v j) : AcyclicOn B (insert v T) := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨m, hm⟩ := (T.image r).bddBelow
  refine ⟨fun x => if x = v then m - 1 else r x, fun i hi j hj hp => ?_⟩
  rcases Finset.mem_insert.1 hi with rfl | hiT <;> rcases Finset.mem_insert.1 hj with rfl | hjT
  · rw [hB.diag] at hp; omega
  · have := hm (Finset.mem_image_of_mem r hjT)
    have hne : j ≠ i := fun h => hv (h ▸ hjT)
    simp only [hne, if_false, if_true]
    omega
  · have := hsrc i hiT
    have := (hB.pos_iff _ _).1 hp
    omega
  · have hi' : i ≠ v := fun h => hv (h ▸ hiT)
    have hj' : j ≠ v := fun h => hv (h ▸ hjT)
    simp only [hi', hj', if_false]
    exact hr i hiT j hjT hp

/-- Two acyclic parts without entries between them form an acyclic part. -/
theorem AcyclicOn.union_separated {S K : Finset ι} (h1 : AcyclicOn B K)
    (h2 : AcyclicOn B (S \ K))
    (hsep : ∀ i ∈ K, ∀ j ∈ S, j ∉ K → B i j = 0 ∧ B j i = 0) : AcyclicOn B S := by
  obtain ⟨r, hr⟩ := h1
  obtain ⟨r', hr'⟩ := h2
  refine ⟨fun x => if x ∈ K then r x else r' x, fun i hi j hj hp => ?_⟩
  by_cases hiK : i ∈ K <;> by_cases hjK : j ∈ K <;> simp only [hiK, hjK, if_true, if_false]
  · exact hr i hiK j hjK hp
  · rw [(hsep i hiK j hj hjK).1] at hp; omega
  · rw [(hsep j hjK i hi hiK).2] at hp; omega
  · exact hr' i (by simp [hi, hiK]) j (by simp [hj, hjK]) hp

/-- For every part `S` and every set `U` of indices of `S` of which no two are joined within `S`,
some mutations at indices of `S` outside `U` make the matrix acyclic on `S`. -/
theorem exists_mutateList_acyclicOn (S : Finset ι) :
    ∀ (B : Matrix ι ι ℤ), Symmetrizes d B → Hereditary B → CanMakeSource B →
    ∀ U ⊆ S, (∀ u ∈ U, ∀ u' ∈ U, ConnOn B S u u' → u = u') →
      ∃ ks : List ι, (∀ k ∈ ks, k ∈ S ∧ k ∉ U) ∧ AcyclicOn (Quiv.mutateList B ks) S := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
  intro B hB hher hsrc U hUS hU
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · exact ⟨[], by simp, fun _ => 0, by simp⟩
  obtain ⟨v, hvS, hvU⟩ : ∃ v ∈ S, U.Nonempty → v ∈ U := by
    rcases U.eq_empty_or_nonempty with hUe | ⟨v, hv⟩
    · obtain ⟨v, hv⟩ := hSne
      exact ⟨v, hv, fun h => absurd hUe h.ne_empty⟩
    · exact ⟨v, hUS hv, fun _ => hv⟩
  set K := S.filter fun x => ConnOn B S v x with hK
  have hKS : K ⊆ S := Finset.filter_subset _ _
  have hsep : ∀ i ∈ K, ∀ j ∈ S, j ∉ K → B i j = 0 ∧ B j i = 0 := by
    intro i hi j hj hjK
    have hij : B i j = 0 := by
      by_contra hne
      refine hjK (Finset.mem_filter.2 ⟨hj, ?_⟩)
      exact (Finset.mem_filter.1 hi).2.tail ⟨hKS hi, hj, hne⟩
    exact ⟨hij, (hB.eq_zero_iff i j).1 hij⟩
  rcases eq_or_ne K S with hKeq | hKne
  · -- the part is connected
    have hUv : ∀ u ∈ U, u = v := by
      intro u hu
      have hu' : u ∈ K := hKeq.symm ▸ hUS hu
      exact (hU v (hvU ⟨u, hu⟩) u hu (Finset.mem_filter.1 hu').2).symm
    set T := S.erase v with hT
    have hTS : T ⊂ S := Finset.erase_ssubset hvS
    have hvT : v ∉ T := Finset.notMem_erase v S
    obtain ⟨ks1, hks1, hac1⟩ := ih T hTS B hB hher hsrc ∅ (Finset.empty_subset _) (by simp)
    set B1 := Quiv.mutateList B ks1
    have hr1 : Quiv.Reach B B1 := Quiv.reach_mutateList B ks1
    obtain ⟨ks2, hks2, hrow⟩ := hsrc B1 hr1 T v hvT hac1 (hher B1 hr1 T hac1)
    set B2 := Quiv.mutateList B1 ks2
    have hr2 : Quiv.Reach B B2 := hr1.trans (Quiv.reach_mutateList B1 ks2)
    have hB2 : Symmetrizes d B2 := (hB.mutateList ks1).mutateList ks2
    set U' := T.filter fun j => B2 v j ≠ 0 with hU'
    obtain ⟨ks3, hks3, hac3⟩ := ih T hTS B2 hB2 (hher.of_reach hr2) (hsrc.of_reach hr2) U'
      (Finset.filter_subset _ _) (fun u hu u' hu' hc =>
        eq_of_connOn_of_source hB2 hvT (fun R _ hR => hher B2 hr2 R hR) hrow
          (Finset.mem_filter.1 hu).2 (Finset.mem_filter.1 hu').2 hc)
    set B3 := Quiv.mutateList B2 ks3
    have hrow3 : ∀ j, B3 v j = B2 v j := by
      refine mutateList_source hvT hB2 ks3 fun k hk => ⟨(hks3 k hk).1, ?_⟩
      by_contra hne
      exact (hks3 k hk).2 (Finset.mem_filter.2 ⟨(hks3 k hk).1, hne⟩)
    refine ⟨ks1 ++ ks2 ++ ks3, fun k hk => ?_, ?_⟩
    · have hkT : k ∈ T := by
        rcases List.mem_append.1 hk with hk | hk
        · rcases List.mem_append.1 hk with hk | hk
          · exact (hks1 k hk).1
          · exact hks2 k hk
        · exact (hks3 k hk).1
      exact ⟨Finset.mem_of_mem_erase hkT, fun hkU => hvT (hUv k hkU ▸ hkT)⟩
    · rw [mutateList_append, mutateList_append]
      have := hac3.insert_source (hB2.mutateList ks3) hvT fun j hj =>
        (hrow j hj).trans_eq (hrow3 j).symm
      rwa [hT, Finset.insert_erase hvS] at this
  · -- the part splits
    have hKlt : K ⊂ S := Finset.ssubset_iff_subset_ne.2 ⟨hKS, hKne⟩
    have hvK : v ∈ K := Finset.mem_filter.2 ⟨hvS, Relation.ReflTransGen.refl⟩
    have hrlt : S \ K ⊂ S :=
      Finset.sdiff_ssubset hKS ⟨v, hvK⟩
    obtain ⟨ks1, hks1, hac1⟩ := ih K hKlt B hB hher hsrc (U ∩ K) Finset.inter_subset_right
      (fun u hu u' hu' hc => hU u (Finset.mem_inter.1 hu).1 u' (Finset.mem_inter.1 hu').1
        (hc.mono hKS))
    set B1 := Quiv.mutateList B ks1
    have hr1 : Quiv.Reach B B1 := Quiv.reach_mutateList B ks1
    have hB1 : Symmetrizes d B1 := hB.mutateList ks1
    obtain ⟨hrow1, hcol1⟩ := mutateList_separated ks1 (fun k hk => (hks1 k hk).1) hsep
    have hsep1 : ∀ i ∈ S \ K, ∀ j ∈ S, j ∉ S \ K → B1 i j = 0 ∧ B1 j i = 0 := by
      intro i hi j hj hjR
      obtain ⟨hiS, hiK⟩ := Finset.mem_sdiff.1 hi
      have hjK : j ∈ K := by
        by_contra h
        exact hjR (Finset.mem_sdiff.2 ⟨hj, h⟩)
      exact ⟨(hrow1 i hiS hiK j hj).trans (hsep j hjK i hiS hiK).2,
        (hcol1 j hj i hiS hiK).trans (hsep j hjK i hiS hiK).1⟩
    obtain ⟨ks2, hks2, hac2⟩ := ih (S \ K) hrlt B1 hB1 (hher.of_reach hr1) (hsrc.of_reach hr1)
      (U \ K) (Finset.sdiff_subset_sdiff hUS Finset.Subset.rfl)
      (fun u hu u' hu' hc => hU u (Finset.mem_sdiff.1 hu).1 u' (Finset.mem_sdiff.1 hu').1
        ((hc.congr fun i hi j hj => hrow1 i (Finset.mem_sdiff.1 hi).1 (Finset.mem_sdiff.1 hi).2
          j (Finset.mem_sdiff.1 hj).1).mono Finset.sdiff_subset))
    obtain ⟨hrow2, hcol2⟩ := mutateList_separated ks2 (fun k hk => (hks2 k hk).1) hsep1
    have hKnot : ∀ x ∈ K, x ∉ S \ K := fun x hx h => (Finset.mem_sdiff.1 h).2 hx
    refine ⟨ks1 ++ ks2, fun k hk => ?_, ?_⟩
    · rcases List.mem_append.1 hk with hk | hk
      · obtain ⟨hkK, hkU⟩ := hks1 k hk
        exact ⟨hKS hkK, fun h => hkU (Finset.mem_inter.2 ⟨h, hkK⟩)⟩
      · obtain ⟨hkR, hkU⟩ := hks2 k hk
        obtain ⟨hkS, hkK⟩ := Finset.mem_sdiff.1 hkR
        exact ⟨hkS, fun h => hkU (Finset.mem_sdiff.2 ⟨h, hkK⟩)⟩
    · rw [mutateList_append]
      refine AcyclicOn.union_separated
        (hac1.congr fun i hi j hj => hrow2 i (hKS hi) (hKnot i hi) j (hKS hj)) hac2
        fun i hi j hj hjK => ⟨?_, ?_⟩
      · rw [hrow2 i (hKS hi) (hKnot i hi) j hj]
        exact (hsep1 j (Finset.mem_sdiff.2 ⟨hj, hjK⟩) i (hKS hi) (hKnot i hi)).2
      · rw [hcol2 j hj i (hKS hi) (hKnot i hi)]
        exact (hsep1 j (Finset.mem_sdiff.2 ⟨hj, hjK⟩) i (hKS hi) (hKnot i hi)).1

/-- The matrix reaches one that is acyclic on all its indices. -/
theorem exists_reach_acyclicOn_univ [Fintype ι] (hB : Symmetrizes d B) (hher : Hereditary B)
    (hsrc : CanMakeSource B) :
    ∃ B', Quiv.Reach B B' ∧ AcyclicOn B' Finset.univ ∧ DominantOn B' Finset.univ := by
  obtain ⟨ks, -, hks⟩ :=
    exists_mutateList_acyclicOn Finset.univ B hB hher hsrc ∅ (Finset.empty_subset _) (by simp)
  have hr := Quiv.reach_mutateList B ks
  exact ⟨_, hr, hks, hher _ hr _ hks⟩

end Cluster.FiniteType
