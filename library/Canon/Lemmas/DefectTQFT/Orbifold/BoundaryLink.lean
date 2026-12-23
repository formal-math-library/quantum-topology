import Canon.Lemmas.DefectTQFT.Orbifold.Capped
import Canon.Lemmas.DefectTQFT.Pachner.Away.Exchange

/-!
# Links at the boundary of a filling

The link of a boundary simplex of a filling is obtained from a cone on its link in the boundary by
bistellar moves in the interior, the vertices keeping their names.

Everything here serves the proof that the orbifold of a defect theory is a closed theory.

## Main results

* `DefectTQFT.exists_reflTransGen_boundedMove_coneOn`: the moves from a cone.
-/

open Finset Pachner

namespace DefectTQFT

variable {V : Type*} [DecidableEq V] {B K L : Set (Finset V)} {n k : ℕ}

/-- A chain that keeps the boundary is a chain of inner steps of the capped complexes. -/
theorem KeepChain.innerStep_capped (h : KeepChain B K L) (hB : IsFiniteComplex B) (hBK : B ⊆ K) :
    B ⊆ L ∧ Relation.ReflTransGen (Away.InnerStep none) (capped B K) (capped B L) := by
  induction h with
  | refl => exact ⟨hBK, .refl⟩
  | @tail X Y hKX hstep ih =>
    obtain ⟨hBX, hch⟩ := ih
    refine ⟨hstep.subset hB hBX, hch.tail ?_⟩
    obtain ⟨-, ⟨A, Q, hAQ, hA, -, rfl⟩ | ⟨π, hπ, rfl⟩⟩ := hstep
    · obtain ⟨hex, e⟩ := isExchange_capped hAQ hBX fun t _ hm =>
        absurd (hB.mem_of_subset hm subset_union_left) hA
      rw [exchange_eq_self (fun _ _ => hB.mem_of_subset) hA] at e
      exact Or.inl ⟨_, _, hex, fun hm => hA ((insert_none_mem_capped hBX).1 hm), by simp, e⟩
    · refine Or.inr ⟨Equiv.optionCongr π, rfl, fun x hx => ?_, ?_⟩
      · cases x with
        | none => rfl
        | some v =>
          have := (mem_capped.1 hx).2 (mem_insert_self _ _)
          have e : eraseNone ({none, some v} : Finset (Option V)) = {v} := by ext; simp
          rw [e] at this
          exact congrArg some (hπ _ this v (mem_singleton_self v))
      · have e : rename π B = B := by
          refine Set.ext fun t => ⟨?_, fun ht =>
            ⟨t, ht, (image_congr fun x hx => hπ t ht x hx).trans image_id'⟩⟩
          rintro ⟨s, hs, rfl⟩
          show s.image π ∈ B
          rwa [image_congr fun x hx => hπ s hs x hx, image_id']
        rw [← capped_rename, e]

/-- What a chain reaches from a cone on the empty complex is such a cone. -/
theorem exists_coneOn_of_keepChain {d : V}
    (h : KeepChain ({∅} : Set (Finset V)) (coneOn d {∅}) L) :
    ∃ x, L = coneOn x {∅} := by
  have hmem : ∀ (a : V) (t : Finset V), t ∈ coneOn a ({∅} : Set (Finset V)) ↔ t ⊆ {a} :=
    fun a t => by rw [mem_coneOn, Set.mem_singleton_iff, erase_eq_empty_iff, subset_singleton_iff]
  induction h with
  | refl => exact ⟨d, rfl⟩
  | tail _ hstep ih =>
    obtain ⟨x, rfl⟩ := ih
    obtain ⟨hfin, ⟨A, Q, hAQ, -, -, rfl⟩ | ⟨π, -, rfl⟩⟩ := hstep
    · obtain rfl : A = {x} :=
        (subset_singleton_iff.1 ((hmem x A).1 hAQ.mem)).resolve_left hAQ.nonempty_left.ne_empty
      have hxQ : x ∉ Q := disjoint_singleton_left.1 hAQ.disjoint
      obtain ⟨q, hq⟩ := hAQ.nonempty_right
      have hQ : Q = {q} := by
        refine subset_antisymm (fun y hy => mem_singleton.2 ?_) (singleton_subset_iff.2 hq)
        by_contra hyq
        have := hAQ.union_mem {q} (disjoint_singleton_left.2 fun e =>
          hxQ ((mem_singleton.1 e) ▸ hq)) (fun hs => hyq (mem_singleton.1 (hs hy))) (by
            rw [sdiff_eq_empty_iff_subset.2 (singleton_subset_iff.2 hq), union_empty]
            exact hAQ.mem)
        exact hxQ ((mem_singleton.1 ((hmem _ _).1 this
          (mem_union_right _ (mem_singleton_self q)))) ▸ hq)
      subst hQ
      refine ⟨q, Set.ext fun t => ?_⟩
      rw [mem_exchange, hmem, hmem, hmem]
      constructor
      · rintro ⟨hx, h | h⟩
        · rcases subset_singleton_iff.1 h with rfl | rfl
          · exact empty_subset _
          · exact absurd subset_rfl hx
        · intro y hy
          by_contra hyq
          exact hx (singleton_subset_iff.2 (mem_singleton.1 (h (mem_union_right _
            (mem_sdiff.2 ⟨hy, hyq⟩))) ▸ hy))
      · intro ht
        refine ⟨fun hs => hxQ (ht (singleton_subset_iff.1 hs)), Or.inr ?_⟩
        rw [sdiff_eq_empty_iff_subset.2 ht, union_empty]
    · refine ⟨π x, Set.ext fun t => ⟨?_, fun ht => ⟨t.image π.symm, ?_, ?_⟩⟩⟩
      · rintro ⟨s, hs, rfl⟩
        exact (hmem _ _).2
          ((image_subset_image ((hmem x s).1 hs)).trans (image_singleton π x).subset)
      · refine (hmem x _).2 ((image_subset_image ((hmem _ t).1 ht)).trans ?_)
        simp
      · change (t.image π.symm).image π = t
        rw [image_image, Equiv.self_comp_symm, image_id]

/-- A filling of a sphere that is joined to the cone on it is obtained from a cone on it by
bistellar moves that keep it, the vertices keeping their names. -/
theorem exists_reflTransGen_boundedMove_coneOn [Infinite V] (hB : IsSphere k B) {d : V}
    (hd : ∀ t ∈ B, d ∉ t) (hch : KeepChain B (coneOn d B) L) :
    ∃ a, (∀ t ∈ B, a ∉ t) ∧ Relation.ReflTransGen (Away.BoundedMove B (k + 1)) (coneOn a B) L := by
  have hBd : B ⊆ coneOn d B := fun t ht => by
    rw [mem_coneOn, erase_eq_of_notMem (hd t ht)]
    exact ht
  have hB' := hB.isFiniteComplex
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain rfl : B = {∅} := Set.ext fun t =>
      ⟨fun ht => card_eq_zero.1 (Nat.le_zero.1 (hB.card_le ht)),
      fun ht => (Set.mem_singleton_iff.1 ht) ▸ hB'.empty_mem⟩
    obtain ⟨x, rfl⟩ := exists_coneOn_of_keepChain hch
    exact ⟨x, fun t ht => (Set.mem_singleton_iff.1 ht) ▸ notMem_empty x, .refl⟩
  have hX : IsFiniteComplex (capped B (coneOn d B)) :=
    isFiniteComplex_capped (isFiniteComplex_coneOn hB' d) fun _ _ => hB'.mem_of_subset
  have hlinks : Away.SphereLinks none (k + 1) (capped B (coneOn d B)) :=
    fun x _ hx => (isSphere_suspension hB hd).hasSphereLinks x hx
  have hnone : ({none} : Finset (Option V)) ∈ capped B (coneOn d B) := by
    refine mem_capped.2 ?_
    rw [show eraseNone ({none} : Finset (Option V)) = ∅ by ext; simp]
    exact ⟨hBd hB'.empty_mem, fun _ => hB'.empty_mem⟩
  refine ⟨d, hd, ?_⟩
  have := (Away.moves_of_innerStep hX hlinks hk hnone
    (hch.innerStep_capped hB' hBd).2).boundedMove_base (B := B) fun t =>
      (insert_none_mem_capped hBd).symm
  rwa [base_capped, base_capped] at this

end DefectTQFT
