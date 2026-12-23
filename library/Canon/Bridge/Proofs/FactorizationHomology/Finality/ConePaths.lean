import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.PathChains

/-!
# Paths to the last vertex of a cone, in every universe

In the thickened simplex of a universe the chains of paths from a vertex to the last one are read
as chains of sets of the other vertices, and conversely.

## Main definitions

* `SSet.coneSlice.pathOf`, `SSet.coneSlice.chainOf`
-/

open CategoryTheory Simplicial Opposite
open CategoryTheory.SimplicialNerve.HornFilling (pt mkChain le_of_chain le_of_mem chain_mono concat)
open Canon.coherentNerve (Chain)

universe w v

namespace SSet.coneSlice

variable {L L' : SimplexCategoryᵒᵖ} {n : SimplexCategory}

/-- The paths through the sets of a chain to the last vertex of the cone. -/
def pathOf (T : Chain.{w} n L) :
    SimplicialNerve.HornFilling.Chain.{v} (T.top 0).castSucc (Fin.last (n.len + 1)) L :=
  mkChain (fun k ↦
    { I := {a | a.down = Fin.last _ ∨ ∃ b ∈ T.set k, b.castSucc = a.down}
      left := Or.inr ⟨_, T.monotone (Fin.zero_le k) (T.top_mem 0), rfl⟩
      right := Or.inl rfl
      left_le := fun a ha ↦ ULift.down_le.1 (ha.elim (fun e ↦ (Fin.le_last _).trans e.ge)
        fun ⟨b, hb, e⟩ ↦ (Fin.castSucc_le_castSucc_iff.2 (T.top_zero_le hb)).trans e.le)
      le_right := fun a _ ↦ ULift.down_le.1 (Fin.le_last _) })
    fun _ _ h _ ha ↦ ha.imp id fun ⟨b, hb, e⟩ ↦ ⟨b, T.monotone h hb, e⟩

open Classical in
/-- The vertices of the paths of a chain of paths other than the last one, with the first. -/
noncomputable def pathSets {a b : Fin (n.len + 1 + 1)}
    (p : SimplicialNerve.HornFilling.Chain.{v} a b L) (k : Fin (L.unop.len + 1)) :
    Finset (Fin (n.len + 1)) :=
  insert (Fin.lastCases (Fin.last _) id a)
    (Finset.univ.filter fun c ↦ (⟨c.castSucc⟩ : ULift.{v} _) ∈ (p.obj k).I)

theorem mem_pathSets {a b : Fin (n.len + 1 + 1)}
    {p : SimplicialNerve.HornFilling.Chain.{v} a b L} {k : Fin (L.unop.len + 1)}
    {c : Fin (n.len + 1)} :
    c ∈ pathSets p k ↔
      c = Fin.lastCases (Fin.last _) id a ∨ (⟨c.castSucc⟩ : ULift.{v} _) ∈ (p.obj k).I := by
  simp [pathSets]

/-- The chain of sets of a chain of paths. -/
noncomputable def chainOf {a b : Fin (n.len + 1 + 1)}
    (p : SimplicialNerve.HornFilling.Chain.{v} a b L) : Chain.{w} n L :=
  Chain.ofSets (pathSets p) (fun _ _ h _ hc ↦ mem_pathSets.2
    ((mem_pathSets.1 hc).imp id fun hc ↦ chain_mono p h hc))
    fun _ ↦ ⟨_, Finset.mem_insert_self _ _⟩

theorem chainOf_map {a b : Fin (n.len + 1 + 1)} (g : L ⟶ L')
    (p : SimplicialNerve.HornFilling.Chain.{v} a b L) :
    chainOf.{w} ((nerve _).map g p) = (chainOf p).restrict g :=
  (Chain.ofSets_congr (funext fun _ ↦ Finset.ext fun _ ↦
      mem_pathSets.trans mem_pathSets.symm)).trans
    (Chain.ofSets_restrict (pathSets p) _ _ g).symm

theorem chainOf_pathOf (T : Chain.{w} n L) : chainOf.{w, v} (pathOf T) = T := by
  have e : pathSets (pathOf.{w, v} T) = T.set := funext fun k ↦ Finset.ext fun c ↦ by
    rw [mem_pathSets, Fin.lastCases_castSucc]
    refine ⟨?_, fun hc ↦ Or.inr (Or.inr ⟨c, hc, rfl⟩)⟩
    rintro (rfl | h | ⟨b, hb, e⟩)
    · exact T.monotone (Fin.zero_le k) (T.top_mem 0)
    · exact absurd h (Fin.castSucc_lt_last c).ne
    · exact Fin.castSucc_injective _ e ▸ hb
  exact (Chain.ofSets_congr e (hA' := T.monotone) (hne' := T.nonempty)).trans (Chain.ext
    (funext fun k ↦ Finset.filter_true_of_mem fun _ h ↦ T.top_zero_le h))

/-- A composite through a vertex other than the last has the chain of its second part. -/
theorem chainOf_concat_castSucc {a c : Fin (n.len + 1 + 1)} {b : Fin (n.len + 1)}
    (p : SimplicialNerve.HornFilling.Chain.{v} a b.castSucc L)
    (q : SimplicialNerve.HornFilling.Chain.{v} b.castSucc c L) :
    chainOf.{w} (concat p q) = chainOf q := by
  refine Chain.ofSets_eq_of_le (b := b) (mem_pathSets.2 (Or.inr (q.obj 0).left))
    (fun k d hd ↦ ?_) fun k d hd ↦ ?_
  · rcases mem_pathSets.1 hd with rfl | h
    · refine mem_pathSets.2 (Or.inr (Or.inl ?_))
      rw [Fin.lastCases_castSucc]
      exact (p.obj k).right
    · exact mem_pathSets.2 (Or.inr (Or.inr h))
  · rcases mem_pathSets.1 hd with rfl | h | h
    · refine Or.inr ?_
      induction a using Fin.lastCases with
      | last => exact absurd (le_of_chain p) (not_le.2 (Fin.castSucc_lt_last b))
      | cast a =>
        rw [Fin.lastCases_castSucc]
        exact Fin.castSucc_le_castSucc_iff.1 (le_of_chain p)
    · exact Or.inr (Fin.castSucc_le_castSucc_iff.1 (le_of_mem p h).2)
    · exact Or.inl (mem_pathSets.2 (Or.inr h))

/-- A composite through the last vertex has the chain of its first part. -/
theorem chainOf_concat_last {a c : Fin (n.len + 1 + 1)}
    (p : SimplicialNerve.HornFilling.Chain.{v} a (Fin.last _) L)
    (q : SimplicialNerve.HornFilling.Chain.{v} (Fin.last (n.len + 1)) c L) :
    chainOf.{w} (concat p q) = chainOf p := by
  refine Chain.ofSets_congr (funext fun k ↦ Finset.ext fun d ↦ ?_)
  rw [mem_pathSets, mem_pathSets]
  refine or_congr_right ⟨fun h ↦ h.elim id fun h ↦ ?_, Or.inl⟩
  exact absurd (le_antisymm (Fin.le_last _) (le_of_mem q h).1) (Fin.castSucc_lt_last d).ne

end SSet.coneSlice
