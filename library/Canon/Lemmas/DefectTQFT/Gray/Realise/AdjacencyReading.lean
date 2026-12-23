/-
Defect data of dimension three are read by source, target and folding maps.
-/
import Canon.Lemmas.DefectTQFT.Gray.Realise.CircleChart
import Canon.Lemmas.DefectTQFT.Gray.Realise.PairChart

/-!
# Existence of readings

The spheres around the surfaces of defect data of dimension three are pairs of a negative and a
positive point in two regions, those around the lines are circles with a cyclic word of signed
surfaces. So source, target and folding maps can be read off.

## Main results

* `DefectTQFT.exists_adjacencyReading`
-/

noncomputable section

universe u

namespace DefectTQFT

open StratifiedComplex

/-- Every defect data of dimension three have a reading. -/
theorem exists_adjacencyReading (D : DefectData.{u} 3) : Nonempty (AdjacencyReading D) := by
  have hsurf : ∀ y : D.Label 2, ∃ a b, Class.mk (twoPointSphere a b) = D.adjacency 2 y 1 := by
    intro y
    obtain ⟨S, hS, hsph⟩ := D.exists_isDefectSphere 2 y 1
    obtain ⟨a, b, he⟩ := exists_equivalent_twoPointSphere hsph
    exact ⟨a, b, (class_mk_eq_mk_iff.2 he).symm.trans hS⟩
  choose src tgt hsrc using hsurf
  have hadj : ∀ y, D.adjacency 2 y 1 = Class.mk (twoPointSphere (src y) (tgt y)) := fun y =>
    (hsrc y).symm
  have hline : ∀ X : D.Label 1, ∃ (S : StratifiedComplex D.Label 2) (C : CyclicOrder S),
      Class.mk S = D.adjacency 1 X 1 ∧ C.IsColoured src tgt := by
    intro X
    obtain ⟨S, hS, hsph⟩ := D.exists_isDefectSphere 1 X 1
    obtain ⟨C⟩ := exists_cyclicOrder hsph hadj
    exact ⟨S, C, hS, C.label_cases hsph.1 hadj⟩
  choose sph C hsph hcol using hline
  choose bulk hbulk hchain hchart using fun X => (C X).exists_chart (hcol X)
  have hlast : ∀ X,
      bulkAfter src tgt (bulk X) (C X).word (C X).word.length = bulk X := by
    intro X
    have hex : ∀ i, ∃ u, (sph X).label {(C X).vertex i, (C X).vertex (i + 1)} = some ⟨3, u⟩ :=
      fun i => by
        rcases hcol X i with ⟨u, -, h1, -⟩ | ⟨y, -, h1, -⟩ <;> exact ⟨_, h1⟩
    choose reg hreg using hex
    have h := hreg ((C X).size - 1)
    rw [Nat.sub_add_cancel (C X).size_pos, hbulk X] at h
    rw [show bulk X = reg ((C X).size - 1) by simpa using h]
    exact (C X).bulkAfter_word_length (hcol X) hreg
  classical
  refine ⟨⟨src, tgt, fun X => if (C X).word = [] then .inl (bulk X) else .inr ↑(C X).word,
    fun X c hc => ?_, fun y => ⟨twoPointSphere (src y) (tgt y), hsrc y,
      (isSignedPair_twoPointSphere _ _).nonempty_chart⟩,
    fun X => ⟨sph X, hsph X, bulk X, (C X).word, rfl, hchart X⟩⟩⟩
  have hc' : (C X).word ≠ [] ∧ c = ↑(C X).word := by
    by_cases he : (C X).word = []
    · rw [if_pos he] at hc
      cases hc
    · rw [if_neg he] at hc
      exact ⟨he, (Sum.inr.inj hc).symm⟩
  obtain ⟨hne, rfl⟩ := hc'
  refine ⟨by simpa using hne, ?_⟩
  obtain ⟨x, l, hxl⟩ := List.exists_cons_of_ne_nil hne
  have hget : ∀ k, k ≤ l.length → (x :: (l ++ [x]))[k]? = (C X).word[k]? := by
    intro k hk
    rw [hxl, ← List.cons_append, List.getElem?_append_left (by simp; omega)]
  rw [hxl, Cycle.chain_coe_cons, List.isChain_iff_getElem]
  intro k hk
  simp only [List.length_cons, List.length_append, List.length_nil] at hk
  have hk' : k ≤ l.length := by omega
  set v := (x :: (l ++ [x]))[k]
  set w := (x :: (l ++ [x]))[k + 1]
  have hv : (C X).word[k]? = some v :=
    (hget k hk').symm.trans (List.getElem?_eq_getElem (by simp; omega))
  have hafter : bulkAfter src tgt (bulk X) (C X).word (k + 1) =
      DefectData₃.signedEnd tgt src v := by
    rw [bulkAfter, hv, Option.elim_some]
  rcases hk'.lt_or_eq with hlt | heq
  · have hw : (C X).word[k + 1]? = some w :=
      (hget (k + 1) hlt).symm.trans (List.getElem?_eq_getElem (by simp; omega))
    rw [hchain X _ _ hw, hafter]
  · have hw : w = x := by simp [w, heq]
    have hx : (C X).word[0]? = some x := by simp [hxl]
    rw [hw, hchain X 0 x hx, ← hafter,
      show k + 1 = (C X).word.length by simp [hxl, heq], hlast X, bulkAfter]

end DefectTQFT

end
