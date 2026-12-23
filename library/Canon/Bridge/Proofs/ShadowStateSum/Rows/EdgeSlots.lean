import Canon.Bridge.Proofs.ShadowStateSum.Rows.Strands

/-!
# The strands at an edge

At the pair of an edge every triangle of the edge has exactly one strand and there are no others.

## Main results

* `Canon.ShadowRow.existsUnique_edgeSlot`: the strand of a triangle at an edge.
* `Canon.ShadowRow.exists_triangle_of_edgeSlot`: each strand at an edge is that of a triangle.
-/

noncomputable section

open Geometry Geometry.SimplicialComplex Canon.GluingSpines

namespace Canon.ShadowRow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E} (ε : T.RegionOrientation) (F : T.GermFrame) [Nonempty (Triangle T)]

/-- A listed triangle is its set of points. -/
theorem val_toTriangle {a b c : E} (h : T.IsOrderedFace ![a, b, c]) :
    (toTriangle (T := T) {a, b, c}).1 = {a, b, c} := by
  obtain ⟨h₁, h₂, h₃, hf⟩ := isOrderedFace_triple.1 h
  rw [toTriangle, dif_pos ⟨hf, Finset.card_eq_three.2 ⟨a, b, c, h₁, h₂, h₃, rfl⟩⟩]

/-- Two triangles on one edge have different third points. -/
theorem toTriangle_inj {a b c c' : E} (h : T.IsOrderedFace ![a, b, c])
    (h' : T.IsOrderedFace ![a, b, c'])
    (e : toTriangle (T := T) {a, b, c} = toTriangle {a, b, c'}) : c = c' := by
  have e' := congrArg Subtype.val e
  rw [val_toTriangle h, val_toTriangle h'] at e'
  obtain ⟨-, h₂, h₃, -⟩ := isOrderedFace_triple.1 h
  have : c ∈ ({a, b, c'} : Finset E) := e' ▸ by simp
  simpa [h₂.symm, h₃.symm] using this

theorem mem_threeSlots_spread (a : Bool) (m : Fin 4) (h : m ∈ threeSlots a) :
    ∃ k : Fin 3, m = cond a ![1, 2, 3] ![0, 1, 2] k := by
  revert a m; decide

theorem mem_threeSlots_finish (a : Bool) (k : Fin 3) :
    cond a ![1, 2, 3] ![0, 1, 2] k ∈ threeSlots a := by
  revert a k; decide

theorem spreadThree_place {α : Type*} (a : Bool) (f : Fin 3 → α) (k : Fin 3) :
    spreadThree a f (cond a ![1, 2, 3] ![0, 1, 2] k) = f k := by
  cases a <;> fin_cases k <;> rfl

/-- The triangle of a strand at an edge. -/
theorem fst_sideStrand (x : RowJoint ε F × Bool) (m : Fin 4) :
    (sideStrand ε F x m).1 = (jointStrand ε F x.1 (pairSlot x m).2).1 :=
  rfl

variable (hK : IsSpineComplex T)
include hK

/-- Every triangle of an edge has one strand at its pair. -/
theorem existsUnique_edgeSlot {v y z : E} (h : T.IsOrderedFace ![v, y, z])
    (d : RowJoint ε F × Bool) :
    ∃! m, IsSideSlot ε F (edgeSide ε F v y d) m ∧
      (sideStrand ε F (edgeSide ε F v y d) m).1 = toTriangle {v, y, z} := by
  classical
  by_cases hs : T.IsSingularEdge v y
  · obtain ⟨hS, hf⟩ := sideStrand_edgeSide_singular ε F ⟨(v, y), hs⟩ d
    dsimp only at hS hf
    have hbij := (bijective_edgeOrder F ⟨(v, y), hs⟩).comp Fin.rev_bijective
    obtain ⟨i, hi⟩ := ((F.side_spec v y hs).2 z).1 h
    obtain ⟨k, hk⟩ := hbij.2 i
    have hval : ∀ l, (sideStrand ε F (edgeSide ε F v y d)
        (cond (decide (F.isFirst v y)) ![1, 2, 3] ![0, 1, 2] l)).1 =
          toTriangle {v, y, F.side v y (edgeOrder F v y l.rev)} := fun l ↦ by
      rw [hf, spreadThree_place]
      simp [flipStrand, legStrand, chainTriangle, chainPoint]
    refine ⟨_, ⟨(hS _).2 (mem_threeSlots_finish _ k), (hval k).trans ?_⟩, fun m ⟨hm, he⟩ ↦ ?_⟩
    · rw [← hi, ← hk]
      rfl
    · obtain ⟨l, rfl⟩ := mem_threeSlots_spread _ _ ((hS m).1 hm)
      rw [hval] at he
      have := toTriangle_inj (F.isOrderedFace_side hs _) h he
      rw [← hi, ← hk] at this
      exact congrArg _ (hbij.1 ((F.side_spec v y hs).1 this))
  · have hr := isRegularEdge_of_isOrderedFace h hs
    obtain ⟨hS, hf⟩ := sideStrand_edgeSide_regular ε F hK hr d
    have hn := isOrderedFace_of_eq_one ε (toFun_nextPoint ε hK hr)
    have hp : T.IsOrderedFace ![v, y, prevPoint ε v y] := by
      obtain ⟨h₁, h₂, h₃, hf'⟩ :=
        isOrderedFace_triple.1 (isOrderedFace_of_eq_one ε (toFun_prevPoint ε hK hr))
      exact isOrderedFace_triple.2 ⟨h₂, h₁, h₃.symm, by rwa [Finset.pair_comm y]⟩
    have hne := prevPoint_ne_nextPoint ε hK hr
    have e1 : (sideStrand ε F (edgeSide ε F v y d) 1).1 =
        toTriangle {v, y, prevPoint ε v y} := by
      rw [hf, Finset.pair_comm y (prevPoint ε v y)]; rfl
    have e2 : (sideStrand ε F (edgeSide ε F v y d) 2).1 =
        toTriangle {v, y, nextPoint ε v y} := by
      rw [hf]; rfl
    rcases eq_next_or_prev ε hK hr h with rfl | rfl
    · refine ⟨2, ⟨(hS 2).2 (by decide), e2⟩, fun m ⟨hm, he⟩ ↦ ?_⟩
      have := (hS m).1 hm
      fin_cases m <;> simp at this ⊢
      exact hne (toTriangle_inj hp hn (e1.symm.trans he))
    · refine ⟨1, ⟨(hS 1).2 (by decide), e1⟩, fun m ⟨hm, he⟩ ↦ ?_⟩
      have := (hS m).1 hm
      fin_cases m <;> simp at this ⊢
      exact hne.symm (toTriangle_inj hn hp (e2.symm.trans he))

/-- The strands at an edge are those of its triangles. -/
theorem exists_triangle_of_edgeSlot {v y : E} (h : IsNode T v y) (d : RowJoint ε F × Bool)
    {m : Fin 4} (hm : IsSideSlot ε F (edgeSide ε F v y d) m) :
    ∃ z, T.IsOrderedFace ![v, y, z] ∧
      (sideStrand ε F (edgeSide ε F v y d) m).1 = toTriangle {v, y, z} := by
  classical
  rcases h with hs | hr
  · obtain ⟨hS, hf⟩ := sideStrand_edgeSide_singular ε F ⟨(v, y), hs⟩ d
    dsimp only at hS hf
    obtain ⟨l, rfl⟩ := mem_threeSlots_spread _ _ ((hS m).1 hm)
    refine ⟨_, F.isOrderedFace_side hs (edgeOrder F v y l.rev), ?_⟩
    rw [hf, spreadThree_place]
    simp [flipStrand, legStrand, chainTriangle, chainPoint]
  · obtain ⟨hS, hf⟩ := sideStrand_edgeSide_regular ε F hK hr d
    have := (hS m).1 hm
    fin_cases m <;> simp at this
    · obtain ⟨h₁, h₂, h₃, hf'⟩ :=
        isOrderedFace_triple.1 (isOrderedFace_of_eq_one ε (toFun_prevPoint ε hK hr))
      refine ⟨prevPoint ε v y,
        isOrderedFace_triple.2 ⟨h₂, h₁, h₃.symm, by rwa [Finset.pair_comm y]⟩, ?_⟩
      rw [hf, Finset.pair_comm y (prevPoint ε v y)]; rfl
    · refine ⟨nextPoint ε v y, isOrderedFace_of_eq_one ε (toFun_nextPoint ε hK hr), ?_⟩
      rw [hf]; rfl

end Canon.ShadowRow
