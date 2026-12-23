/-
The value of q-tangle diagrams side by side depends only on the values of the parts.
-/
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.BesideEnds
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Twist

/-!
# Equal values side by side

The integral of two diagrams side by side is the two integrals side by side, so diagrams with the
same values placed beside diagrams with the same values give the same values. The word of slabs is
that of the two parts with passive strands added.

## Main results

* `FiniteTypeFoundations.QTangleDecomposition.IsBeside.twisted_eq`: the value of diagrams side by side.
* `FiniteTypeFoundations.QTangleDecomposition.SameValue.beside`: equal values side by side.
* `FiniteTypeFoundations.QTangleDecomposition.IsBeside.slabWord_eq`: the word of slabs.
-/

noncomputable section

namespace FiniteTypeFoundations

open StrandChord Jacobi Kontsevich
open Autonomous.WordCat (Slab IsPath)
open TangleB (RibbonCat)

/-- The slab of a level between vertical strands is its slab between passive strands. -/
theorem levelSlab_eq_map_of_isPadding {L R : List Bool} {l l' : Level}
    (ht : Level.signList l'.top = L ++ Level.signList l.top ++ R)
    (hb : Level.signList l'.bottom = L ++ Level.signList l.bottom ++ R)
    (hs : Level.Shape.IsPadding L.length R.length l.shape l'.shape) :
    levelSlab l' = (levelSlab l).map (Slab.addLeft (L.map not) ∘ Slab.addRight (R.map not)) := by
  have et : (Level.signList l.top).length = l.shape.above.length := by
    rw [QTangleDecomposition.length_signList, l.unsigned_top]
  have eb : (Level.signList l.bottom).length = l.shape.below.length := by
    rw [QTangleDecomposition.length_signList, l.unsigned_bottom]
  unfold levelSlab
  simp only [ht, hb, List.map_append]
  generalize Level.signList l.top = a at et ⊢
  generalize Level.signList l.bottom = b at eb ⊢
  generalize l.shape = s at et eb hs ⊢
  generalize l'.shape = s' at hs ⊢
  generalize eo : L.length = o at hs
  generalize eq : R.length = q at hs
  cases hs with
  | @crossing pos t t' i o q hi hi' _ =>
    obtain ⟨e1, e2⟩ := Level.Shape.width_crossing pos t i hi
    subst eo
    simp [Slab.addLeft, Slab.addRight, List.take_append, List.drop_append,
      List.getElem?_append, show i - a.length = 0 by omega, show i + 2 - a.length = 0 by omega,
      Nat.add_assoc,
      show i < b.length by omega, show i + 1 < b.length by omega]
  | @cap t t' i o q hi hi' _ =>
    obtain ⟨e1, e2⟩ := Level.Shape.width_cap t i hi
    subst eo
    simp [Slab.addLeft, Slab.addRight, List.take_append, List.drop_append,
      List.getElem?_append, show i - a.length = 0 by omega, show i < b.length by omega]
  | @cup t t' i o q hi hi' _ =>
    obtain ⟨e1, e2⟩ := Level.Shape.width_cup t i hi
    subst eo
    simp [Slab.addLeft, Slab.addRight, List.take_append, List.drop_append,
      List.getElem?_append, show i - b.length = 0 by omega, show i < a.length by omega]
  | move => rfl

/-- The slab of a level with a word on its right. -/
theorem levelSlab_onRight (w : NonAssocWord Bool) (l : Level) :
    levelSlab (l.onRight w) = (levelSlab l).map (Slab.addRight (boundarySigns w)) := by
  obtain ⟨h1, h2, h3⟩ := Level.onRight_spec w l
  rw [levelSlab_eq_map_of_isPadding (L := []) (R := Level.signList w) (by simp [h1, Level.signList_mul])
    (by simp [h2, Level.signList_mul]) h3, List.map_nil, Slab.addLeft_nil, Function.id_comp]
  rfl

/-- The slab of a level with a word on its left. -/
theorem levelSlab_onLeft (w : NonAssocWord Bool) (l : Level) :
    levelSlab (l.onLeft w) = (levelSlab l).map (Slab.addLeft (boundarySigns w)) := by
  obtain ⟨h1, h2, h3⟩ := Level.onLeft_spec w l
  rw [levelSlab_eq_map_of_isPadding (L := Level.signList w) (R := []) (by simp [h1, Level.signList_mul])
    (by simp [h2, Level.signList_mul]) h3, List.map_nil, Slab.addRight_nil, Function.comp_id]
  rfl

/-- The slabs of levels mapped one by one. -/
theorem flatten_levelSlab_map {F : Level → Level} {f : Slab RibbonCat.sig → Slab RibbonCat.sig}
    (h : ∀ l, levelSlab (F l) = (levelSlab l).map f) (ls : List Level) :
    ((ls.map F).map fun l => (levelSlab l).toList).reverse.flatten =
      ((ls.map fun l => (levelSlab l).toList).reverse.flatten).map f := by
  rw [List.map_flatten, List.map_reverse, List.map_map, List.map_map]
  refine congrArg _ (congrArg _ (List.map_congr_left fun l _ => ?_))
  simp only [Function.comp_apply, h]
  cases levelSlab l <;> rfl

namespace QTangleDecomposition

variable {X Y X' Y' : Type} {D : QTangleDecomposition (X ⊕ Y)} {A : QTangleDecomposition X}
  {B : QTangleDecomposition Y}

/-- The word of slabs of two diagrams side by side. -/
theorem IsBeside.slabWord_eq (h : D.IsBeside A B) :
    D.slabWord = B.slabWord.map (Slab.addLeft (boundarySigns A.bottom)) ++
      A.slabWord.map (Slab.addRight (boundarySigns B.top)) := by
  rw [slabWord, h.levels, besideLevels, List.map_append, List.reverse_append, List.flatten_append,
    flatten_levelSlab_map (levelSlab_onLeft _), flatten_levelSlab_map (levelSlab_onRight _)]
  rfl

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype X'] [DecidableEq X'] [Fintype Y'] [DecidableEq Y']
  {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}

/-- **The twisted integral of two diagrams side by side**, read on the disjoint union of the
skeletons. -/
theorem IsBeside.twisted_eq (h : D.IsBeside A B) (a : X → CompletedChordAlgebra R (Fin 1))
    (b : Y → CompletedChordAlgebra R (Fin 1)) (d : ℕ) :
    (completedChordsToJacobi R (Sum.elim A.closed B.closed)
        (singles (Sum.elim a b) * D.withNu Φ D.numMinima)).1 d =
      ∑ q ∈ Finset.antidiagonal d,
        besideClosed A.closed B.closed ((A.twisted Φ a).1 q.1) ((B.twisted Φ b).1 q.2) := by
  have hget : (Sum.getLeft? : X ⊕ Y → Option X) = Sum.elim some fun _ => none := by
    funext v; rcases v <;> rfl
  have hget' : (Sum.getRight? : X ⊕ Y → Option Y) = Sum.elim (fun _ => none) some := by
    funext v; rcases v <;> rfl
  have hperm : ((Finset.univ : Finset X).toList.map Sum.inl ++
      (Finset.univ : Finset Y).toList.map Sum.inr).Perm (Finset.univ : Finset (X ⊕ Y)).toList := by
    refine (List.perm_ext_iff_of_nodup ?_ (Finset.nodup_toList _)).mpr fun v => ?_
    · refine List.nodup_append.mpr ⟨(Finset.nodup_toList _).map Sum.inl_injective,
        (Finset.nodup_toList _).map Sum.inr_injective, ?_⟩
      intro u hu v hv
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp hu
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hv
      simp
    · rcases v with x | y <;> simp
  have hs : singles (Sum.elim a b) * D.withNu Φ D.numMinima =
      CompletedChordAlgebra.pull R (Sum.elim some fun _ => none)
          (singles a * A.withNu Φ A.numMinima) *
        CompletedChordAlgebra.pull R (Sum.elim (fun _ => none) some)
          (singles b * B.withNu Φ B.numMinima) := by
    rw [pull_singles_mul, h.numMinima_eq, h.withNu_eq, hget, hget']
    refine congrArg (· * _) ?_
    rw [singles]
    exact ((hperm.map _).prod_eq' (List.pairwise_of_forall_mem_list fun u hu w _ => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hu
      exact commute_completed_pull_single _ _ _)).symm
  rw [hs, completedChordsToJacobi_apply, GradedCompletion.component_mul, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← closeStrands_chordsToJacobi, CompletedChordAlgebra.component_pull,
    CompletedChordAlgebra.component_pull, chordsToJacobi_mul R (interval_or_asterisk fun _ => rfl),
    chordsToJacobi_pull_embed (Sum.inl_injective) (fun x y => by rcases x <;> simp [eq_comm]),
    chordsToJacobi_pull_embed (Sum.inr_injective) (fun x y => by rcases x <;> simp [eq_comm]),
    stack_joinSpace_comm, closeStrands_stack_embed, closeStrands_chordsToJacobi,
    closeStrands_chordsToJacobi, twisted, twisted, completedChordsToJacobi_apply,
    completedChordsToJacobi_apply]

/-- **Twisted values side by side.** -/
theorem TwistValue.beside {A' : QTangleDecomposition X'} {B' : QTangleDecomposition Y'}
    {D' : QTangleDecomposition (X' ⊕ Y')} {a : X → CompletedChordAlgebra R (Fin 1)}
    {b : Y → CompletedChordAlgebra R (Fin 1)} (h : D.IsBeside A B) (h' : D'.IsBeside A' B')
    (hA : TwistValue Φ a A A') (hB : TwistValue Φ b B B') :
    TwistValue Φ (Sum.elim a b) D D' := by
  obtain ⟨πA, mA, eA⟩ := hA.exists_matching
  obtain ⟨πB, mB, eB⟩ := hB.exists_matching
  have hshift : shiftPlace A = shiftPlace A' := by
    funext e
    simp only [shiftPlace, hA.top, hA.bottom]
  have hm : D.IsMatching D' (Equiv.sumCongr πA πB) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro (x | y)
      · simpa [h.closed, h'.closed] using mA.closed x
      · simpa [h.closed, h'.closed] using mB.closed y
    · rintro (x | y) hc <;> simp [h'.closed] at hc
      · simpa [h'.entryPlace_left hc, h.entryPlace_left ((mA.closed x).trans hc)]
          using mA.entry x hc
      · simpa [h'.entryPlace_right hc, h.entryPlace_right ((mB.closed y).trans hc), hshift]
          using congrArg (shiftPlace A') (mB.entry y hc)
    · rintro (x | y) hc <;> simp [h'.closed] at hc
      · simpa [h'.exitPlace_left hc, h.exitPlace_left ((mA.closed x).trans hc)]
          using mA.exit x hc
      · simpa [h'.exitPlace_right hc, h.exitPlace_right ((mB.closed y).trans hc), hshift]
          using congrArg (shiftPlace A') (mB.exit y hc)
  refine ⟨by rw [h.top, h'.top, hA.top, hB.top], by rw [h.bottom, h'.bottom, hA.bottom, hB.bottom],
    _, hm, fun d => ?_⟩
  suffices key : ∀ (cl : X ⊕ Y → Bool) (cl' : X' ⊕ Y' → Bool), cl = Sum.elim A.closed B.closed →
      cl' = Sum.elim A'.closed B'.closed → ∀ hj : IsJoining (skeletonKinds cl) (skeletonKinds cl')
        (fun v => [Equiv.sumCongr πA πB v]),
        (completedChordsToJacobi R cl' (D'.withNu Φ D'.numMinima)).1 d = TangleSpace.join R _ _ _ hj
          ((completedChordsToJacobi R cl
            (singles (Sum.elim a b) * D.withNu Φ D.numMinima)).1 d) from
    key D.closed D'.closed h.closed h'.closed hm.isJoining
  rintro cl cl' rfl rfl hj
  have h1 : (completedChordsToJacobi R (Sum.elim A'.closed B'.closed)
      (D'.withNu Φ D'.numMinima)).1 d = ∑ q ∈ Finset.antidiagonal d, besideClosed A'.closed B'.closed
        ((A'.integral Φ).1 q.1) ((B'.integral Φ).1 q.2) := by
    have := h'.twisted_eq (Φ := Φ) 1 1 d
    rwa [show Sum.elim (1 : X' → CompletedChordAlgebra R (Fin 1)) 1 = 1 by
      funext v; rcases v <;> rfl, singles_one, one_mul, twisted_one, twisted_one] at this
  rw [h1, h.twisted_eq, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have e : sumPieces (fun x => [πA x]) (fun y => [πB y]) =
      fun v => [Equiv.sumCongr πA πB v] := by
    funext v
    rcases v with x | y <;> rfl
  have hsum : IsJoining (skeletonKinds (Sum.elim A.closed B.closed))
      (skeletonKinds (Sum.elim A'.closed B'.closed))
      (sumPieces (fun x => [πA x]) fun y => [πB y]) := e ▸ hj
  have hjoin : ∀ c (hc : IsJoining (skeletonKinds (Sum.elim A.closed B.closed))
      (skeletonKinds (Sum.elim A'.closed B'.closed)) c),
      c = (fun v => [Equiv.sumCongr πA πB v]) →
        TangleSpace.join R _ _ c hc = TangleSpace.join R _ _ _ hj := by
    rintro c hc rfl
    rfl
  rw [eA, eB, besideClosed_joinSpace mA.isJoining mB.isJoining hsum, hjoin _ _ e]

/-- **Diagrams with the same values side by side have the same value.** -/
theorem SameValue.beside {A' : QTangleDecomposition X'} {B' : QTangleDecomposition Y'}
    {D' : QTangleDecomposition (X' ⊕ Y')} (h : D.IsBeside A B) (h' : D'.IsBeside A' B')
    (hA : SameValue Φ A A') (hB : SameValue Φ B B') : SameValue Φ D D' := by
  have e := hA.twistValue.beside h h' hB.twistValue
  rw [show Sum.elim (1 : X → CompletedChordAlgebra R (Fin 1)) 1 = 1 by
    funext v; rcases v <;> rfl] at e
  exact e.sameValue

end QTangleDecomposition

end FiniteTypeFoundations

end
