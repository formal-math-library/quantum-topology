/-
Horizontal chord diagrams as products of chords, and the diagrams of a free group.
-/
import Canon.Lemmas.Checks.ChordDiagram.Horizontal

/-!
# Products of horizontal chords

By a deformation the chords of a horizontal chord diagram get different heights. Then the diagram is
the product of its chords, the top one first. The diagrams on `j + 1` strands all of whose chords
have an end on the last strand form the algebra of a free group on `j` letters; the maps
`strandFree` add strands without chords on the right.

## Main results

* `Checks.HorizontalChords.exists_isLevelled`: diagrams with chords on different levels suffice.
* `Checks.HorizontalChords.exists_algEquiv_ofWord`: such a diagram is the product of its chords.
* `Checks.HorizontalChords.exists_algEquiv_strandFree`: the maps `strandFree` add strands.
-/

open ChordDiagram ChordDiagram.HorizontalChordDiagram

namespace Checks.HorizontalChords

variable {n : ℕ}

/-- The chords of the diagram `D` are on different levels, and `l` lists them from the top. -/
def IsLevelled (D : HorizontalChordDiagram n) (l : List (Fin D.numChords)) : Prop :=
  l.Nodup ∧ (∀ a, a ∈ l) ∧ l.Pairwise fun a b => D.height b < D.height a

/-- The chords of a horizontal chord diagram can be moved to different heights. -/
theorem exists_isLevelled (D : HorizontalChordDiagram n) :
    ∃ (E : HorizontalChordDiagram n) (l : List (Fin E.numChords)),
      D.IsEquivalent E ∧ IsLevelled E l := by
  obtain ⟨w, hw⟩ := exists_isEquivalent_ofWord D
  exact ⟨_, List.finRange _, hw, List.nodup_finRange _, List.mem_finRange,
    (List.pairwise_lt_finRange _).imp fun h => height_ofWord_lt_iff.2 h⟩

/-- The isomorphism between the algebra of drawn diagrams and the presented algebra, with its
values on all diagrams whose chords are on different levels: such a diagram goes to the product
`ofWord` of its chords, the top one first. -/
theorem exists_algEquiv_ofWord (k : Type*) [CommRing k] (n : ℕ) :
    ∃ e : RingQuot (FourTerm k n) ≃ₐ[k] HorizontalAlgebra k n,
      ∀ (D : HorizontalChordDiagram n) (l : List (Fin D.numChords)), IsLevelled D l →
        e (RingQuot.mkAlgHom k _ (MonoidAlgebra.of k _ (Class.mk D))) =
          HorizontalAlgebra.ofWord k (l.map D.strands) := by
  obtain ⟨e, he⟩ := exists_algEquiv k n
  refine ⟨e, fun D l ⟨hl, hmem, ho⟩ => ?_⟩
  have hD : Class.mk D = Class.mk (ofWord (l.map D.strands)) := by
    refine Class.mk_eq_mk_iff.2 (isEquivalent_ofWord_map (Equiv.refl _) hl hmem (ho.imp ?_))
    exact fun h _ => h
  rw [hD]
  generalize l.map D.strands = w
  induction w with
  | nil => rw [HorizontalAlgebra.ofWord_nil, ← Class.one_eq, map_one, map_one, map_one]
  | cons c w ih =>
    obtain ⟨i, j, h, rfl⟩ := c.exists_eq_mk
    rw [HorizontalAlgebra.ofWord_cons, Class.mk_ofWord_cons, map_mul, map_mul, map_mul, ih,
      he i j h (ofWord [Chord.mk i j h]) rfl fun a => by
        obtain rfl : a = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        rfl]
    rfl

/-- The diagram `D` with further strands, without chords on them, on the right. -/
def addStrands {m : ℕ} (h : m ≤ n) (D : HorizontalChordDiagram m) : HorizontalChordDiagram n where
  numChords := D.numChords
  strands a := ⟨(D.strands a).1.map (Fin.castLE h),
    fun hd => (D.strands a).2 ((Sym2.isDiag_map (Fin.castLE_injective h)).1 hd)⟩
  height := D.height
  isSeparated := by
    refine ⟨D.isSeparated.1, fun a b hne ⟨i, hi, hi'⟩ => D.isSeparated.2 a b hne ?_⟩
    obtain ⟨x, hx, rfl⟩ := Sym2.mem_map.1 hi
    obtain ⟨y, hy, hxy⟩ := Sym2.mem_map.1 hi'
    exact ⟨x, hx, Fin.castLE_injective h hxy ▸ hy⟩

/-- **The diagrams of a free group inside the horizontal chord diagrams.** Let `D` be a diagram on
`j + 1` strands all of whose chords have one end on the last strand, the other end of the chord `a`
being on the strand `f a`. It stands for the monomial of the letters `f a`, read from the top.
The map `strandFree` takes this monomial to `D` with strands without chords added on the right, and
it is injective. -/
theorem exists_algEquiv_strandFree (k : Type*) [CommRing k] {n : ℕ} (j : Fin n) :
    Function.Injective (HorizontalAlgebra.strandFree k j) ∧
    ∃ e : RingQuot (FourTerm k n) ≃ₐ[k] HorizontalAlgebra k n,
      ∀ (D : HorizontalChordDiagram (j + 1)) (l : List (Fin D.numChords))
        (f : Fin D.numChords → Fin j), IsLevelled D l →
        (∀ a, (D.strands a).1 = s((f a).castSucc, Fin.last j)) →
        e (RingQuot.mkAlgHom k _ (MonoidAlgebra.of k _ (Class.mk (addStrands j.isLt D)))) =
          HorizontalAlgebra.strandFree k j (l.map fun a => FreeAlgebra.ι k (f a)).prod := by
  obtain ⟨e, he⟩ := exists_algEquiv_ofWord k n
  refine ⟨HorizontalAlgebra.strandFree_injective j, e, fun D l f hl hf => ?_⟩
  have hs : ∀ a, (addStrands j.isLt D).strands a =
      Chord.mk (Fin.castLE j.isLt.le (f a)) j (Fin.ne_of_lt (Fin.lt_def.mpr (f a).isLt)) :=
    fun a => Subtype.ext (congrArg (Sym2.map (Fin.castLE j.isLt)) (hf a))
  rw [map_list_prod, List.map_map]
  refine (he (addStrands j.isLt D) l hl).trans (congrArg List.prod ((List.map_map ..).trans
    (List.map_congr_left fun a _ => ?_)))
  exact (congrArg _ (hs a)).trans (HorizontalAlgebra.strandFree_ι k j (f a)).symm

end Checks.HorizontalChords
