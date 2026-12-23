/-
Liftings and four-term classes of chord diagrams on strands.
-/
import Canon.Lemmas.StrandChord.ColourWeight
import Canon.Lemmas.StrandChord.Lifts

/-!
# Chord diagrams on strands: the number of liftings and two diagrams with two chords

A lifting of a chord diagram `D` along a map `f` of strands chooses, for every end point of `D`, a
strand over the strand of this end point.  So the number of liftings is the product, over the
strands `i` of `D`, of the powers `n ^ k`, where `n` strands lie over `i` and `D` has `k` end points
on `i`.

On two strands, two chords that join the strands are either parallel or cross each other.  The
four-term relations do not identify these two diagrams, although one arises from the other when the
end points on one of the strands are moved along the circle that closes this strand.

## Main results

* `Checks.StrandDiagrams.card_lifts`: the number of liftings of a diagram.
* `Checks.StrandDiagrams.of_ladder_ne_of_crossed`: parallel and crossing chords on two strands have
  different classes in the algebra of chord diagrams.
-/

open StrandChord StrandChord.Diagram

namespace Checks.StrandDiagrams

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype κ]

/-- The number of sets of chords which lie over a valid set of chords is the product, over the end
points, of the number of strands over the strand of the end point. -/
theorem card_rawLifts (f : κ → Option ι) {T : Finset (Sym2 (ι × ℕ))} (hT : Raw.IsValid T) :
    (rawLifts f T).card =
      ∏ x ∈ Raw.points T, (Finset.univ.filter fun a => f a = some x.1).card := by
  induction T using Finset.induction_on with
  | empty => simp [rawLifts_empty]
  | insert c T hc ih =>
    have hT' : Raw.IsValid T :=
      ⟨fun d hd => hT.1 d (Finset.mem_insert_of_mem hd), fun d hd d' hd' =>
        hT.2 d (Finset.mem_insert_of_mem hd) d' (Finset.mem_insert_of_mem hd')⟩
    induction c using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := fun h => hT.1 _ (Finset.mem_insert_self _ _) (by simp [h])
      have hdisj : Disjoint ({u, v} : Finset (ι × ℕ)) (Raw.points T) := by
        rw [Finset.disjoint_left]
        intro x hx hx'
        obtain ⟨d, hd, hxd⟩ := Raw.mem_points.mp hx'
        have hxc : x ∈ s(u, v) := by simpa using hx
        have := hT.eq_of_mem (Finset.mem_insert_of_mem hd) (Finset.mem_insert_self _ _) hxd hxc
        exact hc (this ▸ hd)
      have h := sum_rawLifts_union f (X := {s(u, v)}) (Y := T)
        (Finset.disjoint_singleton_left.mpr hc) fun _ => 1
      rw [sum_rawLifts_singleton f huv] at h
      rw [Finset.insert_eq, Raw.points_union, Raw.points_singleton, Finset.prod_union hdisj,
        Finset.prod_pair huv, ← ih hT', Finset.card_eq_sum_ones, h]
      simp [mul_assoc]

/-- A chord diagram has as many liftings as there are ways to choose, for every end point, a strand
over the strand of this end point. -/
theorem card_lifts [Fintype ι] (f : κ → Option ι) (D : Diagram ι) :
    (lifts f D).card = ∏ i, (Finset.univ.filter fun a => f a = some i).card ^ D.count i := by
  unfold lifts
  rw [Multiset.card_map]
  refine (card_rawLifts f D.isValid_chords).trans ?_
  rw [← Finset.prod_fiberwise_of_maps_to (s := Raw.points D.chords) (t := Finset.univ)
    (g := Prod.fst) fun _ _ => Finset.mem_univ _]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold count
  rw [← Finset.prod_const]
  exact Finset.prod_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]

/-- The diagram on two strands with two parallel chords between the strands. -/
def ladder : Diagram (Fin 2) :=
  chord 0 1 * chord 0 1

/-- The diagram on two strands with two chords between the strands that cross each other. -/
def crossed : Diagram (Fin 2) :=
  ofRaw {s((0, 0), (1, 1)), s((0, 1), (1, 0))}

/-- Two parallel chords between two strands and two crossing chords between them have different
classes modulo the four-term relations. -/
theorem of_ladder_ne_of_crossed (R : Type*) [CommRing R] [Nontrivial R] :
    ChordAlgebra.of R (Fin 2) ladder ≠ ChordAlgebra.of R (Fin 2) crossed := by
  have v1 : colourWeight ![false, true] ![false, true] ladder = 1 := by
    rw [colourWeight_eq_of_toFinset _ _ ladder [s((0, 0), (1, 0)), s((0, 1), (1, 1))] (by decide)
      (by decide)]
    decide
  have v2 : colourWeight ![false, true] ![false, true] crossed = 0 := by
    rw [colourWeight_eq_of_toFinset _ _ crossed [s((0, 0), (1, 1)), s((0, 1), (1, 0))] (by decide)
      (by decide)]
    decide
  intro h
  have h1 := congrArg (ChordAlgebra.colourFunctional R ![false, true] ![false, true]) h
  rw [ChordAlgebra.colourFunctional_of, ChordAlgebra.colourFunctional_of, v1, v2] at h1
  simp at h1

end Checks.StrandDiagrams
