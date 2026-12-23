/-
Sliced diagrams whose strands are replaced by parallel strands.
-/
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.ClosureSide
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BraidLine.Cable

/-!
# Cables of sliced diagrams

Every strand `a` of a sliced diagram is replaced by parallel strands `D a`.  Minima and maxima
become nested minima and maxima, and crossings become grids of crossings.

## Main definitions

* `Canon.SlicedTangle.Slice.cable`: the slices that replace a slice.

## Main results

* `Canon.SlicedTangle.flatMap_cable_rightClosure`: the cable of a closed word.
* `Canon.SlicedTangle.wordIsotopic_blockWord`: the cable of a word of crossings is the word in which
  the letters are replaced by grids.
-/

namespace Canon.SlicedTangle

variable {κ : Type} (D : TangleEnd κ → List (TangleEnd κ))

/-- The slices that replace an elementary tangle when every strand `a` becomes the strands `D a`. -/
def Generator.cable : Generator κ (NoCoupon κ) → List (Slice κ (NoCoupon κ))
  | .crossing a b o => braidWord o (D a) (D b)
  | .cup a => cupsWord (D a)
  | .cap a => capsWord (D a)
  | .coupon box => nomatch box

/-- The slices that replace a slice when every strand `a` becomes the strands `D a`. -/
def Slice.cable (x : Slice κ (NoCoupon κ)) : List (Slice κ (NoCoupon κ)) :=
  (x.gen.cable D).map (Slice.whisker · (x.left.flatMap D) (x.right.flatMap D))

theorem Slice.cable_whisker (x : Slice κ (NoCoupon κ)) (l r : List (TangleEnd κ)) :
    (x.whisker l r).cable D = (x.cable D).map (Slice.whisker · (l.flatMap D) (r.flatMap D)) := by
  simp [Slice.cable, Slice.whisker, Function.comp_def]

theorem flatMap_cable_whisker (w : List (Slice κ (NoCoupon κ))) (l r : List (TangleEnd κ)) :
    (w.map (Slice.whisker · l r)).flatMap (Slice.cable D) =
      (w.flatMap (Slice.cable D)).map (Slice.whisker · (l.flatMap D) (r.flatMap D)) := by
  rw [List.flatMap_map, List.map_flatMap]
  exact congrArg (w.flatMap ·) (funext fun x => x.cable_whisker D l r)

variable {D} (hD : ∀ a, D a.flip = dualEnds (D a))
include hD

theorem dualEnds_flatMap (s : List (TangleEnd κ)) :
    (dualEnds s).flatMap D = dualEnds (s.flatMap D) := by
  induction s with
  | nil => rfl
  | cons a s ih => simp [ih, hD]

theorem flatMap_cable_cupsWord (s : List (TangleEnd κ)) :
    (cupsWord s).flatMap (Slice.cable D) = cupsWord (s.flatMap D) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [List.flatMap_cons (xs := s), cupsWord_append, cupsWord, List.flatMap_cons,
      flatMap_cable_whisker, ih]
    simp [Slice.cable, Generator.cable, hD]

theorem flatMap_cable_capsWord (s : List (TangleEnd κ)) :
    (capsWord s).flatMap (Slice.cable D) = capsWord (s.flatMap D) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [List.flatMap_cons (xs := s), capsWord_append, capsWord, List.flatMap_append,
      flatMap_cable_whisker, ih]
    simp [Slice.cable, Generator.cable, hD]

/-- The cable of a closed word is the closed cable. -/
theorem flatMap_cable_rightClosure (s : List (TangleEnd κ)) (w : List (Slice κ (NoCoupon κ))) :
    (rightClosure s w).flatMap (Slice.cable D) =
      rightClosure (s.flatMap D) (w.flatMap (Slice.cable D)) := by
  simp only [rightClosure, List.flatMap_append, flatMap_cable_cupsWord hD,
    flatMap_cable_capsWord hD, flatMap_cable_whisker, dualEnds_flatMap hD, List.flatMap_nil]

/-- The cable of a word between two lines joins the cables of the lines. -/
theorem IsPath.cable : ∀ {s t : List (TangleEnd κ)} {w : List (Slice κ (NoCoupon κ))},
    IsPath s w t → IsPath (s.flatMap D) (w.flatMap (Slice.cable D)) (t.flatMap D)
  | _, _, [], h => congrArg (List.flatMap D) h
  | _, _, ⟨l, g, r⟩ :: w, ⟨h, h'⟩ => by
    subst h
    refine IsPath.append ?_ (IsPath.cable h')
    have key : IsPath (g.src.flatMap D) (g.cable D) (g.tgt.flatMap D) := by
      cases g with
      | crossing a b o =>
        simpa [Generator.src, Generator.tgt, Generator.cable] using isPath_braidWord o (D a) (D b)
      | cup a =>
        simpa [Generator.src, Generator.tgt, Generator.cable, hD] using isPath_cupsWord (D a)
      | cap a =>
        simpa [Generator.src, Generator.tgt, Generator.cable, hD] using isPath_capsWord (D a)
      | coupon box => exact nomatch box
    simpa [Slice.cable, Slice.src, Slice.tgt] using key.whisker (l.flatMap D) (r.flatMap D)

omit hD

open BraidLine in
/-- **The cable of a word of crossings** is the word with grids in the place of its letters. -/
theorem wordIsotopic_blockWord : ∀ (L : List (TangleEnd κ)) (v : List (ℕ × Bool)),
    (∀ y ∈ v, y.1 + 1 < L.length) →
      WordIsotopic (L.flatMap D) ((natEnds L v).flatMap D)
          ((natSlices L v).flatMap (Slice.cable D)) (natSlices (L.flatMap D) (blockWord D L v)) ∧
        natEnds (L.flatMap D) (blockWord D L v) = (natEnds L v).flatMap D
  | L, [], _ => ⟨.refl rfl, rfl⟩
  | L, (i, o) :: v, h => by
    obtain ⟨l, a, b, r, rfl, rfl⟩ := exists_split L i (h _ List.mem_cons_self)
    obtain ⟨ih, ih'⟩ := wordIsotopic_blockWord (l ++ b :: a :: r) v
      (by simpa using fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hdrop : (l ++ a :: b :: r).drop l.length = a :: b :: r := List.drop_left
    have htake : (l ++ a :: b :: r).take l.length = l := List.take_left
    obtain ⟨g₁, g₂⟩ := natSlices_window (Coupon := NoCoupon κ) (l.flatMap D) (D a ++ D b)
      (r.flatMap D) ((revGrid (D b).length (D a).length).map (·, o)) (by
        intro y hy
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
        simpa [add_comm] using add_two_le_of_mem_revGrid hi)
    obtain ⟨k₁, k₂⟩ := wordIsotopic_revGrid (Coupon := NoCoupon κ) o (D a) (D b)
    have hw : blockWord D (l ++ a :: b :: r) ((l.length, o) :: v) =
        ((revGrid (D b).length (D a).length).map (·, o)).map
          (Prod.map ((l.flatMap D).length + ·) _root_.id) ++ blockWord D (l ++ b :: a :: r) v := by
      rw [blockWord, swapAt_split, htake]
      simp [List.getD_eq_getElem?_getD]
    have hs : (l ++ a :: b :: r).flatMap D = l.flatMap D ++ ((D a ++ D b) ++ r.flatMap D) := by
      simp
    have ht : (l ++ b :: a :: r).flatMap D = l.flatMap D ++ ((D b ++ D a) ++ r.flatMap D) := by
      simp
    rw [k₂] at g₂
    rw [hw, natSlices_append, natEnds_append, hs, g₁, g₂, ← ht]
    simp only [natSlices, natEnds, hdrop, htake, List.flatMap_cons]
    refine ⟨?_, ih'⟩
    exact ((k₁.symm.whisker (l.flatMap D) (r.flatMap D)).cast rfl ht.symm).append ih

end Canon.SlicedTangle
