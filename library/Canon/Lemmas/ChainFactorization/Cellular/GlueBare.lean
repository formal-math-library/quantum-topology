/-
Inserting the markers of a glued annulus when one of the two circles is bare.
-/
import Canon.Lemmas.ChainFactorization.Cellular.GlueFactor

/-!
# Gluing along bare annuli and bare circles

An annulus with only the slot at its marked point renames the slot of the incoming boundary glued
to it; a circle that runs only along an annulus hands the whole word of the glued annulus over to
that annulus.

* `ChainFactorization.CellList.insertAnnulus_single`: the first case.
* `ChainFactorization.CellList.insertAnnulus_bare_circle`: the second case.
-/

universe u

namespace ChainFactorization

/-- Nothing is distributed in a single way. -/
theorem distributions_nil {E : Type*} (room : List Bool) :
    distributions room ([] : List E) = [room.map fun _ => []] := by
  induction room with
  | nil => rfl
  | cons b room ih => cases b <;> simp [distributions, ih]

/-- A single room takes everything. -/
theorem distributions_single {E : Type*} (r : List E) : distributions [true] r = [[r]] := by
  have h : ∀ i ∈ List.range r.length,
      (distributions [] (r.drop i)).map (r.take i :: ·) = ([] : List (List (List E))) := by
    intro i hi
    rw [List.mem_range] at hi
    obtain ⟨a, b, hab⟩ := List.exists_cons_of_ne_nil (fun e : r.drop i = [] => by
      have := congrArg List.length e
      simp only [List.length_drop, List.length_nil] at this
      omega)
    simp [hab, distributions]
  simp only [distributions, List.range_succ, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.drop_length, List.take_length]
  rw [List.flatMap_eq_nil_iff.2 h]
  rfl

/-- Inserting nothing anywhere changes nothing. -/
theorem foldr_insertAfter_nil {L : Type u} {W CI OI OO : Type} (d : ℤ) (xs : List ℕ) (e : ℤ)
    (g : List (CellItem L W CI OI OO)) :
    ((xs.zip (xs.map fun _ => ([] : List (ℕ × Option L)))).foldr
        (fun b acc => let r := insertAfter d b.1 b.2 acc.2; (acc.1 + r.1, r.2))
      (e, g)) = (e, g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.foldr_cons, ih, insertAfter_nil, add_zero]

/-- Without inserted slots every corner keeps the brane at the start. -/
theorem cornerLabels_nil {L : Type u} (cur : Option L) (xs : List ℕ) :
    cornerLabels cur (xs.zip (xs.map fun _ => ([] : List (ℕ × Option L)))) =
      xs.map fun x => (x, cur) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.zip_cons_cons, cornerLabels, List.getLast?_nil,
      Option.map_none, Option.getD_none, ih]

/-- Lookup in a list with constant values. -/
theorem lookup_map_const {B : Type*} (xs : List ℕ) (v : B) (x : ℕ) :
    (xs.map fun y => (y, v)).lookup x = if x ∈ xs then some v else none := by
  induction xs with
  | nil => rfl
  | cons y xs ih =>
    by_cases h : x = y
    · subst h; simp
    · simp [List.lookup_cons, beq_eq_false_iff_ne.2 h, ih, h]

namespace CellList

open CellItem

variable {L : Type u} {α β γ : OpenClosedBoundary L}

/-- An annulus with only the slot at its marked point gives that slot to the incoming boundary
glued to it, which goes. -/
theorem insertAnnulus_single (d : ℤ) (g₀ : List (PairItem α β γ)) (c : Fin β.numClosed)
    (g : List (PairItem α β γ)) (s t : ℕ)
    (hs : (g₀.filterMap closedInIndex).lookup (.inr c) = some s)
    (hlab : ∀ x ∈ g, ∀ z ∈ x.word, z.1 ∈ circleCorners g₀ s → z.2 = none) :
    insertAnnulus d g₀ c [(t, none)] g =
      [(0, (g.filter fun x => (x.closedInIndex.map Prod.fst) != some (.inr c)).map
        (modifyWord (List.map (Prod.map (fun v => if v = s then t else v) id))))] := by
  unfold insertAnnulus
  simp only [hs, distributions_nil, List.map_cons, List.map_nil, List.map_map]
  simp only [Function.comp_def]
  simp only [foldr_insertAfter_nil, cornerLabels_nil, lookup_map_const]
  refine congrArg (fun l => [((0 : ℤ), l)]) (List.map_congr_left fun x hx => ?_)
  obtain ⟨hx, -⟩ := List.mem_filter.1 hx
  rw [modifyWord_eq_const, modifyWord_eq_const x (List.map _)]
  congr 1
  funext _
  refine List.map_congr_left fun z hz => ?_
  by_cases hc : z.1 ∈ circleCorners g₀ s
  · obtain ⟨a, la⟩ := z
    obtain rfl : la = none := hlab x hx _ hz hc
    simp [hc]
  · have hne : z.1 ≠ s := fun he => hc (he ▸ List.mem_cons_self)
    simp [hc, hne, Prod.map]

/-- A circle that runs only along an annulus with one slot gives this annulus the word of the
glued one. -/
theorem insertAnnulus_bare_circle (d : ℤ) (g₀ : List (PairItem α β γ)) (c : Fin β.numClosed)
    (c' : Fin γ.numClosed ⊕ Fin β.numClosed) (A B : List (PairItem α β γ)) (s : ℕ) (ls : Option L)
    (first : ℕ × Option L) (rest : List (ℕ × Option L))
    (hs : (g₀.filterMap closedInIndex).lookup (.inr c) = some s)
    (hcorners : circleCorners g₀ s = [s])
    (hroom : (g₀.any fun y => y.isStable && y.word.any fun z => z.1 = s) = true)
    (hA : ∀ x ∈ A ++ B, s ∉ x.word.map Prod.fst) (hrest : s ∉ rest.map Prod.fst) :
    insertAnnulus d g₀ c (first :: rest) (A ++ annulus c' [(s, ls)] :: B) =
      [((rest.length : ℤ) * itemsDegree d A + rest.length,
        (A ++ annulus c' (first :: rest) :: B).filter fun x =>
          (x.closedInIndex.map Prod.fst) != some (.inr c))] := by
  unfold insertAnnulus
  simp only [hs, hcorners, List.map_cons, List.map_nil, hroom, distributions_single,
    List.zip_cons_cons, List.zip_nil_left, List.foldr_cons, List.foldr_nil]
  have hins := insertAfter_append_right d rest (x := s) (g := A)
    (g' := annulus c' [(s, ls)] :: B) fun y hy => hA y (List.mem_append_left _ hy)
  rw [insertAfter_cons_split d rest _ (y := annulus c' [(s, ls)]) (a := []) (c := []) (l := ls)
    rfl (by simp)] at hins
  simp only [hins, modifyWord, List.nil_append, List.append_nil]
  have hlb : cornerLabels first.2 [(s, rest)] = [(s, first.2)] := rfl
  simp only [hlb]
  refine congrArg (fun l => [l]) (Prod.ext ?_ ?_)
  · simp
  · dsimp only
    rw [List.filter_append, List.filter_append, List.map_append]
    have hfix : ∀ (g : List (PairItem α β γ)), (∀ x ∈ g, s ∉ x.word.map Prod.fst) →
        (g.filter fun x => (x.closedInIndex.map Prod.fst) != some (.inr c)).map
            (modifyWord (List.map fun z => match List.lookup z.1 [(s, first.2)] with
              | some l => (if z.1 = s then first.1 else z.1, l)
              | none => z)) =
          g.filter fun x => (x.closedInIndex.map Prod.fst) != some (.inr c) := by
      intro g hg
      refine (List.map_congr_left fun x hx => ?_).trans (List.map_id _)
      rw [modifyWord_eq_const]
      have : x.word.map (fun z => match List.lookup z.1 [(s, first.2)] with
              | some l => (if z.1 = s then first.1 else z.1, l)
              | none => z) = x.word := by
        refine (List.map_congr_left fun z hz => ?_).trans (List.map_id _)
        have hne : z.1 ≠ s := fun he => hg x (List.mem_filter.1 hx).1
          (List.mem_map.2 ⟨z, hz, he⟩)
        simp [List.lookup_cons, beq_eq_false_iff_ne.2 hne]
      rw [this]
      cases x <;> rfl
    refine congrArg₂ (· ++ ·) (hfix A fun x hx => hA x (List.mem_append_left _ hx)) ?_
    rw [List.filter_cons_of_pos (by simp [closedInIndex, bne_some_inr]),
      List.filter_cons_of_pos (by simp [closedInIndex, bne_some_inr]), List.map_cons]
    refine congrArg₂ List.cons ?_ (hfix B fun x hx => hA x (List.mem_append_right _ hx))
    simp only [modifyWord, List.map_cons, List.lookup_cons, beq_self_eq_true, if_pos]
    refine congrArg (fun w => annulus c' (first :: w))
      ((List.map_congr_left fun z hz => ?_).trans (List.map_id _))
    have hne : z.1 ≠ s := fun he => hrest (List.mem_map.2 ⟨z, hz, he⟩)
    simp [beq_eq_false_iff_ne.2 hne]

end CellList

end ChainFactorization
