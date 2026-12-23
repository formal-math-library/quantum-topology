/-
Tangles with standard ends and prescribed writhes.
-/
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.LabelledWrithe
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.LabelledWord
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.StandardRealised
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.ClosedRelabel
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Whisker

/-!
# Prescribed writhes

A labelled word with one cup for each top arc and each circle, and no cup for the bottom arcs, is
the word of a diagram with one component for each label.  Self crossings next to the cups and caps
and pure words between them give such a word any symmetric matrix of crossings, so every symmetric
integer matrix gives the writhes of a tangle with standard ends.

## Main results

* `FiniteTypeFoundations.QTangleDecomposition.compAt_of_labelAt`: labels decide the components.
* `FiniteTypeFoundations.exists_standardEnds_of_readWord`: a read word is that of a tangle.
* `FiniteTypeFoundations.HasReading.exists_standardEnds`, `exists_hasWrithe`.
-/

open Kontsevich Diagram TangleB
open Autonomous.WordCat (Slab IsPath)

noncomputable section

namespace FiniteTypeFoundations

namespace QTangleDecomposition

variable {X κ : Type} [DecidableEq κ] (D : QTangleDecomposition X) {bot new top : List κ}
  {acc : List (ℤ × κ × κ)}

/-- In a reading with different labels for the cups, none at the bottom, the points of a cup
label are on one component, every other point is on the component of a bottom point, and every
cup label is met. -/
theorem compAt_of_labelAt (hread : readWord D.slabWord bot new = some (top, [], acc))
    (hnew : new.Nodup) (hdisj : ∀ u ∈ bot, u ∉ new)
    (hlen : bot.length = (D.cutSigns D.levels.length).length) :
    (∀ s ∈ QTangle.points D.top D.levels, ∃ u, D.labelAt bot new s = some u ∧
      (u ∉ new → ∃ q, (D.levels.length, q) ∈ QTangle.points D.top D.levels ∧
        D.compAt (D.levels.length, q) = D.compAt s) ∧
      (u ∈ new → ∀ t ∈ QTangle.points D.top D.levels, D.labelAt bot new t = some u →
        D.compAt t = D.compAt s)) ∧
      ∀ u ∈ new, ∃ s ∈ QTangle.points D.top D.levels, D.labelAt bot new s = some u := by
  let P := fun j s => s ∈ QTangle.points D.top D.levels ∧ j ≤ s.1
  suffices key : ∀ j ≤ D.levels.length, ∀ ns m a, D.readBelow bot new j = some (ns, m, a) →
      m.Nodup ∧ (∀ u ∈ m, u ∈ new) ∧
      (∀ s, P j s → ∃ u, D.labelAt bot new s = some u ∧ u ∉ m ∧
        (u ∉ new → ∃ q, (D.levels.length, q) ∈ QTangle.points D.top D.levels ∧
          D.compAt (D.levels.length, q) = D.compAt s) ∧
        (u ∈ new → ∀ t, P j t → D.labelAt bot new t = some u → D.compAt t = D.compAt s)) ∧
      ∀ u ∈ new, u ∉ m → ∃ s, P j s ∧ D.labelAt bot new s = some u by
    obtain ⟨-, -, h3, h4⟩ := key 0 (Nat.zero_le _) top [] acc
      (by rw [readBelow, slabsBelow_zero, hread])
    refine ⟨fun s hs => ?_, fun u hu => ?_⟩
    · obtain ⟨u, h, -, ha, hb⟩ := h3 s ⟨hs, Nat.zero_le _⟩
      exact ⟨u, h, ha, fun hu t ht => hb hu t ⟨ht, Nat.zero_le _⟩⟩
    · obtain ⟨s, hs, h⟩ := h4 u hu (List.not_mem_nil)
      exact ⟨s, hs.1, h⟩
  intro j hj
  induction hn : D.levels.length - j generalizing j with
  | zero =>
    obtain rfl : j = D.levels.length := by omega
    intro ns m a h
    rw [readBelow, slabsBelow_length] at h
    simp only [readWord, List.foldl_nil, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, -⟩ := h
    refine ⟨hnew, fun u h => h, ?_, fun u h h' => absurd h h'⟩
    rintro ⟨k, p⟩ ⟨hs, hk⟩
    obtain rfl : k = D.levels.length := le_antisymm (QTangle.mem_points.1 hs).1 hk
    have hp : p < bot.length := by
      rw [hlen, cutSigns, List.length_map]
      exact (QTangle.mem_points.1 hs).2
    have hb : bot[p] ∉ new := hdisj _ (List.getElem_mem hp)
    refine ⟨bot[p], ?_, hb, fun _ => ⟨p, hs, rfl⟩, fun h => absurd h hb⟩
    simp [labelAt, readBelow, slabsBelow_length, readWord, hp]
  | succ n ih =>
    have hj' : j < D.levels.length := by omega
    intro ns' m' a' hy
    obtain ⟨ns, m, a, ns₁, m₁, a₁, hx, hy', hstep⟩ := D.readBelow_step hread hj'
    obtain ⟨rfl, rfl, rfl⟩ : ns₁ = ns' ∧ m₁ = m' ∧ a₁ = a' := by
      rw [hy] at hy'
      simpa [eq_comm] using hy'
    obtain ⟨hm, hsub, hall, hex⟩ := ih (j + 1) hj' (by omega) ns m a hx
    have step : (∃ u i, (∀ p, D.levels[j].shape.IsCupEnd p ↔ p = i ∨ p = i + 1) ∧ m = u :: m₁ ∧
        i + 1 < D.levels[j].shape.above.length ∧
        D.compAt (j, i + 1) = D.compAt (j, i) ∧ D.labelAt bot new (j, i) = some u ∧
        D.labelAt bot new (j, i + 1) = some u) ∨
        (∀ p, ¬D.levels[j].shape.IsCupEnd p) ∧ m₁ = m := by
      revert hstep
      induction hsh : D.levels[j].shape using Level.Shape.kind_cases with
      | crossing =>
        rintro ⟨-, -, -, -, -, -, -, h⟩
        exact Or.inr ⟨fun p => by simp [Level.Shape.IsCupEnd], h⟩
      | cap =>
        rintro ⟨-, -, -, -, -, -, h⟩
        exact Or.inr ⟨fun p => by simp [Level.Shape.IsCupEnd], h⟩
      | move =>
        rintro ⟨-, -, h⟩
        exact Or.inr ⟨fun p => by simp [Level.Shape.IsCupEnd], h⟩
      | @cup t i hi =>
        rintro ⟨u, hle, hns, -, h⟩
        have hw := (Level.Shape.width_cup t i hi).1
        have hi' : i < t.length := hi
        have he := D.compAt_exitPoint hj' (e := (true, i))
          (by rw [Level.Shape.simpleEnds_row.1, hsh]; show i < _; omega)
        rw [hsh, (Level.Shape.simpleThrough_row_cup t i).1] at he
        exact Or.inl ⟨u, i, fun p => by simp [Level.Shape.IsCupEnd], h, by omega, he,
          by simp [labelAt, hy, hns, getElem?_take_append _ hle],
          by simp [labelAt, hy, hns, getElem?_take_append _ hle]⟩
    have down : ∀ s, P j s → (s.1 = j ∧ D.levels[j].shape.IsCupEnd s.2) ∨ ∃ s', P (j + 1) s' ∧
        D.compAt s' = D.compAt s ∧ D.labelAt bot new s' = D.labelAt bot new s := by
      rintro ⟨k, p⟩ ⟨hs, hk⟩
      rcases Nat.eq_or_lt_of_le hk with hk | hk
      · obtain rfl : j = k := hk
        by_cases hc : D.levels[j].shape.IsCupEnd p
        · exact Or.inl ⟨rfl, hc⟩
        · have hp := (mem_cut_above hj').1 hs
          have he := D.labelAt_exitPoint hread hj' (e := (true, p))
            (by rw [Level.Shape.simpleEnds_row.1]; exact hp)
          rw [(Level.Shape.simpleThrough_row hp hc).1] at he
          refine Or.inr ⟨(j + 1, D.levels[j].shape.thru p), ⟨?_, le_rfl⟩,
            compAt_thru hj' hp hc, he⟩
          obtain ⟨x, hx', hm'⟩ := D.exists_compAt hs
          rw [← compAt_thru hj' hp hc, D.compAt_eq_some_iff] at hx'
          exact (D.walk_nodup x).2 _ hx'
      · exact Or.inr ⟨(k, p), ⟨hs, hk⟩, rfl, rfl⟩
    rcases step with ⟨u, i, hcup, rfl, hi, hcomp, hl0, hl1⟩ | ⟨hcup, rfl⟩
    · have hu : u ∈ new := hsub u List.mem_cons_self
      have hP : ∀ p, p = i ∨ p = i + 1 → P j (j, p) ∧ D.compAt (j, p) = D.compAt (j, i) ∧
          D.labelAt bot new (j, p) = some u := by
        rintro p (rfl | rfl)
        · exact ⟨⟨(mem_cut_above hj').2 (by omega), le_rfl⟩, rfl, hl0⟩
        · exact ⟨⟨(mem_cut_above hj').2 hi, le_rfl⟩, hcomp, hl1⟩
      have hroot : ∀ s, P j s → D.labelAt bot new s = some u →
          D.compAt s = D.compAt (j, i) := by
        rintro ⟨k, p⟩ hs hl
        rcases down _ hs with ⟨rfl, hc⟩ | ⟨s', hs', -, hl'⟩
        · exact (hP p ((hcup p).1 hc)).2.1
        · obtain ⟨v, hv, hvm, -, -⟩ := hall s' hs'
          rw [hl', hl, Option.some.injEq] at hv
          exact absurd (hv ▸ List.mem_cons_self) hvm
      refine ⟨(List.nodup_cons.1 hm).2, fun v h => hsub v (List.mem_cons_of_mem _ h), ?_, ?_⟩
      · rintro ⟨k, p⟩ hs
        rcases down _ hs with ⟨rfl, hc⟩ | ⟨s', hs', hc', hl'⟩
        · obtain ⟨-, hcp, hlp⟩ := hP p ((hcup p).1 hc)
          exact ⟨u, hlp, (List.nodup_cons.1 hm).1, fun h => absurd hu h,
            fun _ t ht hlt => (hroot t ht hlt).trans hcp.symm⟩
        · obtain ⟨v, hv, hvm, ha, hb⟩ := hall s' hs'
          refine ⟨v, hl' ▸ hv, fun h => hvm (List.mem_cons_of_mem _ h), hc' ▸ ha,
            fun hvn t ht hlt => ?_⟩
          rcases down _ ht with ⟨ht1, hct⟩ | ⟨t', ht', hct', hlt'⟩
          · obtain ⟨k', p'⟩ := t
            subst ht1
            obtain ⟨-, -, hlp⟩ := hP p' ((hcup p').1 hct)
            rw [hlp, Option.some.injEq] at hlt
            exact absurd (hlt ▸ List.mem_cons_self) hvm
          · rw [← hct', ← hc']
            exact hb hvn t' ht' (hlt'.trans hlt)
      · intro v hvn hv
        by_cases h : v = u
        · exact ⟨(j, i), (hP i (Or.inl rfl)).1, h ▸ hl0⟩
        · obtain ⟨s, hs, hl⟩ := hex v hvn (by simp [h, hv])
          exact ⟨s, ⟨hs.1, (Nat.le_succ j).trans hs.2⟩, hl⟩
    · have down' : ∀ s, P j s → ∃ s', P (j + 1) s' ∧
          D.compAt s' = D.compAt s ∧ D.labelAt bot new s' = D.labelAt bot new s := fun s hs =>
        (down s hs).resolve_left fun h => hcup _ h.2
      refine ⟨hm, hsub, fun s hs => ?_, fun v hvn hv => ?_⟩
      · obtain ⟨s', hs', hc', hl'⟩ := down' s hs
        obtain ⟨v, hv, hvm, ha, hb⟩ := hall s' hs'
        refine ⟨v, hl' ▸ hv, hvm, hc' ▸ ha, fun hvn t ht hlt => ?_⟩
        obtain ⟨t', ht', hct', hlt'⟩ := down' t ht
        rw [← hct', ← hc']
        exact hb hvn t' ht' (hlt'.trans hlt)
      · obtain ⟨s, hs, hl⟩ := hex v hvn hv
        exact ⟨s, ⟨hs.1, (Nat.le_succ j).trans hs.2⟩, hl⟩

/-- A place at a cut is a point with the direction opposite to its sign. -/
theorem point_of_cutSigns {j p : ℕ} {s : Bool} (hj : j ≤ D.levels.length)
    (h : (D.cutSigns j)[p]? = some s) :
    (j, p) ∈ QTangle.points D.top D.levels ∧ D.isUp (j, p) = !s := by
  rw [cutSigns, List.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨b, hb, rfl⟩ := h
  obtain ⟨hp, -⟩ := List.getElem?_eq_some_iff.1 hb
  refine ⟨QTangle.mem_points.2 ⟨hj, hp⟩, ?_⟩
  simp only [QTangleDecomposition.isUp, QTangle.isUp]
  rw [List.getD_eq_getElem?_getD (l := (QTangle.dirs D.top D.levels).getD j []), hb]
  simp

end QTangleDecomposition

variable {κ : Type*}

/-- The places of a list of pairs. -/
theorem getElem?_pairEnds (ms : List κ) (j : ℕ) (r : Bool) :
    (pairEnds ms)[2 * j + r.toNat]? = ms[j]?.map fun m => (m, !r) := by
  induction ms generalizing j with
  | nil => simp [pairEnds]
  | cons m ms ih =>
    have e : pairEnds (m :: ms) = (m, true) :: (m, false) :: pairEnds ms := rfl
    rw [e]
    cases j with
    | zero => cases r <;> rfl
    | succ j =>
      rw [show 2 * (j + 1) + r.toNat = 2 * j + r.toNat + 1 + 1 by ring, List.getElem?_cons_succ,
        List.getElem?_cons_succ, ih, List.getElem?_cons_succ]

variable {g f k : ℕ}

/-- The names of the arcs on a line, along the line. -/
def lineNames (lab : ArcIndex g f → κ) (top : Bool) : List κ :=
  if top then List.ofFn fun j => lab (.inl j) else List.ofFn fun j => lab (.inr j)

namespace QTangleDecomposition

variable [DecidableEq κ] {X : Type} (D : QTangleDecomposition X) {bot new : List κ}
  {lab : ArcIndex g f → κ}

/-- When both lines carry pairs of ends labelled by the arcs, the standard places of an arc are
points with its name and its direction, and every point of the lines is such a place. -/
theorem places_of_pairs
    (hcut : ∀ top, D.cutSigns (D.lineCut top) = (pairEnds (lineNames lab top)).map Prod.snd ∧
      ∀ p, D.labelAt bot new (D.lineCut top, p) =
        ((pairEnds (lineNames lab top)).map Prod.fst)[p]?) :
    (∀ (i : ArcIndex g f) (d : Bool),
      (D.lineCut i.isTop, (endPlace i d).2) ∈ QTangle.points D.top D.levels ∧
        D.labelAt bot new (D.lineCut i.isTop, (endPlace i d).2) = some (lab i) ∧
        D.isUp (D.lineCut i.isTop, (endPlace i d).2) = ((!i.isTop) ^^ d)) ∧
      ∀ (top : Bool) (p : ℕ), (D.lineCut top, p) ∈ QTangle.points D.top D.levels →
        ∃ (i : ArcIndex g f) (d : Bool), endPlace i d = (top, p) := by
  refine ⟨fun i d => ?_, fun top p hp => ?_⟩
  · have hj : ∀ (top : Bool) (j : ℕ) (r : Bool) (m : κ),
        (lineNames lab top)[j]? = some m →
        (D.lineCut top, 2 * j + r.toNat) ∈ QTangle.points D.top D.levels ∧
          D.labelAt bot new (D.lineCut top, 2 * j + r.toNat) = some m ∧
          D.isUp (D.lineCut top, 2 * j + r.toNat) = r := fun top j r m hm => by
      obtain ⟨hs, hl⟩ := hcut top
      have h := D.point_of_cutSigns (p := 2 * j + r.toNat) (s := !r) (D.lineCut_le top)
        (by rw [hs, List.getElem?_map, getElem?_pairEnds, hm]; rfl)
      exact ⟨h.1, by rw [hl, List.getElem?_map, getElem?_pairEnds, hm]; rfl, by simpa using h.2⟩
    rcases i with i | i
    · simpa [endPlace, pairRank_eq, ArcIndex.isTop] using
        hj true i d (lab (.inl i)) (by simp [lineNames, i.isLt])
    · simpa [endPlace, pairRank_eq, ArcIndex.isTop] using
        hj false i (!d) (lab (.inr i)) (by simp [lineNames, i.isLt])
  · have h : p < (D.cutSigns (D.lineCut top)).length := by
      rw [QTangleDecomposition.cutSigns, List.length_map]
      exact (QTangle.mem_points.1 hp).2
    obtain ⟨hs, -⟩ := hcut top
    rw [hs, List.length_map] at h
    obtain ⟨x, hx⟩ : ∃ x, (pairEnds (lineNames lab top))[p]? = some x :=
      ⟨_, List.getElem?_eq_getElem h⟩
    obtain ⟨j, r, rfl⟩ : ∃ (j : ℕ) (r : Bool), p = 2 * j + r.toNat := by
      rcases Nat.mod_two_eq_zero_or_one p with h | h
      · exact ⟨p / 2, false, by simp; omega⟩
      · exact ⟨p / 2, true, by simp; omega⟩
    rw [getElem?_pairEnds, Option.map_eq_some_iff] at hx
    obtain ⟨m, hm, -⟩ := hx
    obtain ⟨hjl, -⟩ := List.getElem?_eq_some_iff.1 hm
    cases top
    · exact ⟨.inr ⟨j, by simpa [lineNames] using hjl⟩, !r, by simp [endPlace, pairRank_eq]⟩
    · exact ⟨.inl ⟨j, by simpa [lineNames] using hjl⟩, r, by simp [endPlace, pairRank_eq]⟩

variable {top' : List κ} {acc : List (ℤ × κ × κ)}

/-- An open component runs between the standard places of arcs with the name which all its
points bear. -/
theorem exists_ends_of_pairs (hread : readWord D.slabWord bot new = some (top', [], acc))
    (hcut : ∀ top, D.cutSigns (D.lineCut top) = (pairEnds (lineNames lab top)).map Prod.snd ∧
      ∀ p, D.labelAt bot new (D.lineCut top, p) =
        ((pairEnds (lineNames lab top)).map Prod.fst)[p]?)
    {x : X} (hx : D.closed x = false) :
    ∃ i i', lab i = lab i' ∧ D.entryPlace x = endPlace i false ∧
      D.exitPlace x = endPlace i' true ∧ ∀ s ∈ D.walk x, D.labelAt bot new s = some (lab i) := by
  obtain ⟨hplace, hline⟩ := D.places_of_pairs hcut
  have key : ∀ (top : Bool) (p : ℕ), (D.lineCut top, p) ∈ D.walk x →
      ∃ i d, D.labelAt bot new (D.lineCut top, p) = some (lab i) ∧ (top, p) = endPlace i d ∧
        D.isUp (D.lineCut top, p) = ((!top) ^^ d) := by
    intro top p hm
    obtain ⟨i, d, he⟩ := hline top p ((D.walk_nodup x).2 _ hm)
    obtain ⟨-, hl, hu⟩ := hplace i d
    obtain rfl : i.isTop = top := by
      rw [show top = (endPlace i d).1 by rw [he]]; rcases i with i | i <;> rfl
    rw [show (endPlace i d).2 = p from congrArg Prod.snd he] at hl hu
    exact ⟨i, d, hl, he.symm, hu⟩
  have h0 := D.head_eq_of_entryPlace hx
  have h1 := D.last_eq_of_exitPlace hx
  have hall : ∀ s ∈ D.walk x, D.labelAt bot new s =
      D.labelAt bot new ((D.walk x).headD (0, 0)) := fun s hs =>
    D.eq_of_mem_walk (D.labelAt bot new) (fun j hj e he => D.labelAt_exitPoint hread hj he) hs
      (D.walk_head_mem x)
  obtain ⟨i, d, hl, hp, hu⟩ := key (D.entryPlace x).1 (D.entryPlace x).2
    (by rw [QTangleDecomposition.lineCut, ← h0]; exact D.walk_head_mem x)
  obtain ⟨i', d', hl', hp', hu'⟩ := key (D.exitPlace x).1 (D.exitPlace x).2
    (by rw [QTangleDecomposition.lineCut, ← h1]; exact D.walk_last_mem x)
  rw [QTangleDecomposition.lineCut, ← h0] at hu hl
  rw [QTangleDecomposition.lineCut, ← h1] at hu' hl'
  simp only [QTangleDecomposition.entryPlace, Bool.not_not] at hu
  simp only [QTangleDecomposition.exitPlace] at hu'
  obtain rfl : d = false := by revert hu; cases D.isUp _ <;> cases d <;> simp
  obtain rfl : d' = true := by revert hu'; cases D.isUp _ <;> cases d' <;> simp
  rw [hall _ (D.walk_last_mem x), hl, Option.some.injEq] at hl'
  exact ⟨i, i', hl', hp, hp', fun s hs => (hall s hs).trans hl⟩

end QTangleDecomposition

/-- A word read from the pairs of the bottom arcs to those of the top arcs, with one cup for each
top arc and each circle in any order, is the word of a diagram of a tangle with standard ends with
the crossings met by the reading. -/
theorem exists_standardEnds_of_readWord {tops bots circs : List (ArcIndex g f ⊕ Fin k)}
    (etops : tops = List.ofFn fun j => .inl (.inl j))
    (ebots : bots = List.ofFn fun j => .inl (.inr j)) (ecircs : circs = List.ofFn fun j => .inr j)
    {W : List (Slab RibbonCat.sig)}
    (hW : IsPath ((pairEnds bots).map Prod.snd) W ((pairEnds tops).map Prod.snd))
    {new : List (ArcIndex g f ⊕ Fin k)} (hperm : new.Perm (tops ++ circs))
    {acc : List (ℤ × (ArcIndex g f ⊕ Fin k) × (ArcIndex g f ⊕ Fin k))}
    (hacc : readWord W ((pairEnds bots).map Prod.fst) new =
      some ((pairEnds tops).map Prod.fst, [], acc)) :
    ∃ S : FramedTangleB (g + f) k, HasStandardEnds S ∧ ∃ D : QTangleDecomposition (ArcIndex g f ⊕ Fin k),
      D.Presents (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin k))) S ∧
        (D.slabWord = W ∧ boundarySigns D.bottom = (pairEnds bots).map Prod.snd) ∧
        ∀ u v, D.writhe u v = labelWeight u v acc := by
  classical
  have hnd : (tops ++ circs ++ bots).Nodup := by
    simp only [etops, ebots, ecircs, List.nodup_append, List.nodup_ofFn, List.mem_append,
      List.mem_ofFn]
    refine ⟨⟨fun a b h => by simpa using h, fun a b h => by simpa using h, ?_⟩,
      fun a b h => by simpa using h, ?_⟩
    · rintro a ⟨i, rfl⟩ b ⟨j, rfl⟩
      simp
    · rintro a (⟨i, rfl⟩ | ⟨i, rfl⟩) b ⟨j, rfl⟩ <;> simp
  obtain ⟨t, ht⟩ := exists_boundarySigns_eq ((pairEnds tops).map Prod.snd)
  obtain ⟨b, hb⟩ := exists_boundarySigns_eq ((pairEnds bots).map Prod.snd)
  obtain ⟨n, D, hDW, hDt, hDb⟩ := exists_slabWord_eq (t := t) (b := b) (by rwa [ht, hb])
  let bot := (pairEnds bots).map Prod.fst
  have hread : readWord D.slabWord bot new = some ((pairEnds tops).map Prod.fst, [], acc) := by
    rw [hDW]
    exact hacc
  have hnew : new.Nodup := hperm.nodup_iff.2 (List.nodup_append.1 hnd).1
  have hdisj : ∀ u ∈ bot, u ∉ new := fun u hu hu' => by
    simp only [bot, pairEnds, List.map_flatMap, List.mem_flatMap] at hu
    obtain ⟨m, hm, hu⟩ := hu
    obtain rfl : u = m := by simpa using hu
    exact (List.nodup_append.1 hnd).2.2 u (hperm.mem_iff.1 hu') u hm rfl
  obtain ⟨hcomp, hexist⟩ := D.compAt_of_labelAt hread hnew hdisj
    (by rw [D.cutSigns_length, hDb, hb]; simp [bot])
  -- the boundary points
  have hcut : ∀ top : Bool, D.cutSigns (D.lineCut top) =
      (pairEnds (if top then tops else bots)).map Prod.snd ∧
      ∀ p, D.labelAt bot new (D.lineCut top, p) =
        ((pairEnds (if top then tops else bots)).map Prod.fst)[p]? := by
    intro top
    cases top
    · refine ⟨by rw [QTangleDecomposition.lineCut, if_neg (by simp), D.cutSigns_length, hDb, hb]; rfl,
        fun p => ?_⟩
      simp [QTangleDecomposition.lineCut, QTangleDecomposition.labelAt, QTangleDecomposition.readBelow,
        QTangleDecomposition.slabsBelow_length, readWord, bot]
    · refine ⟨by rw [QTangleDecomposition.lineCut, if_pos rfl, D.cutSigns_zero, hDt, ht]; rfl,
        fun p => ?_⟩
      simp [QTangleDecomposition.lineCut, QTangleDecomposition.labelAt, QTangleDecomposition.readBelow,
        QTangleDecomposition.slabsBelow_zero, hread]
  have hlines : ∀ top, lineNames (fun i => (Sum.inl i : ArcIndex g f ⊕ Fin k)) top =
      if top then tops else bots := by
    intro top
    cases top <;> simp [lineNames, etops, ebots]
  obtain ⟨hplace, -⟩ := D.places_of_pairs (lab := Sum.inl) fun top => by
    rw [hlines]
    exact hcut top
  -- the names of the components
  have hlab : ∀ x, ∃ u, ∀ s ∈ D.walk x, D.labelAt bot new s = some u := fun x => by
    obtain ⟨u, hu, -⟩ := hcomp _ ((D.walk_nodup x).2 _ (D.walk_head_mem x))
    exact ⟨u, fun s hs => (D.eq_of_mem_walk (D.labelAt bot new)
      (fun j hj e he => D.labelAt_exitPoint hread hj he) hs (D.walk_head_mem x)).trans hu⟩
  choose ν hν using hlab
  have hends : ∀ x, D.closed x = false → ∃ i, ν x = .inl i ∧
      D.entryPlace x = endPlace i false ∧ D.exitPlace x = endPlace i true := by
    intro x hx
    obtain ⟨i, i', hii, hp, hp', hall⟩ := D.exists_ends_of_pairs (lab := Sum.inl) hread
      (fun top => by rw [hlines]; exact hcut top) hx
    obtain rfl := Sum.inl_injective hii
    exact ⟨i, Option.some.inj ((hν x _ (D.walk_head_mem x)).symm.trans
      (hall _ (D.walk_head_mem x))), hp, hp'⟩
  have hclosed : ∀ x, D.closed x = (ν x).isRight := by
    intro x
    rcases Bool.eq_false_or_eq_true (D.closed x) with hx | hx
    · rw [hx]
      rcases hu : ν x with i | c
      · exfalso
        have hbd : ∀ top p, (D.lineCut top, p) ∈ D.walk x → False := fun top p hm => by
          have := D.not_boundary_of_closed hx hm
          cases top <;> simp [QTangleDecomposition.lineCut] at this
        obtain ⟨v, hv, ha, hb⟩ := hcomp _ ((D.walk_nodup x).2 _ (D.walk_head_mem x))
        obtain rfl : v = .inl i := by
          rw [hν x _ (D.walk_head_mem x), hu, Option.some.injEq] at hv
          exact hv.symm
        have hwalk : D.compAt ((D.walk x).headD (0, 0)) = some x :=
          D.compAt_eq_some_iff.2 (D.walk_head_mem x)
        by_cases hnw : (Sum.inl i : ArcIndex g f ⊕ Fin k) ∈ new
        · obtain ⟨hp, hl, -⟩ := hplace i false
          exact hbd _ _ (D.compAt_eq_some_iff.1 ((hb hnw _ hp hl).trans hwalk))
        · obtain ⟨q, -, hc⟩ := ha hnw
          exact hbd false q (D.compAt_eq_some_iff.1 (hc.trans hwalk))
      · rfl
    · obtain ⟨i, hi, -⟩ := hends x hx
      rw [hx, hi]
      rfl
  have hbij : Function.Bijective ν := by
    constructor
    · intro x y hxy
      obtain ⟨v, hv, -, hb⟩ := hcomp _ ((D.walk_nodup x).2 _ (D.walk_head_mem x))
      rw [hν x _ (D.walk_head_mem x), Option.some.injEq] at hv
      subst hv
      by_cases hnw : ν x ∈ new
      · have := hb hnw _ ((D.walk_nodup y).2 _ (D.walk_head_mem y))
          ((hν y _ (D.walk_head_mem y)).trans (congrArg some hxy.symm))
        rw [D.compAt_eq_some_iff.2 (D.walk_head_mem y),
          D.compAt_eq_some_iff.2 (D.walk_head_mem x), Option.some.injEq] at this
        exact this.symm
      · obtain ⟨i, hi⟩ : ∃ i, ν x = .inl i := by
          rcases hu : ν x with i | c
          · exact ⟨i, rfl⟩
          · exact absurd (hperm.mem_iff.2 (by simp [hu, ecircs])) hnw
        have hx : D.closed x = false := by rw [hclosed, hi]; rfl
        have hy : D.closed y = false := by rw [hclosed, ← hxy, hi]; rfl
        obtain ⟨i₁, e₁, p₁, -⟩ := hends x hx
        obtain ⟨i₂, e₂, p₂, -⟩ := hends y hy
        rw [hxy, e₂, Sum.inl.injEq] at e₁
        subst e₁
        have h : (D.walk x).headD (0, 0) = (D.walk y).headD (0, 0) := by
          rw [D.head_eq_of_entryPlace hx, D.head_eq_of_entryPlace hy, p₁, p₂]
        exact (D.covers _ ((D.walk_nodup x).2 _ (D.walk_head_mem x))).unique (D.walk_head_mem x)
          (h ▸ D.walk_head_mem y)
    · intro m
      obtain ⟨s, hs, hl⟩ : ∃ s ∈ QTangle.points D.top D.levels,
          D.labelAt bot new s = some m := by
        rcases m with i | c
        · exact ⟨_, (hplace i false).1, (hplace i false).2.1⟩
        · exact hexist _ (hperm.mem_iff.2 (by simp [ecircs]))
      obtain ⟨x, -, hm⟩ := D.exists_compAt hs
      exact ⟨x, Option.some.inj ((hν x s hm).symm.trans hl)⟩
  let e := Equiv.ofBijective ν hbij
  let D' := D.renamed e
  have hsymm : ∀ u, ν (e.symm u) = u := e.apply_symm_apply
  obtain ⟨S, hS, hP⟩ := QTangleDecomposition.exists_presents_standard (D := D')
    (fun u => (hclosed (e.symm u)).trans (by rw [hsymm]))
    (fun i => by
      obtain ⟨i', hi, hp, -⟩ := hends (e.symm (.inl i))
        ((hclosed _).trans (by rw [hsymm]; rfl))
      rw [hsymm, Sum.inl.injEq] at hi
      exact hi ▸ hp)
    (fun i => by
      obtain ⟨i', hi, -, hp⟩ := hends (e.symm (.inl i))
        ((hclosed _).trans (by rw [hsymm]; rfl))
      rw [hsymm, Sum.inl.injEq] at hi
      exact hi ▸ hp)
  refine ⟨S, hS, D', hP, ⟨hDW, by show boundarySigns D.bottom = _; rw [hDb, hb]⟩, fun u v => ?_⟩
  rw [D'.writhe_eq_labelWeight_of_labelAt (ν := id) (bot := bot) (new := new) hread
    (fun {s x} hs => (hν (e.symm x) s hs).trans (congrArg some (hsymm x))) Function.injective_id]
  simp

/-- A reading from the pairs of the bottom arcs to those of the top arcs, with one cup for each
top arc and each circle, gives a tangle with standard ends and the crossings of the reading. -/
theorem HasReading.exists_standardEnds {tops bots circs : List (ArcIndex g f ⊕ Fin k)}
    (etops : tops = List.ofFn fun j => .inl (.inl j))
    (ebots : bots = List.ofFn fun j => .inl (.inr j)) (ecircs : circs = List.ofFn fun j => .inr j)
    {Λ : (ArcIndex g f ⊕ Fin k) → (ArcIndex g f ⊕ Fin k) → ℤ}
    (h : HasReading (pairEnds bots) (pairEnds tops) (tops ++ circs).reverse Λ) :
    ∃ S : FramedTangleB (g + f) k, HasStandardEnds S ∧ ∃ D : QTangleDecomposition (ArcIndex g f ⊕ Fin k),
      D.Presents (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin k))) S ∧
        ∀ u v, D.writhe u v = Λ u v := by
  obtain ⟨W, hW, hWread⟩ := h
  obtain ⟨acc, hacc, hΛ⟩ := hWread [] []
  obtain ⟨S, hS, D, hD, -, hw⟩ := exists_standardEnds_of_readWord etops ebots ecircs hW
    (List.reverse_perm _) (by simpa only [readWord, List.append_nil] using hacc)
  exact ⟨S, hS, D, hD, fun u v => by rw [hw, hΛ]; simp [labelWeight]⟩

/-- **Every symmetric integer matrix gives the writhes of a tangle with standard ends.** -/
theorem exists_hasWrithe (Q : Matrix (ArcIndex g f ⊕ Fin k) (ArcIndex g f ⊕ Fin k) ℤ)
    (hQ : Q.IsSymm) : ∃ S : FramedTangleB (g + f) k, HasWrithe S Q := by
  classical
  let tops : List (ArcIndex g f ⊕ Fin k) := List.ofFn fun j => .inl (.inl j)
  let bots : List (ArcIndex g f ⊕ Fin k) := List.ofFn fun j => .inl (.inr j)
  let circs : List (ArcIndex g f ⊕ Fin k) := List.ofFn fun j => .inr j
  let all := tops ++ circs ++ bots
  have hall : ∀ m, m ∈ all := by
    rintro ((j | j) | j) <;> simp [all, tops, bots, circs]
  have hnd : all.Nodup := by
    simp only [all, List.nodup_append, List.nodup_ofFn, tops, bots, circs, List.mem_append,
      List.mem_ofFn]
    refine ⟨⟨fun a b h => by simpa using h, fun a b h => by simpa using h, ?_⟩,
      fun a b h => by simpa using h, ?_⟩
    · rintro a ⟨i, rfl⟩ b ⟨j, rfl⟩
      simp
    · rintro a (⟨i, rfl⟩ | ⟨i, rfl⟩) b ⟨j, rfl⟩ <;> simp
  -- the crossings between different labels
  have hpure := hasReading_pure (pairEnds all) (fun _ => true) (M := fun u v => Q u v)
    (fun u v => (hQ.apply u v).symm) fun u _ _ _ => mem_pairEnds true (hall u)
  have hsplit : ∀ a b : List (ArcIndex g f ⊕ Fin k), pairEnds (a ++ b) = pairEnds a ++ pairEnds b :=
    fun a b => List.flatMap_append
  have h1 := hasReading_cups (fun m => Q m m) (tops ++ circs) (pairEnds bots)
  rw [← hsplit] at h1
  have h3 := hasReading_caps (fun _ => 0) (pairEnds tops) circs (pairEnds bots)
  rw [← List.append_assoc, ← hsplit, ← hsplit] at h3
  have h4 := hasReading_caps (fun m => Q m m) (pairEnds tops) bots []
  rw [List.append_nil, List.append_nil] at h4
  obtain ⟨S, hS, D, hD, hΛ⟩ :=
    HasReading.exists_standardEnds rfl rfl rfl
      (by simpa only [List.append_nil] using ((h1.trans hpure).trans h3).trans h4)
  refine ⟨S, hS, D, hD, fun u v => ?_⟩
  rw [hΛ]
  -- the weights
  have hperm : all.Perm (Finset.univ : Finset (ArcIndex g f ⊕ Fin k)).toList :=
    (List.perm_ext_iff_of_nodup hnd (Finset.nodup_toList _)).2 fun m => by simp [hall m]
  have hdiag : (all.map fun m => Q m m * labelPair u v m m).sum = if u = v then Q u u else 0 := by
    rw [(hperm.map _).sum_eq, Finset.sum_map_toList]
    rcases eq_or_ne u v with rfl | h
    · simp [labelPair]
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [labelPair, if_neg, mul_zero]
      rintro (⟨e1, e2⟩ | ⟨e1, e2⟩)
      exacts [h (e1.symm.trans e2), h (e2.symm.trans e1)]
  simp only [all, List.map_append, List.sum_append] at hdiag
  simp only [Pi.add_apply, List.map_append, List.sum_append, zero_mul, List.map_const',
    List.sum_replicate, smul_zero, add_zero]
  rcases eq_or_ne u v with rfl | h
  · simp only [if_true] at hdiag ⊢
    linarith
  · simp only [if_neg h] at hdiag ⊢
    linarith

end FiniteTypeFoundations

end
