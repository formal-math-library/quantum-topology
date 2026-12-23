/-
Words of slabs for hooked slots and their readings.
-/
import Canon.FiniteTypeFoundations.FiniteType.Proofs.BorromeanWindows.Incidences
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.WordMoves
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.WordReadings

/-!
# The hooked word

A slot of three strands in a word of slabs is hooked by three arcs from below by a word of slabs:
the word beside the six ends of the arcs, the crossings of the ends over the strands left of the
slot, the three hooks, and the rest of the word.  A reading of the word gives one of the hooked
word, with any labels for the three arcs.

## Main results

* `FiniteTypeFoundations.borromean_eq_ofWord`: the window in a slot is the word of its slabs.
* `FiniteTypeFoundations.exists_reads_of_foldl`: a word that is read is a reading.
* `FiniteTypeFoundations.exists_hookedWord_reading`: the hooked word and its reading.
-/

open CategoryTheory MonoidalCategory TangleB TangleB.RibbonCat
open Autonomous.WordCat (Slab IsPath)
open FiniteTypeFoundations.LinkedRings

noncomputable section

namespace FiniteTypeFoundations

/-- **The window in a slot is the word of its slabs.** -/
theorem borromean_eq_ofWord (l r : List Bool) (s t u : Bool)
    (h : IsPath (l ++ [s, t, u] ++ r) (borromeanSlabs l s t u r) (l ++ [s, t, u] ++ r)) :
    (ofList l ◁ LinkedRings.borromean true true (pt s) (pt t) (pt u)) ▷ ofList r =
      ofWord (borromeanSlabs l s t u r) h := by
  have h₀ : IsPath [s, t, u] (borromeanSlabs [] s t u []) [s, t, u] := by
    repeat' first | rfl | constructor
  have e : LinkedRings.borromean true true (pt s) (pt t) (pt u) = ofWord _ h₀ := by
    simp only [borromean, clasp, Pivotal.monodromy, Bool.not_true, braiding_pt_pt]
    rfl
  have hw : ((borromeanSlabs [] s t u []).map (Slab.addLeft l)).map (Slab.addRight r) =
      borromeanSlabs l s t u r := by
    simp [borromeanSlabs, doubleCrossing, Slab.addLeft, Slab.addRight]
  rw [e]
  exact ofWord_congr hw ((h₀.addLeft l).addRight r) h

variable {κ : Type*} [DecidableEq κ]

/-- A word that is read from labelled ends is a reading to the labelled ends that it gives. -/
theorem exists_reads_of_foldl : ∀ {W : List (Slab RibbonCat.sig)} {A : List (κ × Bool)}
    {Y : List Bool} {top new rest : List κ} {acc₀ acc : List (ℤ × κ × κ)},
    IsPath (A.map Prod.snd) W Y →
    W.foldl readSlab (some (A.map Prod.fst, new, acc₀)) = some (top, rest, acc) →
    ∃ B : List (κ × Bool), B.map Prod.fst = top ∧ B.map Prod.snd = Y ∧
      ∃ used Λ, new = used ++ rest ∧ Reads W A B used Λ
  | [], A, Y, top, new, rest, acc₀, acc, hW, hread => by
    simp only [List.foldl_nil, Option.some.injEq, Prod.mk.injEq] at hread
    exact ⟨A, hread.1, hW, [], 0, hread.2.1, Reads.nil A⟩
  | ⟨le, gen, ri⟩ :: W, A, Y, top, new, rest, acc₀, acc, ⟨hX, hW⟩, hread => by
    obtain ⟨l, m, rfl, hl, hm⟩ := List.map_eq_append_iff.1 hX
    obtain ⟨m, r, rfl, hm, hr⟩ := List.map_eq_append_iff.1 hm
    dsimp only at hl hm hr
    have hlen : le.length = (l.map Prod.fst).length := by
      rw [← hl]
      simp
    suffices key : ∀ (C : List (κ × Bool)) (u new' : List κ),
        (∃ Λ, Reads [⟨le, gen, ri⟩] (l ++ (m ++ r)) C u Λ) →
        C.map Prod.snd = Slab.tgt ⟨le, gen, ri⟩ → new = u ++ new' →
        (∃ acc', readSlab (some ((l ++ (m ++ r)).map Prod.fst, new, acc₀)) ⟨le, gen, ri⟩ =
          some (C.map Prod.fst, new', acc')) →
        ∃ B : List (κ × Bool), B.map Prod.fst = top ∧ B.map Prod.snd = Y ∧
          ∃ used Λ', new = used ++ rest ∧ Reads (⟨le, gen, ri⟩ :: W) (l ++ (m ++ r)) B used Λ' by
      rw [List.foldl_cons] at hread
      rcases gen with ⟨p, s, t⟩ | s | s
      · obtain ⟨⟨a, s'⟩, ⟨b, t'⟩, rfl⟩ : ∃ x y, m = [x, y] :=
          List.length_eq_two.1 (by simpa [Autonomous.WordCat.Gen.dom] using congrArg List.length hm)
        simp only [Autonomous.WordCat.Gen.dom, List.map_cons, List.map_nil, List.cons.injEq,
          and_true] at hm
        obtain ⟨rfl, rfl⟩ := hm
        refine key (l ++ (b, t') :: (a, s') :: r) [] new ?_ ?_ (List.nil_append _).symm ?_
        · exact ⟨_, by simpa [hl, hr] using Reads.box p l (a, s') (b, t') r⟩
        · simp [Slab.tgt, Autonomous.WordCat.Gen.cod, hl, hr]
        · exact ⟨_, by simp [readSlab, hlen]; rfl⟩
      · obtain rfl : m = [] := by simpa [Autonomous.WordCat.Gen.dom] using hm
        rcases new with _ | ⟨c, new⟩
        · simp [readSlab, readSlab_foldl_none] at hread
        refine key (l ++ (c, s) :: (c, !s) :: r) [c] new ?_ ?_ rfl ?_
        · exact ⟨_, by simpa [hl, hr] using Reads.cup l r c s⟩
        · simp [Slab.tgt, Autonomous.WordCat.Gen.cod, hl, hr]
        · exact ⟨_, by simp [readSlab, hlen]; rfl⟩
      · obtain ⟨⟨a, s'⟩, ⟨b, t'⟩, rfl⟩ : ∃ x y, m = [x, y] :=
          List.length_eq_two.1 (by simpa [Autonomous.WordCat.Gen.dom] using congrArg List.length hm)
        simp only [Autonomous.WordCat.Gen.dom, List.map_cons, List.map_nil, List.cons.injEq,
          and_true] at hm
        obtain ⟨rfl, rfl⟩ := hm
        obtain rfl : a = b := by
          by_contra hab
          simp [readSlab, hlen, hab, readSlab_foldl_none] at hread
        refine key (l ++ r) [] new ?_ ?_ (List.nil_append _).symm ?_
        · exact ⟨_, by simpa [hl, hr] using Reads.cap l r a t'⟩
        · simp [Slab.tgt, Autonomous.WordCat.Gen.cod, hl, hr]
        · exact ⟨_, by simp [readSlab, hlen]; rfl⟩
    intro C u new' ⟨Λ, hS⟩ hC hnew ⟨acc', hstep⟩
    rw [List.foldl_cons, hstep] at hread
    obtain ⟨B, hB, hBY, used, Λ', hused, h⟩ := exists_reads_of_foldl (hC ▸ hW) hread
    exact ⟨B, hB, hBY, u ++ used, Λ + Λ', by rw [hnew, hused, List.append_assoc], hS.append h⟩

/-- An end passes over ends to its right. -/
theorem exists_reads_strandOver (a : κ × Bool) : ∀ (l w r : List (κ × Bool)),
    ∃ Λ, Reads (strandOver a.2 (l.map Prod.snd) (w.map Prod.snd) (r.map Prod.snd))
      (l ++ a :: (w ++ r)) (l ++ (w ++ a :: r)) [] Λ
  | l, [], r => ⟨0, Reads.nil _⟩
  | l, b :: w, r => by
    obtain ⟨Λ, h⟩ := exists_reads_strandOver a (l ++ [b]) w r
    exact ⟨_, by simpa [strandOver] using
      (Reads.box true l a b (w ++ r)).append (by simpa using h)⟩

/-- Ends pass over ends to their right. -/
theorem exists_reads_braidSlabs : ∀ (l v w r : List (κ × Bool)),
    ∃ Λ, Reads (braidSlabs (l.map Prod.snd) (v.map Prod.snd) (w.map Prod.snd) (r.map Prod.snd))
      (l ++ (v ++ (w ++ r))) (l ++ (w ++ (v ++ r))) [] Λ
  | l, [], w, r => ⟨0, Reads.nil _⟩
  | l, a :: v, w, r => by
    obtain ⟨Λ, h⟩ := exists_reads_braidSlabs (l ++ [a]) v w r
    obtain ⟨Λ', h'⟩ := exists_reads_strandOver a l w (v ++ r)
    exact ⟨_, by simpa [braidSlabs] using
      (show Reads _ _ (l ++ a :: (w ++ (v ++ r))) [] Λ by simpa using h).append h'⟩

/-- Three hooks are read with a label on each arc. -/
theorem exists_reads_hookSlabs (b : Fin 3 → κ) (x y z : κ × Bool) :
    ∃ Λ, Reads (hookSlabs [] [] x.2 y.2 z.2)
      (((List.finRange 3).flatMap fun i => [(b i, true), (b i, false)]) ++ [x, y, z])
      [x, y, z] [] Λ := by
  have e : ((List.finRange 3).flatMap fun i => [(b i, true), (b i, false)]) =
      [(b 0, true), (b 0, false), (b 1, true), (b 1, false), (b 2, true), (b 2, false)] := rfl
  have hread : ∃ acc, (hookSlabs [] [] x.2 y.2 z.2).foldl readSlab
      (some ([b 0, b 0, b 1, b 1, b 2, b 2, x.1, y.1, z.1], ([] : List κ), [])) =
        some ([x.1, y.1, z.1], [], acc) := by
    simp [hookSlabs, reverseSlabs, hookBandSlabs, braidSlabs, strandOver, readSlab, pairSigns,
      List.replicate]
  obtain ⟨acc, hread⟩ := hread
  obtain ⟨B, hB, hBY, used, Λ, hused, h⟩ := exists_reads_of_foldl
    (A := [(b 0, true), (b 0, false), (b 1, true), (b 1, false), (b 2, true), (b 2, false),
      x, y, z]) (isPath_hookSlabs x.2 y.2 z.2) hread
  obtain rfl : B = [x, y, z] := by
    obtain ⟨x', y', z', rfl⟩ := List.length_eq_three.1 (by simpa using congrArg List.length hB)
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hB hBY
    simp [Prod.ext_iff, hB, hBY]
  obtain rfl : used = [] := (List.append_eq_nil_iff.1 hused.symm).1
  exact ⟨Λ, e ▸ h⟩

/-- **The hooked word and its reading.** -/
theorem exists_hookedWord_reading {n : ℕ} {l r : List Bool} {s t u : Bool}
    {W₁ W₂ : List (Slab RibbonCat.sig)} (h₁ : IsPath [] W₁ (l ++ [s, t, u] ++ r))
    (h₂ : IsPath (l ++ [s, t, u] ++ r) W₂ (pairSigns n)) {new tops : List κ}
    {acc : List (ℤ × κ × κ)} (hread : readWord (W₁ ++ W₂) [] new = some (tops, [], acc))
    (b : Fin 3 → κ) :
    ∃ (W : List (Slab RibbonCat.sig)) (h : IsPath (pairSigns 3) W (pairSigns n))
      (acc' : List (ℤ × κ × κ)),
      readWord W ((List.finRange 3).flatMap fun i => [b i, b i]) new = some (tops, [], acc') ∧
      ofWord W h = hookedWord (L := ofList l) (R := ofList r) (a := pt s) (b := pt t) (c := pt u)
        (ofWord W₁ h₁) (ofWord W₂ h₂) := by
  rw [readWord, List.foldl_append] at hread
  obtain ⟨⟨mid, rest, acc₁⟩, hmid⟩ : ∃ x, W₁.foldl readSlab (some ([], new, [])) = some x := by
    by_contra hc
    rw [Option.eq_none_iff_forall_ne_some.2 fun x hx => hc ⟨x, hx⟩, readSlab_foldl_none] at hread
    cases hread
  rw [hmid] at hread
  obtain ⟨B₁, rfl, hB₁, used₁, Λ₁, rfl, hR₁⟩ :=
    exists_reads_of_foldl (A := ([] : List (κ × Bool))) h₁ hmid
  obtain ⟨LP, R, rfl, hLP, hR⟩ := List.map_eq_append_iff.1 hB₁
  obtain ⟨L, P, rfl, hL, hP⟩ := List.map_eq_append_iff.1 hLP
  obtain ⟨x, y, z, rfl⟩ : ∃ x y z, P = [x, y, z] :=
    List.length_eq_three.1 (by simpa using congrArg List.length hP)
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hP
  obtain ⟨rfl, rfl, rfl⟩ := hP
  subst hL hR
  obtain ⟨B₂, rfl, hB₂, used₂, Λ₂, rfl, hR₂⟩ :=
    exists_reads_of_foldl (A := L ++ [x, y, z] ++ R) (by simpa using h₂) hread
  let six : List (κ × Bool) := (List.finRange 3).flatMap fun i => [(b i, true), (b i, false)]
  obtain ⟨Λb, hb⟩ := exists_reads_braidSlabs [] six L []
  obtain ⟨Λh, hh⟩ := exists_reads_hookSlabs b x y z
  have hA : six.map Prod.snd = pairSigns 3 := rfl
  have r₁ := hR₁.addLeft six
  have r₂ := (hb.addRight [x, y, z]).addRight R
  have r₃ := (hh.addLeft L).addRight R
  simp only [List.append_assoc, List.append_nil, List.nil_append, List.map_nil, List.map_cons,
    hA] at r₁ r₂ r₃ hR₂
  have hW := r₁.append (r₂.append (r₃.append hR₂))
  obtain ⟨hpath, hfold⟩ := hW
  obtain ⟨acc', hacc, -⟩ := hfold [] []
  have hbot : ((List.finRange 3).flatMap fun i => [b i, b i]) = six.map Prod.fst := rfl
  have hpath' := hB₂ ▸ hpath
  refine ⟨_, hA ▸ hpath', acc', ?_, ?_⟩
  · rw [readWord, hbot]
    simpa using hacc
  · simp only [hookedWord, hookedSlot, hooks_pt]
    rfl

end FiniteTypeFoundations

end
