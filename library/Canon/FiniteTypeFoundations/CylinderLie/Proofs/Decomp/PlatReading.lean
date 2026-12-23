/-
The labels of a generalised plat of a class without circles.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.PlatWord
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Pair.Readable

/-!
# Reading generalised plats

A generalised plat is read exactly when the labels doubled on its cups are carried by its
crossings to the labels of the top ends and doubled labels on its caps.  For a tangle without
circles which presents a class, every word with the morphism of the word of a diagram is read from
the names of the bottom arcs to those of the top arcs, and in no reading does a cup bear a name
that is not the name of an arc.

## Main results

* `FiniteTypeFoundations.readWord_plat_iff`.
* `FiniteTypeFoundations.exists_platWord_readings`.
-/

open TangleB TangleB.RibbonCat Kontsevich
open Autonomous.WordCat (Slab IsPath Gen)

noncomputable section

namespace FiniteTypeFoundations

variable {κ : Type*} [DecidableEq κ]

/-- The cups of a plat double the next labels. -/
private theorem foldl_readSlab_cups_right (v : List Bool) (bot : List κ)
    (hv : bot.length = v.length) : ∀ (q : ℕ) (new : List κ) (acc : List (ℤ × κ × κ)),
    ((cupSlabs q).map (Slab.addLeft v)).foldl readSlab (some (bot, new, acc)) =
      if q ≤ new.length then
        some (bot ++ (new.take q).flatMap (fun a => [a, a]), new.drop q, acc) else none
  | 0, new, acc => by simp [cupSlabs]
  | q + 1, new, acc => by
    rw [cupSlabs, List.range_succ, List.map_append, List.map_append, List.foldl_append, ← cupSlabs,
      foldl_readSlab_cups_right v bot hv q new acc]
    by_cases hq : q ≤ new.length
    · rw [if_pos hq]
      rcases hd : new.drop q with _ | ⟨c, rest⟩
      · have : new.length ≤ q := List.drop_eq_nil_iff.1 hd
        rw [if_neg (by omega)]
        simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, readSlab,
          Slab.addLeft, Option.bind_some]
      · have hlt : q < new.length := by
          by_contra h
          simp [List.drop_eq_nil_of_le (not_lt.1 h)] at hd
        have h := hd
        rw [List.drop_eq_getElem_cons hlt, List.cons.injEq] at h
        have e₁ : new.take (q + 1) = new.take q ++ [c] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hlt, h.1]; rfl
        have hlen : (bot ++ (new.take q).flatMap fun a => [a, a]).length =
            (v ++ pairSigns q).length := by
          simp [hv, length_pairSigns, List.flatMap_def, List.length_flatten, List.map_map,
            Function.comp_def, min_eq_left hq, mul_comm]
        rw [if_pos (by omega), e₁, h.2]
        simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, readSlab,
          Slab.addLeft, Option.bind_some, List.take_of_length_le hlen.le,
          List.drop_eq_nil_of_le hlen.le, hlen, le_refl, if_true, List.flatMap_append,
          List.append_assoc]
        rfl
    · rw [if_neg hq, if_neg (by omega)]
      simp [readSlab]

/-- The caps of a plat take doubled labels away. -/
private theorem foldl_readSlab_caps_right (u : List Bool) : ∀ (r : ℕ) (X new : List κ)
    (acc : List (ℤ × κ × κ)), X.length = u.length + 2 * r →
    ∀ st, ((capSlabs r).map (Slab.addLeft u)).foldl readSlab (some (X, new, acc)) = some st ↔
      ∃ (top kl : List κ), kl.length = r ∧ X = top ++ kl.flatMap (fun a => [a, a]) ∧
        st = (top, new, acc)
  | 0, X, new, acc, _, st => by
    simp [capSlabs, List.length_eq_zero_iff, eq_comm]
  | r + 1, X, new, acc, hX, st => by
    obtain ⟨Y, a, b, rfl⟩ : ∃ Y a b, X = Y ++ [a, b] := by
      refine ⟨X.take (u.length + 2 * r), X[u.length + 2 * r], X[u.length + 2 * r + 1], ?_⟩
      rw [show [X[u.length + 2 * r], X[u.length + 2 * r + 1]] =
        X[u.length + 2 * r] :: X[u.length + 2 * r + 1] :: X.drop (u.length + 2 * r + 2) by
          rw [List.drop_eq_nil_of_le (as := X) (by omega)], List.getElem_cons_drop,
        List.getElem_cons_drop, List.take_append_drop]
    have hY : Y.length = u.length + 2 * r := by simp at hX; omega
    have hs : readSlab (some (Y ++ [a, b], new, acc))
        ((⟨pairSigns r, .cap false, []⟩ : Slab RibbonCat.sig).addLeft u) =
          if a = b then some (Y, new, acc) else none := by
      have hl : (u ++ pairSigns r).length = Y.length := by simp [hY, length_pairSigns]
      simp only [readSlab, Slab.addLeft, Option.bind_some, hl, List.drop_left, List.take_left,
        List.append_nil]
    rw [capSlabs, List.map_cons, List.foldl_cons, hs]
    by_cases hab : a = b
    · subst hab
      rw [if_pos rfl, foldl_readSlab_caps_right u r Y new acc hY st]
      constructor
      · rintro ⟨top, kl, hkl, rfl, rfl⟩
        exact ⟨top, kl ++ [a], by simp [hkl], by simp [List.flatMap_append], rfl⟩
      · rintro ⟨top, kl, hkl, e, rfl⟩
        obtain ⟨kl, c, rfl⟩ : ∃ kl' c, kl = kl' ++ [c] :=
          ⟨kl.dropLast, kl.getLast (by intro h; simp [h] at hkl),
            (List.dropLast_append_getLast _).symm⟩
        simp only [List.flatMap_append, List.flatMap_singleton, ← List.append_assoc] at e
        exact ⟨top, kl, by simpa using hkl, (List.append_inj' e rfl).1, rfl⟩
    · rw [if_neg hab, readSlab_foldl_none]
      refine iff_of_false (by simp) ?_
      rintro ⟨top, kl, hkl, e, -⟩
      obtain ⟨kl, c, rfl⟩ : ∃ kl' c, kl = kl' ++ [c] :=
        ⟨kl.dropLast, kl.getLast (by intro h; simp [h] at hkl),
          (List.dropLast_append_getLast _).symm⟩
      simp only [List.flatMap_append, List.flatMap_singleton, ← List.append_assoc] at e
      have h := (List.append_inj' e rfl).2
      simp only [List.cons.injEq] at h
      exact hab (h.1.trans h.2.1.symm)

/-- **The readings of a generalised plat.** -/
theorem readWord_plat_iff {v u : List Bool} {q r : ℕ} {w : List (ℕ × Bool)}
    (hw : ∀ c ∈ w, c.1 + 1 < (v ++ pairSigns q).length)
    (hp : permuteBy w (v ++ pairSigns q) = u ++ pairSigns r) {bot top new : List κ}
    (hb : bot.length = v.length) :
    (∃ acc, readWord ((cupSlabs q).map (Slab.addLeft v) ++ crossingSlabs w (v ++ pairSigns q) ++
        (capSlabs r).map (Slab.addLeft u)) bot new = some (top, [], acc)) ↔
      new.length = q ∧ ∃ kl : List κ, kl.length = r ∧
        permuteBy w (bot ++ new.flatMap fun a => [a, a]) = top ++ kl.flatMap fun a => [a, a] := by
  have hcross : ∀ X : List κ, X.length = (v ++ pairSigns q).length → ∀ nw : List κ, ∃ acc,
      (crossingSlabs w (v ++ pairSigns q)).foldl readSlab (some (X, nw, [])) =
        some (permuteBy w X, nw, acc) := fun X hX nw => by
    obtain ⟨acc, h, -⟩ := foldl_readSlab_crossingSlabs w (X.zip (v ++ pairSigns q))
      (fun c hc => by simpa [hX] using hw c hc) nw []
    rw [map_permuteBy, List.map_fst_zip hX.le, List.map_snd_zip hX.ge] at h
    exact ⟨acc, h⟩
  have hdup : ∀ L : List κ, (L.flatMap fun a => [a, a]).length = 2 * L.length := fun L => by
    simp [List.flatMap_def, List.length_flatten, List.map_map, Function.comp_def, mul_comm]
  have hlen : ∀ X : List κ, X.length = (v ++ pairSigns q).length →
      (permuteBy w X).length = u.length + 2 * r := fun X hX => by
    have := congrArg List.length hp
    simp only [length_permuteBy, List.length_append, length_pairSigns] at this hX ⊢
    omega
  rw [readWord, List.foldl_append, List.foldl_append, foldl_readSlab_cups_right v bot hb]
  constructor
  · rintro ⟨acc, h⟩
    by_cases hq : q ≤ new.length
    · rw [if_pos hq] at h
      have hX : (bot ++ (new.take q).flatMap fun a => [a, a]).length =
          (v ++ pairSigns q).length := by
        simp [hdup, hb, length_pairSigns, min_eq_left hq]
      obtain ⟨a, ha⟩ := hcross _ hX (new.drop q)
      rw [ha] at h
      obtain ⟨top', kl, hkl, e, hst⟩ := (foldl_readSlab_caps_right u r _ _ _ (hlen _ hX) _).1 h
      simp only [Prod.mk.injEq] at hst
      have hn : new.length ≤ q := List.drop_eq_nil_iff.1 hst.2.1.symm
      refine ⟨le_antisymm hn hq, kl, hkl, ?_⟩
      rw [List.take_of_length_le hn] at e
      rw [e, hst.1]
    · rw [if_neg hq, readSlab_foldl_none, readSlab_foldl_none] at h
      cases h
  · rintro ⟨rfl, kl, hkl, e⟩
    rw [if_pos le_rfl, List.take_length, List.drop_length]
    have hX : (bot ++ new.flatMap fun a => [a, a]).length =
        (v ++ pairSigns new.length).length := by
      simp [hdup, hb, length_pairSigns]
    obtain ⟨a, ha⟩ := hcross _ hX []
    refine ⟨a, ?_⟩
    rw [ha]
    exact (foldl_readSlab_caps_right u r _ _ _ (hlen _ hX) _).2 ⟨top, kl, hkl, e, rfl⟩

namespace QTangleDecomposition

variable {X : Type} [DecidableEq X] (D : QTangleDecomposition X)
  {bot top new : List κ} {acc : List (ℤ × κ × κ)}

omit [DecidableEq X] in
/-- In a diagram without circles every cup is labelled as some component. -/
private theorem mem_range_of_readWord (hopen : ∀ x, D.closed x = false) {ν : X → κ}
    (hbot : (D.cutComponents (Fin.last _)).map ν = bot)
    (htop : (D.cutComponents 0).map ν = top)
    (hread : readWord D.slabWord bot new = some (top, [], acc)) :
    ∀ a ∈ new, a ∈ Set.range ν := by
  suffices key : ∀ j ≤ D.levels.length, ∀ x, D.readBelow bot new j = some x →
      ∀ a ∈ new, a ∈ Set.range ν ∨ a ∈ x.2.1 by
    intro a ha
    refine (key 0 (Nat.zero_le _) (top, [], acc) ?_ a ha).resolve_right (List.not_mem_nil)
    rw [readBelow, slabsBelow_zero, hread]
  intro j hj
  induction hn : D.levels.length - j generalizing j with
  | zero =>
    obtain rfl : j = D.levels.length := by omega
    intro x hx a ha
    rw [readBelow, slabsBelow_length, readWord, List.foldl_nil, Option.some.injEq] at hx
    exact Or.inr (hx ▸ ha)
  | succ n ih =>
    intro x hx a ha
    have hj' : j < D.levels.length := by omega
    obtain ⟨ns, m, c, ns', m', c', hx₀, hy, h⟩ := D.readBelow_step hread hj'
    rw [hy, Option.some.injEq] at hx
    subst hx
    rcases ih (j + 1) hj' (by omega) _ hx₀ a ha with h' | h'
    · exact Or.inl h'
    revert h
    induction hsh : D.levels[j].shape using Level.Shape.kind_cases with
    | crossing =>
      rintro ⟨u, v, rest, -, -, -, -, rfl⟩
      exact Or.inr h'
    | cap =>
      rintro ⟨u, rest, -, -, -, -, rfl⟩
      exact Or.inr h'
    | move =>
      rintro ⟨-, -, rfl⟩
      exact Or.inr h'
    | @cup t i hi =>
      rintro ⟨b, hlen, rfl, -, rfl⟩
      rcases List.mem_cons.1 h' with rfl | h'
      · left
        have hw := (Level.Shape.width_cup t i hi).1
        have hi' : i < t.length := hi
        obtain ⟨z, -, hz⟩ := D.exists_compAt
          ((mem_cut_above hj').2 (by rw [hsh]; omega) :
            (j, i) ∈ QTangle.points D.top D.levels)
        have hlab := D.labelAt_eq hread hopen hbot htop hz
        rw [labelAt, hy, Option.bind_some, getElem?_take_append _ hlen, if_neg (lt_irrefl i),
          Nat.sub_self] at hlab
        exact ⟨z, (Option.some.inj hlab).symm⟩
      · exact Or.inr h'

end QTangleDecomposition

/-- **Words of a tangle without circles are read, with the names of the arcs on all cups.** -/
theorem exists_platWord_readings {g f : ℕ} {S : FramedTangleB (g + f) 0} {x : CobordismClass g f}
    (hx : IsPresentedClass S x) :
    let bots := (((List.finRange f).flatMap fun i => [Sum.inr i, Sum.inr i]).map
      (Sum.inl : ArcIndex g f → ArcIndex g f ⊕ Fin 0))
    let tops := (((List.finRange g).flatMap fun i => [Sum.inl i, Sum.inl i]).map
      (Sum.inl : ArcIndex g f → ArcIndex g f ⊕ Fin 0))
    ∃ W, PresentsWord (pairSigns f) (pairSigns g) W x ∧
      ∀ W', SameHom (pairSigns f) (pairSigns g) W W' →
        (∃ new acc, readWord W' bots new = some (tops, [], acc)) ∧
        ∀ new acc, readWord W' (bots.map some) new = some (tops.map some, [], acc) →
          none ∉ new := by
  intro bots tops
  obtain ⟨B, M, hB, hM, hx'⟩ := id hx
  obtain ⟨D₀, hD₀, ht₀, hb₀⟩ := QTangleDecomposition.exists_presents_boundary hB
    (CylinderLie.leftBracketedWord g) (CylinderLie.leftBracketedWord f)
    (CylinderLie.length_word g) (CylinderLie.length_word f)
  have ht : boundarySigns D₀.top = pairSigns g := by
    rw [ht₀, boundarySigns_bulletWord, CylinderLie.length_word]; rfl
  have hb : boundarySigns D₀.bottom = pairSigns f := by
    rw [hb₀, boundarySigns_bulletWord, CylinderLie.length_word]; rfl
  have hP := PresentsWord.of_diagram hB.hasStandardEnds hD₀ hx
  rw [hb, ht] at hP
  refine ⟨_, hP, fun W' hW' => ?_⟩
  have hp₀ : IsPath (pairSigns f) D₀.slabWord (pairSigns g) := hP.isPath
  obtain ⟨t, b, htt, hbb⟩ : ∃ t b : NonAssocWord Bool,
      boundarySigns t = pairSigns g ∧ boundarySigns b = pairSigns f := ⟨_, _, ht, hb⟩
  have hC : (FramedHom.stacking.real (ofWord W' hW'.right)).IsClassOf S := by
    rw [← hW'.eq hp₀ hW'.right, FramedHom.Stacking.real_ofWord]
    exact (show ∀ (a b : List Bool) (_ : boundarySigns D₀.bottom = a)
        (_ : boundarySigns D₀.top = b) (h : IsPath a D₀.slabWord b),
        (FramedHom.stacking.wordClass D₀.slabWord h).IsClassOf S by
      rintro a b rfl rfl h
      exact hD₀.isClassOf_slabWord) _ _ hb ht hp₀
  rw [FramedHom.Stacking.real_ofWord] at hC
  obtain ⟨n, D₁, hW₁, rfl, rfl⟩ := exists_slabWord_eq (t := t) (b := b)
    (htt ▸ hbb ▸ hW'.right)
  obtain ⟨D, hl, htop, hbot, hD⟩ := QTangleDecomposition.exists_presents_of_isClassOf D₁
    (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin 0))) hW₁ hbb htt hC
  have hword : D.slabWord = W' := by
    rw [← hW₁, QTangleDecomposition.slabWord, QTangleDecomposition.slabWord, hl]
  have hE := hB.hasStandardEnds
  have h0 := hE.cutComponents_eq hD true (n := g) Sum.inl
    (fun i r => by simp [endPlace, pairRank_eq]) (by
      rw [QTangleDecomposition.lineCut, if_pos rfl, D.cutSigns_zero, htop, htt])
  have h1 := hE.cutComponents_eq hD false (n := f) Sum.inr
    (fun i r => by simp [endPlace, pairRank_eq]) (by
      rw [QTangleDecomposition.lineCut, if_neg (by simp), D.cutSigns_length, hbot, hbb])
  obtain ⟨new, acc, hread⟩ := D.exists_readWord_slabWord
  refine ⟨⟨new, acc, by
      rw [← hword, ← show _ = bots from h1, ← show _ = tops from h0]; exact hread⟩,
    fun new acc hread' hn => ?_⟩
  rw [← hword] at hread'
  obtain ⟨z, hz⟩ := D.mem_range_of_readWord
    (fun z => (hD.closed_eq_isRight z).trans (by rcases z with z | z <;> [rfl; exact z.elim0]))
    (ν := some) (congrArg (List.map some) h1) (congrArg (List.map some) h0) hread' none hn
  exact Option.some_ne_none z hz

end FiniteTypeFoundations

end
