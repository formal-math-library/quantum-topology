/-
Words of slabs without circles present Lagrangian classes with the linking of their crossings.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.Word
import Canon.Lemmas.FurtherTheory.RealisedLinking
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.RealisedClass

/-!
# Classes of read words

A word of slabs from the pairs of the bottom arcs to those of the top arcs, with one cup for each
top arc, is the word of a tangle with standard ends.  If its crossings give no linking between top
arcs, it presents a Lagrangian class, with the linking that they give.

## Main results

* `FiniteTypeFoundations.exists_presentsWord_of_readWord`.
-/

open TangleB Matrix
open Autonomous.WordCat (Slab IsPath)

noncomputable section

namespace FiniteTypeFoundations

variable {κ κ' : Type*} [DecidableEq κ] [DecidableEq κ'] {n m : ℕ}

/-- A reading with its labels replaced along an injection. -/
theorem readWord_map {e : κ → κ'} (he : Function.Injective e) (W : List (Slab RibbonCat.sig))
    (bot new : List κ) : readWord W (bot.map e) (new.map e) = (readWord W bot new).map fun x =>
      (x.1.map e, x.2.1.map e, x.2.2.map fun c => (c.1, e c.2.1, e c.2.2)) := by
  let G : List κ × List κ × List (ℤ × κ × κ) → List κ' × List κ' × List (ℤ × κ' × κ') :=
    fun x => (x.1.map e, x.2.1.map e, x.2.2.map fun c => (c.1, e c.2.1, e c.2.2))
  have step : ∀ (S : Slab RibbonCat.sig) (st : Option (List κ × List κ × List (ℤ × κ × κ))),
      readSlab (st.map G) S = (readSlab st S).map G := by
    rintro ⟨l, s, r⟩ (_ | ⟨ns, nw, acc⟩)
    · rfl
    rcases s with ⟨p, s, t⟩ | s | s
    · rcases hd : ns.drop l.length with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;>
        simp [readSlab, G, ← List.map_drop, ← List.map_take, hd]
    · rcases nw with _ | ⟨c, nw⟩
      · simp [readSlab, G]
      · by_cases h : l.length ≤ ns.length <;>
          simp [readSlab, G, ← List.map_drop, ← List.map_take, h]
    · rcases hd : ns.drop l.length with _ | ⟨a, _ | ⟨b, rest⟩⟩
      · simp [readSlab, G, ← List.map_drop, hd]
      · simp [readSlab, G, ← List.map_drop, hd]
      · by_cases h : a = b <;>
          simp [readSlab, G, ← List.map_drop, ← List.map_take, hd, h, he.eq_iff]
  have key : ∀ (W : List (Slab RibbonCat.sig)) st, W.foldl readSlab (Option.map G st) =
      (W.foldl readSlab st).map G := fun W => by
    induction W with
    | nil => exact fun _ => rfl
    | cons S W ih => exact fun st => by rw [List.foldl_cons, List.foldl_cons, step, ih]
  exact key W (some (bot, new, []))

/-- The weights of a reading with replaced labels. -/
theorem labelWeight_map {e : κ → κ'} (he : Function.Injective e) (u v : κ)
    (acc : List (ℤ × κ × κ)) :
    labelWeight (e u) (e v) (acc.map fun c => (c.1, e c.2.1, e c.2.2)) = labelWeight u v acc := by
  simp [labelWeight, labelPair, List.map_map, Function.comp_def, he.eq_iff]

omit [DecidableEq κ] in
/-- The signs of two ends for each label are those of pairs. -/
theorem map_snd_pairEnds (ms : List κ) :
    (pairEnds ms).map Prod.snd = pairSigns ms.length := by
  induction ms using List.reverseRecOn with
  | nil => rfl
  | append_singleton ms a ih =>
    rw [pairEnds, List.flatMap_append, List.map_append, ← pairEnds, ih, List.length_append,
      List.length_singleton, pairSigns, pairSigns, List.replicate_succ', List.flatten_append]
    rfl

omit [DecidableEq κ] in
/-- Two ends for each label have that label. -/
theorem map_fst_pairEnds (ms : List κ) :
    (pairEnds ms).map Prod.fst = ms.flatMap fun a => [a, a] := by
  simp [pairEnds, List.map_flatMap]

/-- **A read word presents a class with the linking of its crossings.** -/
theorem exists_presentsWord_of_readWord (W : List (Slab RibbonCat.sig))
    (h : IsPath (pairSigns m) W (pairSigns n)) {new : List (ArcIndex n m)}
    {acc : List (ℤ × ArcIndex n m × ArcIndex n m)} {A : Matrix (Fin n) (Fin m) ℤ}
    {B : Matrix (Fin m) (Fin m) ℤ}
    (hread : readWord W ((List.finRange m).flatMap fun i => [Sum.inr i, Sum.inr i]) new =
      some ((List.finRange n).flatMap fun i => [Sum.inl i, Sum.inl i], [], acc))
    (hperm : new.Perm ((List.finRange n).map Sum.inl))
    (hw : ∀ u v, labelWeight u v acc =
      (if u = v then 1 else 2) * fromBlocks 0 A A.transpose B u v) :
    ∃ c : LagrangianClass n m, PresentsWord (pairSigns m) (pairSigns n) W c.1 ∧
      c.HasLinking (fromBlocks 0 A A.transpose B) := by
  let e : ArcIndex n m → ArcIndex n m ⊕ Fin 0 := Sum.inl
  let tops : List (ArcIndex n m ⊕ Fin 0) := List.ofFn fun j => .inl (.inl j)
  let bots : List (ArcIndex n m ⊕ Fin 0) := List.ofFn fun j => .inl (.inr j)
  let circs : List (ArcIndex n m ⊕ Fin 0) := List.ofFn fun j => .inr j
  have hends : ∀ {l : ℕ} (i : Fin l → ArcIndex n m),
      (pairEnds (List.ofFn fun j => e (i j))).map Prod.fst =
        ((List.finRange l).flatMap fun j => [i j, i j]).map e := fun i => by
    rw [map_fst_pairEnds, List.ofFn_eq_map, List.flatMap_map, List.map_flatMap]
    rfl
  have hread' := readWord_map (e := e) Sum.inl_injective W
    ((List.finRange m).flatMap fun i => [Sum.inr i, Sum.inr i]) new
  rw [hread, Option.map_some, ← hends, ← hends] at hread'
  have hsig : ∀ ms : List (ArcIndex n m ⊕ Fin 0), ∀ l, ms.length = l →
      (pairEnds ms).map Prod.snd = pairSigns l := by
    rintro ms l rfl
    exact map_snd_pairEnds ms
  have hbots := hsig bots m List.length_ofFn
  have htops := hsig tops n List.length_ofFn
  obtain ⟨S, hS, D, hD, ⟨hDW, hDb⟩, hwr⟩ := exists_standardEnds_of_readWord (tops := tops)
    (bots := bots) (circs := circs) rfl rfl rfl (W := W) (hbots ▸ htops ▸ h)
    (new := new.map e) ((hperm.map e).trans (by
      simp [tops, circs, e, List.ofFn_eq_map, List.map_map, Function.comp_def]))
    hread'
  obtain ⟨S', x, hS', hD', hx, -⟩ := hS.exists_presents_isPresentedClass hD
  obtain ⟨M, hMx, hM⟩ := hx.exists_isLinkingMatrix hD'
    (L := fromBlocks 0 A A.transpose B) fun a b => by
      rw [hwr, labelWeight_map Sum.inl_injective, hw]
  subst hMx
  refine ⟨⟨_, M, rfl, hM.isLagrangian fun i j => by simp⟩,
    ⟨0, S', D, hS', hD', hx, hDb.trans hbots, hDW ▸ h, h, ?_⟩, M, rfl, hM⟩
  simp only [hDW]

end FiniteTypeFoundations

end
