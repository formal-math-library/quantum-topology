import Canon.Bridge.Proofs.LMO.Iota
import Canon.Aarhus.Proofs.ForestClosure
import Canon.Lemmas.ChordDiagram.LinesWord
import Canon.Lemmas.LMO.Iota
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.SymmetricVanishing

/-!
# The maps `ι_n` on chord diagrams and their closures

A diagram on intervals without vertices, closed to circles, is a chord diagram. The map `j_n`
takes on it the value of the map `ι_n` of Le, Murakami and Ohtsuki on that chord diagram: this is
the compatibility of the two uses of the elements `T_m^n` in Proposition 1.2 of Bar-Natan,
Garoufalidis, Rozansky and Thurston, The Århus integral of rational homology 3-spheres III.

## Main results

* `LMO.jValue_eq_code`: a diagram of chords has the value of the formula on its Gauss code.
* `LMO.jValue_eq_withLoop`: the value is that of `ι_n` on the chord diagram of the code.
* `LMO.jValue_eq_withLoop_ofLines`: the same for a set of chords on lines.
* `LMO.jMap_of`: the map on the class of a diagram, for intervals and circles alike.
-/

noncomputable section

open Jacobi Canon.FiniteType Canon.FiniteType.LeggedGraph

namespace LMO

variable {R : Type} [CommRing R] [Algebra ℚ R] {k : ℕ}

/-- The map `j_n` on the class of a diagram; it is the same for intervals and for circles, so it
does not see whether the skeleton is closed. -/
@[simp]
theorem jMap_of {κ : Fin k → SiteKind} (δ : R) (n : ℕ)
    (hκ : ∀ i, κ i = SiteKind.interval ∨ κ i = SiteKind.circle) (D : TangleDiagram (Fin k)) :
    jMap R κ δ n hκ (TangleSpace.of R κ D) = jValue R δ n D :=
  TangleSpace.lift_of ..

/-- A diagram of chords has the value of the formula of `ι_n` on every code that gives the two
ends of each chord, and no other two legs, the same letter. -/
theorem jValue_eq_code (δ : R) (n : ℕ) (D : TangleDiagram (Fin k)) [IsEmpty D.V] (c : D.L → ℕ)
    (hc : ∀ l l', l ≠ l' → (c l = c l' ↔ D.graph.pair (Sum.inr l) = Sum.inr l'))
    (w : Fin k → List ℕ) (hw : ∀ i, (D.legs i).map c = w i) :
    jValue R δ n D = iota.code R δ n w := by
  classical
  obtain rfl : w = fun i => (D.legs i).map c := (funext hw).symm
  have hp : ∀ l, ∃ l', D.graph.pair (Sum.inr l) = Sum.inr l' := fun l => by
    rcases h : D.graph.pair (Sum.inr l) with ⟨v, -⟩ | l'
    · exact isEmptyElim v
    · exact ⟨l', rfl⟩
  choose p hp using hp
  have hpp : ∀ l, p (p l) = l := fun l => Sum.inr_injective (by rw [← hp, ← hp, D.graph.pair_pair])
  have hpne : ∀ l, p l ≠ l := fun l h => D.graph.pair_ne (Sum.inr l) (by rw [hp, h])
  set τ : LegPairing D.L := ⟨Function.Involutive.toPerm p hpp, hpp, hpne⟩
  set ws := List.ofFn fun i => (D.legs i).map c with hws
  obtain ⟨Φ, hl, hF⟩ := exists_circleForests_eq R n c D.legs ws hws
  set X := iota.forestCircles R n (ws.map List.length)
  set P : D.L ≃ Fin (ws.map List.length).sum := D.legPlaces.symm.trans Φ
  have hlP : ∀ l, letters ws (P l) = c l := fun l => by
    refine (hl (D.legPlaces.symm l)).trans (congrArg c ?_)
    exact D.legPlaces.apply_symm_apply l
  set τ' : LegPairing (Fin (ws.map List.length).sum) := LegPairing.congr P τ
  have hτ' : ∀ l, τ'.1 (P l) = P (p l) := fun l => LegPairing.congr_apply P τ l
  have hpartner : partnerOn (letters ws) = ⇑τ'.1 := by
    funext q
    obtain ⟨l, rfl⟩ := P.surjective q
    refine partnerOn_eq_of (τ'.2.2 _) ?_ fun r hr hrq => ?_
    · rw [hτ', hlP, hlP, eq_comm, hc l (p l) (hpne l).symm, hp]
    · obtain ⟨l', rfl⟩ := P.surjective r
      rw [hlP, hlP] at hrq
      have h := (hc l l' fun e => hr (congrArg P e.symm)).1 hrq.symm
      rw [hp] at h
      rw [hτ', Sum.inr_injective h]
  have hsign : (-1 : R) ^ (∑ i, (D.legs i).length) = 1 := by
    have hcard : ∑ i, (D.legs i).length = Fintype.card D.L := by
      rw [← Fintype.card_congr D.legPlaces, Fintype.card_sigma]
      exact (Finset.sum_congr rfl fun i _ => Fintype.card_fin (D.legs i).length).symm
    rw [hcard]
    exact (Canon.FiniteType.LeggedGraph.even_card_of_pairing τ).neg_one_pow
  rw [hsign, one_smul] at hF
  have hG : Space.legged R D.L (D.graph.cls R) =
      mapLegsCls R P.symm (cls R (Canon.FiniteType.LMO.chordGraph τ')) := by
    rw [Space.legged_cls, mapLegsCls_chordGraph,
      show LegPairing.congr P.symm τ' = τ from Subtype.ext (Equiv.ext fun l => by
        rw [← P.symm_apply_apply l, LegPairing.congr_apply, hτ', P.symm_apply_apply,
          P.symm_apply_apply]; rfl),
      ← cls_mapVertices (R := R) (Canon.FiniteType.LMO.chordGraph τ)
        (Equiv.equivOfIsEmpty Empty D.V)]
    refine congrArg _ (LeggedGraph.eq_of_mate fun x => ?_)
    rcases x with ⟨v, -⟩ | l
    · exact isEmptyElim v
    · exact hp l
  have hplaced : placedForests R n D = mapLegsCls R P.symm (Space.legged R _ X) := by
    rw [placedForests, ← hF, mapLegsCls_trans]
    congr 2
    refine Equiv.ext fun z => ?_
    change _ = D.legPlaces (Φ.symm (Φ z))
    exact congrArg D.legPlaces (Φ.symm_apply_apply z).symm
  have hne : IsEmpty {q // τ'.1 q = q} := ⟨fun q => τ'.2.2 q.1 q.2⟩
  rw [iota.code_eq_codeList, codeList, pairGlue,
    glueAll_congr R _ _ (fun q => τ'.2.1 q) hpartner, glueAll_of_forall_ne R _ _ τ'.2.2,
    jValue, hG, hplaced, pairCls_mapLegsCls, LinearEquiv.symm_apply_eq,
    Space.legged_contract _ _ τ'.2.1 τ'.2.2, pairCls_comm, pairCls_chordGraph]

/-- A diagram of chords has the value of `ι_n` on the chord diagram of its code. -/
theorem jValue_eq_withLoop (δ : R) (n : ℕ) (D : TangleDiagram (Fin k)) [IsEmpty D.V] (c : D.L → ℕ)
    (hc : ∀ l l', l ≠ l' → (c l = c l' ↔ D.graph.pair (Sum.inr l) = Sum.inr l'))
    (h : ChordDiagram.IsCode fun i => (D.legs i).map c) :
    jValue R δ n D =
      iota.withLoop R δ n k (ChordDiagram.Space.of R (ChordDiagram.OnCircles.mk _ h)) := by
  rw [jValue_eq_code δ n D c hc _ fun _ => rfl, iota_of_mk]

open ChordDiagram in
/-- A diagram whose legs are the end points of a set of chords on a line shared among circles,
on each circle in increasing order, has the value of `ι_n` on the class of that set. -/
theorem jValue_eq_withLoop_ofLines {K : Type*} [LinearOrder K] (δ : R) (n : ℕ)
    (D : TangleDiagram (Fin k)) [IsEmpty D.V] (circ : K → Fin k) {U : Finset (Sym2 K)}
    (hU : IsChordSet U) (f : D.L → K) (hf : Function.Injective f)
    (hs : ∀ i, (D.legs i).map f = ((chordPoints U).filter fun z => circ z = i).sort (· ≤ ·))
    (hp : ∀ l l', D.graph.pair (Sum.inr l) = Sum.inr l' → s(f l, f l') ∈ U) :
    jValue R δ n D = iota.withLoop R δ n k (Space.ofLines R circ U) := by
  have hmate : ∀ l, ∃ l', D.graph.pair (Sum.inr l) = Sum.inr l' := fun l => by
    rcases h : D.graph.pair (Sum.inr l) with ⟨v, -⟩ | l'
    · exact isEmptyElim v
    · exact ⟨l', rfl⟩
  choose p hmate using hmate
  have hat : ∀ l, chordsAt U (f l) = {s(f l, f (p l))} := fun l =>
    hU.chordsAt_eq (hp l (p l) (hmate l)) (Sym2.mem_mk_left _ _)
  have hc : ∀ l l', l ≠ l' → ((lineLetters U).idxOf (chordsAt U (f l)) =
      (lineLetters U).idxOf (chordsAt U (f l')) ↔ D.graph.pair (Sum.inr l) = Sum.inr l') := by
    intro l l' hne
    have hmem : chordsAt U (f l) ∈ lineLetters U :=
      List.mem_map.mpr ⟨f l, (Finset.mem_sort _).mpr
        (mem_chordPoints.mpr ⟨_, hp l _ (hmate l), Sym2.mem_mk_left _ _⟩), rfl⟩
    rw [List.idxOf_inj hmem, hat, hat, Finset.singleton_inj, Sym2.eq_iff, hmate,
      Sum.inr.injEq, hf.eq_iff, hf.eq_iff, hf.eq_iff, hf.eq_iff]
    constructor
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact absurd h hne
      · exact h
    · intro h
      refine Or.inr ⟨?_, h⟩
      have h' := D.graph.pair_pair (Sum.inr l)
      rw [hmate, h, hmate] at h'
      exact (Sum.inr_injective h').symm
  have hw : (fun i => (D.legs i).map fun l => (lineLetters U).idxOf (chordsAt U (f l))) =
      linesWord circ U := funext fun i => by
    rw [linesWord, linesLetters, ← hs i, List.map_map, List.map_map]
    rfl
  have hcode : IsCode (linesWord circ U) := hU.isCode_linesLetters_map circ (lineLetters U).idxOf
    fun s hs' t _ h => (List.idxOf_inj hs').1 h
  rw [jValue_eq_code δ n D _ hc _ (congrFun hw), Space.ofLines,
    Space.ofWords_of_isCode R hcode, iota_of_mk]

end LMO

end
