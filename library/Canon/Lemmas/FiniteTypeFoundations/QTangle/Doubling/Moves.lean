/-
Doubles of runs of moves of brackets.
-/
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Doubling.Beside
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Doubling.Comb
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Coherence

/-!
# Doubles of runs of moves

A diagram that only moves brackets has vertical strands, and its value re-brackets its upper word
into its lower word. So runs of moves between doubled words are doubles of runs of moves.

## Main results

* `FiniteTypeFoundations.QTangleDecomposition.exists_verticals`: the value of a run of moves.
* `FiniteTypeFoundations.QTangleDecomposition.isDouble_of_moves`
-/

noncomputable section

namespace FiniteTypeFoundations.QTangleDecomposition

open Kontsevich StrandChord
open StrandChord.CompletedChordAlgebra (pull glue)

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {R : Type*}
  [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}

/-- **The value of a run of moves** on its vertical strands. -/
theorem exists_verticals (hΦ : IsAssociator R Φ) {D : QTangleDecomposition X}
    (hm : ∀ l ∈ D.levels, IsMove l) :
    ∃ p : Fin (Level.signList D.top).length ≃ X, (∀ x, D.closed x = false) ∧
      (∀ i, D.entryPlace (p i) = (!(Level.signList D.top)[i], (i : ℕ))) ∧
      (∀ i, D.exitPlace (p i) = ((Level.signList D.top)[i], (i : ℕ))) ∧
      D.withNu Φ D.numMinima = glue R (fun i => (p i, 0)) (fun i => !(Level.signList D.top)[i])
        ((wordComb hΦ (Level.signList D.top).length D.top *
          (wordComb hΦ (Level.signList D.top).length D.bottom)⁻¹ :
            (CompletedChordAlgebra R (Fin (Level.signList D.top).length))ˣ) :
          CompletedChordAlgebra R (Fin (Level.signList D.top).length)) := by
  obtain ⟨n, P, h0, ht0, -⟩ := exists_of_levels D.top D.top [] (by simp)
  have h := isExpansion_moves hm h0 (by rw [ht0])
  have hcl : ∀ y, P.closed y = false := fun y => (eq_singleton_of_levels_eq_nil P h0 y).1
  obtain ⟨e, hmatch, he⟩ := h.exists_naming hcl
  let q : Fin (Level.signList D.top).length → P.Strand := fun i =>
    ⟨(0, i), (boundary_mem_points_iff P true i).mpr (by rw [if_pos rfl, ht0]; exact i.2)⟩
  have hq : ∀ i, (0, (i : ℕ)) ∈ P.walk (P.componentOf (q i)) := fun i =>
    (P.componentOf_eq_iff (q i) _).mp rfl
  have hw : ∀ i, P.walk (P.componentOf (q i)) = [(0, (i : ℕ))] := fun i => by
    have h1 := (eq_singleton_of_levels_eq_nil P h0 (P.componentOf (q i))).2
    have h2 := hq i
    rw [h1, List.mem_singleton] at h2
    rw [h1, h2]
  have hup : ∀ i : Fin (Level.signList D.top).length,
      P.isUp (0, (i : ℕ)) = (Level.signList D.top)[i] := fun i => by
    have := isUp_boundary P true i
    rw [if_pos rfl, if_pos rfl, ht0] at this
    rw [this, List.getD_eq_getElem _ _ i.2]
    rfl
  have hb : Function.Bijective fun i => P.componentOf (q i) := by
    constructor
    · intro i j hij
      have := hw i
      rw [show P.componentOf (q i) = P.componentOf (q j) from hij, hw j] at this
      simpa [Fin.ext_iff, eq_comm] using this
    · intro y
      have h1 := (eq_singleton_of_levels_eq_nil P h0 y).2
      have h2 : (0, (P.entryPlace y).2) ∈ P.walk y := by rw [h1]; exact List.mem_singleton_self _
      have h3 := (boundary_mem_points_iff P true _).mp ((P.walk_nodup y).2 _ h2)
      rw [if_pos rfl, ht0] at h3
      exact ⟨⟨_, h3⟩, (P.componentOf_eq_iff _ y).mpr h2⟩
  refine ⟨(Equiv.ofBijective _ hb).trans e.symm, h.closed_eq_false hcl, fun i => ?_, fun i => ?_,
    ?_⟩
  · refine (hmatch.entry _ (hcl _)).trans ?_
    simp only [Equiv.ofBijective_apply, entryPlace, hw, List.headD_cons, hup]
  · refine (hmatch.exit _ (hcl _)).trans ?_
    simp only [Equiv.ofBijective_apply, exitPlace, hw, List.getLastD_cons, List.getLastD_nil, hup]
  · have hnu : D.withNu Φ D.numMinima = D.compositeValue Φ := by
      have hz : D.numMinima = fun _ => 0 := funext fun x => by
        simp [numMinima_eq_countP, cupPoints_moves hm]
      rw [withNu, hz]
      simp [onComponent]
    have hval := h.compositeValue_renamed_eq hcl he Φ
    rw [value_moves hm h hΦ, CompletedChordAlgebra.glue_pull_of_injective (e := q)
      (fun s i => by
        rw [cutStrands_eq_some_iff]
        exact ⟨fun hs => Subtype.ext hs.symm, fun hs => hs ▸ rfl⟩) (piece_injective P)] at hval
    have hback : D.compositeValue Φ =
        pull R (fun x => some (e x)) ((D.renamed e).compositeValue Φ) := by
      rw [compositeValue_renamed, CompletedChordAlgebra.pull_pull]
      simp [CompletedChordAlgebra.pull_some]
    rw [hnu, hback, hval, CompletedChordAlgebra.pull_glue_of_injective (e := e.symm)
      (p := fun i => P.piece (q i))
      (fun k i => by rw [Option.some_inj, Equiv.symm_apply_eq, eq_comm])
      (fun i j hij => hb.1 (congrArg Prod.fst hij))]
    refine congrArg₂ (fun p r => glue R p r _) (funext fun i => ?_) (funext fun i => ?_)
    · refine Prod.ext rfl ?_
      show (P.walk (P.componentOf (q i))).idxOf (0, (i : ℕ)) = 0
      rw [hw]
      simp
    · exact congrArg (! ·) (hup i)

/-- A copy has the sign of its letter. -/
theorem getElem?_source {l : List (Bool × Bool)} {i : ℕ} (hi : i < (l.flatMap copies).length) :
    (l.flatMap copies)[i]? = (l.map Prod.fst)[source l i]? := by
  induction l generalizing i with
  | nil => simp at hi
  | cons s l ih =>
    rw [List.flatMap_cons, source, List.map_cons]
    split_ifs with h
    · rw [List.getElem?_append_left h]
      rcases s with ⟨s, _ | _⟩
      · obtain rfl : i = 0 := by simpa [copies] using h
        rfl
      · obtain rfl | rfl : i = 0 ∨ i = 1 := by simp [copies] at h; omega
        · rfl
        · rfl
    · rw [List.flatMap_cons, List.length_append] at hi
      rw [List.getElem?_append_right (by omega), ih (by omega), List.getElem?_cons_succ]

/-- **Runs of moves between doubled words are doubles of runs of moves.** -/
theorem isDouble_of_moves (hΦ : IsAssociator R Φ) (χ : (CompletedChordAlgebra R (Fin 2))ˣ)
    {t b : NonAssocWord (Bool × Bool)} (hs : markedSigns t = markedSigns b)
    {D : QTangleDecomposition X} {D' : QTangleDecomposition Y} (hm : ∀ l ∈ D.levels, IsMove l)
    (hm' : ∀ l ∈ D'.levels, IsMove l) (ht : D.top = plainWord t) (hb : D.bottom = plainWord b)
    (ht' : D'.top = doubleWord t) (hb' : D'.bottom = doubleWord b) : D.IsDouble Φ χ t b D' := by
  obtain ⟨p, hc, he, hx, hv⟩ := exists_verticals hΦ hm
  obtain ⟨p', hc', he', hx', hv'⟩ := exists_verticals hΦ hm'
  have hN : (Level.signList D.top).length = (markedSigns t).length := by
    rw [ht, length_signList_plainWord]
  have hN' : (Level.signList D'.top).length = ((markedSigns t).flatMap copies).length := by
    rw [ht', length_signList_doubleWord]
  let σ : Fin (Level.signList D'.top).length → Fin (Level.signList D.top).length := fun i =>
    ⟨source (markedSigns t) i, (source_lt _ (i.2.trans_eq hN')).trans_eq hN.symm⟩
  have hsign : ∀ i, (Level.signList D'.top)[i] = (Level.signList D.top)[σ i] := fun i => by
    have h1 := getElem?_source (l := markedSigns t) (i.2.trans_eq hN')
    rw [← boundarySigns_doubleWord, ← boundarySigns_plainWord, ← ht, ← ht', boundarySigns,
      boundarySigns, List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem i.2,
      List.getElem?_eq_getElem (σ i).2, Option.map_some, Option.map_some, Option.some_inj,
      Bool.not_inj_iff] at h1
    exact h1
  have hplace : ∀ e : Bool × ℕ, sourcePlace t b e = (e.1, source (markedSigns t) e.2) := by
    rintro ⟨_ | _, i⟩
    · exact congrArg (fun l => (false, source l i)) hs.symm
    · rfl
  refine ⟨ht, hb, ht', hb', hc, hc', fun y => p (σ (p'.symm y)), fun y => ?_, fun y => ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := p'.surjective y
    simp only [p'.symm_apply_apply, he, he', hplace, hsign]
    rfl
  · obtain ⟨i, rfl⟩ := p'.surjective y
    simp only [p'.symm_apply_apply, hx, hx', hplace, hsign]
    rfl
  · have hturn : D.halfTurns = 0 := by
      funext x
      obtain ⟨i, rfl⟩ := p.surjective x
      rw [halfTurns, he, hx]
      cases (Level.signList D.top)[i] <;> rfl
    have hcomb := wordComb_doubleWord_mul_inv hΦ (Level.signList D.top).length
      (Level.signList D'.top).length hs hN.ge
    rw [← ht, ← hb, ← ht', ← hb'] at hcomb
    rw [hturn, CompletedChordAlgebra.fibreTwist_zero, Units.val_one, one_mul, hv, hv', hcomb]
    refine (CompletedChordAlgebra.pull_glue R (fun i j h => p.injective (Prod.mk.inj h).1)
      (fun i j h => p'.injective (Prod.mk.inj h).1) (fun a s ha => ?_) (fun s k hk => ?_) _).symm
    · obtain ⟨h1, h2⟩ := Option.dite_none_right_eq_some.mp ha
      obtain rfl : σ a = s := Option.some.inj h2
      exact ⟨congrArg (fun i => some (p (σ i))) (p'.symm_apply_apply a), rfl,
        congrArg (! ·) (hsign a)⟩
    · have h1 : σ (p'.symm k) = s := p.injective (Option.some.inj hk)
      exact ⟨p'.symm k, (dif_pos (σ (p'.symm k)).2).trans (congrArg some h1),
        p'.apply_symm_apply k⟩

end FiniteTypeFoundations.QTangleDecomposition

end
