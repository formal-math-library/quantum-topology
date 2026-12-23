import Canon.Algebra.Vertex.Conformal.ModularFunctor
import Canon.Lemmas.Links3.ModularData.Ising

/-!
# φ³-diagrams of the sphere with four punctures

A φ³-diagram of type `(0, 4)` has two trinions, joined by one propagator. For the Ising fusion rules
with `σ` on the four legs it has two labellings, with `1` or `ψ` on the propagator.
-/

noncomputable section

namespace ComplementaryLemmas.FourPointDiagram

open CFT CFT.Phi3Diagram Published3.ModularData

variable (Γ : Phi3Diagram 0 4)

/-- A diagram of the sphere with four punctures has two trinions. -/
theorem vertices_eq : Γ.vertices = 2 := by
  have := Γ.vertices_add_two
  omega

/-- The two ends `a` and `pair a` of the only propagator lie on the two trinions. -/
theorem exists_propagator : ∃ a, (Γ.pair a).1 ≠ a.1 ∧
    ∀ h, Γ.pair h ≠ h → h = a ∨ h = Γ.pair a := by
  classical
  obtain ⟨v, hpos, hv, pair, pp, leg, conn⟩ := Γ
  obtain rfl : v = 2 := by omega
  dsimp only
  have hcard : Fintype.card {h // pair h = h} = 4 := by
    rw [← Fintype.card_congr leg, Fintype.card_fin]
  have hcard' : Fintype.card {h // pair h ≠ h} = 2 := by
    have := Fintype.card_subtype_compl fun h => pair h = h
    rw [hcard, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at this
    exact this
  obtain ⟨w⟩ : (SimpleGraph.fromRel fun v w : Fin 2 =>
    ∃ s t, pair (v, s) = (w, t)).Reachable 0 1 := conn.preconnected 0 1
  have hadj : ∃ s t, pair (0, s) = (1, t) := by
    cases w with
    | cons h _ =>
      rw [SimpleGraph.fromRel_adj] at h
      rename_i u _
      obtain ⟨hne, h⟩ := h
      obtain rfl : u = 1 := by omega
      rcases h with ⟨s, t, h⟩ | ⟨s, t, h⟩
      · exact ⟨s, t, h⟩
      · exact ⟨t, s, by rw [← h, pp]⟩
  obtain ⟨s, t, hst⟩ := hadj
  refine ⟨(0, s), by rw [hst]; exact one_ne_zero, fun h hh => ?_⟩
  have h1 : pair (0, s) ≠ (0, s) := by rw [hst]; simp
  have h2 : pair (pair (0, s)) ≠ pair (0, s) := fun e => h1 (by rw [pp] at e; exact e.symm)
  by_contra! hc
  have : 2 < Fintype.card {h // pair h ≠ h} := by
    refine Fintype.two_lt_card_iff.2 ⟨⟨(0, s), h1⟩, ⟨pair (0, s), h2⟩, ⟨h, hh⟩, ?_, ?_, ?_⟩
    · exact fun e => h1 (congrArg Subtype.val e).symm
    · exact fun e => hc.1 (congrArg Subtype.val e).symm
    · exact fun e => hc.2 (congrArg Subtype.val e).symm
  omega

/-- Every trinion has one end of the propagator and two legs. -/
theorem exists_slot (v : Fin Γ.vertices) : ∃ s, ∀ s', Γ.pair (v, s') ≠ (v, s') ↔ s' = s := by
  obtain ⟨a, ha, h⟩ := exists_propagator Γ
  have h1 : Γ.pair a ≠ a := fun e => ha (congrArg Prod.fst e)
  have h2 : Γ.pair (Γ.pair a) ≠ Γ.pair a := by
    rw [Γ.pair_pair]
    exact h1.symm
  have hv : v = a.1 ∨ v = (Γ.pair a).1 := by
    have h2 := vertices_eq Γ
    have h3 : (Γ.pair a).1.val ≠ a.1.val := fun e => ha (Fin.ext e)
    have h4 := (Γ.pair a).1.isLt
    have h5 := a.1.isLt
    have h6 := v.isLt
    simp only [Fin.ext_iff]
    omega
  rcases hv with rfl | rfl
  · refine ⟨a.2, fun s => ⟨fun hs => ?_, fun hs => hs ▸ h1⟩⟩
    rcases h _ hs with e | e
    · exact congrArg Prod.snd e
    · exact (ha (congrArg Prod.fst e).symm).elim
  · refine ⟨(Γ.pair a).2, fun s => ⟨fun hs => ?_, fun hs => hs ▸ h2⟩⟩
    rcases h _ hs with e | e
    · have h3 := congrArg Prod.fst e
      exact (ha h3).elim
    · exact congrArg Prod.snd e

/-- The numbers of couplings of three of the labels `1`, `σ`, `ψ` in the Ising theory. -/
def couplings (a b d : Fin 3) : ℕ :=
  (![1, !![0, 1, 0; 1, 0, 1; 0, 1, 0], !![0, 0, 1; 0, 1, 0; 1, 0, 0]] :
    Fin 3 → Matrix (Fin 3) (Fin 3) ℕ) a b d

/-- The couplings are given by the Ising fusion rules. -/
theorem couplings_eq (a b d : Fin 3) : (couplings a b d : ℚ) = Ising.rule.N a b d := by
  fin_cases a <;> fin_cases b <;> fin_cases d <;> simp [couplings, Ising.rule]

/-- The label of the propagator: `1` or `ψ`. -/
def inner : Fin 2 → Fin 3 := ![0, 2]

open Classical in
/-- The labels with `σ` on the legs. -/
def label (i : Fin 2) (h : Fin Γ.vertices × Fin 3) : Fin 3 :=
  if Γ.pair h = h then 1 else inner i

/-- At each trinion there is one coupling. -/
theorem coupling_eq_one (i : Fin 2) (v : Fin Γ.vertices) :
    couplings (label Γ i (v, 0)) (label Γ i (v, 1)) (label Γ i (v, 2)) = 1 := by
  obtain ⟨s, hs⟩ := exists_slot Γ v
  have h (s' : Fin 3) : label Γ i (v, s') = if s' = s then inner i else 1 := by
    by_cases e : s' = s
    · rw [label, if_neg ((hs s').2 e), if_pos e]
    · rw [label, if_pos (not_not.1 fun h => e ((hs s').1 h)), if_neg e]
  rw [h, h, h]
  fin_cases s <;> fin_cases i <;> rfl

/-- The two labellings in the Ising theory. -/
def labelling (i : Fin 2) : Γ.Labelling couplings id fun _ => 1 where
  label := label Γ i
  label_pair h hh := by
    rw [label, label, if_neg hh, if_neg fun e => hh (by rw [Γ.pair_pair] at e; exact e.symm)]
    rfl
  label_leg k := if_pos (Γ.leg k).2
  coupling v := ⟨0, (coupling_eq_one Γ i v).symm ▸ one_pos⟩

/-- There are no other labellings. -/
theorem bijective_labelling : Function.Bijective (labelling Γ) := by
  obtain ⟨a, ha, h⟩ := exists_propagator Γ
  have h1 : Γ.pair a ≠ a := fun e => ha (congrArg Prod.fst e)
  constructor
  · intro i j hij
    have h2 : label Γ i a = label Γ j a := congrFun (congrArg Labelling.label hij) a
    rw [label, label, if_neg h1, if_neg h1] at h2
    revert h2
    fin_cases i <;> fin_cases j <;> simp [inner]
  · intro L
    have hleg (x) (hx : Γ.pair x = x) : L.label x = 1 := by
      have := L.label_leg (Γ.leg.symm ⟨x, hx⟩)
      rwa [Equiv.apply_symm_apply] at this
    have hpair : L.label (Γ.pair a) = L.label a := L.label_pair a h1
    have hi : ∃ i, L.label a = inner i := by
      obtain ⟨s, hs⟩ := exists_slot Γ a.1
      have hsa : a.2 = s := (hs a.2).1 h1
      have hlab (s' : Fin 3) : L.label (a.1, s') = if s' = s then L.label a else 1 := by
        by_cases e : s' = s
        · rw [if_pos e, e, ← hsa]
        · rw [if_neg e, hleg _ (not_not.1 fun h => e ((hs s').1 h))]
      have hc := (L.coupling a.1).pos
      rw [hlab 0, hlab 1, hlab 2] at hc
      generalize L.label a = l at hc ⊢
      revert hc
      fin_cases s <;> fin_cases l <;> simp [inner, Fin.exists_fin_two, couplings]
    obtain ⟨i, hi⟩ := hi
    have hL : label Γ i = L.label := funext fun x => by
      by_cases hx : Γ.pair x = x
      · rw [label, if_pos hx, hleg x hx]
      · rw [label, if_neg hx]
        rcases h x hx with rfl | rfl
        · exact hi.symm
        · rw [hpair, hi]
    refine ⟨i, ?_⟩
    obtain ⟨lab, h2, h3, c⟩ := L
    obtain rfl : label Γ i = lab := hL
    have hc : (labelling Γ i).coupling = c := funext fun v =>
      (Fin.subsingleton_iff_le_one.2 (coupling_eq_one Γ i v).le).elim _ _
    rw [← hc]
    rfl

end ComplementaryLemmas.FourPointDiagram
