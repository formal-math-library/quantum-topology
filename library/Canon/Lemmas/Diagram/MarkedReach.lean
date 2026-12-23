/-
Stretches of arcs of a marked code between a crossing and a parameter.
-/
import Canon.Lemmas.Diagram.MarkedArcs
import Mathlib.Order.Interval.Set.UnorderedInterval

/-!
# Stretches of arcs of a marked code

A dart reaches a parameter when the curve runs from the crossing of the dart, leaving it along
the dart, to this parameter without meeting a crossing on the way.  Two stretches that meet at a
point from opposite sides make an arc of the code; two that meet from one side belong to one dart.

## Main definitions and results

* `Diagram.PD.Reaches`: the dart reaches the parameter.
* `Diagram.PD.IsMarking.edge_eq_of_reaches`, `Diagram.PD.IsMarking.edge_eq_of_reaches_opposite`:
  stretches that make an arc.
* `Diagram.PD.IsMarking.eq_of_reaches_alike`: stretches of one dart.
-/

open Set

namespace Diagram

namespace PD

variable {k : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram k} {comp : P.Dart → Fin k}
  {par : P.Dart → ℝ}

/-- The dart `e` sits at the parameter `a` of the component `i` and points to `b`, and there is
no crossing between the two parameters. -/
def Reaches (P : PD) (o : P.Orientation) (D : PlaneDiagram k) (comp : P.Dart → Fin k)
    (par : P.Dart → ℝ) (e : P.Dart) (i : Fin k) (a b : ℝ) : Prop :=
  SameParam (comp e) i (par e) a ∧ a ≠ b ∧ (o.out e = true ↔ a < b) ∧
    ∀ t ∈ uIoo a b, D i t ∉ D.crossings

/-- A stretch may be moved to any parameters of the same point of the circles. -/
theorem Reaches.of_sameParam {e : P.Dart} {i j : Fin k} {a s t : ℝ}
    (h : P.Reaches o D comp par e i a s) (hst : SameParam i j s t) :
    P.Reaches o D comp par e j (a + (t - s)) t := by
  obtain ⟨hp, hne, ho, hf⟩ := h
  have hshift : ∀ u, SameParam i j u (u + (t - s)) := fun u => by
    obtain ⟨hij, m, hm⟩ := hst
    exact ⟨hij, m, by linarith⟩
  refine ⟨hp.trans (hshift a), fun h' => hne (by linarith), ho.trans ⟨?_, ?_⟩, fun u hu => ?_⟩
  · intro; linarith
  · intro; linarith
  · have hu' : u - (t - s) ∈ uIoo a s := by
      simp only [uIoo, mem_Ioo, min_lt_iff, lt_max_iff] at hu ⊢
      constructor
      · rcases hu.1 with h | h
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
      · rcases hu.2 with h | h
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
    have := hf _ hu'
    rwa [D.apply_eq_of_sameParam (hshift (u - (t - s))), sub_add_cancel] at this

namespace IsMarking

/-- Stretches from either end to the other make an arc. -/
theorem edge_eq_of_reaches (h : P.IsMarking o D comp par) {e e' : P.Dart} {i : Fin k} {a b : ℝ}
    (he : P.Reaches o D comp par e i a b) (he' : P.Reaches o D comp par e' i b a) :
    P.edge e = e' := by
  rcases he.2.1.lt_or_gt with hab | hba
  · refine h.edge_eq_of_free hab he.1 he'.1 (he.2.2.1.2 hab) ?_ (uIoo_of_lt hab ▸ he.2.2.2)
    rw [← Bool.not_eq_true, he'.2.2.1]
    exact hab.asymm
  · rw [← h.edge_eq_of_free hba he'.1 he.1 (he'.2.2.1.2 hba) ?_ (uIoo_of_gt hba ▸ he.2.2.2),
      P.edge_edge]
    rw [← Bool.not_eq_true, he.2.2.1]
    exact hba.asymm

/-- Stretches that meet from opposite sides at a point that is no crossing make an arc. -/
theorem edge_eq_of_reaches_opposite (h : P.IsMarking o D comp par) {e e' : P.Dart} {i : Fin k}
    {a b s : ℝ} (he : P.Reaches o D comp par e i a s) (he' : P.Reaches o D comp par e' i b s)
    (hopp : a < s ↔ s < b) (hs : D i s ∉ D.crossings) : P.edge e = e' := by
  have hfree : ∀ t ∈ uIoo a b, D i t ∉ D.crossings := by
    intro t ht
    rcases lt_trichotomy t s with hts | rfl | hts
    · rcases he.2.1.lt_or_gt with has | hsa
      · exact he.2.2.2 t (by
          rw [uIoo_of_lt has]; rw [uIoo_of_lt (has.trans (hopp.1 has))] at ht; exact ⟨ht.1, hts⟩)
      · have hbs : b < s := (le_of_not_gt fun hsb => hsa.asymm (hopp.2 hsb)).lt_of_ne he'.2.1
        exact he'.2.2.2 t (by
          rw [uIoo_of_lt hbs]; rw [uIoo_of_gt (hbs.trans hsa)] at ht; exact ⟨ht.1, hts⟩)
    · exact hs
    · rcases he.2.1.lt_or_gt with has | hsa
      · exact he'.2.2.2 t (by
          rw [uIoo_of_gt (hopp.1 has)]; rw [uIoo_of_lt (has.trans (hopp.1 has))] at ht
          exact ⟨hts, ht.2⟩)
      · have hbs : b < s := (le_of_not_gt fun hsb => hsa.asymm (hopp.2 hsb)).lt_of_ne he'.2.1
        exact he.2.2.2 t (by
          rw [uIoo_of_gt hsa]; rw [uIoo_of_gt (hbs.trans hsa)] at ht; exact ⟨hts, ht.2⟩)
  rcases he.2.1.lt_or_gt with has | hsa
  · have hsb := hopp.1 has
    refine h.edge_eq_of_reaches (a := a) (b := b) ⟨he.1, (has.trans hsb).ne, ?_, hfree⟩
      ⟨he'.1, (has.trans hsb).ne', ?_, uIoo_comm a b ▸ hfree⟩
    · exact he.2.2.1.trans ⟨fun _ => has.trans hsb, fun _ => has⟩
    · exact he'.2.2.1.trans ⟨fun hh => absurd hsb hh.asymm, fun hh => absurd (has.trans hsb) hh.asymm⟩
  · have hbs : b < s := (le_of_not_gt fun hsb => hsa.asymm (hopp.2 hsb)).lt_of_ne he'.2.1
    refine h.edge_eq_of_reaches (a := a) (b := b) ⟨he.1, (hbs.trans hsa).ne', ?_, hfree⟩
      ⟨he'.1, (hbs.trans hsa).ne, ?_, uIoo_comm a b ▸ hfree⟩
    · exact he.2.2.1.trans ⟨fun hh => absurd hsa hh.asymm, fun hh => absurd (hbs.trans hsa) hh.asymm⟩
    · exact he'.2.2.1.trans ⟨fun _ => hbs.trans hsa, fun _ => hbs⟩

/-- Stretches that meet at a parameter from one side start from one dart. -/
theorem eq_of_reaches_alike (h : P.IsMarking o D comp par) {e e' : P.Dart} {i : Fin k} {a b s : ℝ}
    (he : P.Reaches o D comp par e i a s) (he' : P.Reaches o D comp par e' i b s)
    (halike : a < s ↔ b < s) : e = e' := by
  have ha : D i a ∈ D.crossings := D.apply_eq_of_sameParam he.1 ▸ h.mem_crossings e
  have hb : D i b ∈ D.crossings := D.apply_eq_of_sameParam he'.1 ▸ h.mem_crossings e'
  have hab : a = b := by
    rcases lt_trichotomy a b with hlt | heq | hgt
    · rcases he.2.1.lt_or_gt with has | hsa
      · exact absurd hb (he.2.2.2 b (by rw [uIoo_of_lt has]; exact ⟨hlt, halike.1 has⟩))
      · exact absurd ha (he'.2.2.2 a (by rw [uIoo_of_gt (hsa.trans hlt)]; exact ⟨hsa, hlt⟩))
    · exact heq
    · rcases he'.2.1.lt_or_gt with hbs | hsb
      · exact absurd ha (he'.2.2.2 a (by rw [uIoo_of_lt hbs]; exact ⟨hgt, halike.2 hbs⟩))
      · exact absurd hb (he.2.2.2 b (by rw [uIoo_of_gt (hsb.trans hgt)]; exact ⟨hsb, hgt⟩))
  subst hab
  exact h.dart_ext (he.1.trans he'.1.symm) (Bool.eq_iff_iff.2 (he.2.2.1.trans he'.2.2.1.symm))

/-- The two ends of an arc reach one another. -/
theorem exists_reaches_edge (h : P.IsMarking o D comp par) {d : P.Dart} (hd : o.out d = true) :
    ∃ b, P.Reaches o D comp par d (comp d) (par d) b ∧
      P.Reaches o D comp par (P.edge d) (comp d) b (par d) := by
  obtain ⟨b, hlt, hb, hf⟩ := h.exists_free_of_out hd
  refine ⟨b, ⟨SameParam.refl _ _, hlt.ne, ⟨fun _ => hlt, fun _ => hd⟩, uIoo_of_lt hlt ▸ hf⟩,
    ⟨hb, hlt.ne', ?_, uIoo_of_gt hlt ▸ hf⟩⟩
  simp [o.out_edge, hd, hlt.le]

end IsMarking

end PD

end Diagram
