import Canon.Lemmas.BarNatan.CurveTable
import Canon.Lemmas.BarNatan.GradedCube

/-!
# The cobordisms between models of the third Reidemeister move, by labels

The cobordism along an edge of a cube of models of the third Reidemeister move is a saddle.  It is
determined by its degree, and by one connection of a loop, if there is one, so that any labelling
with enough labels describes it (`BarNatan.IsTriModel.cob_eq_ofLabel`,
`BarNatan.IsTriModel.cob_eq_ofLabel_of_rel`).
-/

namespace BarNatan

open Finset TangleDiagram

namespace IsTriModel

variable {A : ArcDiagram (Fin 3) (fun _ => 4) 6} {V : (Fin 3 → Bool) → Smoothing 6}
  (hV : IsTriModel A V) {u u' : Fin 3 → Bool}

/-- The cobordisms between models have no closed components. -/
theorem closed_cob (u u' : Fin 3 → Bool) : (hV.cob u u').closed = 0 :=
  (sum_eq_zero fun _ _ => rfl : ∑ c, (triC u u' c).closed = 0)

section Labels

variable (hA : A.IsDrawable) (hu : ∑ c, (if u c = u' c then (0 : ℤ) else -1) = -1) (t : Fin 6 → ℕ)
  (lb lt : ℕ)
  (h : ∀ i, portLabel (O := V u) (O' := V u') t lb lt (Sum.inl i) =
    portLabel t lb lt (Sum.inl ((V u).pair i)))
  (h' : ∀ i, portLabel (O := V u) (O' := V u') t lb lt (Sum.inl i) =
    portLabel t lb lt (Sum.inl ((V u').pair i)))
include hA hu

/-- **Edges between models without loops.**  The cobordism is given by every labelling with two
labels. -/
theorem cob_eq_ofLabel (h₀ : Fintype.card (V u).Loop + Fintype.card (V u').Loop = 0)
    (ht : 2 ≤ (univ.image t).card) :
    hV.cob u u' = Cobordism.ofLabel (portLabel t lb lt) h h' :=
  Cobordism.eq_ofLabel_of_degree _ (hV.closed_cob u u') ((hV.degree_cob hA u u').trans hu) h₀ _ h h'
    ((by decide : (univ.filter fun i : Fin 6 => Even (i : ℕ)).card ≤ 2 + 1).trans
      (Nat.succ_le_succ ht))

/-- **Edges between models with one loop.**  The cobordism is given by every labelling with three
labels, as soon as it joins the loop to an end with the label of the loop. -/
theorem cob_eq_ofLabel_of_rel (h₀ : Fintype.card (V u).Loop + Fintype.card (V u').Loop = 1)
    (ht : 3 ≤ (univ.image t).card) {m : (V u).Loop ⊕ (V u').Loop} {i : Fin 6}
    (hm : (hV.cob u u').rel.r (Sum.inr m) (Sum.inl i))
    (hm' : portLabel (O := V u) (O' := V u') t lb lt (Sum.inr m) = t i) :
    hV.cob u u' = Cobordism.ofLabel (portLabel t lb lt) h h' :=
  Cobordism.eq_ofLabel_of_rel _ (hV.closed_cob u u') ((hV.degree_cob hA u u').trans hu) h₀ _ h h'
    ((by decide : (univ.filter fun i : Fin 6 => Even (i : ℕ)).card ≤ 3).trans ht) hm hm'

end Labels

variable {T t r : ℕ → ℕ} {l : ℕ} {P : Fin 6 → Fin 6}
  (hT : ∀ x, (pointEquiv 6 3 (A.pair x) : ℕ) = T (pointEquiv 6 3 x)) (h₀ : A.loops = 0)
  {c : Fin 3} (hc : u c ≠ u' c) {p p' : Fin 4} {q : Fin 6}
  (hq : A.pair (Sum.inr ⟨c, p'⟩) = Sum.inl q) (ht : 6 ≤ t (6 + (p + 4 * c)))
include hT h₀ hq hc ht

/-- A loop of the first model that passes through a changed crossing is joined to the end of an arc
from this crossing to the outer circle. -/
theorem cob_rel_bot (h : IsCurveTable T (fun _ => true) u P t r l) (m : (V u).Loop) :
    (hV.cob u u').rel.r (Sum.inr (Sum.inl m)) (Sum.inl q) :=
  h.map_rel_bot hT ht h₀ hc hq ((hV.iso u).loop.symm m)

/-- A loop of the second model that passes through a changed crossing is joined to the end of an arc
from this crossing to the outer circle. -/
theorem cob_rel_top (h : IsCurveTable T (fun _ => true) u' P t r l) (m : (V u').Loop) :
    (hV.cob u u').rel.r (Sum.inr (Sum.inr m)) (Sum.inl q) :=
  h.map_rel_top hT ht h₀ hc.symm hq ((hV.iso u').loop.symm m)

end IsTriModel

end BarNatan
