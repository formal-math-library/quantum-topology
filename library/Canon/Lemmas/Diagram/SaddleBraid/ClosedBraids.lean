/-
The closed braids of a saddle code.
-/
import Canon.Lemmas.Diagram.SaddleBraid.BraidForm
import Canon.Lemmas.Diagram.SaddleBraid.Crossing
import Canon.Lemmas.Diagram.SaddleBraid.SaddleCode
import Canon.Lemmas.Diagram.Vogel.Reduction

/-!
# A saddle code as two closed braids

Let no arc of a saddle code run from its crossing to itself.  A further crossing next to that of
the saddle gives an oriented code with a numbered crossing, Vogel moves remove its defects, and
the code is then a closed braid of which the crossing is the first letter.

## Main results

* `Diagram.PD.IsSaddleCode.exists_closedBraids`: the closed braids of a saddle code.
-/

open scoped Manifold

namespace Diagram

namespace PD

variable {Q : PD} {c : Q.Crossing} {out : Q.Dart → Bool} {n : Bool → ℕ}
  {comp : ∀ b, Q.Dart → Fin (n b)}
  {L : ∀ b, Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (n b)}

/-- The closed braids of a saddle code, the crossing of the braid given by a side. -/
theorem IsSaddleCode.exists_closedBraids_side (h : Q.IsSaddleCode c out comp L)
    (hnd : ∀ j, (Q.edge (c, j)).1 ≠ c) {k : ZMod 4}
    (hk : Relation.EqvGen (Q.AdjacentOff c) (Q.edge (c, k)).1 (Q.edge (c, k + 3)).1 ∧
      Relation.EqvGen (Q.AdjacentOff c) (Q.edge (c, k + 2)).1 (Q.edge (c, k + 1)).1)
    {b₁ b₀ : Bool} (hb₁ : b₁ = !Q.isOver (c, k)) (hb₀ : b₀ = Q.isOver (c, k))
    (β : {x // x ∉ Set.range (comp b₁)} ≃ {y // y ∉ Set.range (comp b₀)}) :
    ∃ (s : ℕ) (i : Fin (s - 1)) (b : Bool) (t : List (Fin (s - 1) × Bool))
      (f₁ : Fin (n b₁) → Fin s) (f₀ : Fin (n b₀) → Fin s)
      (C₁ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (n b₁))
      (C₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (n b₀))
      (lab₁ : Fin s → Fin (n b₁)) (lab₀ : Fin s → Fin (n b₀)),
      Braid.IsClosedBraidFrom ((i, b) :: t) f₁ C₁ ∧ C₁.IsotopicB (L b₁) ∧
      Braid.IsClosedBraidFrom t f₀ C₀ ∧ C₀.IsotopicB (L b₀) ∧
      (∀ x, lab₁ (f₁ x) = x) ∧ (∀ j, lab₁ (Braid.strandPerm ((i, b) :: t) j) = lab₁ j) ∧
      (∀ x, lab₀ (f₀ x) = x) ∧ (∀ j, lab₀ (Braid.strandPerm t j) = lab₀ j) ∧
      ∀ j, (∃ d, comp b₁ d = lab₁ j ∧ comp b₀ d = lab₀ j) ∨
        ∃ hx, (β ⟨lab₁ j, hx⟩).1 = lab₀ j := by
  subst hb₁ hb₀
  obtain ⟨o₁, D₁, par₁, ho₁, hL₁, hm₁⟩ := h.marked (!Q.isOver (c, k))
  obtain ⟨o₀, D₀, par₀, ho₀, hL₀, hm₀⟩ := h.marked (Q.isOver (c, k))
  obtain ⟨oX, o', D₁', C₁, q₁, D₀', C₀, q₀, hst, hnd', ho', hL₁', hM₁, hL₀', hM₀, hfwd, hbwd⟩ :=
    exists_crossing_marking h.out_edge h.out_opp hnd h.out_alt hk (h.comp_edge _) (h.comp_edge _)
      (h.comp_smooth _) (h.comp_smooth _) ho₁ ho₀ hm₁ hL₁ hm₀ hL₀
  have hX : IsNumberedCrossing ⟨Q.sideCrossing c k, oX⟩ c.castSucc (L (!Q.isOver (c, k)))
      (L (Q.isOver (c, k)))
      (fun x y => ∃ d, comp (!Q.isOver (c, k)) d = x ∧ comp (Q.isOver (c, k)) d = y) := by
    refine ⟨hnd', _, o', D₁', C₁, q₁, D₀', C₀, q₀, hst, ho', hL₁', hM₁, hL₀', hM₀,
      fun x y => ⟨?_, ?_⟩⟩
    · rintro ⟨d, rfl, rfl⟩
      by_cases hd : d.1 = c
      · obtain ⟨c', j⟩ := d
        obtain rfl : c' = c := hd
        obtain ⟨u, h₁, h₀⟩ := hbwd (Q.edge (c', j)) (hnd j)
        exact ⟨u, h₁.trans (h.comp_edge _ _), h₀.trans (h.comp_edge _ _)⟩
      · exact hbwd d hd
    · rintro ⟨u, rfl, rfl⟩
      obtain ⟨d, h₁, h₀⟩ := hfwd u
      exact ⟨d, h₁.symm, h₀.symm⟩
  obtain ⟨Z, hchain, hZ, -⟩ := exists_vogel_chain ⟨Q.sideCrossing c k, oX⟩
  obtain ⟨q, hq⟩ := hX.exists_of_vogel_chain hchain
  obtain ⟨s, i, b, t, f₁, f₀, C, C', lab₁, lab₀, hC, hiso, hC', hiso', hf₁, hp₁, hf₀, hp₀, hlab⟩ :=
    hq.exists_isClosedBraidFrom hZ ((Equiv.subtypeEquivRight fun x =>
      ⟨fun hx ⟨d, hd⟩ => hx _ ⟨d, hd, rfl⟩, fun hx y ⟨d, hd, _⟩ => hx ⟨d, hd⟩⟩).trans
      (β.trans (Equiv.subtypeEquivRight fun y =>
        ⟨fun hy x ⟨d, _, hd⟩ => hy ⟨d, hd⟩, fun hy ⟨d, hd⟩ => hy _ ⟨d, rfl, hd⟩⟩)))
  refine ⟨s, i, b, t, f₁, f₀, C, C', lab₁, lab₀, hC, hiso.symm, hC', hiso'.symm, hf₁, hp₁, hf₀,
    hp₀, fun j => (hlab j).imp_right fun ⟨hx, he⟩ => ?_⟩
  exact ⟨fun ⟨d, hd⟩ => hx _ ⟨d, hd, rfl⟩, he⟩

/-- **The closed braids of a saddle code.**  The links of a saddle code with no arc from its
crossing to itself are the closed braids of two words of which one is the other with a further
first letter, at every slot the numbers of a dart or those matched by `β`. -/
theorem IsSaddleCode.exists_closedBraids (h : Q.IsSaddleCode c out comp L)
    (hnd : ∀ j, (Q.edge (c, j)).1 ≠ c)
    (β : {x // x ∉ Set.range (comp false)} ≃ {y // y ∉ Set.range (comp true)}) :
    ∃ (s : ℕ) (w w' : List (Fin (s - 1) × Bool)) (i : Fin (s - 1)) (b : Bool)
      (f : Fin (n false) → Fin s) (f' : Fin (n true) → Fin s)
      (C : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (n false))
      (C' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (n true))
      (lab : Fin s → Fin (n false)) (lab' : Fin s → Fin (n true)),
      (w' = (i, b) :: w ∨ w = (i, b) :: w') ∧
      Braid.IsClosedBraidFrom w f C ∧ C.IsotopicB (L false) ∧
      Braid.IsClosedBraidFrom w' f' C' ∧ C'.IsotopicB (L true) ∧
      (∀ x, lab (f x) = x) ∧ (∀ j, lab (Braid.strandPerm w j) = lab j) ∧
      (∀ x, lab' (f' x) = x) ∧ (∀ j, lab' (Braid.strandPerm w' j) = lab' j) ∧
      ∀ j, (∃ d, comp false d = lab j ∧ comp true d = lab' j) ∨
        ∃ hx, (β ⟨lab j, hx⟩).1 = lab' j := by
  obtain ⟨k, hk⟩ := exists_joinedSide h.out_edge h.out_opp hnd h.out_alt
  cases hov : Q.isOver (c, k)
  · obtain ⟨s, i, b, t, f₁, f₀, C₁, C₀, lab₁, lab₀, hC₁, hi₁, hC₀, hi₀, hf₁, hp₁, hf₀, hp₀,
      hlab⟩ := h.exists_closedBraids_side hnd hk (b₁ := true) (b₀ := false) (by rw [hov]; rfl)
      hov.symm β.symm
    refine ⟨s, t, (i, b) :: t, i, b, f₀, f₁, C₀, C₁, lab₀, lab₁, Or.inl rfl, hC₀, hi₀, hC₁, hi₁,
      hf₀, hp₀, hf₁, hp₁, fun j => (hlab j).imp (fun ⟨d, h₁, h₀⟩ => ⟨d, h₀, h₁⟩) ?_⟩
    rintro ⟨hx, he⟩
    refine ⟨he ▸ (β.symm ⟨lab₁ j, hx⟩).2, ?_⟩
    rw [show (⟨lab₀ j, _⟩ : {x // x ∉ Set.range (comp false)}) = β.symm ⟨lab₁ j, hx⟩ from
      Subtype.ext he.symm, Equiv.apply_symm_apply]
  · obtain ⟨s, i, b, t, f₁, f₀, C₁, C₀, lab₁, lab₀, hC₁, hi₁, hC₀, hi₀, hf₁, hp₁, hf₀, hp₀,
      hlab⟩ := h.exists_closedBraids_side hnd hk (b₁ := false) (b₀ := true) (by rw [hov]; rfl)
      hov.symm β
    exact ⟨s, (i, b) :: t, t, i, b, f₁, f₀, C₁, C₀, lab₁, lab₀, Or.inr rfl, hC₁, hi₁, hC₀, hi₀,
      hf₁, hp₁, hf₀, hp₀, hlab⟩

end PD

end Diagram
