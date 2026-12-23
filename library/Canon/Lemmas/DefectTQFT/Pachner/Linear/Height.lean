/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Pachner.Linear.Basic

/-!
# A complex with a convex height is joined to a cone

A complex of simplices of one dimension with a height that is strictly convex across its inner
walls is joined by flips to the cone over its boundary from a point in general position that sees
the boundary.  For simplices of top dimension these flips are linear Pachner moves.

* `DefectTQFT.Linear.IsFlip`.
* `DefectTQFT.Linear.flips_cone`, `DefectTQFT.Linear.moves_cone`.
-/

open Finset Module

namespace DefectTQFT.Linear

noncomputable section

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]

/-- A *flip* at the point `w`: the boundary of `insert w F` is added, for a simplex `F` of the
family `S`.  The points of `insert w F` have one affine relation, without vanishing coefficients,
and the complex contains the faces on one side of it. -/
def IsFlip (w : E) (S : Finset (Finset E)) (T T' : Chain E) : Prop :=
  ∃ F ∈ S, w ∉ F ∧ T' = T + bd (simplex (insert w F)) ∧ ∃ c : E → ℝ,
    ∑ q ∈ insert w F, c q = 0 ∧ ∑ q ∈ insert w F, c q • q = 0 ∧ ∀ q ∈ insert w F, c q ≠ 0 ∧
      AffineIndependent ℝ ((↑) : (insert w F).erase q → E) ∧
        T ((insert w F).erase q) = if 0 < c q then 1 else 0

/-- Coordinates of a point in the span of a simplex. -/
theorem exists_coord {F : Finset E} {w : E} (hw : w ∈ affineSpan ℝ (F : Set E)) :
    ∃ β : E → ℝ, ∑ p ∈ F, β p = 1 ∧ ∑ p ∈ F, β p • p = w ∧ ∀ q ∈ F, ∀ f : E →ᵃ[ℝ] ℝ,
      (∀ x ∈ F.erase q, f x = 0) → f w = β q * f q := by
  obtain ⟨β, hβ, hw⟩ : ∃ β : E → ℝ, ∑ p ∈ F, β p = 1 ∧ ∑ p ∈ F, β p • p = w := by
    obtain ⟨s, β, hs, hβ, h⟩ := eq_affineCombination_of_mem_affineSpan_image (p := id)
      (s := (F : Set E)) (p₁ := w) (by rwa [Set.image_id])
    rw [s.affineCombination_eq_linear_combination _ _ hβ] at h
    refine ⟨fun p => if p ∈ s then β p else 0, ?_, ?_⟩
    · rw [sum_ite_mem, inter_eq_right.2 (coe_subset.1 hs), hβ]
    · simp_rw [ite_smul, zero_smul]
      rw [sum_ite_mem, inter_eq_right.2 (coe_subset.1 hs), h]
      rfl
  refine ⟨β, hβ, hw, fun q hq f h => ?_⟩
  have hf : ∀ x, f x = f.linear x + f 0 := fun x => by simpa using f.map_vadd 0 x
  have : f w = ∑ p ∈ F, β p * f p := by
    rw [hf, ← hw, map_sum, ← one_mul (f 0), ← hβ, sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun p _ => by rw [map_smul, smul_eq_mul, hf p, mul_add]
  rw [this]
  exact sum_eq_single_of_mem q hq fun p hp hpq => by rw [h p (mem_erase.2 ⟨hpq, hp⟩), mul_zero]

/-- The coordinate of a vertex is not zero off the opposite wall. -/
theorem coord_ne_zero {F : Finset E} {β : E → ℝ} {w q : E} (hβ : ∑ p ∈ F, β p = 1)
    (hβw : ∑ p ∈ F, β p • p = w) (hw : w ∉ affineSpan ℝ (F.erase q : Set E)) : β q ≠ 0 := by
  intro h0
  have := affineCombination_mem_affineSpan_image hβ (s' := (F.erase q : Set E)) (fun p hp hpq => by
    rw [of_not_not fun h => hpq (mem_coe.2 (mem_erase.2 ⟨h, hp⟩)), h0]) id
  rw [F.affineCombination_eq_linear_combination _ _ hβ, Set.image_id] at this
  exact hw (hβw ▸ this)

/-- A point outside the span of a simplex spans a simplex with it. -/
theorem affineIndependent_insert {W : Finset E} {w : E} (hW : AffineIndependent ℝ ((↑) : W → E))
    (hw : w ∉ affineSpan ℝ (W : Set E)) : AffineIndependent ℝ ((↑) : ↥(insert w W) → E) := by
  have h : ∀ x : ↥(insert w W), x ≠ ⟨w, mem_insert_self w W⟩ → x.1 ∈ W := fun x hx =>
    (mem_insert.1 x.2).resolve_left fun h => hx (Subtype.ext h)
  refine AffineIndependent.affineIndependent_of_notMem_span (i := ⟨w, mem_insert_self w W⟩)
    (hW.comp_embedding ⟨fun x : {x // x ≠ _} => ⟨x.1.1, h x.1 x.2⟩, fun x y h => ?_⟩)
    fun hw' => hw (affineSpan_mono ℝ ?_ hw')
  · exact Subtype.ext (Subtype.ext (congrArg (fun z : W => z.1) h))
  · rintro _ ⟨x, hx, rfl⟩
    exact h x hx

omit [AddCommGroup E] [Module ℝ E] in
/-- Another set that contains a wall has one further point. -/
theorem exists_erase_eq {F G : Finset E} {q : E} (hq : q ∈ F) (h : F.erase q ⊆ G)
    (hG : F.card = G.card) (hGF : G ≠ F) : ∃ p ∈ G, q ≠ p ∧ F.erase q = G.erase p := by
  obtain ⟨p, hp, rfl⟩ := exists_eq_insert_iff.2 ⟨h, (card_erase_add_one hq).trans hG⟩
  refine ⟨p, mem_insert_self p _, ?_, (erase_insert hp).symm⟩
  rintro rfl
  exact hGF (insert_erase hq)

section Step

variable {T : Chain E} {w : E} {d : ℕ} {a : Finset E → E →ᵃ[ℝ] ℝ}
  (hT : ∀ F ∈ T.support, F.card = d ∧ AffineIndependent ℝ ((↑) : F → E) ∧
    w ∈ affineSpan ℝ (F : Set E))
  (ha : ∀ F ∈ T.support, ∀ F' ∈ T.support, ∀ q ∈ F, ∀ q' ∈ F', F.erase q = F'.erase q' → q ≠ q' →
    (∀ x ∈ F.erase q, a F x = a F' x) ∧ a F q' < a F' q')
  (hw : ∀ F ∈ T.support, ∀ q ∈ F, w ∉ affineSpan ℝ (F.erase q : Set E))

include hT ha hw

/-- For every wall of a simplex it is known on which side `w` lies, and of two simplices at a wall
the one on this side is higher over `w`. -/
theorem exists_relation {F : Finset E} (hF : F ∈ T.support) :
    ∃ β : E → ℝ, ∑ p ∈ F, β p = 1 ∧ ∑ p ∈ F, β p • p = w ∧ (∀ q ∈ F, β q ≠ 0) ∧
      (∀ q ∈ F, ∀ φ : E →ᵃ[ℝ] ℝ, (∀ x ∈ F.erase q, φ x = 0) → φ w = β q * φ q) ∧
      ∀ q ∈ F, ∀ G ∈ T.support, F.erase q ⊆ G → G ≠ F →
        (a F w < a G w ↔ β q < 0) ∧ (a G w < a F w ↔ ¬β q < 0) := by
  obtain ⟨β, hβ, hβw, hco⟩ := exists_coord (hT F hF).2.2
  have hβ0 : ∀ q ∈ F, β q ≠ 0 := fun q hq => coord_ne_zero hβ hβw (hw F hF q hq)
  refine ⟨β, hβ, hβw, hβ0, hco, fun q hq G hG h hGF => ?_⟩
  obtain ⟨p, hp, hqp, hW⟩ := exists_erase_eq hq h ((hT F hF).1.trans (hT G hG).1.symm) hGF
  obtain ⟨h₁, h₂⟩ := ha G hG F hF p hp q hq hW.symm hqp.symm
  have := hco q hq (a G - a F) fun x hx => sub_eq_zero.2 (h₁ x (hW ▸ hx))
  simp only [AffineMap.coe_sub, Pi.sub_apply] at this
  have h₃ : a G q - a F q < 0 := sub_neg.2 h₂
  rw [← sub_pos, ← sub_neg (a := a G w), this, mul_pos_iff, mul_neg_iff, not_lt,
    (hβ0 q hq).symm.le_iff_lt]
  simp [h₃, h₃.not_gt]

/-- A wall lies in at most two simplices. -/
theorem eq_of_wall {F G G' : Finset E} (hF : F ∈ T.support) (hG : G ∈ T.support)
    (hG' : G' ∈ T.support) {q : E} (hq : q ∈ F) (h : F.erase q ⊆ G) (h' : F.erase q ⊆ G')
    (hGF : G ≠ F) (hGF' : G' ≠ F) : G = G' := by
  by_contra hne
  obtain ⟨p, hp, -, hW⟩ := exists_erase_eq hq h ((hT F hF).1.trans (hT G hG).1.symm) hGF
  obtain ⟨p', hp', -, hW'⟩ := exists_erase_eq hq h' ((hT F hF).1.trans (hT G' hG').1.symm) hGF'
  obtain ⟨β, -, -, -, -, hβ⟩ := exists_relation hT ha hw hF
  obtain ⟨β₁, -, -, -, -, hβ₁⟩ := exists_relation hT ha hw hG
  obtain ⟨β₂, -, -, -, -, hβ₂⟩ := exists_relation hT ha hw hG'
  have hFG : G.erase p ⊆ F := hW ▸ erase_subset q F
  have hFG' : G'.erase p' ⊆ F := hW' ▸ erase_subset q F
  have e₁ := hβ q hq G hG h hGF
  have e₂ := hβ q hq G' hG' h' hGF'
  have e₃ := hβ₁ p hp F hF hFG hGF.symm
  have e₄ := hβ₁ p hp G' hG' (hW ▸ h') (Ne.symm hne)
  have e₅ := hβ₂ p' hp' F hF hFG' hGF'.symm
  have e₆ := hβ₂ p' hp' G hG (hW' ▸ h) hne
  grind

/-- One simplex `F` after those that are higher over `w`. -/
theorem isFlip_add (hout : ∀ F ∈ T.support, ∀ q ∈ F, (∀ F' ∈ T.support, F.erase q ⊆ F' → F' = F) →
      ∃ φ : E →ᵃ[ℝ] ℝ, (∀ x ∈ F.erase q, φ x = 0) ∧ 0 < φ q ∧ 0 < φ w)
    (hwT : ∀ F ∈ T.support, w ∉ F) {F : Finset E} (hF : F ∈ T.support) {s : Finset (Finset E)}
    (hFs : F ∉ s) (hs : s ⊆ T.support) (hmin : ∀ G ∈ s, a F w ≤ a G w)
    (hup : ∀ G ∈ T.support, G ≠ F → a F w < a G w → G ∈ s) :
    IsFlip w T.support (T + ∑ G ∈ s, bd (simplex (insert w G)))
      (T + ∑ G ∈ s, bd (simplex (insert w G)) + bd (simplex (insert w F))) := by
  have hwF := hwT F hF
  obtain ⟨β, hβ, hβw, hβ0, hco, hside⟩ := exists_relation hT ha hw hF
  let c : E → ℝ := fun x => if x = w then 1 else -β x
  have hcw : c w = 1 := if_pos rfl
  have hne : ∀ q ∈ F, w ≠ q := fun q hq h => hwF (h ▸ hq)
  have hc : ∀ q ∈ F, c q = -β q := fun q hq => if_neg (hne q hq).symm
  refine ⟨F, hF, hwF, rfl, c, ?_, ?_, fun q hq => ?_⟩
  · rw [sum_insert hwF, hcw, sum_congr rfl hc, sum_neg_distrib, hβ, add_neg_cancel]
  · rw [sum_insert hwF, hcw, sum_congr rfl fun q hq => by rw [hc q hq, neg_smul],
      sum_neg_distrib, hβw, one_smul, add_neg_cancel]
  obtain rfl | hq := mem_insert.1 hq
  · rw [erase_insert hwF, hcw, if_pos one_pos, Finsupp.add_apply, Finsupp.finsetSum_apply,
      sum_eq_zero fun G hG => ?_, add_zero]
    · exact ⟨one_ne_zero, (hT F hF).2.1, (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) _
        (Finsupp.mem_support_iff.1 hF)⟩
    · rw [bd_simplex_apply, if_neg]
      rintro ⟨p, -, rfl⟩
      obtain rfl | hp := eq_or_ne p q
      · rw [erase_insert (hwT G (hs hG))] at hFs
        exact hFs hG
      · exact hwF (mem_erase.2 ⟨hp.symm, mem_insert_self _ _⟩)
  rw [erase_insert_of_ne (hne q hq), hc q hq]
  refine ⟨neg_ne_zero.2 (hβ0 q hq),
    affineIndependent_insert ((hT F hF).2.1.mono (erase_subset q F)) (hw F hF q hq), ?_⟩
  have hbd : ∀ G ∈ s, bd (simplex (insert w G)) (insert w (F.erase q)) =
      if F.erase q ⊆ G then 1 else 0 := fun G hG => by
    have hwG := hwT G (hs hG)
    rw [bd_simplex_apply]
    refine if_congr ⟨?_, fun h => ?_⟩ rfl rfl
    · rintro ⟨p, -, h⟩ x hx
      exact (mem_insert.1 (mem_of_mem_erase (h ▸ mem_insert_of_mem hx))).resolve_left
        (hne x (mem_of_mem_erase hx)).symm
    · obtain ⟨p, hp, -, hpG⟩ := exists_erase_eq hq h ((hT F hF).1.trans (hT G (hs hG)).1.symm)
        fun h => hFs (h ▸ hG)
      exact ⟨p, mem_insert_of_mem hp, by
        rw [hpG, erase_insert_of_ne fun h : w = p => hwG (h ▸ hp)]⟩
  rw [Finsupp.add_apply, Finsupp.finsetSum_apply, sum_congr rfl hbd,
    Finsupp.notMem_support_iff.1 fun h => hwT _ h (mem_insert_self w _), zero_add]
  by_cases hβq : β q < 0
  · obtain ⟨G, hG, hFG, hGF⟩ : ∃ G ∈ T.support, F.erase q ⊆ G ∧ G ≠ F := by
      by_contra! h
      obtain ⟨φ, hφ, hq', hw'⟩ := hout F hF q hq h
      rw [hco q hq φ hφ] at hw'
      exact (mul_neg_of_neg_of_pos hβq hq').not_gt hw'
    have huniq : ∀ G' ∈ s, G' ≠ G → ¬F.erase q ⊆ G' := fun G' hG' hne h =>
      hne (eq_of_wall hT ha hw hF (hs hG') hG hq h hFG (fun h => hFs (h ▸ hG')) hGF)
    rw [sum_eq_single_of_mem G (hup G hG hGF ((hside q hq G hG hFG hGF).1.2 hβq)) fun G' hG' hne =>
      if_neg (huniq G' hG' hne), if_pos hFG, if_pos (neg_pos.2 hβq)]
  · rw [if_neg (by simpa using hβq)]
    refine sum_eq_zero fun G hG => if_neg fun h => ?_
    exact (hmin G hG).not_gt ((hside q hq G (hs hG) h fun h => hFs (h ▸ hG)).2.2 hβq)

end Step

/-- **Flips to a cone.** Let `a F` be affine functions on the simplices `F` of `T` that agree on
common walls, where the slope grows.  If `w` lies in the span of all simplices, but on no wall, and
sees the outer walls from inside, then `T` is joined to the cone from `w` over its boundary: add the
boundary of each simplex `insert w F`, in the order of the values `a F w`, the largest first. -/
theorem flips_cone {T : Chain E} {w : E} {d : ℕ} (a : Finset E → E →ᵃ[ℝ] ℝ)
    (hT : ∀ F ∈ T.support, F.card = d ∧ AffineIndependent ℝ ((↑) : F → E) ∧
      w ∈ affineSpan ℝ (F : Set E))
    (ha : ∀ F ∈ T.support, ∀ F' ∈ T.support, ∀ q ∈ F, ∀ q' ∈ F', F.erase q = F'.erase q' → q ≠ q' →
      (∀ x ∈ F.erase q, a F x = a F' x) ∧ a F q' < a F' q')
    (hw : ∀ F ∈ T.support, ∀ q ∈ F, w ∉ affineSpan ℝ (F.erase q : Set E))
    (hout : ∀ F ∈ T.support, ∀ q ∈ F, (∀ F' ∈ T.support, F.erase q ⊆ F' → F' = F) →
      ∃ φ : E →ᵃ[ℝ] ℝ, (∀ x ∈ F.erase q, φ x = 0) ∧ 0 < φ q ∧ 0 < φ w) :
    Relation.ReflTransGen (IsFlip w T.support) T (join (simplex {w}) (bd T)) := by
  have h1 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  by_cases hwF : ∃ F ∈ T.support, w ∈ F
  · -- the simplices are points
    obtain ⟨F, hF, hwF⟩ := hwF
    have hF1 : F = {w} := eq_singleton_iff_unique_mem.2 ⟨hwF, fun q hq => by_contra fun h =>
      hw F hF q hq (mem_affineSpan ℝ (mem_erase.2 ⟨Ne.symm h, hwF⟩))⟩
    subst hF1
    have hT1 : T = simplex {w} := by
      refine Finsupp.ext fun G => ?_
      by_cases hG : G = {w}
      · rw [hG, Finsupp.single_eq_same, h1 _ (Finsupp.mem_support_iff.1 hF)]
      · rw [Finsupp.single_eq_of_ne hG]
        refine Finsupp.notMem_support_iff.1 fun h => hG ?_
        obtain ⟨g, rfl⟩ := card_eq_one.1 ((hT G h).1.trans (hT _ hF).1.symm)
        have := (hT _ h).2.2
        rw [coe_singleton, AffineSubspace.mem_affineSpan_singleton] at this
        rw [this]
    rw [hT1, bd_simplex, sum_singleton, erase_singleton, join_simplex,
      if_pos (disjoint_empty_right _), union_empty]
  push Not at hwF
  have hmain : ∀ s : Finset (Finset E), s ⊆ T.support →
      (∀ G ∈ s, ∀ F ∈ T.support, a G w < a F w → F ∈ s) →
      Relation.ReflTransGen (IsFlip w T.support) T (T + ∑ G ∈ s, bd (simplex (insert w G))) := by
    intro s
    induction s using Finset.induction_on_min_value (fun F => a F w) with
    | empty => exact fun _ _ => by rw [sum_empty, add_zero]
    | insert F s hFs hmin ih =>
      intro hs hup
      have hs' : s ⊆ T.support := (subset_insert F s).trans hs
      refine (ih hs' fun G hG F' hF' h =>
        (mem_insert.1 (hup G (mem_insert_of_mem hG) F' hF' h)).resolve_left ?_).tail ?_
      · rintro rfl
        exact (hmin G hG).not_gt h
      rw [sum_insert hFs, add_comm (bd _), ← add_assoc]
      exact isFlip_add hT ha hw hout hwF (hs (mem_insert_self F s)) hFs hs' hmin
        fun G hG hFG h => (mem_insert.1 (hup F (mem_insert_self F s) G hG h)).resolve_left hFG
  have hT1 : ∑ G ∈ T.support, simplex G = T := by
    conv_rhs => rw [← T.sum_single]
    exact sum_congr rfl fun G hG => by rw [h1 _ (Finsupp.mem_support_iff.1 hG)]
  have hj : join (simplex {w}) T = ∑ G ∈ T.support, simplex (insert w G) := by
    conv_lhs => rw [← hT1, map_sum]
    exact sum_congr rfl fun G hG => by
      rw [join_simplex, if_pos (disjoint_singleton_left.2 (hwF G hG)), insert_eq]
  have := hmain T.support Subset.rfl fun _ _ F hF _ => hF
  rwa [← map_sum, ← hj, bd_cone, ← add_assoc, ZModModule.add_self, zero_add] at this

/-- **Moves to a cone.** For simplices of top dimension the flips are moves. -/
theorem moves_cone [FiniteDimensional ℝ E] {T : Chain E} {Y : Set (Finset E)} {w : E}
    (a : Finset E → E →ᵃ[ℝ] ℝ)
    (hT : ∀ F ∈ T.support, F.card = finrank ℝ E + 1 ∧ AffineIndependent ℝ ((↑) : F → E))
    (ha : ∀ F ∈ T.support, ∀ F' ∈ T.support, ∀ q ∈ F, ∀ q' ∈ F', F.erase q = F'.erase q' → q ≠ q' →
      (∀ x ∈ F.erase q, a F x = a F' x) ∧ a F q' < a F' q')
    (hw : ∀ F ∈ T.support, ∀ q ∈ F, w ∉ affineSpan ℝ (F.erase q : Set E))
    (hout : ∀ F ∈ T.support, ∀ q ∈ F, (∀ F' ∈ T.support, F.erase q ⊆ F' → F' = F) →
      ∃ φ : E →ᵃ[ℝ] ℝ, (∀ x ∈ F.erase q, φ x = 0) ∧ 0 < φ q ∧ 0 < φ w)
    (hY : ∀ F ∈ T.support, F ∉ Y ∧ ∀ q ∈ F, insert w (F.erase q) ∉ Y) :
    Moves Y T (join (simplex {w}) (bd T)) := by
  have hspan : ∀ F ∈ T.support, w ∈ affineSpan ℝ (F : Set E) := fun F hF => by
    have := (hT F hF).2.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simpa using (hT F hF).1)
    rw [Subtype.range_coe_subtype, setOfPred_mem] at this
    exact this ▸ AffineSubspace.mem_top ℝ E w
  refine Relation.ReflTransGen.mono ?_ _ _
    (flips_cone a (fun F hF => ⟨(hT F hF).1, (hT F hF).2, hspan F hF⟩) ha hw hout)
  rintro T₁ _ ⟨F, hF, hwF, rfl, c, hc, hc', h⟩
  refine ⟨insert w F, c, ⟨?_, hc, hc', fun q hq => (h q hq).1, fun q hq => (h q hq).2.1⟩,
    fun q hq => ⟨?_, (h q hq).2.2⟩, rfl⟩
  · rw [card_insert_of_notMem hwF, (hT F hF).1]
  · obtain rfl | hq := mem_insert.1 hq
    · rw [erase_insert hwF]
      exact (hY F hF).1
    · rw [erase_insert_of_ne fun h : w = q => hwF (h ▸ hq)]
      exact (hY F hF).2 q hq

end

end DefectTQFT.Linear
