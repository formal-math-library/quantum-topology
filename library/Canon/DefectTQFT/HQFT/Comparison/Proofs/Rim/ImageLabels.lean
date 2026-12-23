/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Exterior.Union

/-!
# Labels of the image of a coloured graph

A map carrying the graph of a filling into that of another carries the tracks and the maps, so
the degrees of the arcs and the labels of the inputs and outputs of the coupons are kept.  The
map need not be continuous: only its values on the boxes enter.

## Main results

* `FurtherProofs.HQFTComparison.degree_image`: the degree of an arc is kept.
* `FurtherProofs.HQFTComparison.inputs_image`,
  `FurtherProofs.HQFTComparison.outputs_image`: the labels of a coupon are kept.
-/

open Set CategoryTheory TensorCat HQFT DefectTQFT FieldTheoryResults.SurgeryHQFT
open scoped unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherProofs.HQFTComparison

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P Q : Filling S φ}
  {i : P.bare.W → Q.bare.W}

/-- Paths along two curves, one the image of the other, are the same paths of the target. -/
theorem liesAlong_image (F : P.GraphImage Q i) {γ : ℝ → P.bare.W} {γ' : ℝ → Q.bare.W}
    {a b a' b' : X} {p : Path a b} {p' : Path a' b'} (hp : LiesAlong P.map γ p)
    (hp' : LiesAlong Q.map γ' p') (h : ∀ s : I, γ' s = i (γ s)) (s : I) : p' s = p s := by
  obtain ⟨hm, e⟩ := hp s
  obtain ⟨hm', e'⟩ := hp' s
  rw [e, e', ← F.map_eq (γ s) hm (h s ▸ hm')]
  exact congrArg Q.map (Subtype.ext (h s))

/-- The class of a loop given by three paths depends only on their values. -/
theorem mk_congr_of_eq {b c y b' c' y' : X} {t : Path x b} {p : Path b y} {q : Path y c}
    {u : Path x c} {t' : Path x b'} {p' : Path b' y'} {q' : Path y' c'} {u' : Path x c'}
    (ht : ∀ s, t' s = t s) (hp : ∀ s, p' s = p s) (hq : ∀ s, q' s = q s)
    (hu : ∀ s, u' s = u s) :
    FundamentalGroup.Concat.mk ((t'.trans (p'.trans q')).trans u'.symm) =
      FundamentalGroup.Concat.mk ((t.trans (p.trans q)).trans u.symm) := by
  obtain rfl : b' = b := t'.target.symm.trans ((ht 1).trans t.target)
  obtain rfl : y' = y := p'.target.symm.trans ((hp 1).trans p.target)
  obtain rfl : c' = c := q'.target.symm.trans ((hq 1).trans q.target)
  rw [Path.ext (funext ht), Path.ext (funext hp), Path.ext (funext hq), Path.ext (funext hu)]

/-- The image of an arc has the degree of the arc. -/
theorem degree_image (F : P.GraphImage Q i) (a : P.graph.Arc) :
    Q.colouring.degree (arcImage F a) = P.colouring.degree a := by
  obtain ⟨y, p, l, hp, hl, e⟩ := P.colouring.degree_eq a
  obtain ⟨y', p', l', hp', hl', e'⟩ := Q.colouring.degree_eq (arcImage F a)
  have hpp : ∀ s, p' s = p s := liesAlong_image F hp hp' fun s => F.arc_eq a _
    ⟨by norm_num, ⟨by linarith [s.2.2], by linarith [s.2.1]⟩, by norm_num⟩
  have hll : ∀ s, l' s = l s := liesAlong_image F hl hl' fun s => F.arc_eq a _
    ⟨⟨by simp only [meridianLoop]; linarith [Real.sin_le_one (2 * Real.pi * s)],
        by simp only [meridianLoop]; linarith [Real.neg_one_le_sin (2 * Real.pi * s)]⟩,
      by norm_num [meridianLoop], Real.neg_one_le_cos _, Real.cos_le_one _⟩
  obtain rfl : y' = y := p'.target.symm.trans ((hpp 1).trans p.target)
  have hloop : ∀ s, (p'.trans l') s = (p.trans l) s := fun s => by
    simp only [Path.trans_apply]
    split_ifs
    exacts [hpp _, hll _]
  have hback : ∀ s, p'.symm s = p.symm s := fun s => hpp _
  rw [← e, ← e']
  exact congrArg φ (mk_congr_of_eq (F.arcTrack_eq a) hloop hback (F.arcTrack_eq a))

/-- The element of the detour to an input is kept. -/
theorem inElem_image (F : P.GraphImage Q i) (c : Fin P.graph.coupons)
    (l : Fin (P.graph.size c)) :
    Q.colouring.inElem (F.index c) (Fin.cast (F.size_eq c) l) = P.colouring.inElem c l := by
  obtain ⟨p, hp, e⟩ := P.colouring.inElem_eq c l
  obtain ⟨p', hp', e'⟩ := Q.colouring.inElem_eq (F.index c) (Fin.cast (F.size_eq c) l)
  have hpp : ∀ s, p' s = p s := liesAlong_image F hp hp' fun s => by
    simp only [← F.size_eq c, Fin.val_cast]
    refine F.coupon_eq c _ ⟨?_, ⟨by linarith [s.2.2], by linarith [s.2.1]⟩, by norm_num⟩
    obtain ⟨h₀, h₁⟩ := P.graph.portPlace_mem ⟨c, l⟩
    exact ⟨by nlinarith [s.2.1, s.2.2], by nlinarith [s.2.1, s.2.2]⟩
  rw [← e, ← e']
  refine congrArg (fun r => φ (FundamentalGroup.Concat.mk r)) (Path.ext (funext fun s => ?_))
  simp only [Path.trans_apply, Path.symm_apply]
  split_ifs
  exacts [F.couponTrack_eq c _, hpp _, F.arcTrack_eq ⟨c, l⟩ _]

/-- The arc ending at the image of an output is the image of the arc ending at the output. -/
theorem perm_symm_image (F : P.GraphImage Q i) (c : Fin P.graph.coupons)
    (l : Fin (P.graph.size c)) :
    Q.graph.perm.symm ⟨F.index c, Fin.cast (F.size_eq c) l⟩ =
      arcImage F (P.graph.perm.symm ⟨c, l⟩) := by
  rw [Equiv.symm_apply_eq, arcImage, F.perm_eq, Equiv.apply_symm_apply]

/-- The element of the detour to an output is kept. -/
theorem outElem_image (F : P.GraphImage Q i) (c : Fin P.graph.coupons)
    (l : Fin (P.graph.size c)) :
    Q.colouring.outElem (F.index c) (Fin.cast (F.size_eq c) l) = P.colouring.outElem c l := by
  obtain ⟨y, p, q, hp, hq, e⟩ := P.colouring.outElem_eq c l
  obtain ⟨y', p', q', hp', hq', e'⟩ :=
    Q.colouring.outElem_eq (F.index c) (Fin.cast (F.size_eq c) l)
  have hpp : ∀ s, p' s = p s := liesAlong_image F hp hp' fun s => by
    simp only [← F.size_eq c, Fin.val_cast]
    refine F.coupon_eq c _ ⟨?_, ⟨by linarith [s.2.1], by linarith [s.2.2]⟩, by norm_num⟩
    obtain ⟨h₀, h₁⟩ := P.graph.portPlace_mem ⟨c, l⟩
    exact ⟨by nlinarith [s.2.1, s.2.2], by nlinarith [s.2.1, s.2.2]⟩
  have hqq : ∀ s, q' s = q s := liesAlong_image F hq hq' fun s => by
    rw [perm_symm_image F c l]
    exact F.arc_eq _ _ ⟨by norm_num, s.2, by norm_num⟩
  have huu : ∀ s, Q.colouring.arcTrack
      (Q.graph.perm.symm ⟨F.index c, Fin.cast (F.size_eq c) l⟩) s =
        P.colouring.arcTrack (P.graph.perm.symm ⟨c, l⟩) s := fun s => by
    rw [perm_symm_image F c l]
    exact F.arcTrack_eq _ s
  rw [← e, ← e']
  exact congrArg φ (mk_congr_of_eq (F.couponTrack_eq c) hpp hqq huu)

/-- The labels of the inputs are kept. -/
theorem inputs_image (F : P.GraphImage Q i) (c : Fin P.graph.coupons) :
    Q.colouring.inputs (F.index c) =
      (P.colouring.inputs c).map (Prod.map id (arcImage F)) := by
  rw [Colouring.inputs, Colouring.inputs, List.map_ofFn, List.ofFn_congr (F.size_eq c).symm]
  exact congrArg List.ofFn (funext fun l => Prod.ext (inElem_image F c l) rfl)

/-- The labels of the outputs are kept. -/
theorem outputs_image (F : P.GraphImage Q i) (c : Fin P.graph.coupons) :
    Q.colouring.outputs (F.index c) =
      (P.colouring.outputs c).map (Prod.map id (arcImage F)) := by
  rw [Colouring.outputs, Colouring.outputs, List.map_ofFn, List.ofFn_congr (F.size_eq c).symm]
  exact congrArg List.ofFn
    (funext fun l => Prod.ext (outElem_image F c l) (perm_symm_image F c l))

end FurtherProofs.HQFTComparison

end
