/-
Leaves doubled into clasped pairs.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.CapMonodromy
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Rule.DoubledSlides
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Rule.LeafDoubling
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.DoubledLeaves

/-!
# Leaves doubled into clasped pairs

A free leaf with the framing two has a twist of its two legs; split, it is two leaves clasped as a
positive pair.  Two free leaves with a positive and a negative twist round each other, split, are
a positive and a negative pair.

## Main results

* `FiniteTypeFoundations.CylinderLie.hasLeafMap_doubleLeaf_pair`: one leaf into a pair.
* `FiniteTypeFoundations.CylinderLie.hasLeafMap_doublePair`: two leaves into two pairs.
-/

open CategoryTheory MonoidalCategory TangleB TangleB.RibbonCat Braid
open Braid.PureBraidGroup (A)
open ChordDiagram ChordDiagram.DrinfeldKohnoLieAlgebra
open FiniteTypeFoundations FiniteTypeFoundations.PureBraid FiniteTypeFoundations.LinkedRings
open FiniteTypeFoundations.ChordRoot

noncomputable section

namespace FiniteTypeFoundations.CylinderLie

variable {g n m : ℕ}

/-- Renumbering and restricting is renumbering. -/
theorem restrict_move_move {p : ℕ} {f : Fin p → Fin m} (hf : Function.Injective f)
    {e' : Fin n → Fin p} {e : Fin n → Fin m} {w : LeafSite g n}
    (h : ∀ b σ, w = .pair b σ → f (e' b) = e b) : (w.move e).restrict f = w.move e' := by
  cases w with
  | bottom i σ => rfl
  | top i σ => rfl
  | pair b σ =>
    show (LeafSite.pair (e b) σ).restrict f = _
    rw [← h b σ rfl, restrict_pair_apply hf]
    rfl
  | free t => rfl

theorem copyLast_castSucc (i x : Fin n) : copyLast i x.castSucc = i.succ.succAbove x := by
  rw [copyLast, Equiv.trans_apply, finSuccEquiv'_below (Fin.castSucc_lt_last x),
    finSuccEquiv'_symm_some]

theorem copyLast_last (i : Fin n) : copyLast i (Fin.last n) = i.succ := by
  simp [copyLast, finSuccEquiv'_at]

/-- Doubled places with the copy adjacent. -/
def adjacentPlaces (col : Fin n → LeafSite g n) (i : Fin n) (u v : LeafSite g (n + 1)) :
    Fin (n + 1) → LeafSite g (n + 1) :=
  fun x => (doubleLeaf col i u v ((copyLast i).symm x)).restrict (copyLast i).symm

theorem adjacentPlaces_succAbove {col : Fin n → LeafSite g n} {i x : Fin n} (hx : x ≠ i)
    (u v : LeafSite g (n + 1)) :
    adjacentPlaces col i u v (i.succ.succAbove x) = (col x).move i.succ.succAbove := by
  rw [adjacentPlaces, ← copyLast_castSucc, Equiv.symm_apply_apply, doubleLeaf,
    Fin.lastCases_castSucc, Function.update_of_ne hx]
  exact restrict_move_move (Equiv.injective _) fun b σ _ => by
    rw [← copyLast_castSucc, Equiv.symm_apply_apply]

theorem adjacentPlaces_castSucc (col : Fin n → LeafSite g n) (i : Fin n)
    (u v : LeafSite g (n + 1)) :
    adjacentPlaces col i u v i.castSucc = u.restrict (copyLast i).symm := by
  rw [adjacentPlaces, ← Fin.succAbove_succ_self i, ← copyLast_castSucc, Equiv.symm_apply_apply,
    doubleLeaf, Fin.lastCases_castSucc, Function.update_self]

theorem adjacentPlaces_succ (col : Fin n → LeafSite g n) (i : Fin n) (u v : LeafSite g (n + 1)) :
    adjacentPlaces col i u v i.succ = v.restrict (copyLast i).symm := by
  rw [adjacentPlaces, ← copyLast_last, Equiv.symm_apply_apply, doubleLeaf, Fin.lastCases_last]

/-- The framing of a leaf at a place. -/
theorem frameTwists_natAdd (col : Fin n → LeafSite g n) (a : Fin n) :
    frameTwists col (Fin.natAdd g a) = match col a with | .free t => t | _ => 0 := by
  cases h : col a <;> simp [frameTwists, h]

/-- A pair has the letter of its two leaves. -/
theorem siteClass_pair_mul {a b : Fin n} (hab : a ≠ b) (σ : Bool) :
    siteClass (g := g) a (.pair b σ) * siteClass b (.pair a σ) =
      twistClass (2 * (g + g)) (consecutivePairs (g + g)) (letterTwist (a, Sum.inr b, σ)) := by
  rcases lt_or_gt_of_ne hab with h | h
  · simp [siteClass, h, h.not_gt]
  · simp [siteClass, h, h.not_gt, twistClass_swap hab]

/-- The twist of the right legs of two leaves has the class of that of their left legs. -/
theorem slideClass_rightLegs {h : ℕ} {pairs : Set (ℕ × ℕ)} {a b : Fin n} (hab : a ≠ b) :
    slideClass (2 * h) pairs (pureA (rightLeg h a) (rightLeg h b)) =
      slideClass (2 * h) pairs (pureA (leftLeg h a) (leftLeg h b)) := by
  have hv := Fin.val_ne_of_ne hab
  rw [slideClass_rightLeg a (by simp [leftLeg, rightLeg, Fin.ext_iff]; omega)
      (by simp [rightLeg, Fin.ext_iff]; omega), pureA_symm, slideClass_rightLeg b
      (by simp [leftLeg, Fin.ext_iff]; omega) (by simp [leftLeg, rightLeg, Fin.ext_iff]; omega),
    inv_inv, pureA_symm]

/-- The positive twist of two leaves' left legs and the negative one of their right legs. -/
def crossTwists (h : ℕ) (a b : Fin n) :
    List (Fin (2 * h + 2 * n) × Fin (2 * h + 2 * n) × Bool) :=
  [(leftLeg h a, leftLeg h b, true), (rightLeg h a, rightLeg h b, false)]

section Doubling

variable {T : CongruenceFiltration (Cylinder g)} (hT : IsYFiltration T) (k : ℕ+)
  (hrename : ∀ {n m : ℕ} (col : Fin m → LeafSite g m), IsFramePlaces col →
    ∀ (f : Fin n → Fin m),
    Function.Injective f → ∀ (h : n ≤ m) (β : BraidGroup m),
    (∀ a, BraidGroup.toPerm m β (Fin.castLE h a) = f a) →
    ∀ c ∈ pureLCS n k, ∀ u v : Cylinder g,
      IsFrameForm (fun a => (col (f a)).restrict f) ↑c u →
      IsFrameForm col ↑(renameAlong h β c) v → T.rel ((k : ℕ) + 1) u v)
  (hℓ : (frameBands g).length = 2 * (g + g))
  (hlin : ∀ (n : ℕ) (c : ↥(PureBraidGroup n)) (x y : ↥(PureBraidGroup (2 * (g + g) + 2 * n))) t,
    c ∈ pureLCS n k → SameLinking (2 * (g + g)) x y →
      SlotEq (presentedUpTo g g ((k : ℕ) + 1) (v := pairSigns g) (u := pairSigns g))
        (plug (cup true) (cap' true) c (framedPlat (cap' true) (frameBands g) hℓ (frameEnds g)
          (frameTops g) twistPowApp x t))
        (plug (cup true) (cap' true) c (framedPlat (cap' true) (frameBands g) hℓ (frameEnds g)
          (frameTops g) twistPowApp y t)))

include hT hrename hlin in
/-- **A free leaf of framing two doubles into a positive pair.** -/
theorem hasLeafMap_doubleLeaf_pair {col : Fin n → LeafSite g n} (hcol : IsFramePlaces col)
    {i : Fin n} (hi : col i = .free 2)
    {θ : DrinfeldKohnoLieAlgebra ℚ n →ₗ⁅ℚ⁆ DrinfeldKohnoLieAlgebra ℚ (n + 1)}
    (hθ : ∀ p q, p ≠ q → θ (genFamily ℚ p q) = ∑ a ∈ strandsOver (doubling i) p,
      ∑ b ∈ strandsOver (doubling i) q, genFamily ℚ a b) :
    HasLeafMap T k θ col
      (doubleLeaf col i (.pair (Fin.last n) true) (.pair i.castSucc true)) := by
  have hcol' := hcol.doubleLeaf (fun b σ e => by simp [hi] at e)
    (u := .pair (Fin.last n) true) (v := .pair i.castSucc true) (.inr ⟨true, rfl, rfl⟩)
  refine hasLeafMap_of_doublings hT k hrename hℓ hcol' ((IsDoublings.refl n).step i)
    (copyLast i).symm (fun c hc => ?_) ?_
  swap
  · intro p q hpq
    rw [hθ p q hpq, show (id ∘ i.predAbove) ∘ (copyLast i).symm.symm = doubling i from
      funext fun x => by simp [predAbove_copyLast]]
  set col₂ := adjacentPlaces col i (.pair (Fin.last n) true) (.pair i.castSucc true) with hcol₂
  have hu : col₂ i.castSucc = .pair i.succ true := by
    rw [hcol₂, adjacentPlaces_castSucc, show Fin.last n = (copyLast i).symm i.succ by
      rw [← copyLast_last, Equiv.symm_apply_apply], restrict_pair_apply (Equiv.injective _)]
  have hv : col₂ i.succ = .pair i.castSucc true := by
    have e : i.castSucc = (copyLast i).symm i.castSucc :=
      (Equiv.eq_symm_apply _).2 ((copyLast_castSucc i i).trans (Fin.succAbove_succ_self i))
    rw [hcol₂, adjacentPlaces_succ]
    conv_lhs => rw [e]
    rw [restrict_pair_apply (Equiv.injective _)]
  have hrest : ∀ x, x ≠ i → col₂ (i.succ.succAbove x) = (col x).move i.succ.succAbove :=
    fun x hx => adjacentPlaces_succAbove hx _ _
  let t : Fin n → ℤ := fun a => frameTwists col (Fin.natAdd g a)
  let t' : Fin (n + 1) → ℤ := fun a => frameTwists col₂ (Fin.natAdd g a)
  have ht : t i = 2 := by simp [t, frameTwists_natAdd, hi]
  have htwist : ∀ r : ↥(PureBraidGroup (2 * (g + g) + 2 * n)) →*
      ↥(PureBraidGroup (2 * (g + g) + 2 * n)),
      (∀ a b : Fin _, ∀ z : ↥(PureBraidGroup (2 * (g + g) + 2 * n)),
        (z : BraidGroup (2 * (g + g) + 2 * n)) = A a b →
        r z = if 2 * (g + g) ≤ a.val ∨ 2 * (g + g) ≤ b.val then 1 else z) →
      r (pureA (leftLeg (g + g) i) (rightLeg (g + g) i)) ^ (-1 : ℤ) = 1 := fun r hr => by
    rw [hr _ _ _ rfl, if_pos (Or.inl (by simp [leftLeg])), one_zpow]
  obtain ⟨l, hx, hy⟩ := exists_doubledTwists hcol hi (col' := col₂) (hcol'.restrict
      (Equiv.injective _))
    (d := pureA (leftLeg (g + g) i) (rightLeg (g + g) i) ^ (-1 : ℤ)) (d' := 1)
    (l₁ := [(leftLeg (g + g) i, rightLeg (g + g) i, false)])
    (fun r hr => by rw [map_zpow]; exact htwist r hr) (fun r _ => map_one r)
    (fun z hz => by simp only [List.mem_singleton] at hz; subst hz; simp [leftLeg])
    (by simp [twistClass]) (by
      rw [map_one, one_mul, prod_siteClass_of_doubled hi hrest, hu, hv]
      congr 1
      rw [siteClass_pair_mul (Fin.castSucc_lt_succ (i := i)).ne, List.map_singleton,
        List.map_singleton, List.prod_singleton, splitPlace_rightLeg_self, splitPlace_leftLeg,
        Fin.succAbove_succ_self]
      simp only [twistClass, letterTwist, letterStrand, Sum.elim_inr,
        (Fin.castSucc_lt_succ (i := i)).ne', if_true, if_false, Bool.false_eq_true]
      rw [pureA_symm (leftLeg (g + g) i.castSucc) (rightLeg (g + g) i.succ),
        slideClass_rightLeg i.succ (by simp [leftLeg, Fin.ext_iff])
          (by simp [leftLeg, rightLeg, Fin.ext_iff]; omega), inv_inv, pureA_symm])
    (Function.update t i 0) t'
  rw [one_mul] at hy
  refine (SlotEq.of_eq ?_).trans (slotEq_plug_frame_double k hℓ hlin hc i hx hy ?_ fun j hj => ?_)
  · refine congrArg (plug _ _ c) ?_
    rw [framedPlat_legsTwist (frameBands g) hℓ (frameEnds g) (frameTops g) _ _
      (u := leftLeg (g + g) i) (v := rightLeg (g + g) i) (a := i) (by simp [leftLeg])
      (by simp [leftLeg, rightLeg]) (-1)]
    simp only [Function.update_self, Function.update_idem]
    rw [show (0 : ℤ) - 2 * -1 = t i by rw [ht]; norm_num, Function.update_eq_self]
  · show Function.update t i 0 i = frameTwists col₂ _ + frameTwists col₂ _
    rw [frameTwists_natAdd, frameTwists_natAdd, hu, hv, Function.update_self]
    rfl
  · show frameTwists col₂ _ = Function.update t i 0 j
    rw [Function.update_of_ne hj, frameTwists_natAdd, hrest j hj]
    show _ = frameTwists col _
    rw [frameTwists_natAdd]
    cases col j <;> rfl

/-- The two steps of doubling two leaves: the copy of each next to it. -/
def copiesLast (a b : Fin n) : Equiv.Perm (Fin (n + 1 + 1)) :=
  (finSuccEquiv' (Fin.last (n + 1))).trans ((Equiv.optionCongr (copyLast a)).trans
    (finSuccEquiv' (a.succ.succAbove b).succ).symm)

theorem copiesLast_castSucc (a b : Fin n) (y : Fin (n + 1)) :
    copiesLast a b y.castSucc = (a.succ.succAbove b).succ.succAbove (copyLast a y) := by
  rw [copiesLast, Equiv.trans_apply, finSuccEquiv'_below (Fin.castSucc_lt_last y),
    Equiv.trans_apply, Equiv.optionCongr_apply, Option.map_some, finSuccEquiv'_symm_some]

theorem copiesLast_last (a b : Fin n) :
    copiesLast a b (Fin.last (n + 1)) = (a.succ.succAbove b).succ := by
  simp [copiesLast, finSuccEquiv'_at]

/-- The strands over a strand under both doublings. -/
theorem cable_comp {N M P : ℕ} {θ : DrinfeldKohnoLieAlgebra ℚ N →ₗ⁅ℚ⁆ DrinfeldKohnoLieAlgebra ℚ M}
    {θ' : DrinfeldKohnoLieAlgebra ℚ M →ₗ⁅ℚ⁆ DrinfeldKohnoLieAlgebra ℚ P} {π : Fin M → Fin N}
    {π' : Fin P → Fin M}
    (hθ : ∀ p q, p ≠ q → θ (genFamily ℚ p q) =
      ∑ x ∈ strandsOver π p, ∑ y ∈ strandsOver π q, genFamily ℚ x y)
    (hθ' : ∀ p q, p ≠ q → θ' (genFamily ℚ p q) =
      ∑ x ∈ strandsOver π' p, ∑ y ∈ strandsOver π' q, genFamily ℚ x y)
    {p q : Fin N} (hpq : p ≠ q) :
    (θ'.comp θ) (genFamily ℚ p q) =
      ∑ x ∈ strandsOver (π ∘ π') p, ∑ y ∈ strandsOver (π ∘ π') q, genFamily ℚ x y := by
  have fib : ∀ (u : Fin N) (F : Fin P → DrinfeldKohnoLieAlgebra ℚ P),
      ∑ x ∈ strandsOver π u, ∑ z ∈ strandsOver π' x, F z = ∑ z ∈ strandsOver (π ∘ π') u, F z :=
    fun u F => by
      rw [← Finset.sum_fiberwise_of_maps_to (s := strandsOver (π ∘ π') u) (t := strandsOver π u)
        (g := π') fun z hz => by simpa [strandsOver] using hz]
      refine Finset.sum_congr rfl fun x hx => Finset.sum_congr ?_ fun _ _ => rfl
      ext z
      simp only [strandsOver, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
        at hx ⊢
      exact ⟨fun h => ⟨by rw [h, hx], h⟩, fun h => h.2⟩
  rw [LieHom.comp_apply, hθ p q hpq, map_sum]
  rw [← fib p fun x => ∑ y ∈ strandsOver (π ∘ π') q, genFamily ℚ x y]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [map_sum]
  simp_rw [← fib q]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y hy => hθ' x y fun e => hpq ?_
  simp only [strandsOver, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  rw [← hx, ← hy, e]

include hT hrename hlin in
/-- **Two free leaves double into a positive and a negative pair.** -/
theorem hasLeafMap_doublePair {col : Fin n → LeafSite g n} (hcol : IsFramePlaces col)
    {a b : Fin n} (hab : a ≠ b) (ha : col a = .free 0) (hb : col b = .free 0)
    {θ : DrinfeldKohnoLieAlgebra ℚ n →ₗ⁅ℚ⁆ DrinfeldKohnoLieAlgebra ℚ (n + 1)}
    {θ' : DrinfeldKohnoLieAlgebra ℚ (n + 1) →ₗ⁅ℚ⁆ DrinfeldKohnoLieAlgebra ℚ (n + 1 + 1)}
    (hθ : ∀ p q, p ≠ q → θ (genFamily ℚ p q) =
      ∑ x ∈ strandsOver (doubling a) p, ∑ y ∈ strandsOver (doubling a) q, genFamily ℚ x y)
    (hθ' : ∀ p q, p ≠ q → θ' (genFamily ℚ p q) = ∑ x ∈ strandsOver (doubling b.castSucc) p,
      ∑ y ∈ strandsOver (doubling b.castSucc) q, genFamily ℚ x y) :
    HasLeafMap T k (θ'.comp θ) col (doublePair col a b) := by
  have hcol' := hcol.doublePair hab (fun c σ e => by simp [ha] at e)
    (fun c σ e => by simp [hb] at e)
  set b' := a.succ.succAbove b with hb'
  refine hasLeafMap_of_doublings hT k hrename hℓ hcol'
    (((IsDoublings.refl n).step a).step b') (copiesLast a b).symm (fun c hc => ?_) ?_
  swap
  · intro p q hpq
    rw [cable_comp hθ hθ' hpq]
    have hover : ∀ {N : ℕ} (i x : Fin N), i.predAbove (i.succ.succAbove x) = x := fun i x => by
      rw [← copyLast_castSucc, predAbove_copyLast]
      simp [doubling]
    have hπ : doubling a ∘ doubling b.castSucc =
        (id ∘ a.predAbove) ∘ b'.predAbove ∘ copiesLast a b := funext fun x => by
      cases x using Fin.lastCases with
      | last =>
        simp only [Function.comp_apply, id_eq, copiesLast_last, ← hb', doubling, Fin.lastCases_last,
          Fin.lastCases_castSucc, Fin.predAbove_succ_self]
        exact (hover a b).symm
      | cast y =>
        simp only [Function.comp_apply, id_eq, copiesLast_castSucc, ← hb']
        rw [hover, predAbove_copyLast]
        simp [doubling]
    rw [hπ]
    rfl
  set col₂ := fun x => (doublePair col a b ((copiesLast a b).symm x)).restrict
    (copiesLast a b).symm with hcol₂
  set col₁ := adjacentPlaces col a (.free 0) (.free 0) with hcol₁
  have hfree₁ : col₁ a.castSucc = .free 0 ∧ col₁ a.succ = .free 0 :=
    ⟨adjacentPlaces_castSucc .., adjacentPlaces_succ ..⟩
  have hrest₁ : ∀ x, x ≠ a → col₁ (a.succ.succAbove x) = (col x).move a.succ.succAbove :=
    fun x hx => adjacentPlaces_succAbove hx _ _
  have hb₁ : col₁ b' = .free 0 := by rw [hb', hrest₁ b hab.symm, hb]; rfl
  have hcol₁' : IsFramePlaces col₁ := (hcol.doubleLeaf (fun c σ e => by simp [ha] at e)
    (.inl ⟨fun c σ e => by simp at e, fun c σ e => by simp at e⟩)).restrict (Equiv.injective _)
  set P := fun x : Fin n => b'.succ.succAbove (a.succ.succAbove x) with hP
  have hf : ∀ x, (copiesLast a b).symm (P x) = x.castSucc.castSucc := fun x =>
    (Equiv.symm_apply_eq _).2 (by rw [copiesLast_castSucc, copyLast_castSucc, hP])
  have hfa : (copiesLast a b).symm (b'.succ.succAbove a.succ) = (Fin.last n).castSucc :=
    (Equiv.symm_apply_eq _).2 (by rw [copiesLast_castSucc, copyLast_last])
  have hfb : (copiesLast a b).symm b'.succ = Fin.last (n + 1) :=
    (Equiv.symm_apply_eq _).2 (copiesLast_last a b).symm
  have hinj := (copiesLast a b).symm.injective
  have h₂P : ∀ x, x ≠ a → x ≠ b → col₂ (P x) = (col x).move P := fun x hxa hxb => by
    simp only [hcol₂, hf, doublePair, Fin.lastCases_castSucc, Function.update_of_ne hxb,
      Function.update_of_ne hxa]
    exact restrict_move_move hinj fun c σ _ => hf c
  have h₂a : col₂ (P a) = .pair (P b) true := by
    simp only [hcol₂, hf, doublePair, Fin.lastCases_castSucc, Function.update_of_ne hab,
      Function.update_self]
    rw [← hf b, restrict_pair_apply hinj]
  have h₂b : col₂ (P b) = .pair (P a) true := by
    simp only [hcol₂, hf, doublePair, Fin.lastCases_castSucc, Function.update_self]
    rw [← hf a, restrict_pair_apply hinj]
  have h₂a' : col₂ (b'.succ.succAbove a.succ) = .pair b'.succ false := by
    simp only [hcol₂, hfa, doublePair, Fin.lastCases_castSucc, Fin.lastCases_last]
    rw [← hfb, restrict_pair_apply hinj]
  have h₂b' : col₂ b'.succ = .pair (b'.succ.succAbove a.succ) false := by
    simp only [hcol₂, hfb, doublePair, Fin.lastCases_last]
    rw [← hfa, restrict_pair_apply hinj]
  let t₁ : Fin (n + 1) → ℤ := fun x => frameTwists col₁ (Fin.natAdd g x)
  set l₁ := crossTwists (g + g) a b with hl₁
  have hsplit₁ : (l₁.map fun z => (splitPlace (2 * (g + g)) a z.1, splitPlace (2 * (g + g)) a z.2.1,
      z.2.2)) = [(leftLeg (g + g) a.castSucc, leftLeg (g + g) b', true),
        (rightLeg (g + g) a.succ, rightLeg (g + g) b', false)] := by
    simp only [hl₁, crossTwists, List.map_cons, List.map_nil, splitPlace_leftLeg,
      splitPlace_rightLeg_self, splitPlace_rightLeg hab.symm, Fin.succAbove_succ_self, ← hb']
  have hlegs₁ : ∀ z ∈ l₁.map (fun z => (splitPlace (2 * (g + g)) a z.1,
      splitPlace (2 * (g + g)) a z.2.1, z.2.2)), 2 * (g + g) ≤ z.1.val := by
    intro z hz
    rw [hsplit₁] at hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · simp [leftLeg]
    · simp [rightLeg]; omega
  obtain ⟨l, hx, hy⟩ := exists_doubledTwists hcol ha hcol₁'
    (d := 1) (d' := twists (l₁.map fun z => (splitPlace (2 * (g + g)) a z.1,
      splitPlace (2 * (g + g)) a z.2.1, z.2.2))) (l₁ := l₁)
    (fun r _ => map_one r) (fun r hr => forget_twists_eq_one hr fun z hz => Or.inl (hlegs₁ z hz))
    (fun z hz => by
      simp only [hl₁, crossTwists, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · simp [leftLeg]
      · simp [rightLeg]; omega)
    (by simp [hl₁, crossTwists, twistClass, slideClass_rightLegs hab])
    (by
      rw [slideClass_twists, prod_siteClass_of_doubled ha hrest₁, hfree₁.1, hfree₁.2]
      simp only [siteClass, mul_one]
      exact mul_comm _ _)
    (fun x => frameTwists col (Fin.natAdd g x)) t₁
  obtain ⟨l', hx', hy'⟩ := exists_doubledTwists hcol₁' hb₁ (col' := col₂)
    (hcol'.restrict (Equiv.injective _))
    (d := twists (l₁.map fun z => (splitPlace (2 * (g + g)) a z.1,
      splitPlace (2 * (g + g)) a z.2.1, z.2.2))) (d' := 1)
    (l₁ := l₁.map fun z => (splitPlace (2 * (g + g)) a z.1,
      splitPlace (2 * (g + g)) a z.2.1, z.2.2))
    (fun r hr => forget_twists_eq_one hr fun z hz => Or.inl (hlegs₁ z hz)) (fun r _ => map_one r)
    hlegs₁ (slideClass_twists _) (by
      rw [map_one, one_mul, hsplit₁]
      have hne : b' ≠ a.succ := Fin.succAbove_ne _ _
      have hab' : a.castSucc ≠ b' := fun e => hab (Fin.succAbove_right_injective
        ((Fin.succAbove_succ_self a).trans e))
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        splitPlace_leftLeg, splitPlace_rightLeg_self, splitPlace_rightLeg hne.symm]
      have hA : b'.succ.succAbove a.castSucc = P a := by simp [hP, Fin.succAbove_succ_self]
      have hB : b'.succ.succAbove b' = P b := rfl
      rw [hA, hB, Fin.prod_univ_succAbove _ b'.succ, Fin.prod_univ_succAbove _ a.succ,
        Fin.prod_univ_succAbove (fun x => siteClass (b'.succ.succAbove x)
          (LeafSite.move b'.succ.succAbove (col₁ x))) a.succ, hfree₁.2]
      simp only [LeafSite.move, siteClass.eq_def (b'.succ.succAbove a.succ) (LeafSite.free 0),
        one_mul]
      have hfun : ∀ x, siteClass (P x) (col₂ (P x)) =
          ((if x = a then siteClass (P a) (.pair (P b) true) else 1) *
            (if x = b then siteClass (P b) (.pair (P a) true) else 1)) *
            siteClass (P x) ((col₁ (a.succ.succAbove x)).move b'.succ.succAbove) := fun x => by
        rcases eq_or_ne x a with rfl | hxa
        · simp [hab, h₂a, Fin.succAbove_succ_self, hfree₁.1, LeafSite.move, siteClass]
        rcases eq_or_ne x b with rfl | hxb
        · simp [hab.symm, h₂b, ← hb', hb₁, LeafSite.move, siteClass]
        rw [if_neg hxa, if_neg hxb, one_mul, one_mul, h₂P x hxa hxb, hrest₁ x hxa]
        congr 1
        cases col x <;> rfl
      change _ * (_ * ∏ x, siteClass (P x) (col₂ (P x))) = (∏ x, siteClass (P x) _) * _
      rw [Finset.prod_congr rfl fun x _ => hfun x, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_ite_eq', Finset.prod_ite_eq', if_pos (Finset.mem_univ a),
        if_pos (Finset.mem_univ b), h₂a', h₂b',
        siteClass_pair_mul (fun e : P a = P b => hab (Fin.succAbove_right_injective
          (Fin.succAbove_right_injective e))) true, ← mul_assoc,
        siteClass_pair_mul (Fin.succAbove_ne b'.succ a.succ).symm false,
        twistClass_swap (Fin.succAbove_ne b'.succ a.succ).symm false]
      have hne' := (Fin.succAbove_ne b'.succ a.succ)
      have hPne : P b ≠ P a := fun e => hab
        (Fin.succAbove_right_injective (Fin.succAbove_right_injective e)).symm
      have hR : twistClass (2 * (g + g)) (consecutivePairs (g + g))
          (rightLeg (g + g) (b'.succ.succAbove a.succ), rightLeg (g + g) b'.succ, false) =
          twistClass (2 * (g + g)) (consecutivePairs (g + g))
            (letterTwist (b'.succ.succAbove a.succ, Sum.inr b'.succ, false)) := by
        simp only [twistClass, letterTwist, letterStrand, Sum.elim_inr, hne'.symm, if_false,
          Bool.false_eq_true, slideClass_rightLegs hne']
      have hL : twistClass (2 * (g + g)) (consecutivePairs (g + g))
          (leftLeg (g + g) (P a), leftLeg (g + g) (P b), true) =
          twistClass (2 * (g + g)) (consecutivePairs (g + g))
            (letterTwist (P a, Sum.inr (P b), true)) := by
        simp only [twistClass, letterTwist, letterStrand, Sum.elim_inr, hPne, if_false, if_true]
      rw [hR, hL]
      ac_rfl)
    t₁ (fun x => frameTwists col₂ (Fin.natAdd g x))
  rw [one_mul] at hx hy'
  refine (slotEq_plug_frame_double k hℓ hlin hc a hx hy ?_ fun j hj => ?_).trans
    (slotEq_plug_frame_double k hℓ hlin (Subgroup.map_mem_lowerCentralSeries _ le_top hc) b' hx' hy'
      ?_ fun j hj => ?_)
  · simp [t₁, frameTwists_natAdd, ha, hfree₁.1, hfree₁.2]
  · simp only [t₁, frameTwists_natAdd, hrest₁ j hj]
    cases col j <;> rfl
  · simp [t₁, frameTwists_natAdd, hb₁, h₂b', show b'.castSucc = P b by
      simp [hP, ← hb', Fin.succAbove_succ_self], h₂b]
  · simp only [t₁, frameTwists_natAdd]
    rcases eq_or_ne j a.succ with rfl | hj'
    · rw [h₂a', hfree₁.2]
    obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq hj'
    rcases eq_or_ne x a with rfl | hxa
    · rw [show b'.succ.succAbove (x.succ.succAbove x) = P x from rfl, h₂a,
        Fin.succAbove_succ_self, hfree₁.1]
    · rw [show b'.succ.succAbove (a.succ.succAbove x) = P x from rfl,
        h₂P x hxa fun e => hj (by rw [hb', e]), hrest₁ x hxa]
      cases col x <;> rfl

end Doubling

end FiniteTypeFoundations.CylinderLie

end
