/-
A leaf doubled into two rings or into two free leaves.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Rule.DoubledSlides
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Rule.LeafDoubling

/-!
# A leaf doubled into rings or free leaves

A free leaf with no framing is the merge of two rings round one leg of the product with opposite
signs, and a free leaf is the merge of two free leaves whose framings add up to its framing.

## Main results

* `FiniteTypeFoundations.CylinderLie.hasLeafMap_ring`: two opposite rings.
* `FiniteTypeFoundations.CylinderLie.hasLeafMap_free`: two free leaves.
-/

open CategoryTheory MonoidalCategory Braid TangleB TangleB.RibbonCat
open ChordDiagram ChordDiagram.DrinfeldKohnoLieAlgebra
open FiniteTypeFoundations.LinkedRings FiniteTypeFoundations.PureBraid

noncomputable section

namespace FiniteTypeFoundations.CylinderLie

variable {g : ℕ} {T : CongruenceFiltration (Cylinder g)} (hT : IsYFiltration T) (k : ℕ+)
  (hℓ : (frameBands g).length = 2 * (g + g))
  (hlin : ∀ (n : ℕ) (c : ↥(PureBraidGroup n)) (x y : ↥(PureBraidGroup (2 * (g + g) + 2 * n))) t,
    c ∈ pureLCS n k → SameLinking (2 * (g + g)) x y →
      SlotEq (presentedUpTo g g ((k : ℕ) + 1) (v := pairSigns g) (u := pairSigns g))
        (plug (cup true) (cap' true) c (framedPlat (cap' true) (frameBands g) hℓ (frameEnds g)
          (frameTops g) twistPowApp x t))
        (plug (cup true) (cap' true) c (framedPlat (cap' true) (frameBands g) hℓ (frameEnds g)
          (frameTops g) twistPowApp y t)))
  (hrename : ∀ {n m : ℕ} (col : Fin m → LeafSite g m), IsFramePlaces col →
    ∀ (f : Fin n → Fin m), Function.Injective f → ∀ (h : n ≤ m) (β : BraidGroup m),
    (∀ a, BraidGroup.toPerm m β (Fin.castLE h a) = f a) →
    ∀ c ∈ pureLCS n k, ∀ u v : Cylinder g,
      IsFrameForm (fun a => (col (f a)).restrict f) ↑c u →
      IsFrameForm col ↑(renameAlong h β c) v → T.rel ((k : ℕ) + 1) u v)
  {n : ℕ} {col : Fin n → LeafSite g n} (hcol : IsFramePlaces col) {i : Fin n}
  {θ : DrinfeldKohnoLieAlgebra ℚ n →ₗ⁅ℚ⁆ DrinfeldKohnoLieAlgebra ℚ (n + 1)}
  (hθ : ∀ p q, p ≠ q → θ (genFamily ℚ p q) = ∑ a ∈ ChordRoot.strandsOver (ChordRoot.doubling i) p,
    ∑ b ∈ ChordRoot.strandsOver (ChordRoot.doubling i) q, genFamily ℚ a b)

include hT hlin hrename hcol hθ in
/-- A doubled free leaf, when the letters of its two pieces are the class of given twists. -/
theorem hasLeafMap_doubleLeaf_of_letters {t₀ : ℤ} (hi : col i = .free t₀)
    {u v : LeafSite g (n + 1)}
    (huv : IsFramePlaces (doubleLeaf col i u v))
    (ht : t₀ = frameTwists (fun a => (doubleLeaf col i u v ((copyLast i).symm a)).restrict
        (copyLast i).symm) (Fin.natAdd g i.castSucc) +
      frameTwists (fun a => (doubleLeaf col i u v ((copyLast i).symm a)).restrict
        (copyLast i).symm) (Fin.natAdd g i.succ))
    (l₁ : List (Fin (2 * (g + g) + 2 * n) × Fin (2 * (g + g) + 2 * n) × Bool))
    (hlegs : ∀ z ∈ l₁, 2 * (g + g) ≤ z.1.val)
    (hc : (l₁.map (twistClass (2 * (g + g)) (consecutivePairs (g + g)))).prod = 1)
    (hc' : siteClass i.castSucc (u.restrict (copyLast i).symm) *
        siteClass i.succ (v.restrict (copyLast i).symm) =
      ((l₁.map fun z => (splitPlace (2 * (g + g)) i z.1, splitPlace (2 * (g + g)) i z.2.1,
        z.2.2)).map (twistClass (2 * (g + g)) (consecutivePairs (g + g)))).prod) :
    HasLeafMap T k θ col (doubleLeaf col i u v) := by
  set col' := fun a => (doubleLeaf col i u v ((copyLast i).symm a)).restrict (copyLast i).symm
    with hcol'
  refine hasLeafMap_doubleLeaf hT k hℓ hlin hrename i huv rfl rfl ?_ rfl ?_ hθ
  · simpa [frameTwists, hi] using ht
  · obtain ⟨l, h₁, h₂⟩ := exists_doubledTwists hcol hi
      (huv.restrict (copyLast i).symm.injective) (d := 1) (d' := 1) (fun _ _ => map_one _)
      (fun _ _ => map_one _) hlegs (by rw [map_one, hc]) (col' := col') (by
        rw [map_one, one_mul,
          prod_siteClass_of_doubled hi fun a ha => restrict_doubleLeaf_other col ha u v,
          ← hc', hcol']
        simp only [restrict_doubleLeaf_castSucc, restrict_doubleLeaf_succ])
      (fun a => frameTwists col (Fin.natAdd g a)) (fun a => frameTwists col' (Fin.natAdd g a))
    rw [one_mul] at h₁ h₂
    exact ⟨l, h₁, h₂⟩

include hT hlin hrename hcol hθ in
/-- **A free leaf with no framing is two opposite rings round one leg.** -/
theorem hasLeafMap_ring (hi : col i = .free 0) {w : LeafSite g n} (hw : w.IsRing) :
    HasLeafMap T k θ col
      (doubleLeaf col i (w.move Fin.castSucc) (w.flip.move Fin.castSucc)) := by
  have huv : IsFramePlaces
      (doubleLeaf col i (w.move Fin.castSucc) (w.flip.move Fin.castSucc)) :=
    hcol.doubleLeaf (fun b σ e => by simp [hi] at e) (.inl (by
      cases w <;> simp_all [LeafSite.IsRing, LeafSite.move, LeafSite.flip]))
  have key : ∀ (P : Fin (g + g)) (σ : Bool),
      ∃ l₁ : List (Fin (2 * (g + g) + 2 * n) × Fin (2 * (g + g) + 2 * n) × Bool),
      (∀ z ∈ l₁, 2 * (g + g) ≤ z.1.val) ∧
      (l₁.map (twistClass (2 * (g + g)) (consecutivePairs (g + g)))).prod = 1 ∧
      twistClass (2 * (g + g)) (consecutivePairs (g + g))
          (letterTwist ((i.castSucc, Sum.inl P, σ) : LeafLetter (g + g) (n + 1))) *
        twistClass (2 * (g + g)) (consecutivePairs (g + g))
          (letterTwist ((i.succ, Sum.inl P, !σ) : LeafLetter (g + g) (n + 1))) =
      ((l₁.map fun z => (splitPlace (2 * (g + g)) i z.1, splitPlace (2 * (g + g)) i z.2.1,
        z.2.2)).map (twistClass (2 * (g + g)) (consecutivePairs (g + g)))).prod := by
    intro P σ
    refine ⟨[(leftLeg (g + g) i, ⟨2 * P.val, by omega⟩, σ),
      (rightLeg (g + g) i, ⟨2 * P.val, by omega⟩, σ)], ?_, ?_, ?_⟩
    · simp [leftLeg, rightLeg]; omega
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, twistClass,
        slideClass_rightLeg (pairs := consecutivePairs (g + g)) i
          (w := (⟨2 * P.val, by omega⟩ : Fin (2 * (g + g) + 2 * n)))
          (by simp [leftLeg, Fin.ext_iff]; omega) (by simp [rightLeg, Fin.ext_iff]; omega)]
      cases σ <;> simp
    · have hP : splitPlace (2 * (g + g)) i (⟨2 * P.val, by omega⟩ : Fin (2 * (g + g) + 2 * n)) =
          ⟨2 * P.val, by omega⟩ := by
        simp only [splitPlace, Fin.ext_iff]
        split_ifs <;> omega
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hP,
        splitPlace_leftLeg, splitPlace_rightLeg_self, Fin.succAbove_succ_self, twistClass,
        letterTwist, letterStrand, Sum.elim_inl,
        slideClass_rightLeg (pairs := consecutivePairs (g + g)) i.succ
          (w := (⟨2 * P.val, by omega⟩ : Fin (2 * (g + g) + 2 * (n + 1))))
          (by simp [leftLeg, Fin.ext_iff]; omega) (by simp [rightLeg, Fin.ext_iff]; omega)]
      cases σ <;> simp
  have ht : (0 : ℤ) = frameTwists (fun a => (doubleLeaf col i (w.move Fin.castSucc)
        (w.flip.move Fin.castSucc) ((copyLast i).symm a)).restrict (copyLast i).symm)
        (Fin.natAdd g i.castSucc) +
      frameTwists (fun a => (doubleLeaf col i (w.move Fin.castSucc) (w.flip.move Fin.castSucc)
        ((copyLast i).symm a)).restrict (copyLast i).symm) (Fin.natAdd g i.succ) := by
    simp only [frameTwists, Fin.addCases_right, restrict_doubleLeaf_castSucc,
      restrict_doubleLeaf_succ]
    cases w <;> first | rfl | exact hw.elim
  cases w with
  | bottom j σ =>
    obtain ⟨l₁, h₁, h₂, h₃⟩ := key (j.castAdd g) σ
    exact hasLeafMap_doubleLeaf_of_letters hT k hℓ hlin hrename hcol hθ hi huv ht l₁ h₁ h₂ h₃
  | top j σ =>
    obtain ⟨l₁, h₁, h₂, h₃⟩ := key (j.natAdd g) σ
    exact hasLeafMap_doubleLeaf_of_letters hT k hℓ hlin hrename hcol hθ hi huv ht l₁ h₁ h₂ h₃
  | pair b σ => simp [LeafSite.IsRing] at hw
  | free t => simp [LeafSite.IsRing] at hw

include hT hlin hrename hcol hθ in
/-- **A free leaf is two free leaves whose framings add up to its framing.** -/
theorem hasLeafMap_free {t t' : ℤ} (hi : col i = .free (t + t')) :
    HasLeafMap T k θ col (doubleLeaf col i (.free t) (.free t')) := by
  refine hasLeafMap_doubleLeaf_of_letters hT k hℓ hlin hrename hcol hθ hi
    (hcol.doubleLeaf (fun b σ e => by simp [hi] at e)
      (.inl ⟨fun b σ e => by simp at e, fun b σ e => by simp at e⟩)) ?_ [] (by simp) (by simp) ?_
  · simp only [frameTwists, Fin.addCases_right, restrict_doubleLeaf_castSucc,
      restrict_doubleLeaf_succ]
    rfl
  · simp [siteClass, LeafSite.restrict]

end FiniteTypeFoundations.CylinderLie

end
