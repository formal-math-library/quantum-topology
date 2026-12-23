/-
The seams of minimal surfaces of the cyclic closed third move are unique.
-/
import Canon.Lemmas.ClarkMorrisonWalker.CyclicMoveTurns
import Canon.Lemmas.ClarkMorrisonWalker.TableMinimal

/-!
# Uniqueness of the seams of minimal surfaces

Seams that pair marks on one strand are one of two pairings, of which only the one of the named
surfaces has the Euler characteristic of a product.

## Main results

* `ClarkMorrisonWalker.CyclicClosure.slideP_unique` and the like: the surfaces are the named ones.
-/

noncomputable section

namespace ClarkMorrisonWalker.CyclicClosure

open BarNatan CategoryTheory Sum Function Diagram Diagram.PD TableLabels

set_option synthInstance.maxSize 32768

/-- An involution that agrees at each point with one of two involutions that differ on four points
only is one of them. -/
theorem eq_or_eq_of_two {α : Type} {f A B : α → α} (hf : Involutive f) (hA : Involutive A)
    (hB : Involutive B) (x₀ : α)
    (hab : ∀ x, A x = B x ∨ x = x₀ ∨ x = A x₀ ∨ x = B x₀ ∨ x = B (A x₀))
    (h : ∀ x, f x = A x ∨ f x = B x) : f = A ∨ f = B := by
  by_cases h₀ : f x₀ = A x₀
  · left; funext x
    rcases hab x with e | rfl | rfl | rfl | rfl
    · exact (h x).elim id fun e' => e'.trans e.symm
    · exact h₀
    · rw [hA, ← h₀, hf]
    · refine (h _).elim id fun e => ?_
      rw [hB] at e
      have e₂ : f x₀ = B x₀ := (congrArg f e).symm.trans (hf _)
      rw [e, ← h₀.symm.trans e₂, hA]
    · refine (h _).elim id fun e => ?_
      rw [hB] at e
      have e₃ : f (A x₀) = B (A x₀) := (congrArg f e).symm.trans (hf _)
      rw [e, ← ((hf x₀).symm.trans (congrArg f h₀)).trans e₃]
  · have h₁ : f x₀ = B x₀ := (h x₀).resolve_left h₀
    have h₂ : f (A x₀) = B (A x₀) := (h _).resolve_left fun e => h₀ (by
      rw [hA] at e
      exact (congrArg f e).symm.trans (hf _))
    right; funext x
    rcases hab x with e | rfl | rfl | rfl | rfl
    · exact (h x).elim (fun e' => e'.trans e) id
    · exact h₁
    · exact h₂
    · rw [hB, ← h₁, hf]
    · rw [hB, ← h₂, hf]

/-- The number of a mark of the hole. -/
def holeMarkNo {st : List Bool} {L L' : OrientedTangleDiagram st} : HoleMark L L' → Fin 12 :=
  Sum.elim (fun x => Fin.ofNat 12 (2 * x.1.val + x.2.toNat))
    fun x => Fin.ofNat 12 (6 + 2 * x.1.val + x.2.toNat)

/-- The mark of the hole at a mark. -/
def holeOf₀₁ {a : frame₀.toCode.1.State} {b : frame₁.toCode.1.State} :
    RecordMark frame₀ a ⊕ RecordMark frame₁ b → HoleMark L₀ L₁ :=
  Sum.map (fun x => (Fin.ofNat 3 x.1.1.val, x.2)) fun x => (Fin.ofNat 3 x.1.1.val, x.2)

/-- Seams in the hole that keep strands are one of two pairings. -/
theorem seams₀₁_cases {a : frame₀.toCode.1.State} {b : frame₁.toCode.1.State}
    {mate A B : HoleMark L₀ L₁ → HoleMark L₀ L₁}
    (hm : IsSeamPairing (stateMate (seams₀₁ mate a b)))
    (hA : IsSeamPairing (stateMate (seams₀₁ A a b)))
    (hB : IsSeamPairing (stateMate (seams₀₁ B a b))) (strand : Fin 12 → Fin 4)
    (x₀ : RecordMark frame₀ a ⊕ RecordMark frame₁ b)
    (hlab : ∀ m, strand (holeMarkNo m) ≠ 3 → strand (holeMarkNo (mate m)) = strand (holeMarkNo m))
    (hab : ∀ x, seams₀₁ A a b x = seams₀₁ B a b x ∨ x = x₀ ∨ x = seams₀₁ A a b x₀ ∨
      x = seams₀₁ B a b x₀ ∨ x = seams₀₁ B a b (seams₀₁ A a b x₀))
    (hkey : ∀ (x : RecordMark frame₀ a ⊕ RecordMark frame₁ b) (k : HoleMark L₀ L₁),
      strand (holeMarkNo (holeOf₀₁ x)) ≠ 3 ∧
        (strand (holeMarkNo k) = strand (holeMarkNo (holeOf₀₁ x)) →
          let z := holeMarkOr code others region₀ seam₀ isRegionGluing₀ region₁ seam₁
            isRegionGluing₁ x k
          startsAt z = !startsAt x → z = seams₀₁ A a b x ∨ z = seams₀₁ B a b x)) :
    seams₀₁ mate a b = seams₀₁ A a b ∨ seams₀₁ mate a b = seams₀₁ B a b := by
  refine eq_or_eq_of_two (startsAt_of_isSeamPairing hm).1 (startsAt_of_isSeamPairing hA).1
    (startsAt_of_isSeamPairing hB).1 x₀ hab fun x => ?_
  have hx : seams₀₁ mate a b x = holeMarkOr code others region₀ seam₀ isRegionGluing₀
      region₁ seam₁ isRegionGluing₁ x (mate (holeOf₀₁ x)) := by
    have k₀ : ∀ k, ((holeCrossing L₀ others).symm (inl k)).val % 3 = k.val := by decide +kernel
    have k₁ : ∀ k, ((holeCrossing L₁ others).symm (inl k)).val % 3 = k.val := by decide +kernel
    have h₀ : ∀ c, holeCrossing L₀ others c = inl (Fin.ofNat 3 c.val) := fun c => by
      rcases hc : holeCrossing L₀ others c with k | y
      · have := k₀ k
        rw [← hc, Equiv.symm_apply_apply] at this
        exact congrArg inl (Fin.ext this.symm)
      · exact y.1.elim0
    have h₁ : ∀ c, holeCrossing L₁ others c = inl (Fin.ofNat 3 c.val) := fun c => by
      rcases hc : holeCrossing L₁ others c with k | y
      · have := k₁ k
        rw [← hc, Equiv.symm_apply_apply] at this
        exact congrArg inl (Fin.ext this.symm)
      · exact y.1.elim0
    rcases x with x | x
    · exact (congrArg (Sum.elim _ _) (h₀ x.1.1)).trans rfl
    · exact (congrArg (Sum.elim _ _) (h₁ x.1.1)).trans rfl
  obtain ⟨hp, hk⟩ := hkey x (mate (holeOf₀₁ x))
  rw [hx]
  exact hk (hlab _ hp) (hx ▸ (startsAt_of_isSeamPairing hm).2 x)

/-- The mark of the hole at a mark. -/
def holeOf₀₀ {a : frame₀.toCode.1.State} {b : frame₀.toCode.1.State} :
    RecordMark frame₀ a ⊕ RecordMark frame₀ b → HoleMark L₀ L₀ :=
  Sum.map (fun x => (Fin.ofNat 3 x.1.1.val, x.2)) fun x => (Fin.ofNat 3 x.1.1.val, x.2)

/-- Seams in the hole that keep strands are one of two pairings. -/
theorem seams₀₀_cases {a : frame₀.toCode.1.State} {b : frame₀.toCode.1.State}
    {mate A B : HoleMark L₀ L₀ → HoleMark L₀ L₀}
    (hm : IsSeamPairing (stateMate (seams₀₀ mate a b)))
    (hA : IsSeamPairing (stateMate (seams₀₀ A a b)))
    (hB : IsSeamPairing (stateMate (seams₀₀ B a b))) (strand : Fin 12 → Fin 4)
    (x₀ : RecordMark frame₀ a ⊕ RecordMark frame₀ b)
    (hlab : ∀ m, strand (holeMarkNo m) ≠ 3 → strand (holeMarkNo (mate m)) = strand (holeMarkNo m))
    (hab : ∀ x, seams₀₀ A a b x = seams₀₀ B a b x ∨ x = x₀ ∨ x = seams₀₀ A a b x₀ ∨
      x = seams₀₀ B a b x₀ ∨ x = seams₀₀ B a b (seams₀₀ A a b x₀))
    (hkey : ∀ (x : RecordMark frame₀ a ⊕ RecordMark frame₀ b) (k : HoleMark L₀ L₀),
      strand (holeMarkNo (holeOf₀₀ x)) ≠ 3 ∧
        (strand (holeMarkNo k) = strand (holeMarkNo (holeOf₀₀ x)) →
          let z := holeMarkOr code others region₀ seam₀ isRegionGluing₀ region₀ seam₀
            isRegionGluing₀ x k
          startsAt z = !startsAt x → z = seams₀₀ A a b x ∨ z = seams₀₀ B a b x)) :
    seams₀₀ mate a b = seams₀₀ A a b ∨ seams₀₀ mate a b = seams₀₀ B a b := by
  refine eq_or_eq_of_two (startsAt_of_isSeamPairing hm).1 (startsAt_of_isSeamPairing hA).1
    (startsAt_of_isSeamPairing hB).1 x₀ hab fun x => ?_
  have hx : seams₀₀ mate a b x = holeMarkOr code others region₀ seam₀ isRegionGluing₀
      region₀ seam₀ isRegionGluing₀ x (mate (holeOf₀₀ x)) := by
    have k₀ : ∀ k, ((holeCrossing L₀ others).symm (inl k)).val % 3 = k.val := by decide +kernel
    have k₁ : ∀ k, ((holeCrossing L₀ others).symm (inl k)).val % 3 = k.val := by decide +kernel
    have h₀ : ∀ c, holeCrossing L₀ others c = inl (Fin.ofNat 3 c.val) := fun c => by
      rcases hc : holeCrossing L₀ others c with k | y
      · have := k₀ k
        rw [← hc, Equiv.symm_apply_apply] at this
        exact congrArg inl (Fin.ext this.symm)
      · exact y.1.elim0
    have h₁ : ∀ c, holeCrossing L₀ others c = inl (Fin.ofNat 3 c.val) := fun c => by
      rcases hc : holeCrossing L₀ others c with k | y
      · have := k₁ k
        rw [← hc, Equiv.symm_apply_apply] at this
        exact congrArg inl (Fin.ext this.symm)
      · exact y.1.elim0
    rcases x with x | x
    · exact (congrArg (Sum.elim _ _) (h₀ x.1.1)).trans rfl
    · exact (congrArg (Sum.elim _ _) (h₁ x.1.1)).trans rfl
  obtain ⟨hp, hk⟩ := hkey x (mate (holeOf₀₀ x))
  rw [hx]
  exact hk (hlab _ hp) (hx ▸ (startsAt_of_isSeamPairing hm).2 x)

/-- The strands at the marks between the two states of `slideP`. -/
def slidePStrand : Fin 12 → Fin 4 := ![3, 3, 1, 0, 0, 1, 3, 3, 2, 1, 1, 2]

/-- The other seams on the strands of `slideP`. -/
def slidePAltMate : HoleMark L₀ L₁ → HoleMark L₀ L₁ :=
  pairing [(inl ((1 : Fin 3), true), inl ((2 : Fin 3), false)),
    (inl ((2 : Fin 3), true), inr ((1 : Fin 3), true)),
    (inr ((1 : Fin 3), false), inr ((2 : Fin 3), true)),
    (inr ((2 : Fin 3), false), inl ((1 : Fin 3), false))]

/-- The regions of `slidePAlt`. -/
def slidePAltRegions : PointLabelling (seams₀₁ slidePAltMate iso₀ iso₁) (dartJoin sameArc₀₁) (Fin 3)
    :=
  regionTable ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0]
    ![0, 2, 4, 2, 4, 0, 1, 4, 3, 4, 1, 1, 1, 2, 1, 1, 3, 3, 1, 0, 3, 1, 1, 3]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The boundary curves of `slidePAlt`. -/
def slidePAltCurves : PointLabelling (seams₀₁ slidePAltMate iso₀ iso₁) (fun _ _ => False) (Fin 4) :=
  curveTable ![0, 0, 1, 1, 1, 2, 0, 1, 1, 1, 0, 2, 0, 0, 1, 1, 1, 0, 0, 3, 1, 3, 0, 0]
    ![0, 2, 0, 2, 3, 0, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 3, 3, 1, 0, 1, 1, 1, 3]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **A surface on the strands with the Euler characteristic of a product is `slideP`.** -/
theorem slideP_unique {mate : HoleMark L₀ L₁ → HoleMark L₀ L₁}
    (hm : IsSeamPairing (stateMate (seams₀₁ mate iso₀ iso₁)))
    (hlab : ∀ m, slidePStrand (holeMarkNo m) ≠ 3 →
      slidePStrand (holeMarkNo (mate m)) = slidePStrand (holeMarkNo m))
    (hχ : (stateSurface hm (dartJoin sameArc₀₁)).eulerChar = 0) :
    stateSurface hm (dartJoin sameArc₀₁) = slideP := by
  have hB : IsSeamPairing (stateMate (seams₀₁ slidePAltMate iso₀ iso₁)) :=
    isSeamPairing_of_startsAt (by decide +kernel)
  rcases seams₀₁_cases hm isSeamPairing_slideP hB slidePStrand
    (inl (⟨crossingNo₀ 1, by decide +kernel⟩, false)) hlab (by decide +kernel) (by decide +kernel)
      with he | he
  · exact stateSurface_congr he hm isSeamPairing_slideP _
  · rw [stateSurface_congr he hm hB, eulerChar_stateSurface_eq hB slidePAltRegions slidePAltCurves
      ![0, 0, 1, 2] (by decide +kernel)] at hχ
    exact absurd hχ (by decide +kernel)

/-- The strands at the marks between the two states of `slideU`. -/
def slideUStrand : Fin 12 → Fin 4 := ![3, 3, 3, 3, 1, 1, 1, 0, 2, 1, 0, 2]

/-- The other seams on the strands of `slideU`. -/
def slideUAltMate : HoleMark L₀ L₁ → HoleMark L₀ L₁ :=
  pairing [(inl ((2 : Fin 3), true), inr ((1 : Fin 3), true)),
    (inr ((0 : Fin 3), false), inl ((2 : Fin 3), false)),
    (inr ((1 : Fin 3), false), inr ((2 : Fin 3), true)),
    (inr ((2 : Fin 3), false), inr ((0 : Fin 3), true))]

/-- The regions of `slideUAlt`. -/
def slideUAltRegions : PointLabelling (seams₀₁ slideUAltMate isoU₀ isoV₁) (dartJoin sameArc₀₁)
    (Fin 4) :=
  regionTable ![0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 3, 2, 3, 0, 1]
    ![0, 2, 4, 2, 0, 2, 1, 1, 4, 4, 1, 1, 4, 3, 1, 0, 3, 3, 1, 0, 1, 1, 1, 4]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The boundary curves of `slideUAlt`. -/
def slideUAltCurves : PointLabelling (seams₀₁ slideUAltMate isoU₀ isoV₁) (fun _ _ => False) (Fin 6)
    :=
  curveTable ![0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0, 3, 0, 1, 4, 1, 0, 0, 5, 4, 5, 0, 3]
    ![0, 2, 0, 2, 0, 2, 1, 1, 1, 1, 1, 1, 0, 3, 1, 0, 3, 3, 1, 0, 1, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **A surface on the strands with the Euler characteristic of a product is `slideU`.** -/
theorem slideU_unique {mate : HoleMark L₀ L₁ → HoleMark L₀ L₁}
    (hm : IsSeamPairing (stateMate (seams₀₁ mate isoU₀ isoV₁)))
    (hlab : ∀ m, slideUStrand (holeMarkNo m) ≠ 3 →
      slideUStrand (holeMarkNo (mate m)) = slideUStrand (holeMarkNo m))
    (hχ : (stateSurface hm (dartJoin sameArc₀₁)).eulerChar = 0) :
    stateSurface hm (dartJoin sameArc₀₁) = slideU := by
  have hB : IsSeamPairing (stateMate (seams₀₁ slideUAltMate isoU₀ isoV₁)) :=
    isSeamPairing_of_startsAt (by decide +kernel)
  rcases seams₀₁_cases hm isSeamPairing_slideU hB slideUStrand
    (inl (⟨crossingNo₀ 2, by decide +kernel⟩, false)) hlab (by decide +kernel) (by decide +kernel)
      with he | he
  · exact stateSurface_congr he hm isSeamPairing_slideU _
  · rw [stateSurface_congr he hm hB, eulerChar_stateSurface_eq hB slideUAltRegions slideUAltCurves
      ![0, 0, 1, 1, 2, 3] (by decide +kernel)] at hχ
    exact absurd hχ (by decide +kernel)

/-- The strands at the marks between the two states of `slideV`. -/
def slideVStrand : Fin 12 → Fin 4 := ![1, 2, 2, 0, 0, 1, 3, 3, 3, 3, 2, 2]

/-- The other seams on the strands of `slideV`. -/
def slideVAltMate : HoleMark L₀ L₁ → HoleMark L₀ L₁ :=
  pairing [(inl ((0 : Fin 3), true), inr ((2 : Fin 3), true)),
    (inl ((1 : Fin 3), true), inl ((2 : Fin 3), false)),
    (inl ((2 : Fin 3), true), inl ((0 : Fin 3), false)),
    (inr ((2 : Fin 3), false), inl ((1 : Fin 3), false))]

/-- The regions of `slideVAlt`. -/
def slideVAltRegions : PointLabelling (seams₀₁ slideVAltMate isoV₀ isoU₁) (dartJoin sameArc₀₁)
    (Fin 4) :=
  regionTable ![0, 1, 2, 0, 0, 3, 0, 0, 0, 2, 1, 3, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0]
    ![0, 0, 0, 4, 3, 0, 1, 4, 4, 1, 1, 1, 1, 1, 1, 1, 2, 4, 4, 1, 3, 3, 3, 3]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The boundary curves of `slideVAlt`. -/
def slideVAltCurves : PointLabelling (seams₀₁ slideVAltMate isoV₀ isoU₁) (fun _ _ => False) (Fin 6)
    :=
  curveTable ![0, 1, 2, 3, 3, 4, 0, 3, 3, 2, 1, 4, 0, 0, 3, 3, 3, 5, 5, 3, 3, 3, 0, 0]
    ![0, 0, 0, 0, 3, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 0, 1, 1, 3, 3, 3, 3]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **A surface on the strands with the Euler characteristic of a product is `slideV`.** -/
theorem slideV_unique {mate : HoleMark L₀ L₁ → HoleMark L₀ L₁}
    (hm : IsSeamPairing (stateMate (seams₀₁ mate isoV₀ isoU₁)))
    (hlab : ∀ m, slideVStrand (holeMarkNo m) ≠ 3 →
      slideVStrand (holeMarkNo (mate m)) = slideVStrand (holeMarkNo m))
    (hχ : (stateSurface hm (dartJoin sameArc₀₁)).eulerChar = 0) :
    stateSurface hm (dartJoin sameArc₀₁) = slideV := by
  have hB : IsSeamPairing (stateMate (seams₀₁ slideVAltMate isoV₀ isoU₁)) :=
    isSeamPairing_of_startsAt (by decide +kernel)
  rcases seams₀₁_cases hm isSeamPairing_slideV hB slideVStrand
    (inl (⟨crossingNo₀ 0, by decide +kernel⟩, true)) hlab (by decide +kernel) (by decide +kernel)
      with he | he
  · exact stateSurface_congr he hm isSeamPairing_slideV _
  · rw [stateSurface_congr he hm hB, eulerChar_stateSurface_eq hB slideVAltRegions slideVAltCurves
      ![0, 1, 2, 0, 3, 2] (by decide +kernel)] at hχ
    exact absurd hχ (by decide +kernel)

/-- The strands at the marks between the two states of `slideT`. -/
def slideTStrand : Fin 12 → Fin 4 := ![2, 1, 3, 3, 1, 2, 1, 0, 3, 3, 0, 1]

/-- The other seams on the strands of `slideT`. -/
def slideTAltMate : HoleMark L₀ L₁ → HoleMark L₀ L₁ :=
  pairing [(inl ((0 : Fin 3), true), inr ((2 : Fin 3), true)),
    (inl ((2 : Fin 3), true), inl ((0 : Fin 3), false)),
    (inr ((0 : Fin 3), false), inl ((2 : Fin 3), false)),
    (inr ((2 : Fin 3), false), inr ((0 : Fin 3), true))]

/-- The regions of `slideTAlt`. -/
def slideTAltRegions : PointLabelling (seams₀₁ slideTAltMate isoT₀ isoT₁) (dartJoin sameArc₀₁)
    (Fin 5) :=
  regionTable ![0, 1, 2, 0, 3, 0, 0, 3, 0, 2, 1, 0, 3, 0, 0, 4, 0, 2, 2, 0, 4, 0, 0, 3]
    ![0, 0, 0, 4, 0, 2, 1, 1, 4, 1, 1, 1, 4, 1, 3, 0, 1, 4, 4, 1, 1, 3, 3, 4]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The boundary curves of `slideTAlt`. -/
def slideTAltCurves : PointLabelling (seams₀₁ slideTAltMate isoT₀ isoT₁) (fun _ _ => False) (Fin 8)
    :=
  curveTable ![0, 1, 2, 3, 4, 0, 0, 4, 3, 2, 1, 0, 5, 0, 3, 6, 3, 7, 7, 3, 6, 3, 0, 5]
    ![0, 0, 0, 0, 0, 2, 1, 1, 1, 1, 1, 1, 0, 1, 3, 0, 1, 0, 1, 1, 1, 3, 3, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **A surface on the strands with the Euler characteristic of a product is `slideT`.** -/
theorem slideT_unique {mate : HoleMark L₀ L₁ → HoleMark L₀ L₁}
    (hm : IsSeamPairing (stateMate (seams₀₁ mate isoT₀ isoT₁)))
    (hlab : ∀ m, slideTStrand (holeMarkNo m) ≠ 3 →
      slideTStrand (holeMarkNo (mate m)) = slideTStrand (holeMarkNo m))
    (hχ : (stateSurface hm (dartJoin sameArc₀₁)).eulerChar = 0) :
    stateSurface hm (dartJoin sameArc₀₁) = slideT := by
  have hB : IsSeamPairing (stateMate (seams₀₁ slideTAltMate isoT₀ isoT₁)) :=
    isSeamPairing_of_startsAt (by decide +kernel)
  rcases seams₀₁_cases hm isSeamPairing_slideT hB slideTStrand
    (inl (⟨crossingNo₀ 0, by decide +kernel⟩, true)) hlab (by decide +kernel) (by decide +kernel)
      with he | he
  · exact stateSurface_congr he hm isSeamPairing_slideT _
  · rw [stateSurface_congr he hm hB, eulerChar_stateSurface_eq hB slideTAltRegions slideTAltCurves
      ![0, 1, 2, 0, 3, 3, 4, 2] (by decide +kernel)] at hχ
    exact absurd hχ (by decide +kernel)

/-- The strands at the marks between the two states of `slideS`. -/
def slideSStrand : Fin 12 → Fin 4 := ![0, 2, 2, 0, 3, 3, 1, 0, 0, 1, 3, 3]

/-- The other seams on the strands of `slideS`. -/
def slideSAltMate : HoleMark L₀ L₁ → HoleMark L₀ L₁ :=
  pairing [(inl ((0 : Fin 3), true), inl ((1 : Fin 3), false)),
    (inl ((1 : Fin 3), true), inr ((0 : Fin 3), true)),
    (inr ((0 : Fin 3), false), inr ((1 : Fin 3), true)),
    (inr ((1 : Fin 3), false), inl ((0 : Fin 3), false))]

/-- The regions of `slideSAlt`. -/
def slideSAltRegions : PointLabelling (seams₀₁ slideSAltMate straight₀ straight₁)
    (dartJoin sameArc₀₁) (Fin 3) :=
  regionTable ![0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1, 1, 1]
    ![0, 0, 4, 4, 4, 1, 1, 3, 2, 4, 1, 2, 3, 3, 0, 3, 1, 1, 3, 3, 2, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The boundary curves of `slideSAlt`. -/
def slideSAltCurves : PointLabelling (seams₀₁ slideSAltMate straight₀ straight₁) (fun _ _ => False)
    (Fin 4) :=
  curveTable ![0, 1, 2, 2, 2, 1, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 3, 1, 1, 2, 2, 2, 1, 1]
    ![0, 0, 0, 1, 1, 1, 1, 3, 2, 1, 1, 2, 3, 3, 0, 1, 1, 1, 3, 3, 2, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **A surface on the strands with the Euler characteristic of a product is `slideS`.** -/
theorem slideS_unique {mate : HoleMark L₀ L₁ → HoleMark L₀ L₁}
    (hm : IsSeamPairing (stateMate (seams₀₁ mate straight₀ straight₁)))
    (hlab : ∀ m, slideSStrand (holeMarkNo m) ≠ 3 →
      slideSStrand (holeMarkNo (mate m)) = slideSStrand (holeMarkNo m))
    (hχ : (stateSurface hm (dartJoin sameArc₀₁)).eulerChar = 0) :
    stateSurface hm (dartJoin sameArc₀₁) = slideS := by
  have hB : IsSeamPairing (stateMate (seams₀₁ slideSAltMate straight₀ straight₁)) :=
    isSeamPairing_of_startsAt (by decide +kernel)
  rcases seams₀₁_cases hm isSeamPairing_slideS hB slideSStrand
    (inl (⟨crossingNo₀ 0, by decide +kernel⟩, false)) hlab (by decide +kernel) (by decide +kernel)
      with he | he
  · exact stateSurface_congr he hm isSeamPairing_slideS _
  · rw [stateSurface_congr he hm hB, eulerChar_stateSurface_eq hB slideSAltRegions slideSAltCurves
      ![0, 1, 1, 2] (by decide +kernel)] at hχ
    exact absurd hχ (by decide +kernel)

/-- The strands at the marks between the two states of `slideCircle`. -/
def slideCircleStrand : Fin 12 → Fin 4 := ![0, 1, 1, 0, 3, 3, 3, 3, 3, 3, 3, 3]

/-- **A surface on the strands is `slideCircle`.** -/
theorem slideCircle_unique {mate : HoleMark L₀ L₁ → HoleMark L₀ L₁}
    (hm : IsSeamPairing (stateMate (seams₀₁ mate straight₀ circ₁)))
    (hlab : ∀ m, slideCircleStrand (holeMarkNo m) ≠ 3 →
      slideCircleStrand (holeMarkNo (mate m)) = slideCircleStrand (holeMarkNo m)) :
    stateSurface hm (dartJoin sameArc₀₁) = slideCircle :=
  stateSurface_congr ((seams₀₁_cases hm isSeamPairing_slideCircle isSeamPairing_slideCircle
    slideCircleStrand
    (inl (⟨crossingNo₀ 0, by decide +kernel⟩, false)) hlab (by decide +kernel)
      (by decide +kernel)).elim id id) hm _ _


end ClarkMorrisonWalker.CyclicClosure

end
