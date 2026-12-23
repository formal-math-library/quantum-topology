/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.BookWindowTables
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.FlipStep
import Canon.Lemmas.StateSum.WindowSteps
import Canon.Lemmas.StateSum.WindowStepsBack

/-!
# The flips of a crossing on the colours of its window

The ten triangles of a window keep the sides and the states of its tree through the nine flips.
When the labels resolve the products of two labels by those of the product of their degrees, every
flip, and every flip undone, expands the tree before it in those after it by its weights.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.windowSides`, `windowColours`: the colours after some
  flips.
* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.windowEdges`: the edges of the nine tetrahedra.
* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.CornerComplete`: the completeness of the labels.

## Main results

* `windowSides_nine`: the last colours are those of the window after the crossing.
* `windowTree_eq_sum`, `windowTree_eq_sum_back`: the flips.
-/

open Function CategoryTheory MonoidalCategory StateSum TensorNetwork

universe u u₁ v₁ w'

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Stages

variable {I I₀ : Type*}

/-- The sides of the triangles of a window after some flips of a crossing, at their places in
the table of the crossing and in the order of their vectors. -/
def windowSides (L : WindowLabels I) (ℓ : Fin 9 → I) : Fin 10 → Fin 10 → Fin 3 → I :=
  ![windowStartSides L ℓ,
    ![![ℓ 0, L.pb, ℓ 1], ![L.pt, ℓ 2, ℓ 0], ![L.ad, L.bb, ℓ 1], ![ℓ 4, ℓ 2, L.au],
      ![ℓ 6, ℓ 5, L.bb], ![ℓ 4, ℓ 8, ℓ 3], ![ℓ 6, L.cd, ℓ 3],
      ![L.et, ℓ 8, L.cu], ![ℓ 7, ℓ 5, L.bq], ![L.et, L.qt, ℓ 7]],
    ![![ℓ 0, L.pb, ℓ 1], ![L.pt, ℓ 2, ℓ 0], ![L.ad, L.bb, ℓ 1], ![ℓ 3, L.au, ℓ 4],
      ![ℓ 6, ℓ 5, L.bb], ![ℓ 8, ℓ 2, ℓ 4], ![ℓ 6, L.cd, ℓ 3],
      ![L.et, ℓ 8, L.cu], ![ℓ 7, ℓ 5, L.bq], ![L.et, L.qt, ℓ 7]],
    ![![ℓ 0, L.pb, ℓ 1], ![L.pt, ℓ 8, ℓ 2], ![L.ad, L.bb, ℓ 1], ![ℓ 3, L.au, ℓ 4],
      ![ℓ 6, ℓ 5, L.bb], ![ℓ 2, ℓ 0, ℓ 4], ![ℓ 6, L.cd, ℓ 3],
      ![L.et, ℓ 8, L.cu], ![ℓ 7, ℓ 5, L.bq], ![L.et, L.qt, ℓ 7]],
    ![![ℓ 0, L.pb, ℓ 1], ![L.pt, ℓ 8, ℓ 2], ![L.ad, L.bb, ℓ 1], ![ℓ 3, L.au, ℓ 4],
      ![ℓ 6, ℓ 7, ℓ 5], ![ℓ 2, ℓ 0, ℓ 4], ![ℓ 6, L.cd, ℓ 3],
      ![L.et, ℓ 8, L.cu], ![ℓ 5, L.bb, L.bq], ![L.et, L.qt, ℓ 7]],
    ![![ℓ 0, L.pb, ℓ 1], ![L.pt, ℓ 8, ℓ 2], ![L.ad, L.bb, ℓ 1], ![L.cd, ℓ 3, ℓ 4],
      ![ℓ 6, ℓ 7, ℓ 5], ![ℓ 2, ℓ 0, ℓ 4], ![ℓ 6, ℓ 3, L.au],
      ![L.et, ℓ 8, L.cu], ![ℓ 5, L.bb, L.bq], ![L.et, L.qt, ℓ 7]],
    ![![ℓ 0, L.pb, ℓ 1], ![L.pt, ℓ 8, ℓ 2], ![L.ad, L.bb, ℓ 1], ![L.cd, ℓ 3, ℓ 4],
      ![L.et, ℓ 7, ℓ 6], ![ℓ 2, ℓ 0, ℓ 4], ![ℓ 6, ℓ 3, L.au],
      ![L.et, ℓ 8, L.cu], ![ℓ 5, L.bb, L.bq], ![ℓ 7, L.qt, ℓ 5]],
    ![![ℓ 0, L.pb, ℓ 1], ![L.pt, ℓ 8, ℓ 2], ![L.ad, L.bb, ℓ 1], ![L.cd, ℓ 3, ℓ 4],
      ![L.et, ℓ 6, ℓ 3], ![ℓ 2, ℓ 0, ℓ 4], ![ℓ 7, ℓ 6, L.au],
      ![L.et, ℓ 8, L.cu], ![ℓ 5, L.bb, L.bq], ![ℓ 7, L.qt, ℓ 5]],
    ![![ℓ 4, ℓ 0, ℓ 1], ![L.pt, ℓ 8, ℓ 2], ![L.ad, L.bb, ℓ 1], ![L.cd, ℓ 3, ℓ 4],
      ![L.et, ℓ 6, ℓ 3], ![ℓ 2, L.pb, ℓ 0], ![ℓ 7, ℓ 6, L.au],
      ![L.et, ℓ 8, L.cu], ![ℓ 5, L.bb, L.bq], ![ℓ 7, L.qt, ℓ 5]],
    ![![L.cd, ℓ 4, ℓ 0], ![L.pt, ℓ 8, ℓ 2], ![L.ad, L.bb, ℓ 1], ![ℓ 3, ℓ 4, ℓ 1],
      ![L.et, ℓ 6, ℓ 3], ![ℓ 2, L.pb, ℓ 0], ![ℓ 7, ℓ 6, L.au],
      ![L.et, ℓ 8, L.cu], ![ℓ 5, L.bb, L.bq], ![ℓ 7, L.qt, ℓ 5]]]

/-- The colours of a window after some flips. -/
def windowColours (L : WindowLabels I) (ℓ : Fin 9 → I) (r : Fin 10 → I₀) (m i : Fin 10) :
    (Fin 3 → I) × I₀ :=
  (windowSides L ℓ m i, r i)

/-- The label that changes at a flip. -/
def windowDiag : Fin 9 → Fin 9 :=
  ![6, 4, 2, 5, 3, 7, 6, 0, 4]

/-- The edges of the tetrahedra of the flips, the old and the new diagonal with one label. -/
def windowEdges (L : WindowLabels I) (ℓ : Fin 9 → I) : Fin 9 → Fin 4 → Fin 4 → I :=
  ![pairsFour (ℓ 6) L.bb (ℓ 3) (ℓ 6) L.cd (ℓ 5),
    pairsFour (ℓ 4) L.au (ℓ 3) (ℓ 4) (ℓ 8) (ℓ 2),
    pairsFour (ℓ 4) (ℓ 0) (ℓ 2) L.pt (ℓ 8) (ℓ 2),
    pairsFour L.bq L.bb (ℓ 5) (ℓ 6) (ℓ 7) (ℓ 5),
    pairsFour (ℓ 4) L.au (ℓ 3) (ℓ 6) L.cd (ℓ 3),
    pairsFour (ℓ 5) (ℓ 7) (ℓ 6) L.et (ℓ 7) L.qt,
    pairsFour L.au (ℓ 3) (ℓ 6) L.et (ℓ 7) (ℓ 6),
    pairsFour (ℓ 1) (ℓ 0) (ℓ 4) (ℓ 2) (ℓ 0) L.pb,
    pairsFour (ℓ 1) (ℓ 0) (ℓ 4) L.cd (ℓ 3) (ℓ 4)]

/-- After the nine flips the sides are those of a window after a crossing, in the new places. -/
theorem windowSides_nine (L : WindowLabels I) (ℓ : Fin 9 → I) (i : Fin 10) :
    windowSides L ℓ 9 (turnPlace true i) = windowEndSides L ℓ i := by
  fin_cases i <;> rfl

/-- The sides before a flip are edges of its tetrahedron. -/
theorem windowSides_lower (L : WindowLabels I) (ℓ : Fin 9 → I) (k : Fin 9) (b : Bool) :
    windowSides L ℓ k.castSucc ((lowFlip k).pair b) =
      faceSides (windowEdges L ℓ k) (lowerFace (lowFlip k).order b) := by
  funext m
  fin_cases k <;> cases b <;> fin_cases m <;> rfl

/-- The sides after a flip are edges of its tetrahedron. -/
theorem windowSides_upper (L : WindowLabels I) (ℓ : Fin 9 → I) (k : Fin 9) (b : Bool) :
    windowSides L ℓ k.succ ((lowFlip k).pair b) =
      faceSides (windowEdges L ℓ k) (upperFace (lowFlip k).order b) := by
  funext m
  fin_cases k <;> cases b <;> fin_cases m <;> rfl

/-- The label of a new diagonal is the changed one. -/
theorem faceSides_newLabels_windowEdges (L : WindowLabels I) (ℓ : Fin 9 → I) (k : Fin 9) (j : I)
    (b : Bool) :
    faceSides ((lowFlip k).newLabels (windowEdges L ℓ k) j) (upperFace (lowFlip k).order b) =
        windowSides L (update ℓ (windowDiag k) j) k.succ ((lowFlip k).pair b) ∧
      faceSides ((lowFlip k).back.newLabels (windowEdges L ℓ k) j)
          (upperFace (lowFlip k).back.order b) =
        windowSides L (update ℓ (windowDiag k) j) k.castSucc ((lowFlip k).pair b) := by
  constructor <;> funext m <;> fin_cases k <;> cases b <;> fin_cases m <;> rfl

/-- The other triangles do not see the changed label of a flip. -/
theorem windowSides_keep (L : WindowLabels I) (ℓ : Fin 9 → I) (k : Fin 9) (j : I) {i : Fin 10}
    (hi : ∀ b, (lowFlip k).pair b ≠ i) :
    windowSides L (update ℓ (windowDiag k) j) k.succ i = windowSides L ℓ k.castSucc i := by
  fin_cases k <;> fin_cases i <;> simp [lowFlip] at hi <;>
    simp [windowSides, windowDiag, windowStartSides]

/-- The other triangles do not see the changed label of a flip undone. -/
theorem windowSides_keep_back (L : WindowLabels I) (ℓ : Fin 9 → I) (k : Fin 9) (j : I)
    {i : Fin 10} (hi : ∀ b, (lowFlip k).pair b ≠ i) :
    windowSides L (update ℓ (windowDiag k) j) k.castSucc i = windowSides L ℓ k.succ i := by
  fin_cases k <;> fin_cases i <;> simp [lowFlip] at hi <;>
    simp [windowSides, windowDiag, windowStartSides]

/-- The colours after a flip are those before it with the two new triangles put in. -/
theorem windowColours_update (L : WindowLabels I) (ℓ : Fin 9 → I) (r : Fin 10 → I₀) (k : Fin 9)
    (j : I) (i l : I₀) :
    let f := lowFlip k
    let ℓ' := update ℓ (windowDiag k) j
    let r' := update (update r (f.pair false) i) (f.pair true) l
    windowColours L ℓ' r' k.succ =
        update (update (windowColours L ℓ r k.castSucc) (f.pair false)
          (faceSides (f.newLabels (windowEdges L ℓ k) j) (upperFace f.order false), i))
          (f.pair true)
          (faceSides (f.newLabels (windowEdges L ℓ k) j) (upperFace f.order true), l) ∧
      windowColours L ℓ' r' k.castSucc =
        update (update (windowColours L ℓ r k.succ) (f.pair false)
          (faceSides (f.back.newLabels (windowEdges L ℓ k) j) (upperFace f.back.order false), i))
          (f.pair true)
          (faceSides (f.back.newLabels (windowEdges L ℓ k) j) (upperFace f.back.order true),
            l) := by
  intro f ℓ' r'
  have hp : f.pair false ≠ f.pair true := by fin_cases k <;> decide
  have hn := fun b => faceSides_newLabels_windowEdges L ℓ k j b
  constructor <;> funext x <;> by_cases hx : ∃ b, f.pair b = x
  · obtain ⟨b, rfl⟩ := hx
    cases b <;> simp [windowColours, r', hp, (hn _).1, f, ℓ']
  · rw [not_exists] at hx
    simp only [windowColours, r', update_of_ne (Ne.symm (hx true)),
      update_of_ne (Ne.symm (hx false))]
    exact congrArg (·, r x) (windowSides_keep L ℓ k j hx)
  · obtain ⟨b, rfl⟩ := hx
    cases b <;> simp [windowColours, r', hp, (hn _).2, f, ℓ']
  · rw [not_exists] at hx
    simp only [windowColours, r', update_of_ne (Ne.symm (hx true)),
      update_of_ne (Ne.symm (hx false))]
    exact congrArg (·, r x) (windowSides_keep_back L ℓ k j hx)

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} (S S' : I → C)
  (D : ∀ j, TraceDual tr (S j) (S' j)) [Fintype I₀]
  (B : ∀ a b c : I, I₀ → (S b ⟶ S a ⊗ S c)) (B' : ∀ a b c : I, I₀ → (S a ⊗ S c ⟶ S b))

/-- The trees of a window after some flips. -/
def windowTree (L : WindowLabels I) (ℓ : Fin 9 → I) (r : Fin 10 → I₀) :
    Fin 10 → (S L.pt ⟶ L.sides S S') :=
  ![windowTree0 S S' D B B' L ℓ r, windowTree1 S S' D B B' L ℓ r, windowTree2 S S' D B B' L ℓ r,
    windowTree3 S S' D B B' L ℓ r, windowTree4 S S' D B B' L ℓ r, windowTree5 S S' D B B' L ℓ r,
    windowTree6 S S' D B B' L ℓ r, windowTree7 S S' D B B' L ℓ r, windowTree8 S S' D B B' L ℓ r,
    windowTree9 S S' D B B' L ℓ r]

/-- **The labels resolve products**: with two sides of a triangle fixed, the labels of the third
in the set of the degree that the two determine resolve the product, in the five orders of the
corners in the trees of a window. -/
structure CornerComplete {G : Type w'} [Group G] (col : G → Finset I) : Prop where
  /-- The order `012`. -/
  c012 : ∀ g h a c, a ∈ col g → c ∈ col h →
    ∑ j ∈ col (g * h), tr (S j) (𝟙 (S j)) • ∑ i,
      covec012 S S' D B B' a j c i ≫ vec012 S S' D B B' a j c i = 𝟙 (S a ⊗ S c)
  /-- The order `021`. -/
  c021 : ∀ g h a b, a ∈ col g → b ∈ col h →
    ∑ j ∈ col (g⁻¹ * h), tr (S j) (𝟙 (S j)) • ∑ i,
      covec021 S S' D B B' a b j i ≫ vec021 S S' D B B' a b j i = 𝟙 (S' a ⊗ S b)
  /-- The order `120`. -/
  c120 : ∀ g h a b, a ∈ col g → b ∈ col h →
    ∑ j ∈ col (g⁻¹ * h), tr (S j) (𝟙 (S j)) • ∑ i,
      covec120 S S' D B B' a b j i ≫ vec120 S S' D B B' a b j i = 𝟙 (S' b ⊗ S a)
  /-- The order `102`. -/
  c102 : ∀ g h b c, b ∈ col g → c ∈ col h →
    ∑ j ∈ col (g * h⁻¹), tr (S j) (𝟙 (S j)) • ∑ i,
      covec102 S S' D B B' j b c i ≫ vec102 S S' D B B' j b c i = 𝟙 (S b ⊗ S' c)
  /-- The order `201`. -/
  c201 : ∀ g h b c, b ∈ col g → c ∈ col h →
    ∑ j ∈ col (g * h⁻¹), tr (S j) (𝟙 (S j)) • ∑ i,
      covec201 S S' D B B' j b c i ≫ vec201 S S' D B B' j b c i = 𝟙 (S c ⊗ S' b)

variable [MonoidalPreadditive C] [MonoidalLinear k C]
  (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
  (hB : ∀ a b c : I, IsDualPair (tracePairing tr (S b) (S a ⊗ S c)) (B a b c) (B' a b c))
  (hsep : ∀ {X Y : C} (y y' : Y ⟶ X),
    (∀ g : X ⟶ Y, tr X (g ≫ y) = tr X (g ≫ y')) → y = y')
  {G : Type w'} [Group G] {col : G → Finset I}
  (hc : CornerComplete (tr := tr) S S' D B B' col) (T : Fin 4 → Fin 4 → G)
  (hT : ∀ a b c, T a c = T a b * T b c)

include hcyc hB hsep hc hT

/-- **A flip of a crossing**: the tree before it in those after it, by its weights. -/
theorem windowTree_eq_sum (L : WindowLabels I) (ℓ : Fin 9 → I) (r : Fin 10 → I₀) (q : Fin 9)
    (A : Finset I)
    (hA : ∀ a b, a < b → s(a, b) = s((lowFlip q).order 0, (lowFlip q).order 2) →
      A = col (T b a))
    (he : ∀ a b, a < b → s(a, b) ≠ s((lowFlip q).order 0, (lowFlip q).order 2) →
      windowEdges L ℓ q a b ∈ col (T b a)) :
    windowTree S S' D B B' L ℓ r q.castSucc = ∑ j ∈ A, tr (S j) (𝟙 (S j)) • ∑ i, ∑ l,
      let r' := update (update r ((lowFlip q).pair false) i) ((lowFlip q).pair true) l
      (lowFlip q).edgeWeight (categoryLabelModel tr S B B' hB).gp
          (categoryLabelModel tr S B B' hB).gn
          ((lowFlip q).newLabels (windowEdges L ℓ q) j) ((lowFlip q).colours r r') •
        windowTree S S' D B B' L (update ℓ (windowDiag q) j) r' q.succ := by
  fin_cases q
  · refine (windowTree0_eq_sum S S' D B B' hcyc hB hsep L ℓ r A ?_).trans ?_
    · rw [hA 2 3 (by decide) (by decide),
        show T 3 2 = T 3 0 * (T 2 0)⁻¹ by rw [hT 3 2 0, mul_inv_cancel_right]]
      exact hc.c102 _ _ _ _ (he 0 3 (by decide) (by decide)) (he 0 2 (by decide) (by decide))
    · exact Finset.sum_congr rfl fun _ _ => congrArg _ (Finset.sum_comm.trans
        (Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by
          rw [update_comm (show (4 : Fin 10) ≠ 6 by decide)]; rfl))
  · refine (windowTree1_eq_sum S S' D B B' hcyc hB hsep L ℓ r A ?_).trans ?_
    · rw [hA 0 1 (by decide) (by decide),
        show T 1 0 = (T 2 1)⁻¹ * T 2 0 by rw [hT 2 1 0, inv_mul_cancel_left]]
      exact hc.c021 _ _ _ _ (he 1 2 (by decide) (by decide)) (he 0 2 (by decide) (by decide))
    · rfl
  · refine (windowTree2_eq_sum S S' D B B' hcyc hB hsep L ℓ r A ?_).trans ?_
    · rw [hA 1 2 (by decide) (by decide),
        show T 2 1 = T 2 0 * (T 1 0)⁻¹ by rw [hT 2 1 0, mul_inv_cancel_right]]
      exact hc.c201 _ _ _ _ (he 0 2 (by decide) (by decide)) (he 0 1 (by decide) (by decide))
    · exact Finset.sum_congr rfl fun _ _ => congrArg _ (Finset.sum_comm.trans
        (Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by
          rw [update_comm (show (5 : Fin 10) ≠ 1 by decide)]; rfl))
  · refine (windowTree3_eq_sum S S' D B B' hcyc hB hsep L ℓ r A ?_).trans ?_
    · rw [hA 1 2 (by decide) (by decide),
        show T 2 1 = T 2 0 * (T 1 0)⁻¹ by rw [hT 2 1 0, mul_inv_cancel_right]]
      exact hc.c201 _ _ _ _ (he 0 2 (by decide) (by decide)) (he 0 1 (by decide) (by decide))
    · rfl
  · refine (windowTree4_eq_sum S S' D B B' hcyc hB hsep L ℓ r A ?_).trans ?_
    · rw [hA 0 3 (by decide) (by decide), hT 3 2 0]
      exact hc.c012 _ _ _ _ (he 2 3 (by decide) (by decide)) (he 0 2 (by decide) (by decide))
    · rfl
  · refine (windowTree5_eq_sum S S' D B B' hcyc hB hsep L ℓ r A ?_).trans ?_
    · rw [hA 1 3 (by decide) (by decide),
        show T 3 1 = T 3 0 * (T 1 0)⁻¹ by rw [hT 3 1 0, mul_inv_cancel_right]]
      exact hc.c102 _ _ _ _ (he 0 3 (by decide) (by decide)) (he 0 1 (by decide) (by decide))
    · exact Finset.sum_congr rfl fun _ _ => congrArg _ (Finset.sum_comm.trans
        (Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by
          rw [update_comm (show (9 : Fin 10) ≠ 4 by decide)]; rfl))
  · refine (windowTree6_eq_sum S S' D B B' hcyc hB hsep L ℓ r A ?_).trans ?_
    · rw [hA 0 3 (by decide) (by decide), hT 3 1 0]
      exact hc.c012 _ _ _ _ (he 1 3 (by decide) (by decide)) (he 0 1 (by decide) (by decide))
    · rfl
  · refine (windowTree7_eq_sum S S' D B B' hcyc hB hsep L ℓ r A ?_).trans ?_
    · rw [hA 0 2 (by decide) (by decide), hT 2 1 0]
      exact hc.c012 _ _ _ _ (he 1 2 (by decide) (by decide)) (he 0 1 (by decide) (by decide))
    · rfl
  · refine (windowTree8_eq_sum S S' D B B' hcyc hB hsep L ℓ r A ?_).trans ?_
    · rw [hA 0 3 (by decide) (by decide), hT 3 1 0]
      exact hc.c012 _ _ _ _ (he 1 3 (by decide) (by decide)) (he 0 1 (by decide) (by decide))
    · exact Finset.sum_congr rfl fun _ _ => congrArg _ (Finset.sum_comm.trans
        (Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by
          rw [update_comm (show (3 : Fin 10) ≠ 0 by decide)]; rfl))

/-- **A flip of a crossing undone**: the tree after it in those before it, by its weights. -/
theorem windowTree_eq_sum_back (L : WindowLabels I) (ℓ : Fin 9 → I) (r : Fin 10 → I₀)
    (q : Fin 9) (A : Finset I)
    (hA : ∀ a b, a < b → s(a, b) = s((lowFlip q).back.order 0, (lowFlip q).back.order 2) →
      A = col (T b a))
    (he : ∀ a b, a < b → s(a, b) ≠ s((lowFlip q).back.order 0, (lowFlip q).back.order 2) →
      windowEdges L ℓ q a b ∈ col (T b a)) :
    windowTree S S' D B B' L ℓ r q.succ = ∑ j ∈ A, tr (S j) (𝟙 (S j)) • ∑ i, ∑ l,
      let r' := update (update r ((lowFlip q).pair false) i) ((lowFlip q).pair true) l
      (lowFlip q).back.edgeWeight (categoryLabelModel tr S B B' hB).gp
          (categoryLabelModel tr S B B' hB).gn
          ((lowFlip q).back.newLabels (windowEdges L ℓ q) j) ((lowFlip q).back.colours r r') •
        windowTree S S' D B B' L (update ℓ (windowDiag q) j) r' q.castSucc := by
  fin_cases q
  · refine (windowTree1_eq_sum_back S S' D B B' hcyc hB hsep L ℓ r A ?_).trans ?_
    · rw [hA 0 1 (by decide) (by decide),
        show T 1 0 = (T 3 1)⁻¹ * T 3 0 by rw [hT 3 1 0, inv_mul_cancel_left]]
      exact hc.c021 _ _ _ _ (he 1 3 (by decide) (by decide)) (he 0 3 (by decide) (by decide))
    · rfl
  · refine (windowTree2_eq_sum_back S S' D B B' hcyc hB hsep L ℓ r A ?_).trans ?_
    · rw [hA 2 3 (by decide) (by decide),
        show T 3 2 = T 3 1 * (T 2 1)⁻¹ by rw [hT 3 2 1, mul_inv_cancel_right]]
      exact hc.c102 _ _ _ _ (he 1 3 (by decide) (by decide)) (he 1 2 (by decide) (by decide))
    · exact Finset.sum_congr rfl fun _ _ => congrArg _ (Finset.sum_comm.trans
        (Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by
          rw [update_comm (show (5 : Fin 10) ≠ 3 by decide)]; rfl))
  · refine (windowTree3_eq_sum_back S S' D B B' hcyc hB hsep L ℓ r A ?_).trans ?_
    · rw [hA 0 3 (by decide) (by decide), hT 3 1 0]
      exact hc.c012 _ _ _ _ (he 1 3 (by decide) (by decide)) (he 0 1 (by decide) (by decide))
    · exact Finset.sum_congr rfl fun _ _ => congrArg _ (Finset.sum_comm.trans
        (Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by
          rw [update_comm (show (5 : Fin 10) ≠ 1 by decide)]; rfl))
  · refine (windowTree4_eq_sum_back S S' D B B' hcyc hB hsep L ℓ r A ?_).trans ?_
    · rw [hA 0 3 (by decide) (by decide), hT 3 1 0]
      exact hc.c012 _ _ _ _ (he 1 3 (by decide) (by decide)) (he 0 1 (by decide) (by decide))
    · rfl
  · refine (windowTree5_eq_sum_back S S' D B B' hcyc hB hsep L ℓ r A ?_).trans ?_
    · rw [hA 1 2 (by decide) (by decide),
        show T 2 1 = (T 3 2)⁻¹ * T 3 1 by rw [hT 3 2 1, inv_mul_cancel_left]]
      exact hc.c120 _ _ _ _ (he 2 3 (by decide) (by decide)) (he 1 3 (by decide) (by decide))
    · rfl
  · refine (windowTree6_eq_sum_back S S' D B B' hcyc hB hsep L ℓ r A ?_).trans ?_
    · rw [hA 0 2 (by decide) (by decide),
        show T 2 0 = (T 3 2)⁻¹ * T 3 0 by rw [hT 3 2 0, inv_mul_cancel_left]]
      exact hc.c021 _ _ _ _ (he 2 3 (by decide) (by decide)) (he 0 3 (by decide) (by decide))
    · exact Finset.sum_congr rfl fun _ _ => congrArg _ (Finset.sum_comm.trans
        (Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by
          rw [update_comm (show (9 : Fin 10) ≠ 4 by decide)]; rfl))
  · refine (windowTree7_eq_sum_back S S' D B B' hcyc hB hsep L ℓ r A ?_).trans ?_
    · rw [hA 1 2 (by decide) (by decide),
        show T 2 1 = (T 3 2)⁻¹ * T 3 1 by rw [hT 3 2 1, inv_mul_cancel_left]]
      exact hc.c021 _ _ _ _ (he 2 3 (by decide) (by decide)) (he 1 3 (by decide) (by decide))
    · exact Finset.sum_congr rfl fun _ _ => congrArg _ (Finset.sum_comm.trans
        (Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by
          rw [update_comm (show (4 : Fin 10) ≠ 6 by decide)]; rfl))
  · refine (windowTree8_eq_sum_back S S' D B B' hcyc hB hsep L ℓ r A ?_).trans ?_
    · rw [hA 1 3 (by decide) (by decide),
        show T 3 1 = T 3 0 * (T 1 0)⁻¹ by rw [hT 3 1 0, mul_inv_cancel_right]]
      exact hc.c201 _ _ _ _ (he 0 3 (by decide) (by decide)) (he 0 1 (by decide) (by decide))
    · rfl
  · refine (windowTree9_eq_sum_back S S' D B B' hcyc hB hsep L ℓ r A ?_).trans ?_
    · rw [hA 1 2 (by decide) (by decide),
        show T 2 1 = (T 3 2)⁻¹ * T 3 1 by rw [hT 3 2 1, inv_mul_cancel_left]]
      exact hc.c021 _ _ _ _ (he 2 3 (by decide) (by decide)) (he 1 3 (by decide) (by decide))
    · exact Finset.sum_congr rfl fun _ _ => congrArg _ (Finset.sum_comm.trans
        (Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by
          rw [update_comm (show (3 : Fin 10) ≠ 0 by decide)]; rfl))

end DefectTQFT.SurgeryHQFT.OpenBook.Stages

end
