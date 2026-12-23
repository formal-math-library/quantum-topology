/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Coupons.Cells
import Canon.Lemmas.StateSum.CutChange

/-!
# Objects pushed through the slits of a segment

An object on the right of a row is pushed through its slits by the crossings of the induced
objects, which changes their degrees.  The block of a cut, pushed, is the block at a new bottom
behind the triangle at the right end.

## Main definitions

* `FieldTheoryResults.CouponWeights.pushCut`, `FieldTheoryResults.CouponWeights.pushCuts`: the pushes.

## Main results

* `FieldTheoryResults.CouponWeights.sum_changed`: sums over the cells with some of their labels given.
* `FieldTheoryResults.CouponWeights.cutIota_pushCut`: a block pushed past an object.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CenterInduction TensorCat Pivotal
  TensorCat.Grading.GCentre StateSum FieldTheoryResults.CouponRows

universe u u₁ v₁ w

noncomputable section

namespace FieldTheoryResults.CouponWeights

section Sums

variable {J I₀ : Type*}

variable [Fintype J] [Fintype I₀] [DecidableEq J] [DecidableEq I₀] {M : Type*} [AddCommMonoid M]

/-- A sum over the cells with given sides from the top to the ends and a given state between them,
the other sides in given sets. -/
theorem sum_changed (A₁ A₂ A₃ : Finset J) (p q : J) (s₁ : I₀) (f : Cell J I₀ → M) :
    (∑ x : Cell J I₀, if x.upLeft = p ∧ x.upRight = q ∧ x.state 1 = s₁ ∧ x.downLeft ∈ A₁ ∧
        x.cut ∈ A₂ ∧ x.side ∈ A₃ then f x else 0) =
      ∑ d ∈ A₁, ∑ c ∈ A₂, ∑ e ∈ A₃, ∑ s₀, ∑ s₂, ∑ s₃,
        f ⟨p, d, q, c, e, ![s₀, s₁, s₂, s₃]⟩ := by
  rw [← Finset.sum_filter]
  simp only [← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun y => ⟨p, y.1, q, y.2.1, y.2.2.1,
      ![y.2.2.2.1, s₁, y.2.2.2.2.1, y.2.2.2.2.2]⟩)
    (fun x => (x.downLeft, x.cut, x.side, x.state 0, x.state 2, x.state 3)) ?_ ?_ ?_ ?_
      fun _ _ => rfl
  · intro y hy
    simp_all
  · intro x hx
    simp_all
  · intro y _
    simp
  · intro x hx
    obtain ⟨xp, xd, xq, xc, xe, xs⟩ := x
    obtain ⟨rfl, rfl, rfl, -⟩ : xp = p ∧ xq = q ∧ xs 1 = s₁ ∧ _ := by simpa using hx
    simp only [Cell.mk.injEq, true_and]
    funext i
    fin_cases i <;> rfl

/-- A sum over the cells with given sides from the bottom to the ends and a given state between
them, the other sides in given sets. -/
theorem sum_changedTop (A₁ A₂ A₃ : Finset J) (p q : J) (s₂ : I₀) (f : Cell J I₀ → M) :
    (∑ x : Cell J I₀, if x.downLeft = p ∧ x.cut = q ∧ x.state 2 = s₂ ∧ x.upLeft ∈ A₁ ∧
        x.upRight ∈ A₂ ∧ x.side ∈ A₃ then f x else 0) =
      ∑ d ∈ A₁, ∑ c ∈ A₂, ∑ e ∈ A₃, ∑ s₀, ∑ s₁, ∑ s₃,
        f ⟨d, p, c, q, e, ![s₀, s₁, s₂, s₃]⟩ := by
  rw [← Finset.sum_filter]
  simp only [← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun y => ⟨y.1, p, y.2.1, q, y.2.2.1,
      ![y.2.2.2.1, y.2.2.2.2.1, s₂, y.2.2.2.2.2]⟩)
    (fun x => (x.upLeft, x.upRight, x.side, x.state 0, x.state 1, x.state 3)) ?_ ?_ ?_ ?_
      fun _ _ => rfl
  · intro y hy
    simp_all
  · intro x hx
    simp_all
  · intro y _
    simp
  · intro x hx
    obtain ⟨xp, xd, xq, xc, xe, xs⟩ := x
    obtain ⟨rfl, rfl, rfl, -⟩ : xd = p ∧ xc = q ∧ xs 2 = s₂ ∧ _ := by simpa using hx
    simp only [Cell.mk.injEq, true_and]
    funext i
    fin_cases i <;> rfl

omit [Fintype J] [DecidableEq J] in
/-- Nine sums in another order. -/
theorem sum_reorder {T₁ T₂ T₃ T₄ T₅ T₆ : Type*} [Fintype T₁] [Fintype T₂] [Fintype T₃] [Fintype T₄]
    [Fintype T₅] [Fintype T₆] (A₁ A₂ A₃ : Finset J)
    (F : J → T₁ → T₂ → J → T₃ → T₄ → J → T₅ → T₆ → M) :
    ∑ d ∈ A₁, ∑ a, ∑ b, ∑ c ∈ A₂, ∑ a', ∑ b', ∑ e ∈ A₃, ∑ a'', ∑ b'', F d a b c a' b' e a'' b'' =
      ∑ d ∈ A₁, ∑ c ∈ A₂, ∑ e ∈ A₃, ∑ b, ∑ b', ∑ b'', ∑ a'', ∑ a, ∑ a',
        F d a b c a' b' e a'' b'' := by
  simp only [← Finset.sum_product']
  exact Finset.sum_nbij'
    (fun y => (y.1, y.2.2.2.1, y.2.2.2.2.2.2.1, y.2.2.1, y.2.2.2.2.2.1, y.2.2.2.2.2.2.2.2,
      y.2.2.2.2.2.2.2.1, y.2.1, y.2.2.2.2.1))
    (fun z => (z.1, z.2.2.2.2.2.2.2.1, z.2.2.2.1, z.2.1, z.2.2.2.2.2.2.2.2, z.2.2.2.2.1,
      z.2.2.1, z.2.2.2.2.2.2.1, z.2.2.2.2.2.1))
    (fun y hy => by simp_all) (fun z hz => by simp_all) (fun _ _ => rfl) (fun _ _ => rfl)
    fun _ _ => rfl

omit [Fintype J] [Fintype I₀] [DecidableEq J] [DecidableEq I₀] in
/-- A condition on a sum is one on its terms. -/
theorem sum_of_ite {α : Type*} (P : Prop) [Decidable P] (u : Finset α) (f : α → M) :
    (if P then ∑ x ∈ u, f x else 0) = ∑ x ∈ u, if P then f x else 0 := by
  split_ifs <;> simp

omit [DecidableEq J] in
/-- The sums of a pull in another order, with the conditions on the labels brought inside. -/
theorem sum_reorder_pull {T₁ T₂ T₃ T₄ T₅ T₆ : Type*} [Fintype T₁] [Fintype T₂] [Fintype T₃]
    [Fintype T₄] [Fintype T₅] [Fintype T₆] (P₁ : J → Prop) [DecidablePred P₁] (P₂ P₃ : J → J → Prop)
    [∀ c, DecidablePred (P₂ c)] [∀ d, DecidablePred (P₃ d)]
    (F : J → T₁ → T₂ → J → T₃ → T₄ → J → T₅ → T₆ → M) :
    ∑ c ∈ Finset.univ.filter P₁, ∑ a, ∑ b, ∑ d ∈ Finset.univ.filter (P₂ c), ∑ a', ∑ b',
        ∑ j ∈ Finset.univ.filter (P₃ d), ∑ a'', ∑ b'', F c a b d a' b' j a'' b'' =
      ∑ j, ∑ b'', ∑ d, ∑ c, ∑ a'', ∑ a', ∑ b, ∑ b', ∑ a,
        if P₁ c ∧ P₂ c d ∧ P₃ d j then F c a b d a' b' j a'' b'' else 0 := by
  simp only [Finset.sum_filter, sum_of_ite, ite_and]
  simp only [← Finset.sum_product']
  exact Finset.sum_nbij'
    (fun y => (y.2.2.2.2.2.2.1, y.2.2.2.2.2.2.2.2, y.2.2.2.1, y.1, y.2.2.2.2.2.2.2.1,
      y.2.2.2.2.1, y.2.2.1, y.2.2.2.2.2.1, y.2.1))
    (fun z => (z.2.2.2.1, z.2.2.2.2.2.2.2.2, z.2.2.2.2.2.2.1, z.2.2.1, z.2.2.2.2.2.1,
      z.2.2.2.2.2.2.2.1, z.1, z.2.2.2.2.1, z.2.1))
    (fun y hy => by simp) (fun z hz => by simp) (fun _ _ => rfl) (fun _ _ => rfl)
    fun _ _ => rfl

end Sums

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} {J : Type*} (S S' : J → C)
  (D : ∀ j, TraceDual tr (S j) (S' j)) {I₀ : Type*}
  (B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c)) (B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b))

variable [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] {G : Type w}
  [Group G] [DecidableEq G] {γ : Grading G C} {n : G → ℕ} {R : ∀ g, Fin (n g) → C}
  (hR : ∀ g, γ.IsRepresentativeSimples k g (R g))
  [∀ g V, HasBiproduct (summand (R g) (duals (R g)) V)] {deg : J → G}
  (hS : ∀ j, γ.component (deg j) (S j))

variable (deg) in
/-- A slit with its degree moved by that of the label `z`. -/
abbrev shiftSlit (z : J) (t : G × J × J) : G × J × J :=
  (t.1 * deg z, t.2)

/-- An object of a label pushed through the induced object of a slit. -/
def pushCut (t : G × J × J) (z : J) :
    cutObj S S' R t ⊗ S z ⟶ S z ⊗ cutObj S S' R (shiftSlit deg z t) :=
  letI := (D z).exactPairing
  segHom (hR t.1) (hR (t.1 * deg z)) (S t.2.1 ⊗ S' t.2.2) (S z) (S' z) (hS z) rfl

/-- **An object of a label pushed through all slits of a segment.** -/
def pushCuts (z : J) : ∀ (ts : List (G × J × J)) (X : C),
    slotsObj S S' R ts X ⊗ S z ⟶ slotsObj S S' R (ts.map (shiftSlit deg z)) (X ⊗ S z)
  | [], X => 𝟙 (X ⊗ S z)
  | t :: ts, X =>
    (α_ _ _ _).hom ≫ slotsObj S S' R ts X ◁ pushCut S S' D hR hS t z ≫ (α_ _ _ _).inv ≫
      pushCuts z ts X ▷ cutObj S S' R (shiftSlit deg z t)

variable
  (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
  (hsep : ∀ {X Y : C} (y y' : Y ⟶ X),
    (∀ g : X ⟶ Y, tr X (g ≫ y) = tr X (g ≫ y')) → y = y')

include hcyc hsep

omit [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] in
/-- The triangle at the right end seen from there is the mate of the one seen from the new
vertex, bent at the side `z`. -/
theorem vec201_eq_rightMate (cut cut' z : J) (i : I₀) :
    vec201 S S' D B B' cut cut' z i =
      letI := (D z).exactPairing
      letI := (D cut).exactPairing
      letI := (D cut').exactPairing
      (λ_ (S' cut)).inv ≫ η_ (S z) (S' z) ▷ S' cut ≫ (α_ _ _ _).hom ≫
        S z ◁ rightMate (S cut') (S' cut') (S cut ⊗ S z) (S' z ⊗ S' cut)
          (vec012 S S' D B B' cut cut' z i) := by
  set O := labelledEdges S S' D (pairsThree cut cut' z) with hO
  set T := labelledState S S' D (pairsThree cut cut' z) B B' (fun _ _ _ => i) with hT'
  have hE : O.IsEquivariant T := EdgeObjects.isEquivariant_toOrder _ hcyc hsep _
  have h₁ := hE.rightMate_fst (x := 0) (y := 1) (z := 2) (by decide) (by decide) (by decide)
  have h₂ := congrArg Prod.fst (hE.last 2 0 1 (by decide) (by decide) (by decide))
  refine h₂.symm.trans ?_
  simp only [EdgeObjects.swapLast, TraceDual.unbendL, ← h₁]
  rfl

/-- **A block pushed past an object**: the block of a cut at the new bottom, behind the triangle at
the right end. -/
theorem cutIota_pushCut (t : G × J × J) (z cut cut' : J) (i : I₀)
    (hdeg : deg cut' = deg cut * deg z) :
    S' cut ◁ ((S t.2.1 ⊗ S' t.2.2) ◁ vec012 S S' D B B' cut cut' z i ≫ (α_ _ _ _).inv) ≫
        (α_ _ _ _).inv ≫ cutIota S S' D hR hS t cut ▷ S z ≫ pushCut S S' D hR hS t z =
      vec201 S S' D B B' cut cut' z i ▷ ((S t.2.1 ⊗ S' t.2.2) ⊗ S cut') ≫
        (α_ (S z) (S' cut') _).hom ≫ S z ◁ cutIota S S' D hR hS (shiftSlit deg z t) cut' := by
  by_cases e : deg cut = t.1
  · let _ := (D z).exactPairing
    let _ := (D cut).exactPairing
    let _ := (D cut').exactPairing
    have e' : deg cut' = t.1 * deg z := by rw [hdeg, e]
    simp only [cutIota, dif_pos e, dif_pos e', pushCut]
    rw [segIota_segHom, segComp, vec201_eq_rightMate S S' D B B' hcyc hsep]
    refine Eq.trans ?_
        (pushR_iotaOf (Z' := S' z) (W' := S' cut) (U' := S' cut') (duals (R (t.1 * deg z)))
      (S t.2.1 ⊗ S' t.2.2) (hR _).homOrthogonal (exists_eq_smul (hR _))
      ((hR _).nonempty_decomposition (mem_mul rfl (e ▸ hS cut) (hS z))).some
      ((hR _).nonempty_decomposition (e' ▸ hS cut')).some _)
    simp [monoidalComp, segIota]
  · have e' : deg cut' ≠ t.1 * deg z := by rwa [hdeg, Ne, mul_left_inj]
    simp [cutIota, dif_neg e, dif_neg e']

end FieldTheoryResults.CouponWeights

end
