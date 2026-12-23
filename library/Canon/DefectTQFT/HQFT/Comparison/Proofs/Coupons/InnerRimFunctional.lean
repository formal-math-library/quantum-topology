/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Assembly.InnerFactor
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.InnerSides
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.JoinedEnds
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.PresentationClasses
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Coupons.CutValue
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.KernelModel

/-!
# The factors of the coupons as a functional of the free faces

The factors of the coupons on the squeezed book read the colours of its free faces only.  So their
sum over the choices of summands is a functional of these colours.  At colours of the two ends that
agree off the segments, times the dimensions of the slits and of the sides inside the segments, it
is a constant times the sum of the products of the matrices of the coupons between the summands
with these labels.

## Main definitions

* `FurtherProofs.HQFTComparison.innerValue`: the factor of a coupon in colours of free faces.
* `FurtherProofs.HQFTComparison.innerRim`: the sum of the products of these factors.

## Main results

* `FurtherProofs.HQFTComparison.sum_prod_innerFactor_incl`: it is the sum of the factors.
* `FieldTheoryResults.CutBook.prod_innerSide`: a product over the inner sides, cell by cell.
* `FurtherProofs.HQFTComparison.innerRim_mul_dims`: it is a multiple of the matrices.
* `FurtherProofs.HQFTComparison.isCouponFunctional_innerRim`: it is the functional of the
  coupons.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CenterInduction TensorCat Pivotal
  TensorCat.Grading TensorCat.Grading.GCentre CategoryTheory.Semisimple

universe w w' v' v u u' u₁ v₁

noncomputable section

namespace DefectTQFT.SurgeryHQFT

open _root_.StateSum FieldTheoryResults.SurgeryHQFT

section Moved

variable {k : Type u'} [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {G : Type w} [Group G] {P : BraidedGCrossed k G C} {ι ι' : Type}
  (f : ι' → ι) (V : ι → C)

/-- A moved row of renamed strands. -/
theorem rowMoveIso_rename (g : G) : ∀ r : List (G × ι'),
    rowMoveIso P V g (r.map (Prod.map id f)) ≍ rowMoveIso P (fun a => V (f a)) g r
  | [] => HEq.rfl
  | s :: r => by
    have key : ∀ {A X Y Y' Z Z' : C} (a : A ≅ (P.action.F g).obj X)
        (i : Y ≅ (P.action.F g).obj Z) (i' : Y' ≅ (P.action.F g).obj Z'), Y = Y' → Z = Z' → i ≍ i' →
        (tensorIso a i ≪≫ Functor.Monoidal.μIso (P.action.F g) X Z) ≍
          (tensorIso a i' ≪≫ Functor.Monoidal.μIso (P.action.F g) X Z') := by
      rintro A X Y _ Z _ a i i' rfl rfl h
      cases h
      rfl
    refine key _ _ _ ?_ (rowObj_map P V f r) (rowMoveIso_rename g r)
    refine (congrArg (rowObj P V) ?_).trans (rowObj_map P V f (r.map (moveLabel g)))
    simp [Function.comp_def, moveLabel]

end Moved

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable {k : Type u'} [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsIdempotentComplete C] {G : Type w} [Group G] {γ : Grading G C}
  {n : G → ℕ} {R : ∀ g, Fin (n g) → C} (hR : ∀ g, γ.IsRepresentativeSimples k g (R g))
  [∀ g V, HasBiproduct (summand (R g) (duals (R g)) V)] (an : ∀ g, Anchor k γ g)
  (cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A) {J : Type*} {S T : J → C}
  {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} (D : ∀ j, TraceDual tr (S j) (T j)) {ι ι' : Type}
  (hi lo : ι → J) {w : ∀ g, Fin (n g) → k} (hw0 : ∀ g i, w g i ≠ 0) (f : ι' → ι)

/-- The slits of a moved row of renamed strands. -/
theorem dualRow_rename (g : G) (r : List (G × ι')) :
    dualRow hi lo ((r.map (Prod.map id f)).map (moveLabel g)) =
      dualRow (hi ∘ f) (lo ∘ f) (r.map (moveLabel g)) := by
  simp [Function.comp_def, moveLabel]

/-- The pairing of a moved row of renamed strands. -/
theorem rowPairing_rename (g : G) : ∀ r : List (G × ι'),
    rowPairing hR an cr D hi lo hw0 ((r.map (Prod.map id f)).map (moveLabel g)) ≍
      rowPairing hR an cr D (hi ∘ f) (lo ∘ f) hw0 (r.map (moveLabel g))
  | [] => HEq.rfl
  | s :: r => by
    have key : ∀ {A A' B B' B₁ B₂ : C} (P : ExactPairing A A') (Q₁ : ExactPairing B B₁)
        (Q₂ : ExactPairing B' B₂), B = B' → B₁ = B₂ → Q₁ ≍ Q₂ →
        (letI := P; letI := Q₁; (inferInstance : ExactPairing (A ⊗ B) (B₁ ⊗ A'))) ≍
          (letI := P; letI := Q₂; (inferInstance : ExactPairing (A ⊗ B') (B₂ ⊗ A'))) := by
      rintro A A' B _ B₁ _ P Q₁ Q₂ rfl rfl h
      cases h
      rfl
    refine key (strandPairing hR an cr D (hi ∘ f) (lo ∘ f) hw0 (moveLabel g s)) _ _ ?_ ?_
      (rowPairing_rename g r)
    · refine congrArg Sigma.fst ((congrArg
        (rowObj (Crossing.structure' an cr) (slitColour hR S T hi lo)) ?_).trans
        (rowObj_map (Crossing.structure' an cr) (slitColour hR S T hi lo) f (r.map (moveLabel g))))
      simp [Function.comp_def, moveLabel]
    · exact congrArg (slotsObj S T R · (𝟙_ C)) (dualRow_rename hi lo f g r)

end DefectTQFT.SurgeryHQFT

namespace FieldTheoryResults.SurgeryHQFT.SurgeryPresentation

open DefectTQFT DefectTQFT.SurgeryHQFT _root_.StateSum HQFT

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] [IsIdempotentComplete C] {γ : Grading G C} {n : G → ℕ}
  {R : ∀ g, Fin (n g) → C} (hR : ∀ g, γ.IsRepresentativeSimples k g (R g))
  [∀ g V, HasBiproduct (summand (R g) (duals (R g)) V)] (an : ∀ g, Anchor k γ g)
  (cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A) {φ : FundamentalGroup.Concat X x ≃* G}
  {P : Filling (Crossing.structure' an cr) φ} (Q : SurgeryPresentation P)
  {J : Type*} {S S' : J → C} {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k}
  (D : ∀ j, TraceDual tr (S j) (S' j)) (hi lo : P.graph.Arc ⊕ Fin Q.components → J)
  {w : ∀ g, Fin (n g) → k} (hw0 : ∀ g i, w g i ≠ 0)

omit [IsSpherical C] in
/-- **The action of a coupon on the slits sees the labels of the arcs only.** -/
theorem slitMate_slitHom_heq (c : Fin P.graph.coupons)
    (f : ∀ c, rowObj (Crossing.structure' an cr)
        (slitColour hR S S' (hi ∘ Sum.inl) (lo ∘ Sum.inl)) (P.colouring.inputs c) ⟶
      rowObj (Crossing.structure' an cr)
        (slitColour hR S S' (hi ∘ Sum.inl) (lo ∘ Sum.inl)) (P.colouring.outputs c)) :
    Q.slitMate hR an cr D hi lo hw0 (Q.slitHom hR an cr hi lo f) c ≍
      (letI := rowPairing hR an cr D (hi ∘ Sum.inl) (lo ∘ Sum.inl) hw0
          ((P.colouring.inputs c).map (moveLabel (Q.shift c)))
       letI := rowPairing hR an cr D (hi ∘ Sum.inl) (lo ∘ Sum.inl) hw0
          ((P.colouring.outputs c).map (moveLabel (Q.shift c)))
       rightMate
        (rowObj (Crossing.structure' an cr) (slitColour hR S S' (hi ∘ Sum.inl) (lo ∘ Sum.inl))
          ((P.colouring.inputs c).map (moveLabel (Q.shift c)))).1
        (slotsObj S S' R (dualRow (hi ∘ Sum.inl) (lo ∘ Sum.inl)
          ((P.colouring.inputs c).map (moveLabel (Q.shift c)))) (𝟙_ C))
        (rowObj (Crossing.structure' an cr) (slitColour hR S S' (hi ∘ Sum.inl) (lo ∘ Sum.inl))
          ((P.colouring.outputs c).map (moveLabel (Q.shift c)))).1
        (slotsObj S S' R (dualRow (hi ∘ Sum.inl) (lo ∘ Sum.inl)
          ((P.colouring.outputs c).map (moveLabel (Q.shift c)))) (𝟙_ C))
        ((rowMoveIso (Crossing.structure' an cr)
              (slitColour hR S S' (hi ∘ Sum.inl) (lo ∘ Sum.inl)) (Q.shift c)
              (P.colouring.inputs c)).hom ≫
          ((Crossing.structure' an cr).action.F (Q.shift c)).map (f c) ≫
          (rowMoveIso (Crossing.structure' an cr)
            (slitColour hR S S' (hi ∘ Sum.inl) (lo ∘ Sum.inl)) (Q.shift c)
            (P.colouring.outputs c)).inv).f) := by
  have mate : ∀ {A A' A₁ A₁' B B' B₁ B₁' : C} (PA : ExactPairing A A₁) (PA' : ExactPairing A' A₁')
      (PB : ExactPairing B B₁) (PB' : ExactPairing B' B₁') (m : A ⟶ B) (m' : A' ⟶ B'),
      A = A' → A₁ = A₁' → B = B' → B₁ = B₁' → PA ≍ PA' → PB ≍ PB' → m ≍ m' →
      (letI := PA; letI := PB; rightMate A A₁ B B₁ m) ≍
        (letI := PA'; letI := PB'; rightMate A' A₁' B' B₁' m') := by
    rintro A _ A₁ _ B _ B₁ _ PA PA' PB PB' m m' rfl rfl rfl rfl hA hB hm
    cases hA; cases hB; cases hm
    rfl
  have hom : ∀ {A A' B B' : γ.GCentre} (m : A ⟶ B) (m' : A' ⟶ B'),
      A = A' → B = B' → m ≍ m' → m.f ≍ m'.f := by
    rintro A _ B _ m m' rfl rfl h
    cases h
    rfl
  have moved : ∀ {A A' B B' M M' N N' : γ.GCentre}
      (i : A ≅ ((Crossing.structure' an cr).action.F (Q.shift c)).obj M)
      (i' : A' ≅ ((Crossing.structure' an cr).action.F (Q.shift c)).obj M')
      (o : B ≅ ((Crossing.structure' an cr).action.F (Q.shift c)).obj N)
      (o' : B' ≅ ((Crossing.structure' an cr).action.F (Q.shift c)).obj N')
      (g : M' ⟶ N') (eM : M = M') (eN : N' = N), A = A' → B = B' → i ≍ i' → o ≍ o' →
      (i.hom ≫ ((Crossing.structure' an cr).action.F (Q.shift c)).map
          (eqToHom eM ≫ g ≫ eqToHom eN) ≫ o.inv) ≍
        (i'.hom ≫ ((Crossing.structure' an cr).action.F (Q.shift c)).map g ≫ o'.inv) := by
    rintro A _ B _ M _ _ _ i i' o o' g rfl rfl rfl rfl hi' ho'
    cases hi'; cases ho'
    simp
  have row : ∀ r : List (G × P.graph.Arc),
      rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo)
          ((r.map (Prod.map id Sum.inl)).map (moveLabel (Q.shift c))) =
        rowObj (Crossing.structure' an cr) (slitColour hR S S' (hi ∘ Sum.inl) (lo ∘ Sum.inl))
          (r.map (moveLabel (Q.shift c))) := fun r => by
    refine (congrArg _ ?_).trans (rowObj_map _ _ Sum.inl _)
    simp [Function.comp_def, moveLabel]
  exact mate _ _ _ _ _ _ (congrArg Sigma.fst (row _))
    (congrArg (slotsObj S S' R · (𝟙_ C)) (dualRow_rename hi lo Sum.inl _ _))
    (congrArg Sigma.fst (row _))
    (congrArg (slotsObj S S' R · (𝟙_ C)) (dualRow_rename hi lo Sum.inl _ _))
    (rowPairing_rename hR an cr D hi lo hw0 Sum.inl _ _)
    (rowPairing_rename hR an cr D hi lo hw0 Sum.inl _ _)
    (hom _ _ (row _) (row _) (moved _ _ _ _ _ _ _ (row _) (row _)
      (rowMoveIso_rename Sum.inl (slitColour hR S S' hi lo) _ _)
      (rowMoveIso_rename Sum.inl (slitColour hR S S' hi lo) _ _)))

omit [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] [IsIdempotentComplete C] in
/-- The slot before the end of an arc carries that arc. -/
theorem topAt_symm_slot_next {S₀ : BraidedGCrossed k G C} {P₀ : Filling S₀ φ}
    (Q : SurgeryPresentation P₀) (a : P₀.graph.Arc) :
    (Q.topAt ((Braid.strandPerm Q.word).symm (Q.layout.slot (P₀.graph.perm a)))).2 = .inl a := by
  have h : ∀ i, i < Q.layout.turns a →
      (Q.topAt ((Braid.strandPerm Q.word ^ i) (Q.layout.slot a))).2 = .inl a := by
    intro i
    induction i with
    | zero => exact fun _ => Q.topAt_slot a
    | succ i ih =>
      intro hi
      refine Eq.trans ?_ (ih (Nat.lt_of_succ_lt hi))
      refine Q.eqvGen_strandStep_iff.1 (.symm _ _ (.rel _ _ ⟨?_, ?_⟩))
      · rw [pow_succ', Equiv.Perm.mul_apply]
      · rintro ⟨a', e⟩
        exact Q.layout.slot_between a i.succ_pos hi a' e.symm
  have ht := Q.layout.turns_pos a
  have e : (Braid.strandPerm Q.word).symm (Q.layout.slot (P₀.graph.perm a)) =
      (Braid.strandPerm Q.word ^ (Q.layout.turns a - 1)) (Q.layout.slot a) := by
    rw [Equiv.symm_apply_eq, ← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel ht]
    exact (Q.layout.slot_turns a).symm
  rw [e]
  exact h _ (by omega)

end FieldTheoryResults.SurgeryHQFT.SurgeryPresentation

namespace FieldTheoryResults.CouponRows

open DefectTQFT DefectTQFT.SurgeryHQFT _root_.StateSum FieldTheoryResults.SurgeryHQFT

variable {k : Type u'} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} {J : Type*} [Fintype J]
  [DecidableEq J] (S S' : J → C) (D : ∀ j, TraceDual tr (S j) (S' j)) {I₀ : Type*}
  (B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c)) (B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b))
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  {G : Type w} [Group G] [DecidableEq G] {γ : Grading G C} {n : G → ℕ} {R : ∀ g, Fin (n g) → C}
  (hR : ∀ g, γ.IsRepresentativeSimples k g (R g))
  [∀ g V, HasBiproduct (summand (R g) (duals (R g)) V)] {deg : J → G}
  (hS : ∀ j, γ.component (deg j) (S j)) {ι ι' : Type} (hi lo : ι → J) (hi' lo' : ι' → J) {M : ℕ}

omit [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C] in
/-- The weight of a coupon sees the slits of its two rows and its action on them. -/
theorem segPairing_congr_rows (inputs outputs : Fin M → List (G × ι))
    (inputs' outputs' : Fin M → List (G × ι')) (shift : Fin M → G)
    (mc : ∀ c, slotsObj S S' R (dualRow hi lo ((outputs c).map (moveLabel (shift c)))) (𝟙_ C) ⟶
      slotsObj S S' R (dualRow hi lo ((inputs c).map (moveLabel (shift c)))) (𝟙_ C))
    (mc' : ∀ c, slotsObj S S' R (dualRow hi' lo' ((outputs' c).map (moveLabel (shift c)))) (𝟙_ C) ⟶
      slotsObj S S' R (dualRow hi' lo' ((inputs' c).map (moveLabel (shift c)))) (𝟙_ C))
    (c : Fin M)
    (hin : dualRow hi lo ((inputs c).map (moveLabel (shift c))) =
      dualRow hi' lo' ((inputs' c).map (moveLabel (shift c))))
    (hout : dualRow hi lo ((outputs c).map (moveLabel (shift c))) =
      dualRow hi' lo' ((outputs' c).map (moveLabel (shift c))))
    (hmc : mc c ≍ mc' c) (v t : J) (l l' : List (Cell J I₀)) :
    segPairing S S' D B B' hR hS hi lo inputs outputs shift mc c v t l l' =
      segPairing S S' D B B' hR hS hi' lo' inputs' outputs' shift mc' c v t l l' := by
  have key : ∀ {i i' o o' : List (G × J × J)}
      (m : slotsObj S S' R o (𝟙_ C) ⟶ slotsObj S S' R i (𝟙_ C))
      (m' : slotsObj S S' R o' (𝟙_ C) ⟶ slotsObj S S' R i' (𝟙_ C)), i = i' → o = o' → m ≍ m' →
      tr (S v) ((cellsVector S S' D B B' hR hS o v l (endTo S t) ≫ slotsHom R S S' m (S t)) ≫
          cellsCovector S S' D B B' hR hS i v l' (fromSide S t)) =
        tr (S v) ((cellsVector S S' D B B' hR hS o' v l (endTo S t) ≫ slotsHom R S S' m' (S t)) ≫
          cellsCovector S S' D B B' hR hS i' v l' (fromSide S t)) := by
    rintro i _ o _ m m' rfl rfl h
    cases h
    rfl
  simp only [segPairing, segWeight, Linear.rightComp_apply]
  exact key _ _ hin hout hmc

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [Fintype J] [DecidableEq J] in
/-- The dimensions in at least one cell. -/
theorem cellsDims_ofFn_succ : ∀ {N : ℕ} (v : J) (f : Fin (N + 1) → Cell J I₀),
    cellsDims tr S v (List.ofFn f) = tr (S v) (𝟙 _) *
      (∏ j, tr (S (f j).upLeft) (𝟙 _) * tr (S (f j).upRight) (𝟙 _) * tr (S (f j).downLeft) (𝟙 _)) *
      ∏ j : Fin N, tr (S (f j.castSucc).side) (𝟙 _)
  | 0, v, f => by
    simp [List.ofFn_succ, cellsDims]
    ring
  | N + 1, v, f => by
    rw [List.ofFn_succ, cellsDims, cellsDims_ofFn_succ, Fin.prod_univ_succ (n := N + 1),
      Fin.prod_univ_succ fun j : Fin (N + 1) => tr (S (f j.castSucc).side) (𝟙 _)]
    simp only [Fin.castSucc_succ]
    ring!

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [Fintype J] [DecidableEq J] in
/-- The dimensions in cells with their cuts once more. -/
theorem cellsDims_mul_cuts {N : ℕ} (hN : 0 < N) (v : J) (f : Fin N → Cell J I₀) :
    cellsDims tr S v (List.ofFn f) * ((List.ofFn f).map fun y => tr (S y.cut) (𝟙 _)).prod =
      tr (S v) (𝟙 _) * ((∏ j, tr (S (f j).upLeft) (𝟙 _) * tr (S (f j).upRight) (𝟙 _) *
          tr (S (f j).downLeft) (𝟙 _) * tr (S (f j).cut) (𝟙 _)) *
        ∏ j : Fin (N - 1), tr (S (f ⟨j, by omega⟩).side) (𝟙 _)) := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [cellsDims_ofFn_succ, List.map_ofFn, List.prod_ofFn]
  simp only [Function.comp_apply, Finset.prod_mul_distrib]
  rw [show (∏ j : Fin (N + 1 - 1), tr (S (f ⟨j, by omega⟩).side) (𝟙 _)) =
    ∏ j : Fin N, tr (S (f j.castSucc).side) (𝟙 _) from rfl]
  ring

end FieldTheoryResults.CouponRows

namespace FieldTheoryResults.CutBook

open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages FieldTheoryResults.CouponRows

/-- **A product over the inner sides, cell by cell**: three sides and the cut in each cell, and
the side after each cell but the last of a segment. -/
theorem prod_innerSide {n : ℕ} {w : List (Fin (n - 1) × Bool)} (L : CutExterior.Layout w)
    {J I₀ M : Type*} [CommMonoid M] (σ : Fin (turnedLayering w).size → (Fin 3 → J) × I₀)
    (hσ : SharedTurned fun y => σ (number n y)) (f : J → M) :
    ∏ s : InnerSide L, f ((σ (innerSide L s).1).1 (innerSide L s).2) =
      ∏ c : Fin L.coupons,
        ((∏ j, f (turnedCell (fun y => σ (number n y)) (L.slot ⟨c, j⟩)).upLeft *
            f (turnedCell (fun y => σ (number n y)) (L.slot ⟨c, j⟩)).upRight *
            f (turnedCell (fun y => σ (number n y)) (L.slot ⟨c, j⟩)).downLeft *
            f (turnedCell (fun y => σ (number n y)) (L.slot ⟨c, j⟩)).cut) *
          ∏ j : Fin (L.size c - 1),
            f (turnedCell (fun y => σ (number n y)) (L.slot ⟨c, ⟨j, by omega⟩⟩)).side) := by
  rw [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_sigma, Fintype.prod_sigma,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun c _ => congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun j _ => ?_) (Finset.prod_congr rfl fun j _ => ?_)
  · set l := L.slot ⟨c, j⟩ with hl
    have side : ∀ y y' m m', sidePair (turnedTable n y) m = sidePair (turnedTable n y') m' →
        (∀ i, sidePair (turnedTable n y) m ≠
          s(Model.Vertex.leftEnd i, Model.Vertex.rightEnd i)) →
        sidePair (turnedTable n y) m ≠ s(Model.Vertex.bottom, Model.Vertex.top) →
        (σ (number n y)).1 m = (σ (number n y')).1 m' := hσ.side
    have e₀ := side (.inl (l, false)) (.inr (.inl (l.castSucc, true))) 2 2
    have e₁ := side (.inl (l, false)) (.inr (.inl (l.succ, false))) 1 2
    have e₂ := side (.inl (l, true)) (.inr (.inl (l.castSucc, true))) 1 0
    have e₃ := side (.inl (l, true)) (.inr (.inl (l.succ, false))) 0 0
    simp [sidePair, turnedTable_corners, DefectTQFT.BookPage.corner_slot, Fin.succAbove,
      gapLeft, gapRight] at e₀ e₁ e₂ e₃
    simp [Fin.prod_univ_four, innerSide, turnedCell, ← hl, e₀, e₁, e₂, e₃]
    ac_rfl
  · exact congrArg f (hσ.across _)

end FieldTheoryResults.CutBook

namespace FurtherProofs.HQFTComparison

open Set Function
open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Stages
open FieldTheoryResults.RimSystem FieldTheoryResults.SurgeryHQFT FieldTheoryResults.CutExterior FieldTheoryResults.CouponRows
open FieldTheoryResults.CutBook HQFT HQFT.StateSum
open CategoryTheory.PivotalCategoryB (categoryDim)
open _root_.StateSum (scalarTraceForm)
open scoped Classical

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing
attribute [local instance] Layout.t2Space_openBook Layout.t2Space_rectsBook

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} (hγ : γ.IsGFusion k) (R : Reps k γ)
  [IsIdempotentComplete C]
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  {cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A} {φ : FundamentalGroup.Concat X x ≃* G}
  (dec : ∀ (a : G) (A : γ.GCentre),
    (Crossing.structure' hγ.anchor cr).grading.component a A → ColourSplit R a A)
  {P : Filling (Crossing.structure' hγ.anchor cr) φ} (Q : SurgeryPresentation P)
  {F : Finset G} {N : ℕ}

/-- The colour at a cell of a segment among colours of the free faces of one end. -/
def cutColour {α : Type*} (σ : Q.layout.cutTriangles → α) (c : Fin P.graph.coupons)
    (d : (Q.layout.segment c).Cell) : α :=
  σ ⟨_, Q.layout.closing_symm_mem c d⟩

/-- The cells of a segment in colours of the free faces of one end. -/
def cutCells {J I₀ : Type*} (σ : Q.layout.cutTriangles → (Fin 3 → J) × I₀)
    (c : Fin P.graph.coupons) : List (Cell J I₀) :=
  List.ofFn fun j : Fin (P.graph.size c) =>
    ⟨(cutColour hγ Q σ c (j, .inr false)).1 0, (cutColour hγ Q σ c (j, .inr false)).1 2,
      (cutColour hγ Q σ c (j, .inr true)).1 0, (cutColour hγ Q σ c (j, .inr true)).1 2,
      (cutColour hγ Q σ c (j, .inr true)).1 1, fun m => (cutColour hγ Q σ c (j, sideCell m)).2⟩

variable (κ : Choices hγ R dec P)
  (hF : ∀ a, (upperAt hγ R dec P κ a).1 ∈ F ∧ (lowerAt hγ R dec P κ a).1 ∈ F)

/-- **The factor of a coupon in the colours of the free faces**, `τ` at the end of the book and `σ`
at its start. -/
def innerValue (τ σ : Q.layout.cutTriangles → (Fin 3 → R.FinLabel F) × Fin N)
    (c : Fin P.graph.coupons) : k :=
  (∏ j : Fin (P.graph.size c),
    if (cutColour hγ Q τ c (j, .inl true)).1 2 =
          upperIn hγ R dec P κ F hF (sideArc P.graph c true j) ∧
        (cutColour hγ Q τ c (j, .inl false)).1 0 =
          lowerIn hγ R dec P κ F hF (sideArc P.graph c true j) then (1 : k)
    else 0) *
  (∏ j : Fin (P.graph.size c),
    if (cutColour hγ Q σ c (j, .inl true)).1 2 = upperIn hγ R dec P κ F hF ⟨c, j⟩ ∧
        (cutColour hγ Q σ c (j, .inl false)).1 0 = lowerIn hγ R dec P κ F hF ⟨c, j⟩ then
      categoryDim k (R.S 1) ^ 2 *
        (R.weight (upperAt hγ R dec P κ ⟨c, j⟩) * R.weight (lowerAt hγ R dec P κ ⟨c, j⟩))⁻¹
    else 0) *
  segPairing (_root_.StateSum.Graded.label R.S F)
    (fun j => ((_root_.StateSum.Graded.label R.S F j)ᘁ : C)) (fun j => R.finTraceDual j)
    (fun a b e (i : Fin N) => R.B (R.incl F a) (R.incl F b) (R.incl F e) i)
    (fun a b e (i : Fin N) => R.B' (R.incl F a) (R.incl F b) (R.incl F e) i) R.isRepresentative
    (deg := _root_.StateSum.Graded.labelDeg F)
    (_root_.StateSum.Graded.isLabelFamily_label R.isRepresentative F).mem
    (upperIn hγ R dec P κ F hF) (lowerIn hγ R dec P κ F hF) P.colouring.inputs P.colouring.outputs
    Q.shift (fun c => movedMate hγ R dec P κ F hF (Q.shift c) c) c
    ((cutColour hγ Q σ c (⟨0, P.graph.size_pos c⟩, .inr false)).1 1)
    ((cutColour hγ Q σ c (⟨P.graph.size c - 1, Nat.sub_one_lt (P.graph.size_pos c).ne'⟩,
      .inr true)).1 1)
    (cutCells hγ Q τ c) (cutCells hγ Q σ c) *
  ((cutCells hγ Q σ c).map fun y => R.weight (R.incl F y.cut)).prod⁻¹

/-- **The factor of a coupon reads the colours of the free faces.** -/
theorem innerFactor_incl (χ : Q.layout.squeezedSet → R.FinLabel F)
    (s : Q.layout.squeezedSet → Fin N) (c : Fin P.graph.coupons) :
    innerFactor hγ R dec Q κ F hF (R.incl F ∘ χ) (fun p => (s p : ℕ)) c =
      innerValue hγ R dec Q κ hF
        (fun i => centreColour Q.layout.cutPart χ s (lastFace (turnedLayering Q.word) i))
        (fun i => centreColour Q.layout.cutPart χ s (firstFace (turnedLayering Q.word) i)) c := by
  have hfin : ∀ (j₀ j : R.FinLabel F), finLabel R F j₀ (R.incl F j) = j := fun j₀ j => by
    simp [finLabel, Reps.incl]
  have hcells : ∀ e, cutSheet hγ Q χ (fun p => (s p : ℕ)) c e =
      (cutCells hγ Q (fun i => centreColour Q.layout.cutPart χ s
        (bif e then firstFace (turnedLayering Q.word) i
          else lastFace (turnedLayering Q.word) i)) c).map (Cell.mapState Fin.val) := fun e => by
    simp only [cutSheet, cutCells, List.map_ofFn]
    cases e <;> rfl
  have hweight : cutSheet hγ Q (R.incl F ∘ χ) (fun p => (s p : ℕ)) c true =
      (cutSheet hγ Q χ (fun p => (s p : ℕ)) c true).map (Cell.map (R.incl F)) := by
    simp only [cutSheet, List.map_ofFn]
    rfl
  simp only [innerFactor, innerValue, Function.comp_apply, hfin, hcells, hweight, List.map_map]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun j _ => ?_) (Finset.prod_congr rfl fun j _ => ?_))
    (segPairing_states _ _ _ _ _ _ _ _ _ _ _ _ _ (Fin.val : Fin N → ℕ) _ _ _ _ _).symm) rfl
  · exact if_congr (and_congr
      ((R.incl_injective F).eq_iff (b := upperIn hγ R dec P κ F hF (sideArc P.graph c true j)))
      ((R.incl_injective F).eq_iff (b := lowerIn hγ R dec P κ F hF (sideArc P.graph c true j))))
      rfl rfl
  exact if_congr (and_congr
    ((R.incl_injective F).eq_iff (b := upperIn hγ R dec P κ F hF ⟨c, j⟩))
    ((R.incl_injective F).eq_iff (b := lowerIn hγ R dec P κ F hF ⟨c, j⟩))) rfl rfl

/-- **The sum over the choices of the products of the factors, in colours of the free faces.** -/
def innerRim (hF : ∀ (κ : Choices hγ R dec P) a,
      (upperAt hγ R dec P κ a).1 ∈ F ∧ (lowerAt hγ R dec P κ a).1 ∈ F)
    (τ σ : Q.layout.cutTriangles → (Fin 3 → R.FinLabel F) × Fin N) : k :=
  ∑ κ, ∏ c, innerValue hγ R dec Q κ (hF κ) τ σ c

omit hF in
/-- **It is the sum of the products of the factors on the squeezed book.** -/
theorem sum_prod_innerFactor_incl (hF : ∀ (κ : Choices hγ R dec P) a,
      (upperAt hγ R dec P κ a).1 ∈ F ∧ (lowerAt hγ R dec P κ a).1 ∈ F)
    (χ : Q.layout.squeezedSet → R.FinLabel F) (s : Q.layout.squeezedSet → Fin N) :
    ∑ κ, ∏ c, innerFactor hγ R dec Q κ F (hF κ) (R.incl F ∘ χ) (fun p => (s p : ℕ)) c =
      innerRim hγ R dec Q hF
        (fun i => centreColour Q.layout.cutPart χ s (lastFace (turnedLayering Q.word) i))
        (fun i => centreColour Q.layout.cutPart χ s (firstFace (turnedLayering Q.word) i)) :=
  Finset.sum_congr rfl fun κ _ => Finset.prod_congr rfl fun c _ =>
    innerFactor_incl hγ R dec Q κ (hF κ) χ s c

variable (hA : ∀ (a : P.graph.Arc) (l : (arcSplit hγ R dec P a).ι),
    ((arcSplit hγ R dec P a).hi l).1 ∈ F ∧ ((arcSplit hγ R dec P a).lo l).1 ∈ F)

omit [IsAdditiveSpherical k C] in
/-- The cells of a segment in colours of the free faces are the cells of a coupon in a row with
these colours. -/
theorem cutCells_eq_couponCells {J I₀ : Type*} (ρc : Q.layout.cutTriangles → (Fin 3 → J) × I₀)
    (ρ' : Index Q.slots → (Fin 3 → J) × I₀) (c : Fin P.graph.coupons)
    (h : ∀ x, cutColour hγ Q ρc c x = ρ' ((Q.layout.segment c).index x)) :
    cutCells hγ Q ρc c =
      couponCells Q.layout.size Q.layout.first Q.layout.first_add_le ρ' c := by
  refine congrArg List.ofFn (funext fun j => ?_)
  simp only [h, turnedCell]
  congr 1
  funext m
  fin_cases m <;> rfl

section Ends

variable {J I₀ : Type*} {ρ ρ' : Index Q.slots → (Fin 3 → J) × I₀}

omit [IsAdditiveSpherical k C] in
/-- The side at the first gap of a coupon in the joined row. -/
theorem gapSide_first_eq (hσ : SharedTurned ρ)
    (hJ : IsJoined Q.layout.size Q.layout.first ρ ρ') (e : Fin P.graph.coupons) :
    gapSide ρ' ⟨Q.layout.first e, Nat.lt_succ_of_le (le_of_add_le_left (Q.layout.first_add_le e))⟩ =
      (ρ ((Q.layout.segment e).index (⟨0, P.graph.size_pos e⟩, .inr false))).1 1 := by
  rw [hJ.border _ fun c h => ?_]
  · exact (hσ.across _).symm
  · have := Q.layout.size_pos e
    rcases eq_or_ne c e with rfl | hne
    · exact lt_irrefl _ h.1
    · rcases Q.layout.apart c e hne with h' | h' <;> dsimp only at h <;> omega

omit [IsAdditiveSpherical k C] in
/-- The side at the last gap of a coupon in the joined row. -/
theorem gapSide_last_eq (hJ : IsJoined Q.layout.size Q.layout.first ρ ρ')
    (e : Fin P.graph.coupons) :
    gapSide ρ' ⟨Q.layout.first e + Q.layout.size e, Nat.lt_succ_of_le (Q.layout.first_add_le e)⟩ =
      (ρ ((Q.layout.segment e).index
        (⟨P.graph.size e - 1, Nat.sub_one_lt (P.graph.size_pos e).ne'⟩, .inr true))).1 1 := by
  rw [hJ.border _ fun c h => ?_]
  · refine congrArg (fun g => (ρ (.inr (.inl (g, false)))).1 1) (Fin.ext ?_)
    have : 0 < P.graph.size e := P.graph.size_pos e
    show Q.layout.first e + P.graph.size e = Q.layout.first e + (P.graph.size e - 1) + 1
    omega
  · have := Q.layout.size_pos e
    rcases eq_or_ne c e with rfl | hne
    · exact lt_irrefl _ h.2
    · rcases Q.layout.apart c e hne with h' | h' <;> dsimp only at h <;> omega

end Ends

omit hF in
/-- **The factor of one coupon**: where the slits have the labels of the summands at both ends,
times its dimensions it is a power of the dimension times the entry of the matrix of the coupon. -/
theorem innerValue_mul_dims
    (σ τ : Fin (turnedLayering Q.word).size → (Fin 3 → R.FinLabel F) × Fin N)
    (hσ : SharedTurned fun y => σ (number Q.slots y))
    (hJ : IsJoined Q.layout.size Q.layout.first (fun y => σ (number Q.slots y)) (endRow τ))
    (κ : Choices hγ R dec P)
    (hend : ∀ (c : Fin P.graph.coupons) (j : Fin (P.graph.size c)) (b : Bool),
      boundLabel (endRow τ) (.inr (Q.layout.slot ⟨c, j⟩, b)) =
        boundLabel (fun y => σ (number Q.slots y))
          (.inr (Q.layout.slot (sideArc P.graph c true j), b)))
    (hκ : ∀ a, boundLabel (fun y => σ (number Q.slots y)) (.inr (Q.layout.slot a, true)) =
        upperIn hγ R dec P κ F (fun a => hA a (κ a)) a ∧
      boundLabel (fun y => σ (number Q.slots y)) (.inr (Q.layout.slot a, false)) =
        lowerIn hγ R dec P κ F (fun a => hA a (κ a)) a)
    (uC lC : Fin Q.components → R.FinLabel F) (e : Fin P.graph.coupons) :
    innerValue hγ R dec Q κ (fun a => hA a (κ a)) (fun i => τ i)
        (fun i => σ ((turnedLayering Q.word).closing i)) e *
      ((∏ j, scalarTraceForm k (_root_.StateSum.Graded.label R.S F
              (boundLabel (fun y => σ (number Q.slots y))
                (.inr (Q.layout.slot ⟨e, j⟩, true)))) (𝟙 _) *
            scalarTraceForm k (_root_.StateSum.Graded.label R.S F
              (boundLabel (fun y => σ (number Q.slots y))
                (.inr (Q.layout.slot ⟨e, j⟩, false)))) (𝟙 _)) *
        ((∏ j,
          scalarTraceForm k (_root_.StateSum.Graded.label R.S F
            (turnedCell (fun y => σ (number Q.slots y)) (Q.layout.slot ⟨e, j⟩)).upLeft) (𝟙 _) *
          scalarTraceForm k (_root_.StateSum.Graded.label R.S F
            (turnedCell (fun y => σ (number Q.slots y)) (Q.layout.slot ⟨e, j⟩)).upRight) (𝟙 _) *
          scalarTraceForm k (_root_.StateSum.Graded.label R.S F
            (turnedCell (fun y => σ (number Q.slots y)) (Q.layout.slot ⟨e, j⟩)).downLeft) (𝟙 _) *
          scalarTraceForm k (_root_.StateSum.Graded.label R.S F
            (turnedCell (fun y => σ (number Q.slots y)) (Q.layout.slot ⟨e, j⟩)).cut) (𝟙 _)) *
          ∏ j : Fin (Q.layout.size e - 1), scalarTraceForm k (_root_.StateSum.Graded.label R.S F
            (turnedCell (fun y => σ (number Q.slots y))
              (Q.layout.slot ⟨e, ⟨j, by omega⟩⟩)).side) (𝟙 _))) =
      (categoryDim k (R.S 1) ^ 2) ^ P.graph.size e *
        segMatrix (_root_.StateSum.Graded.label R.S F)
          (fun j => ((_root_.StateSum.Graded.label R.S F j)ᘁ : C))
          (fun j => R.finTraceDual j)
          (fun a b e (i : Fin N) => R.B (R.incl F a) (R.incl F b) (R.incl F e) i)
          (fun a b e (i : Fin N) => R.B' (R.incl F a) (R.incl F b) (R.incl F e) i)
          R.isRepresentative (deg := _root_.StateSum.Graded.labelDeg F)
          (_root_.StateSum.Graded.isLabelFamily_label R.isRepresentative F).mem
          (Sum.elim (upperIn hγ R dec P κ F fun a => hA a (κ a)) uC)
          (Sum.elim (lowerIn hγ R dec P κ F fun a => hA a (κ a)) lC)
          P.drawnInputs P.drawnOutputs Q.shift
          (letI := (inferInstance : IsAdditiveSpherical k C).toIsSpherical
           Q.slitMate R.isRepresentative hγ.anchor cr (fun j => R.finTraceDual j)
            (Sum.elim (upperIn hγ R dec P κ F fun a => hA a (κ a)) uC)
            (Sum.elim (lowerIn hγ R dec P κ F fun a => hA a (κ a)) lC)
            (scalarDim_reps_ne_zero hγ R)
            (Q.slitHom R.isRepresentative hγ.anchor cr _ _
              (couponHom hγ R dec P κ F fun a => hA a (κ a)))) e
          (gapSide (endRow τ)
            ⟨Q.layout.first e, Nat.lt_succ_of_le (le_of_add_le_left (Q.layout.first_add_le e))⟩)
          (gapSide (endRow τ)
            ⟨Q.layout.first e + Q.layout.size e, Nat.lt_succ_of_le (Q.layout.first_add_le e)⟩)
          (couponCells Q.layout.size Q.layout.first Q.layout.first_add_le (endRow τ) e)
          (couponCells Q.layout.size Q.layout.first Q.layout.first_add_le
            (fun y => σ (number Q.slots y)) e) := by
  set σ' : Index Q.slots → (Fin 3 → R.FinLabel F) × Fin N := fun y => σ (number Q.slots y)
  set σc := fun i : Q.layout.cutTriangles => σ ((turnedLayering Q.word).closing i)
  set τc := fun i : Q.layout.cutTriangles => τ i
  let S := _root_.StateSum.Graded.label R.S F
  have hσc : ∀ c x, cutColour hγ Q σc c x = σ' ((Q.layout.segment c).index x) := fun c x =>
    congrArg σ ((turnedLayering Q.word).closing.apply_symm_apply _)
  have hτc : ∀ c x, cutColour hγ Q τc c x = endRow τ ((Q.layout.segment c).index x) :=
    fun _ _ => rfl
  have htr : ∀ j, scalarTraceForm k (S j) (𝟙 _) = R.weight (R.incl F j) := fun j =>
    (R.weight_eq_scalarTraceForm (R.incl F j)).symm
  have hne : ∀ j, scalarTraceForm k (S j) (𝟙 _) ≠ 0 := fun j => by
    rw [_root_.StateSum.scalarTraceForm_id (k := k) hγ.unit_end]
    exact scalarDim_reps_ne_zero hγ R _ _
  let tS := fun j => scalarTraceForm k (S j) (𝟙 (S j))
  simp only [segMatrix]
  rw [gapSide_first_eq hγ Q hσ hJ, gapSide_last_eq hγ Q hJ, ← hσc, ← hσc]
  refine Eq.trans ?_ (congrArg₂ (· * ·) rfl (congrArg₂ (· * ·) rfl
    (segPairing_congr_rows _ _ _ _ _ _ _ _ _
      (upperIn hγ R dec P κ F fun a => hA a (κ a))
      (lowerIn hγ R dec P κ F fun a => hA a (κ a)) _ _ P.colouring.inputs P.colouring.outputs _ _
      (fun c => movedMate hγ R dec P κ F (fun a => hA a (κ a)) (Q.shift c) c) _ ?_ ?_ ?_
      _ _ _ _).symm))
  rotate_left
  · exact dualRow_rename _ _ Sum.inl _ _
  · exact dualRow_rename _ _ Sum.inl _ _
  · let _ := (inferInstance : IsAdditiveSpherical k C).toIsSpherical
    exact Q.slitMate_slitHom_heq R.isRepresentative hγ.anchor cr (fun j => R.finTraceDual j)
      (Sum.elim (upperIn hγ R dec P κ F fun a => hA a (κ a)) uC)
      (Sum.elim (lowerIn hγ R dec P κ F fun a => hA a (κ a)) lC)
      (scalarDim_reps_ne_zero hγ R) e (couponHom hγ R dec P κ F fun a => hA a (κ a))
  have hind : ∀ j : Fin (P.graph.size e),
      (if (cutColour hγ Q σc e (j, .inl true)).1 2 =
            upperIn hγ R dec P κ F (fun a => hA a (κ a)) ⟨e, j⟩ ∧
          (cutColour hγ Q σc e (j, .inl false)).1 0 =
            lowerIn hγ R dec P κ F (fun a => hA a (κ a)) ⟨e, j⟩ then
        categoryDim k (R.S 1) ^ 2 *
          (R.weight (upperAt hγ R dec P κ ⟨e, j⟩) * R.weight (lowerAt hγ R dec P κ ⟨e, j⟩))⁻¹
      else 0) = categoryDim k (R.S 1) ^ 2 *
        (tS (boundLabel σ' (.inr (Q.layout.slot ⟨e, j⟩, true))) *
          tS (boundLabel σ' (.inr (Q.layout.slot ⟨e, j⟩, false))))⁻¹ := fun j => by
    rw [hσc, hσc]
    refine (if_pos (hκ ⟨e, j⟩)).trans ?_
    simp only [tS, htr, (hκ ⟨e, j⟩).1, (hκ ⟨e, j⟩).2]
    rfl
  have hin : ∀ j : Fin (P.graph.size e),
      (if (cutColour hγ Q τc e (j, .inl true)).1 2 =
            upperIn hγ R dec P κ F (fun a => hA a (κ a)) (sideArc P.graph e true j) ∧
          (cutColour hγ Q τc e (j, .inl false)).1 0 =
            lowerIn hγ R dec P κ F (fun a => hA a (κ a)) (sideArc P.graph e true j) then (1 : k)
      else 0) = 1 := fun j =>
    if_pos ⟨(congrArg (fun z => z.1 2) (hτc e (j, .inl true))).trans
        ((hend e j true).trans (hκ _).1),
      (congrArg (fun z => z.1 0) (hτc e (j, .inl false))).trans
        ((hend e j false).trans (hκ _).2)⟩
  rw [innerValue, Finset.prod_congr rfl fun j _ => hin j, Finset.prod_const_one, one_mul,
    Finset.prod_congr rfl fun j _ => hind j, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_inv_distrib,
    cutCells_eq_couponCells hγ Q σc σ' e (hσc e),
    cutCells_eq_couponCells hγ Q τc (endRow τ) e (hτc e)]
  have hw : (∏ j : Fin (P.graph.size e),
      tS (boundLabel σ' (.inr (Q.layout.slot ⟨e, j⟩, true))) *
        tS (boundLabel σ' (.inr (Q.layout.slot ⟨e, j⟩, false)))) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun _ _ => mul_ne_zero (hne _) (hne _)
  have hcut : ((couponCells Q.layout.size Q.layout.first Q.layout.first_add_le σ' e).map
      fun y => R.weight (R.incl F y.cut)).prod ≠ 0 := by
    refine List.prod_ne_zero fun h => ?_
    obtain ⟨y, -, hy⟩ := List.mem_map.1 h
    exact hne _ ((htr y.cut).trans hy)
  set cutW := ((couponCells Q.layout.size Q.layout.first Q.layout.first_add_le σ' e).map
      fun y => R.weight (R.incl F y.cut)).prod with hcutW
  set v := (cutColour hγ Q σc e (⟨0, P.graph.size_pos e⟩, .inr false)).1 1
  have hdims := cellsDims_mul_cuts (tr := scalarTraceForm k) S (Q.layout.size_pos e) v
    fun j => turnedCell σ' (Q.layout.slot ⟨e, j⟩)
  simp only [htr] at hdims
  rw [show cellsDims (scalarTraceForm k) (_root_.StateSum.Graded.label R.S F) v
      (couponCells Q.layout.size Q.layout.first Q.layout.first_add_le σ' e) = _ from
    (eq_div_iff hcut).2 hdims]
  have hv : R.weight (R.incl F v) ≠ 0 := htr v ▸ hne v
  simp only [tS, S, htr] at hw ⊢
  field_simp
  ring!

omit hF in
/-- **At ends that close up the sum is a multiple of the matrices of the coupons**: times the
dimensions on the slits and inside the segments, it is a power of the dimension times the products
of the entries of the coupons between the summands with the labels on the slits. -/
theorem innerRim_mul_dims {d : C(page Q.slots, ℝ)} (hd : ∀ p, 0 ≤ d p ∧ d p ≤ 1 / 4)
    (hd₀ : ∀ p, d p = 0 ↔ p ∉ Q.layout.segments)
    [T2Space (DefectTQFT.SurgeryHQFT.OpenBook.CutBook Q.word ∅)]
    [T2Space (range ((cutQuot Q.word Q.layout.rects).comp
      ((timeLift Q.word d).comp (isotopyMap (bookSchedule Q.word).isotopy))))]
    (σ τ : Fin (turnedLayering Q.word).size → (Fin 3 → R.FinLabel F) × Fin N)
    (hclose : ∀ i, i ∉ Q.layout.cutTriangles → τ i = σ ((turnedLayering Q.word).closing i))
    (hs : SharedEnds (isBookMap_turnedBook Q.word) (Q.layout.isCutMap hd hd₀) σ τ)
    (uC lC : Fin Q.components → R.FinLabel F) :
    innerRim hγ R dec Q (fun κ a => hA a (κ a)) (fun i => τ i)
        (fun i => σ ((turnedLayering Q.word).closing i)) *
      ((∏ a : P.graph.Arc,
          scalarTraceForm k (_root_.StateSum.Graded.label R.S F
              (boundLabel (fun y => σ (number Q.slots y)) (.inr (Q.layout.slot a, true)))) (𝟙 _) *
            scalarTraceForm k (_root_.StateSum.Graded.label R.S F
              (boundLabel (fun y => σ (number Q.slots y)) (.inr (Q.layout.slot a, false)))) (𝟙 _)) *
        ∏ s : InnerSide Q.layout,
          scalarTraceForm k (_root_.StateSum.Graded.label R.S F
            ((σ (innerSide Q.layout s).1).1 (innerSide Q.layout s).2)) (𝟙 _)) =
      categoryDim k (R.S 1) ^ (2 * Fintype.card P.graph.Arc) *
        ∑ κ : Choices hγ R dec P,
          if ∀ a, boundLabel (fun y => σ (number Q.slots y)) (.inr (Q.layout.slot a, true)) =
              upperIn hγ R dec P κ F (fun a => hA a (κ a)) a ∧
            boundLabel (fun y => σ (number Q.slots y)) (.inr (Q.layout.slot a, false)) =
              lowerIn hγ R dec P κ F (fun a => hA a (κ a)) a then
            ∏ e, segMatrix (_root_.StateSum.Graded.label R.S F)
              (fun j => ((_root_.StateSum.Graded.label R.S F j)ᘁ : C))
              (fun j => R.finTraceDual j)
              (fun a b e (i : Fin N) => R.B (R.incl F a) (R.incl F b) (R.incl F e) i)
              (fun a b e (i : Fin N) => R.B' (R.incl F a) (R.incl F b) (R.incl F e) i)
              R.isRepresentative (deg := _root_.StateSum.Graded.labelDeg F)
              (_root_.StateSum.Graded.isLabelFamily_label R.isRepresentative F).mem
              (Sum.elim (upperIn hγ R dec P κ F fun a => hA a (κ a)) uC)
              (Sum.elim (lowerIn hγ R dec P κ F fun a => hA a (κ a)) lC)
              P.drawnInputs P.drawnOutputs Q.shift
              (letI := (inferInstance : IsAdditiveSpherical k C).toIsSpherical
               Q.slitMate R.isRepresentative hγ.anchor cr (fun j => R.finTraceDual j)
                (Sum.elim (upperIn hγ R dec P κ F fun a => hA a (κ a)) uC)
                (Sum.elim (lowerIn hγ R dec P κ F fun a => hA a (κ a)) lC)
                (scalarDim_reps_ne_zero hγ R)
                (Q.slitHom R.isRepresentative hγ.anchor cr _ _
                  (couponHom hγ R dec P κ F fun a => hA a (κ a)))) e
              (gapSide (endRow τ)
                ⟨Q.layout.first e, Nat.lt_succ_of_le (le_of_add_le_left (Q.layout.first_add_le e))⟩)
              (gapSide (endRow τ)
                ⟨Q.layout.first e + Q.layout.size e, Nat.lt_succ_of_le (Q.layout.first_add_le e)⟩)
              (couponCells Q.layout.size Q.layout.first Q.layout.first_add_le (endRow τ) e)
              (couponCells Q.layout.size Q.layout.first Q.layout.first_add_le
                (fun y => σ (number Q.slots y)) e)
          else 0 := by
  obtain ⟨hσ, -, hJ, hbound, hpull⟩ :=
    (close_and_sharedEnds_iff Q.layout hd hd₀ σ τ).1 ⟨hclose, hs⟩
  -- the slit at the end of an arc has the labels at its start
  have hend : ∀ (c : Fin P.graph.coupons) (j : Fin (P.graph.size c)) (b : Bool),
      boundLabel (endRow τ) (.inr (Q.layout.slot ⟨c, j⟩, b)) =
        boundLabel (fun y => σ (number Q.slots y))
          (.inr (Q.layout.slot (sideArc P.graph c true j), b)) := by
    intro c j b
    refine (hpull _).trans (hbound _ _ ((Q.bindPoint_eq_iff_boundClass hd hd₀).2
      (congrArg (fun z => Sum.inr (z, b)) ?_)))
    have h := Q.topAt_symm_slot_next (sideArc P.graph c true j)
    rw [show P.graph.perm (sideArc P.graph c true j) = ⟨c, j⟩ from
      P.graph.perm.apply_symm_apply _] at h
    exact h.trans (Q.topAt_slot _).symm
  have hA' : categoryDim k (R.S 1) ^ (2 * Fintype.card P.graph.Arc) =
      ∏ c : Fin P.graph.coupons, (categoryDim k (R.S 1) ^ 2) ^ P.graph.size c := by
    rw [Finset.prod_pow_eq_pow_sum, ← pow_mul]
    simp
  rw [innerRim, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  split_ifs with hκ
  · rw [prod_innerSide Q.layout σ hσ
        (fun j => scalarTraceForm k (_root_.StateSum.Graded.label R.S F j) (𝟙 _)),
      Fintype.prod_sigma, hA']
    erw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun e _ =>
      innerValue_mul_dims hγ R dec Q hA σ τ hσ hJ κ hend hκ uC lC e
  · push Not at hκ
    obtain ⟨⟨c, j⟩, h⟩ := hκ
    have hσc : ∀ x, cutColour hγ Q (fun i => σ ((turnedLayering Q.word).closing i)) c x =
        σ (number Q.slots ((Q.layout.segment c).index x)) := fun x =>
      congrArg σ ((turnedLayering Q.word).closing.apply_symm_apply _)
    rw [show (∏ c, innerValue hγ R dec Q κ (fun a => hA a (κ a)) (fun i => τ i)
        (fun i => σ ((turnedLayering Q.word).closing i)) c) = 0 from
      Finset.prod_eq_zero (Finset.mem_univ c) ?_, zero_mul, mul_zero]
    refine mul_eq_zero_of_left (mul_eq_zero_of_left
      (mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) ?_)) _) _
    refine if_neg fun h' => ?_
    exact h ((congrArg (fun z => z.1 2) (hσc (j, .inl true))).symm.trans h'.1)
      ((congrArg (fun z => z.1 0) (hσc (j, .inl false))).symm.trans h'.2)

omit hF in
/-- **The sum of the products of the factors is the functional of the coupons** between the
summands of the colours of the arcs, with the factor `categoryDim ^ (2 * arcs)`. -/
theorem isCouponFunctional_innerRim {d : C(page Q.slots, ℝ)}
    (hd : ∀ p, 0 ≤ d p ∧ d p ≤ 1 / 4) (hd₀ : ∀ p, d p = 0 ↔ p ∉ Q.layout.segments)
    [T2Space (DefectTQFT.SurgeryHQFT.OpenBook.CutBook Q.word ∅)]
    [T2Space (range ((cutQuot Q.word Q.layout.rects).comp
      ((timeLift Q.word d).comp (isotopyMap (bookSchedule Q.word).isotopy))))]
    (ρ : PathDegree (DefectTQFT.SurgeryHQFT.OpenBook.CutBook Q.word Q.layout.rects) G)
    (col : G → Finset (R.FinLabel F))
    (st : R.FinLabel F → R.FinLabel F → R.FinLabel F → Finset (Fin N)) :
    letI := (inferInstance : IsAdditiveSpherical k C).toIsSpherical
    Q.IsCouponFunctional R.isRepresentative hγ.anchor cr (fun j => R.finTraceDual j)
      (_root_.StateSum.Graded.isLabelFamily_label R.isRepresentative F)
      (scalarDim_reps_ne_zero hγ R)
      (fun a b e (i : Fin N) => R.B (R.incl F a) (R.incl F b) (R.incl F e) i)
      (fun a b e (i : Fin N) => R.B' (R.incl F a) (R.incl F b) (R.incl F e) i)
      (L := fun a => (arcSplit hγ R dec P a).ι)
      (hiA := fun a l => ⟨⟨_, (hA a l).1⟩, ((arcSplit hγ R dec P a).hi l).2⟩)
      (loA := fun a l => ⟨⟨_, (hA a l).2⟩, ((arcSplit hγ R dec P a).lo l).2⟩)
      (fun a l => (arcSplit hγ R dec P a).p l) (fun a l => (arcSplit hγ R dec P a).q l)
      hd hd₀ ρ col st (categoryDim k (R.S 1) ^ (2 * Fintype.card P.graph.Arc))
      (innerRim hγ R dec Q fun κ a => hA a (κ a)) := by
  intro σ _ τ _ hclose hs uC lC _ _
  exact innerRim_mul_dims hγ R dec Q hA hd hd₀ σ τ hclose hs uC lC

end FurtherProofs.HQFTComparison

end
