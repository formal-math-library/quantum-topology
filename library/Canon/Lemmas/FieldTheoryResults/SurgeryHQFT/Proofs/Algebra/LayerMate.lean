/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Algebra.LayerSegments

/-!
# The mate of a level of coupons

Taking the mate turns two rows side by side into the slits of the second row in front of those of
the first at the end, so the mate of a level of coupons acts on the slits segment by segment.

## Main results

* `FieldTheoryResults.SurgeryHQFT.slotsHom_append`: morphisms of two parts of a row beside an end.
* `FieldTheoryResults.SurgeryHQFT.rightMate_rowAppendIso`: the mate of two rows side by side.
* `FieldTheoryResults.SurgeryHQFT.slotsHom_rightMate_layerHom`: the mate of a level of coupons.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat CategoryTheory.Semisimple
open CenterInduction Pivotal StateSum TensorCat.Grading TensorCat.Grading.GCentre
open DefectTQFT DefectTQFT.SurgeryHQFT

universe w w' v u

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

section Strand

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] {ι : Type} {M : ℕ}
  (inputs outputs : Fin M → List (G × ι)) (shift : Fin M → G)

/-- A strand that passes the level stands beside the morphism of the rest. -/
theorem whiskerLeft_layerHom (P : BraidedGCrossed k G C) (V : ι → C)
    (f : ∀ c, rowObj P V (inputs c) ⟶ rowObj P V (outputs c)) (a : G × ι)
    (r : List (Fin M ⊕ (G × ι))) :
    layerHom P V inputs outputs shift f (.inr a :: r) =
      (P.action.F a.1).obj (V a.2) ◁ layerHom P V inputs outputs shift f r := by
  have key : ∀ (A : C) {B B' : C} (g : B ⟶ B'),
      (whiskerLeftIso A (λ_ B).symm ≪≫ (α_ A (𝟙_ C) B).symm).hom ≫ (𝟙 (A ⊗ 𝟙_ C) ⊗ₘ g) ≫
          (whiskerLeftIso A (λ_ B').symm ≪≫ (α_ A (𝟙_ C) B').symm).inv = A ◁ g :=
    fun A {B B'} g => by simp [MonoidalCategory.tensorHom_def]
  exact key _ _

end Strand

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C] [IsSpherical C]
  [IsIdempotentComplete C] {γ : Grading G C} {n : G → ℕ} {R : ∀ g, Fin (n g) → C}
  (hR : ∀ g, γ.IsRepresentativeSimples k g (R g))
  [∀ g V, HasBiproduct (summand (R g) (duals (R g)) V)] (an : ∀ g, Anchor k γ g)
  (cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A)
  {J : Type*} {S S' : J → C} {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k}
  (D : ∀ j, TraceDual tr (S j) (S' j)) {ι : Type} (hi lo : ι → J)

omit [Group G] [MonoidalPreadditive C] [PivotalCategoryB C] [IsSpherical C]
  [IsIdempotentComplete C] in
/-- The end of a row split off twice. -/
theorem slotsObjIso_append : ∀ (ts us : List (G × J × J)) (X : C),
    eqToHom (slotsObj_append S S' ts us X) ≫ (slotsObjIso R S S' (ts ++ us) X).hom =
      (slotsObjIso R S S' ts (slotsObj S S' R us X)).hom ≫
        (slotsObjIso R S S' us X).hom ▷ slotsObj S S' R ts (𝟙_ C) ≫ (α_ _ _ _).hom ≫
        X ◁ ((slotsObjIso R S S' ts (slotsObj S S' R us (𝟙_ C))).inv ≫
          eqToHom (slotsObj_append S S' ts us (𝟙_ C)))
  | [], us, X => by
    change (𝟙 _) ≫ (slotsObjIso R S S' us X).hom = (ρ_ _).inv ≫ _ ▷ 𝟙_ C ≫ (α_ _ _ _).hom ≫
      X ◁ ((ρ_ _).hom ≫ 𝟙 _)
    simp
  | t :: ts, us, X => by
    have key : ∀ {A A' : C} (h : A = A'), eqToHom (congrArg (· ⊗ cutObj S S' R t) h) =
        eqToHom h ▷ cutObj S S' R t := by
      rintro A _ rfl
      simp
    have ih := slotsObjIso_append ts us X
    change eqToHom (congrArg (· ⊗ cutObj S S' R t) (slotsObj_append S S' ts us X)) ≫
      ((slotsObjIso R S S' (ts ++ us) X).hom ▷ cutObj S S' R t ≫ (α_ _ _ _).hom) =
      ((slotsObjIso R S S' ts (slotsObj S S' R us X)).hom ▷ cutObj S S' R t ≫ (α_ _ _ _).hom) ≫
        (slotsObjIso R S S' us X).hom ▷ (slotsObj S S' R ts (𝟙_ C) ⊗ cutObj S S' R t) ≫
          (α_ _ _ _).hom ≫
          X ◁ (((α_ _ _ _).inv ≫
              (slotsObjIso R S S' ts (slotsObj S S' R us (𝟙_ C))).inv ▷ cutObj S S' R t) ≫
            eqToHom (congrArg (· ⊗ cutObj S S' R t) (slotsObj_append S S' ts us (𝟙_ C))))
    rw [key (slotsObj_append (R := R) S S' ts us X),
      key (slotsObj_append (R := R) S S' ts us (𝟙_ C)), ← Category.assoc, ← comp_whiskerRight, ih]
    generalize eqToHom (slotsObj_append (R := R) S S' ts us (𝟙_ C)) = q
    monoidal

omit [Group G] [MonoidalPreadditive C] [PivotalCategoryB C] [IsSpherical C]
  [IsIdempotentComplete C] in
/-- A slit at the end of the moved morphism. -/
theorem slotsHom_whiskerRight {ts ts' : List (G × J × J)}
    (m : slotsObj S S' R ts (𝟙_ C) ⟶ slotsObj S S' R ts' (𝟙_ C)) (t : G × J × J) (X : C) :
    slotsHom R S S' (ts := t :: ts) (ts' := t :: ts') (m ▷ cutObj S S' R t) X =
      slotsHom R S S' m X ▷ cutObj S S' R t := by
  simp [slotsHom, slotsObjIso, StateSum.slotsObj]

omit [Group G] [MonoidalPreadditive C] [PivotalCategoryB C] [IsSpherical C]
  [IsIdempotentComplete C] in
/-- Morphisms of two parts of a row, moved beside an end. -/
theorem slotsHom_append {ts ts' us us' all all' : List (G × J × J)} (h : ts ++ us = all)
    (h' : ts' ++ us' = all') (m₁ : slotsObj S S' R ts (𝟙_ C) ⟶ slotsObj S S' R ts' (𝟙_ C))
    (m₂ : slotsObj S S' R us (𝟙_ C) ⟶ slotsObj S S' R us' (𝟙_ C)) (X : C) :
    slotsHom R S S'
      (eqToHom ((congrArg (fun l => slotsObj S S' R l (𝟙_ C)) h.symm).trans
          (slotsObj_append S S' ts us (𝟙_ C)).symm) ≫
        (slotsObjIso R S S' ts _).hom ≫ (m₂ ⊗ₘ m₁) ≫ (slotsObjIso R S S' ts' _).inv ≫
        eqToHom ((slotsObj_append S S' ts' us' (𝟙_ C)).trans
          (congrArg (fun l => slotsObj S S' R l (𝟙_ C)) h'))) X =
      eqToHom ((congrArg (fun l => slotsObj S S' R l X) h.symm).trans
          (slotsObj_append S S' ts us X).symm) ≫
        slotsHom R S S' m₁ _ ≫ endHom R S S' ts' (slotsHom R S S' m₂ X) ≫
        eqToHom ((slotsObj_append S S' ts' us' X).trans
          (congrArg (fun l => slotsObj S S' R l X) h')) := by
  subst h h'
  have h₁ := slotsObjIso_append (R := R) (S := S) (S' := S') ts us X
  have h₂ := slotsObjIso_append (R := R) (S := S) (S' := S') ts' us' X
  rw [slotsHom, ← cancel_epi (eqToHom (slotsObj_append S S' ts us X)),
    ← cancel_mono (slotsObjIso R S S' (ts' ++ us') X).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]
  rw [reassoc_of% h₁, h₂]
  simp only [← MonoidalCategory.whiskerLeft_comp, Category.assoc, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp, Iso.inv_hom_id_assoc]
  have key : ∀ {O Y A A' B B' : C} (u : O ⟶ Y ⊗ A) (f₂ : A ⟶ A') (f₁ : B ⟶ B'),
      u ▷ B ≫ (α_ _ _ _).hom ≫ Y ◁ (f₂ ⊗ₘ f₁) =
        O ◁ f₁ ≫ u ▷ B' ≫ (Y ◁ f₂) ▷ B' ≫ (α_ _ _ _).hom := fun {O Y A A' B B'} u f₂ f₁ => by
    rw [whisker_exchange_assoc, MonoidalCategory.tensorHom_def']
    simp
  simp only [MonoidalCategory.whiskerLeft_comp]
  rw [reassoc_of% key]
  simp [slotsHom, endHom]

variable {M : ℕ} (inputs outputs : Fin M → List (G × ι)) (shift : Fin M → G)
  (mc : ∀ c, slotsObj S S' R (dualRow hi lo ((outputs c).map (moveLabel (shift c)))) (𝟙_ C) ⟶
    slotsObj S S' R (dualRow hi lo ((inputs c).map (moveLabel (shift c)))) (𝟙_ C))

variable {w : ∀ g, Fin (n g) → k} (hw0 : ∀ g i, w g i ≠ 0)

omit [MonoidalPreadditive C] [PivotalCategoryB C] [IsSpherical C] [IsIdempotentComplete C] in
/-- The slits of two rows side by side. -/
theorem dualRow_append (r r' : List (G × ι)) :
    slotsObj S S' R (dualRow hi lo r) (slotsObj S S' R (dualRow hi lo r') (𝟙_ C)) =
      slotsObj S S' R (dualRow hi lo (r ++ r')) (𝟙_ C) :=
  (slotsObj_append S S' _ _ _).trans
    (congrArg (fun l => slotsObj S S' R l (𝟙_ C)) List.map_append.symm)

omit [IsSpherical C] in
/-- **The mate of two rows side by side** moves the slits of the second row to the end. -/
theorem rightMate_rowAppendIso : ∀ r r' : List (G × ι),
    letI := rowPairing hR an cr D hi lo hw0 r
    letI := rowPairing hR an cr D hi lo hw0 r'
    letI := rowPairing hR an cr D hi lo hw0 (r ++ r')
    rightMate (rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) (r ++ r')).1
        (slotsObj S S' R (dualRow hi lo (r ++ r')) (𝟙_ C))
        ((rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) r).1 ⊗
          (rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) r').1)
        (slotsObj S S' R (dualRow hi lo r') (𝟙_ C) ⊗ slotsObj S S' R (dualRow hi lo r) (𝟙_ C))
        (rowAppendIso (Crossing.structure' an cr) (slitColour hR S S' hi lo) r r').hom.f =
      (slotsObjIso R S S' (dualRow hi lo r) _).inv ≫
        eqToHom (dualRow_append hi lo r r')
  | [], r' => by
    let _ := rowPairing hR an cr D hi lo hw0 r'
    exact (rightMate_leftUnitor_inv
      (X := (rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) r').1)
      (X' := slotsObj S S' R (dualRow hi lo r') (𝟙_ C))).trans (Category.comp_id _).symm
  | a :: r, r' => by
    let _ := strandPairing hR an cr D hi lo hw0 a
    let _ := rowPairing hR an cr D hi lo hw0 r
    let _ := rowPairing hR an cr D hi lo hw0 r'
    let _ := rowPairing hR an cr D hi lo hw0 (r ++ r')
    have key : ∀ {Q Q' B : C} (h : Q = Q') (f : B ⟶ Q),
        (f ≫ eqToHom h) ▷ cutObj S S' R (dualSlit hi lo a) =
          f ▷ cutObj S S' R (dualSlit hi lo a) ≫
            eqToHom (congrArg (· ⊗ cutObj S S' R (dualSlit hi lo a)) h) := by
      rintro Q _ B rfl f
      simp
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (key (dualRow_append hi lo r r') _))
    refine (rightMate_comp
      (X := (cr a.1 (slitColour hR S S' hi lo a.2)).pt.1 ⊗
        (rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) (r ++ r')).1)
      (X' := slotsObj S S' R (dualRow hi lo (r ++ r')) (𝟙_ C) ⊗ cutObj S S' R (dualSlit hi lo a))
      (Y := (cr a.1 (slitColour hR S S' hi lo a.2)).pt.1 ⊗
        ((rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) r).1 ⊗
        (rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) r').1))
      (Y' := (slotsObj S S' R (dualRow hi lo r') (𝟙_ C) ⊗
        slotsObj S S' R (dualRow hi lo r) (𝟙_ C)) ⊗ cutObj S S' R (dualSlit hi lo a))
      (Z := ((cr a.1 (slitColour hR S S' hi lo a.2)).pt.1 ⊗
        (rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) r).1) ⊗
        (rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) r').1)
      (Z' := slotsObj S S' R (dualRow hi lo r') (𝟙_ C) ⊗
        (slotsObj S S' R (dualRow hi lo r) (𝟙_ C) ⊗ cutObj S S' R (dualSlit hi lo a)))
      ((cr a.1 (slitColour hR S S' hi lo a.2)).pt.1 ◁
        (rowAppendIso (Crossing.structure' an cr) (slitColour hR S S' hi lo) r r').hom.f)
      (α_ _ _ _).inv).trans ?_
    rw [rightMate_associator_inv]
    exact congrArg (_ ≫ ·) ((rightMate_whiskerLeft (cr a.1 (slitColour hR S S' hi lo a.2)).pt.1
      (cutObj S S' R (dualSlit hi lo a)) _).trans
        (congrArg (· ▷ cutObj S S' R (dualSlit hi lo a)) (rightMate_rowAppendIso r r')))

omit [IsSpherical C] in
/-- **The mate of a level of coupons** acts segment by segment. -/
theorem slotsHom_rightMate_layerHom
    (f : ∀ c, rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) (inputs c) ⟶
      rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) (outputs c))
    (hmc : ∀ c,
      letI := rowPairing hR an cr D hi lo hw0 ((inputs c).map (moveLabel (shift c)))
      letI := rowPairing hR an cr D hi lo hw0 ((outputs c).map (moveLabel (shift c)))
      mc c = rightMate
        (rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo)
          ((inputs c).map (moveLabel (shift c)))).1 _
        (rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo)
          ((outputs c).map (moveLabel (shift c)))).1 _
        ((rowMoveIso (Crossing.structure' an cr) (slitColour hR S S' hi lo) (shift c)
              (inputs c)).hom ≫
            ((Crossing.structure' an cr).action.F (shift c)).map (f c) ≫
            (rowMoveIso (Crossing.structure' an cr) (slitColour hR S S' hi lo) (shift c)
              (outputs c)).inv).f)
    (segs : List (Fin M ⊕ (G × ι))) (X : C) :
    letI := rowPairing hR an cr D hi lo hw0 (layerTop inputs shift segs)
    letI := rowPairing hR an cr D hi lo hw0 (layerBottom outputs shift segs)
    slotsHom R S S' (rightMate
        (rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo)
          (layerTop inputs shift segs)).1 _
        (rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo)
          (layerBottom outputs shift segs)).1 _
        (layerHom (Crossing.structure' an cr) (slitColour hR S S' hi lo) inputs outputs shift f
          segs).f) X =
      segsMap hi lo inputs outputs shift mc segs X := by
  induction segs with
  | nil =>
    have h : rightMate (𝟙_ C) (𝟙_ C) (𝟙_ C) (𝟙_ C) (𝟙 (𝟙_ C)) = 𝟙 _ := rightMate_id _ _
    refine (congrArg (fun m => slotsHom R S S' (ts := []) (ts' := []) m X) h).trans ?_
    change (ρ_ X).inv ≫ X ◁ 𝟙 (𝟙_ C) ≫ (ρ_ X).hom = 𝟙 X
    simp
  | cons seg r ih =>
    let _ := rowPairing hR an cr D hi lo hw0 (layerTop inputs shift r)
    let _ := rowPairing hR an cr D hi lo hw0 (layerBottom outputs shift r)
    rcases seg with c | a
    · let P := Crossing.structure' an cr
      let V := slitColour hR S S' hi lo
      let o := (outputs c).map (moveLabel (shift c))
      let i := (inputs c).map (moveLabel (shift c))
      let u := layerTop inputs shift r
      let v := layerBottom outputs shift r
      let _ := rowPairing hR an cr D hi lo hw0 i
      let _ := rowPairing hR an cr D hi lo hw0 o
      let _ := rowPairing hR an cr D hi lo hw0 (i ++ u)
      let _ := rowPairing hR an cr D hi lo hw0 (o ++ v)
      have hin := rightMate_rowAppendIso hR an cr D hi lo hw0 i u
      have hout := rightMate_inv_eq
        (⟨_, _, iso_hom_inv_f _, iso_inv_hom_f (rowAppendIso P V o v)⟩ :
          (rowObj P V (o ++ v)).1 ≅ (rowObj P V o).1 ⊗ (rowObj P V v).1)
        ((slotsObjIso R S S' (dualRow hi lo o) (slotsObj S S' R (dualRow hi lo v) (𝟙_ C))).symm ≪≫
          eqToIso (dualRow_append hi lo o v))
        (rightMate_rowAppendIso hR an cr D hi lo hw0 o v)
      rw [segsMap, ← ih, hmc c]
      refine Eq.trans ?_ (slotsHom_append List.map_append.symm List.map_append.symm _ _ X)
      refine congrArg (fun m => slotsHom R S S' m X) ?_
      let F' := ((rowMoveIso P V (shift c) (inputs c)).hom ≫ (P.action.F (shift c)).map (f c) ≫
        (rowMoveIso P V (shift c) (outputs c)).inv).f
      let L := (layerHom P V inputs outputs shift f r).f
      have hmid : rightMate ((rowObj P V i).1 ⊗ (rowObj P V u).1)
          (slotsObj S S' R (dualRow hi lo u) (𝟙_ C) ⊗ slotsObj S S' R (dualRow hi lo i) (𝟙_ C))
          ((rowObj P V o).1 ⊗ (rowObj P V v).1)
          (slotsObj S S' R (dualRow hi lo v) (𝟙_ C) ⊗ slotsObj S S' R (dualRow hi lo o) (𝟙_ C))
          (F' ⊗ₘ L) =
          rightMate _ (slotsObj S S' R (dualRow hi lo u) (𝟙_ C)) _
              (slotsObj S S' R (dualRow hi lo v) (𝟙_ C)) L ⊗ₘ
            rightMate _ (slotsObj S S' R (dualRow hi lo i) (𝟙_ C)) _
              (slotsObj S S' R (dualRow hi lo o) (𝟙_ C)) F' := by
        rw [MonoidalCategory.tensorHom_def F' L,
          rightMate_comp (Y' := slotsObj S S' R (dualRow hi lo u) (𝟙_ C) ⊗
            slotsObj S S' R (dualRow hi lo o) (𝟙_ C)),
          rightMate_whiskerRight, rightMate_whiskerLeft, ← MonoidalCategory.tensorHom_def]
      refine ((rightMate_comp (X := (rowObj P V (i ++ u)).1)
        (X' := slotsObj S S' R (dualRow hi lo (i ++ u)) (𝟙_ C))
        (Y := (rowObj P V i).1 ⊗ (rowObj P V u).1)
        (Y' := slotsObj S S' R (dualRow hi lo u) (𝟙_ C) ⊗ slotsObj S S' R (dualRow hi lo i) (𝟙_ C))
        (Z := (rowObj P V (o ++ v)).1)
        (Z' := slotsObj S S' R (dualRow hi lo (o ++ v)) (𝟙_ C))
        (rowAppendIso P V i u).hom.f ((F' ⊗ₘ L) ≫ (rowAppendIso P V o v).inv.f)).trans ?_)
      refine (congrArg (· ≫ _) ((rightMate_comp (Y := (rowObj P V o).1 ⊗ (rowObj P V v).1)
        (Y' := slotsObj S S' R (dualRow hi lo v) (𝟙_ C) ⊗ slotsObj S S' R (dualRow hi lo o) (𝟙_ C))
        (F' ⊗ₘ L) (rowAppendIso P V o v).inv.f).trans
          (congr (congrArg (· ≫ ·) hout) hmid))).trans ?_
      rw [hin]
      simp only [Iso.trans_inv, Iso.symm_inv, eqToIso.inv, Category.assoc]
      rfl
    · let _ := strandPairing hR an cr D hi lo hw0 a
      rw [segsMap, ← ih]
      refine Eq.trans ?_ (slotsHom_whiskerRight _ (dualSlit hi lo a) X)
      refine congrArg (fun m => slotsHom R S S'
        (ts := dualRow hi lo (a :: layerBottom outputs shift r))
        (ts' := dualRow hi lo (a :: layerTop inputs shift r)) m X) ?_
      refine Eq.trans (congrArg (fun g => @rightMate C _ _
        (rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo)
          (a :: layerTop inputs shift r)).1 _
        (rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo)
          (a :: layerBottom outputs shift r)).1 _
        (rowPairing hR an cr D hi lo hw0 (a :: layerTop inputs shift r))
        (rowPairing hR an cr D hi lo hw0 (a :: layerBottom outputs shift r))
        g)
        (congrArg (fun g => g.f) (whiskerLeft_layerHom inputs outputs shift
          (Crossing.structure' an cr) (slitColour hR S S' hi lo) f a r))) ?_
      exact rightMate_whiskerLeft (cr a.1 (slitColour hR S S' hi lo a.2)).pt.1
        (cutObj S S' R (dualSlit hi lo a)) _

end FieldTheoryResults.SurgeryHQFT

end