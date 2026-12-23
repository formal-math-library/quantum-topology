/-
Rows of clasped arcs absorb, and cut a product in composable pieces.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.Absorb
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Split.CappedRow

/-!
# A product cut by rows of clasps

Rows of clasped arcs absorb clasps and hooks, arc by arc.  So a morphism of the ends of a
product, between a pure braid of the legs of the ends and of the leaves below it and one above,
is cut by rows of clasps: up to replacement in slots, only a row of hooks is added on each piece.

## Main definitions

* `FiniteTypeFoundations.LinkedRings.bandsIso`, `bandsMap`: pure braids on two rows of arcs.

## Main results

* `FiniteTypeFoundations.LinkedRings.slotEq_cut_product`: the product is cut.
-/

open CategoryTheory MonoidalCategory Braid

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {s s' : C} (η : 𝟙_ C ⟶ s ⊗ s') (ev : s ⊗ s' ⟶ 𝟙_ C)
variable {v w : C} {α : Type*} {Ψ : (v ⟶ w) → α}

/-- Replacement on each arc of a row. -/
theorem SlotEq.tensorMany {a a' b b' : C} {f f' : a ⊗ a' ⟶ b ⊗ b'} (h : SlotEq Ψ f f') :
    ∀ m, SlotEq Ψ (LinkedRings.tensorMany f m) (LinkedRings.tensorMany f' m)
  | 0 => .of_eq rfl
  | m + 1 => h.tensorHom (SlotEq.tensorMany h m)

/-- What absorbs below absorbs also after a morphism. -/
theorem AbsorbsBelow.postcomp {L : List C} {Z Z' : C} {K : prodList L ⟶ Z}
    {E : prodList L ⟶ prodList L} (h : AbsorbsBelow ev Ψ K E) (j : Z ⟶ Z') :
    AbsorbsBelow ev Ψ (K ≫ j) E := by
  unfold AbsorbsBelow at *
  simpa only [Category.assoc] using h.comp_right j

/-- What absorbs above absorbs also before a morphism. -/
theorem AbsorbsAbove.precomp {L : List C} {Z Z' : C} {K : Z ⟶ prodList L}
    {E : prodList L ⟶ prodList L} (h : AbsorbsAbove η Ψ K E) (j : Z' ⟶ Z) :
    AbsorbsAbove η Ψ (j ≫ K) E := by
  unfold AbsorbsAbove at *
  simpa only [Category.assoc] using h.comp_left j

/-- A row of arcs beside bands is a row of bands. -/
def legsJoin (s s' : C) (g : ℕ) (R : List C) :
    arcsObj s s' g ⊗ prodList R ≅ prodList (legsList s s' g ++ R) :=
  whiskerRightIso (legsIso s s' g).symm (prodList R) ≪≫ appendIso (legsList s s' g) R

omit [BraidedCategory C] in
theorem legsJoin_succ (s s' : C) (g : ℕ) (R : List C) :
    legsJoin s s' (g + 1) R = α_ (s ⊗ s') (arcsObj s s' g) (prodList R) ≪≫
      whiskerLeftIso (s ⊗ s') (legsJoin s s' g R) ≪≫
        α_ s s' (prodList (legsList s s' g ++ R)) := by
  refine Iso.ext ?_
  have key : ∀ {A B D E : C} (i : B ≅ A) (j : B ⊗ D ≅ E),
      ((α_ s s' A).hom ≫ s ◁ s' ◁ i.inv) ▷ D ≫ (α_ s (s' ⊗ B) D).hom ≫
          s ◁ ((α_ s' B D).hom ≫ s' ◁ j.hom) =
        (α_ (s ⊗ s') A D).hom ≫ (s ⊗ s') ◁ (i.inv ▷ D ≫ j.hom) ≫ (α_ s s' E).hom := by
    intros A B D E i j
    monoidal
  exact key (legsIso s s' g) (appendIso (legsList s s' g) R)

omit [BraidedCategory C] in
private theorem tensor_post {X Y A B D : C} (x : X ⟶ Y) (y : A ⟶ B) (d : B ⟶ D) :
    x ⊗ₘ (y ≫ d) = (x ⊗ₘ y) ≫ Y ◁ d := by
  simp [← id_tensorHom, tensorHom_comp_tensorHom]

omit [BraidedCategory C] in
private theorem tensor_pre {X Y A B D : C} (x : X ⟶ Y) (d : D ⟶ A) (y : A ⟶ B) :
    x ⊗ₘ (d ≫ y) = X ◁ d ≫ (x ⊗ₘ y) := by
  simp [← id_tensorHom, tensorHom_comp_tensorHom]

omit [BraidedCategory C] in
private theorem tensor_mid {X Y A B D E : C} (x : X ⟶ Y) (d : D ⟶ A) (y : A ⟶ B) (e : B ⟶ E) :
    x ⊗ₘ (d ≫ y ≫ e) = X ◁ d ≫ (x ⊗ₘ y) ≫ Y ◁ e := by
  rw [tensor_pre, tensor_post]

omit [BraidedCategory C] in
private theorem associator_tensor {X Y A A' D D' : C} (x : X ⟶ Y) (y : A ⟶ A') (z : D ⟶ D') :
    x ⊗ₘ (y ⊗ₘ z) = (α_ X A D).inv ≫ ((x ⊗ₘ y) ⊗ₘ z) ≫ (α_ Y A' D').hom := by
  rw [associator_naturality, Iso.inv_hom_id_assoc]

variable (hpair : ∀ σ B E, SlotEq Ψ (linkedPair η ev σ B E) (clasp σ B E))

include hpair in
/-- **A row of clasped arcs absorbs clasps and hooks above it**, beside bands which absorb. -/
theorem absorbsAbove_rows {R : List C} {Z : C} {K : Z ⟶ prodList R}
    {E : prodList R ⟶ prodList R} (h : AbsorbsAbove η Ψ K E) :
    ∀ g, AbsorbsAbove η Ψ (L := legsList s s' g ++ R)
      ((claspMany η ev g ⊗ₘ K) ≫ (legsJoin s s' g R).hom)
      ((legsJoin s s' g R).inv ≫ (tensorMany (claspArcs η ev ≫ bandGadget η ev) g ⊗ₘ E) ≫
        (legsJoin s s' g R).hom)
  | 0 => by
    have e₁ : ((claspMany η ev 0 ⊗ₘ K) ≫ (legsJoin s s' 0 R).hom : 𝟙_ C ⊗ Z ⟶ prodList R) =
        (λ_ Z).hom ≫ K := by
      show (𝟙 (𝟙_ C) ⊗ₘ K) ≫ (𝟙 (𝟙_ C)) ▷ prodList R ≫ (λ_ (prodList R)).hom = _
      simp
    have e₂ : (legsJoin s s' 0 R).inv ≫
        (tensorMany (claspArcs η ev ≫ bandGadget η ev) 0 ⊗ₘ E) ≫ (legsJoin s s' 0 R).hom =
          (show prodList R ⟶ prodList R from E) := by
      show ((λ_ (prodList R)).inv ≫ (𝟙 (𝟙_ C)) ▷ prodList R) ≫ (𝟙 (𝟙_ C) ⊗ₘ E) ≫
        (𝟙 (𝟙_ C)) ▷ prodList R ≫ (λ_ (prodList R)).hom = _
      simp
    exact cast (congrArg₂ (AbsorbsAbove η Ψ) e₁.symm e₂.symm) (h.precomp η (λ_ Z).hom)
  | g + 1 => by
    have h' := ((absorbsAbove_rows h g).cons η ev hpair).precomp η
      (α_ (s ⊗ s') (arcsObj s s' g) Z).hom
    have key : ∀ {A A' D D' P : C} (x : s ⊗ s' ⟶ s ⊗ s') (y : A ⟶ A') (z : D ⟶ D')
        (j : A' ⊗ D' ≅ P),
        (α_ (s ⊗ s') A D).hom ≫ (x ⊗ₘ ((y ⊗ₘ z) ≫ j.hom)) ≫ (α_ s s' P).hom =
          ((x ⊗ₘ y) ⊗ₘ z) ≫ (α_ (s ⊗ s') A' D').hom ≫ (s ⊗ s') ◁ j.hom ≫ (α_ s s' P).hom := by
      intros A A' D D' P x y z j
      rw [tensor_post x, associator_tensor x]
      simp
    have key' : ∀ {A D P : C} (x : s ⊗ s' ⟶ s ⊗ s') (y : A ⟶ A) (z : D ⟶ D) (j : A ⊗ D ≅ P),
        (α_ s s' P).inv ≫ (x ⊗ₘ (j.inv ≫ (y ⊗ₘ z) ≫ j.hom)) ≫ (α_ s s' P).hom =
          (α_ (s ⊗ s') A D ≪≫ whiskerLeftIso (s ⊗ s') j ≪≫ α_ s s' P).inv ≫
            ((x ⊗ₘ y) ⊗ₘ z) ≫
              (α_ (s ⊗ s') A D ≪≫ whiskerLeftIso (s ⊗ s') j ≪≫ α_ s s' P).hom := by
      intros A D P x y z j
      rw [tensor_mid x, associator_tensor x]
      simp
    rw [legsJoin_succ]
    unfold AbsorbsAbove at h' ⊢
    erw [key, key'] at h'
    exact h'

include hpair in
/-- A row of clasped arcs absorbs above it. -/
theorem absorbsAbove_row : ∀ n, AbsorbsAbove η Ψ (L := legsList s s' n)
    (claspMany η ev n ≫ (legsIso s s' n).inv)
    ((legsIso s s' n).hom ≫ tensorMany (claspArcs η ev ≫ bandGadget η ev) n ≫
      (legsIso s s' n).inv)
  | 0 => .of_eq (by simp [legsList, legsIso, LinkedRings.tensorMany, claspMany, cohookMany,
      arcsObj, prodList])
  | n + 1 => by
    have h' := (absorbsAbove_row n).cons η ev hpair
    have key : ∀ {A A' P : C} (x : s ⊗ s' ⟶ s ⊗ s') (y : A ⟶ A') (j : P ≅ A'),
        (x ⊗ₘ (y ≫ j.inv)) ≫ (α_ s s' P).hom =
          (x ⊗ₘ y) ≫ (α_ s s' A').hom ≫ s ◁ s' ◁ j.inv := by
      intros A A' P x y j
      rw [tensor_post x]
      monoidal
    have key' : ∀ {A P : C} (x : s ⊗ s' ⟶ s ⊗ s') (y : A ⟶ A) (j : P ≅ A),
        (α_ s s' P).inv ≫ (x ⊗ₘ (j.hom ≫ y ≫ j.inv)) ≫ (α_ s s' P).hom =
          (s ◁ s' ◁ j.hom ≫ (α_ s s' A).inv) ≫ (x ⊗ₘ y) ≫
            (α_ s s' A).hom ≫ s ◁ s' ◁ j.inv := by
      intros A P x y j
      rw [tensor_mid x]
      monoidal
    unfold AbsorbsAbove at h' ⊢
    erw [key, key'] at h'
    exact h'

include hpair in
/-- **A row of arcs over clasped hooks absorbs hooks and clasps below it**, beside bands which
absorb. -/
theorem absorbsBelow_rows {R : List C} {Z : C} {K : prodList R ⟶ Z}
    {E : prodList R ⟶ prodList R} (h : AbsorbsBelow ev Ψ K E) :
    ∀ g, AbsorbsBelow ev Ψ (L := legsList s s' g ++ R)
      ((legsJoin s s' g R).inv ≫ (claspMany η ev g ⊗ₘ K))
      ((legsJoin s s' g R).inv ≫ (tensorMany (bandGadget η ev ≫ claspArcs η ev) g ⊗ₘ E) ≫
        (legsJoin s s' g R).hom)
  | 0 => by
    have e₁ : ((legsJoin s s' 0 R).inv ≫ (claspMany η ev 0 ⊗ₘ K) : prodList R ⟶ 𝟙_ C ⊗ Z) =
        K ≫ (λ_ Z).inv := by
      show ((λ_ (prodList R)).inv ≫ (𝟙 (𝟙_ C)) ▷ prodList R) ≫ (𝟙 (𝟙_ C) ⊗ₘ K) = _
      simp
    have e₂ : (legsJoin s s' 0 R).inv ≫
        (tensorMany (bandGadget η ev ≫ claspArcs η ev) 0 ⊗ₘ E) ≫ (legsJoin s s' 0 R).hom =
          (show prodList R ⟶ prodList R from E) := by
      show ((λ_ (prodList R)).inv ≫ (𝟙 (𝟙_ C)) ▷ prodList R) ≫ (𝟙 (𝟙_ C) ⊗ₘ E) ≫
        (𝟙 (𝟙_ C)) ▷ prodList R ≫ (λ_ (prodList R)).hom = _
      simp
    exact cast (congrArg₂ (AbsorbsBelow ev Ψ) e₁.symm e₂.symm) (h.postcomp ev (λ_ Z).inv)
  | g + 1 => by
    have h' := ((absorbsBelow_rows h g).cons η ev hpair).postcomp ev
      (α_ (s ⊗ s') (arcsObj s s' g) Z).inv
    have key : ∀ {A A' D D' P : C} (x : s ⊗ s' ⟶ s ⊗ s') (y : A ⟶ A') (z : D ⟶ D')
        (j : A ⊗ D ≅ P),
        ((α_ s s' P).inv ≫ (x ⊗ₘ (j.inv ≫ (y ⊗ₘ z)))) ≫ (α_ (s ⊗ s') A' D').inv =
          (α_ (s ⊗ s') A D ≪≫ whiskerLeftIso (s ⊗ s') j ≪≫ α_ s s' P).inv ≫
            ((x ⊗ₘ y) ⊗ₘ z) := by
      intros A A' D D' P x y z j
      rw [tensor_pre x, associator_tensor x]
      simp
    have key' : ∀ {A D P : C} (x : s ⊗ s' ⟶ s ⊗ s') (y : A ⟶ A) (z : D ⟶ D) (j : A ⊗ D ≅ P),
        (α_ s s' P).inv ≫ (x ⊗ₘ (j.inv ≫ (y ⊗ₘ z) ≫ j.hom)) ≫ (α_ s s' P).hom =
          (α_ (s ⊗ s') A D ≪≫ whiskerLeftIso (s ⊗ s') j ≪≫ α_ s s' P).inv ≫
            ((x ⊗ₘ y) ⊗ₘ z) ≫
              (α_ (s ⊗ s') A D ≪≫ whiskerLeftIso (s ⊗ s') j ≪≫ α_ s s' P).hom := by
      intros A D P x y z j
      rw [tensor_mid x, associator_tensor x]
      simp
    rw [legsJoin_succ]
    unfold AbsorbsBelow at h' ⊢
    erw [key, key'] at h'
    exact h'

/-- Two rows of arcs as one row of the bands of their legs. -/
def bandsIso (s s' : C) (g n : ℕ) :
    arcsObj s s' g ⊗ arcsObj s s' n ≅ prodList (legsList s s' g ++ legsList s s' n) :=
  whiskerLeftIso (arcsObj s s' g) (legsIso s s' n).symm ≪≫ legsJoin s s' g (legsList s s' n)

omit [MonoidalCategory C] [BraidedCategory C] [Category.{v} C] in
/-- The legs of two rows of arcs. -/
theorem length_legsList_append (s s' : C) (g n : ℕ) :
    (legsList s s' g ++ legsList s s' n).length = 2 * g + 2 * n := by
  simp [length_legsList]

/-- A pure braid of the legs of two rows of arcs, on the rows. -/
def bandsMap {g n : ℕ} (x : ↥(PureBraidGroup (2 * g + 2 * n))) :
    arcsObj s s' g ⊗ arcsObj s s' n ⟶ arcsObj s s' g ⊗ arcsObj s s' n :=
  (bandsIso s s' g n).hom ≫
    braidMap (legsList s s' g ++ legsList s s' n) (length_legsList_append s s' g n) x ≫
      (bandsIso s s' g n).inv

include hpair in
/-- A pure braid is an event family in each of its bands. -/
theorem isEventFamilyEach_braid {m : ℕ} (x : ↥(PureBraidGroup m)) :
    ∃ F : ∀ P : List C, prodList P ⟶ prodList P,
      (∀ (P : List C) (hP : P.length = m), F P = braidMap P hP x) ∧
        IsEventFamilyEach Ψ m fun P : List C => 𝟙_ C ◁ F P := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨v, rfl⟩ : ∃ v, BraidGroup.mk m (FreeGroup.mk v) = x := by
    obtain ⟨q, rfl⟩ := BraidGroup.mk_surjective m x
    exact ⟨q.toWord, by rw [FreeGroup.mk_toWord]⟩
  exact ⟨wordMap (positions v), fun P hP => (bandsHom_mk P hP v hx).symm,
    isEventFamilyEach_wordMap η ev hpair _
      (permuteBy_positions_of_mem hx List.length_range)⟩

include hpair in
/-- Under clasped rows a braid absorbs clasps and hooks above it. -/
theorem slotEq_bandsMap_above {g n : ℕ} (x : ↥(PureBraidGroup (2 * g + 2 * n))) :
    SlotEq Ψ ((claspMany η ev g ⊗ₘ claspMany η ev n) ≫ bandsMap x ≫
        (tensorMany (claspArcs η ev ≫ bandGadget η ev) g ⊗ₘ
          tensorMany (claspArcs η ev ≫ bandGadget η ev) n))
      ((claspMany η ev g ⊗ₘ claspMany η ev n) ≫ bandsMap x) := by
  have hK := absorbsAbove_rows η ev hpair (absorbsAbove_row η ev hpair n) g
  obtain ⟨F, hF, hFam⟩ := isEventFamilyEach_braid η ev hpair x
  have hL := length_legsList_append s s' g n
  have h := hK.slotEq_family η ev hpair
    (F := fun P => 𝟙_ C ◁ F P) (hL.symm ▸ hFam)
  rw [hF _ hL] at h
  have key : ∀ {A P : C} (K : A ⟶ P) (f E : P ⟶ P),
      SlotEq Ψ (𝟙_ C ◁ K ≫ 𝟙_ C ◁ f ≫ 𝟙_ C ◁ E) (𝟙_ C ◁ K ≫ 𝟙_ C ◁ f) →
        SlotEq Ψ (K ≫ f ≫ E) (K ≫ f) := fun K f E hh =>
    (SlotEq.of_eq (by simp)).trans (((hh.comp_left (λ_ _).inv).comp_right (λ_ _).hom).trans
      (.of_eq (by simp)))
  refine (SlotEq.of_eq ?_).trans (((key _ _ _ h).comp_right (bandsIso s s' g n).inv).trans
    (.of_eq ?_))
  · simp [bandsMap, bandsIso, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom_assoc,
      ← id_tensorHom]
  · simp [bandsMap, bandsIso, tensorHom_comp_tensorHom_assoc,
      ← id_tensorHom]

include hpair in
/-- Under a clasped row and caps a braid absorbs hooks and clasps of the row below it. -/
theorem slotEq_bandsMap_below {g n : ℕ} (x : ↥(PureBraidGroup (2 * g + 2 * n)))
    (k : arcsObj s s' n ⟶ 𝟙_ C) :
    SlotEq Ψ (tensorMany (bandGadget η ev ≫ claspArcs η ev) g ▷ arcsObj s s' n ≫ bandsMap x ≫
        (claspMany η ev g ⊗ₘ k))
      (bandsMap x ≫ (claspMany η ev g ⊗ₘ k)) := by
  have hK := absorbsBelow_rows η ev hpair
    (absorbsBelow_id ev (L := legsList s s' n) (Ψ := Ψ) ((legsIso s s' n).hom ≫ k)) g
  obtain ⟨F, hF, hFam⟩ := isEventFamilyEach_braid η ev hpair x
  have hL := length_legsList_append s s' g n
  have h := hK.slotEq_family η ev hpair
    (F := fun P => 𝟙_ C ◁ F P) (hL.symm ▸ hFam)
  rw [hF _ hL] at h
  have key : ∀ {P Q : C} (E f : P ⟶ P) (K : P ⟶ Q),
      SlotEq Ψ (𝟙_ C ◁ E ≫ 𝟙_ C ◁ f ≫ 𝟙_ C ◁ K) (𝟙_ C ◁ f ≫ 𝟙_ C ◁ K) →
        SlotEq Ψ (E ≫ f ≫ K) (f ≫ K) := fun E f K hh =>
    (SlotEq.of_eq (by simp)).trans (((hh.comp_left (λ_ _).inv).comp_right (λ_ _).hom).trans
      (.of_eq (by simp)))
  refine (SlotEq.of_eq ?_).trans (((key _ _ _ h).comp_left (bandsIso s s' g n).hom).trans
    (.of_eq ?_))
  · simp [bandsMap, bandsIso, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom_assoc,
      ← id_tensorHom, ← tensorHom_id]
  · simp [bandsMap, bandsIso, tensorHom_comp_tensorHom,
      ← id_tensorHom]

omit [BraidedCategory C] in
/-- The algebra of a cut, from what the rows absorb. -/
private theorem cut_of_absorbs [BraidedCategory C] {A B : C} {T G : A ⟶ A} {Tn Gn : B ⟶ B}
    {bB bT : A ⊗ B ⟶ A ⊗ B}
    (h₁ : SlotEq Ψ ((T ⊗ₘ Tn) ≫ bB) ((T ⊗ₘ Tn) ≫ bB ≫ ((G ≫ T) ⊗ₘ (Gn ≫ Tn))))
    (h₂ : SlotEq Ψ (T ⊗ₘ Tn) ((T ≫ G ≫ T) ⊗ₘ (Tn ≫ Gn ≫ Tn)))
    {k : B ⟶ 𝟙_ C} (h₃ : SlotEq Ψ (bT ≫ (T ⊗ₘ k)) ((T ≫ G) ▷ B ≫ bT ≫ (T ⊗ₘ k)))
    (q : 𝟙_ C ⟶ B) (V : A ⟶ A) :
    SlotEq Ψ
      (T ≫ ((ρ_ A).inv ≫ A ◁ (q ≫ Tn) ≫ bB ≫ V ▷ B ≫ bT ≫ A ◁ k ≫ (ρ_ A).hom) ≫ T ≫ G)
      (((ρ_ A).inv ≫ A ◁ q) ≫ (T ⊗ₘ Tn) ≫ (bB ≫ (G ⊗ₘ Gn)) ≫ (T ⊗ₘ Tn) ≫
        ((G ≫ T ≫ V) ⊗ₘ Gn) ≫ (T ⊗ₘ Tn) ≫ (G ▷ B ≫ bT ≫ A ◁ k ≫ (ρ_ A).hom) ≫ T ≫ G) := by
  have hY : ∀ {W : C} (f : A ⊗ B ⟶ A ⊗ B) (r : A ⟶ W), f ≫ A ◁ k ≫ (ρ_ A).hom ≫ T ≫ r =
      f ≫ (T ⊗ₘ k) ≫ (ρ_ A).hom ≫ r := fun f r => by
    rw [MonoidalCategory.tensorHom_def' T k]
    simp
  have hP : T ≫ (ρ_ A).inv ≫ A ◁ q ≫ A ◁ Tn = (ρ_ A).inv ≫ A ◁ q ≫ (T ⊗ₘ Tn) := by
    rw [MonoidalCategory.tensorHom_def T Tn, rightUnitor_inv_naturality_assoc,
      ← whisker_exchange_assoc]
  refine (SlotEq.of_eq ?_).trans (((h₁.comp_right (V ▷ B ≫ bT ≫ (T ⊗ₘ k) ≫
    (ρ_ A).hom ≫ G)).comp_left ((ρ_ A).inv ≫ A ◁ q)).trans ?_)
  · simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, hY, reassoc_of% hP]
  refine (SlotEq.of_eq ?_).trans (((((h₂.comp_right (V ▷ B ≫ bT ≫ (T ⊗ₘ k) ≫
    (ρ_ A).hom ≫ G)).comp_left (G ⊗ₘ Gn)).comp_left bB).comp_left (T ⊗ₘ Tn)).comp_left
      ((ρ_ A).inv ≫ A ◁ q) |>.trans ?_)
  · simp only [Category.assoc, tensorHom_comp_tensorHom_assoc]
  refine (SlotEq.of_eq ?_).trans ((((((h₃.comp_right ((ρ_ A).hom ≫ G)).comp_left
    ((T ≫ G ≫ T ≫ V) ⊗ₘ (Tn ≫ Gn ≫ Tn))).comp_left (G ⊗ₘ Gn)).comp_left bB).comp_left
      (T ⊗ₘ Tn)).comp_left ((ρ_ A).inv ≫ A ◁ q) |>.trans (.of_eq ?_))
  · simp only [← tensorHom_id, Category.assoc, tensorHom_comp_tensorHom_assoc, Category.comp_id]
  · simp only [Category.assoc, hY]
    simp only [← tensorHom_id, Category.assoc, tensorHom_comp_tensorHom_assoc, Category.comp_id]

include hpair in
/-- **Rows of clasps cut the product.**  A morphism `V` of the ends between braids of the ends and
the leaves stands between a row of hooks with a clasp and clasps. -/
theorem slotEq_cut_product {g n : ℕ} (xB xT : ↥(PureBraidGroup (2 * g + 2 * n)))
    (q : 𝟙_ C ⟶ arcsObj s s' n) (V : arcsObj s s' g ⟶ arcsObj s s' g)
    (k : arcsObj s s' n ⟶ 𝟙_ C) :
    SlotEq Ψ
      (claspMany η ev g ≫ ((ρ_ (arcsObj s s' g)).inv ≫
          arcsObj s s' g ◁ (q ≫ claspMany η ev n) ≫ bandsMap xB ≫ V ▷ arcsObj s s' n ≫
            bandsMap xT ≫ arcsObj s s' g ◁ k ≫ (ρ_ (arcsObj s s' g)).hom) ≫
        claspMany η ev g ≫ tensorMany (bandGadget η ev) g)
      (((ρ_ (arcsObj s s' g)).inv ≫ arcsObj s s' g ◁ q) ≫
        (claspMany η ev g ⊗ₘ claspMany η ev n) ≫
        (bandsMap xB ≫ (tensorMany (bandGadget η ev) g ⊗ₘ tensorMany (bandGadget η ev) n)) ≫
        (claspMany η ev g ⊗ₘ claspMany η ev n) ≫
        ((tensorMany (bandGadget η ev) g ≫ claspMany η ev g ≫ V) ⊗ₘ
          tensorMany (bandGadget η ev) n) ≫
        (claspMany η ev g ⊗ₘ claspMany η ev n) ≫
        (tensorMany (bandGadget η ev) g ▷ arcsObj s s' n ≫ bandsMap xT ≫
          arcsObj s s' g ◁ k ≫ (ρ_ (arcsObj s s' g)).hom) ≫
        claspMany η ev g ≫ tensorMany (bandGadget η ev) g) := by
  have hc : ∀ m, SlotEq Ψ (tensorMany (claspArcs η ev ≫ bandGadget η ev) m)
      (tensorMany (bandGadget η ev) m ≫ claspMany η ev m) := fun m => by
    rw [claspMany_eq_tensorMany, tensorMany_comp]
    exact (gadget_claspArcs η ev hpair).symm.tensorMany m
  have ht : ∀ m, SlotEq Ψ (claspMany η ev m)
      (claspMany η ev m ≫ tensorMany (bandGadget η ev) m ≫ claspMany η ev m) := fun m => by
    rw [claspMany_eq_tensorMany, tensorMany_comp, tensorMany_comp]
    exact (claspArcs_gadget_claspArcs η ev hpair).symm.tensorMany m
  have h₁ := (slotEq_bandsMap_above η ev hpair xB).symm.trans
    ((((hc g).tensorHom (hc n)).comp_left (bandsMap xB)).comp_left
      (claspMany η ev g ⊗ₘ claspMany η ev n))
  have h₃ : SlotEq Ψ (bandsMap xT ≫ (claspMany η ev g ⊗ₘ k))
      ((claspMany η ev g ≫ tensorMany (bandGadget η ev) g) ▷ arcsObj s s' n ≫ bandsMap xT ≫
        (claspMany η ev g ⊗ₘ k)) := by
    refine (slotEq_bandsMap_below η ev hpair xT k).symm.trans
      ((SlotEq.whiskerRight ?_ (arcsObj s s' n)).comp_right _)
    rw [claspMany_eq_tensorMany, tensorMany_comp]
    exact (gadget_claspArcs η ev hpair).tensorMany g
  exact cut_of_absorbs h₁ ((ht g).tensorHom (ht n)) h₃ q V

end FiniteTypeFoundations.LinkedRings

end
