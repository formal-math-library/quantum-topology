/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rim.Weight

/-!
# The weight of a coupon in more degrees

The labels of finitely many degrees are among those of any larger finite set of degrees.  Vectors,
covectors and mates of rows are computed label by label, and the projection of an induced object
onto the block at a cut only needs the labels of the degree of that cut.  So the pairing at a coupon
is the same in every finite set that has the degrees at the coupon, and the factor of a coupon can
be computed in any of them.

## Main definitions

* `FieldTheoryResults.CouponRows.Cell.map`: a cell with its labels renamed.

## Main results

* `FieldTheoryResults.CouponRows.cutPi_map`: the projection at a cut among more labels.
* `FieldTheoryResults.CouponRows.segPairing_map`: the weight of a coupon among more labels.
* `FurtherProofs.HQFTComparison.couponPairing_mono`: the pairing at a coupon in more degrees.
* `FurtherProofs.HQFTComparison.couponFactor_eq`: the factor of a coupon in any such degrees.
-/

open Set CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open DefectTQFT DefectTQFT.TetraSystem

universe w w' v' v u u' u₁ v₁

noncomputable section

namespace FieldTheoryResults.CouponRows

open CenterInduction TensorCat.Grading.GCentre StateSum TensorNetwork FieldTheoryResults.SurgeryHQFT
open DefectTQFT.SurgeryHQFT

/-- A cell with its labels renamed. -/
def Cell.map {J J' I₀ : Type*} (e : J → J') (y : Cell J I₀) : Cell J' I₀ :=
  ⟨e y.upLeft, e y.downLeft, e y.upRight, e y.cut, e y.side, y.state⟩

variable {k : Type u'} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} {J J' : Type*} (e : J → J')
  (S T : J' → C) (D : ∀ j, TraceDual tr (S j) (T j)) {I₀ : Type*}
  (B : ∀ a b c : J', I₀ → (S b ⟶ S a ⊗ S c)) (B' : ∀ a b c : J', I₀ → (S a ⊗ S c ⟶ S b))
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  {G : Type w} [Group G] [DecidableEq G] {γ : Grading G C} {n : G → ℕ} {R : ∀ g, Fin (n g) → C}
  (hR : ∀ g, γ.IsRepresentativeSimples k g (R g))
  [∀ g V, HasBiproduct (summand (R g) (duals (R g)) V)] {deg : J' → G}
  (hS : ∀ j, γ.component (deg j) (S j)) {ι : Type} (hi lo : ι → J)

omit [MonoidalPreadditive C] [PivotalCategoryB C] [DecidableEq G] in
/-- The objects of the slits of a row of renamed labels. -/
theorem slotsObj_map : ∀ (r : List (G × ι)) (X : C),
    slotsObj S T R (dualRow (fun c => e (hi c)) (fun c => e (lo c)) r) X =
      slotsObj (fun j => S (e j)) (fun j => T (e j)) R (dualRow hi lo r) X
  | [], _ => rfl
  | s :: r, X => congrArg
    (· ⊗ cutObj S T R (dualSlit (fun c => e (hi c)) (fun c => e (lo c)) s)) (slotsObj_map r X)

omit [MonoidalPreadditive C] [PivotalCategoryB C] [DecidableEq G] in
/-- The end beside the slits of a row of renamed labels. -/
theorem slotsObjIso_map : ∀ (r : List (G × ι)) (X : C),
    slotsObjIso R S T (dualRow (fun c => e (hi c)) (fun c => e (lo c)) r) X ≍
      slotsObjIso R (fun j => S (e j)) (fun j => T (e j)) (dualRow hi lo r) X
  | [], _ => HEq.rfl
  | s :: r, X => by
    have key : ∀ {A A' P P' : C} (W : C) (i : A ≅ X ⊗ P) (i' : A' ≅ X ⊗ P'), A = A' → P = P' →
        i ≍ i' →
        (whiskerRightIso i W ≪≫ α_ X P W : A ⊗ W ≅ X ⊗ (P ⊗ W)) ≍
          (whiskerRightIso i' W ≪≫ α_ X P' W : A' ⊗ W ≅ X ⊗ (P' ⊗ W)) := by
      rintro A _ P _ W i i' rfl rfl h
      cases h
      rfl
    exact key _ _ _ (slotsObj_map e S T hi lo r X) (slotsObj_map e S T hi lo r (𝟙_ C))
      (slotsObjIso_map r X)

omit [MonoidalPreadditive C] [PivotalCategoryB C] [DecidableEq G] in
/-- A morphism of slits beside the end, among renamed labels. -/
theorem slotsHom_map (r r' : List (G × ι))
    {m' : slotsObj S T R (dualRow (fun c => e (hi c)) (fun c => e (lo c)) r) (𝟙_ C) ⟶
      slotsObj S T R (dualRow (fun c => e (hi c)) (fun c => e (lo c)) r') (𝟙_ C)}
    {m : slotsObj (fun j => S (e j)) (fun j => T (e j)) R (dualRow hi lo r) (𝟙_ C) ⟶
      slotsObj (fun j => S (e j)) (fun j => T (e j)) R (dualRow hi lo r') (𝟙_ C)}
    (hm : m' ≍ m) (X : C) :
    slotsHom R S T m' X ≍ slotsHom R (fun j => S (e j)) (fun j => T (e j)) m X := by
  have key : ∀ {A A' B B' P P' Q Q' : C} (i : A ≅ X ⊗ P) (i' : A' ≅ X ⊗ P') (j : B ≅ X ⊗ Q)
      (j' : B' ≅ X ⊗ Q') (f : P ⟶ Q) (f' : P' ⟶ Q'), A = A' → B = B' → P = P' → Q = Q' →
      i ≍ i' → j ≍ j' → f ≍ f' → (i.hom ≫ X ◁ f ≫ j.inv) ≍ (i'.hom ≫ X ◁ f' ≫ j'.inv) := by
    rintro A _ B _ P _ Q _ i i' j j' f f' rfl rfl rfl rfl h h' h''
    cases h
    cases h'
    cases h''
    rfl
  exact key _ _ _ _ _ _ (slotsObj_map e S T hi lo r X) (slotsObj_map e S T hi lo r' X)
    (slotsObj_map e S T hi lo r _) (slotsObj_map e S T hi lo r' _)
    (slotsObjIso_map e S T hi lo r X) (slotsObjIso_map e S T hi lo r' X) hm

omit [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C] in
/-- The vectors of cells of renamed labels. -/
theorem cellsVector_map : ∀ (r : List (G × ι)) (v : J) (l : List (Cell J I₀)) {X : C}
    (f : ∀ j, S j ⟶ X),
    cellsVector S T D B B' hR hS (dualRow (fun c => e (hi c)) (fun c => e (lo c)) r) (e v)
        (l.map (Cell.map e)) f ≍
      cellsVector (fun j => S (e j)) (fun j => T (e j)) (fun j => D (e j))
        (fun a b c => B (e a) (e b) (e c)) (fun a b c => B' (e a) (e b) (e c)) hR
        (deg := fun j => deg (e j)) (fun j => hS (e j)) (dualRow hi lo r) v l fun j => f (e j)
  | [], _, [], _, _ => HEq.rfl
  | [], _, _ :: _, _, _ => HEq.rfl
  | s :: r, v, [], X, f => by
    have key : ∀ {P A A' : C}, A = A' → (0 : P ⟶ A) ≍ (0 : P ⟶ A') := by
      rintro P A _ rfl
      rfl
    exact key (slotsObj_map e S T hi lo (s :: r) X)
  | s :: r, v, y :: l, X, f => by
    have key : ∀ {A A' P Q W : C} (g : P ⟶ Q ⊗ W) (h : Q ⟶ A) (h' : Q ⟶ A'), A = A' → h ≍ h' →
        g ≫ h ▷ W ≍ g ≫ h' ▷ W := by
      rintro A _ P Q W g h h' rfl hh
      cases hh
      rfl
    exact key _ _ _ (slotsObj_map e S T hi lo r X) (cellsVector_map r y.side l f)

variable [Fintype J] [Fintype J'] [DecidableEq J] [DecidableEq J']

omit [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C] [DecidableEq J]
  [DecidableEq J'] in
/-- The covectors of cells of renamed labels, when the projections at their cuts agree. -/
theorem cellsCovector_map : ∀ (r : List (G × ι)) (v : J) (l : List (Cell J I₀)) {X : C}
    (f : ∀ j, X ⟶ S j),
    (∀ s ∈ r, ∀ j,
      cutPi S T D hR hS (dualSlit (fun c => e (hi c)) (fun c => e (lo c)) s) (e j) =
        cutPi (fun j => S (e j)) (fun j => T (e j)) (fun j => D (e j)) hR
          (deg := fun j => deg (e j)) (fun j => hS (e j)) (dualSlit hi lo s) j) →
    cellsCovector S T D B B' hR hS (dualRow (fun c => e (hi c)) (fun c => e (lo c)) r) (e v)
        (l.map (Cell.map e)) f ≍
      cellsCovector (fun j => S (e j)) (fun j => T (e j)) (fun j => D (e j))
        (fun a b c => B (e a) (e b) (e c)) (fun a b c => B' (e a) (e b) (e c)) hR
        (deg := fun j => deg (e j)) (fun j => hS (e j)) (dualRow hi lo r) v l fun j => f (e j)
  | [], _, [], _, _, _ => HEq.rfl
  | [], _, _ :: _, _, _, _ => HEq.rfl
  | s :: r, v, [], X, f, _ => by
    have key : ∀ {P A A' : C}, A = A' → (0 : A ⟶ P) ≍ (0 : A' ⟶ P) := by
      rintro P A _ rfl
      rfl
    exact key (slotsObj_map e S T hi lo (s :: r) X)
  | s :: r, v, y :: l, X, f, h => by
    have key : ∀ {A A' P Q W : C} (g g' : Q ⊗ W ⟶ P) (h : A ⟶ Q) (h' : A' ⟶ Q), A = A' →
        h ≍ h' → g = g' → h ▷ W ≫ g ≍ h' ▷ W ≫ g' := by
      rintro A _ P Q W g g' h h' rfl hh rfl
      cases hh
      rfl
    refine key _ _ _ _ (slotsObj_map e S T hi lo r X)
      (cellsCovector_map r y.side l f fun t ht => h t (List.mem_cons_of_mem _ ht)) ?_
    simp only [cellCovector, Cell.map]
    rw [h s List.mem_cons_self y.cut]
    rfl

omit [MonoidalCategory C] [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C]
  [Fintype J] [Fintype J'] in
/-- The identity at one side, among renamed labels. -/
theorem endTo_map (he : Function.Injective e) (t : J) :
    (fun j => endTo S (e t) (e j)) = endTo (fun j => S (e j)) t := by
  funext j
  by_cases h : j = t
  · subst h
    simp [endTo]
  · simp [endTo, h, he.ne h]

omit [MonoidalCategory C] [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C]
  [Fintype J] [Fintype J'] in
/-- The identity at one side the other way, among renamed labels. -/
theorem fromSide_map (he : Function.Injective e) (t : J) :
    (fun j => fromSide S (e t) (e j)) = fromSide (fun j => S (e j)) t := by
  funext j
  by_cases h : t = j
  · subst h
    simp [fromSide]
  · simp [fromSide, h, he.ne h]

omit [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C] in
/-- **The weight of a coupon among more labels.** -/
theorem segPairing_map (he : Function.Injective e) {M : ℕ}
    (inputs outputs : Fin M → List (G × ι)) (shift : Fin M → G)
    (mc' : ∀ c, slotsObj S T R (dualRow (fun a => e (hi a)) (fun a => e (lo a))
        ((outputs c).map (moveLabel (shift c)))) (𝟙_ C) ⟶
      slotsObj S T R (dualRow (fun a => e (hi a)) (fun a => e (lo a))
        ((inputs c).map (moveLabel (shift c)))) (𝟙_ C))
    (mc : ∀ c, slotsObj (fun j => S (e j)) (fun j => T (e j)) R
        (dualRow hi lo ((outputs c).map (moveLabel (shift c)))) (𝟙_ C) ⟶
      slotsObj (fun j => S (e j)) (fun j => T (e j)) R
        (dualRow hi lo ((inputs c).map (moveLabel (shift c)))) (𝟙_ C))
    (c : Fin M) (hmc : mc' c ≍ mc c)
    (hpi : ∀ s ∈ (inputs c).map (moveLabel (shift c)), ∀ j,
      cutPi S T D hR hS (dualSlit (fun c => e (hi c)) (fun c => e (lo c)) s) (e j) =
        cutPi (fun j => S (e j)) (fun j => T (e j)) (fun j => D (e j)) hR
          (deg := fun j => deg (e j)) (fun j => hS (e j)) (dualSlit hi lo s) j)
    (v t : J) (l l' : List (Cell J I₀)) :
    segPairing S T D B B' hR hS (fun a => e (hi a)) (fun a => e (lo a)) inputs outputs shift mc'
        c (e v) (e t) (l.map (Cell.map e)) (l'.map (Cell.map e)) =
      segPairing (fun j => S (e j)) (fun j => T (e j)) (fun j => D (e j))
        (fun a b c => B (e a) (e b) (e c)) (fun a b c => B' (e a) (e b) (e c)) hR
        (deg := fun j => deg (e j)) (fun j => hS (e j)) hi lo inputs outputs shift mc c v t
        l l' := by
  simp only [segPairing, segWeight, Linear.rightComp_apply]
  refine congrArg (tr (S (e v))) (eq_of_heq (heq_comp rfl ?_ rfl
    (heq_comp rfl ?_ ?_ ?_ ?_) ?_))
  · exact slotsObj_map e S T hi lo _ _
  · exact slotsObj_map e S T hi lo _ _
  · exact slotsObj_map e S T hi lo _ _
  · exact (cellsVector_map e S T D B B' hR hS hi lo _ v l _).trans
      (by rw [endTo_map e S he])
  · exact slotsHom_map e S T hi lo _ _ hmc _
  · exact (cellsCovector_map e S T D B B' hR hS hi lo _ v l' _ hpi).trans
      (by rw [fromSide_map e S he])

omit [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C] [DecidableEq J]
  [DecidableEq J'] in
/-- **The projection at a cut among more labels.** -/
theorem cutPi_map (he : Function.Injective e) (s : G × ι)
    (h : IsResolution (Finset.univ.filter fun j => deg (e j) = s.1⁻¹) fun j =>
      cutIota (fun j => S (e j)) (fun j => T (e j)) (fun j => D (e j)) hR
        (deg := fun j => deg (e j)) (fun j => hS (e j)) (dualSlit hi lo s) j)
    (h' : IsResolution (Finset.univ.filter fun j => deg j = s.1⁻¹) fun j =>
      cutIota S T D hR hS (dualSlit (fun c => e (hi c)) (fun c => e (lo c)) s) j) (j : J) :
    cutPi S T D hR hS (dualSlit (fun c => e (hi c)) (fun c => e (lo c)) s) (e j) =
      cutPi (fun j => S (e j)) (fun j => T (e j)) (fun j => D (e j)) hR
        (deg := fun j => deg (e j)) (fun j => hS (e j)) (dualSlit hi lo s) j := by
  classical
  by_cases hj : deg (e j) = s.1⁻¹
  swap
  · simp only [cutPi, dualSlit, if_neg hj, dite_eq_ite, ite_self]
  simp only [cutPi, dualSlit, dif_pos h, dif_pos h', if_pos hj]
  have key : ∀ {Y Z : C} (p : Y ⟶ Z) {P : J → C} (q : ∀ i, Y ⟶ P i) (φ : ∀ i, P i ⟶ Y)
      (a : Finset J), ∑ i ∈ a, q i ≫ φ i = 𝟙 Y → p = ∑ i ∈ a, q i ≫ φ i ≫ p := by
    intro Y Z p P q φ a hs
    calc p = (∑ i ∈ a, q i ≫ φ i) ≫ p := by rw [hs, Category.id_comp]
      _ = _ := by simp [Preadditive.sum_comp]
  refine (key _ _ _ _ h.choose_spec.2.2).trans ?_
  rw [Finset.sum_eq_single j (fun i hi hij => ?_) (by simp [hj])]
  · exact (congrArg (_ ≫ ·) (h'.choose_spec.1 (e j) (by simp [hj]))).trans (Category.comp_id _)
  · exact (congrArg (_ ≫ ·) (h'.choose_spec.2.1 (e i) (by simpa using hi) (e j) (by simp [hj])
      (he.ne hij))).trans comp_zero

end FieldTheoryResults.CouponRows

namespace DefectTQFT.SurgeryHQFT

open CenterInduction Pivotal StateSum TensorCat.Grading TensorCat.Grading.GCentre

/-- Mates for pairings with equal duals. -/
theorem rightMate_heq {D : Type*} [Category D] [MonoidalCategory D] {A A₁ A₂ B B₁ B₂ : D}
    (P₁ : ExactPairing A A₁) (P₂ : ExactPairing A A₂) (Q₁ : ExactPairing B B₁)
    (Q₂ : ExactPairing B B₂) (hA : A₁ = A₂) (hB : B₁ = B₂) (hP : P₁ ≍ P₂) (hQ : Q₁ ≍ Q₂)
    (f : A ⟶ B) :
    (letI := P₁; letI := Q₁; rightMate A A₁ B B₁ f) ≍
      (letI := P₂; letI := Q₂; rightMate A A₂ B B₂ f) := by
  subst hA
  subst hB
  cases hP
  cases hQ
  rfl

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable {k : Type u'} [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsIdempotentComplete C] {G : Type w} [Group G] {γ : Grading G C}
  {n : G → ℕ} {R : ∀ g, Fin (n g) → C} (hR : ∀ g, γ.IsRepresentativeSimples k g (R g))
  [∀ g V, HasBiproduct (summand (R g) (duals (R g)) V)] (an : ∀ g, Anchor k γ g)
  (cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A) {J J' : Type*} (e : J → J') {S T : J' → C}
  {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} (D : ∀ j, TraceDual tr (S j) (T j)) {ι : Type}
  (hi lo : ι → J) {w : ∀ g, Fin (n g) → k} (hw0 : ∀ g i, w g i ≠ 0)

/-- The pairing of a surgery row with the slits of renamed labels. -/
theorem rowPairing_map : ∀ r : List (G × ι),
    rowPairing hR an cr D (fun c => e (hi c)) (fun c => e (lo c)) hw0 r ≍
      rowPairing hR an cr (fun j => D (e j)) hi lo hw0 r
  | [] => HEq.rfl
  | s :: r => by
    have key : ∀ {A A' B B₁ B₂ : C} (P : ExactPairing A A') (Q₁ : ExactPairing B B₁)
        (Q₂ : ExactPairing B B₂), B₁ = B₂ → Q₁ ≍ Q₂ →
        (letI := P; letI := Q₁; (inferInstance : ExactPairing (A ⊗ B) (B₁ ⊗ A'))) ≍
          (letI := P; letI := Q₂; (inferInstance : ExactPairing (A ⊗ B) (B₂ ⊗ A'))) := by
      rintro A A' B B₁ _ P Q₁ Q₂ rfl h
      cases h
      rfl
    exact key (strandPairing hR an cr D (fun c => e (hi c)) (fun c => e (lo c)) hw0 s) _ _
      (FieldTheoryResults.CouponRows.slotsObj_map e S T hi lo r (𝟙_ C)) (rowPairing_map r)

end DefectTQFT.SurgeryHQFT

namespace FurtherProofs.HQFTComparison

open FieldTheoryResults.RimSystem FieldTheoryResults.SurgeryHQFT HQFTExterior FieldTheoryResults.CutExterior FieldTheoryResults.CouponRows
open HQFT HQFT.StateSum TensorCat.Grading TensorCat.Grading.GCentre DefectTQFT.SurgeryHQFT
open CenterInduction Pivotal CategoryTheory.Semisimple
open CategoryTheory.PivotalCategoryB (scalarDim categoryDim)
open _root_.StateSum (slotsObj scalarTraceForm)

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} (hγ : γ.IsGFusion k) (R : Reps k γ)
  [IsIdempotentComplete C]
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  {cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A} {φ : FundamentalGroup.Concat X x ≃* G}
  (dec : ∀ (a : G) (A : γ.GCentre),
    (Crossing.structure' hγ.anchor cr).grading.component a A → ColourSplit R a A)
  {P : Filling (Crossing.structure' hγ.anchor cr) φ} (κ : Choices hγ R dec P)

/-- The labels of finitely many degrees among those of more. -/
def mapLabel {F F' : Finset G} (h : F ⊆ F') (j : R.FinLabel F) : R.FinLabel F' :=
  ⟨⟨j.1.1, h j.1.2⟩, j.2⟩

omit [IsIdempotentComplete C]
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)] in
/-- Labels of fewer degrees are among those of more injectively. -/
theorem mapLabel_injective {F F' : Finset G} (h : F ⊆ F') :
    Function.Injective (mapLabel R h) := by
  rintro ⟨⟨g, hg⟩, i⟩ ⟨⟨g', hg'⟩, i'⟩ he
  simp only [mapLabel, Sigma.mk.injEq, Subtype.mk.injEq] at he
  obtain ⟨rfl, he⟩ := he
  cases he
  rfl

omit [IsIdempotentComplete C]
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)] in
/-- A label of one of the degrees is one label in both finite families. -/
theorem finLabel_of_subset {F F' : Finset G} (h : F ⊆ F') (j₀ : R.FinLabel F)
    (j₀' : R.FinLabel F') {j : R.Label} (hj : j.1 ∈ F) :
    finLabel R F' j₀' j = mapLabel R h (finLabel R F j₀ j) := by
  simp only [finLabel, dif_pos hj, dif_pos (h hj)]
  rfl

/-- The action of a coupon on the slits is the same in more degrees. -/
theorem couponMate_mono {F F' : Finset G} (h : F ⊆ F')
    (hF : ∀ a, (upperAt hγ R dec P κ a).1 ∈ F ∧ (lowerAt hγ R dec P κ a).1 ∈ F)
    (c : Fin P.graph.coupons) :
    couponMate hγ R dec P κ F' (fun a => ⟨h (hF a).1, h (hF a).2⟩) c ≍
      couponMate hγ R dec P κ F hF c := by
  refine rightMate_heq _ _ _ _ ?_ ?_ ?_ ?_ _
  · exact slotsObj_map (mapLabel R h) (_root_.StateSum.Graded.label R.S F')
      (fun j => ((_root_.StateSum.Graded.label R.S F' j)ᘁ : C)) (upperIn hγ R dec P κ F hF)
      (lowerIn hγ R dec P κ F hF) _ _
  · exact slotsObj_map (mapLabel R h) (_root_.StateSum.Graded.label R.S F')
      (fun j => ((_root_.StateSum.Graded.label R.S F' j)ᘁ : C)) (upperIn hγ R dec P κ F hF)
      (lowerIn hγ R dec P κ F hF) _ _
  · exact rowPairing_map R.isRepresentative hγ.anchor cr (mapLabel R h)
      (fun j => R.finTraceDual j) (upperIn hγ R dec P κ F hF) (lowerIn hγ R dec P κ F hF)
      (scalarDim_reps_ne_zero hγ R) _
  · exact rowPairing_map R.isRepresentative hγ.anchor cr (mapLabel R h)
      (fun j => R.finTraceDual j) (upperIn hγ R dec P κ F hF) (lowerIn hγ R dec P κ F hF)
      (scalarDim_reps_ne_zero hγ R) _

/-- The cells on a sheet of renamed labels. -/
theorem sheetCells_map {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W) (c : Fin Γ.coupons)
    (b : Bool) {J J' I₀ : Type*} (e : J → J') {χ : W.W → J} {χ' : W.W → J'} (s : W.W → I₀)
    (h : ∀ j m, ∀ l l' : Fin 3, l < l' →
      χ' (cellSide Γ c b j m l l') = e (χ (cellSide Γ c b j m l l'))) :
    sheetCells Γ c b χ' s = (sheetCells Γ c b χ s).map (Cell.map e) := by
  simp only [sheetCells, List.map_ofFn]
  congr 1
  funext j
  simp (disch := decide) only [Function.comp_apply, Cell.map, h]

open scoped Classical in
/-- **The pairing at a coupon is the same in more degrees.** -/
theorem couponPairing_mono {F F' : Finset G} (h : F ⊆ F')
    (hF : ∀ a, (upperAt hγ R dec P κ a).1 ∈ F ∧ (lowerAt hγ R dec P κ a).1 ∈ F)
    (c : Fin P.graph.coupons) (hin : ∀ j, (P.colouring.inElem c j)⁻¹ ∈ F)
    (χ : P.bare.W → R.Label) (s : P.bare.W → ℕ)
    (hχ : ∀ b j m, ∀ l l' : Fin 3, l < l' → (χ (cellSide P.graph c b j m l l')).1 ∈ F)
    (j₀ : R.FinLabel F) (j₀' : R.FinLabel F') :
    couponPairing hγ R dec P κ F' (fun a => ⟨h (hF a).1, h (hF a).2⟩)
        (fun p => finLabel R F' j₀' (χ p)) s c =
      couponPairing hγ R dec P κ F hF (fun p => finLabel R F j₀ (χ p)) s c := by
  have hside := fun b j m l l' hl => finLabel_of_subset R h j₀ j₀' (hχ b j m l l' hl)
  simp only [couponPairing, sheetCells_map P.graph c _ (mapLabel R h)
    (χ := fun p => finLabel R F j₀ (χ p)) (χ' := fun p => finLabel R F' j₀' (χ p)) s
    (hside _), firstSide, lastSide, hside _ _ _ _ _ (by decide : (0 : Fin 3) < 2)]
  refine segPairing_map (mapLabel R h) _ _ _ _ _ _ _
    (upperIn hγ R dec P κ F hF) (lowerIn hγ R dec P κ F hF) (mapLabel_injective R h) _ _ _ _ _ c
    (couponMate_mono hγ R dec κ h hF c) (fun t ht j => ?_) _ _ _ _
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ht
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
  refine cutPi_map (mapLabel R h) _ _ _ _ _ _ _ (mapLabel_injective R h) _ ?_ ?_ j
  · exact _root_.StateSum.isResolution_cutIota (fun j => R.finTraceDual j)
      (_root_.StateSum.Graded.isLabelFamily_label R.isRepresentative F) R.isRepresentative _
      (_root_.StateSum.Graded.covers_label R.isRepresentative F (by simpa [moveLabel] using hin i))
  · exact _root_.StateSum.isResolution_cutIota (fun j => R.finTraceDual j)
      (_root_.StateSum.Graded.isLabelFamily_label R.isRepresentative F') R.isRepresentative _
      (_root_.StateSum.Graded.covers_label R.isRepresentative F'
        (h (by simpa [moveLabel] using hin i)))

/-- **The factor of a coupon in any set of degrees** that has those at the coupon. -/
theorem couponFactor_eq (F : Finset G)
    (hF : ∀ a, (upperAt hγ R dec P κ a).1 ∈ F ∧ (lowerAt hγ R dec P κ a).1 ∈ F)
    (c : Fin P.graph.coupons) (hin : ∀ j, (P.colouring.inElem c j)⁻¹ ∈ F)
    (χ : P.bare.W → R.Label) (s : P.bare.W → ℕ)
    (hχ : ∀ b j m, ∀ l l' : Fin 3, l < l' → (χ (cellSide P.graph c b j m l l')).1 ∈ F)
    (j₀ : R.FinLabel F) :
    couponFactor hγ R dec P κ χ s c =
      couponPairing hγ R dec P κ F hF (fun p => finLabel R F j₀ (χ p)) s c *
        ((sheetCells P.graph c false χ s).map fun y => R.weight y.cut).prod⁻¹ := by
  classical
  have hD := slit_mem_couponDegrees hγ R dec P κ χ c
  refine congrArg (· * _) ?_
  rw [← couponPairing_mono hγ R dec κ
      (Finset.subset_union_left (s₂ := couponDegrees hγ R dec P κ χ c))
    hF c hin χ s hχ j₀ (mapLabel R Finset.subset_union_left j₀)]
  refine (couponPairing_mono hγ R dec κ Finset.subset_union_right hD c (fun j => ?_) χ s
    (fun b i m l l' _ => ?_) _ _).symm
  · exact Finset.mem_union_left _ (by simp)
  · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.2 ⟨(b, i, m, l, l'), Finset.mem_univ _, rfl⟩)))))

end FurtherProofs.HQFTComparison

end
