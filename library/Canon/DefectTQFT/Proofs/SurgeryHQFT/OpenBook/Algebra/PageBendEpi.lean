/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.PageEpi
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.PageCrossing
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookColourTurns

/-!
# The contraction of a page with its near side bent back

With the near side of the rim bent round, the contraction is a morphism out of the objects of the
page alone.  After one flip the near side is taken up by two triangles, whose bent cell splits,
and what follows splits as a contraction.  So the bent contraction is a split epimorphism.

## Main definitions

* `DefectTQFT.BookCells.bend`: a cell with its path bent round.
* `DefectTQFT.BookPage.pageBend`: the bent contraction.

## Main results

* `DefectTQFT.BookPage.isSplitEpi_pageBend`: it splits.
-/

open CategoryTheory MonoidalCategory TensorCat
open CategoryTheory.PivotalCategoryB (leftDualPairing scalarDim pivotalIso)
open DefectTQFT.BookCells DefectTQFT.NeutralBraiding

noncomputable section

universe w w' v u

namespace DefectTQFT.BookCells

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {U U' A B Y Z : C}

/-- A cell with its path bent round to the back of its objects. -/
def bend (η' : 𝟙_ C ⟶ U' ⊗ U) (φ : U ⊗ A ⟶ Y) : A ⟶ U' ⊗ Y :=
  (λ_ A).inv ≫ η' ▷ A ≫ (α_ U' U A).hom ≫ U' ◁ φ

/-- A cell before one further edge. -/
theorem before_one (N : NeutralBraiding C) {U V : List C} (φ : path U ⊗ A ⟶ path V) (hA : N.mem A)
    (t : C) :
    before N φ hA [t] =
      ((Autonomous.appIso (fun x : C => x) U [t]).hom ≫ path U ◁ (ρ_ t).hom) ▷ A ≫
        rightCell N φ hA t ≫ path V ◁ (ρ_ t).inv ≫
          (Autonomous.appIso (fun x : C => x) V [t]).inv := by
  simp only [before, rightCell, path, Autonomous.listObj, β_inv_tensor_right N hA,
    β_inv_unit N hA]
  monoidal

/-- Two coevaluations nested. -/
def nestCoev {a a' b b' : C} (ca : 𝟙_ C ⟶ a' ⊗ a) (cb : 𝟙_ C ⟶ b' ⊗ b) :
    𝟙_ C ⟶ (b' ⊗ a') ⊗ (a ⊗ b) :=
  cb ⊗≫ b' ◁ ca ▷ b ⊗≫ 𝟙 _

theorem bend_comp (η' : 𝟙_ C ⟶ U' ⊗ U) (φ : U ⊗ A ⟶ Y) (g : Y ⟶ Z) :
    bend η' (φ ≫ g) = bend η' φ ≫ U' ◁ g := by
  simp [bend]

/-- What happens to the objects may happen before the bending. -/
theorem bend_whiskerLeft (η' : 𝟙_ C ⟶ U' ⊗ U) (f : B ⟶ A) (φ : U ⊗ A ⟶ Y) :
    bend η' (U ◁ f ≫ φ) = f ≫ bend η' φ := by
  calc _ = 𝟙 _ ⊗≫ (η' ▷ B ≫ (U' ⊗ U) ◁ f) ⊗≫ U' ◁ φ := by simp only [bend]; monoidal
    _ = _ := by rw [← whisker_exchange]; simp only [bend]; monoidal

theorem bend_smul {k : Type w} [Semiring k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
    [MonoidalLinear k C] (η' : 𝟙_ C ⟶ U' ⊗ U) (a : k) (φ : U ⊗ A ⟶ Y) :
    bend η' (a • φ) = a • bend η' φ := by
  simp [bend]

/-- A flip behind a first cell, the first two cells then taken together. -/
theorem whiskerLeft_sweep_flip {k : Type w} [Semiring k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] {A₀ A' B' V V' W Q : C} (χ : U ⊗ A₀ ⟶ V)
    {φ : V ⊗ A ⟶ V'} {ψ : V' ⊗ B ⟶ W} {W' : C} {φ' : V ⊗ A' ⟶ W'} {ψ' : W' ⊗ B' ⟶ W}
    {f : A' ⊗ B' ⟶ A ⊗ B} {a : k} (h : V ◁ f ≫ pairCell φ ψ = a • pairCell φ' ψ')
    (T : W ⊗ Q ⟶ Y) :
    U ◁ (A₀ ◁ couponFront f Q) ≫ sweep χ (A ⊗ (B ⊗ Q)) ≫
        (sweep φ (B ⊗ Q) ≫ sweep ψ Q) ≫ T =
      a • (U ◁ (α_ A₀ A' (B' ⊗ Q)).inv ≫ sweep (pairCell χ φ') (B' ⊗ Q) ≫ sweep ψ' Q ≫ T) := by
  have e := couponFront_sweep h Q
  rw [whiskerLeft_sweep_assoc, ← Category.assoc (V ◁ couponFront f Q), e, Linear.smul_comp,
    Linear.comp_smul, Category.assoc, ← Category.assoc (sweep χ _), sweep_sweep, Category.assoc]

/-- A path renamed. -/
theorem bend_whiskerRight {V : C} (η' : 𝟙_ C ⟶ U' ⊗ U) (i : V ≅ U) (φ : U ⊗ A ⟶ Y) :
    bend (η' ≫ U' ◁ i.inv) (i.hom ▷ A ≫ φ) = bend η' φ := by
  calc _ = 𝟙 _ ⊗≫ η' ▷ A ⊗≫ U' ◁ (i.inv ≫ i.hom) ▷ A ⊗≫ U' ◁ φ := by
        simp only [bend]; monoidal
    _ = _ := by rw [Iso.inv_hom_id]; simp only [bend]; monoidal

/-- A first cell bent, then what follows. -/
theorem bend_sweep {V R : C} (η' : 𝟙_ C ⟶ U' ⊗ U) (φ : U ⊗ A ⟶ V) (T : V ⊗ R ⟶ Y) :
    bend η' (sweep φ R ≫ T) = bend η' φ ▷ R ≫ (α_ U' V R).hom ≫ U' ◁ T := by
  simp only [bend, sweep]
  monoidal

/-- **A rising triangle bent round** is the naming of its long edge. -/
theorem bend_riseCell {a a' b b' q e : C} {eva : a ⊗ a' ⟶ 𝟙_ C} {evb : b ⊗ b' ⟶ 𝟙_ C}
    {ca : 𝟙_ C ⟶ a' ⊗ a} {cb : 𝟙_ C ⟶ b' ⊗ b} (p : q ⟶ e)
    (za : (𝟙 a' ⊗≫ ca ▷ a' ⊗≫ a' ◁ eva ⊗≫ 𝟙 a') = 𝟙 a')
    (zb : (𝟙 b' ⊗≫ cb ▷ b' ⊗≫ b' ◁ evb ⊗≫ 𝟙 b') = 𝟙 b') :
    bend (nestCoev ca cb) (riseCell eva evb p) = (b' ⊗ a') ◁ p := by
  calc _ = 𝟙 _ ⊗≫ cb ▷ ((b' ⊗ a') ⊗ q) ⊗≫
        b' ◁ (ca ▷ (b ⊗ b') ≫ (a' ⊗ a) ◁ evb) ▷ (a' ⊗ q) ⊗≫
        (b' ⊗ a') ◁ (eva ▷ q) ⊗≫ (b' ⊗ a') ◁ p := by
        simp only [bend, nestCoev, riseCell]; monoidal
    _ = 𝟙 _ ⊗≫ (𝟙 b' ⊗≫ cb ▷ b' ⊗≫ b' ◁ evb ⊗≫ 𝟙 b') ▷ (a' ⊗ q) ⊗≫
        b' ◁ (𝟙 a' ⊗≫ ca ▷ a' ⊗≫ a' ◁ eva ⊗≫ 𝟙 a') ▷ q ⊗≫ (b' ⊗ a') ◁ p := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by rw [za, zb]; monoidal

/-- **A cell before an edge and the triangle that takes up both**, bent round. -/
theorem bend_rightCell_riseCell (N : NeutralBraiding C) {x x' t t' q e : C}
    (φ : U ⊗ A ⟶ x) (hA : N.mem A) {evx : x ⊗ x' ⟶ 𝟙_ C} {evt : t ⊗ t' ⟶ 𝟙_ C}
    {cU : 𝟙_ C ⟶ U' ⊗ U} {ct : 𝟙_ C ⟶ t' ⊗ t} (p : q ⟶ e)
    (zt : (𝟙 t' ⊗≫ ct ▷ t' ⊗≫ t' ◁ evt ⊗≫ 𝟙 t') = 𝟙 t') :
    bend (nestCoev cU ct) (pairCell (rightCell N φ hA t) (riseCell evx evt p)) =
      (α_ A (t' ⊗ x') q).inv ≫ ((α_ A t' x').inv ≫ (N.β A hA t').hom ▷ x' ≫
        (t' ◁ bend cU φ) ▷ x') ▷ q ⊗≫ (t' ⊗ U') ◁ (evx ▷ q) ⊗≫ (t' ⊗ U') ◁ p := by
  calc _ = 𝟙 _ ⊗≫ ct ▷ (A ⊗ ((t' ⊗ x') ⊗ q)) ⊗≫
        t' ◁ (cU ▷ (t ⊗ A) ≫ (U' ⊗ U) ◁ (N.β A hA t).inv) ▷ ((t' ⊗ x') ⊗ q) ⊗≫
        t' ◁ U' ◁ φ ▷ (t ⊗ ((t' ⊗ x') ⊗ q)) ⊗≫ (t' ⊗ U') ◁ (x ◁ evt ▷ (x' ⊗ q)) ⊗≫
        (t' ⊗ U') ◁ (evx ▷ q) ⊗≫ (t' ⊗ U') ◁ p := by
        simp only [bend, nestCoev, pairCell, rightCell, riseCell]; monoidal
    _ = 𝟙 _ ⊗≫ ((λ_ A).inv ≫ ct ▷ A ≫ (α_ t' t A).hom ≫ t' ◁ (N.β A hA t).inv) ▷
          ((t' ⊗ x') ⊗ q) ⊗≫
        t' ◁ (bend cU φ ▷ (t ⊗ t') ≫ (U' ⊗ x) ◁ evt) ▷ (x' ⊗ q) ⊗≫
        (t' ⊗ U') ◁ (evx ▷ q) ⊗≫ (t' ⊗ U') ◁ p := by
        rw [← whisker_exchange]; simp only [bend]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ ct ▷ ((t' ⊗ x') ⊗ q) ⊗≫
        ((N.β A hA t').hom ▷ (t ⊗ t') ≫ (t' ⊗ A) ◁ evt) ▷ (x' ⊗ q) ⊗≫
        t' ◁ bend cU φ ▷ (x' ⊗ q) ⊗≫ (t' ⊗ U') ◁ (evx ▷ q) ⊗≫ (t' ⊗ U') ◁ p := by
        rw [← whisker_exchange, ← N.β_coev ct A hA]; monoidal
    _ = 𝟙 _ ⊗≫ (A ◁ (𝟙 t' ⊗≫ ct ▷ t' ⊗≫ t' ◁ evt ⊗≫ 𝟙 t')) ▷ (x' ⊗ q) ⊗≫
        (N.β A hA t').hom ▷ (x' ⊗ q) ⊗≫
        t' ◁ bend cU φ ▷ (x' ⊗ q) ⊗≫ (t' ⊗ U') ◁ (evx ▷ q) ⊗≫ (t' ⊗ U') ◁ p := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by rw [zt]; monoidal

section Pivotal

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- The coevaluation of the left duality. -/
abbrev leftCoev (x : C) : 𝟙_ C ⟶ (xᘁ : C) ⊗ x :=
  @ExactPairing.coevaluation C _ _ (xᘁ : C) x (leftDualPairing x)

/-- Two rising triangles that take up three edges, on the plain products. -/
theorem pairCell_riseEdge_riseEdge (N : NeutralBraiding C) (e a b t f : C)
    (hA : N.mem ((triangle (eᘁ : C) a b)ᘁ : C)) :
    pairCell (before N (riseEdge e a b) hA [t]) (riseEdge f e t) =
      (a ◁ (b ◁ (ρ_ t).hom) ≫ (α_ a b t).inv) ▷ _ ≫
        ((a ⊗ b) ⊗ t) ◁ (((triangle (eᘁ : C) a b)ᘁ : C) ◁ (triangleDualIso (fᘁ : C) e t).hom) ≫
        pairCell (rightCell N ((a ⊗ b) ◁ (triangleDualIso (eᘁ : C) a b).hom ≫
            riseCell (leftEv a) (leftEv b) (pivotalIso e).inv) hA t)
          (riseCell (leftEv e) (leftEv t) (pivotalIso f).inv) ≫
        (ρ_ f).inv := by
  have move : ∀ {U' V' W' A' B B' : C} (φ' : U' ⊗ A' ⟶ V') (χ : V' ⊗ B' ⟶ W') (g : B ⟶ B'),
      U' ◁ (A' ◁ g) ≫ pairCell φ' χ = pairCell φ' (V' ◁ g ≫ χ) := fun φ' χ g => by
    simp only [pairCell]
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  rw [← Category.assoc (_ ◁ _ ◁ (triangleDualIso (fᘁ : C) e t).hom), move, before_one]
  simp only [riseEdge, pairCell, rightCell, path, Autonomous.listObj, Autonomous.appIso,
    MonoidalCategory.tensorHom_def, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, List.cons_append,
    List.nil_append]
  monoidal

/-- The zigzag of the left duality at the dual. -/
theorem leftCoev_zigzag (x : C) :
    (𝟙 (xᘁ : C) ⊗≫ leftCoev x ▷ (xᘁ : C) ⊗≫ (xᘁ : C) ◁ leftEv x ⊗≫ 𝟙 (xᘁ : C)) =
      𝟙 (xᘁ : C) := by
  calc _ = 𝟙 _ ⊗≫ (leftCoev x ▷ (xᘁ : C) ⊗≫ (xᘁ : C) ◁ leftEv x) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

end Pivotal

attribute [local instance] isSplitEpi_whiskerRight isSplitEpi_whiskerLeft

/-- The bent cell before an edge and the triangle that takes up both splits with the bent cell. -/
theorem isSplitEpi_bend_rightCell (N : NeutralBraiding C) {x x' t t' q e : C} (φ : U ⊗ A ⟶ x)
    (hA : N.mem A) {evx : x ⊗ x' ⟶ 𝟙_ C} {evt : t ⊗ t' ⟶ 𝟙_ C} {cU : 𝟙_ C ⟶ U' ⊗ U}
    {ct : 𝟙_ C ⟶ t' ⊗ t} (p : q ⟶ e) [IsIso p] [IsSplitEpi (bend cU φ)] [IsSplitEpi evx]
    (zt : (𝟙 t' ⊗≫ ct ▷ t' ⊗≫ t' ◁ evt ⊗≫ 𝟙 t') = 𝟙 t') :
    IsSplitEpi (bend (nestCoev cU ct) (pairCell (rightCell N φ hA t) (riseCell evx evt p))) := by
  rw [bend_rightCell_riseCell N φ hA p zt]
  dsimp only [monoidalComp]
  infer_instance

end DefectTQFT.BookCells

namespace DefectTQFT.BookPage

open Autonomous

attribute [local instance] isSplitEpi_whiskerRight isSplitEpi_whiskerLeft

variable {k : Type w} [Field k] {G : Type w'} [Group G] {ι : Type} {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RightRigidCategory C] [PivotalCategoryB C]
  (S : BraidedGCrossed k G C) (c : ∀ g, (S.grading.component g).FullSubcategory)
  (d : ι → G) (r : Rim G) (obj : ι → C) (hobj : ∀ a, S.grading.component 1 (obj a))

/-- The duals of the near side of the rim in the opposite order. -/
abbrev nearDual : C :=
  ((col S c r.wt)ᘁ : C) ⊗ (((col S c r.vw)ᘁ : C) ⊗ ((col S c r.bv)ᘁ : C))

/-- The near side as a product. -/
def nearSideIso : nearSide S c r ≅ (col S c r.bv ⊗ col S c r.vw) ⊗ col S c r.wt :=
  whiskerLeftIso _ (whiskerLeftIso _ (ρ_ _)) ≪≫ (α_ _ _ _).symm

/-- The near side bent round. -/
def nearCoev : 𝟙_ C ⟶ nearDual S c r ⊗ nearSide S c r :=
  nestCoev (nestCoev (leftCoev (col S c r.bv)) (leftCoev (col S c r.vw)))
      (leftCoev (col S c r.wt)) ≫ nearDual S c r ◁ (nearSideIso S c r).inv

/-- **The bent contraction of a page.** -/
def pageBend (R : Row G ι) (h : IsRow d r R) :
    pageObj d r S c obj hobj R h ⟶
      nearDual S c r ⊗ ((rowObj S (leftObj S c d obj) (legs R.blocks) ⊗ farSide S c r) ⊗ 𝟙_ C) :=
  bend (nearCoev S c r) (pageMap S c d r obj hobj R h (𝟙_ C))

variable [MonoidalLinear k C] [IsSpherical C]
  (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))
  (hdim : ∀ g, scalarDim k (col S c g) ≠ 0)

include hunit hdim

omit [MonoidalLinear k C] in
/-- The two triangles that take up the near side, bent round, split. -/
theorem isSplitEpi_bend_nearCells (bw tot : G) (h : bw = r.bv * r.vw) :
    IsSplitEpi (bend (nearCoev S c r)
      (pairCell
        (before (.ofCrossed S) (riseEdge (col S c bw) (col S c r.bv) (col S c r.vw))
          (faceDual_mem S c h) [col S c r.wt])
        (riseEdge (col S c tot) (col S c bw) (col S c r.wt)))) := by
  let x := col S c
  let N := NeutralBraiding.ofCrossed S
  let ψ₁ := (triangleDualIso ((x bw)ᘁ : C) (x r.bv) (x r.vw))
  let ψ₂ := (triangleDualIso ((x tot)ᘁ : C) (x bw) (x r.wt))
  let φ : (x r.bv ⊗ x r.vw) ⊗ _ ⟶ x bw := (x r.bv ⊗ x r.vw) ◁ ψ₁.hom ≫
    riseCell (leftEv (x r.bv)) (leftEv (x r.vw)) (pivotalIso (x bw)).inv
  have key : _ = (nearSideIso S c r).hom ▷ _ ≫ _ :=
    pairCell_riseEdge_riseEdge N (x bw) (x r.bv) (x r.vw) (x r.wt) (x tot) (faceDual_mem S c h)
  have : IsSplitEpi (bend (nestCoev (leftCoev (x r.bv)) (leftCoev (x r.vw))) φ) := by
    rw [bend_whiskerLeft, bend_riseCell _ (leftCoev_zigzag _) (leftCoev_zigzag _)]
    infer_instance
  have := isSplitEpi_leftEv k hunit (hdim bw)
  have := isSplitEpi_bend_rightCell N φ (faceDual_mem S c h) (pivotalIso (x tot)).inv
    (evx := leftEv (x bw)) (cU := nestCoev (leftCoev (x r.bv)) (leftCoev (x r.vw)))
    (leftCoev_zigzag (x r.wt))
  rw [key, nearCoev, bend_whiskerRight, bend_whiskerLeft, bend_comp]
  infer_instance

/-- **The bent contraction of a page splits.** -/
theorem isSplitEpi_pageBend (R : Row G ι) (h : IsRow d r R) :
    IsSplitEpi (pageBend S c d r obj hobj R h) := by
  let x := col S c
  let N := NeutralBraiding.ofCrossed S
  let g := nextGap R.last R.blocks
  let m := nextLeg r R.blocks
  let tt := nextTop r R.blocks
  let f := BookPicture.turnRight
    (N.tetra ((x (m * tt))ᘁ : C) (x m) (x g) (x r.wt) (leftEv (x tt))
      (η_ (x r.bw) ((x r.bw)ᘁ : C)) (face_mem S c h.2.gap_eq))
    (η_ (triangle ((x tt)ᘁ : C) (x g) (x r.wt)) ((triangle ((x tt)ᘁ : C) (x g) (x r.wt))ᘁ : C))
    (ε_ (triangle ((x (m * tt))ᘁ : C) (x r.bw) (x r.wt))
      ((triangle ((x (m * tt))ᘁ : C) (x r.bw) (x r.wt))ᘁ : C))
  let T := fun R' => sweep (fallEdge (x (m * tt)) (x m) (x tt)) R'
  let A₁ : C := (triangle ((x r.bw)ᘁ : C) (x r.bv) (x r.vw))ᘁ
  let Q := (tailRun d r S c obj hobj r.bw r.wt R.blocks h.2).obj (𝟙_ C)
  let M' : nearSide S c r ⊗ _ ⟶
      (rowObj S (leftObj S c d obj) (legs R.blocks) ⊗ farSide S c r) ⊗ 𝟙_ C :=
    nearSide S c r ◁ (α_ _ _ _).inv ≫
      sweep (pairCell
        (before N (riseEdge (x r.bw) (x r.bv) (x r.vw)) (faceDual_mem S c h.1) [x r.wt])
        (riseEdge (x (m * tt)) (x r.bw) (x r.wt))) _ ≫
      (T Q ≫ tailMap S c d r obj hobj r.bw r.wt R.blocks h.2 (𝟙_ C))
  have hM : nearSide S c r ◁ (A₁ ◁ couponFront f Q) ≫ pageMap S c d r obj hobj R h (𝟙_ C) =
      scalarDim k (x g) • M' := by
    have hd := PivotalCategoryB.rightTrace_leftDualPairing_id_of_isSpherical k hunit (x g)
    rw [Pivotal.rightTrace, id_whiskerRight, Category.id_comp] at hd
    have flip := colour_turnRight N (x m) (x r.bw) (x (m * tt)) (x g) (x tt) (x r.wt)
      (face_mem S c h.2.gap_eq) hd
    rw [pageMap_eq]
    exact whiskerLeft_sweep_flip _ flip _
  have : IsSplitEpi (T Q) := by
    have := isSplitEpi_fallEdge k hunit (x m) (x tt) (hdim (m * tt))
    exact isSplitEpi_sweep _ _
  have := isSplitEpi_tailMap S hunit c hdim d r obj hobj (𝟙_ C) r.bw r.wt R.blocks h.2
  have := isSplitEpi_bend_nearCells S c r hunit hdim r.bw (m * tt) h.1
  have hB : IsSplitEpi (bend (nearCoev S c r) M') := by
    simp only [M']
    rw [bend_whiskerLeft, bend_sweep]
    infer_instance
  refine IsSplitEpi.mk'
    { section_ := (scalarDim k (x g))⁻¹ • section_ (bend (nearCoev S c r) M') ≫
        (A₁ ◁ couponFront f Q)
      id := ?_ }
  have h' := (bend_whiskerLeft _ _ _).symm.trans
    ((congrArg (bend (nearCoev S c r)) hM).trans (bend_smul _ _ _))
  refine (Linear.smul_comp _ _ _ _ _ _).trans ((congrArg ((scalarDim k (x g))⁻¹ • ·)
    ((Category.assoc _ _ _).trans (congrArg (section_ (bend (nearCoev S c r) M') ≫ ·) h'))).trans ?_)
  rw [Linear.comp_smul, IsSplitEpi.id, smul_smul, inv_mul_cancel₀ (hdim g), one_smul]

end DefectTQFT.BookPage

end
