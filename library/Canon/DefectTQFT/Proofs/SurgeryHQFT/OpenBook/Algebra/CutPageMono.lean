/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.CutPage
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.PageBendEpi
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookCutFresh
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookStepCutBack

/-!
# The bent contraction of a page with all cuts

An edge is cut by a coevaluation beside it, so the edges of a path may each be taken to be new.
A triangle that takes up edges which are new is then a split monomorphism, and so is a slot, whose
lower edge is new.  In the page with every inner edge cut all edges that a step takes up are new
when it does, so after the near side is bent round the whole contraction is a split monomorphism.

## Main definitions

* `DefectTQFT.BookCells.jointCut`: a whole path made new.
* `DefectTQFT.BookPage.coevCut`, `DefectTQFT.BookPage.allCuts`: the cuts.

## Main results

* `DefectTQFT.BookPage.isSplitMono_bend_cutPage`: the bent contraction with all cuts splits.
-/

open CategoryTheory MonoidalCategory TensorCat Autonomous
open CategoryTheory.PivotalCategoryB (leftDualPairing scalarDim pivotalIso)
open DefectTQFT.BookCells DefectTQFT.NeutralBraiding
open Functor.LaxMonoidal (μ)

noncomputable section

universe w w' v u

namespace DefectTQFT.BookCells

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

attribute [local instance] isSplitMono_whiskerRight isSplitMono_whiskerLeft

/-- Two evaluations nested. -/
def nestEv {a a' b b' : C} (ea : a ⊗ a' ⟶ 𝟙_ C) (eb : b ⊗ b' ⟶ 𝟙_ C) :
    (a ⊗ b) ⊗ (b' ⊗ a') ⟶ 𝟙_ C :=
  𝟙 _ ⊗≫ a ◁ eb ▷ a' ⊗≫ ea

/-- The zigzag of nested pairings. -/
theorem nest_zigzag {a a' b b' : C} {ea : a ⊗ a' ⟶ 𝟙_ C} {eb : b ⊗ b' ⟶ 𝟙_ C}
    {ca : 𝟙_ C ⟶ a' ⊗ a} {cb : 𝟙_ C ⟶ b' ⊗ b}
    (za : (𝟙 a ⊗≫ a ◁ ca ⊗≫ ea ▷ a ⊗≫ 𝟙 a) = 𝟙 a)
    (zb : (𝟙 b ⊗≫ b ◁ cb ⊗≫ eb ▷ b ⊗≫ 𝟙 b) = 𝟙 b) :
    (𝟙 (a ⊗ b) ⊗≫ (a ⊗ b) ◁ nestCoev ca cb ⊗≫ nestEv ea eb ▷ (a ⊗ b) ⊗≫ 𝟙 (a ⊗ b)) =
      𝟙 (a ⊗ b) := by
  calc _ = 𝟙 _ ⊗≫ a ◁ b ◁ cb ⊗≫
        a ◁ ((b ⊗ b') ◁ (ca ▷ b) ≫ eb ▷ ((a' ⊗ a) ⊗ b)) ⊗≫ ea ▷ (a ⊗ b) ⊗≫ 𝟙 _ := by
        simp only [nestCoev, nestEv]; monoidal
    _ = 𝟙 _ ⊗≫ a ◁ (𝟙 b ⊗≫ b ◁ cb ⊗≫ eb ▷ b ⊗≫ 𝟙 b) ⊗≫
        (a ◁ ca ⊗≫ ea ▷ a ⊗≫ 𝟙 a) ▷ b ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = (𝟙 a ⊗≫ a ◁ ca ⊗≫ ea ▷ a ⊗≫ 𝟙 a) ▷ b := by rw [zb]; monoidal
    _ = _ := by rw [za, id_whiskerRight]

/-- A morphism after a coevaluation is one before it. -/
theorem exists_coev_absorb {U U' Q : C} (η' : 𝟙_ C ⟶ U' ⊗ U) (ev : U ⊗ U' ⟶ 𝟙_ C)
    (z : U ◁ η' ≫ (α_ U U' U).inv ≫ ev ▷ U = (ρ_ U).hom ≫ (λ_ U).inv) (ψ : U ⟶ Q ⊗ U) :
    ∃ θ : U' ⟶ U' ⊗ Q, η' ≫ U' ◁ ψ = η' ≫ θ ▷ U ≫ (α_ U' Q U).hom := by
  refine ⟨𝟙 U' ⊗≫ η' ▷ U' ⊗≫ U' ◁ ψ ▷ U' ⊗≫ (U' ⊗ Q) ◁ ev ⊗≫ 𝟙 (U' ⊗ Q), ?_⟩
  symm
  calc _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ η' ≫ η' ▷ (U' ⊗ U)) ⊗≫ U' ◁ ψ ▷ (U' ⊗ U) ⊗≫
        (U' ⊗ Q) ◁ ev ▷ U ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ η' ⊗≫ U' ◁ (U ◁ η' ≫ ψ ▷ (U' ⊗ U)) ⊗≫ (U' ⊗ Q) ◁ ev ▷ U ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ η' ⊗≫ U' ◁ ψ ⊗≫
        (U' ⊗ Q) ◁ (U ◁ η' ≫ (α_ U U' U).inv ≫ ev ▷ U) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = _ := by rw [z]; monoidal

variable {U U' W : List C} {A Y Z : C}

/-- A whole path made new by a coevaluation beside it. -/
def jointCut {D : C} (η' : 𝟙_ C ⟶ D ⊗ path U) : path U ⟶ path ((path U ⊗ D) :: U) :=
  (ρ_ (path U)).inv ≫ path U ◁ η' ≫ (α_ (path U) D (path U)).inv

/-- A path made new absorbs every cut. -/
theorem fresh_jointCut {D Q : C} (η' : 𝟙_ C ⟶ D ⊗ path U) (ev : path U ⊗ D ⟶ 𝟙_ C)
    (z : path U ◁ η' ≫ (α_ (path U) D (path U)).inv ≫ ev ▷ path U =
      (ρ_ (path U)).hom ≫ (λ_ (path U)).inv)
    (ξ : path U ⟶ path (Q :: U)) : Fresh (F := path U ⊗ D) (jointCut η') ξ := by
  obtain ⟨θ, hθ⟩ := exists_coev_absorb η' ev z ξ
  refine ⟨path U ◁ θ ≫ (α_ (path U) D Q).inv, ?_⟩
  calc _ = 𝟙 _ ⊗≫ path U ◁ (η' ≫ D ◁ ξ) ⊗≫ 𝟙 _ := by
        simp only [jointCut, path, listObj]; monoidal
    _ = _ := by rw [hθ]; simp only [jointCut, path, listObj]; monoidal

/-- A path made new by a split coevaluation splits. -/
theorem isSplitMono_jointCut {D : C} (η' : 𝟙_ C ⟶ D ⊗ path U) [IsSplitMono η'] :
    IsSplitMono (jointCut η') := by
  dsimp only [jointCut]
  infer_instance

/-- A cell after its path is made new is the bent cell beside the path. -/
theorem preCut_jointCut {D : C} (η' : 𝟙_ C ⟶ D ⊗ path U) (φ : path U ⊗ A ⟶ path (Z :: W)) :
    preCut (jointCut η') φ = path U ◁ bend η' φ ⊗≫ 𝟙 _ := by
  simp only [preCut, jointCut, bend, path, listObj]; monoidal

/-- A cell whose bending splits splits after its path is made new. -/
theorem isSplitMono_preCut_jointCut {D : C} (η' : 𝟙_ C ⟶ D ⊗ path U)
    (φ : path U ⊗ A ⟶ path W) [IsSplitMono (bend η' φ)] :
    IsSplitMono (preCut (jointCut η') (plain φ)) := by
  rw [preCut_jointCut, plain, bend_comp]
  dsimp only [monoidalComp]
  infer_instance

/-- A morphism splits if it does beside an object with a split coevaluation. -/
theorem isSplitMono_of_whiskerLeft {D E : C} (c : 𝟙_ C ⟶ D ⊗ E) [IsSplitMono c] {X : C}
    (f : X ⟶ Y) [IsSplitMono (E ◁ f)] : IsSplitMono f :=
  IsSplitMono.mk'
    { retraction := 𝟙 Y ⊗≫ c ▷ Y ⊗≫ D ◁ retraction (E ◁ f) ⊗≫ retraction c ▷ X ⊗≫ 𝟙 X
      id := by
        calc _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ f ≫ c ▷ Y) ⊗≫ D ◁ retraction (E ◁ f) ⊗≫
              retraction c ▷ X ⊗≫ 𝟙 X := by monoidal
          _ = 𝟙 _ ⊗≫ c ▷ X ⊗≫ D ◁ ((E ◁ f) ≫ retraction (E ◁ f)) ⊗≫
              retraction c ▷ X ⊗≫ 𝟙 X := by rw [whisker_exchange]; monoidal
          _ = 𝟙 _ ⊗≫ (c ≫ retraction c) ▷ X ⊗≫ 𝟙 X := by rw [IsSplitMono.id]; monoidal
          _ = _ := by rw [IsSplitMono.id]; monoidal }

/-- A sweep after its path is made new is the bent sweep beside the path. -/
theorem evalOn_jointCut {D : C} (η' : 𝟙_ C ⟶ D ⊗ path U) (r : Run U W) (R : C) :
    Run.evalOn (F := path U ⊗ D) (jointCut η') r R =
      path U ◁ bend η' (r.eval R) ⊗≫ 𝟙 _ := by
  simp only [Run.evalOn, jointCut, bend, path, listObj]
  monoidal

section Pivotal

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- The zigzag of the left duality at the object. -/
theorem leftEv_coev_snake (x : C) :
    (𝟙 x ⊗≫ x ◁ leftCoev x ⊗≫ leftEv x ▷ x ⊗≫ 𝟙 x) = 𝟙 x := by
  let _ := leftDualPairing x
  calc _ = 𝟙 _ ⊗≫ (x ◁ η_ (xᘁ : C) x ⊗≫ ε_ (xᘁ : C) x ▷ x) ⊗≫ 𝟙 _ := by
        simp only [leftEv, leftCoev]; monoidal
    _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal

/-- The coevaluation at a path of one edge. -/
def edgeCoev (x : C) : 𝟙_ C ⟶ (xᘁ : C) ⊗ path [x] :=
  leftCoev x ≫ (xᘁ : C) ◁ (ρ_ x).inv

/-- The evaluation at a path of one edge. -/
def edgeEv (x : C) : path [x] ⊗ (xᘁ : C) ⟶ 𝟙_ C :=
  (ρ_ x).hom ▷ _ ≫ leftEv x

theorem edgeCoev_zigzag (x : C) :
    path [x] ◁ edgeCoev x ≫ (α_ (path [x]) (xᘁ : C) (path [x])).inv ≫ edgeEv x ▷ path [x] =
      (ρ_ (path [x])).hom ≫ (λ_ (path [x])).inv := by
  calc _ = 𝟙 _ ⊗≫ (𝟙 x ⊗≫ x ◁ leftCoev x ⊗≫ leftEv x ▷ x ⊗≫ 𝟙 x) ⊗≫ 𝟙 _ := by
        simp only [edgeCoev, edgeEv, path, listObj]; monoidal
    _ = _ := by rw [leftEv_coev_snake]; simp only [path, listObj]; monoidal

/-- The two edges of a path as a product. -/
def pairIso (a b : C) : path [a, b] ≅ a ⊗ b :=
  whiskerLeftIso a (ρ_ b)

/-- The coevaluation at a path of two edges. -/
def pairCoev (a b : C) : 𝟙_ C ⟶ ((bᘁ : C) ⊗ (aᘁ : C)) ⊗ path [a, b] :=
  nestCoev (leftCoev a) (leftCoev b) ≫ _ ◁ (pairIso a b).inv

/-- A falling triangle bent round splits. -/
theorem isSplitMono_bend_fallEdge (e a b : C) :
    IsSplitMono (bend (edgeCoev e) (fallEdge e a b)) := by
  have h : bend (leftCoev e) (fallCell (leftEv e) (a ⊗ b)) = 𝟙 _ := by
    calc _ = 𝟙 _ ⊗≫ (𝟙 (eᘁ : C) ⊗≫ leftCoev e ▷ (eᘁ : C) ⊗≫ (eᘁ : C) ◁ leftEv e ⊗≫
          𝟙 (eᘁ : C)) ▷ (a ⊗ b) ⊗≫ 𝟙 _ := by simp only [bend, fallCell]; monoidal
      _ = _ := by rw [leftCoev_zigzag]; monoidal
  rw [show bend (edgeCoev e) (fallEdge e a b) =
      bend (leftCoev e) (fallCell (leftEv e) (a ⊗ b) ≫ a ◁ (ρ_ b).inv) from
    bend_whiskerRight (leftCoev e) (ρ_ e) _, bend_comp, h]
  infer_instance

/-- A path of one edge has a split coevaluation if the edge has. -/
theorem isSplitMono_edgeCoev (x : C) [IsSplitMono (leftCoev x)] : IsSplitMono (edgeCoev x) :=
  inferInstanceAs (IsSplitMono (leftCoev x ≫ (xᘁ : C) ◁ (ρ_ x).inv))

/-- A rising triangle bent round splits. -/
theorem isSplitMono_bend_riseEdge (e a b : C) :
    IsSplitMono (bend (pairCoev a b) (riseEdge e a b)) := by
  have h : riseEdge e a b = (pairIso a b).hom ▷ _ ≫
      ((a ⊗ b) ◁ (triangleDualIso (eᘁ : C) a b).hom ≫
        riseCell (leftEv a) (leftEv b) (pivotalIso e).inv ≫ (ρ_ e).inv) := by
    simp [riseEdge, pairIso, MonoidalCategory.tensorHom_def]
  rw [h, pairCoev, bend_whiskerRight, bend_whiskerLeft, bend_comp,
    bend_riseCell _ (leftCoev_zigzag _) (leftCoev_zigzag _)]
  infer_instance

variable (k : Type w) [Field k] [Preadditive C] [Linear k C]
  (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))

include hunit

/-- The coevaluation of an edge with nonzero dimension splits. -/
theorem isSplitMono_leftCoev {x : C} (hx : scalarDim k x ≠ 0) : IsSplitMono (leftCoev x) :=
  IsSplitMono.mk'
    { retraction := (scalarDim k x)⁻¹ • ε_ x (xᘁ : C)
      id := by
        have h := PivotalCategoryB.leftTrace_leftDualPairing_id k hunit x
        rw [Pivotal.leftTrace, MonoidalCategory.whiskerLeft_id, Category.id_comp] at h
        rw [Linear.comp_smul, h, smul_smul, inv_mul_cancel₀ hx, one_smul] }

end Pivotal

end DefectTQFT.BookCells

namespace DefectTQFT.BookPage

attribute [local instance] isSplitMono_whiskerRight isSplitMono_whiskerLeft

variable {k : Type w} [Field k] {G : Type w'} [Group G] {ι : Type} {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RightRigidCategory C] [PivotalCategoryB C]
  (S : BraidedGCrossed k G C) (c : ∀ g, (S.grading.component g).FullSubcategory)

/-- An edge is cut by a coevaluation beside it. -/
def coevCut (g : G) : EdgeCut S (col S c g) where
  obj := path [col S c g] ⊗ ((col S c g)ᘁ : C)
  mem := by
    simpa using S.grading.tensor_mem (path_mem S c g)
      (S.grading.of_exactPairing_right _ ((col S c g)ᘁ : C) (c g).property)
  map := (ρ_ _).inv ≫ jointCut (edgeCoev (col S c g)) ≫ _ ◁ (ρ_ _).hom

/-- All inner edges are cut. -/
def allCuts : Cuts :=
  ⟨true, true, true, fun _ => ⟨true, true, true, true, true⟩⟩

/-- The cut of an edge alone. -/
theorem cutEdge_coevCut (g : G) :
    cutEdge (coevCut S c g).map [] = jointCut (edgeCoev (col S c g)) := by
  simp only [cutEdge, coevCut, jointCut, path, listObj]; monoidal

/-- An edge that has just been cut is fresh. -/
theorem fresh_coevCut (g : G) :
    Fresh (F := (coevCut S c g).obj) (cutEdge (coevCut S c g).map [])
      (cutEdge (coevCut S c g).map []) := by
  rw [cutEdge_coevCut]
  exact fresh_jointCut _ (edgeEv _) (edgeCoev_zigzag (col S c g)) _

/-- The cuts of the two edges of a path make it new. -/
theorem exists_thenCut_pair (g h : G) :
    ∃ Θ : path [col S c g, col S c h] ⊗ (((col S c h)ᘁ : C) ⊗ ((col S c g)ᘁ : C)) ≅
        (S.action.F g).obj (coevCut S c h).obj ⊗ (coevCut S c g).obj,
      thenCut (cutCarry S (P := [col S c g]) (cutEdge (coevCut S c h).map []) (path_mem S c g))
          (cutEdge (coevCut S c g).map [col S c h]) =
        jointCut (pairCoev (col S c g) (col S c h)) ≫ Θ.hom ▷ path [col S c g, col S c h] := by
  obtain ⟨br, hbr⟩ : ∃ br, br = S.braiding g (path [col S c g]) (path_mem S c g)
      (path [col S c h] ⊗ ((col S c h)ᘁ : C)) := ⟨_, rfl⟩
  let Θ : path [col S c g, col S c h] ⊗ (((col S c h)ᘁ : C) ⊗ ((col S c g)ᘁ : C)) ≅
      (S.action.F g).obj (path [col S c h] ⊗ ((col S c h)ᘁ : C)) ⊗
        (path [col S c g] ⊗ ((col S c g)ᘁ : C)) :=
    whiskerRightIso (whiskerRightIso (ρ_ (col S c g)).symm (path [col S c h])) _ ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso (α_ _ _ _) _ ≪≫
      whiskerRightIso br ((col S c g)ᘁ : C) ≪≫ α_ _ _ _
  refine ⟨Θ, ?_⟩
  calc _ = 𝟙 (path [col S c g, col S c h]) ⊗≫
        path [col S c g] ◁ path [col S c h] ◁ leftCoev (col S c h) ⊗≫
        (br.hom ▷ (𝟙_ C ⊗ col S c h) ≫
          ((S.action.F g).obj (path [col S c h] ⊗ ((col S c h)ᘁ : C)) ⊗ path [col S c g]) ◁
            (leftCoev (col S c g) ▷ col S c h)) ⊗≫
        𝟙 (((S.action.F g).obj (path [col S c h] ⊗ ((col S c h)ᘁ : C)) ⊗
          (path [col S c g] ⊗ ((col S c g)ᘁ : C))) ⊗ path [col S c g, col S c h]) := by
        simp only [thenCut, cutCarry, cutEdge, coevCut, jointCut, edgeCoev, hbr, path,
          List.cons_append, List.nil_append, appIso_cons_hom, appIso_cons_inv, appIso_nil_hom,
          appIso_nil_inv, listObj]
        monoidal
    _ = 𝟙 (path [col S c g, col S c h]) ⊗≫
        path [col S c g] ◁ path [col S c h] ◁ leftCoev (col S c h) ⊗≫
        ((path [col S c g] ⊗ (path [col S c h] ⊗ ((col S c h)ᘁ : C))) ◁
            (leftCoev (col S c g) ▷ col S c h) ≫
          br.hom ▷ ((((col S c g)ᘁ : C) ⊗ col S c g) ⊗ col S c h)) ⊗≫
        𝟙 (((S.action.F g).obj (path [col S c h] ⊗ ((col S c h)ᘁ : C)) ⊗
          (path [col S c g] ⊗ ((col S c g)ᘁ : C))) ⊗ path [col S c g, col S c h]) := by
        rw [whisker_exchange]
    _ = _ := by
        simp only [Θ, jointCut, coevCut, pairCoev, pairIso, nestCoev, Iso.trans_hom,
          Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_inv, path, listObj]
        monoidal

section Steps

variable {X F : C} {g : G}

omit [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C] in
/-- A step carried behind an edge splits after a carried cut if it does after the cut. -/
theorem isSplitMono_preCut_carry {A Q Z : C} {P U V : List C}
    (hP : S.grading.component g (path P)) (σ : path U ⟶ path (Q :: U))
    (φ : path U ⊗ A ⟶ path (Z :: V)) (h : IsSplitMono (preCut σ φ)) :
    IsSplitMono (preCut (cutCarry S σ hP) (carry S φ hP)) := by
  have : IsSplitMono (carry S (preCut σ φ) hP) := isSplitMono_carry S _ hP
  rw [carry_preCut] at this
  exact isSplitMono_of_comp _ (μ (S.action.F g) Q Z ▷ path (P ++ V))

end Steps

variable [MonoidalLinear k C] [IsSpherical C]
  (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))
  (hdim : ∀ g, scalarDim k (col S c g) ≠ 0)

include hunit hdim

omit [MonoidalLinear k C] [IsSpherical C] in
/-- The cut of an edge splits. -/
theorem isSplitMono_coevCut (g : G) : IsSplitMono (cutEdge (coevCut S c g).map []) := by
  have := isSplitMono_leftCoev k hunit (hdim g)
  have := isSplitMono_edgeCoev (col S c g)
  exact cutEdge_coevCut S c g ▸ isSplitMono_jointCut (edgeCoev (col S c g))

omit [MonoidalLinear k C] [IsSpherical C] in
/-- A falling step with its new high edge cut splits after its long edge is made new. -/
theorem isSplitMono_fallStep (e a b : G) :
    IsSplitMono (preCut (cutEdge (coevCut S c e).map [])
      ((fallStep S (col S c) e a b).fallHigh (c a).property (coevCut S c b)).map) := by
  have := isSplitMono_coevCut S c hunit hdim b
  have := isSplitMono_cutCarry S (cutEdge (coevCut S c b).map []) (path_mem S c a)
  have := isSplitMono_bend_fallEdge (col S c e) (col S c a) (col S c b)
  have : IsSplitMono (preCut (cutEdge (coevCut S c e).map [])
      (plain (fallEdge (col S c e) (col S c a) (col S c b)))) :=
    cutEdge_coevCut S c e ▸ isSplitMono_preCut_jointCut (edgeCoev (col S c e))
      (fallEdge (col S c e) (col S c a) (col S c b))
  have := isSplitMono_postCut (preCut (cutEdge (coevCut S c e).map [])
      (plain (fallEdge (col S c e) (col S c a) (col S c b))))
    (cutCarry S (cutEdge (coevCut S c b).map []) (path_mem S c a))
  dsimp only [Step.fallHigh, fallStep, Step.ofCell]
  rw [preCut_postCut]
  infer_instance

omit [MonoidalLinear k C] [IsSpherical C] in
/-- A rising step with its new long edge cut splits after its short edges are made new. -/
theorem isSplitMono_riseStep (e a b : G) :
    IsSplitMono (preCut (jointCut (pairCoev (col S c a) (col S c b)))
      ((riseStep S (col S c) e a b).riseHigh (coevCut S c e)).map) := by
  have := isSplitMono_coevCut S c hunit hdim e
  have := isSplitMono_bend_riseEdge (col S c e) (col S c a) (col S c b)
  have := isSplitMono_preCut_jointCut (pairCoev (col S c a) (col S c b))
    (riseEdge (col S c e) (col S c a) (col S c b))
  dsimp only [Step.riseHigh, riseStep, Step.ofCell]
  rw [preCut_postCut]
  have := isSplitMono_postCut (preCut (jointCut (pairCoev (col S c a) (col S c b)))
      (plain (riseEdge (col S c e) (col S c a) (col S c b))))
    (cutEdge (coevCut S c e).map [])
  infer_instance

omit [MonoidalLinear k C] [IsSpherical C] [MonoidalPreadditive C] in
/-- The cell of a slot splits. -/
theorem isSplitMono_slotCell (a : G) (i : C) (hi : S.grading.component 1 i) :
    IsSplitMono (slotCell S (col S c a) (col S c 1) i hi) := by
  have := isSplitMono_leftCoev k hunit (hdim 1)
  have : IsSplitMono (@ExactPairing.coevaluation C _ _ ((col S c 1)ᘁ : C) (col S c 1)
      (leftDualPairing (col S c 1))) := this
  show IsSplitMono (_ : _ ⟶ slotObj (col S c a) (col S c 1) i ⊗ path [col S c 1])
  dsimp only [slotCell, slotObj, monoidalComp, path, listObj]
  infer_instance

omit [MonoidalLinear k C] [IsSpherical C] hunit hdim in
/-- The lower edge of a slot is new. -/
theorem fresh_slotCell (a : G) (i : C) (hi : S.grading.component 1 i) :
    Fresh (F := slotObj (col S c a) (col S c 1) i)
      (slotCell S (col S c a) (col S c 1) i hi) (cutEdge (coevCut S c 1).map []) := by
  obtain ⟨θ, hθ⟩ := exists_coev_absorb (edgeCoev (col S c 1)) (edgeEv (col S c 1))
    (edgeCoev_zigzag _)
    (cutEdge (coevCut S c 1).map [])
  refine ⟨i ◁ col S c a ◁ θ ≫ i ◁ (α_ _ _ (coevCut S c 1).obj).inv ≫
    (α_ _ _ (coevCut S c 1).obj).inv, ?_⟩
  calc _ = 𝟙 _ ⊗≫ ((NeutralBraiding.ofCrossed S).β i hi (col S c a)).inv ⊗≫
        (i ⊗ col S c a) ◁ (edgeCoev (col S c 1) ≫
          ((col S c 1)ᘁ : C) ◁ cutEdge (coevCut S c 1).map []) ⊗≫
        𝟙 ((i ⊗ (col S c a ⊗ ((col S c 1)ᘁ : C))) ⊗
          ((coevCut S c 1).obj ⊗ path [col S c 1])) := by
        simp only [slotCell, slotObj, edgeCoev, leftCoev, path, listObj]; monoidal
    _ = _ := by
        rw [hθ]
        simp only [slotCell, slotObj, edgeCoev, leftCoev, path, listObj]; monoidal

variable (d : ι → G) (r : Rim G) {last : G} (obj : ι → C)
  (hobj : ∀ a, S.grading.component 1 (obj a))

section Sweep

variable {X F R : C} {W : List C}

omit [MonoidalLinear k C] [IsSpherical C] in
/-- A gap, from a corner where both edges are fresh. -/
theorem isSplitMono_cutGap (u g m ut mt : G) (h : u = m * g)
    (rest : Run [col S c m, col S c mt] W) (P : X ⟶ F ⊗ path [col S c u, col S c ut])
    [IsSplitMono P] (hu : Fresh P (cutEdge (coevCut S c u).map [col S c ut]))
    (hut : Fresh P (cutCarry S (P := [col S c u]) (cutEdge (coevCut S c ut).map [])
      (path_mem S c u)))
    (hrest : ∀ {X' F' : C} (P' : X' ⟶ F' ⊗ path [col S c m, col S c mt]), IsSplitMono P' →
      Fresh P' (cutCarry S (P := [col S c m]) (cutEdge (coevCut S c mt).map [])
        (path_mem S c m)) → IsSplitMono (Run.evalOn P' rest R)) :
    IsSplitMono (Run.evalOn P
      (cutGap S c (coevCut S c) true true u g m ut mt h rest) R) := by
  let N := NeutralBraiding.ofCrossed S
  let f := (fallStep S (col S c) u m g).fallHigh (c m).property (coevCut S c g)
  let c₀ := before N f.map (face_mem S c h) [col S c ut]
  let c₁ := carry S (P := [col S c m])
    ((riseStep S (col S c) mt g ut).riseHigh (coevCut S c mt)).map (path_mem S c m)
  have hf := isSplitMono_fallStep S c hunit hdim u m g
  have m₀ : IsSplitMono (stepOn P c₀) := by
    refine isSplitMono_stepOn (ξ := cutBefore (cutEdge (coevCut S c u).map []) [col S c ut])
      (by rw [cutBefore_cutEdge]; exact hu) ?_
    have := isSplitMono_before N (preCut (cutEdge (coevCut S c u).map []) f.map)
      (face_mem S c h) [col S c ut]
    erw [before_preCut] at this
    exact this
  have hg : Fresh (stepOn P c₀)
      (cutCarry S (P := [col S c m]) (cutEdge (coevCut S c g).map [col S c ut])
        (path_mem S c m)) := by
    have := ((((fresh_coevCut S c g).cutCarry (path_mem S c m)).postCut
      (plain (fallEdge (col S c u) (col S c m) (col S c g)))).before N (face_mem S c h)
        [col S c ut]).stepOn P
    erw [cutBefore_cutCarry] at this
    exact this
  have hV : S.grading.component u (path [col S c m, col S c g]) :=
    h ▸ path_mem_cons S (c m).property (path_mem S c g)
  obtain ⟨τ, e⟩ := exists_cutPass S f.map (face_mem S c h)
    (cutEdge (coevCut S c ut).map []) (one_mul u) (path_mem S c u) f.mem hV
  have hut₁ := hut.pass e
  obtain ⟨θ, eθ⟩ := exists_cutCarry_cons S (cutEdge (coevCut S c ut).map []) h.symm
    (c m).property (path_mem S c m) (path_mem S c g) hV
  have hut₂ := hut₁.of_eq_comp_iso θ eθ
  obtain ⟨Θ, eΘ⟩ := exists_thenCut_pair S c g ut
  have hJ : Fresh (stepOn P c₀) (cutCarry S (P := [col S c m])
      (jointCut (pairCoev (col S c g) (col S c ut))) (path_mem S c m)) := by
    refine (Fresh.thenCut_cutCarry (P := [col S c m]) (U := [col S c g, col S c ut])
      hut₂ hg).of_eq_comp_iso ((S.action.F m).mapIso Θ) ?_
    erw [eΘ, cutCarry_comp_front]
    rfl
  have m₁ : IsSplitMono (stepOn (stepOn P c₀) c₁) :=
    isSplitMono_stepOn hJ (isSplitMono_preCut_carry S (path_mem S c m) _ _
      (isSplitMono_riseStep S c hunit hdim mt g ut))
  exact Run.isSplitMono_evalOn_cons (Run.isSplitMono_evalOn_cons (hrest _ m₁
    ((((fresh_coevCut S c mt).postCut
      (plain (riseEdge (col S c mt) (col S c g) (col S c ut)))).carry
        (path_mem S c m)).stepOn (stepOn P c₀))))

omit [MonoidalLinear k C] [IsSpherical C] in
/-- A slot, from a corner where the edge to the top is fresh. -/
theorem isSplitMono_cutSlot (i : C) (hi : S.grading.component 1 i) (m dd mt bt : G)
    (rest : Run [col S c m, col S c bt] W) (P : X ⟶ F ⊗ path [col S c m, col S c mt])
    (hP : IsSplitMono P) (hmt : Fresh P (cutCarry S (P := [col S c m])
      (cutEdge (coevCut S c mt).map []) (path_mem S c m)))
    (hrest : ∀ {X' F' : C} (P' : X' ⟶ F' ⊗ path [col S c m, col S c bt]), IsSplitMono P' →
      Fresh P' (cutEdge (coevCut S c m).map [col S c bt]) →
      Fresh P' (cutCarry S (P := [col S c m]) (cutEdge (coevCut S c bt).map [])
        (path_mem S c m)) → IsSplitMono (Run.evalOn P' rest R)) :
    IsSplitMono (Run.evalOn P
      (cutSlot S c (coevCut S c) ⟨true, true, true, true, true⟩ i hi m dd mt bt rest) R) := by
  let N := NeutralBraiding.ofCrossed S
  let f := (fallStep S (col S c) mt dd bt).fallHigh (c dd).property (coevCut S c bt)
  let σ := cutEdge (coevCut S c bt).map []
  let sl := slotCell S (col S c dd) (col S c 1) i hi
  let φ := carry S (P := [col S c m]) sl (path_mem S c m)
  let rr := ((riseStep S (col S c) m m 1).riseHigh (coevCut S c m)).riseLow (coevCut S c m)
  let hA := faceDual_mem S c (mul_one m).symm
  let c₀ := carry S (P := [col S c m]) f.map (path_mem S c m)
  let c₁ := carry S (P := [col S c m]) (before N sl hi [col S c bt]) (path_mem S c m)
  let c₂ := before N rr.map hA [col S c bt]
  have e₁ : c₁ = before N φ hi [col S c bt] := (before_carry S sl hi _ _).symm
  have := hP
  have m₀ : IsSplitMono (stepOn P c₀) :=
    isSplitMono_stepOn hmt (isSplitMono_preCut_carry S (path_mem S c m) _ _
      (isSplitMono_fallStep S c hunit hdim mt dd bt))
  have hmd := path_mem_cons S (c m).property (path_mem S c dd)
  obtain ⟨θ, eθ⟩ := exists_cutCarry_cons S σ (rfl : m * dd = m * dd) (c m).property
    (path_mem S c m) (path_mem S c dd) hmd
  have hbt₀ : Fresh (stepOn P c₀) (cutCarry S (P := [col S c m, col S c dd]) σ hmd) := by
    rw [eθ]
    exact (((((fresh_coevCut S c bt).cutCarry (path_mem S c dd)).postCut
      (plain (fallEdge (col S c mt) (col S c dd) (col S c bt)))).carry
        (path_mem S c m)).stepOn P).comp_front θ.hom
  have m₁ : IsSplitMono (stepOn (stepOn P c₀) c₁) := by
    have := isSplitMono_slotCell S c hunit hdim dd i hi
    have := isSplitMono_before N sl hi [col S c bt]
    have := isSplitMono_carry S (before N sl hi [col S c bt]) (P := [col S c m]) (path_mem S c m)
    exact isSplitMono_stepOn_of_isSplitMono _ c₁
  have hone : Fresh (stepOn (stepOn P c₀) c₁)
      (cutBefore (cutCarry S (P := [col S c m]) (cutEdge (coevCut S c 1).map [])
        (path_mem S c m)) [col S c bt]) := by
    have := (((fresh_slotCell S c dd i hi).before N hi [col S c bt]).carry
      (path_mem S c m)).stepOn (stepOn P c₀)
    rw [cutBefore_cutEdge] at this
    rw [cutBefore_cutCarry]
    exact this
  have hm1 := path_mem_cons S (c m).property (path_mem S c 1)
  have hZ : S.grading.component (m * dd * m⁻¹)
      ((S.action.F m).obj (slotObj (col S c dd) (col S c 1) i)) :=
    S.map_component m dd _ (by
      simpa [slotObj] using S.grading.tensor_mem hi (S.grading.tensor_mem (c dd).property
        (S.grading.of_exactPairing_right _ ((col S c 1)ᘁ : C) (c 1).property)))
  obtain ⟨τ, e⟩ := exists_cutPass S φ hi σ
    (show m * dd * m⁻¹ * (m * 1) = m * dd by group) hmd hZ hm1
  have hbt₁ : Fresh (stepOn (stepOn P c₀) c₁)
      (cutCarry S (P := [col S c m, col S c 1]) σ hm1) := by
    rw [e₁]; exact hbt₀.pass e
  obtain ⟨Θ, eΘ⟩ := exists_thenCut_pair S c m 1
  have m₂ : IsSplitMono (stepOn (stepOn (stepOn P c₀) c₁) c₂) := by
    refine isSplitMono_stepOn hone ?_
    have := isSplitMono_riseStep S c hunit hdim m m 1
    have : IsSplitMono (preCut (cutCarry S (P := [col S c m]) (cutEdge (coevCut S c 1).map [])
        (path_mem S c m)) rr.map) := by
      dsimp only [rr, Step.riseLow]
      erw [preCut_preCut, eΘ, preCut_cut_front]
      infer_instance
    have := isSplitMono_before N (preCut (cutCarry S (P := [col S c m])
      (cutEdge (coevCut S c 1).map []) (path_mem S c m)) rr.map) hA [col S c bt]
    erw [before_preCut] at this
    exact this
  have hhigh : Fresh (stepOn (stepOn (stepOn P c₀) c₁) c₂)
      (cutEdge (coevCut S c m).map [col S c bt]) := by
    have h₀ : Fresh rr.map (cutEdge (coevCut S c m).map []) := by
      dsimp only [rr, Step.riseLow, Step.riseHigh]
      erw [preCut_postCut]
      exact ((fresh_coevCut S c m).postCut _).front_iso (α_ _ _ _)
    have := (h₀.before N hA [col S c bt]).stepOn (stepOn (stepOn P c₀) c₁)
    erw [cutBefore_cutEdge] at this
    exact this
  obtain ⟨τ', e'⟩ := exists_cutPass S rr.map hA σ (show (1 : G) * m = m * 1 by group) hm1 rr.mem
    (path_mem S c m)
  exact Run.isSplitMono_evalOn_cons (Run.isSplitMono_evalOn_cons (Run.isSplitMono_evalOn_cons
    (hrest _ m₂ hhigh (hbt₁.pass e'))))

end Sweep

variable (d : ι → G) (r : Rim G) (obj : ι → C) (hobj : ∀ a, S.grading.component 1 (obj a))

omit [MonoidalLinear k C] [IsSpherical C] in
/-- The remaining slots with all cuts. -/
theorem isSplitMono_cutTail {last : G} : ∀ {X F : C} (u ut : G) (l : List (Block G ι))
    (h : IsRowFrom d r last u ut l)
    (P : X ⟶ F ⊗ path [col S c (nextLeg r l), col S c (nextTop r l)]), IsSplitMono P →
    Fresh P (cutCarry S (P := [col S c (nextLeg r l)])
      (cutEdge (coevCut S c (nextTop r l)).map []) (path_mem S c (nextLeg r l))) →
    IsSplitMono (Run.evalOn P
      (cutTail S c (coevCut S c) d r obj hobj allCuts.blocks u ut l h) (𝟙_ C))
  | _, _, u, ut, [], h, P, hP, hf => by
    have := isSplitMono_bend_fallEdge (col S c r.gt) (col S c r.gf) (col S c r.ft)
    have hc : IsSplitMono (preCut (cutEdge (coevCut S c r.gt).map [])
        (plain (fallEdge (col S c r.gt) (col S c r.gf) (col S c r.ft)))) :=
      cutEdge_coevCut S c r.gt ▸ isSplitMono_preCut_jointCut (edgeCoev (col S c r.gt))
        (fallEdge (col S c r.gt) (col S c r.gf) (col S c r.ft))
    have := hP
    have m := isSplitMono_stepOn hf (isSplitMono_preCut_carry S (path_mem S c r.bg) _ _ hc)
    exact Run.isSplitMono_evalOn_cons (@Run.isSplitMono_evalOn_nil _ _ _ _ _ _ _ m _)
  | _, _, u, ut, s :: l, h, P, hP, hf =>
    isSplitMono_cutSlot S c hunit hdim (obj s.lab) (hobj s.lab) s.leg (d s.lab) s.top s.behindTop
      _ P hP hf fun P' _ hm hbt =>
        isSplitMono_cutGap S c hunit hdim s.leg (nextGap last l) (nextLeg r l) s.behindTop
          (nextTop r l) h.2.2.2.gap_eq _ P' hm hbt fun P'' hP'' hf'' =>
            isSplitMono_cutTail s.leg s.behindTop l h.2.2.2 P'' hP'' hf''

omit hunit hdim [MonoidalLinear k C] [IsSpherical C] [MonoidalPreadditive C] in
/-- The zigzag at the near side. -/
theorem nearCoev_zigzag :
    nearSide S c r ◁ nearCoev S c r ≫ (α_ (nearSide S c r) (nearDual S c r) _).inv ≫
        ((nearSideIso S c r).hom ▷ nearDual S c r ≫
          nestEv (nestEv (leftEv (col S c r.bv)) (leftEv (col S c r.vw)))
            (leftEv (col S c r.wt))) ▷ nearSide S c r =
      (ρ_ (nearSide S c r)).hom ≫ (λ_ (nearSide S c r)).inv := by
  let bv := col S c r.bv; let vw := col S c r.vw; let wt := col S c r.wt
  let X := (bv ⊗ vw) ⊗ wt
  let η := nestCoev (nestCoev (leftCoev bv) (leftCoev vw)) (leftCoev wt)
  let ev := nestEv (nestEv (leftEv bv) (leftEv vw)) (leftEv wt)
  have hE : X ◁ η ≫ (α_ X ((wtᘁ : C) ⊗ ((vwᘁ : C) ⊗ (bvᘁ : C))) X).inv ≫ ev ▷ X =
      (ρ_ X).hom ≫ (λ_ X).inv := by
    rw [← cancel_mono (λ_ X).hom, ← cancel_epi (ρ_ X).inv]
    refine ((Eq.trans ?_ (nest_zigzag (a := bv ⊗ vw) (b := wt)
      (ea := nestEv (leftEv bv) (leftEv vw)) (eb := leftEv wt)
      (ca := nestCoev (leftCoev bv) (leftCoev vw)) (cb := leftCoev wt)
      (Eq.trans (by monoidal) (nest_zigzag (leftEv_coev_snake bv) (leftEv_coev_snake vw)))
      (leftEv_coev_snake wt))).trans ?_)
    · simp only [X, η, ev]; monoidal
    · simp [X]
  calc _ = 𝟙 _ ⊗≫ (nearSideIso S c r).hom ⊗≫
        (X ◁ η ≫ (α_ X ((wtᘁ : C) ⊗ ((vwᘁ : C) ⊗ (bvᘁ : C))) X).inv ≫ ev ▷ X) ⊗≫
        (nearSideIso S c r).inv ⊗≫ 𝟙 _ := by
        simp only [nearCoev, nearSideIso, X, η, ev, bv, vw, wt, Iso.trans_hom, Iso.trans_inv,
          Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, listObj]
        monoidal
    _ = _ := by
        rw [hE]
        simp only [nearSideIso, X, bv, vw, wt, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
          Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, listObj]
        monoidal

omit [MonoidalLinear k C] [IsSpherical C] [MonoidalPreadditive C] in
/-- The coevaluation at the near side splits. -/
theorem isSplitMono_nearCoev : IsSplitMono (nearCoev S c r) := by
  have := isSplitMono_leftCoev k hunit (hdim r.bv)
  have := isSplitMono_leftCoev k hunit (hdim r.vw)
  have := isSplitMono_leftCoev k hunit (hdim r.wt)
  dsimp only [nearCoev, nestCoev, monoidalComp]
  infer_instance

omit [MonoidalLinear k C] [IsSpherical C] in
/-- **The bent contraction of a page with all cuts splits.** -/
theorem isSplitMono_bend_cutPage (R : Row G ι) (h : IsRow d r R) :
    IsSplitMono (bend (nearCoev S c r)
      ((cutPage S c (coevCut S c) d r obj hobj allCuts R h).eval (𝟙_ C))) := by
  have hc := isSplitMono_nearCoev S c hunit hdim r
  have := isSplitMono_jointCut (nearCoev S c r)
  have hall : ∀ {Q : C} (ξ : nearSide S c r ⟶ path (Q :: _)),
      Fresh (F := nearSide S c r ⊗ nearDual S c r) (jointCut (nearCoev S c r)) ξ :=
    fun ξ => fresh_jointCut _ _ (nearCoev_zigzag S c r) ξ
  let N := NeutralBraiding.ofCrossed S
  let f := (riseStep S (col S c) r.bw r.bv r.vw).riseHigh (coevCut S c r.bw)
  let c₀ := before N f.map (faceDual_mem S c h.1) [col S c r.wt]
  let P₀ := stepOn (F := nearSide S c r ⊗ nearDual S c r) (jointCut (nearCoev S c r)) c₀
  have m₀ : IsSplitMono P₀ := by
    refine isSplitMono_stepOn
      (ξ := cutBefore (jointCut (pairCoev (col S c r.bv) (col S c r.vw))) [col S c r.wt])
      (hall _) ?_
    have := isSplitMono_riseStep S c hunit hdim r.bw r.bv r.vw
    have := isSplitMono_before N
      (preCut (jointCut (pairCoev (col S c r.bv) (col S c r.vw))) f.map)
      (faceDual_mem S c h.1) [col S c r.wt]
    erw [before_preCut] at this
    exact this
  have hbw : Fresh P₀ (cutEdge (coevCut S c r.bw).map [col S c r.wt]) := by
    have := ((((fresh_coevCut S c r.bw).postCut
      (plain (riseEdge (col S c r.bw) (col S c r.bv) (col S c r.vw)))).before N
        (faceDual_mem S c h.1) [col S c r.wt]).stepOn
          (F := nearSide S c r ⊗ nearDual S c r) (jointCut (nearCoev S c r)))
    erw [cutBefore_cutEdge] at this
    exact this
  have hU : S.grading.component r.bw (path [col S c r.bv, col S c r.vw]) :=
    h.1 ▸ path_mem_cons S (c r.bv).property (path_mem S c r.vw)
  obtain ⟨τ, e⟩ := exists_cutPass S f.map (faceDual_mem S c h.1)
    (cutEdge (coevCut S c r.wt).map []) (one_mul r.bw) hU f.mem (path_mem S c r.bw)
  have key : IsSplitMono (Run.evalOn (F := nearSide S c r ⊗ nearDual S c r)
      (jointCut (nearCoev S c r))
      (cutPage S c (coevCut S c) d r obj hobj allCuts R h) (𝟙_ C)) :=
    Run.isSplitMono_evalOn_cons
      (isSplitMono_cutGap S c hunit hdim r.bw (nextGap R.last R.blocks) (nextLeg r R.blocks) r.wt
        (nextTop r R.blocks) h.2.gap_eq _ P₀ hbw ((hall _).pass e) fun P' hP' hf =>
          isSplitMono_cutTail S c hunit hdim d r obj hobj r.bw r.wt R.blocks h.2 P' hP' hf)
  rw [evalOn_jointCut] at key
  dsimp only [monoidalComp] at key
  have : IsSplitMono (nearSide S c r ◁ bend (nearCoev S c r)
      ((cutPage S c (coevCut S c) d r obj hobj allCuts R h).eval (𝟙_ C))) :=
    @isSplitMono_of_comp _ _ _ _ _ _ _ key
  exact isSplitMono_of_whiskerLeft (nearCoev S c r) _

end DefectTQFT.BookPage

end
