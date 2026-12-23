/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.PageMap
import Canon.Lemmas.TensorCat.PivotalDim

/-!
# The contraction of a page is a split epimorphism

When the colours have nonzero dimensions the cell of a triangle splits, and so does a cell beside
further edges.  The cell of a slot does not, but followed by the triangle that takes up the new
edge the coevaluation of the slot cancels and only the pairing of the old edge is left.  So the
contraction of the page has a section.

## Main results

* `DefectTQFT.BookCells.isSplitEpi_fallEdge`, `DefectTQFT.BookCells.isSplitEpi_riseEdge`: the
  triangles.
* `DefectTQFT.BookPage.isSplitEpi_slot`: a slot with the triangle after it.
* `DefectTQFT.BookPage.isSplitEpi_pageMap`: the contraction.
-/

open CategoryTheory MonoidalCategory TensorCat
open CategoryTheory.PivotalCategoryB (leftDualPairing scalarDim pivotalIso)
open DefectTQFT.NeutralBraiding

noncomputable section

universe w w' v u

namespace DefectTQFT.BookCells

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X Y : C}

/-- A split epimorphism beside an object to its right splits. -/
theorem isSplitEpi_whiskerRight (f : X ⟶ Y) [IsSplitEpi f] (W : C) : IsSplitEpi (f ▷ W) :=
  inferInstanceAs (IsSplitEpi ((tensorRight W).map f))

/-- A split epimorphism beside an object to its left splits. -/
theorem isSplitEpi_whiskerLeft (f : X ⟶ Y) [IsSplitEpi f] (W : C) : IsSplitEpi (W ◁ f) :=
  inferInstanceAs (IsSplitEpi ((tensorLeft W).map f))

attribute [local instance] isSplitEpi_whiskerRight isSplitEpi_whiskerLeft

omit [MonoidalCategory C] in
/-- Split epimorphisms compose. -/
theorem isSplitEpi_comp {Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (_ : IsSplitEpi f) (_ : IsSplitEpi g) :
    IsSplitEpi (f ≫ g) :=
  inferInstance

variable {A B Z : C} {U V R R' W : List C} (N : NeutralBraiding C)

/-- A cell before further edges splits with it. -/
theorem isSplitEpi_before (φ : path U ⊗ A ⟶ path V) (hA : N.mem A) [IsSplitEpi φ] :
    IsSplitEpi (before N φ hA R) := by
  dsimp only [before, rightCell]
  infer_instance

/-- A cell behind further edges splits with it. -/
theorem isSplitEpi_behind : ∀ (P : List C) (φ : path R ⊗ A ⟶ path R') [IsSplitEpi φ],
    IsSplitEpi (behind P φ)
  | [], φ, h => h
  | p :: P, φ, h => by
    have := isSplitEpi_behind P φ
    exact inferInstanceAs (IsSplitEpi ((α_ _ _ _).hom ≫ p ◁ behind P φ))

/-- A cell applied to the first of several objects splits with it. -/
theorem isSplitEpi_sweep {U V : C} (φ : U ⊗ A ⟶ V) [IsSplitEpi φ] (R : C) :
    IsSplitEpi (sweep φ R) := by
  dsimp only [sweep]
  infer_instance

/-- Two cells in turn split if their composite does. -/
theorem isSplitEpi_sweep_pair (φ : path U ⊗ A ⟶ path (Z :: V)) (ψ : path V ⊗ B ⟶ path W) (R : C)
    [IsSplitEpi (pairCell φ (behind [Z] ψ))] :
    IsSplitEpi (sweep φ (B ⊗ R) ≫ (α_ Z (path V) (B ⊗ R)).hom ≫ Z ◁ sweep ψ R) := by
  have := isSplitEpi_sweep (pairCell φ (behind [Z] ψ)) R
  have e : sweep φ (B ⊗ R) ≫ (α_ Z (path V) (B ⊗ R)).hom ≫ Z ◁ sweep ψ R =
      path U ◁ (α_ A B R).inv ≫ sweep (pairCell φ (behind [Z] ψ)) R ≫
        (α_ Z (path W) R).hom := by
    simp only [sweep, pairCell, behind_cons, behind_nil, leftCell, path, Autonomous.listObj]
    monoidal
  rw [e]
  infer_instance

end Monoidal

section Pivotal

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [IsSpherical C]
  (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))

attribute [local instance] isSplitEpi_whiskerRight isSplitEpi_whiskerLeft

include hunit

/-- The pairing of an edge with nonzero dimension splits. -/
theorem isSplitEpi_leftEv {x : C} (hx : scalarDim k x ≠ 0) : IsSplitEpi (leftEv x) :=
  IsSplitEpi.mk'
    { section_ := (scalarDim k x)⁻¹ • η_ x (xᘁ : C)
      id := by
        have h := PivotalCategoryB.rightTrace_leftDualPairing_id_of_isSpherical k hunit x
        rw [Pivotal.rightTrace, id_whiskerRight, Category.id_comp] at h
        rw [Linear.smul_comp, h, smul_smul, inv_mul_cancel₀ hx, one_smul] }

/-- The fall of a triangle splits. -/
theorem isSplitEpi_fallEdge {e : C} (a b : C) (he : scalarDim k e ≠ 0) :
    IsSplitEpi (fallEdge e a b) := by
  have := isSplitEpi_leftEv k hunit he
  dsimp only [fallEdge, fallCell]
  infer_instance

/-- The rise of a triangle splits. -/
theorem isSplitEpi_riseEdge (e : C) {a b : C} (ha : scalarDim k a ≠ 0) (hb : scalarDim k b ≠ 0) :
    IsSplitEpi (riseEdge e a b) := by
  have := isSplitEpi_leftEv k hunit ha
  have := isSplitEpi_leftEv k hunit hb
  dsimp only [riseEdge, riseCell, monoidalComp]
  infer_instance

end Pivotal

end DefectTQFT.BookCells

namespace DefectTQFT.BookPage

open DefectTQFT.BookCells Autonomous

attribute [local instance] leftDualPairing isSplitEpi_whiskerRight isSplitEpi_whiskerLeft

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] (S : BraidedGCrossed k G C)
  (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))

include hunit

/-- **A slot with the triangle after it splits.** -/
theorem isSplitEpi_slot {g : G} {m : C} (d b i Q : C) (hi : S.grading.component 1 i)
    (hm : S.grading.component g (path [m]))
    (hT : S.grading.component 1 ((triangle (mᘁ : C) m b)ᘁ : C)) (hd : scalarDim k m ≠ 0) :
    IsSplitEpi (pairCell
      (carry S (P := [m]) (before (.ofCrossed S) (slotCell S d b i hi) hi [Q]) hm)
      (behind [(S.action.F g).obj (slotObj d b i)]
        (before (.ofCrossed S) (riseEdge m m b) hT [Q]))) := by
  set X := (S.action.F g).obj (slotObj d b i)
  have := isSplitEpi_leftEv k hunit hd
  set N := NeutralBraiding.ofCrossed S
  set T : C := ((triangle (mᘁ : C) m b)ᘁ : C)
  set σ : path [Q] ⊗ T ⟶ (((bᘁ : C) ⊗ (mᘁ : C)) ⊗ ((mᘁ : C)ᘁ : C)) ⊗ path [Q] :=
    (N.β T hT (path [Q])).inv ≫ (triangleDualIso (mᘁ : C) m b).hom ▷ path [Q]
  set W : C := ((mᘁ : C) ⊗ ((mᘁ : C)ᘁ : C)) ⊗ path [Q]
  set ev' : b ⊗ ((((bᘁ : C) ⊗ (mᘁ : C)) ⊗ ((mᘁ : C)ᘁ : C)) ⊗ path [Q]) ⟶ W :=
    𝟙 _ ⊗≫ leftEv b ▷ W ⊗≫ 𝟙 _
  set Br : path [m] ⊗ (i ⊗ (d ⊗ (bᘁ : C))) ⟶ _ :=
    (S.braiding g (path [m]) hm (i ⊗ (d ⊗ (bᘁ : C)))).hom
  set tail : (m ⊗ (mᘁ : C)) ⊗ ((mᘁ : C)ᘁ : C) ⟶ m :=
    leftEv m ▷ ((mᘁ : C)ᘁ : C) ⊗≫ (pivotalIso m).inv
  have key : pairCell
      (carry S (P := [m]) (before N (slotCell S d b i hi) hi [Q]) hm)
      (behind [X] (before N (riseEdge m m b) hT [Q])) =
      𝟙 ((m ⊗ (d ⊗ path [Q])) ⊗ (i ⊗ T)) ⊗≫ m ◁ (d ◁ (N.β i hi (path [Q])).inv) ▷ T ⊗≫
        m ◁ (N.β i hi d).inv ▷ (path [Q] ⊗ T) ⊗≫
        (m ⊗ (i ⊗ d)) ◁ (σ ⊗≫
          (@ExactPairing.coevaluation C _ _ (bᘁ : C) b _ ▷ (bᘁ : C) ⊗≫
            (bᘁ : C) ◁ leftEv b) ▷ W) ⊗≫
        Br ▷ W ⊗≫ (S.action.F g).obj (i ⊗ (d ⊗ (bᘁ : C))) ◁ tail ▷ path [Q] ⊗≫
          𝟙 ((S.action.F g).obj (i ⊗ (d ⊗ (bᘁ : C))) ⊗ (m ⊗ path [Q])) := by
    calc _ = 𝟙 ((m ⊗ (d ⊗ path [Q])) ⊗ (i ⊗ T)) ⊗≫ m ◁ (d ◁ (N.β i hi (path [Q])).inv) ▷ T ⊗≫
          m ◁ (N.β i hi d).inv ▷ (path [Q] ⊗ T) ⊗≫
          (m ⊗ (i ⊗ d)) ◁ @ExactPairing.coevaluation C _ _ (bᘁ : C) b _ ▷ (path [Q] ⊗ T) ⊗≫
          (Br ▷ (b ⊗ (path [Q] ⊗ T)) ≫
            ((S.action.F g).obj (i ⊗ (d ⊗ (bᘁ : C))) ⊗ path [m]) ◁ (b ◁ σ ≫ ev')) ⊗≫
          (S.action.F g).obj (i ⊗ (d ⊗ (bᘁ : C))) ◁ tail ▷ path [Q] ⊗≫
          𝟙 ((S.action.F g).obj (i ⊗ (d ⊗ (bᘁ : C))) ⊗ (m ⊗ path [Q])) := by
            simp only [pairCell, behind_cons, behind_nil, leftCell, rightCell, carry,
              carryCell, before, slotCell, riseEdge, riseCell, MonoidalCategory.tensorHom_def,
              path, listObj, appIso, whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.trans_hom,
              Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, List.cons_append, List.nil_append,
              slotObj, σ, ev', tail, W, T, Br, X, N]
            monoidal
      _ = 𝟙 ((m ⊗ (d ⊗ path [Q])) ⊗ (i ⊗ T)) ⊗≫ m ◁ (d ◁ (N.β i hi (path [Q])).inv) ▷ T ⊗≫
          m ◁ (N.β i hi d).inv ▷ (path [Q] ⊗ T) ⊗≫
          (m ⊗ (i ⊗ d)) ◁ (@ExactPairing.coevaluation C _ _ (bᘁ : C) b _ ▷ (path [Q] ⊗ T) ≫
            ((bᘁ : C) ⊗ b) ◁ σ) ⊗≫ (m ⊗ (i ⊗ (d ⊗ (bᘁ : C)))) ◁ ev' ⊗≫
          Br ▷ W ⊗≫ (S.action.F g).obj (i ⊗ (d ⊗ (bᘁ : C))) ◁ tail ▷ path [Q] ⊗≫
          𝟙 ((S.action.F g).obj (i ⊗ (d ⊗ (bᘁ : C))) ⊗ (m ⊗ path [Q])) := by
            rw [← whisker_exchange]
            monoidal
      _ = _ := by
            rw [← whisker_exchange]
            simp only [ev', W]
            monoidal
  rw [key, ExactPairing.evaluation_coevaluation'']
  have : IsIso Br := inferInstanceAs (IsIso (Iso.hom _))
  have : IsSplitEpi tail := by dsimp only [tail, monoidalComp]; infer_instance
  dsimp only [monoidalComp, σ]
  repeat' first
    | infer_instance
    | exact @IsSplitEpi.of_iso _ _ _ _ (𝟙 _) (IsIso.id _)
    | refine isSplitEpi_comp ?_ ?_

variable [MonoidalPreadditive C] (c : ∀ g, (S.grading.component g).FullSubcategory)
  (hdim : ∀ g, scalarDim k (col S c g) ≠ 0)

include hdim

/-- The cells of a gap split. -/
theorem isSplitEpi_gapMap (u g m ut mt : G) (h : u = m * g) (R : C) :
    IsSplitEpi (gapMap S c u g m ut mt h R) := by
  have := isSplitEpi_fallEdge k hunit (col S c m) (col S c g) (hdim u)
  have := isSplitEpi_riseEdge k hunit (col S c mt) (hdim g) (hdim ut)
  have := @isSplitEpi_before _ _ _ _ _ _ [col S c ut] (.ofCrossed S) _ (face_mem S c h)
    ‹IsSplitEpi (fallEdge (col S c u) _ _)›
  have := isSplitEpi_behind [col S c m] (riseEdge (col S c mt) (col S c g) (col S c ut))
  rw [gapMap]
  exact isSplitEpi_comp (isSplitEpi_sweep _ _) (isSplitEpi_sweep _ _)

variable {ι : Type} (d : ι → G) (r : Rim G) {last : G} (obj : ι → C)
  (hobj : ∀ a, S.grading.component 1 (obj a))

/-- The cells of a slot split. -/
theorem isSplitEpi_slotMap (a : ι) (m mt bt : G) (R : C) :
    IsSplitEpi (slotMap S c d obj hobj a m mt bt R) := by
  have := isSplitEpi_fallEdge k hunit (col S c (d a)) (col S c bt) (hdim mt)
  have := isSplitEpi_behind [col S c m] (fallEdge (col S c mt) (col S c (d a)) (col S c bt))
  have := isSplitEpi_slot S hunit (col S c (d a)) (col S c 1) (obj a) (col S c bt)
    (hobj a) (path_mem S c m) (faceDual_mem S c (mul_one m).symm) (hdim m)
  rw [slotMap]
  exact isSplitEpi_comp (isSplitEpi_sweep _ _) (isSplitEpi_sweep_pair _ _ R)

/-- The contraction of the remaining slots splits. -/
theorem isSplitEpi_tailMap (R : C) : ∀ (u ut : G) (l : List (Block G ι))
    (h : IsRowFrom d r last u ut l), IsSplitEpi (tailMap S c d r obj hobj u ut l h R)
  | u, ut, [], h => by
    have := isSplitEpi_fallEdge k hunit (col S c r.gf) (col S c r.ft) (hdim r.gt)
    have := isSplitEpi_behind [col S c r.bg]
      (fallEdge (col S c r.gt) (col S c r.gf) (col S c r.ft))
    rw [tailMap_nil]
    exact isSplitEpi_comp (isSplitEpi_sweep _ R)
      (@isSplitEpi_whiskerRight _ _ _ _ _ (λ_ _).inv inferInstance R)
  | u, ut, s :: l, h => by
    have ih := isSplitEpi_comp (isSplitEpi_gapMap S hunit c hdim s.leg (nextGap last l)
      (nextLeg r l) s.behindTop (nextTop r l) h.2.2.2.gap_eq _)
      (isSplitEpi_tailMap R s.leg s.behindTop l h.2.2.2)
    rw [tailMap_cons]
    exact isSplitEpi_comp (isSplitEpi_slotMap S hunit c hdim d obj hobj _ _ _ _ _)
      (isSplitEpi_comp (@isSplitEpi_whiskerLeft _ _ _ _ _ _ ih _)
        (isSplitEpi_comp (@IsSplitEpi.of_iso _ _ _ _ (α_ _ _ _).inv inferInstance)
          (@isSplitEpi_whiskerRight _ _ _ _ _ (α_ _ _ _).inv inferInstance R)))

/-- **The contraction of the page splits.** -/
theorem isSplitEpi_pageMap (row : Row G ι) (h : IsRow d r row) (R : C) :
    IsSplitEpi (pageMap S c d r obj hobj row h R) := by
  have := isSplitEpi_riseEdge k hunit (col S c r.bw) (hdim r.bv) (hdim r.vw)
  have := @isSplitEpi_before _ _ _ _ _ _ [col S c r.wt] (.ofCrossed S)
    (riseEdge (col S c r.bw) (col S c r.bv) (col S c r.vw)) (faceDual_mem S c h.1) ‹_›
  rw [pageMap_eq]
  exact isSplitEpi_comp (isSplitEpi_sweep _ _)
    (isSplitEpi_comp (isSplitEpi_gapMap S hunit c hdim _ _ _ _ _ h.2.gap_eq _)
      (isSplitEpi_tailMap S hunit c hdim d r obj hobj R _ _ _ h.2))

end DefectTQFT.BookPage

end
