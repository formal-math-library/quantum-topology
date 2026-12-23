import Canon.HigherFusion.Condensation.Proofs.Presheaves.Enrichment
import Canon.HigherFusion.Condensation.Proofs.Presheaves.NerveHom
import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.CollageEvaluation
import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.MarkedAction
import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.TwoShape
import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.WordAction

/-!
# The walking adjunction in the nerve of the family of the collages

The words of a cell of the walking adjunction act by concatenation from the collage at the end of
a segment to the one at its start, so strictly on the members of the family of the collages.

## Main definitions

* `HigherFusion.AdjunctionOver.collageShape`: the map out of the walking adjunction.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

attribute [local instance] Functor.functorCategoryMonoidalClosed

namespace HigherFusion

open Canon Canon.MultiSimplicialSpace HigherFusion.Condensation WordCollage

attribute [local implicit_reducible] FamilyOver

section Concat

variable {a b : ℕ} (w : FreeAdjunctionCell a b) {i j l : Fin (a + 1)}

/-- Concatenation with the words of a segment, on chains. -/
def concatNerve (h : i ≤ j) :
    (Δ[b] : SSet.{0}) ⊗ nerve (WordCollage (w.atTwo j)) ⟶ nerve (WordCollage (w.atTwo i)) where
  app _ := ↾fun x ↦
    (Functor.prod' (SSet.stdSimplex.objEquiv x.1).toOrderHom.monotone.functor x.2) ⋙ w.concat h
  naturality _ _ _ := rfl

theorem concatNerve_self (i : Fin (a + 1)) : concatNerve w (le_refl i) = snd _ _ := by
  refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  change Functor.prod' _ _ ⋙ w.concat (le_refl i) = x.2
  rw [FreeAdjunctionCell.concat_self]
  rfl

theorem concatNerve_trans (h : i ≤ j) (h' : j ≤ l) :
    lift (fst _ _) (concatNerve w h') ≫ concatNerve w h = concatNerve w (h.trans h') := by
  refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  change _ = Functor.prod' _ _ ⋙ w.concat (h.trans h')
  rw [← FreeAdjunctionCell.concat_trans]
  rfl

theorem concatNerve_mem_leftWords (h : i ≤ j) (d : SimplexCategoryᵒᵖ)
    (r : (Δ[b] : SSet.{0}).obj d) (x : (nerve (WordCollage (w.atTwo j))).obj d)
    (hx : x ∈ ((leftWords (w.atTwo j)).preimage (𝟙 _)).obj d) :
    (concatNerve w h).app d
        ((r, x) : (Δ[b] : SSet.{0}).obj d × (nerve (WordCollage (w.atTwo j))).obj d) ∈
      ((leftWords (w.atTwo i)).preimage (𝟙 _)).obj d :=
  fun q ↦ hx q

theorem concatNerve_mem_unitEdges (h : i ≤ j) (r : (Δ[b] : SSet.{0}) _⦋0⦌)
    (x : (nerve (WordCollage (w.atTwo j))) _⦋1⦌) (hx : x ∈ unitEdges (w.atTwo j)) :
    (actAt (concatNerve w h) r).app _ x ∈ unitEdges (w.atTwo i) :=
  FreeAdjunctionCell.isUnitArrow_concat (w := w) h ((SSet.stdSimplex.objEquiv r).toOrderHom 0) hx

theorem concatNerve_mem_counitEdges (h : i ≤ j) (r : (Δ[b] : SSet.{0}) _⦋0⦌)
    (x : (nerve (WordCollage (w.atTwo j))) _⦋1⦌) (hx : x ∈ counitEdges (w.atTwo j)) :
    (actAt (concatNerve w h) r).app _ x ∈ counitEdges (w.atTwo i) :=
  FreeAdjunctionCell.isCounitArrow_concat (w := w) h ((SSet.stdSimplex.objEquiv r).toOrderHom 0) hx

end Concat

/-- The shape of morphisms at an index maps to the simplex of its entry. -/
def shapeProj (k : MultiSimplex 1) (l : SimplexCategory) :
    (levelShape.{0} 1).obj (k, l) ⟶ innerCylinder (SSet.stdSimplex.obj (k 0)) where
  app _ :=
    { app := fun _ ↦ ↾fun e ↦ SSet.stdSimplex.objEquiv.symm (e.1.down.unop 1)
      naturality := fun _ _ _ ↦ rfl }
  naturality _ _ _ := rfl

theorem shapeProj_naturality {k k' : MultiSimplex 1} {l l' : SimplexCategory} (φ : k' ⟶ k)
    (ψ : l' ⟶ l) :
    (levelShape.{0} 1).map ((φ, ψ) : (k', l') ⟶ (k, l)) ≫ shapeProj k l =
      shapeProj k' l' ≫ innerCylinderMap (SSet.stdSimplex.map (φ 0)) :=
  rfl

theorem shapeProj_map {k k' : MultiSimplex 1} {l l' : SimplexCategory} (φ : k' ⟶ k)
    (ψ : l' ⟶ l) :
    ((levelShape.{0} 1).map ((φ, 𝟙 l') : (k', l') ⟶ (k, l')) ≫
        (levelShape.{0} 1).map ((𝟙 k, ψ) : (k, l') ⟶ (k, l))) ≫ shapeProj k l =
      shapeProj k' l' ≫ innerCylinderMap (SSet.stdSimplex.map (φ 0)) :=
  (congrArg (· ≫ shapeProj k l) (((levelShape.{0} 1).map_comp _ _).symm.trans
    (congrArg (levelShape.{0} 1).map (Prod.ext (Category.comp_id φ) (Category.id_comp ψ))))).trans
    (shapeProj_naturality φ ψ)

namespace AdjunctionOver

variable {B : MultiSimplicialSpace.{0} 2} {E₀ E₁ : Over B} (A : AdjunctionOver E₀ E₁)
  (hB : IsInjectivelyFibrant B) (h₀ : FibredColumns E₀) (h₁ : FibredColumns E₁)

/-- The family of the collages. -/
noncomputable abbrev collageFamily : Bool → Over B :=
  fun s ↦ A.collageMember hB h₀ h₁ s

variable {a : ℕ} {i j : Fin (a + 1)}

/-- Concatenation with the words of a segment acts on the members of the family. -/
noncomputable def collageAct {b : ℕ} (w : FreeAdjunctionCell a b) (h : i ≤ j) :
    (A.collageMember hB h₀ h₁ (w.atTwo i)).left ⊗ innerCylinder Δ[b] ⟶
      (A.collageMember hB h₀ h₁ (w.atTwo j)).left :=
  A.markedAct hB h₀ h₁ (concatNerve_mem_leftWords w h) (concatNerve_mem_unitEdges w h)
    (concatNerve_mem_counitEdges w h)

theorem collageAct_w {b : ℕ} (w : FreeAdjunctionCell a b) (h : i ≤ j) :
    A.collageAct hB h₀ h₁ w h ≫ (A.collageMember hB h₀ h₁ (w.atTwo j)).hom =
      fst _ _ ≫ (A.collageMember hB h₀ h₁ (w.atTwo i)).hom :=
  A.markedAct_w hB h₀ h₁ _ _ _

theorem markedAct_congr {N N' W : SSet.{0}} {L₀ : N.Subcomplex} {M U : Set (N _⦋1⦌)}
    {L₁ : N'.Subcomplex} {M' U' : Set (N' _⦋1⦌)} {c c' : W ⊗ N' ⟶ N} (e : c = c')
    (hL : ∀ d (w : W.obj d) (x : N'.obj d), x ∈ (L₁.preimage (𝟙 N')).obj d →
      c.app d ((w, x) : W.obj d × N'.obj d) ∈ (L₀.preimage (𝟙 N)).obj d)
    (hM : ∀ w, ∀ x ∈ M', (actAt c w).app _ x ∈ M) (hU : ∀ w, ∀ x ∈ U', (actAt c w).app _ x ∈ U) :
    A.markedAct hB h₀ h₁ hL hM hU =
      A.markedAct hB h₀ h₁ (L₀ := L₀) (M := M) (U := U) (L₁ := L₁) (M' := M') (U' := U')
        (c := c') (e ▸ hL) (e ▸ hM) (e ▸ hU) := by
  subst e
  rfl

theorem collageAct_self {b : ℕ} (w : FreeAdjunctionCell a b) (i : Fin (a + 1)) :
    A.collageAct hB h₀ h₁ w (le_refl i) = fst _ _ :=
  (A.markedAct_congr hB h₀ h₁ (concatNerve_self w i) _ _ _).trans
    (A.markedAct_snd' hB h₀ h₁ _ _ _)

theorem collageAct_trans {b : ℕ} (w : FreeAdjunctionCell a b) {l : Fin (a + 1)} (h : i ≤ j)
    (h' : j ≤ l) :
    lift (A.collageAct hB h₀ h₁ w h) (snd _ _) ≫ A.collageAct hB h₀ h₁ w h' =
      A.collageAct hB h₀ h₁ w (h.trans h') :=
  (A.markedAct_comp hB h₀ h₁ _ _ _ _ _ _
    (concatNerve_trans w h h' ▸ concatNerve_mem_leftWords w (h.trans h'))
    (concatNerve_trans w h h' ▸ concatNerve_mem_unitEdges w (h.trans h'))
    (concatNerve_trans w h h' ▸ concatNerve_mem_counitEdges w (h.trans h'))).trans
    (A.markedAct_congr hB h₀ h₁ (concatNerve_trans w h h') _ _ _)

/-- A segment of a cell, as a morphism of the family. -/
noncomputable def collageHom (k : MultiSimplex 1) (l : SimplexCategory)
    (w : FreeAdjunctionCell a (k 0).len) (h : i ≤ j) :
    ((mapsAlongLevels (A.collageMember hB h₀ h₁ (w.atTwo i))
      (A.collageMember hB h₀ h₁ (w.atTwo j))).obj (op k)).obj (op l) :=
  ⟨(A.collageMember hB h₀ h₁ (w.atTwo i)).left ◁ shapeProj k l ≫ A.collageAct hB h₀ h₁ w h,
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (A.collageAct_w hB h₀ h₁ w h)).trans
      (CartesianMonoidalCategory.whiskerLeft_fst_assoc _ _ _))⟩

/-- The segments of a cell, as a chain of morphisms of the family. -/
noncomputable def collageChain (k : MultiSimplex 1) (l : SimplexCategory)
    (w : FreeAdjunctionCell a (k 0).len) :
    ComposableArrows (LevelCat (FamilyOver (A.collageFamily hB h₀ h₁)) (op k) (op l)) a where
  obj i := w.atTwo i
  map e := A.collageHom hB h₀ h₁ k l w (leOfHom e)
  map_id i := Subtype.ext ((congrArg (_ ≫ ·) (A.collageAct_self hB h₀ h₁ w i)).trans
    (CartesianMonoidalCategory.whiskerLeft_fst _ _))
  map_comp {i j q} e e' := Subtype.ext (by
    change (A.collageMember hB h₀ h₁ (w.atTwo i)).left ◁ shapeProj k l ≫
        A.collageAct hB h₀ h₁ w ((leOfHom e).trans (leOfHom e')) =
      lift ((A.collageMember hB h₀ h₁ (w.atTwo i)).left ◁ shapeProj k l ≫
          A.collageAct hB h₀ h₁ w (leOfHom e)) (snd _ _) ≫
        (A.collageMember hB h₀ h₁ (w.atTwo j)).left ◁ shapeProj k l ≫
          A.collageAct hB h₀ h₁ w (leOfHom e')
    rw [← A.collageAct_trans hB h₀ h₁ w (leOfHom e) (leOfHom e'),
      CartesianMonoidalCategory.lift_whiskerLeft_assoc, ← Category.assoc]
    exact congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _
      (by simp only [Category.assoc, CartesianMonoidalCategory.lift_fst])
      (by simp only [Category.assoc, CartesianMonoidalCategory.lift_snd,
        CartesianMonoidalCategory.whiskerLeft_snd])))

theorem collageAct_restrict {b b' : SimplexCategory} (φ : b' ⟶ b) {a' : SimplexCategory}
    (w : FreeAdjunctionCell a'.len b.len) {i j : Fin (a'.len + 1)} (h : i ≤ j) :
    (A.collageMember hB h₀ h₁ (w.atTwo i)).left ◁ innerCylinderMap (SSet.stdSimplex.map φ) ≫
        A.collageAct hB h₀ h₁ w h =
      A.collageAct hB h₀ h₁ (w.restrict (𝟙 a') φ) h :=
  A.markedAct_naturality hB h₀ h₁ (concatNerve_mem_leftWords w h) (concatNerve_mem_unitEdges w h)
    (concatNerve_mem_counitEdges w h) (SSet.stdSimplex.map φ)
    (concatNerve_mem_leftWords (w.restrict (𝟙 a') φ) h)
    (concatNerve_mem_unitEdges (w.restrict (𝟙 a') φ) h)
    (concatNerve_mem_counitEdges (w.restrict (𝟙 a') φ) h)

/-- The chains change with the index as the cells do. -/
theorem collageChain_map {m : SimplexCategory} {k k' : MultiSimplex 1} {l l' : SimplexCategory}
    (φ : k' ⟶ k) (ψ : l' ⟶ l) (w : FreeAdjunctionCell m.len (k 0).len) :
    A.collageChain hB h₀ h₁ k l w ⋙ LevelCat.map φ.op ψ.op =
      A.collageChain hB h₀ h₁ k' l' (w.restrict (𝟙 m) (φ 0)) :=
  Functor.hext (fun _ ↦ rfl) fun i j e ↦ heq_of_eq (Subtype.ext (by
    change (A.collageMember hB h₀ h₁ (w.atTwo i)).left ◁
        (levelShape.{0} 1).map ((φ, 𝟙 l') : (k', l') ⟶ (k, l')) ≫
          (A.collageMember hB h₀ h₁ (w.atTwo i)).left ◁
            (levelShape.{0} 1).map ((𝟙 k, ψ) : (k, l') ⟶ (k, l)) ≫
          (A.collageMember hB h₀ h₁ (w.atTwo i)).left ◁ shapeProj k l ≫
            A.collageAct hB h₀ h₁ w (leOfHom e) =
      (A.collageMember hB h₀ h₁ (w.atTwo i)).left ◁ shapeProj k' l' ≫
        A.collageAct hB h₀ h₁ (w.restrict (𝟙 m) (φ 0)) (leOfHom e)
    rw [← A.collageAct_restrict hB h₀ h₁ (φ 0) w (leOfHom e),
      ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
    exact (congrArg (· ≫ _) ((congrArg (_ ◁ ·) (shapeProj_map φ ψ)).trans
      (MonoidalCategory.whiskerLeft_comp _ (shapeProj k' l') _))).trans (Category.assoc _ _ _)))

/-- **The walking adjunction in the nerve of the family of the collages.** -/
noncomputable def collageShape :
    adjunctionShape₂ ⟶
      (enrichedNerve (n := 1) (FamilyOver (A.collageFamily hB h₀ h₁)) :
        MultiSimplicialSpace.{0} 2) where
  app K :=
    { app := fun l ↦ ↾fun (w : adjunctionCells₂.obj K) ↦
        A.collageChain hB h₀ h₁ (fun q ↦ K.unop q.succ) l.unop w
      naturality := fun _ _ ψ ↦ ConcreteCategory.hom_ext _ _
        fun (w : adjunctionCells₂.obj K) ↦
        ((A.collageChain_map hB h₀ h₁ (m := K.unop 0) (k := fun q ↦ K.unop q.succ) (𝟙 _) ψ.unop
          w).symm :) }
  naturality K _ f := SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _
    fun (w : adjunctionCells₂.obj K) ↦
    ((congrArg (fun c : ComposableArrows _ (K.unop 0).len ↦
        c.whiskerLeft (f.unop 0).toOrderHom.monotone.functor)
      (A.collageChain_map hB h₀ h₁ (m := K.unop 0) (fun q ↦ f.unop q.succ) (𝟙 l.unop) w)).symm :)

end AdjunctionOver

end HigherFusion
