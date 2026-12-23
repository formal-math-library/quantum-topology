/-
An averaged region between summed spare segments.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.RowProjection.PairAverage
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.RowProjection.RegionAverage

/-!
# An averaged region between summed spare segments

An averaged coupon of a region, between morphisms into the pipes of the segments at the two ends
and out of them that sum to the identities, is an average on the middle of the region alone,
beside the two objects of the ends: the two end lines of the region close on the coupon.

## Main definitions

* `FieldTheoryResults.Orbifold.regionClosure`: a coupon of a region closed at both ends on its middle.

## Main results

* `FieldTheoryResults.Orbifold.spare_bracket`: the bracket of an averaged region.
* `FieldTheoryResults.Orbifold.spare_bracket_segments`: the same with the middle slots as segments.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT
  DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SpecialOrbifoldDatum.CrossingObject

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}
  {X X' Y Y' : D.CrossingObject}

/-- A coupon of a region closed on the middle by the lines at its two ends. -/
def regionClosure (Y : D.CrossingObject) (E : regionStrands D Y.X ⟶ regionStrands D Y.X) :
    Y.X ⟶ Y.X :=
  leftClosure
    (rightClosure ((α_ (D.Tᘁ : C) Y.X D.T).hom ≫ E ≫ (α_ (D.Tᘁ : C) Y.X D.T).inv)
      (actSecondRight Y.bimodule.actRight (D.Tᘁ : C)))
    Y.bimodule.actLeft

variable [IsIdempotentComplete C]

attribute [local instance] CrossingObject.monoidalCategory

/-- A product of morphisms on the strands of the products. -/
theorem tensorHom_pairIncl (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g : X ⊗ Y ⟶ X' ⊗ Y').1 ≫ pairIncl X' Y' = pairIncl X Y ≫ (f.1 ⊗ₘ g.1) := by
  refine (pairIncl_proj_assoc X Y _).symm.trans ?_
  rw [pairProj_tensorHom_assoc, pairProj_incl, contraction_natural f.2.2.1 g.2.1,
    reassoc_of% pairIncl_comp_contraction]

/-- A morphism beside an object on the strands of the products. -/
theorem whiskerLeft_pairIncl (X : D.CrossingObject) (g : Y ⟶ Y') :
    (X ◁ g : X ⊗ Y ⟶ X ⊗ Y').1 ≫ pairIncl X Y' = pairIncl X Y ≫ X.X ◁ g.1 := by
  have h := tensorHom_pairIncl (𝟙 X) g
  rwa [id_tensorHom, id_fst, id_tensorHom] at h

/-- A coupon with a segment beside it closed on the left is the closure beside it. -/
theorem leftClosure_pair (K : (D.Tᘁ : C) ⊗ Y.X ⟶ (D.Tᘁ : C) ⊗ Y.X) (X : D.CrossingObject) :
    leftClosure ((D.Tᘁ : C) ◁ pairIncl Y X ≫ (α_ (D.Tᘁ : C) Y.X X.X).inv ≫ K ▷ X.X ≫
        (α_ (D.Tᘁ : C) Y.X X.X).hom ≫ (D.Tᘁ : C) ◁ pairProj Y X)
      (pairObject Y X).bimodule.actLeft =
      pairIncl Y X ≫ leftClosure K Y.bimodule.actLeft ▷ X.X ≫ pairProj Y X := by
  let U : C := (D.Tᘁ : C)
  let E' : D.T ⊗ U ⟶ 𝟙_ C := evaluationTwisted θ D.T
  let d := dualActLeft D.bimodule.actLeft
  have n : U ◁ pairProj Y X ≫ contraction d (pairObject Y X).bimodule.actLeft =
      (α_ U Y.X X.X).inv ≫ contraction d Y.bimodule.actLeft ▷ X.X ≫ (α_ U Y.X X.X).hom ≫
        U ◁ pairProj Y X := by
    have h := contraction_natural (f := 𝟙 U) (r := d) (r' := d)
      (by rw [id_whiskerRight, Category.id_comp, Category.comp_id]) (pairProj_left Y X)
    rw [id_tensorHom, DefectTQFT.contraction_actFirstLeft] at h
    simpa using h
  unfold leftClosure
  simp only [Category.assoc]
  rw [n]
  calc
    _ = 𝟙 _ ⊗≫ (η_ D.T U ▷ (pairObject Y X).X ≫ (D.T ⊗ U) ◁ pairIncl Y X) ⊗≫
        (D.T ◁ (K ≫ contraction d Y.bimodule.actLeft)) ▷ X.X ⊗≫
          ((D.T ⊗ U) ◁ pairProj Y X ≫
            (D.bubbleWeight ▷ U ≫ E') ▷ (pairObject Y X).X) ⊗≫ 𝟙 _ := by
      simp only [U, E']; monoidal
    _ = _ := by
      rw [← whisker_exchange, whisker_exchange (f := D.bubbleWeight ▷ U ≫ E')]
      simp only [U, E', d]; monoidal

variable [IsAlgClosed k] [TensorCat.IsFusion k C]

omit [IsIdempotentComplete C] in
/-- The average is homogeneous. -/
theorem averageMap_smul (a : k) (f : X.X ⟶ Y.X) : averageMap (a • f) = a • averageMap f := by
  have h := averageMap_naturality (a • 𝟙 X) f (𝟙 Y)
  simpa [smul_fst, id_fst] using h

omit [IsIdempotentComplete C] in
/-- The average of a weighted sum. -/
theorem averageMap_sum_smul {J : Type*} [Fintype J] (c : J → k) (f : J → (X.X ⟶ Y.X)) :
    averageMap (∑ j, c j • f j) = ∑ j, c j • averageMap (f j) := by
  classical
  let F : (X.X ⟶ Y.X) →+ (X ⟶ Y) :=
    AddMonoidHom.mk' averageMap fun f g => averageMap_add f g
  change F (∑ j, c j • f j) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => averageMap_smul (c j) (f j)

variable {J L : Type*} [Fintype J] [Fintype L] {S₀ : J → C} {S₁ : L → C}
  {X₀ X₁ : D.CrossingObject}

/-- **An averaged region between summed spare segments** averages its coupon, closed at both
ends, on the middle. -/
theorem spare_bracket (c : J → k) (p : ∀ j, X₀.X ⟶ S₀ j) (q : ∀ j, S₀ j ⟶ X₀.X)
    (hsum : ∑ j, c j • (p j ≫ q j) = 𝟙 X₀.X) (c' : L → k) (p' : ∀ l, X₁.X ⟶ S₁ l)
    (q' : ∀ l, S₁ l ⟶ X₁.X) (hsum' : ∑ l, c' l • (p' l ≫ q' l) = 𝟙 X₁.X)
    (E : regionStrands D Y.X ⟶ regionStrands D Y.X) :
    ∑ j, ∑ l, (c j * c' l) •
        ((pipeLift (p j) ⊗ₘ Y ◁ pipeLift (p' l)) ≫
          (averageMap (blockIncl D (S₀ j) (S₁ l) Y ≫ regionEmbed D (S₀ j) (S₁ l) E ≫
            blockProj D (S₀ j) (S₁ l) Y) :
            pipeObject D (S₀ j) ⊗ (Y ⊗ pipeObject D (S₁ l)) ⟶
              pipeObject D (S₀ j) ⊗ (Y ⊗ pipeObject D (S₁ l))) ≫
          (pipeColift (q j) ⊗ₘ Y ◁ pipeColift (q' l))) =
      ((D.phi ^ (-4 : ℤ) : kˣ) : k) •
        (X₀ ◁ (averageMap (regionClosure Y E) ▷ X₁) : X₀ ⊗ (Y ⊗ X₁) ⟶ X₀ ⊗ (Y ⊗ X₁)) := by
  let U : C := (D.Tᘁ : C)
  let N : C := U ⊗ Y.X
  let e : N ⊗ D.T ⟶ N ⊗ D.T := (α_ U Y.X D.T).hom ≫ E ≫ (α_ U Y.X D.T).inv
  let right (l : L) : N ⊗ X₁.X ⟶ N ⊗ X₁.X :=
    N ◁ ((pipeLift (p' l)).1 ≫ segmentIncl D (S₁ l) ≫
        (α_ D.T (innerPipe D (S₁ l)) U).hom) ≫ (α_ N D.T _).inv ≫
      e ▷ (innerPipe D (S₁ l) ⊗ U) ≫ (α_ N D.T _).hom ≫
        N ◁ ((α_ D.T (innerPipe D (S₁ l)) U).inv ≫ segmentProj D (S₁ l) ≫
          (pipeColift (q' l)).1)
  let middle : (N ⊗ X₁.X ⟶ N ⊗ X₁.X) →ₗ[k]
      (U ⊗ (pairObject Y X₁).X ⟶ U ⊗ (pairObject Y X₁).X) :=
    { toFun := fun F => U ◁ pairIncl Y X₁ ≫ (α_ U Y.X X₁.X).inv ≫ F ≫
        (α_ U Y.X X₁.X).hom ≫ U ◁ pairProj Y X₁
      map_add' := fun F F' => by simp
      map_smul' := fun a F => by simp }
  let left (j : J) : (U ⊗ (pairObject Y X₁).X ⟶ U ⊗ (pairObject Y X₁).X) →ₗ[k]
      (X₀.X ⊗ (pairObject Y X₁).X ⟶ X₀.X ⊗ (pairObject Y X₁).X) :=
    { toFun := fun M => ((pipeLift (p j)).1 ≫ segmentIncl D (S₀ j)) ▷ (pairObject Y X₁).X ≫
        (α_ (D.T ⊗ innerPipe D (S₀ j)) U _).hom ≫ (D.T ⊗ innerPipe D (S₀ j)) ◁ M ≫
          (α_ (D.T ⊗ innerPipe D (S₀ j)) U _).inv ≫
            (segmentProj D (S₀ j) ≫ (pipeColift (q j)).1) ▷ (pairObject Y X₁).X
      map_add' := fun M M' => by simp
      map_smul' := fun a M => by simp }
  have shape : ∀ j l,
      ((pipeLift (p j) ⊗ₘ Y ◁ pipeLift (p' l)) ≫
          (averageMap (blockIncl D (S₀ j) (S₁ l) Y ≫ regionEmbed D (S₀ j) (S₁ l) E ≫
            blockProj D (S₀ j) (S₁ l) Y) :
            pipeObject D (S₀ j) ⊗ (Y ⊗ pipeObject D (S₁ l)) ⟶
              pipeObject D (S₀ j) ⊗ (Y ⊗ pipeObject D (S₁ l))) ≫
          (pipeColift (q j) ⊗ₘ Y ◁ pipeColift (q' l))) =
        averageMap (pairIncl X₀ (pairObject Y X₁) ≫ left j (middle (right l)) ≫
          pairProj X₀ (pairObject Y X₁)) := fun j l => by
    refine (averageMap_naturality _ _ _).symm.trans (congrArg averageMap ?_)
    simp only [blockIncl, blockProj, Category.assoc]
    have hu : (pipeLift (p j) ⊗ₘ Y ◁ pipeLift (p' l)).1 ≫
        pairIncl (pipeObject D (S₀ j)) (pairObject Y (pipeObject D (S₁ l))) =
        pairIncl X₀ (pairObject Y X₁) ≫ ((pipeLift (p j)).1 ⊗ₘ (Y ◁ pipeLift (p' l)).1) :=
      tensorHom_pairIncl _ _
    have hv : pairProj (pipeObject D (S₀ j)) (pairObject Y (pipeObject D (S₁ l))) ≫
        (pipeColift (q j) ⊗ₘ Y ◁ pipeColift (q' l)).1 =
        ((pipeColift (q j)).1 ⊗ₘ (Y ◁ pipeColift (q' l)).1) ≫
          pairProj X₀ (pairObject Y X₁) :=
      pairProj_tensorHom _ _
    refine (reassoc_of% hu) _ |>.trans ?_
    refine congrArg (pairIncl X₀ (pairObject Y X₁) ≫ ·) ?_
    rw [hv]
    simp only [← Category.assoc]
    refine congrArg (· ≫ pairProj X₀ (pairObject Y X₁)) ?_
    simp only [Category.assoc]
    rw [tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom]
    have inY : (Y ◁ pipeLift (p' l)).1 ≫ pairIncl Y (pipeObject D (S₁ l)) =
        pairIncl Y X₁ ≫ Y.X ◁ (pipeLift (p' l)).1 :=
      whiskerLeft_pairIncl _ _
    have outY : (Y.X ◁ segmentProj D (S₁ l) ≫ pairProj Y (pipeObject D (S₁ l))) ≫
        (Y ◁ pipeColift (q' l)).1 =
        Y.X ◁ segmentProj D (S₁ l) ≫ Y.X ◁ (pipeColift (q' l)).1 ≫ pairProj Y X₁ :=
      (Category.assoc ..).trans (congrArg (_ ≫ ·) (pairProj_whiskerLeft _ _))
    rw [reassoc_of% inY, outY]
    simp only [left, middle, right, LinearMap.coe_mk, AddHom.coe_mk, e, N, U]
    simp only [MonoidalCategory.tensorHom_def, regionEmbed, blockShift]
    calc
      _ = 𝟙 _ ⊗≫ (((pipeLift (p j)).1 ≫ segmentIncl D (S₀ j)) ▷ (pairObject Y X₁).X) ⊗≫
          (D.T ⊗ innerPipe D (S₀ j)) ◁ (D.Tᘁ : C) ◁
            (pairIncl Y X₁ ≫ Y.X ◁ (pipeLift (p' l)).1 ≫ Y.X ◁ segmentIncl D (S₁ l)) ⊗≫
          (D.T ⊗ innerPipe D (S₀ j)) ◁ (E ▷ (innerPipe D (S₁ l) ⊗ (D.Tᘁ : C))) ⊗≫
          (((segmentProj D (S₀ j) ≫ (pipeColift (q j)).1)) ▷
              (Y.X ⊗ pipeStrands D (S₁ l)) ≫
            X₀.X ◁ (Y.X ◁ segmentProj D (S₁ l) ≫ Y.X ◁ (pipeColift (q' l)).1 ≫
              pairProj Y X₁)) ⊗≫ 𝟙 _ := by
        monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal
  have hright : (∑ l, c' l • right l) ≫ (α_ U Y.X X₁.X).hom ≫ U ◁ pairProj Y X₁ =
      ((D.phi ^ (-2 : ℤ) : kˣ) : k) •
        (rightClosure e (actSecondRight Y.bimodule.actRight U) ▷ X₁.X ≫
          (α_ U Y.X X₁.X).hom ≫ U ◁ pairProj Y X₁) := by
    refine spareRight_closure c' p' q' hsum' e ?_
    have b := pairProj_isBalanced Y X₁
    unfold IsBalancedPairing at b ⊢
    simp only [actSecondRight, comp_whiskerRight, Category.assoc]
    calc
      _ = 𝟙 _ ⊗≫ U ◁ (Y.bimodule.actRight ▷ X₁.X ≫ pairProj Y X₁) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [b]; monoidal
  have hmid : middle (∑ l, c' l • right l) = ((D.phi ^ (-2 : ℤ) : kˣ) : k) •
      middle (rightClosure e (actSecondRight Y.bimodule.actRight U) ▷ X₁.X) := by
    simp only [middle, LinearMap.coe_mk, AddHom.coe_mk, hright, Linear.comp_smul]
  have total : ∑ j, c j • (left j (middle (∑ l, c' l • right l)) ≫
      pairProj X₀ (pairObject Y X₁)) = ((D.phi ^ (-4 : ℤ) : kˣ) : k) •
        (X₀.X ◁ (pairIncl Y X₁ ≫ regionClosure Y E ▷ X₁.X ≫ pairProj Y X₁) ≫
          pairProj X₀ (pairObject Y X₁)) := by
    simp only [hmid, map_smul, Linear.smul_comp, smul_comm (_ : k) ((D.phi ^ (-2 : ℤ) : kˣ) : k),
      ← Finset.smul_sum]
    have h := spareLeft_closure c p q hsum
      (middle (rightClosure e (actSecondRight Y.bimodule.actRight U) ▷ X₁.X))
      (pairProj_isBalanced X₀ (pairObject Y X₁))
    simp only [Preadditive.sum_comp, Linear.smul_comp] at h
    simp only [left, LinearMap.coe_mk, AddHom.coe_mk] at h ⊢
    rw [h, smul_smul, ← Units.val_mul, ← zpow_add]
    simp only [middle, LinearMap.coe_mk, AddHom.coe_mk, leftClosure_pair, U]
    rfl
  simp only [shape]
  have lin : averageMap (pairIncl X₀ (pairObject Y X₁) ≫ ∑ j, c j •
      (left j (middle (∑ l, c' l • right l)) ≫ pairProj X₀ (pairObject Y X₁))) =
      ∑ j, ∑ l, (c j * c' l) • averageMap (pairIncl X₀ (pairObject Y X₁) ≫
        left j (middle (right l)) ≫ pairProj X₀ (pairObject Y X₁)) := by
    simp only [map_sum, map_smul, Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp,
      Linear.comp_smul]
    simp only [averageMap_sum_smul]
    simp only [Finset.smul_sum, smul_smul]
  refine lin.symm.trans ?_
  rw [total, Linear.comp_smul, averageMap_smul, averageMap_whiskerLeft,
    averageMap_whiskerRight]

/-- **An averaged region of segments between summed spare segments** averages its coupon on the
pipes of the middle slots. -/
theorem spare_bracket_segments (c : J → k) (p : ∀ j, X₀.X ⟶ S₀ j) (q : ∀ j, S₀ j ⟶ X₀.X)
    (hsum : ∑ j, c j • (p j ≫ q j) = 𝟙 X₀.X) (c' : L → k) (p' : ∀ l, X₁.X ⟶ S₁ l)
    (q' : ∀ l, S₁ l ⟶ X₁.X) (hsum' : ∑ l, c' l • (p' l ≫ q' l) = 𝟙 X₁.X)
    {m : ℕ} (S : Fin (m + 1) → C)
    (E : regionStrands D (slotsObj fun s => pipeStrands D (S s)) ⟶
      regionStrands D (slotsObj fun s => pipeStrands D (S s))) :
    let Y : D.CrossingObject := slotsObj fun s => pipeObject D (S s)
    ∑ j, ∑ l, (c j * c' l) •
        ((pipeLift (p j) ⊗ₘ Y ◁ pipeLift (p' l)) ≫
          (averageMap (segmentsIncl D (S₀ j) (S₁ l) S ≫ regionEmbed D (S₀ j) (S₁ l) E ≫
            segmentsProj D (S₀ j) (S₁ l) S) :
            pipeObject D (S₀ j) ⊗ (Y ⊗ pipeObject D (S₁ l)) ⟶
              pipeObject D (S₀ j) ⊗ (Y ⊗ pipeObject D (S₁ l))) ≫
          (pipeColift (q j) ⊗ₘ Y ◁ pipeColift (q' l))) =
      ((D.phi ^ (-4 : ℤ) : kˣ) : k) • (X₀ ◁ (averageMap (regionClosure Y
          ((D.Tᘁ : C) ◁ rowIncl S ▷ D.T ≫ E ≫ (D.Tᘁ : C) ◁ rowProj S ▷ D.T)) ▷ X₁) :
        X₀ ⊗ (Y ⊗ X₁) ⟶ X₀ ⊗ (Y ⊗ X₁)) := by
  intro Y
  rw [← spare_bracket c p q hsum c' p' q' hsum']
  simp only [segmentsIncl, segmentsProj, regionEmbed_comp, Category.assoc]
  rfl

end FieldTheoryResults.Orbifold

end
