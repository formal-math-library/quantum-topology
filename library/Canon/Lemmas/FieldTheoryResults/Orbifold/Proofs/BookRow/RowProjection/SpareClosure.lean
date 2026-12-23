/-
The spare segments at the two ends of a region.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.RowProjection.SpareFlip
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.RowProjection.FlipUndo

/-!
# The spare segments at the ends of a region

A coupon `E` that uses an end line of a segment, between morphisms into the pipe of the segment
and out of it that sum to the identity on the core, no longer depends on the segment: the line
closes on `E` through the action of `A` on what lies beside it, and the object of `C_A` passes.

## Main definitions

* `FieldTheoryResults.Orbifold.rightClosure`, `FieldTheoryResults.Orbifold.leftClosure`: the end line closed on `E`.

## Main results

* `FieldTheoryResults.Orbifold.spareRight_closure`: the segment on the right of the region.
* `FieldTheoryResults.Orbifold.spareLeft_closure`: the segment on the left of the region.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT
  DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SpecialOrbifoldDatum.CrossingObject

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}
  {X : D.CrossingObject} {N N' Z Z' P : C}

/-- The line at the right end of a coupon closed on it through a right action on the rest. -/
def rightClosure (E : N ⊗ D.T ⟶ N' ⊗ D.T) (r : N' ⊗ D.A ⟶ N') : N ⟶ N' :=
  loop θ (N ◁ D.bubbleWeight ≫ E ≫ contraction r D.bimodule.actLeft)

/-- The dual line at the left end of a coupon closed on it through a left action on the rest. -/
def leftClosure (E : (D.Tᘁ : C) ⊗ Z ⟶ (D.Tᘁ : C) ⊗ Z') (l : D.A ⊗ Z' ⟶ Z') : Z ⟶ Z' :=
  (λ_ Z).inv ≫ η_ D.T (D.Tᘁ : C) ▷ Z ≫ (α_ D.T (D.Tᘁ : C) Z).hom ≫
    D.T ◁ (E ≫ contraction (dualActLeft D.bimodule.actLeft) l) ≫
      (α_ D.T (D.Tᘁ : C) Z').inv ≫
        (D.bubbleWeight ▷ (D.Tᘁ : C) ≫ evaluationTwisted θ D.T) ▷ Z' ≫ (λ_ Z').hom

variable (X) in
/-- A loop is widened past the crossings of an object of `C_A`. -/
theorem sigma_bend (i : Fin 2) :
    D.bendCrossing (X.sigma i) ≫ reversedWeight D X.bimodule ▷ (D.Tᘁ : C) ≫
        D.bendCrossingBar (X.sigmaBar i) =
      contraction (dualActLeft D.bimodule.actLeft) X.bimodule.actLeft ≫
        (D.Tᘁ : C) ◁ reversedWeight D X.bimodule :=
  bend_bendBar (X.isCrossing_sigma i) (X.isCrossingBar_sigmaBar i) (X.sigma_sigmaBar i)
    (X.sigmaBar_sigma i) (slide_vertexAt (isWeightlessCrossing_sigma X) i)
    (slideBar_vertexAt (isWeightlessCrossing_sigma X) i)

/-- **The line round an object of `C_A` slides off**, closing on the coupon beside it. -/
theorem loop_sigma_right (i : Fin 2) (E : N ⊗ D.T ⟶ N' ⊗ D.T) {r : N' ⊗ D.A ⟶ N'}
    {π : N' ⊗ X.X ⟶ P} (hπ : IsBalancedPairing r X.bimodule.actLeft π) :
    loop θ ((α_ N X.X D.T).hom ≫ N ◁ X.sigma i ≫ (α_ N D.T X.X).inv ≫ E ▷ X.X ≫
        (α_ N' D.T X.X).hom ≫ N' ◁ (X.sigmaBar i ≫ X.X ◁ D.bubbleWeight) ≫
          (α_ N' X.X D.T).inv) ≫ π =
      rightClosure E r ▷ X.X ≫ π := by
  let g := reversedWeight D X.bimodule
  let g' := reversedWeightInv D X.bimodule
  let W := D.bubbleWeight
  let U : C := (D.Tᘁ : C)
  let E' : D.T ⊗ U ⟶ 𝟙_ C := evaluationTwisted θ D.T
  have ha : IsCentralEnd (D.psi.inv ≫ D.psi.inv) :=
    D.isCentralEnd_psi_inv.comp D.isCentralEnd_psi_inv
  have gl : D.A ◁ g ≫ X.bimodule.actLeft = X.bimodule.actLeft ≫ g := by
    simp only [g, reversedWeight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [actRightBy_actLeft X.bimodule.actLeft_actRight,
      reassoc_of% whiskerLeft_actLeftBy X.bimodule.mul_actLeft ha.mul_left ha.mul_right]
  have low : X.X ◁ W ≫ X.sigma i = g' ▷ D.T ≫ X.sigma i ≫ W ▷ X.X ≫ D.T ◁ g := by
    rw [← bubbleWeight_crossing (X.isCrossing_sigma i), ← comp_whiskerRight_assoc,
      reversedWeightInv_comp, id_whiskerRight, Category.id_comp]
  have turn : loop θ ((α_ N X.X D.T).hom ≫ N ◁ X.sigma i ≫ (α_ N D.T X.X).inv ≫ E ▷ X.X ≫
        (α_ N' D.T X.X).hom ≫ N' ◁ (X.sigmaBar i ≫ X.X ◁ W) ≫ (α_ N' X.X D.T).inv) =
      N ◁ g' ≫ loop θ ((α_ N X.X D.T).hom ≫ N ◁ X.sigma i ≫ (α_ N D.T X.X).inv ≫
        (N ◁ W ≫ E) ▷ X.X ≫ (α_ N' D.T X.X).hom ≫ N' ◁ (D.T ◁ g ≫ X.sigmaBar i) ≫
          (α_ N' X.X D.T).inv) := by
    rw [← loop_whiskerRight_comp]
    have e : ∀ F : (N ⊗ X.X) ⊗ D.T ⟶ N' ⊗ (X.X ⊗ D.T),
        loop θ (F ≫ N' ◁ (X.X ◁ W) ≫ (α_ N' X.X D.T).inv) =
          loop θ ((N ⊗ X.X) ◁ W ≫ F ≫ (α_ N' X.X D.T).inv) := fun F => by
      rw [loop_whiskerLeft_comm]
      simp
    refine Eq.trans (congrArg (loop θ) ?_) ((e ((α_ N X.X D.T).hom ≫ N ◁ X.sigma i ≫
      (α_ N D.T X.X).inv ≫ E ▷ X.X ≫ (α_ N' D.T X.X).hom ≫ N' ◁ X.sigmaBar i)).trans
        (congrArg (loop θ) ?_))
    · simp
    calc
      _ = 𝟙 _ ⊗≫ N ◁ (X.X ◁ W ≫ X.sigma i) ⊗≫ E ▷ X.X ⊗≫ N' ◁ X.sigmaBar i ⊗≫ 𝟙 _ := by
        monoidal
      _ = 𝟙 _ ⊗≫ N ◁ (g' ▷ D.T ≫ X.sigma i ≫ W ▷ X.X) ⊗≫
          ((N ⊗ D.T) ◁ g ≫ E ▷ X.X) ⊗≫ N' ◁ X.sigmaBar i ⊗≫ 𝟙 _ := by rw [low]; monoidal
      _ = _ := by rw [whisker_exchange]; monoidal
  rw [turn, loop_bend_right, sigma_bend]
  let K : N ⟶ N' ⊗ D.A := 𝟙 _ ⊗≫ N ◁ η_ D.T U ⊗≫ (N ◁ W ≫ E) ▷ U ⊗≫
    N' ◁ coLeft D.bimodule.actLeft ▷ U ⊗≫ N' ◁ D.A ◁ E' ⊗≫ 𝟙 _
  have bal : N' ◁ X.bimodule.actLeft ≫ π = (α_ N' D.A X.X).inv ≫ r ▷ X.X ≫ π := by
    unfold IsBalancedPairing at hπ
    rw [hπ, Iso.inv_hom_id_assoc]
  rw [← coRight_contraction (dualActLeft D.bimodule.actLeft) X.bimodule.actLeft]
  calc
    _ = 𝟙 _ ⊗≫ N ◁ g' ⊗≫ N ◁ η_ D.T U ▷ X.X ⊗≫ (N ◁ W ≫ E) ▷ (U ⊗ X.X) ⊗≫
        N' ◁ (D.T ◁ coRight (dualActLeft D.bimodule.actLeft)) ▷ X.X ⊗≫
          N' ◁ ((D.T ⊗ U) ◁ (X.bimodule.actLeft ≫ g) ≫ E' ▷ X.X) ⊗≫ π := by
      simp only [g, g', W, E', U]; monoidal
    _ = 𝟙 _ ⊗≫ N ◁ g' ⊗≫ N ◁ η_ D.T U ▷ X.X ⊗≫ (N ◁ W ≫ E) ▷ (U ⊗ X.X) ⊗≫
        N' ◁ (D.T ◁ coRight (dualActLeft D.bimodule.actLeft) ≫ (α_ D.T U D.A).inv ≫
          E' ▷ D.A) ▷ X.X ⊗≫ N' ◁ (X.bimodule.actLeft ≫ g) ⊗≫ π := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ N ◁ g' ⊗≫ (K ▷ X.X ≫ (N' ⊗ D.A) ◁ g) ⊗≫
        N' ◁ X.bimodule.actLeft ⊗≫ π := by
      simp only [E', U, ← bendInput_coLeft D.isRibbon D.symmetric,
        bendInput_evaluationTwisted D.isRibbon]
      rw [← gl]
      simp only [K, E', U]; monoidal
    _ = 𝟙 _ ⊗≫ N ◁ (g' ≫ g) ⊗≫ K ▷ X.X ⊗≫ (N' ◁ X.bimodule.actLeft ≫ π) := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (K ≫ r) ▷ X.X ⊗≫ π := by
      rw [bal, reversedWeightInv_comp]; monoidal
    _ = _ := by
      have hK : K ≫ r = rightClosure E r := by
        symm
        rw [rightClosure, ← coLeft_contraction]
        calc
          _ = 𝟙 _ ⊗≫ N ◁ η_ D.T U ⊗≫ (N ◁ W ≫ E) ▷ U ⊗≫
              N' ◁ coLeft D.bimodule.actLeft ▷ U ⊗≫
                (r ▷ (D.T ⊗ U) ≫ N' ◁ E') ⊗≫ 𝟙 _ := by
            simp only [loop, W, E', U]; monoidal
          _ = _ := by rw [← whisker_exchange]; simp only [K, W, E', U]; monoidal
      rw [hK]; monoidal

/-- **A line round an object of `C_A` on the left slides off**, closing on the coupon beside it. -/
theorem below_closure_left (E : (D.Tᘁ : C) ⊗ Z ⟶ (D.Tᘁ : C) ⊗ Z') {l : D.A ⊗ Z' ⟶ Z'}
    {π : X.X ⊗ Z' ⟶ P} (hπ : IsBalancedPairing X.bimodule.actRight l π) :
    (𝟙 _ ⊗≫ (X.X ◁ η_ D.T (D.Tᘁ : C)) ▷ Z ⊗≫ X.below ▷ ((D.Tᘁ : C) ⊗ Z) ⊗≫
        (X.X ⊗ D.T) ◁ E ⊗≫
          (X.X ◁ (D.bubbleWeight ▷ (D.Tᘁ : C) ≫ evaluationTwisted θ D.T)) ▷ Z' ⊗≫ 𝟙 _) ≫ π =
      X.X ◁ leftClosure E l ≫ π := by
  let U : C := (D.Tᘁ : C)
  let W := D.bubbleWeight
  let E' : D.T ⊗ U ⟶ 𝟙_ C := evaluationTwisted θ D.T
  have co : W ≫ coLeft D.bimodule.actLeft = coLeft D.bimodule.actLeft ≫ D.A ◁ W :=
    coLeft_natural D.actLeft_bubbleWeight
  have bal : X.bimodule.actRight ▷ Z' ≫ π = (α_ X.X D.A Z').hom ≫ X.X ◁ l ≫ π := hπ
  rw [CrossingObject.below, ← coLeft_contraction]
  calc
    _ = 𝟙 _ ⊗≫ (X.X ◁ η_ D.T U) ▷ Z ⊗≫ X.X ◁ coLeft D.bimodule.actLeft ▷ (U ⊗ Z) ⊗≫
        (X.bimodule.actRight ▷ ((D.T ⊗ U) ⊗ Z) ≫
          X.X ◁ (𝟙 ((D.T ⊗ U) ⊗ Z) ⊗≫ D.T ◁ E ⊗≫ (W ▷ U ≫ E') ▷ Z' ⊗≫ 𝟙 Z')) ⊗≫ π := by
      simp only [W, E', U]; monoidal
    _ = 𝟙 _ ⊗≫ (X.X ◁ η_ D.T U) ▷ Z ⊗≫ X.X ◁ coLeft D.bimodule.actLeft ▷ (U ⊗ Z) ⊗≫
        X.X ◁ D.A ◁ (𝟙 ((D.T ⊗ U) ⊗ Z) ⊗≫ D.T ◁ E ⊗≫ (W ▷ U ≫ E') ▷ Z' ⊗≫ 𝟙 Z') ⊗≫
          (X.bimodule.actRight ▷ Z' ≫ π) := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (X.X ◁ η_ D.T U) ▷ Z ⊗≫
        X.X ◁ (coLeft D.bimodule.actLeft ▷ (U ⊗ Z) ≫ (D.A ⊗ D.T) ◁ E) ⊗≫
          X.X ◁ (D.A ◁ W) ▷ (U ⊗ Z') ⊗≫ X.X ◁ D.A ◁ E' ▷ Z' ⊗≫ X.X ◁ l ⊗≫ π := by
      rw [bal]; monoidal
    _ = 𝟙 _ ⊗≫ (X.X ◁ η_ D.T U) ▷ Z ⊗≫ X.X ◁ D.T ◁ E ⊗≫
        X.X ◁ (coLeft D.bimodule.actLeft ≫ D.A ◁ W) ▷ (U ⊗ Z') ⊗≫
          X.X ◁ D.A ◁ E' ▷ Z' ⊗≫ X.X ◁ l ⊗≫ π := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [← co]
      simp only [leftClosure, MonoidalCategory.whiskerLeft_comp, Category.assoc, contraction_cap]
      simp only [W, E', U]; monoidal

/-- A loop of the bubble around the identity is a scalar. -/
theorem lineLoop_id (i : Fin 2) :
    lineLoop i (𝟙 X.X) = ((D.phi ^ (-2 : ℤ) : kˣ) : k) • 𝟙 X.X := by
  have e : D.average X.below = 𝟙 X.X := average_contraction D X.bimodule.actRight_one
  rw [lineLoop, throughLine, MonoidalCategory.whiskerLeft_id, Category.id_comp, X.sigma_sigmaBar,
    loop_whiskerLeft_comm, ← e, average, smul_smul, ← Units.val_mul]
  simp [zpow_neg]

/-- A lift absorbs the contraction of its line with what it surrounds. -/
theorem stageLift_contraction (i : Fin 2) {M : C} {l : D.A ⊗ M ⟶ M} (g : X.X ⟶ M)
    (hg : D.A ◁ g ≫ l = X.bimodule.actLeft ≫ g) :
    stageLift i g ≫ contraction (D.actAt i) l ▷ (D.Tᘁ : C) = stageLift i g := by
  rw [stageLift, ← tensorRightHomEquiv_naturality, Category.assoc]
  have n := contraction_natural (f := 𝟙 D.T) (r := D.actAt i) (r' := D.actAt i) (by simp) hg
  rw [id_tensorHom] at n
  rw [n]
  exact congrArg _ (X.sigma_above_assoc i _)

variable [IsIdempotentComplete C] {S : C}

/-- A coupon at the left end of a segment leaves two loops of the lines. -/
theorem spareRight_loop (E : N ⊗ D.T ⟶ N' ⊗ D.T) (p : X.X ⟶ S) (q : S ⟶ X.X) :
    N ◁ ((pipeLift p).1 ≫ segmentIncl D S ≫ (α_ D.T (innerPipe D S) (D.Tᘁ : C)).hom) ≫
        (α_ N D.T _).inv ≫ E ▷ (innerPipe D S ⊗ (D.Tᘁ : C)) ≫ (α_ N' D.T _).hom ≫
          N' ◁ ((α_ D.T (innerPipe D S) (D.Tᘁ : C)).inv ≫ segmentProj D S ≫ (pipeColift q).1) =
      loop θ ((α_ N X.X D.T).hom ≫ N ◁ X.sigma 0 ≫ (α_ N D.T X.X).inv ≫ E ▷ X.X ≫
        (α_ N' D.T X.X).hom ≫
          N' ◁ (D.T ◁ lineLoop 1 (p ≫ q) ≫ X.sigmaBar 0 ≫ X.X ◁ D.bubbleWeight) ≫
            (α_ N' X.X D.T).inv) := by
  let U : C := (D.Tᘁ : C)
  let v := dualFlip D D.vertex
  let v' := dualFlip D D.vertexBar
  have flips : stageLift (X := X) 0 (stageLift 1 p) ≫ onTail D.T (D.T ⊗ S) (v ≫ v') =
      stageLift 0 (stageLift 1 p) := by
    rw [← pipeLift_incl]
    simp only [v, v', dualFlip_vertex_vertexBar]
    exact (Category.assoc _ _ _).trans (congrArg ((pipeLift p).1 ≫ ·) (pipeIncl_contraction D S))
  have inl : (pipeLift p).1 ≫ segmentIncl D S =
      stageLift 0 (stageLift 1 p) ≫ onTail D.T (D.T ⊗ S) v := by
    rw [← pipeLift_incl]
    exact (Category.assoc _ _ _).symm
  have out : segmentProj D S ≫ (pipeColift q).1 =
      onTail D.T (D.T ⊗ S) v' ≫ stageColift 0 (stageColift 1 q) := by
    rw [← pipeProj_colift]
    exact Category.assoc _ _ _
  rw [← Category.assoc (pipeLift p).1, inl, out, ← stageLift_colift]
  calc
    _ = 𝟙 _ ⊗≫ N ◁ stageLift 0 (stageLift 1 p) ⊗≫
        ((N ⊗ D.T) ◁ ((α_ (D.T ⊗ S) U U).hom ≫ (D.T ⊗ S) ◁ v ≫ (α_ (D.T ⊗ S) U U).inv) ≫
          E ▷ (innerPipe D S ⊗ U)) ⊗≫
        N' ◁ (onTail D.T (D.T ⊗ S) v' ≫ stageColift 0 (stageColift 1 q)) := by
      simp only [onTail, U, v, v']; monoidal
    _ = 𝟙 _ ⊗≫ N ◁ stageLift 0 (stageLift 1 p) ⊗≫ E ▷ (innerPipe D S ⊗ U) ⊗≫
        N' ◁ (onTail D.T (D.T ⊗ S) (v ≫ v') ≫ stageColift 0 (stageColift 1 q)) := by
      rw [whisker_exchange]; simp only [onTail, U, v, v']; monoidal
    _ = 𝟙 _ ⊗≫ N ◁ stageLift 0 (stageLift 1 p) ⊗≫
        ((N ⊗ D.T) ◁ ((α_ (D.T ⊗ S) U U).hom ≫ (D.T ⊗ S) ◁ (v ≫ v') ≫
          (α_ (D.T ⊗ S) U U).inv) ≫ E ▷ (innerPipe D S ⊗ U)) ⊗≫
        N' ◁ stageColift 0 (stageColift 1 q) := by
      rw [whisker_exchange]; simp only [onTail, U]; monoidal
    _ = 𝟙 _ ⊗≫ N ◁ (stageLift 0 (stageLift 1 p) ≫ onTail D.T (D.T ⊗ S) (v ≫ v')) ⊗≫
        E ▷ (innerPipe D S ⊗ U) ⊗≫ N' ◁ stageColift 0 (stageColift 1 q) := by
      simp only [onTail, U]; monoidal
    _ = 𝟙 _ ⊗≫ N ◁ X.X ◁ η_ D.T U ⊗≫ N ◁ X.sigma 0 ▷ U ⊗≫
        ((N ⊗ D.T) ◁ stageLift 1 p ≫ E ▷ innerPipe D S) ▷ U ⊗≫
        N' ◁ stageColift 0 (stageColift 1 q) := by
      rw [flips]
      simp only [stageLift, tensorRightHomEquiv, Equiv.coe_fn_mk, U]; monoidal
    _ = _ := by
      rw [whisker_exchange]
      simp only [loop, stageColift, U]; monoidal

/-- A coupon at the right end of a segment leaves two loops of the lines. -/
theorem spareLeft_loop (E : (D.Tᘁ : C) ⊗ Z ⟶ (D.Tᘁ : C) ⊗ Z') (p : X.X ⟶ S) (q : S ⟶ X.X) :
    ((pipeLift p).1 ≫ segmentIncl D S) ▷ Z ≫
        (α_ (D.T ⊗ innerPipe D S) (D.Tᘁ : C) Z).hom ≫ (D.T ⊗ innerPipe D S) ◁ E ≫
          (α_ (D.T ⊗ innerPipe D S) (D.Tᘁ : C) Z').inv ≫
            (segmentProj D S ≫ (pipeColift q).1) ▷ Z' =
      𝟙 _ ⊗≫ (X.X ◁ η_ D.T (D.Tᘁ : C)) ▷ Z ⊗≫
        (X.sigma 1 ≫ D.T ◁ lineLoop 0 (p ≫ q) ≫ X.sigmaBar 1) ▷ ((D.Tᘁ : C) ⊗ Z) ⊗≫
          (X.X ⊗ D.T) ◁ E ⊗≫
            (X.X ◁ (D.bubbleWeight ▷ (D.Tᘁ : C) ≫ evaluationTwisted θ D.T)) ▷ Z' ⊗≫ 𝟙 _ := by
  let U : C := (D.Tᘁ : C)
  let H : innerPipe D S ⟶ X.X := stageColift 0 q
  have head : stageLift (X := X) 1 (stageLift 0 p) ≫
      onHead S U U (D.vertex ≫ D.vertexBar) = stageLift 1 (stageLift 0 p) := by
    have e : onHead S U U (D.vertex ≫ D.vertexBar) =
        contraction (D.actAt 1)
          (actFirstLeft (actFirstLeft D.bimodule.actLeft S) U) ▷ U := by
      rw [D.vertex_vertexBar, DefectTQFT.contraction_actFirstLeft,
        DefectTQFT.contraction_actFirstLeft]
      simp [onHead]
    rw [e]
    exact stageLift_contraction 1 _ (stageLift_left 0 p)
  have inl : (pipeLift p).1 ≫ segmentIncl D S =
      stageLift 1 (stageLift 0 p) ≫ onHead S U U D.vertex := by
    rw [← stageLift_flip, ← pipeLift_incl]
    exact (Category.assoc _ _ _).symm
  have out : segmentProj D S ≫ (pipeColift q).1 =
      onHead S U U D.vertexBar ≫ stageColift 1 H := by
    rw [← stageColift_flip, ← pipeProj_colift]
    exact Category.assoc _ _ _
  rw [inl, out, ← stageLift_colift]
  let hd : D.T ⊗ innerPipe D S ⟶ D.T ⊗ innerPipe D S :=
    (α_ D.T (D.T ⊗ S) U).inv ≫ ((α_ D.T D.T S).inv ≫ D.vertex ▷ S ≫ (α_ D.T D.T S).hom) ▷ U ≫
      (α_ D.T (D.T ⊗ S) U).hom
  calc
    _ = 𝟙 _ ⊗≫ stageLift 1 (stageLift 0 p) ▷ Z ⊗≫
        (hd ▷ (U ⊗ Z) ≫ (D.T ⊗ innerPipe D S) ◁ E) ⊗≫
          (onHead S U U D.vertexBar ≫ stageColift 1 H) ▷ Z' := by
      simp only [onHead, hd, U]; monoidal
    _ = 𝟙 _ ⊗≫ stageLift 1 (stageLift 0 p) ▷ Z ⊗≫ (D.T ⊗ innerPipe D S) ◁ E ⊗≫
          (onHead S U U (D.vertex ≫ D.vertexBar) ≫ stageColift 1 H) ▷ Z' := by
      rw [← whisker_exchange]; simp only [onHead, hd, U]; monoidal
    _ = 𝟙 _ ⊗≫ stageLift 1 (stageLift 0 p) ▷ Z ⊗≫
        ((D.T ⊗ innerPipe D S) ◁ E ≫ ((α_ D.T (D.T ⊗ S) U).inv ≫
          ((α_ D.T D.T S).inv ≫ (D.vertex ≫ D.vertexBar) ▷ S ≫ (α_ D.T D.T S).hom) ▷ U ≫
            (α_ D.T (D.T ⊗ S) U).hom) ▷ (U ⊗ Z')) ⊗≫ stageColift 1 H ▷ Z' := by
      simp only [onHead, U]; monoidal
    _ = 𝟙 _ ⊗≫ (stageLift 1 (stageLift 0 p) ≫ onHead S U U (D.vertex ≫ D.vertexBar)) ▷ Z ⊗≫
        (D.T ⊗ innerPipe D S) ◁ E ⊗≫ stageColift 1 H ▷ Z' := by
      rw [whisker_exchange]; simp only [onHead, U]; monoidal
    _ = 𝟙 _ ⊗≫ (X.X ◁ η_ D.T U) ▷ Z ⊗≫
        (X.sigma 1 ≫ D.T ◁ stageLift 0 p) ▷ (U ⊗ Z) ⊗≫
          ((D.T ⊗ innerPipe D S) ◁ E ≫ (D.T ◁ H ≫ X.sigmaBar 1) ▷ (U ⊗ Z')) ⊗≫
            (X.X ◁ (D.bubbleWeight ▷ U ≫ evaluationTwisted θ D.T)) ▷ Z' ⊗≫ 𝟙 _ := by
      rw [head]
      simp only [stageLift, stageColift, tensorRightHomEquiv, Equiv.coe_fn_mk, H, U]; monoidal
    _ = _ := by
      rw [whisker_exchange]; simp only [H, U]; monoidal

variable {J : Type*} [Fintype J] {S : J → C}

/-- **The spare segment on the right of a region**, summed to the identity of its object: its
line closes on the coupon and the object passes. -/
theorem spareRight_closure (c : J → k) (p : ∀ j, X.X ⟶ S j) (q : ∀ j, S j ⟶ X.X)
    (hsum : ∑ j, c j • (p j ≫ q j) = 𝟙 X.X) (E : N ⊗ D.T ⟶ N' ⊗ D.T) {r : N' ⊗ D.A ⟶ N'}
    {π : N' ⊗ X.X ⟶ P} (hπ : IsBalancedPairing r X.bimodule.actLeft π) :
    (∑ j, c j •
      (N ◁ ((pipeLift (p j)).1 ≫ segmentIncl D (S j) ≫
          (α_ D.T (innerPipe D (S j)) (D.Tᘁ : C)).hom) ≫ (α_ N D.T _).inv ≫
        E ▷ (innerPipe D (S j) ⊗ (D.Tᘁ : C)) ≫ (α_ N' D.T _).hom ≫
          N' ◁ ((α_ D.T (innerPipe D (S j)) (D.Tᘁ : C)).inv ≫ segmentProj D (S j) ≫
            (pipeColift (q j)).1))) ≫ π =
      ((D.phi ^ (-2 : ℤ) : kˣ) : k) • (rightClosure E r ▷ X.X ≫ π) := by
  let L : (X.X ⟶ X.X) →ₗ[k] (N ⊗ X.X ⟶ N' ⊗ X.X) :=
    { toFun := fun f => loop θ ((α_ N X.X D.T).hom ≫ N ◁ X.sigma 0 ≫ (α_ N D.T X.X).inv ≫
        E ▷ X.X ≫ (α_ N' D.T X.X).hom ≫
          N' ◁ (D.T ◁ lineLoop 1 f ≫ X.sigmaBar 0 ≫ X.X ◁ D.bubbleWeight) ≫
            (α_ N' X.X D.T).inv)
      map_add' := fun f f' => by simp [lineLoop, throughLine, loop]
      map_smul' := fun a f => by simp [lineLoop, throughLine, loop] }
  have hL : ∀ j, L (p j ≫ q j) = _ := fun j => (spareRight_loop E (p j) (q j)).symm
  simp only [← hL, ← map_smul, ← map_sum, hsum]
  simp only [L, LinearMap.coe_mk, AddHom.coe_mk, lineLoop_id, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  rw [← loop_sigma_right 0 E hπ]
  simp [loop]

/-- **The spare segment on the left of a region**, summed to the identity of its object. -/
theorem spareLeft_closure (c : J → k) (p : ∀ j, X.X ⟶ S j) (q : ∀ j, S j ⟶ X.X)
    (hsum : ∑ j, c j • (p j ≫ q j) = 𝟙 X.X)
    (E : (D.Tᘁ : C) ⊗ Z ⟶ (D.Tᘁ : C) ⊗ Z') {l : D.A ⊗ Z' ⟶ Z'}
    {π : X.X ⊗ Z' ⟶ P} (hπ : IsBalancedPairing X.bimodule.actRight l π) :
    (∑ j, c j • (((pipeLift (p j)).1 ≫ segmentIncl D (S j)) ▷ Z ≫
        (α_ (D.T ⊗ innerPipe D (S j)) (D.Tᘁ : C) Z).hom ≫ (D.T ⊗ innerPipe D (S j)) ◁ E ≫
          (α_ (D.T ⊗ innerPipe D (S j)) (D.Tᘁ : C) Z').inv ≫
            (segmentProj D (S j) ≫ (pipeColift (q j)).1) ▷ Z')) ≫ π =
      ((D.phi ^ (-2 : ℤ) : kˣ) : k) • (X.X ◁ leftClosure E l ≫ π) := by
  let L : (X.X ⟶ X.X) →ₗ[k] (X.X ⊗ Z ⟶ X.X ⊗ Z') :=
    { toFun := fun f => 𝟙 _ ⊗≫ (X.X ◁ η_ D.T (D.Tᘁ : C)) ▷ Z ⊗≫
        (X.sigma 1 ≫ D.T ◁ lineLoop 0 f ≫ X.sigmaBar 1) ▷ ((D.Tᘁ : C) ⊗ Z) ⊗≫
          (X.X ⊗ D.T) ◁ E ⊗≫
            (X.X ◁ (D.bubbleWeight ▷ (D.Tᘁ : C) ≫ evaluationTwisted θ D.T)) ▷ Z' ⊗≫ 𝟙 _
      map_add' := fun f f' => by simp [lineLoop, throughLine, loop, monoidalComp]
      map_smul' := fun a f => by simp [lineLoop, throughLine, loop, monoidalComp] }
  have hL : ∀ j, L (p j ≫ q j) = _ := fun j => (spareLeft_loop E (p j) (q j)).symm
  simp only [← hL, ← map_smul, ← map_sum, hsum]
  rw [← below_closure_left E hπ]
  simp [L, lineLoop_id, monoidalComp]
  rw [← comp_whiskerRight_assoc (X.sigma 1 ▷ _), ← comp_whiskerRight (X.sigma 1),
    X.sigma_sigmaBar]

end FieldTheoryResults.Orbifold

end
