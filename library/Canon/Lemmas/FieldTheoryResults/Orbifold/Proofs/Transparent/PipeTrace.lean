/-
The trace of an object around the strands of the pipes.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Pipe.PipeObject
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Transparent.PeelTrace
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Transparent.Walls
import Canon.Lemmas.TensorCat.HomTrace

/-!
# The trace of an object around the pipes

An object of `C_A` crosses the strands `(T ⊗ (T ⊗ a ⊗ T*)) ⊗ T*` of a pipe forth by its crossing
onto the second sheet of the outer strands, back by those onto the first sheet, and braids with
`a`.  The left strands close to two walls and the killing identity of `C` leaves an element
enclosed by them, which vanishes.  The maps at the right strands play no part.

## Main definitions

* `FieldTheoryResults.Orbifold.pipeFront`, `FieldTheoryResults.Orbifold.pipeBack`: the two crossings.

## Main results

* `FieldTheoryResults.Orbifold.ribbonTrace_pipeFront_pipeBack`: the trace as a loop around `a`.
* `FieldTheoryResults.Orbifold.sum_dim_mul_ribbonTrace_pipeFront_pipeBack_eq_zero`: the vanishing.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT
  SpecialOrbifoldDatum SpecialOrbifoldDatum.CrossingObject

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : SpecialOrbifoldDatum k θ} (X : D.CrossingObject)

/-- The crossing of `X` over the strands of a pipe in front, given at the outer right strand. -/
def pipeFront (fo : X.X ⊗ (D.Tᘁ : C) ⟶ (D.Tᘁ : C) ⊗ X.X) (a : C) :
    X.X ⊗ pipeStrands D a ⟶ pipeStrands D a ⊗ X.X :=
  crossPairBar (crossPairBar (X.sigma 1) (β_ X.X (innerPipe D a)).hom) fo

/-- The crossing of `X` back over the strands of a pipe, given at the two right strands, with
the weights beside `a` and left of `X`. -/
def pipeBack (gi go : (D.Tᘁ : C) ⊗ X.X ⟶ X.X ⊗ (D.Tᘁ : C)) (a : C) :
    pipeStrands D a ⊗ X.X ⟶ X.X ⊗ pipeStrands D a :=
  crossPair (crossPair (X.sigmaBar 0) (crossPair
      (crossPair (X.sigmaBar 0 ≫ X.X ◁ D.weightAt 1) (β_ a X.X).hom) gi)) go ≫
    actLeftBy X.bimodule.actLeft (D.psi.hom ≫ D.psi.hom) ▷ _

/-- The left loop of the inner wall. -/
def innerLoop : X.X ⟶ X.X :=
  loopLeft θ (X.sigmaBar 0 ≫ X.X ◁ D.weightAt 1 ≫ (β_ X.X D.T).hom)

/-- The left loop of the outer wall. -/
def outerLoop : X.X ⟶ X.X :=
  loopLeft θ (X.sigmaBar 0 ≫ actLeftBy X.bimodule.actLeft (D.psi.hom ≫ D.psi.hom) ▷ D.T ≫
    X.sigma 1)

/-- **The trace around a pipe** is that of the walls and a loop around `a`. -/
theorem ribbonTrace_pipeFront_pipeBack (fo : X.X ⊗ (D.Tᘁ : C) ⟶ (D.Tᘁ : C) ⊗ X.X)
    (gi go : (D.Tᘁ : C) ⊗ X.X ⟶ X.X ⊗ (D.Tᘁ : C)) (a : C) :
    TensorCat.ribbonTrace θ (pipeFront X fo a ≫ pipeBack X gi go a) =
      TensorCat.ribbonTrace θ ((innerLoop X ≫ outerLoop X ≫ loop θ (fo ≫ go) ≫
          loop θ ((β_ X.X (D.Tᘁ : C)).hom ≫ gi)) ≫
        @Pivotal.encircle C _ _ _ a aᘁ _ (TensorCat.twistedPairing θ a) X.X) := by
  have hθ := D.isRibbon
  let v := actLeftBy X.bimodule.actLeft (D.psi.hom ≫ D.psi.hom)
  let i₀ := X.sigmaBar 0 ≫ X.X ◁ D.weightAt 1
  let M := outerLoop X
  let Ro := loop θ (fo ≫ go)
  let Ri := loop θ ((β_ X.X (D.Tᘁ : C)).hom ≫ gi)
  let I := crossPair (crossPair i₀ (β_ a X.X).hom) gi
  have e₁ : TensorCat.ribbonTrace θ (pipeFront X fo a ≫ pipeBack X gi go a) =
      TensorCat.ribbonTrace θ ((β_ X.X (innerPipe D a)).hom ≫ I ≫ (M ≫ Ro) ▷ _) := by
    have h : ∀ R : X.X ⟶ X.X, crossPairBar (X.sigma 1) (β_ X.X (innerPipe D a)).hom ≫
        (D.T ⊗ innerPipe D a) ◁ R = crossPairBar (X.sigma 1)
          (R ▷ _ ≫ (β_ X.X (innerPipe D a)).hom) := fun R => by
      rw [crossPairBar_whiskerLeft, ← BraidedCategory.braiding_naturality_left]
    rw [pipeFront, pipeBack, crossPair_whiskerRight, ribbonTrace_peelRight hθ.1, reassoc_of% h,
      crossPair_whiskerRight, ribbonTrace_peelLeft hθ]
    simp only [Category.assoc]
    rw [show loopLeft θ (X.sigmaBar 0 ≫
      actLeftBy X.bimodule.actLeft (D.psi.hom ≫ D.psi.hom) ▷ D.T ≫ X.sigma 1) = M from rfl,
      show loop θ (fo ≫ go) = Ro from rfl, TensorCat.ribbonTrace_comm]
    simp only [Category.assoc, comp_whiskerRight, I, i₀]
  have e₂ : TensorCat.ribbonTrace θ
      ((β_ X.X (innerPipe D a)).hom ≫ I ≫ (M ≫ Ro) ▷ _) =
      TensorCat.ribbonTrace θ ((β_ X.X (D.T ⊗ a)).hom ≫ crossPair i₀ (β_ a X.X).hom ≫
        (M ≫ Ro ≫ Ri) ▷ _) := by
    rw [braiding_tensor_eq_crossPairBar X.X (D.T ⊗ a), crossPair_whiskerRight,
      ribbonTrace_peelRight hθ.1, show loop θ ((β_ X.X (D.Tᘁ : C)).hom ≫ gi) = Ri from rfl,
      ← BraidedCategory.braiding_naturality_left_assoc, TensorCat.ribbonTrace_comm]
    simp only [Category.assoc, comp_whiskerRight]
  have hU : loopLeft θ ((i₀ ≫ (M ≫ Ro ≫ Ri) ▷ D.T) ≫ (β_ X.X D.T).hom) =
      innerLoop X ≫ M ≫ Ro ≫ Ri := by
    rw [Category.assoc, BraidedCategory.braiding_naturality_left, ← Category.assoc,
      loopLeft_comp_whiskerLeft]
    simp [i₀, innerLoop]
  rw [e₁, e₂, braiding_tensor_eq_crossPairBar X.X D.T a, crossPair_whiskerRight,
    ribbonTrace_peelLeft hθ, hU, ← Category.assoc (β_ X.X a).hom, ← ribbonTrace_loop θ hθ.1,
    loop_comp_whiskerRight, TensorCat.ribbonTrace_comm, loop_eq_rightPartialTrace]
  rfl

variable [IsAlgClosed k] [TensorCat.IsFusion k C]

/-- The inner and the outer loop of an element are the two walls, with weights. -/
theorem comp_innerLoop_comp_outerLoop (q : 𝟙_ C ⟶ X.X) :
    q ≫ innerLoop X ≫ outerLoop X ≫
        actRightBy X.bimodule.actRight (D.psi.hom ≫ D.psi.hom) =
      loop θ ((λ_ D.T).hom ≫ D.bubbleWeight ≫ (ρ_ D.T).inv ≫
          D.T ◁ (q ≫ actLeftBy X.bimodule.actLeft (D.psi.inv ≫ D.psi.inv)) ≫ X.sigmaBar 0) ≫
        loopLeft θ (X.sigmaBar 0 ≫ actLeftBy X.bimodule.actLeft (D.psi.hom ≫ D.psi.hom) ▷ D.T ≫
          X.X ◁ D.sheetsWeight ≫ X.sigma 1) := by
  let c := D.psi.hom ≫ D.psi.hom
  let d := D.psi.inv ≫ D.psi.inv
  let r := actRightBy X.bimodule.actRight c
  let r' := actRightBy X.bimodule.actRight d
  let l := actLeftBy X.bimodule.actLeft c
  let l' := actLeftBy X.bimodule.actLeft d
  let L := actLeftBy D.bimodule.actLeft d
  have hd : IsCentralEnd d := D.isCentralEnd_psi_inv.comp D.isCentralEnd_psi_inv
  have hc : IsCentralEnd c := D.isCentralEnd_psi.comp D.isCentralEnd_psi
  have hdc : d ≫ c = 𝟙 D.A := by simp [d, c]
  have hcd : c ≫ d = 𝟙 D.A := by simp [d, c]
  have hr : r' ≫ r = 𝟙 _ ∧ r ≫ r' = 𝟙 _ := by
    simp only [r, r', actRightBy_comp X.bimodule.actRight_mul _ hc.mul_left,
      actRightBy_comp X.bimodule.actRight_mul _ hd.mul_left, hdc, hcd,
      actRightBy_id X.bimodule.actRight_one, and_self]
  have hl : l' ≫ l = 𝟙 _ := by
    simp only [l, l', actLeftBy_comp X.bimodule.mul_actLeft _ hc.mul_right, hdc,
      actLeftBy_id X.bimodule.one_actLeft]
  have hw : ∀ i, actRightBy (D.actAt i) c = D.weightAt i := fun i =>
    (actRightBy_comp (D.actAt_mul i) _ D.psi_mul_left).symm
  -- the weights that the crossings carry from the object onto the line
  have h₀ : D.T ◁ r ≫ X.sigmaBar 0 = X.sigmaBar 0 ≫ X.X ◁ D.weightAt 0 := by
    have h := actRightBy_naturality (X.isCrossingBar_sigmaBar 0).right.symm c
    rwa [actRightBy_actSecondRight, actRightBy_actSecondRight, hw] at h
  have h₁ : X.X ◁ D.weightAt 1 ≫ X.sigma 1 = X.sigma 1 ≫ D.T ◁ r := by
    have h := actRightBy_naturality (X.isCrossing_sigma 1).right.symm c
    rwa [actRightBy_actSecondRight, actRightBy_actSecondRight, hw] at h
  have h₂ : D.weightAt 1 ▷ X.X ≫ X.sigmaBar 0 = X.sigmaBar 0 ≫ X.X ◁ D.weightAt 1 := by
    have h := actRightBy_naturality (X.isCrossingBar_sigmaBar 0).rightOther.symm c
    rw [actRightBy_actSecondRight, actRightBy_actFirstRight] at h
    simpa [hw] using h
  have h₃ : D.weightAt 0 ▷ X.X ≫ X.sigmaBar 0 = D.T ◁ l ≫ X.sigmaBar 0 := by
    rw [← hw]
    refine actRightBy_whiskerRight_comp ?_ c
    have hb : D.actAt 0 ▷ X.X ≫ X.above 0 =
        (α_ _ _ _).hom ≫ D.T ◁ X.bimodule.actLeft ≫ X.above 0 :=
      contraction_balanced (D.actAt_mul 0) X.bimodule.mul_actLeft
    rw [← X.above_sigmaBar 0, reassoc_of% hb]
  have h₄ : X.sigmaBar 0 ≫ r' ▷ D.T = X.sigmaBar 0 ≫ X.X ◁ L := by
    have hb : X.bimodule.actRight ▷ D.T ≫ X.below =
        (α_ _ _ _).hom ≫ X.X ◁ D.bimodule.actLeft ≫ X.below := X.below_balanced
    have e : r' ▷ D.T ≫ X.below = X.X ◁ L ≫ X.below := actRightBy_whiskerRight_comp hb d
    have hL : X.below ≫ X.X ◁ L = X.X ◁ L ≫ X.below :=
      (whiskerLeft_comp_contraction D
        (whiskerLeft_actLeftBy D.bimodule.mul_actLeft hd.mul_left hd.mul_right)).symm
    have hR : X.below ≫ r' ▷ D.T = r' ▷ D.T ≫ X.below :=
      (whiskerRight_comp_contraction D
        (whiskerRight_actRightBy X.bimodule.actRight_mul hd.mul_left hd.mul_right)).symm
    rw [← X.sigmaBar_below 0, Category.assoc, Category.assoc, hR, e, ← hL]
  -- the inner wall
  have hbw : D.bubbleWeight = L ≫ D.weightAt 1 ≫ D.weightAt 0 := by
    have h : L = D.leftWeight.inv ≫ D.leftWeight.inv :=
      (actLeftBy_comp D.bimodule.mul_actLeft _ D.isCentralEnd_psi_inv.mul_right).symm
    simp only [h, bubbleWeight, sheetsWeight, weightAt, Category.assoc]
    rfl
  have hi : loop θ ((λ_ D.T).hom ≫ D.bubbleWeight ≫ (ρ_ D.T).inv ≫ D.T ◁ (q ≫ l') ≫
      X.sigmaBar 0) = q ≫ innerLoop X ≫ r' := by
    let G := (ρ_ D.T).inv ≫ D.T ◁ q ≫ X.sigmaBar 0 ≫ r' ▷ D.T ≫ X.X ◁ D.weightAt 1
    have e : loop θ ((λ_ D.T).hom ≫ D.bubbleWeight ≫ (ρ_ D.T).inv ≫ D.T ◁ (q ≫ l') ≫
        X.sigmaBar 0) = loop θ ((λ_ D.T).hom ≫ G) := by
      simp only [hbw, G, Category.assoc]
      rw [← leftUnitor_naturality_assoc, loop_whiskerLeft_comm]
      simp only [Category.assoc]
      rw [rightUnitor_inv_naturality_assoc, rightUnitor_inv_naturality_assoc,
        ← whisker_exchange_assoc, ← whisker_exchange_assoc, reassoc_of% h₃,
        ← whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, hl,
        Category.comp_id, reassoc_of% h₂, reassoc_of% h₄,
        ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp]
      congr 6
      exact (actLeftBy_naturality (D.actLeft_weightAt 1) d).symm
    rw [e]
    refine SpecialOrbifoldDatum.eq_of_ribbonTrace_comp (k := k) θ fun h => ?_
    rw [ribbonTrace_loop_eq_loopLeft_braiding D.isRibbon G h]
    congr 2
    simp only [G, Category.assoc, Iso.hom_inv_id_assoc]
    rw [innerLoop, ← loopLeft_comp_whiskerLeft, ← whiskerLeft_comp_loopLeft,
      ← whisker_exchange_assoc, BraidedCategory.braiding_naturality_left]
    simp only [Category.assoc]
  -- the outer wall
  have ho : loopLeft θ (X.sigmaBar 0 ≫ l ▷ D.T ≫ X.X ◁ D.sheetsWeight ≫ X.sigma 1) =
      r ≫ outerLoop X ≫ r := by
    have hS : D.sheetsWeight = D.weightAt 1 ≫ D.weightAt 0 := by
      simp only [sheetsWeight, weightAt, Category.assoc]
      rfl
    have hcomm : D.weightAt 1 ≫ D.weightAt 0 = D.weightAt 0 ≫ D.weightAt 1 := by
      have e : (D.sheetWeight 1).hom ≫ (D.sheetWeight 0).hom = (D.sheetWeight 0).hom ≫
          (D.sheetWeight 1).hom := actRightBy_naturality (D.actAt_sheetWeight 0 1) _
      change ((D.sheetWeight 1).hom ≫ (D.sheetWeight 1).hom) ≫ (D.sheetWeight 0).hom ≫
          (D.sheetWeight 0).hom = ((D.sheetWeight 0).hom ≫ (D.sheetWeight 0).hom) ≫
            (D.sheetWeight 1).hom ≫ (D.sheetWeight 1).hom
      simp only [Category.assoc, reassoc_of% e, e]
    rw [outerLoop, ← loopLeft_comp_whiskerLeft, ← whiskerLeft_comp_loopLeft, hS, hcomm]
    congr 1
    simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
    rw [reassoc_of% h₀, h₁, whisker_exchange_assoc]
  rw [show actLeftBy X.bimodule.actLeft (D.psi.hom ≫ D.psi.hom) = l from rfl,
    show actLeftBy X.bimodule.actLeft (D.psi.inv ≫ D.psi.inv) = l' from rfl, hi, ho]
  simp only [Category.assoc, reassoc_of% hr.1]
  rfl

/-- The inner and the outer loop leave nothing of an element, when the object has no morphisms
to the unit. -/
theorem innerLoop_comp_outerLoop_eq_zero (hX : ∀ u : X ⟶ D.unitObject, u = 0)
    (q : 𝟙_ C ⟶ X.X) : q ≫ innerLoop X ≫ outerLoop X = 0 := by
  have hc : IsCentralEnd (D.psi.inv ≫ D.psi.inv) :=
    D.isCentralEnd_psi_inv.comp D.isCentralEnd_psi_inv
  have h := comp_innerLoop_comp_outerLoop X q
  rw [innerWall_comp_outerWall_eq_zero X hX] at h
  have h' := congrArg (· ≫ actRightBy X.bimodule.actRight (D.psi.inv ≫ D.psi.inv)) h
  simpa [actRightBy_comp X.bimodule.actRight_mul _ hc.mul_left,
    actRightBy_id X.bimodule.actRight_one] using h'

/-- **The traces around all pipes, weighted by the dimensions, vanish** for an object without
morphisms to the unit. -/
theorem sum_dim_mul_ribbonTrace_pipeFront_pipeBack_eq_zero (hC : TensorCat.IsModular k θ)
    (hX : ∀ u : X ⟶ D.unitObject, u = 0) (fo : X.X ⊗ (D.Tᘁ : C) ⟶ (D.Tᘁ : C) ⊗ X.X)
    (gi go : (D.Tᘁ : C) ⊗ X.X ⟶ X.X ⊗ (D.Tᘁ : C)) [Fintype (TensorCat.SimpleClass C)] :
    ∑ a : TensorCat.SimpleClass C, TensorCat.ribbonScalarDim k θ a.out *
      TensorCat.endScalar k
        (TensorCat.ribbonTrace θ (pipeFront X fo a.out ≫ pipeBack X gi go a.out)) = 0 := by
  simp only [ribbonTrace_pipeFront_pipeBack]
  rw [← hC.premodularDim_mul_trace_rightComp k]
  have h : Linear.rightComp k (𝟙_ C) (innerLoop X ≫ outerLoop X ≫ loop θ (fo ≫ go) ≫
      loop θ ((β_ X.X (D.Tᘁ : C)).hom ≫ gi)) = 0 := by
    ext q
    change q ≫ _ = _
    rw [show q ≫ innerLoop X ≫ outerLoop X ≫ loop θ (fo ≫ go) ≫
        loop θ ((β_ X.X (D.Tᘁ : C)).hom ≫ gi) = (q ≫ innerLoop X ≫ outerLoop X) ≫
          loop θ (fo ≫ go) ≫ loop θ ((β_ X.X (D.Tᘁ : C)).hom ≫ gi) by simp,
      innerLoop_comp_outerLoop_eq_zero X hX q, Limits.zero_comp]
    rfl
  rw [h, map_zero, mul_zero]

end FieldTheoryResults.Orbifold

end
