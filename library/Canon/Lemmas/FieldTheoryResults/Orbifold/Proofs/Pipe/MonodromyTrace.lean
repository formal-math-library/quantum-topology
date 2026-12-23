/-
The trace of the weighted monodromy with a pipe.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Monodromy
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Pipe.Monodromy

/-!
# The trace of the monodromy with a pipe

The weighted trace in `C_A` of the monodromy with a pipe, followed by an endomorphism that comes
from a map of the strands between their gluings, is the trace in `C` of the two passages of the
strands with that map.  For weights on the inner strands and on the outer right one these are
`pipeFront` and `pipeBack`.

## Main results

* `FieldTheoryResults.Orbifold.smul_ribbonTrace_psi_monodromy_pipe`: the trace formula.
* `FieldTheoryResults.Orbifold.smul_ribbonTrace_psi_monodromy_pipe_weights`: with weights on the strands.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT
  DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SpecialOrbifoldDatum.CrossingObject

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [IsIdempotentComplete C] {k : Type w} [Field k] [Preadditive C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : SpecialOrbifoldDatum k θ}

attribute [local instance] monoidalCategory braidedCategory rightRigidCategory

/-- The inclusion of a pipe into its strands is linear on the left. -/
theorem pipeIncl_left (S : C) :
    D.A ◁ pipeIncl D S ≫ (pipeBimodule D S).actLeft =
      (pipeCarrierBimodule D S).actLeft ≫ pipeIncl D S :=
  retract_incl_left _ (pipeIncl_proj D S) ((partSlide_pipe D S).product_left (pipeProj_incl D S))

/-- The trace in `C_A` of the monodromy with an object under strands, followed by an endomorphism
that comes from a map of the strands between the two gluings, in `C`. -/
theorem smul_ribbonTrace_psi_monodromy (hD : D.IsSimple) (X P : D.CrossingObject) (S : C)
    (ι : P.X ⟶ pipeStrands D S) (π : pipeStrands D S ⟶ P.X) (hip : ι ≫ π = 𝟙 P.X)
    (hπ : ∀ i, π ▷ D.T ≫ P.sigma i = pipeCross D S i ≫ D.T ◁ π)
    (hι : D.A ◁ ι ≫ (pipeBimodule D S).actLeft = P.bimodule.actLeft ≫ ι) (W : P ⟶ P)
    (M : pipeStrands D S ⟶ pipeStrands D S)
    (hM : π ≫ W.1 ≫ actRightBy P.bimodule.actRight (D.psi.hom ≫ D.psi.hom) ≫ ι =
      pipeGlue D S 1 ≫ M ≫ pipeGlue D S 0) :
    TensorCat.endScalar k (TensorCat.ribbonTrace (orbifoldTwist D)
          (((β_ X P).hom ≫ (β_ P X).hom) ≫ X ◁ W)) •
        TensorCat.ribbonTrace θ (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom) =
      TensorCat.ribbonTrace θ (pipeFront X (dualFront X) S ≫ pipeBehind X S ≫
        actLeftBy X.bimodule.actLeft (D.psi.hom ≫ D.psi.hom) ▷ _ ≫ X.X ◁ M) := by
  let r := actRightBy P.bimodule.actRight (D.psi.hom ≫ D.psi.hom)
  let l := actLeftBy X.bimodule.actLeft (D.psi.hom ≫ D.psi.hom)
  let E := contraction X.bimodule.actRight P.bimodule.actLeft
  let E' := contraction X.bimodule.actRight (pipeBimodule D S).actLeft
  let bb := bubbleBraiding X P ≫ bubbleBraiding P X
  refine (smul_ribbonTrace_psi_pair X P hD (g := bb ≫ X.X ◁ W.1) ?_).trans ?_
  · refine (congrArg (pairProj X P ≫ ·) (comp_fst _ _)).trans ?_
    change pairProj X P ≫ ((pairBraiding X P).hom ≫ (pairBraiding P X).hom).1 ≫ _ = _
    rw [comp_fst, Category.assoc, pairProj_pairBraiding_assoc, pairProj_pairBraiding_assoc]
    erw [pairProj_whiskerLeft]
    simp only [bb, Category.assoc]
  have hW : D.A ◁ W.1 ≫ P.bimodule.actLeft = P.bimodule.actLeft ≫ W.1 := W.2.1
  have hr : D.A ◁ r ≫ P.bimodule.actLeft = P.bimodule.actLeft ≫ r :=
    actRightBy_actLeft P.bimodule.actLeft_actRight _
  have hl : l ▷ P.X ≫ E = E ≫ l ▷ P.X := by
    refine whiskerRight_contraction_comm ?_
    exact actLeftBy_actRight X.bimodule.actLeft_actRight _
  have hZ : X.X ◁ (W.1 ≫ r ≫ ι) ≫ E' = E ≫ X.X ◁ (W.1 ≫ r ≫ ι) := by
    have h : D.A ◁ (W.1 ≫ r ≫ ι) ≫ (pipeBimodule D S).actLeft =
        P.bimodule.actLeft ≫ W.1 ≫ r ≫ ι := by
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [hι, reassoc_of% hr, reassoc_of% hW]
    simpa using contraction_natural (f := 𝟙 X.X) (r := X.bimodule.actRight)
      (r' := X.bimodule.actRight) (by simp) h
  have hbb : bb = X.X ◁ ι ≫ pipeFront X (dualFront X) S ≫ pipeBehind X S ≫ X.X ◁ π ≫ E := by
    have e := congrArg (X.X ◁ ι ≫ ·) (whiskerLeft_monodromy_pipe X S hπ)
    simpa [bb, E, ← MonoidalCategory.whiskerLeft_comp_assoc, hip] using e
  have hK : E ≫ pairWeightSq X P = l ▷ P.X ≫ E ≫ X.X ◁ r := by
    rw [pairWeightSq, ← reassoc_of% hl]
  have hG : E' ≫ pipeFront X (dualFront X) S = pipeFront X (dualFront X) S :=
    contraction_pipeFront X S
  simp only [Category.assoc]
  rw [← Category.assoc E, show E ≫ bb = bb from by
      simp only [E, bb, reassoc_of% contraction_bubbleBraiding X P],
    hbb, Category.assoc, TensorCat.ribbonTrace_comm]
  simp only [Category.assoc]
  calc
    _ = TensorCat.ribbonTrace θ ((pipeFront X (dualFront X) S ≫ pipeBehind X S ≫
        X.X ◁ π ≫ l ▷ P.X ≫ X.X ◁ (W.1 ≫ r ≫ ι)) ≫ E') := by
      congr 1
      simp only [Category.assoc]
      congr 3
      rw [hZ, reassoc_of% hl]
      simp only [pairWeightSq, MonoidalCategory.whiskerLeft_comp, Category.assoc]
      congr 1
      rw [whisker_exchange_assoc]
    _ = TensorCat.ribbonTrace θ ((pipeFront X (dualFront X) S ≫
        (pipeBehind X S ≫ X.X ◁ pipeGlue D S 1) ≫ l ▷ _ ≫ X.X ◁ M) ≫
          X.X ◁ pipeGlue D S 0) := by
      rw [TensorCat.ribbonTrace_comm, reassoc_of% hG, whisker_exchange_assoc,
        ← MonoidalCategory.whiskerLeft_comp, hM]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, whisker_exchange_assoc]
    _ = _ := by
      rw [TensorCat.ribbonTrace_comm, reassoc_of% whiskerLeft_glue_pipeFront X S,
        pipeBehind_glue]

/-- The trace formula for pipes. -/
theorem smul_ribbonTrace_psi_monodromy_pipe (hD : D.IsSimple) (X : D.CrossingObject) (S : C)
    (W : pipeObject D S ⟶ pipeObject D S) (M : pipeStrands D S ⟶ pipeStrands D S)
    (hM : pipeProj D S ≫ W.1 ≫
      actRightBy (pipeObject D S).bimodule.actRight (D.psi.hom ≫ D.psi.hom) ≫ pipeIncl D S =
        pipeGlue D S 1 ≫ M ≫ pipeGlue D S 0) :
    TensorCat.endScalar k (TensorCat.ribbonTrace (orbifoldTwist D)
          (((β_ X (pipeObject D S)).hom ≫ (β_ (pipeObject D S) X).hom) ≫ X ◁ W)) •
        TensorCat.ribbonTrace θ (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom) =
      TensorCat.ribbonTrace θ (pipeFront X (dualFront X) S ≫ pipeBehind X S ≫
        actLeftBy X.bimodule.actLeft (D.psi.hom ≫ D.psi.hom) ▷ _ ≫ X.X ◁ M) :=
  smul_ribbonTrace_psi_monodromy hD X (pipeObject D S) S (pipeIncl D S) (pipeProj D S)
    (pipeIncl_proj D S) (pipeProj_sigma S) (pipeIncl_left S) W M hM

omit [IsIdempotentComplete C] in
/-- The passage behind with weights on the inner strands and the outer right one. -/
theorem pipeBehind_weights (X : D.CrossingObject) (S : C)
    (wi wo : (D.Tᘁ : C) ⟶ (D.Tᘁ : C)) :
    pipeBehind X S ≫ actLeftBy X.bimodule.actLeft (D.psi.hom ≫ D.psi.hom) ▷ _ ≫
        X.X ◁ ((D.T ◁ ((D.weightAt 1 ▷ S) ▷ (D.Tᘁ : C) ≫ (D.T ⊗ S) ◁ wi)) ▷ (D.Tᘁ : C) ≫
          (D.T ⊗ innerPipe D S) ◁ wo) =
      pipeBack X (D.bendCrossing (X.sigma 0) ≫ X.X ◁ wi)
        (D.bendCrossing (X.sigma 0) ≫ X.X ◁ wo) S := by
  rw [← whisker_exchange]
  simp only [pipeBack, pipeBehind, innerBehind]
  simp only [MonoidalCategory.whiskerLeft_comp, ← Category.assoc, crossPair_whiskerLeft_fst,
    crossPair_whiskerLeft_snd]

/-- The trace formula for pipes with weights on the strands. -/
theorem smul_ribbonTrace_psi_monodromy_pipe_weights (hD : D.IsSimple) (X : D.CrossingObject)
    (S : C) (W : pipeObject D S ⟶ pipeObject D S) (wi wo : (D.Tᘁ : C) ⟶ (D.Tᘁ : C))
    (hM : pipeProj D S ≫ W.1 ≫
      actRightBy (pipeObject D S).bimodule.actRight (D.psi.hom ≫ D.psi.hom) ≫ pipeIncl D S =
        pipeGlue D S 1 ≫ ((D.T ◁ ((D.weightAt 1 ▷ S) ▷ (D.Tᘁ : C) ≫ (D.T ⊗ S) ◁ wi)) ▷
          (D.Tᘁ : C) ≫ (D.T ⊗ innerPipe D S) ◁ wo) ≫ pipeGlue D S 0) :
    TensorCat.endScalar k (TensorCat.ribbonTrace (orbifoldTwist D)
          (((β_ X (pipeObject D S)).hom ≫ (β_ (pipeObject D S) X).hom) ≫ X ◁ W)) •
        TensorCat.ribbonTrace θ (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom) =
      TensorCat.ribbonTrace θ (pipeFront X (dualFront X) S ≫
        pipeBack X (D.bendCrossing (X.sigma 0) ≫ X.X ◁ wi)
          (D.bendCrossing (X.sigma 0) ≫ X.X ◁ wo) S) := by
  rw [smul_ribbonTrace_psi_monodromy_pipe hD X S W _ hM, pipeBehind_weights]

end FieldTheoryResults.Orbifold

end
