/-
The monodromy with the pipes that represent `x ↦ (x ⟶ a)`.
-/
import Canon.Lemmas.FrobeniusSchur.Bantay
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Pipe.AdjunctionWeight
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Pipe.MonodromyTrace
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Transparent.Dimension

/-!
# The monodromy around the representing pipes

The endomorphism of the weight puts `ψ²` on the inner strands and the weight on the right of a
pipe is the left weight of its outer right strand, so the monodromy with a pipe has the trace of
the object around it.  Hence the Müger centre of `C_A` is trivial and its dimension is the
square of `sqrtDim`.

## Main results

* `FieldTheoryResults.Orbifold.smul_ribbonTrace_psi_monodromy_weightEndo`: the trace of the monodromy.
* `FieldTheoryResults.Orbifold.hasTrivialMugerCenter_crossingObject`: the Müger centre of `C_A` is trivial.
* `FieldTheoryResults.Orbifold.sqrtDim_sq_eq_premodularDim_crossingObject`: the dimension of `C_A`.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT
  DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SpecialOrbifoldDatum.CrossingObject

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : SpecialOrbifoldDatum k θ}

attribute [local instance] monoidalCategory braidedCategory rightRigidCategory

/-- Maps of the strands inside the outer line and linear maps of the outer right strand commute
with the gluing along the second sheet. -/
theorem glue_fst_comm (S : C) (f : innerPipe D S ⟶ innerPipe D S)
    {g : (D.Tᘁ : C) ⟶ (D.Tᘁ : C)}
    (hg : D.A ◁ g ≫ dualActRight θ (D.actAt 1) = dualActRight θ (D.actAt 1) ≫ g) :
    ((D.T ◁ f) ▷ (D.Tᘁ : C) ≫ (D.T ⊗ innerPipe D S) ◁ g) ≫ pipeGlue D S 0 =
      pipeGlue D S 0 ≫ (D.T ◁ f) ▷ (D.Tᘁ : C) ≫ (D.T ⊗ innerPipe D S) ◁ g := by
  have hf : (D.T ◁ f) ▷ D.A ≫ actFirstRight true (D.actAt 1) (innerPipe D S) =
      actFirstRight true (D.actAt 1) (innerPipe D S) ≫ D.T ◁ f := by
    simp only [actFirstRight, Category.assoc]
    rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      crossLeftwards_natural_snd, MonoidalCategory.whiskerLeft_comp_assoc,
      associator_inv_naturality_right_assoc, whisker_exchange]
  have e := contraction_natural (f := D.T ◁ f) (g := g) hf hg
  rw [MonoidalCategory.tensorHom_def] at e
  simp only [pipeGlue, Matrix.cons_val_zero, glue, id_whiskerRight,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]
  exact e

/-- The square of the left weight, dual, is the weight on the right of the dual line. -/
theorem actRightBy_dualActLeft_psi :
    actRightBy (dualActLeft D.bimodule.actLeft) (D.psi.hom ≫ D.psi.hom) = D.weightLeftᘁ := by
  rw [← rightAdjointMate_actLeftBy, weightLeft,
    actLeftBy_comp D.bimodule.mul_actLeft _ D.psi_mul_right]

variable [IsIdempotentComplete C]

/-- **The monodromy with a representing pipe** has as weighted trace that of the object around
the pipe. -/
theorem smul_ribbonTrace_psi_monodromy_weightEndo (hD : D.IsSimple) (X : D.CrossingObject)
    (S : C) :
    TensorCat.endScalar k (TensorCat.ribbonTrace (orbifoldTwist D)
          (((β_ X (pipeObject D S)).hom ≫ (β_ (pipeObject D S) X).hom) ≫
            X ◁ weightEndo (pipeHomEquiv D S))) •
        TensorCat.ribbonTrace θ (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom) =
      TensorCat.ribbonTrace θ
        (pipeFront X (dualFront X) S ≫ pipeBack X (pipeGi X) (pipeGo X) S) := by
  refine smul_ribbonTrace_psi_monodromy_pipe_weights hD X S _ ((D.weightAt 1)ᘁ) (D.weightLeftᘁ) ?_
  let ψ := D.psi.hom ≫ D.psi.hom
  let W := (weightEndo (pipeHomEquiv D S)).1
  let R : pipeStrands D S ⟶ pipeStrands D S := actRightBy (pipeBimodule D S).actRight ψ
  have h := partSlide_pipe D S
  have hg : D.A ◁ D.weightLeftᘁ ≫ dualActRight θ (D.actAt 1) =
      dualActRight θ (D.actAt 1) ≫ D.weightLeftᘁ := by
    rw [← actRightBy_dualActLeft_psi]
    exact actRightBy_actLeft (dualBimodule D (D.sheetBimodule 1)).actLeft_actRight _
  let f : innerPipe D S ⟶ innerPipe D S :=
    (D.weightAt 1 ▷ S) ▷ (D.Tᘁ : C) ≫ (D.T ⊗ S) ◁ (D.weightAt 1)ᘁ
  let M := (D.T ◁ f) ▷ (D.Tᘁ : C) ≫ (D.T ⊗ innerPipe D S) ◁ D.weightLeftᘁ
  have hR : R = (D.T ⊗ innerPipe D S) ◁ D.weightLeftᘁ := by
    simp only [R, ψ]
    erw [actRightBy_actSecondRight]
    rw [← actRightBy_dualActLeft_psi]
    rfl
  have hM : M ≫ pipeGlue D S 0 = pipeGlue D S 0 ≫ M := glue_fst_comm S f hg
  have hw : W ≫ actRightBy (pipeObject D S).bimodule.actRight ψ ≫ pipeIncl D S =
      pipeIncl D S ≫ M := by
    have e : pipeIncl D S ▷ D.A ≫ (pipeBimodule D S).actRight =
        (pipeCarrierBimodule D S).actRight ≫ pipeIncl D S :=
      retract_incl_right _ (pipeIncl_proj D S)
        ((partSlide_pipe D S).product_right (pipeProj_incl D S))
    have e' : actRightBy (pipeObject D S).bimodule.actRight ψ ≫ pipeIncl D S =
        pipeIncl D S ≫ R := actRightBy_naturality e ψ
    exact (congrArg (W ≫ ·) e').trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ R) (weightEndo_pipe_incl S)).trans ((Category.assoc _ _ _).trans
        (congrArg (pipeIncl D S ≫ pipeWeight D S ≫ ·) hR))))
  refine (congrArg (pipeProj D S ≫ ·) hw).trans ?_
  rw [← Category.assoc, pipeProj_incl, Category.assoc]
  change pipeGlue D S 0 ≫ pipeGlue D S 1 ≫ M = pipeGlue D S 1 ≫ M ≫ pipeGlue D S 0
  rw [hM, ← reassoc_of% h.idem_comm]

variable [IsAlgClosed k] [TensorCat.IsFusion k C]

/-- **The dimension of `C_A`** is the square of `sqrtDim`. -/
theorem sqrtDim_sq_eq_premodularDim_crossingObject (hC : TensorCat.IsModular k θ)
    (hD : D.IsSimple) {r : k} (hr : r ^ 2 = TensorCat.premodularDim k θ) :
    D.sqrtDim r ^ 2 = TensorCat.premodularDim k (orbifoldTwist D) :=
  sqrtDim_sq_eq_premodularDim hC hD hr (fun S => pipeObject D S)
    (fun S => pipeHomEquiv D S)
    (fun _ _ _ u f => pipeHomEquiv_naturality u f) fun a =>
      smul_ribbonTrace_psi_monodromy_weightEndo hD D.unitObject a

/-- The dimension of `C_A` is not zero. -/
theorem premodularDim_crossingObject_ne_zero (hC : TensorCat.IsModular k θ) (hD : D.IsSimple) :
    TensorCat.premodularDim k (orbifoldTwist D) ≠ 0 := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (TensorCat.premodularDim k θ) two_pos
  rw [← sqrtDim_sq_eq_premodularDim_crossingObject hC hD hr]
  exact pow_ne_zero 2 (hD.sqrtDim_ne_zero fun h =>
    TensorCat.IsModular.premodularDim_ne_zero k hC (by rw [← hr, h, zero_pow two_ne_zero]))

/-- **The Müger centre of `C_A` is trivial** for a simple datum in a modular category. -/
theorem hasTrivialMugerCenter_crossingObject (hC : TensorCat.IsModular k θ) (hD : D.IsSimple) :
    TensorCat.HasTrivialMugerCenter D.CrossingObject :=
  hasTrivialMugerCenter_of_pipeMonodromy hC hD (premodularDim_crossingObject_ne_zero hC hD)
    (fun S => pipeObject D S) (fun S => pipeHomEquiv D S)
    (fun _ _ _ u f => pipeHomEquiv_naturality u f) (fun X => dualFront X) (fun X => pipeGi X)
    (fun X => pipeGo X) (fun X a => smul_ribbonTrace_psi_monodromy_weightEndo hD X a)

end FieldTheoryResults.Orbifold

end
