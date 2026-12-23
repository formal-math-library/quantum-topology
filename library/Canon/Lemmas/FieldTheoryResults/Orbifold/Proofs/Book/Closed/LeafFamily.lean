/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Closed.DualMiddleFamily

/-!
# The families at the leaves

The pipes around the simple objects of `C` decompose into the duals of the simple objects of
`C_A`, so that the windows' averages of regions, scaled and conjugated to those pipes, compress to
families of operators on the middle slots.

## Main results

* `FieldTheoryResults.Orbifold.exists_leafFamily`: the decompositions and the families.
-/

open CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.SpecialOrbifoldDatum TensorCat
open CategoryTheory.Semisimple

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory CrossingObject.monoidalPreadditive
  CrossingObject.monoidalLinear

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [IsAlgClosed k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsIdempotentComplete C] [TensorCat.IsFusion k C]
  {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}

/-- **The families at the leaves**: decompositions of the pipes into the duals of the simple
objects of `C_A` by which every scaled average of a region on pipes of duals compresses, conjugate
to the pipes of the colours, to operators on the middle slots. -/
theorem exists_leafFamily (hC : IsModular k θ) (hD : D.IsSimple)
    [Fintype (TensorCat.SimpleClass C)] [Fintype (TensorCat.SimpleClass D.CrossingObject)] :
    ∃ (ed : ∀ a : TensorCat.SimpleClass C, a.out ≅ ((SimpleClass.dual k a).outᘁ : C))
      (T : TensorCat.SimpleClass C → TensorCat.SimpleClass D.CrossingObject → Type)
      (_ : ∀ a x, Fintype (T a x))
      (ι : ∀ a x, T a x → ((x.outᘁ : D.CrossingObject) ⟶ pipeObject D a.out))
      (p : ∀ a x, T a x → (pipeObject D a.out ⟶ (x.outᘁ : D.CrossingObject))),
      (∀ a, ∑ x, ∑ i, p a x i ≫ ι a x i = 𝟙 (pipeObject D a.out)) ∧
      ∀ {g : ℕ} (s band : k)
        (E : ∀ c : Fin g → TensorCat.SimpleClass C,
          regionStrands D (slotsObj fun j => pipeStrands D ((c j).outᘁ : C)) ⟶
            regionStrands D (slotsObj fun j => pipeStrands D ((c j).outᘁ : C))),
        ∃ F : ∀ x : Fin g → TensorCat.SimpleClass D.CrossingObject,
            slotsObj (fun j => ((x j).outᘁ : D.CrossingObject)) ⟶
              slotsObj fun j => ((x j).outᘁ : D.CrossingObject),
          ∀ x : Fin (g + 2) → TensorCat.SimpleClass D.CrossingObject,
            compressedFamily (C := D.CrossingObject)
                (fun a : TensorCat.SimpleClass C => pipeObject D a.out)
                (fun a : TensorCat.SimpleClass C => weightEndo (pipeHomEquiv D a.out))
                (fun a : TensorCat.SimpleClass C => ribbonScalarDim k θ a.out)
                (fun x => (x.outᘁ : D.CrossingObject)) (T := T) ι p
                (fun x => endScalar k (ribbonTrace θ
                    (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom)) *
                  ribbonScalarDim k (orbifoldTwist D) (x.outᘁ : D.CrossingObject))
                (fun col => slotsMap (fun j => (pipeMapIso D (ed (col j))).hom) ≫
                  (band • s • windowAverage
                      (fun j => ((SimpleClass.dual k (col j)).outᘁ : C))
                      (E fun j => SimpleClass.dual k (col ⟨j + 1, by omega⟩))) ≫
                    slotsMap fun j => (pipeMapIso D (ed (col j))).inv) x =
              windowOp 1 g 1 (by omega) (fun i => ((x i).outᘁ : D.CrossingObject))
                (F fun j => x ⟨j + 1, by omega⟩) := by
  classical
  have := isFusion_crossingObject D hD
  have := hC.1.1
  have := (CrossingObject.isFiniteAbelian D).toIsLocallyFinite
  have := CrossingObject.isSemisimple D
  let σd : TensorCat.SimpleClass D.CrossingObject ≃ TensorCat.SimpleClass D.CrossingObject :=
    (SimpleClass.dual_involutive k (C := D.CrossingObject)).toPerm
  let e (x : TensorCat.SimpleClass D.CrossingObject) : (x.outᘁ : D.CrossingObject) ≅ (σd x).out :=
    (SimpleClass.nonempty_dual_out_iso k x (x.outᘁ : D.CrossingObject)).some.symm
  let ed (a : TensorCat.SimpleClass C) : a.out ≅ ((SimpleClass.dual k a).outᘁ : C) :=
    eqToIso (congrArg (fun b : TensorCat.SimpleClass C => b.out)
        (SimpleClass.dual_involutive k a).symm) ≪≫
      (SimpleClass.nonempty_dual_out_iso k (SimpleClass.dual k a)
        ((SimpleClass.dual k a).outᘁ : C)).some
  let R (x : TensorCat.SimpleClass D.CrossingObject) : D.CrossingObject := x.outᘁ
  let d (x : TensorCat.SimpleClass D.CrossingObject) :
      Decomposition (fun a : TensorCat.SimpleClass C => a.out) (R x).X :=
    (nonempty_decomposition_out k (R x).X).some
  refine ⟨ed, fun a x => {i : Fin (d x).n // (d x).idx i = a}, fun a x => inferInstance,
    pipeBasis R d, pipeDual R d, sum_pipeDual_pipeBasis R d σd e hC.1 hD, fun s band E => ?_⟩
  obtain ⟨K, F, hK, hF⟩ := exists_middleFamily_windowAverage R d σd e ed hD (band * s) E
  refine ⟨F, fun x => ?_⟩
  rw [← hF x]
  refine congrArg (fun K' => compressedFamily _ _ _ _ _ _ _ K' x) (funext fun a => ?_)
  have h : slotsMap (fun j => (pipeMapIso D (ed (a j))).hom) ≫
      slotsMap (fun j => (pipeMapIso D (ed (a j))).inv) = 𝟙 _ := by
    rw [slotsMap_comp]
    simp [Iso.hom_inv_id, slotsMap_id]
  rw [smul_smul, ← Category.assoc, ← hK a, Category.assoc, h, Category.comp_id]

end FieldTheoryResults.Orbifold

end
