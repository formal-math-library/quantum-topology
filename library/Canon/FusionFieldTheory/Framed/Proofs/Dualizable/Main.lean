/-
Separable tensor categories are fully dualizable.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.Device.FullyDualizable
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.Generators
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.LevelTwo
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.TCReading
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.TensorLabels
import Canon.Lemmas.FusionFieldTheory.Dualizable.LevelOne
import Canon.Lemmas.FusionFieldTheory.Dualizable.MonoidalZigzag
import Canon.Lemmas.FusionFieldTheory.Dualizable.StandardPairing
import Canon.Lemmas.FusionFieldTheory.Separable.Product
import Canon.Lemmas.TensorCat.Dual.Evaluation
import Canon.Lemmas.TensorCat.Dual.MonoidalOppositeCat
import Canon.Lemmas.TensorCat.Dual.ProductExistence
import Canon.Lemmas.TensorCat.Dual.SeparableMop
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Separable tensor categories are fully dualizable

Semisimple bimodule categories between a split separable tensor category and vector spaces give
classes of 1-morphisms with adjoints among themselves, so split separable tensor categories are
fully dualizable in a presented 3-category of finite tensor categories.

* `FusionFieldTheory.Dualizable.labelEdge_mem_adjointEdges_toVect` and
  `FusionFieldTheory.Dualizable.labelEdge_mem_adjointEdges_fromVect`: these classes.
* `FusionFieldTheory.Dualizable.exists_exactPairing_isBuilt`: their duals, built from the classes.
* `FusionFieldTheory.Dualizable.exists_separablePart`: the part with duals.
* `FusionFieldTheory.Dualizable.isFullyDualizable_obj`: the objects.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open TensorCat CobordismLow.DualLink MonoidalCategory

namespace FusionFieldTheory.Dualizable

variable {k : Type} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A)

/-- The class of a semisimple bimodule category from a split separable tensor category to vector
spaces has adjoints among the classes, when its simple objects have scalar endomorphisms. -/
theorem labelEdge_mem_adjointEdges_toVect {E : FinTensorCat.{0, 0, 1} k}
    (hE : IsSplitSeparable E)
    (M : FinBimodCat k E (FinTensorCat.vect k)) [IsSemisimple M.carrier]
    (hM : ∀ S : M.carrier, Simple S → ∀ x : S ⟶ S, ∃ a : k, x = a • 𝟙 S) :
    labelEdge P M ∈ adjointEdges P := by
  obtain ⟨N, hN, h, h'⟩ := exists_swap_adjunctions_toVect (reading P) hE.separable hE.scalar M hM
  exact ⟨E, _, M, N, hE, isSplitSeparable_vect, inferInstance, hN, h, h', rfl⟩

/-- The class of a semisimple bimodule category from vector spaces to a split separable tensor
category has adjoints among the classes, when its simple objects have scalar endomorphisms. -/
theorem labelEdge_mem_adjointEdges_fromVect {E : FinTensorCat.{0, 0, 1} k}
    (hE : IsSplitSeparable E)
    (M : FinBimodCat k (FinTensorCat.vect k) E) [IsSemisimple M.carrier]
    (hM : ∀ S : M.carrier, Simple S → ∀ x : S ⟶ S, ∃ a : k, x = a • 𝟙 S) :
    labelEdge P M ∈ adjointEdges P := by
  obtain ⟨N, hN, h, h'⟩ := exists_swap_adjunctions_fromVect (reading P) hE.separable hE.scalar M hM
  exact ⟨_, E, M, N, isSplitSeparable_vect, hE, inferInstance, hN, h, h', rfl⟩

section Duals

variable (hA : IsSymmetricMonoidalComplete A)

/-- Objects of the truncation with one class are isomorphic. -/
theorem nonempty_iso_of_objClass_eq {p q : hoCat ((truncOne A).obj (1 : ℕ))}
    (h : objClass p = objClass q) : Nonempty (p ≅ q) := by
  obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
  obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
  have back : ∀ z : ((truncOne A).obj (1 : ℕ)).Obj,
      SSet.mapπ₀ ((A.obj (1 : ℕ)).map (toZero (truncLevel (zeroIndex 1))).op)
        (objClass (hoCat.mk z)) = SSet.π₀.mk z := fun z => by
    refine (SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk ?_)
    have h : toZero (truncLevel (zeroIndex 1)) ≫ truncVertex = 𝟙 _ := hom_three_ext
      (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _) (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)
      (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)
    exact congrArg (fun g => g.app (op ⦋0⦌) z)
      (((A.obj (1 : ℕ)).map_comp truncVertex.op
        (toZero (truncLevel (zeroIndex 1))).op).symm.trans
          ((congrArg (fun v => (A.obj (1 : ℕ)).map (Quiver.Hom.op v)) h).trans
            ((A.obj (1 : ℕ)).map_id _)))
  exact CobordismLow.nonempty_hoCat_iso_of_π₀_mk_eq
    ((back x).symm.trans ((congrArg _ h).trans (back y)))

variable [MonoidalCategory (hoCat ((truncOne A).obj (1 : ℕ)))]
  [BraidedCategory (hoCat ((truncOne A).obj (1 : ℕ)))]
  (R : MonoidalReading k (hoCat ((truncOne A).obj (1 : ℕ))))

/-- In a reading on the truncation that has the classes of the labels, the objects of split
separable tensor categories have duals among themselves with evaluations and coevaluations built
from classes with adjoints. -/
theorem exists_exactPairing_isBuilt
    (hpt : ∀ C, objClass (R.pt C) = SSet.π₀.mk (P.obj C))
    (hone : ∀ {C D} (M : FinBimodCat k C D), truncArrowClass hA (R.one M) = labelEdge P M)
    (p : hoCat ((truncOne A).obj (1 : ℕ))) (hp : idClass (objClass p) ∈ separableEdges P) :
    ∃ (q : hoCat ((truncOne A).obj (1 : ℕ)))
      (_ : idClass (objClass q) ∈ separableEdges P) (e : ExactPairing p q),
      IsBuilt hA (adjointEdges P) e.coevaluation' ∧
        IsBuilt hA (adjointEdges P) e.evaluation' := by
  obtain ⟨C, D, M, hC, -, -, hM⟩ := hp
  obtain ⟨i⟩ : Nonempty (p ≅ R.pt C) :=
    nonempty_iso_of_objClass_eq (((endClass_idClass 0 (objClass p)).symm.trans
      ((congrArg (endClass 0) hM.symm).trans
        (endVertex_edgeClassOf P.complete (oneClass P M) 0))).trans (hpt C).symm)
  have hC' : IsSplitSeparable C.mop :=
    ⟨C.isSeparable_mop hC.separable, exists_eq_smul_id_mop hC.scalar⟩
  have := hC.separable.2.1.toIsSemisimple
  have := hC'.separable.2.1.toIsSemisimple
  obtain ⟨E, ⟨T⟩⟩ := FinTensorCat.exists_product_of_isSemisimple C C.mop
  obtain ⟨E', ⟨T'⟩⟩ := FinTensorCat.exists_product_of_isSemisimple C.mop C
  obtain ⟨n, hn₁, hn₂⟩ := exists_evaluation_transitive T
  obtain ⟨m, hm₁, hm₂⟩ := exists_coevaluation_transitive T'
  obtain ⟨e, σ, hcoev, hev⟩ := R.exists_exactPairing (X := C.mop) (Y := C) T T' T.evaluation
    T'.coevaluation n hn₁ hn₂ m hm₁ hm₂
  have : IsSemisimple T.evaluation.carrier := hC.separable.2.1.toIsSemisimple
  have : IsSemisimple T'.coevaluation.carrier := hC.separable.2.1.toIsSemisimple
  have hη : IsBuilt hA (adjointEdges P) e.coevaluation' := hcoev ▸ (IsBuilt.iso R.unit).comp
    ((IsBuilt.of (R.one T'.coevaluation) ((hone _).symm ▸ labelEdge_mem_adjointEdges_fromVect P
      ⟨Separable.isSeparable_product T' hC'.separable hC.separable,
        exists_eq_smul_id_product T' hC'.scalar hC.scalar⟩
      _ hC.scalar)).comp (IsBuilt.iso (R.prod T').symm))
  have hε : IsBuilt hA (adjointEdges P) e.evaluation' := hev ▸ (IsBuilt.iso σ).comp
    ((IsBuilt.of (R.one T.evaluation) ((hone _).symm ▸ labelEdge_mem_adjointEdges_toVect P
      ⟨Separable.isSeparable_product T hC.separable hC'.separable,
        exists_eq_smul_id_product T hC.scalar hC'.scalar⟩
      _ hC.scalar)).comp (IsBuilt.iso R.unit.symm))
  let _ : ExactPairing (R.pt C.mop) (R.pt C) := e
  let _ : ExactPairing (R.pt C) (R.pt C.mop) := BraidedCategory.exactPairing_swap _ _
  refine ⟨R.pt C.mop, ?_, exactPairingCongrLeft i, ?_, ?_⟩
  · rw [hpt]
    exact idClass_mem_separableEdges P hC'
  · exact (hη.comp (IsBuilt.iso (β_ (R.pt C) (R.pt C.mop)).symm)).comp
      (IsBuilt.iso (whiskerRightIso i.symm (R.pt C.mop)))
  · exact (IsBuilt.iso (whiskerLeftIso (R.pt C.mop) i)).comp
      ((IsBuilt.iso (β_ (R.pt C.mop) (R.pt C))).comp hε)

end Duals

/-- The part on the classes generated by those with adjoints has duals. -/
theorem exists_separablePart (hA : IsSymmetricMonoidalComplete A) :
    ∃ (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) (ι : D ⟶ A),
      (∀ m K, IsComponentInclusion ((ι.app m).app K) ∧
        ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔
          HasEdgesIn (generatedEdges (separableEdges P) (adjointEdges P)) m K z) ∧
      IsSymmetricMonoidalComplete D ∧ HasDuals D := by
  have hT := (isSymmetricMonoidalComplete_truncOne hA).1
  let _ := (hoSymmMonoidal hT).1
  let _ := (hoSymmMonoidal hT).2
  obtain ⟨R, hpt, hone⟩ :=
    exists_monoidalReading P hA (hoSymmMonoidal_nonempty_comparisons hT)
  exact exists_part_hasDuals hA (isClosedEdges_separableEdges P)
    (adjointEdges_subset P) (hasAdjointsIn_adjointEdges P) (hasAdjointCells_two P)
    (hoSymmMonoidal hT).1 (hoSymmMonoidal hT).2 (hoSymmMonoidal_nonempty_comparisons hT)
    (exists_exactPairing_isBuilt P hA R hpt hone)

/-- **Split separable tensor categories are fully dualizable**: they lie in the part on the classes
generated by those with adjoints, which has duals. -/
theorem isFullyDualizable_obj (hA : IsSymmetricMonoidalComplete A)
    {C : FinTensorCat.{0, 0, 1} k} (hC : IsSplitSeparable C) :
    IsFullyDualizable A (P.obj C) := by
  obtain ⟨D, ι, hι, hD, hd⟩ := exists_separablePart P hA
  obtain ⟨d, hd'⟩ := mem_range_of_idClass_mem (isClosedEdges_separableEdges P)
    (adjointEdges_subset P) (fun m K => (hι m K).2) (idClass_mem_separableEdges P hC)
  exact ⟨D, ι, d, hD.1, hd, hd' ▸ isEquivalentObj_of_nonempty_edge _ ⟨SSet.Edge.id _⟩⟩

/-- Over an algebraically closed field separable tensor categories are fully dualizable. -/
theorem isFullyDualizable_obj_of_isSeparable [IsAlgClosed k] (hA : IsSymmetricMonoidalComplete A)
    {C : FinTensorCat.{0, 0, 1} k} (hC : IsSeparable k C.carrier) :
    IsFullyDualizable A (P.obj C) :=
  isFullyDualizable_obj P hA (IsSplitSeparable.of_isAlgClosed hC)

end FusionFieldTheory.Dualizable
