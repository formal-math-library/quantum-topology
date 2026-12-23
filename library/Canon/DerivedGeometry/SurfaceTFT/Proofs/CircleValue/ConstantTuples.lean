import Canon.Bridge.Proofs.InfinityCat.SpanDiagram.ForwardAlgebras
import Canon.DerivedGeometry.SurfaceTFT.Proofs.Assembly.Setting
import Canon.Lemmas.InfinityCat.SpanDiagram.DiagonalSections

/-!
# Constant tuples classify the sheaves on a stack

The sheaves on the constant tuples of a perfect stack `Y` over `S` act on the pointed maps out of
their positions, so their strict diagram classifies the symmetric monoidal infinity-category of
sheaves on `Y`, strictly naturally in `Y`.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 4.1.

## Main results

* `FieldTheoryResults.SurfaceTFT.exists_isClassifyingEquivalence_everywhere`
* `FieldTheoryResults.SurfaceTFT.constantAction_natural`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat InfinityCat.PointedTuple
open MonoidalCategory CartesianMonoidalCategory
open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.SurfaceTFT

noncomputable section

namespace FieldTheoryResults.SurfaceTFT

variable {k : Type u} [CommRing k] {S : Prestack k}

/-- The prestack under a perfect stack over `S`. -/
abbrev stackOf (Y : PerfectOver S) : Prestack k :=
  (PerfectOver.forget S).obj Y

/-- The sheaves on a constant tuple, read as sheaves on the stack at the identity of its
positions. -/
def constantAction (Y : PerfectOver S) :
    (sheaves S).obj ((PointedTuple.constant 1).obj (op Y)) ⟶
      (QCTensor (stackOf Y) : SSet.{u + 1}) :=
  lift (𝟙 _) (SSet.const (underVertex (𝟙 (FinPtd.of.{u + 1} 1)))) ≫
    constantSections ((simplicialPointsOver k).obj (stackOf Y))
      (simplicialModuleFamilyProj k) (FinPtd.of 1)

/-- The action lies over one point. -/
theorem constantAction_proj (Y : PerfectOver S) :
    constantAction Y ≫ qcProj (stackOf Y) = SSet.const (NFin.pt.{u + 1} 1) :=
  constantSections_underVertex_proj ((simplicialPointsOver k).obj (stackOf Y))
    (q := simplicialModuleFamilyProj k) (𝟙 (FinPtd.of.{u + 1} 1))

/-- The action commutes with pullback. -/
theorem constantAction_natural {Y Y' : PerfectOver S} (g : Y' ⟶ Y) :
    (sheaves S).map ((PointedTuple.constant 1).map g.op) ≫ constantAction Y' =
      constantAction Y ≫ qcPullback ((PerfectOver.forget S).map g) := by
  have hc : ∀ Z : Prestack k, constantSections ((simplicialPointsOver k).obj Z)
      (simplicialModuleFamilyProj k) (FinPtd.of.{u + 1} 1) =
      PointedTuple.spreadFamily (n := 1) (simplicialModuleFamilyProj k)
        ((simplicialPointsOver k).obj Z) (𝟙 (nerve (Under (FinPtd.of.{u + 1} 1)))) := fun Z =>
    MarkedPair.sectionsAlong_congr rfl (Category.id_comp _).symm _ _
  have h := spreadFamily_natural ((PerfectOver.forget S).map g)
    (𝟙 (nerve (Under (FinPtd.of.{u + 1} 1))))
  rw [← hc, ← hc] at h
  have key : ∀ {A B : SSet.{u + 1}} (R : A ⟶ B) (v : (nerve (Under (FinPtd.of.{u + 1} 1))) _⦋0⦌),
      R ≫ lift (𝟙 B) (SSet.const v) = lift (𝟙 A) (SSet.const v) ≫ R ▷ _ := fun R v => by simp
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (key _ _)).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans (Category.assoc _ _ _).symm)

/-- **The constant tuples of a stack classify its sheaves**, with the action for value at one
entry. -/
theorem exists_isClassifyingEquivalence_everywhere (Y : PerfectOver S) :
    ∃ f : catElements (strictDiagram
          (spanDiagramsOver.forwardValues (quasicategory_sheaves (S := S)) (everywhere Y))) ⟶
        (QCTensor (stackOf Y) : SSet.{u + 1}),
      IsClassifyingEquivalence (strictDiagram
          (spanDiagramsOver.forwardValues (quasicategory_sheaves (S := S)) (everywhere Y)))
          (qcProj (stackOf Y)) f ∧
        AreNaturallyEquivalentOver (qcProj (stackOf Y)) (constantAction Y)
          (catElements.inclusion (strictDiagram
            (spanDiagramsOver.forwardValues (quasicategory_sheaves (S := S)) (everywhere Y)))
            (NFin.pt.{u + 1} 1) ≫ f) := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  let P := (simplicialPointsOver k).obj (stackOf Y)
  have hG : ∀ {a b : FinPtd.{u + 1}} (g : a ⟶ b),
      (sheaves S).map ((everywhere Y).map (FinPtd.changeUniverse.map g)) =
        (tupleSections (simplicialModuleFamilyProj k)).map ((constantTuples P).map g) :=
    fun g => congrArg (tupleSections (simplicialModuleFamilyProj k)).map
      (Hom.ext' rfl fun _ _ _ _ => ((simplicialPointsOver k).congr_map
        ((PerfectOver.forget S).map_id Y)).trans ((simplicialPointsOver k).map_id _))
  obtain ⟨f, hf, hv⟩ := exists_isClassifyingEquivalence_strictDiagram
    (G := spanDiagramsOver.forwardValues (quasicategory_sheaves (S := S)) (everywhere Y))
    (q := qcProj (stackOf Y)) (isSymmetricMonoidal_qcProj hq (stackOf Y)).isCoCartesianFibration
    (fun a => constantSections P (simplicialModuleFamilyProj k) a)
    (fun a => constantSections_proj P _ a)
    (fun g => (congrArg (fun r => r ▷ _ ≫ _) (hG g)).trans
      (constantSections_map P (simplicialModuleFamilyProj k) g))
    (fun a x v hx => isCoCartesianEdge_constantSections P hq.1 a x v hx)
    (fun a => ⟨constantValue P (simplicialModuleFamilyProj k) (𝟙 a),
      isEquivalence_constantValue_id P hq a, constantValue_ι P (𝟙 a)⟩)
  exact ⟨f, hf, hv (FinPtd.of 1)⟩

end FieldTheoryResults.SurfaceTFT

end
