import Canon.DerivedGeometry.QCoh
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.StrictSection
import Canon.Lemmas.InfinityCat.CoCartesianArrowsOver.Fibre
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.InfinityCat.MarkedDescent.SectionTransport
import Canon.Lemmas.InfinityCat.MarkedDescent.SectionVertex
import Canon.Lemmas.InfinityCat.Operators.Pointwise

/-!
# Quasi-coherent sheaves from strict diagrams of modules

Let a diagram of dg points of `Y` carry, over a strict diagram of algebras equivalent to its
algebras, a strict diagram of modules whose maps are derived base changes.  If sections descend
along the diagram, a quasi-coherent sheaf on `Y` has these modules as its values, and likewise
for any coCartesian section over the diagram.

## Main results

* `DerivedGeometry.exists_sheaf_of_section`.
* `DerivedGeometry.DGModulePair.exists_sheaf_of_descends`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry.Prestack

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]

/-- **A coCartesian section over a diagram of points along which sections descend gives a sheaf
with these values.** -/
theorem exists_sheaf_of_section (Y : Prestack k) {C : SSet.{u + 1}}
    (L : C ⟶ (dgPoints Y : SSet.{u + 1}))
    (hd : MarkedPair.Descends (moduleFamilyProj k)
      (MarkedPair.baseAt (dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1)) L)
    (σ : C ⟶ moduleFamily k)
    (hσ : σ ≫ moduleFamilyProj k =
      lift (L ≫ dgPoints.algebra Y) (SSet.const (NFin.pt.{u + 1} 1)))
    (hσe : ∀ e : C _⦋1⦌, IsCoCartesianEdge (moduleFamilyProj k) (σ.app _ e)) :
    ∃ F : (QCoh Y : SSet.{u + 1}) _⦋0⦌, ∀ j : C _⦋0⦌,
      ∃ e : Edge ((evaluation Y (L.app _ j) ≫ (Mod _).ι).app _ F.1) (σ.app _ j),
        IsInvertibleEdge e ∧ (moduleFamilyProj k).app _ e.edge =
          (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}).σ 0
            ((moduleFamilyProj k).app _ (σ.app _ j)) := by
  obtain ⟨F, hF⟩ := hd.exists_section (innerFibration_moduleFamilyProj k)
    (g := dgPoints.algebra Y ▷ NFin.{u + 1}) (t := NFin.pt.{u + 1} 1) rfl σ
    (by
      rw [hσ, MarkedPair.baseAt, comp_lift_assoc, Category.comp_id, comp_const,
        lift_whiskerRight])
    hσe
  refine ⟨F, fun j => ?_⟩
  obtain ⟨e, he, hb⟩ := hF j
  have hev : (evaluation Y (L.app _ j) ≫ (Mod _).ι).app _ F.1 =
      (MarkedPair.sectionFamily (moduleFamilyProj k) (dgPoints.algebra Y ▷ NFin.{u + 1})
        (NFin.pt.{u + 1} 1)).app _ (L.app _ j, F) := by
    rw [show evaluation Y (L.app _ j) ≫ (Mod _).ι = coCartesianSectionsEval (moduleFamilyProj k)
      (dgPoints.algebra Y ▷ NFin.{u + 1}) (L.app _ j) from Subcomplex.lift_ι _ _]
    rw [MarkedPair.sectionFamily, MonoidalClosed.uncurry_natural_left,
      MarkedPair.whiskerLeft_comp_app_vertex, coCartesianSectionsEval]
    refine (NatTrans.comp_app_apply _ _ _ _).trans ?_
    exact congrArg ((MonoidalClosed.uncurry ((QCohTensor Y).ι ≫ fst _ _)).app (op ⦋0⦌))
      (Prod.ext (x := (lift (SSet.const (L.app _ j)) (𝟙 (QCohTensor Y : SSet.{u + 1}))).app _ F.1)
        (y := (L.app _ j, F.1)) (const_app_zero (L.app _ j) F.1) rfl)
  exact ⟨Edge.mk e.edge (by rw [e.src_eq, hev]) e.tgt_eq,
    isInvertibleEdge_of_edge_eq (f := e) rfl he, hb⟩

namespace DGModulePair

variable {J : Type (u + 1)} [SmallCategory J]

/-- **A strict diagram of modules over a diagram of points along which sections descend gives a
sheaf with these values.** -/
theorem exists_sheaf_of_descends (Y : Prestack k) (D : J ⥤ DGModulePair k)
    (L : nerve J ⟶ (dgPoints Y : SSet.{u + 1}))
    (hL : AreNaturallyEquivalent (L ≫ dgPoints.algebra Y)
      (CoherentNerve.nerveToCoherent ((D ⋙ toAlgebra k) ⋙ algebraConstantForms k)))
    (hd : MarkedPair.Descends (moduleFamilyProj k)
      (MarkedPair.baseAt (dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1)) L)
    (h : ∀ {a b : J} (f : a ⟶ b), DGModule.quasiIsomorphisms _
      (DGModule.baseChangeLift _ ((resolution k).map (D.map f)).map)) :
    ∃ F : (QCoh Y : SSet.{u + 1}) _⦋0⦌, ∀ j : (nerve J) _⦋0⦌,
      ∃ e : Edge ((evaluation Y (L.app _ j) ≫ (Mod _).ι).app _ F.1) ((sectionMap D).app _ j),
        IsInvertibleEdge e := by
  have hq := isCoCartesianFibration_moduleFamilyProj k
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensorObj (DGAlgebra k) NFin.{u + 1}
  have := quasicategory_moduleFamily k
  obtain ⟨σ, hσ, hσe, hσv⟩ := MarkedPair.exists_transported_section hq
    ((hL.symm).lift_left (SSet.const (NFin.pt.{u + 1} 1))) (sectionMap D) (sectionMap_proj D)
    (fun e => isCoCartesianEdge_sectionMap D e (h _))
  obtain ⟨F, hF⟩ := exists_sheaf_of_section Y L hd σ hσ hσe
  refine ⟨F, fun j => ?_⟩
  obtain ⟨e₁, he₁, -⟩ := hF j
  obtain ⟨i, hi⟩ := hσv j
  rw [isInvertibleEdge_iff_isIso_class] at he₁ hi
  let a₁ := Truncated.HomotopyCategory.homMk e₁.toTruncated
  let a₂ := Truncated.HomotopyCategory.homMk i.toTruncated
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (a₁ ≫ inv a₂)
  exact ⟨e, (isInvertibleEdge_iff_isIso_class e).2 (he ▸ inferInstance)⟩

end DGModulePair

end DerivedGeometry
