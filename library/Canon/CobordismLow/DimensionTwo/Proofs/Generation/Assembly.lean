import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.Evaluation
import Canon.CobordismLow.DimensionTwo.Proofs.Generation.Cylinder
import Canon.CobordismLow.DimensionTwo.Proofs.Generation.Evaluation
import Canon.CobordismLow.DimensionTwo.Proofs.Generation.Filtration

/-!
# Evaluation at the point on the framed bordisms

Evaluation at a vertex is restriction along it.  So evaluation at a point on maps out of the
framed bordisms is a weak equivalence as soon as it is one on chosen components of the maps out of
those with minima only, for instance the universal caps, the maps extend over these components
along the filtration by index, and every map restricts to a chosen component.

## Main results

* `CobordismLow.Local.isWeakEquivalence_evalAt_iff`: evaluation at a vertex is restriction along
  it.
* `CobordismLow.DimensionTwo.Generation.isWeakEquivalence_evalAt_framedSub_of_steps`: the steps
  of the filtration together.
-/

open CategoryTheory Simplicial Opposite HigherCat HomotopicalAlgebra
open Canon (mapSpace componentsSubcomplex)

namespace CobordismLow.Local

variable {N : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N} {F : Diagram N}

/-- Evaluation of coherent transformations at the vertex of a map out of a corepresentable
diagram is restriction along the map, up to weak equivalences. -/
theorem isWeakEquivalence_evalAt_iff (d : Index N) (p : corep d ⟶ F) :
    IsWeakEquivalence (coherentNat.evalAt (F := F) (G := Functor.uncurry.obj C) d
        ((p.app d).app (op ⦋0⦌) (𝟙 d))) ↔
      Canon.IsWeakEquivalence (mapSpace.precomp p (model C)) := by
  have e : coherentNat.evalAt (F := F) (G := Functor.uncurry.obj C) d
      ((p.app d).app (op ⦋0⦌) (𝟙 d)) = (Bridge.coherentNatIso F (Functor.uncurry.obj C)).hom ≫
        mapSpace.precomp p (model C) ≫ (evalModel C d).hom ≫
          Canon.InjectiveReplacement.counit (Functor.uncurry.obj C) d :=
    (coherentNat.precomp_evalAt p d _).symm.trans ((congrArg (_ ≫ ·)
      (DimensionOne.coherentNatIso_evalCorep_counit (Functor.uncurry.obj C) d).symm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
          (Bridge.precomp_coherentNatIso p _)).trans (Category.assoc _ _ _))))
  rw [e, ← Bridge.isWeakEquivalence_iff,
    Canon.IsWeakEquivalence.comp_iff_right (Canon.IsWeakEquivalence.of_isIso _)]
  exact Canon.IsWeakEquivalence.comp_iff_left ((Canon.IsWeakEquivalence.of_isIso
    (evalModel C d).hom).comp (DimensionOne.isWeakEquivalence_counit _ _))

end CobordismLow.Local

namespace CobordismLow.DimensionTwo.Generation

open Framed

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- **The steps of the filtration together:** evaluation of maps out of the framed bordisms at a
point among those without critical points other than minima is a weak equivalence, when it is one
over chosen components for the minima, the maps extend over them to saddles with births of indices
zero and one, and from there to maxima with births of indices one and two, and every map on the
saddles with births restricts to a chosen component. -/
theorem isWeakEquivalence_evalAt_framedSub_of_steps (hC : Local.IsTarget C) {d : Local.Index 2}
    (p : Local.corep d ⟶ minimumSub.toDiagram)
    (T : Set (SSet.π₀ (mapSpace minimumSub.toDiagram (Local.model C))))
    (hp : Canon.IsWeakEquivalence
      ((componentsSubcomplex _ T).ι ≫ mapSpace.precomp p (Local.model C)))
    (hcap : Local.ExtendsOver C T (Local.Sub.homOfLE (minimumSub_le.trans saddleSub_le)))
    (hmax : Local.ExtendsOver C
      (Local.classesOver (Local.Sub.homOfLE (minimumSub_le.trans saddleSub_le)) T)
      (Local.Sub.homOfLE (birthSub_le.trans maximumSub_le)))
    (hT : ∀ y, SSet.π₀.mk y ∈
      Local.classesOver (C := C) (Local.Sub.homOfLE (minimumSub_le.trans saddleSub_le)) T) :
    IsWeakEquivalence (coherentNat.evalAt (F := framedSub.toDiagram)
      (G := Functor.uncurry.obj C) d (((p ≫ (Local.Sub.homOfLE (minimumSub_le.trans saddleSub_le) ≫
        Local.Sub.homOfLE (birthSub_le.trans maximumSub_le))).app d).app (op ⦋0⦌) (𝟙 d))) := by
  rw [Local.isWeakEquivalence_evalAt_iff, mapSpace.precomp_comp]
  refine (hcap.comp hmax).isWeakEquivalence_eval_of_forall hC
    (Set.eq_univ_of_forall fun c ↦ ?_) hp
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
  rw [Local.classesOver_comp, Local.mk_mem_classesOver]
  exact hT _

end CobordismLow.DimensionTwo.Generation
