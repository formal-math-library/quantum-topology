import Canon.Bridge.Proofs.InfinityCat.SelfModule.Basic
import Canon.InfinityCat.ModuleExteriorProduct
import Canon.Lemmas.InfinityCat.ModuleUnit.TransformationArrows
import Canon.Lemmas.InfinityCat.MonoidNerveEdges
import Canon.Lemmas.InfinityCat.Operators.MonoidalModuleAction
import Canon.Lemmas.InfinityCat.TensorPairingExistence.ModuleArrows

/-!
# Tensor triples from the merges of a symmetric monoidal infinity-category over itself

An object of a symmetric monoidal infinity-category over itself over `{*, 1}` with its marked
point is a pair.  The edge that is the object and the sources of the coCartesian edges that
forget and that merge the ordinary point form a tensor triple: the merge is the tensor product
(Lurie, *Higher algebra*, Section 4.5.1).

## Main definitions and results

* `InfinityCat.selfModule.source`: the family with the marked entry.
* `InfinityCat.selfModule.isTensorTriple_of_merge`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

namespace selfModule

variable {V : SSet.{u}} (q : V ⟶ NFin.{u})

/-- The source of the edge that an object of `q`, as a module over itself, is given by. -/
noncomputable abbrev source : selfModule q ⟶ V :=
  arrow q ≫ arrowEnd V 0

/-- The sources lie over keeping the marked point as a point. -/
theorem source_comp : source q ≫ q = toBase q ≫ nerveMap MarkedFin.withMarked := by
  refine (Category.assoc _ _ _).trans ((congrArg (arrow q ≫ ·) (map_arrowEnd q 0).symm).trans
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ arrowEnd _ 0) (TransformationArrows.arrow_comp q MarkedFin.forgetMarked)).trans
        ((Category.assoc _ _ _).trans (congrArg (toBase q ≫ ·)
          (transformationArrow_arrowEnd_zero MarkedFin.forgetMarked))))))

variable {q}

/-- The edge of an object goes from its source to the family that acts. -/
theorem exists_arrowEdge (w : (selfModule q) _⦋0⦌) :
    ∃ f : Edge ((source q).app _ w) ((toAlgebra q).app _ w),
      f.edge = ihomEdge ((arrow q).app _ w) ∧ IsCoCartesianEdge q f.edge := by
  refine ⟨Edge.mk (ihomEdge ((arrow q).app _ w)) ?_ ?_, rfl, ?_⟩
  · exact (ihomEdge_δ (arrow q) w).1
  · exact (ihomEdge_δ (arrow q) w).2
  · exact (vertex_mem_fullSubcomplex_iff _).1 ((pullback.fst ((coCartesianArrows q).ι ≫
      (ihom (Δ[1] : SSet.{u})).map q) NMarked.forgetMarkedArrow).app _ w).2

variable {C : SymmetricMonoidalInfinityCategory.{u}}

/-- **Merging an ordinary point with the marked one is the tensor product.** -/
theorem isTensorTriple_of_merge {w b c : (selfModule C.proj) _⦋0⦌} {g : Edge w b} {m : Edge w c}
    (hg : (toBase C.proj).app _ g.edge =
      ihomEdge (NMarked.forgetPromotedArrow.app _ (NMarked.pt.{u} (ι := Fin 2) 0)))
    (hm : (toBase C.proj).app _ m.edge =
      ihomEdge (NMarked.mergePromotedArrow.app _ (NMarked.pt.{u} (ι := Fin 2) 0)))
    (hgc : IsCoCartesianEdge (toBase C.proj) g.edge)
    (hmc : IsCoCartesianEdge (toBase C.proj) m.edge)
    {f : Edge ((source C.proj).app _ w) ((toAlgebra C.proj).app _ w)}
    (hf : f.edge = ihomEdge ((arrow C.proj).app _ w)) (hfc : IsCoCartesianEdge C.proj f.edge) :
    C.IsTensorTriple f (g.map (source C.proj)) (m.map (source C.proj)) := by
  have hc := C.isSymmetricMonoidal.isCoCartesianFibration
  let c₀ : MarkedFin.{u} (Fin 2) := MarkedFin.of 0
  have key : ∀ {G : MarkedFin.{u} (Fin 2) ⥤ MarkedFin.{u} Unit} (α : MarkedFin.promote ⟶ G),
      ihomEdge ((MonoidalClosed.curry (lift (snd _ _) (fst _ _) ≫ nerveHomotopy α) :
          nerve (MarkedFin.{u} (Fin 2)) ⟶ (ihom (Δ[1] : SSet.{u})).obj _).app _
            (NMarked.pt.{u} (ι := Fin 2) 0)) = ComposableArrows.mk₁ (α.app c₀) := fun α =>
    ihomEdge_curry_nerveHomotopy α c₀
  replace hg := hg.trans (key MarkedFin.forgetPromoted)
  replace hm := hm.trans (key MarkedFin.mergePromoted)
  have hw : (toBase C.proj).app _ w = nerveEquiv.symm (MarkedFin.promote.{u}.obj c₀) := by
    refine (congrArg ((toBase C.proj).app _) g.src_eq).symm.trans
      ((δ_naturality_apply (toBase C.proj) 1 g.edge).trans
        ((congrArg ((NMarked.{u} Unit).δ 1) hg).trans ?_))
    exact ComposableArrows.ext₀ rfl
  have hs : ∀ {y : (selfModule C.proj) _⦋0⦌} (e : Edge w y),
      C.proj.app _ (e.map (source C.proj)).edge =
        (nerveMap MarkedFin.withMarked).app _ ((toBase C.proj).app _ e.edge) := fun e =>
    congrArg (fun φ => φ.app _ e.edge) (source_comp C.proj)
  refine ⟨⟨?_, hfc⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hf, ← ihomEdge_ihomMap, ← NatTrans.comp_app_apply]
    refine (congrArg (fun φ : selfModule C.proj ⟶ _ => ihomEdge (φ.app _ w))
      (TransformationArrows.arrow_comp C.proj MarkedFin.forgetMarked)).trans ?_
    refine (congrArg (fun z => ihomEdge ((transformationArrow MarkedFin.forgetMarked).app _ z))
      hw).trans ((ihomEdge_curry_nerveHomotopy MarkedFin.forgetMarked _).trans
        (congrArg ComposableArrows.mk₁ ?_))
    funext (j : Fin 2)
    fin_cases j <;> rfl
  · rw [hs g, hg]
    refine (nerveMap_app_mk₁ _ _).trans (congrArg ComposableArrows.mk₁ ?_)
    funext (j : Fin 2)
    fin_cases j <;> rfl
  · exact (TransformationArrows.isCoCartesianEdge_toBase_iff
      (α := MarkedFin.forgetMarked) hc g.edge).1 hgc
  · rw [hs m, hm]
    refine (nerveMap_app_mk₁ _ _).trans (congrArg ComposableArrows.mk₁ ?_)
    funext (j : Fin 2)
    fin_cases j <;> rfl
  · exact (TransformationArrows.isCoCartesianEdge_toBase_iff
      (α := MarkedFin.forgetMarked) hc m.edge).1 hmc

end selfModule

end InfinityCat
