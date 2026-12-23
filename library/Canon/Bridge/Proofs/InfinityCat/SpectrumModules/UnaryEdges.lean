import Canon.Bridge.Proofs.InfinityCat.SpectrumModules.AlgebraSegal
import Canon.Lemmas.InfinityCat.CatTransfer.Formulas
import Canon.Lemmas.InfinityCat.CoCartesianInvertibleBase
import Canon.Lemmas.InfinityCat.Multilinear.FewVariables
import Canon.Lemmas.InfinityCat.NerveEdges
import Canon.Lemmas.InfinityCat.PresentableTensor.FullParts
import Canon.Lemmas.InfinityCat.RelativeTensor.Uniqueness

/-!
# Invertible edges between one-member families of presentable infinity-categories

Restriction along an equivalence is an equivalence of colimit preserving maps, so an operation in
one variable that is an equivalence is universal, and its edge of `Pr^{L,⊗}` is coCartesian over
an identity, hence invertible.  Conversely the functor of an invertible edge is an equivalence.

See more: Lurie, *Higher algebra*, Proposition 4.8.1.15.

## Main results

* `InfinityCat.restrictsToEquivalence_of_isEquivalence`: restriction along an equivalence.
* `InfinityCat.isUniversalMultilinear_of_isEquivalence`: equivalences are universal in one
  variable.
* `InfinityCat.PrLTensor.isInvertibleEdge_single_iff`: the criterion.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed SimplicialCategory
  Simplicial Opposite SSet
open CobordismGeneral.Localisation

noncomputable section

namespace InfinityCat

variable {X Y E : SSet.{u}}

/-- Restriction along an equivalence is an equivalence of colimit preserving maps. -/
theorem restrictsToEquivalence_of_isEquivalence [Quasicategory E]
    (hE : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E)
    {φ : X ⟶ Y} (hφ : IsEquivalence φ) :
    RestrictsToEquivalence φ (cocontinuousMaps.{w} Y E) (cocontinuousMaps.{w} X E) := by
  obtain ⟨_, _, G, h₁, h₂⟩ := id hφ
  have hG : IsEquivalence G := ⟨inferInstance, inferInstance, φ, h₂.symm, h₁.symm⟩
  refine exists_isEquivalence_restrict_of_iff (CatTransfer.isEquivalence_pre hφ E) (fun v => ?_)
    fun a b hab ha => ?_
  · change SSet.PreservesSmallColimits.{w} (homOfVertex v) ↔
      SSet.PreservesSmallColimits.{w} (homOfVertex _)
    rw [homOfVertex_pre]
    refine ⟨fun h => PresentableObj.preservesSmallColimits_comp hφ.preservesSmallColimits h,
      fun h => preservesSmallColimits_of_areNaturallyEquivalent hE
        (PresentableObj.preservesSmallColimits_comp hG.preservesSmallColimits h) ?_⟩
    simpa only [Category.id_comp, Category.assoc] using h₂.comp_right (homOfVertex v)
  · refine preservesSmallColimits_of_areNaturallyEquivalent hE ha
      (areNaturallyEquivalent_iff_vertexIso.2 ?_)
    have e : ∀ v : ((ihom X).obj E) _⦋0⦌, homVertexEquiv X E (homOfVertex v) = v := fun v =>
      SSet.diagramVertex_homOfVertex_eq v
    rwa [e, e]

/-- An equivalence is a universal multilinear map in one variable. -/
theorem isUniversalMultilinear_of_isEquivalence {φ : X ⟶ Y} (hφ : IsEquivalence φ) :
    IsUniversalMultilinear.{w} (X := fun _ : Unit => X) (Y := fun _ : Unit => Y)
      (piSSetLift fun _ => piSSetProj () ≫ φ) := by
  intro E _ hE
  have : IsIso (piSSetProj (X := fun _ : Unit => X) ()) :=
    ⟨piSSetLift fun _ => 𝟙 X, piSSet_hom_ext fun _ => rfl, piSSetLift_proj _ _⟩
  have hproj : RestrictsToEquivalence (piSSetProj (X := fun _ : Unit => X) ())
      (cocontinuousMaps.{w} X E) (multilinearMaps.{w} (fun _ : Unit => X) E) := by
    refine restrictsToEquivalence_of_isIso _ fun v => ?_
    change PreservesColimitsSeparately.{w} (homOfVertex _) ↔
      SSet.PreservesSmallColimits.{w} (homOfVertex v)
    rw [homOfVertex_pre]
    refine ⟨fun h => ?_, fun h _ x => ?_⟩
    · have h' := h () fun i hi => (hi rfl).elim
      rwa [← Category.assoc, piSSetInsert_proj_self, Category.id_comp] at h'
    · rwa [← Category.assoc, piSSetInsert_proj_self, Category.id_comp]
  exact (restrictsToEquivalence_single.comp
    (restrictsToEquivalence_of_isEquivalence hE hφ)).comp hproj

namespace PrLTensor

open PresentableFamily

/-- **Invertible edges between one-member families.** An edge over the identity of `{*, 1}` is
invertible if and only if its operation is an equivalence. -/
theorem isInvertibleEdge_single_iff {X Y : PresentableObj.{w, u}}
    (h : PresentableFamily.single X ⟶ PresentableFamily.single Y)
    (hidx : CatFamily.index h.1 (0 : Fin 1) = some (0 : Fin 1)) :
    IsInvertibleEdge (Edge.mk' ((CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj).app
        (op ⦋1⦌) (ComposableArrows.mk₁ h))) ↔
      IsEquivalence ((piSSetLift
        (X := fun _ : {i : Fin 1 // CatFamily.index h.1 i = some (0 : Fin 1)} => X.carrier)
          fun _ => 𝟙 X.carrier) ≫ CatFamily.operation h.1 (0 : Fin 1)) := by
  let ι' := {i : Fin 1 // CatFamily.index h.1 i = some (0 : Fin 1)}
  let diag : X.carrier ⟶ piSSet (fun _ : ι' => X.carrier) := piSSetLift fun _ => 𝟙 _
  constructor
  · intro he
    let δX : X.carrier ⟶ piSSet (toCatFamily (single X)).member := piSSetLift fun _ => 𝟙 _
    let πY : piSSet (toCatFamily (single Y)).member ⟶ Y.carrier := piSSetProj (0 : Fin 1)
    have : IsIso δX := ⟨piSSetProj (0 : Fin 1), piSSetLift_proj _ _, piSSet_hom_ext fun k => by
      obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      rfl⟩
    have : IsIso πY := ⟨piSSetLift fun _ => 𝟙 _, piSSet_hom_ext fun k => by
      obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      rfl, piSSetLift_proj _ _⟩
    have key : δX ≫ (CatInfty.functor ((Edge.mk' (homEdge h)).map toCatInfty)).hom ≫ πY =
        diag ≫ CatFamily.operation h.1 (0 : Fin 1) := by
      have e : (CatInfty.functor ((Edge.mk' (homEdge h)).map toCatInfty)).hom =
          CatFamily.productHom h.1 := mapOf_toCatInfty_homEdge h
      exact congrArg (fun k => δX ≫ k ≫ πY) e
    rw [← key]
    exact (isEquivalence_of_isIso δX).comp
      ((CatTransfer.isEquivalence_functor (he.map toCatInfty)).comp (isEquivalence_of_isIso πY))
  · intro hφ
    let σ : Unit → ι' := fun _ => ⟨0, hidx⟩
    have hσ : Function.Bijective σ :=
      ⟨fun _ _ _ => rfl, fun b => ⟨(), Subtype.ext (Subsingleton.elim (α := Fin 1) _ _)⟩⟩
    have hu : IsUniversalHom h := by
      intro k
      obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      refine cast (congrArg (fun r => IsUniversalMultilinear.{w} r) ?_)
        ((isUniversalMultilinear_reindex.{w} (X := fun _ : ι' => X.carrier) hσ).comp
          (isUniversalMultilinear_of_isEquivalence.{w} hφ))
      have hp : piSSetProj (X := fun _ : ι' => X.carrier) (σ ()) ≫ diag = 𝟙 _ :=
        piSSet_hom_ext fun q => by
          obtain ⟨_, rfl⟩ := hσ.2 q
          rfl
      refine piSSet_hom_ext fun _ => ?_
      exact ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ CatFamily.operation h.1 (0 : Fin 1)) hp)).trans (Category.id_comp _)
    refine (isInvertibleEdge_iff_edge _).2 (IsCoCartesianEdge.isInvertibleEdge_of_base
      innerFibration_proj.{w, u} _ (isCoCartesianEdge_of_isUniversalHom h hu) ?_)
    have hb : proj.{w, u}.app (op ⦋1⦌) (homEdge h) =
        (nerve.edgeMk (𝟙 (FinPtd.of.{u + 1} 1))).edge :=
      (proj_app_edge_ofNerve h).trans (congrArg
        (fun f => ComposableArrows.mk₁ (X₀ := FinPtd.of.{u + 1} 1) (X₁ := FinPtd.of 1) f)
        (funext fun q => by
          obtain rfl : q = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
          exact hidx))
    change (NFin.{u + 1}).IsInvertibleEdge (proj.app (op ⦋1⦌) (homEdge h))
    rw [hb]
    exact (isInvertibleEdge_iff_edge _).1
      (isInvertibleEdge_edgeMk_of_isIso (𝟙 (FinPtd.of.{u + 1} 1)))

end PrLTensor

end InfinityCat
