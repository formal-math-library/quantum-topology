import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.CoherentNerve.MappingSpaces
import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.Comparison.CoreIdentification
import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.Model.Setting
import Canon.HigherCat.ModelObject
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.UliftFibration

/-!
# The comparison of a rectification with the object of the model

Let `D₀` rectify the symmetric monoidal object `D` of a model, and let its diagram be injectively
fibrant.  The mapping spaces of a localisation of diagrams are the mapping objects of diagrams.  So
the spaces of functors into `D₀` and of objects of `D₀` compare with those of `D`, and the
comparisons commute with evaluation up to homotopy.

## Main results

* `CobordismGeneral.Localisation.diagramMap_comp_evalAt`: evaluation of strict diagrams.
* `CobordismGeneral.Models.exists_comparison_of_rectification`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
open HigherCat HigherCat.SymmMonoidalObject HigherCat.InftyNCat InfinityCat
open CobordismGeneral.Localisation CobordismGeneral.Models.FibrantObj

noncomputable section

namespace CobordismGeneral.Localisation

/-- The diagram map followed by the value at an object is the value of strict diagrams there. -/
theorem diagramMap_comp_evalAt {A : Type (u + 1)} [Category.{u} A] {C : SSet.{u + 1}} {J : Type}
    [SmallCategory J] (L : nerve A ⟶ C) (j : J) :
    diagramMap J L ≫ SSet.evalAt C (nerveEquiv.symm (AsSmall.up.obj j)) =
      nerveMap ((evaluation J A).obj j) ≫ L := by
  refine SSet.hom_ext fun q => ConcreteCategory.hom_ext _ _ fun c => ?_
  let v : (bigNerve.{u} J) _⦋0⦌ := nerveEquiv.symm (AsSmall.up.obj j)
  change (SSet.evalAt C v).app _ (((ihom (bigNerve.{u} J)).map L).app _
    (SSet.yonedaEquiv (curry (chainFamily (q := q.unop) c)))) =
      L.app q (c ⋙ (evaluation J A).obj j)
  rw [← SSet.yonedaEquiv_comp, ← curry_natural_right, ← SSet.yonedaEquiv_comp, SSet.evalAt,
    ← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id,
    show lift (SSet.const v) (curry (chainFamily (q := q.unop) c ≫ L)) =
      lift (SSet.const v) (𝟙 _) ≫
        ((bigNerve.{u} J) ◁ curry (chainFamily (q := q.unop) c ≫ L)) by
      rw [lift_whiskerLeft, Category.id_comp],
    Category.assoc, whiskerLeft_curry_ihom_ev_app]
  refine congrArg (L.app q) (CategoryTheory.Functor.ext (fun i => rfl) fun a b g => ?_)
  change (c.map _).app j ≫ (c.obj b).map (𝟙 j) = 𝟙 _ ≫ (c.map g).app j ≫ 𝟙 _
  simp only [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
  exact congrArg (fun h => (c.map h).app j) (Subsingleton.elim _ _)

end CobordismGeneral.Localisation

namespace CobordismGeneral.Models

variable {n : ℕ}

/-- The diagram of the point is injectively fibrant. -/
theorem isInjectivelyFibrant_point :
    Canon.IsInjectivelyFibrant ((segalValue.{u} n).obj (point n)) := fun _ _ _ _ _ _ =>
  ⟨{ app := fun _ => SSet.stdSimplex.isTerminalObj₀.from _
     naturality := fun _ _ _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ },
    NatTrans.ext (funext fun _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)⟩

/-- The map of diagrams with a given value at the point picks it. -/
theorem inv_pointMaps_apply {A : InftyNCat.{u} n} (x : A.obj.Obj) :
    (inv (pointMaps A)).app (op ⦋0⦌) x =
      Canon.mapSpace.ofHom ((segalValue n).map (pick x)) :=
  (congrArg ((inv (pointMaps A)).app (op ⦋0⦌)) (pointMaps_ofHom_pick x).symm).trans
    (ConcreteCategory.congr_hom
      (NatTrans.congr_app (IsIso.hom_inv_id (pointMaps A)) (op ⦋0⦌)) _)

variable {C : SSet.{u + 1}} [SSet.Quasicategory C] {L : nerve (InftyNCat.{u} n) ⟶ C}

/-- In a model a rectification of a symmetric monoidal object compares its spaces of functors and
of objects with those of the object, compatibly with evaluation. -/
theorem exists_comparison_of_rectification {hM : IsModel L}
    (hL : SSet.IsLocalizationAt
      (fun t => levelwiseWeakEquivalences n (t : ComposableArrows (InftyNCat.{u} n) 1).hom) L)
    (D : SymmMonoidalObject C) (B : SegalGamma ⥤ InftyNCat.{u} n) (b : (B.obj (1 : ℕ)).obj.Obj)
    (D₀ : SegalGamma ⥤ InftyNCat.{u} n)
    (hD₀ : Canon.IsInjectivelyFibrant ((gammaValue n).obj D₀))
    (η : SSet.Edge (diagramObj SegalGamma L D₀) (SSet.diagramVertex D.diagram))
    (hη : ((ihom (bigNerve.{u} SegalGamma)).obj C).IsInvertibleEdge η.edge) :
    ∃ (c₁ : SSet.uliftFunctor.{u + 1, u}.obj
        (symmMonoidalFun (B ⋙ ObjectProperty.ι _) (D₀ ⋙ ObjectProperty.ι _)).core ⟶
          funSpace L hM B D)
      (c₂ : SSet.uliftFunctor.{u + 1, u}.obj (((D₀ ⋙ ObjectProperty.ι _).obj (1 : ℕ)).core) ⟶
        objectSpace L D),
      IsWeakEquivalence c₁ ∧ IsWeakEquivalence c₂ ∧
        (∀ x : (D₀.obj (1 : ℕ)).obj.Obj, ∃ σ : C _⦋2⦌,
          C.δ 2 σ = ((nerve.edgeMk (pick x)).map L).edge ∧
            C.δ 0 σ = (SSet.evalAt C (SegalGamma.vertex (1 : ℕ))).app _ η.edge ∧
            C.δ 1 σ = (SSet.mapSpace.edge
              (SSet.yonedaEquiv.symm (c₂.app (op ⦋0⦌) (ULift.up x)))).edge) ∧
        ∀ φ, IsEvaluation L hM B D b φ →
          HomotopyClass.mk (SSet.uliftFunctor.{u + 1, u}.map
              (symmMonoidalFun.evalObj (A := B ⋙ ObjectProperty.ι _)
                (D₀ ⋙ ObjectProperty.ι _) b) ≫ c₂) =
            HomotopyClass.mk (c₁ ≫ φ) := by
  let U := segalValue.{u} n
  let U₁ := gammaValue.{u} n
  let L₁ := diagramMap SegalGamma L
  let R := (evaluation SegalGamma (InftyNCat.{u} n)).obj (1 : ℕ)
  let ev := SSet.evalAt C (SegalGamma.vertex (1 : ℕ))
  have hU : IsKanSaturated U := isKanSaturated_inftyNCat n
  have hL₀ : SSet.IsLocalizationAt (nerveEdges (diagramEquivalences U)) L := by
    rw [diagramEquivalences_inftyNCat]
    exact hL
  have hL₁ : SSet.IsLocalizationAt (nerveEdges (diagramEquivalences U₁)) L₁ := by
    rw [diagramEquivalences_index, diagramEquivalences_inftyNCat]
    exact isLocalizationAt_diagramMap_inftyNCat hL SegalGamma
  obtain ⟨T, hT, hTe⟩ := exists_extension hU hL₀
  obtain ⟨T₁, hT₁, hT₁e⟩ := exists_extension hU.index hL₁
  have hev : L₁ ≫ ev = nerveMap R ≫ L := diagramMap_comp_evalAt (J := SegalGamma) L (1 : ℕ)
  -- the comparison of maps of diagrams into `D₀` with functors into `D`
  let X : FibrantObj U₁ := (FibrantObj.replace hU.index).obj B
  let Y : FibrantObj U₁ := ⟨D₀, hD₀⟩
  let w : B ⟶ X.obj := toReplacement hU.index B
  have hw : diagramEquivalences U₁ w := toReplacement_mem hU.index B
  have hB : imageVertex L₁ B = SSet.diagramVertex (imageDiagram L B) := diagramObj_eq SegalGamma L B
  let α : SSet.Edge (SSet.diagramVertex (imageDiagram L B)) (imageVertex L₁ X.obj) :=
    ((nerve.edgeMk w).map L₁).ofEq hB rfl
  have hα : InfinityCat.IsInvertibleEdge α :=
    isInvertibleEdge_of_edge_eq rfl (isInvertibleEdge_map_edgeMk hL₁ hw)
  have hη' : InfinityCat.IsInvertibleEdge η := (isInvertibleEdge_iff_edge _).2 hη
  obtain ⟨k₁, hk₁w, hk₁⟩ := exists_mapSpace_comparison hT₁ hT₁e X Y hα hη'
  -- the comparison of objects
  let W : FibrantObj U := ⟨point n, isInjectivelyFibrant_point⟩
  let Y₁ : FibrantObj U := (restrictOne n).obj Y
  have hu : ev.app _ (SSet.diagramVertex D.diagram) = D.underlying :=
    SSet.evalAt_app_diagramVertex D.diagram _
  let β : SSet.Edge (imageVertex L Y₁.obj) D.underlying :=
    (η.map ev).ofEq (app_imageVertex hev D₀) hu
  obtain ⟨k₂, hk₂w, hk₂⟩ := exists_mapSpace_comparison hT hTe W Y₁
    (isInvertibleEdge_id (imageVertex L (point n)))
    (isInvertibleEdge_of_edge_eq (f := η.map ev) (f' := β) rfl (hη'.map ev))
  replace hk₂ (K : SSet.{u + 1}) (e : K ⟶ CoherentNerve.liftedHom W Y₁) :
      MapSpace.cls (e ≫ k₂) = familyCls hT e ≫ constCls K β :=
    (hk₂ K e).trans ((congrArg (· ≫ _) (constCls_id K _)).trans (Category.id_comp _))
  -- functors into `D₀` are maps of diagrams
  let m := SSet.uliftFunctor.{u + 1, u}.map
    (Canon.mapSpace.precomp (U₁.map w) (U₁.obj D₀) ≫ mapsToFunctors B D₀)
  let p := SSet.uliftFunctor.{u + 1, u}.mapIso (asIso (pointMaps (D₀.obj (1 : ℕ))))
  have hm : IsWeakEquivalence m :=
    SatakeTheory.AnimatedEquivalence.isWeakEquivalence_uliftFunctor_map
      (isWeakEquivalence_mapsToFunctors hw hD₀)
  have : SSet.KanComplex (funSpace L hM B D) := SSet.kanComplex_homSpace_of_quasicategory _ _
  have : SSet.KanComplex (objectSpace L D) := SSet.kanComplex_homSpace_of_quasicategory _ _
  obtain ⟨q, hq⟩ := (hm (funSpace L hM B D)).2 (HomotopyClass.mk k₁)
  obtain ⟨c₁, rfl⟩ := HomotopyClass.mk_surjective q
  rw [HomotopyClass.precomp_mk] at hq
  refine ⟨c₁, p.inv ≫ k₂, .of_comp_left hm (hk₁w.of_homotopyClass_eq hq.symm),
    (isWeakEquivalence_of_isIso _).comp hk₂w, fun x => ?_, fun φ ⟨s, h₂, h₀, h₁⟩ => ?_⟩
  · obtain ⟨σ⟩ := nonempty_compStruct_edge hT hk₂ (pick x)
    exact ⟨σ.simplex, σ.d₂, σ.d₀, σ.d₁.trans (congrArg (fun z => (SSet.mapSpace.edge
      (SSet.yonedaEquiv.symm (k₂.app (op ⦋0⦌) (ULift.up z)))).edge) (inv_pointMaps_apply x).symm)⟩
  · let f : W ⟶ (restrictOne n).obj X :=
      (pick b ≫ w.app (1 : ℕ) : point n ⟶ X.obj.obj (1 : ℕ))
    let r := SSet.uliftFunctor.{u + 1, u}.map
      ((restrictOne n).map X Y ≫ CoherentNerve.sPrecomp f Y₁)
    have key : HomotopyClass.mk (k₁ ≫ φ) = HomotopyClass.mk (r ≫ k₂) :=
      homotopyClass_comp_eq_of_triangle (restrictOne n) (underlying_restrict_comp_ι _ _) hev hT₁ hT
        hU.index hk₁ f hk₂ ((congrArg (ev.app _) hB.symm).trans (app_imageVertex hev B)) hu rfl
        (app_map_edgeMk hev w)
        (((nerve.nonempty_compStruct_iff (pick b) (w.app (1 : ℕ)) _).2 rfl).some.map L) φ s h₂ h₀ h₁
    have hr : m ≫ SSet.uliftFunctor.{u + 1, u}.map (symmMonoidalFun.evalObj
        (A := B ⋙ ObjectProperty.ι _) (D₀ ⋙ ObjectProperty.ι _) b) = r ≫ p.hom :=
      (SSet.uliftFunctor.{u + 1, u}.map_comp _ _).symm.trans <|
        (congrArg SSet.uliftFunctor.{u + 1, u}.map ((precomp_comp_mapsToFunctors_comp_evalObj w Y
          b).trans (Category.assoc _ _ _).symm)).trans (SSet.uliftFunctor.{u + 1, u}.map_comp _ _)
    refine (hm (objectSpace L D)).1 (Eq.trans (congrArg HomotopyClass.mk ?_) (key.symm.trans
      ((HomotopyClass.mk_comp_congr_left hq.symm φ).trans
        (congrArg HomotopyClass.mk (Category.assoc _ _ _)))))
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ p.inv ≫ k₂) hr).trans
      ((Category.assoc _ _ _).trans (congrArg (r ≫ ·) (p.hom_inv_id_assoc k₂))))

end CobordismGeneral.Models
