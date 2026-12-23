import Canon.Bridge.Proofs.InfinityCat.ClassifiedHomotopy
import Canon.Bridge.Proofs.InfinityCat.SpanDiagram.ForwardCorrespondences
import Canon.InfinityCat.PrLAlgebra
import Canon.Lemmas.InfinityCat.CatElements.StrictDiagrams
import Canon.Lemmas.InfinityCat.SpanDiagram.Tuples

/-!
# Algebras of forward correspondences classify what their strict functors classify

Let a map `Φ` of correspondences of tuples to presentable infinity-categories have the descended
map of a functor `F` as underlying map.  One transformation compares it on all forward
correspondences with `F`: so the algebras of functors to tuples classify whatever the strict
diagrams of their values classify, and the comparisons at the vertices commute with the maps
between tuples.

## Main definitions and results

* `InfinityCat.spanDiagramsOver.forwardValues`.
* `InfinityCat.spanDiagramsOver.exists_forwardComparison`.
-/

universe w u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open CobordismGeneral.FirstVertex CobordismGeneral.Localisation InfinityCat.SpanDescent

noncomputable section

namespace InfinityCat.spanDiagramsOver

variable {C : Type (u + 1)} [Category.{u} C] {F : PointedTuple C ⥤ SSet.{u}}
  (hF : ∀ X, Quasicategory (F.obj X))

/-- The values of a functor to tuples, on pointed finite sets of the smaller universe. -/
def forwardValues (G : FinPtd.{u + 1} ⥤ PointedTuple C) : FinPtd.{u} ⥤ CatObj.{u} :=
  FinPtd.changeUniverse.{u + 1, u} ⋙ G ⋙ catObjFunctor F hF

/-- The chains of tuples of the chains of pointed sets under a functor. -/
def chainsMap (G : FinPtd.{u + 1} ⥤ PointedTuple C) : NFin.{u + 1} ⟶ nerve (PointedTuple C) where
  app n := ↾fun a => (show ComposableArrows FinPtd.{u + 1} n.unop.len from a) ⋙ G
  naturality _ _ _ := rfl

/-- The values of the functor on chains of tuples, as a diagram. -/
abbrev forwardDiagram : nerve (PointedTuple C) ⟶ CatInfty.{u} :=
  nerveMap (catObjFunctor F hF) ≫ CoherentNerve.ofNerve CatObj.{u}

/-- Along a functor to tuples that diagram is the strict diagram of the values. -/
theorem ofULift_nerveMap_forwardDiagram (G : FinPtd.{u + 1} ⥤ PointedTuple C) :
    NFin.ofULift.{u} ≫ chainsMap G ≫ forwardDiagram hF = strictDiagram (forwardValues hF G) :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- The functor of an edge of that diagram is the map of `F`. -/
theorem functor_forwardDiagram_edgeMk {X Y : PointedTuple C} (f : X ⟶ Y) :
    (CatInfty.functor ((nerve.edgeMk f).map (forwardDiagram hF))).hom = F.map f := by
  have := (CatTransfer.arrowOfEdge_edge ((nerve.edgeMk f).map (forwardDiagram hF))).symm.trans
    (congrArg Arrow.mk (CoherentNerve.underlying_ofOrderFunctor_map_edgePath
      (CoherentNerve.down.{u} _ ⋙ ComposableArrows.mk₁ f ⋙ catObjFunctor F hF) ⟨0⟩ ⟨1⟩
      (Fin.zero_le (1 : Fin 2))))
  exact Arrow.mk_injective (T := CatObj.{u}) _ _ this

variable {Φ : spanDiagramsOver F PointedTuple.toFinPtd ⟶ PrLTensor.{w, u}}

/-- **One comparison of all algebras of forward correspondences.** -/
theorem exists_forwardComparison
    {Φ₀ : spanDiagramsOver F PointedTuple.toFinPtd ⟶ CatInfty.{u}}
    (hdesc : NatEquiv (firstVertex (spanDiagramsOver F PointedTuple.toFinPtd) ≫ Φ₀)
      (diagram (sectionsFunctor F PointedTuple.toFinPtd)
        fun _ => spanDiagrams.quasicategory_sectionsFunctor hF _))
    (hΦ₀ : AreNaturallyEquivalent (Φ ≫ PrLTensor.inclusion ≫ CatInftyTimes.product) Φ₀) :
    ∃ v : ∀ x : (nerve (PointedTuple C)) _⦋0⦌,
        (CatInfty.obj ((forwardCorrespondences hF ≫ Φ ≫ PrLTensor.inclusion ≫
          CatInftyTimes.product).app _ x)).obj ⟶ (CatInfty.obj ((forwardDiagram hF).app _ x)).obj,
      (∀ x, IsEquivalence (v x)) ∧
      (∀ {x y : (nerve (PointedTuple C)) _⦋0⦌} (a : Edge x y),
        AreNaturallyEquivalent
          ((CatInfty.functor (a.map (forwardCorrespondences hF ≫ Φ ≫ PrLTensor.inclusion ≫
            CatInftyTimes.product))).hom ≫ v y)
          (v x ≫ (CatInfty.functor (a.map (forwardDiagram hF))).hom)) ∧
      ∀ (G : FinPtd.{u + 1} ⥤ PointedTuple C) {Z : SSet.{u}} {q : Z ⟶ NFin.{u}}
        {f' : catElements (strictDiagram (forwardValues hF G)) ⟶ Z},
        IsClassifyingEquivalence (strictDiagram (forwardValues hF G)) q f' →
          ∃ c : catElements (PrLTensor.diagram.{w, u} (chainsMap G ≫ forwardCorrespondences hF ≫ Φ)) ⟶ Z,
            IsClassifyingEquivalence
              (PrLTensor.diagram.{w, u} (chainsMap G ≫ forwardCorrespondences hF ≫ Φ)) q c ∧
            ∀ k : NFin.{u} _⦋0⦌, AreNaturallyEquivalentOver q
              (catElements.inclusion
                (PrLTensor.diagram.{w, u} (chainsMap G ≫ forwardCorrespondences hF ≫ Φ)) k ≫ c)
              (v ((chainsMap G).app _ (NFin.ofULift.{u}.app _ ⟨k⟩)) ≫
                catElements.inclusion (strictDiagram (forwardValues hF G)) k ≫ f') := by
  have : Quasicategory CatInfty.{u} := Straightening.quasicategory_catInfty
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  let f : nerve (PointedTuple C) ⟶ spanDiagramsOver F PointedTuple.toFinPtd :=
    forwardCorrespondences hF
  let Ψ := f ≫ Φ ≫ PrLTensor.inclusion ≫ CatInftyTimes.product
  obtain ⟨H, h₀, h₁, hH⟩ := areNaturallyEquivalent_iff_natEquiv.2 (natEquiv_trans
    (areNaturallyEquivalent_iff_natEquiv.1 (hΦ₀.comp_left f))
    (natEquiv_forwardCorrespondences hF hdesc))
  refine ⟨fun x => (CatInfty.functor (MapEdge.component H h₀ h₁ x)).hom, fun x => ?_,
    fun {x y} a => ?_, fun G Z q f' hf' => ?_⟩
  · exact CatTransfer.isEquivalence_functor (isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl (hH x))
  · obtain ⟨d, ⟨s⟩, ⟨t⟩⟩ := exists_compStruct_of_homotopy H h₀ h₁ a
    have := (CatInfty.obj (Ψ.app _ x)).property
    have := (CatInfty.obj ((forwardDiagram hF).app _ y)).property
    exact (CatTransfer.areNaturallyEquivalent_functor_compStruct s).symm.trans
      (CatTransfer.areNaturallyEquivalent_functor_compStruct t)
  · let γ := NFin.ofULift.{u} ≫ chainsMap G
    have e₀ : ι₀ ≫ γ ▷ Δ[1] ≫ H =
        PrLTensor.diagram.{w, u} (chainsMap G ≫ forwardCorrespondences hF ≫ Φ) := by
      rw [ι₀_comp_assoc, h₀]
      rfl
    have e₁ : ι₁ ≫ γ ▷ Δ[1] ≫ H = strictDiagram (forwardValues hF G) := by
      rw [ι₁_comp_assoc, h₁]
      exact ofULift_nerveMap_forwardDiagram hF G
    have hz : ∀ {A B E : SSet.{u + 1}} (φ : A ⟶ B) (K : B ⊗ Δ[1] ⟶ E) (z : A _⦋0⦌),
        SSet.yonedaEquiv (lift (SSet.const (φ.app _ z)) (𝟙 Δ[1]) ≫ K) =
          SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ φ ▷ Δ[1] ≫ K) := fun φ K z => by
      rw [lift_whiskerRight_assoc, const_comp]
    obtain ⟨c, hc, hv⟩ := hf'.exists_of_transformation (γ ▷ Δ[1] ≫ H) e₀ e₁ fun z =>
      isInvertibleEdge_of_edge_eq (f := Edge.mk' _) (hz γ H z) (hH (γ.app _ z))
    exact ⟨c, hc, fun k => hv k (MapEdge.component H h₀ h₁ (γ.app _ ⟨k⟩)) (hz γ H ⟨k⟩)⟩

end InfinityCat.spanDiagramsOver
