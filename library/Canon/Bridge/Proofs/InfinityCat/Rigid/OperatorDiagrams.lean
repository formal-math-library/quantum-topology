import Canon.Bridge.Proofs.InfinityCat.Rigid.MonoidalSection.Lift
import Canon.Lemmas.InfinityCat.CatTransfer.HomotopySquare
import Canon.Lemmas.InfinityCat.CatTransfer.WeakEquivalence
import Canon.Lemmas.InfinityCat.Monadicity.VertexReplacement
import Canon.Lemmas.InfinityCat.SectionsFunctor.Comparison

/-!
# Diagrams of infinity-categories equivalent to products lift to the nerve of operators

A diagram of infinity-categories over pointed finite sets whose values are equivalent to products
of presentable ones and whose edges correspond to products of multilinear morphisms is naturally
equivalent to the products of a diagram in the nerve of operators.  Edges that correspond to
universal morphisms are coCartesian there.

See more: Lurie, *Higher algebra*, Proposition 2.4.1.7 and Remark 4.8.1.9.

## Main results

* `InfinityCat.ProductOperators.exists_lift_of_equivalences`: the lift.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet

noncomputable section

namespace InfinityCat

namespace ProductOperators

/-- **A diagram with values equivalent to products and with edges given by multilinear morphisms
lifts to the nerve of operators**, up to natural equivalence, and its edges given by universal
morphisms become coCartesian. -/
theorem exists_lift_of_equivalences {L : SSet.{u + 1}} (F₀ : L ⟶ CatInfty.{u})
    (ν : L ⟶ NFin.{u + 1}) (X : L _⦋0⦌ → PresentableFamily.{w, u})
    (hν : ∀ k, ν.app (op ⦋0⦌) k = NFin.pt (X k).1)
    (ψ : ∀ k, (CatInfty.obj (F₀.app _ k)).obj ⟶
      (CatFamily.productObj (PresentableFamily.toCatFamily (X k))).carrier)
    (hψ : ∀ k, IsEquivalence (ψ k))
    (hF : ∀ {k l : L _⦋0⦌} (e : Edge k l),
      ∃ o : PresentableFamily.toCatFamily (X k) ⟶ PresentableFamily.toCatFamily (X l),
        PresentableFamily.IsMultilinear.{w} o ∧
          ν.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁
            (show FinPtd.of.{u + 1} (X k).1 ⟶ FinPtd.of (X l).1 from CatFamily.index o) ∧
          AreNaturallyEquivalent ((CatInfty.functor (e.map F₀)).hom ≫ ψ l)
            (ψ k ≫ CatFamily.productHom o)) :
    ∃ s : L ⟶ SimplicialNerve ProductOperators.{w, u},
      s ≫ proj = ν ∧ (∀ k, s.app (op ⦋0⦌) k = object (X k)) ∧
        AreNaturallyEquivalent (s ≫ forget) F₀ ∧
        ∀ {k l : L _⦋0⦌} (e : Edge k l)
          (o : (show PresentableFamily.subcategory.{w, u}.Obj from X k) ⟶
            (show PresentableFamily.subcategory.{w, u}.Obj from X l)),
          PresentableFamily.IsUniversalHom o →
          ν.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁
            (show FinPtd.of.{u + 1} (X k).1 ⟶ FinPtd.of (X l).1 from CatFamily.index o.1) →
          AreNaturallyEquivalent ((CatInfty.functor (e.map F₀)).hom ≫ ψ l)
            (ψ k ≫ CatFamily.productHom o.1) →
          IsCoCartesianEdge proj.{w, u} (s.app (op ⦋1⦌) e.edge) := by
  have := Straightening.quasicategory_catInfty.{u}
  let P : L _⦋0⦌ → CatObj.{u} := fun k =>
    CatFamily.productObj (PresentableFamily.toCatFamily (X k))
  let O : L _⦋0⦌ → CatObj.{u} := fun k =>
    (EnrichedFunctor.obj (F₀.app (op ⦋0⦌) k) ⟨⟨0⟩⟩ : CatObj.{u})
  have : ∀ k, Quasicategory (O k).carrier := fun k => (hψ k).1
  have : ∀ k, Quasicategory (P k).carrier := fun k => (hψ k).2.1
  have hR : ∀ k, ∃ R : P k ⟶ O k,
      IsEquivalence (X := (P k).carrier) (Y := (O k).carrier) R ∧
      AreNaturallyEquivalent (X := (P k).carrier) (Y := (P k).carrier)
        (R ≫ ψ k) (𝟙 (P k).carrier) := fun k => by
    obtain ⟨_, _, R, h₁, h₂⟩ := hψ k
    exact ⟨R, ⟨inferInstance, inferInstance, ψ k, h₂.symm, h₁.symm⟩, h₂⟩
  choose R hRe hR₂ using hR
  let y : L _⦋0⦌ → CatInfty.{u} _⦋0⦌ := fun k =>
    (CoherentNerve.ofNerve CatObj.{u}).app (op ⦋0⦌) (nerveEquiv.symm (P k))
  let r : L _⦋0⦌ → CatInfty.{u} _⦋1⦌ := fun k =>
    (CoherentNerve.ofNerve CatObj.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ (R k))
  let c : ∀ k : L _⦋0⦌, Edge (y k) (F₀.app (op ⦋0⦌) k) := fun k => Edge.mk (r k)
    ((SSet.δ_naturality_apply (CoherentNerve.ofNerve CatObj.{u}) (1 : Fin 2)
      (ComposableArrows.mk₁ (R k))).symm.trans (congrArg _ (ComposableArrows.ext₀ rfl)))
    (((SSet.δ_naturality_apply (CoherentNerve.ofNerve CatObj.{u}) (0 : Fin 2)
      (ComposableArrows.mk₁ (R k))).symm.trans (congrArg _
        (show (nerve CatObj.{u}).δ (0 : Fin 2) (ComposableArrows.mk₁ (R k)) =
          nerveEquiv.symm (O k) from ComposableArrows.ext₀ rfl))).trans
        (CoherentNerve.vertex_ext rfl :
          (CoherentNerve.ofNerve CatObj.{u}).app (op ⦋0⦌) (nerveEquiv.symm (O k)) =
            F₀.app (op ⦋0⦌) k))
  have hc' : ∀ k, IsInvertibleEdge (c k) := fun k => isInvertibleEdge_of_edge_eq
    (f := Edge.mk' (r k)) rfl (CatObj.isInvertibleEdge_ofNerve (R k) (hRe k))
  obtain ⟨H, h₁, h₀, hH⟩ := exists_homotopy_of_components F₀ y c hc'
  have hcomp : ∀ k : L _⦋0⦌, Straightening.arrowOfEdge (C := CatObj.{u})
      (MapEdge.component H rfl h₁ k).edge = Arrow.mk (R k) := fun k =>
    (congrArg (Straightening.arrowOfEdge (C := CatObj.{u})) (hH k)).trans
      (congrArg Arrow.mk (CoherentNerve.underlying_ofOrderFunctor_map_edgePath _ _ _ _))
  have key : ∀ {k l : L _⦋0⦌} (e : Edge k l)
      (o : PresentableFamily.toCatFamily (X k) ⟶ PresentableFamily.toCatFamily (X l)),
      AreNaturallyEquivalent ((CatInfty.functor (e.map F₀)).hom ≫ ψ l)
        (ψ k ≫ CatFamily.productHom o) →
      ∃ f : P k ⟶ P l, Straightening.arrowOfEdge (C := CatObj.{u})
          ((ι₀ ≫ H).app (op ⦋1⦌) e.edge) = Arrow.mk f ∧
        AreNaturallyEquivalent f (CatFamily.productHom o) := by
    intro k l e o hFo
    obtain ⟨d, ⟨t₁⟩, ⟨t₂⟩⟩ := exists_compStruct_of_homotopy H (f := ι₀ ≫ H) rfl h₁ e
    obtain ⟨f, hf, hsq⟩ := CatInfty.exists_functor_square _ _ _ _ t₁ t₂ (hcomp _) (hcomp _)
    refine ⟨f, hf, ?_⟩
    let f₀ : (O k).carrier ⟶ (O l).carrier := (CatInfty.functor (e.map F₀)).hom
    let f' : (P k).carrier ⟶ (P l).carrier := f
    have e₂ : AreNaturallyEquivalent (X := (P k).carrier) (Y := (P l).carrier) f'
        (R k ≫ f₀ ≫ ψ l) := by
      have h : AreNaturallyEquivalent f' (f' ≫ R l ≫ ψ l) :=
        (congrArg (AreNaturallyEquivalent · (f' ≫ R l ≫ ψ l)) (Category.comp_id f')).mp
          ((hR₂ l).symm.comp_left f')
      exact h.trans (hsq.comp_right (ψ l))
    refine e₂.trans ((hFo.comp_left (R k)).trans ?_)
    have h := (hR₂ k).comp_right (CatFamily.productHom o)
    rw [Category.id_comp] at h
    exact h
  obtain ⟨s, hs, hsp, hsv⟩ := ProductOperators.exists_lift (ι₀ ≫ H) ν X
    (fun k => congrArg (fun v : CatInfty.{u} _⦋0⦌ => (EnrichedFunctor.obj v ⟨⟨0⟩⟩ : CatObj.{u}))
      (h₀ k))
    hν (fun {k l} e => by
      obtain ⟨o, ho, hνo, hFo⟩ := hF e
      obtain ⟨f, hf, hfo⟩ := key e o hFo
      exact ⟨f, o, ho, hf, hνo, hfo⟩)
  refine ⟨s, hsp, hsv, ?_, fun {k l} e o ho hνo hFo => ?_⟩
  · rw [hs]
    exact ⟨H, rfl, h₁, fun k => isInvertibleEdge_of_edge_eq (f := c k) (hH k).symm (hc' k)⟩
  obtain ⟨f₁, hf₁, hfu⟩ := key e o.1 hFo
  obtain ⟨f, hf⟩ := ProductOperators.exists_edgeOf_eq ((e.map s).ofEq (hsv _) (hsv _))
  have hfe := congrArg Edge.edge hf
  refine (congrArg (IsCoCartesianEdge proj.{w, u}) hfe).mp
    (ProductOperators.isCoCartesianEdge_of_natEquiv ho f ?_ ?_)
  · refine Arrow.mk_injective _ _ (congrArg
      (fun z : ComposableArrows FinPtd.{u + 1} 1 => Arrow.mk z.hom)
        (((ProductOperators.proj_app_edge_ofNerve f).symm.trans
          (congrArg (ProductOperators.proj.app (op ⦋1⦌)) hfe)).trans
            ((ConcreteCategory.congr_hom (congr_app hsp (op ⦋1⦌)) _).trans hνo)))
  · obtain rfl : ProductOperators.functorOf f = f₁ := by
      refine Arrow.mk_injective (T := CatObj.{u}) _ _ ?_
      refine (congrArg (Arrow.mk (T := CatObj.{u}))
        (ProductOperators.functor_map_edgeOf f).symm).trans ?_
      refine (CatTransfer.arrowOfEdge_edge
        ((ProductOperators.edgeOf f).map ProductOperators.forget)).symm.trans ?_
      refine (congrArg (fun z => Straightening.arrowOfEdge (C := CatObj.{u})
        (ProductOperators.forget.app (op ⦋1⦌) z)) hfe).trans ?_
      refine Eq.trans ?_ hf₁
      exact congrArg (Straightening.arrowOfEdge (C := CatObj.{u}))
        (ConcreteCategory.congr_hom (congr_app hs (op ⦋1⦌)) _)
    exact hfu

end ProductOperators

end InfinityCat
