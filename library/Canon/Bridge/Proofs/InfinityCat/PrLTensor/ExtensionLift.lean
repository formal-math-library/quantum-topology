import Canon.Bridge.Proofs.InfinityCat.PrLTensor.ProductLift
import Canon.Bridge.Proofs.InfinityCat.Rigid.MonoidalSection.Lift
import Canon.Bridge.Proofs.InfinityCat.Rigid.OperatorColimits

/-!
# Extending diagrams in the operad of presentable infinity-categories

A diagram in the operad of presentable infinity-categories on a simplicial subset with all
vertices extends to the whole simplicial set as soon as its diagram of products extends to a
diagram of infinity-categories whose remaining edges are operators: such a diagram lifts to the
nerve of operators, and the paths along the functor of products map by trivial fibrations to both
operads, with the constant paths as a section over the given subset.

See more: Lurie, *Higher algebra*, Proposition 2.4.1.5; *Higher topos theory*, 2.2.5.1.

## Main results

* `InfinityCat.PrLTensor.exists_extension_of_operators`: extension from the nerve of operators.
* `InfinityCat.PrLTensor.exists_extension`: extension from infinity-categories.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet CoherentNerve

noncomputable section

namespace InfinityCat

namespace ProductOperators

/-- An edge between two families is a multilinear morphism, up to natural equivalence of the
functor. -/
theorem exists_multilinear_of_edge {X Y : ProductOperators.{w, u}}
    (e : Edge (object X) (object Y)) :
    ∃ (f : CatFamily.productObj (PresentableFamily.toCatFamily X) ⟶
        CatFamily.productObj (PresentableFamily.toCatFamily Y))
      (o : PresentableFamily.toCatFamily X ⟶ PresentableFamily.toCatFamily Y),
      PresentableFamily.IsMultilinear.{w} o ∧
        Straightening.arrowOfEdge (C := CatObj.{u}) (forget.app (op ⦋1⦌) e.edge) = Arrow.mk f ∧
        proj.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁
          (show FinPtd.of.{u + 1} X.1 ⟶ FinPtd.of Y.1 from CatFamily.index o) ∧
        AreNaturallyEquivalent f (CatFamily.productHom o) := by
  obtain ⟨f, rfl⟩ := exists_edgeOf_eq e
  obtain ⟨o, hi, ho, he⟩ := exists_multilinear_areNaturallyEquivalent f
  refine ⟨functorOf f, o, ho, ?_, ?_, he.symm⟩
  · exact (CatTransfer.arrowOfEdge_edge ((edgeOf f).map forget)).trans
      (congrArg (Arrow.mk (T := CatObj.{u})) (functor_map_edgeOf f))
  · exact (proj_app_edge_ofNerve f).trans (congrArg
      (fun φ : FinPtd.of.{u + 1} X.1 ⟶ FinPtd.of Y.1 => ComposableArrows.mk₁ φ) hi.symm)

end ProductOperators

namespace PrLTensor

variable {L : SSet.{u + 1}} (A : L.Subcomplex)

/-- **A diagram extends when its diagram of operators does**, over the same pointed finite
sets. -/
theorem exists_extension_of_operators (f : (A : SSet.{u + 1}) ⟶ PrLTensor.{w, u})
    (s : L ⟶ SimplicialNerve ProductOperators.{w, u}) (h : A.ι ≫ s = f ≫ toOperators) :
    ∃ t : L ⟶ PrLTensor.{w, u}, A.ι ≫ t = f ∧ t ≫ proj = s ≫ ProductOperators.proj := by
  let G := ProductOperators.ofFamilies.{w, u}
  have : ∀ X Y : PresentableFamily.subcategory.{w, u}.Obj, KanComplex (sHom X Y) :=
    fun X Y => inferInstance
  have ht := rlp_monomorphisms_mapOfEnriched (Paths.target G) (fun X => ⟨⟨X⟩, rfl⟩)
    fun X Y => Paths.rlp_monomorphisms_target X Y
      (ProductOperators.exists_retraction_ofFamilies X.obj Y.obj)
  have := ht A.ι (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (f ≫ mapOfEnriched (Paths.constant G)) A.ι (mapOfEnriched (Paths.target G)) s :=
    ⟨(Category.assoc _ _ _).trans ((congrArg (f ≫ ·) ((mapOfEnriched_comp _ _).symm.trans
      (congrArg mapOfEnriched (Paths.constant_comp_target G)))).trans h.symm)⟩
  refine ⟨sq.lift ≫ mapOfEnriched (Paths.source G), ?_, ?_⟩
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ mapOfEnriched (Paths.source G))
      sq.fac_left).trans ((Category.assoc _ _ _).trans ?_))
    exact (congrArg (f ≫ ·) ((mapOfEnriched_comp _ _).symm.trans
      ((congrArg mapOfEnriched (Paths.constant_comp_source G)).trans mapOfEnriched_id))).trans
      (Category.comp_id f)
  · have hπ : mapOfEnriched (Paths.target G) ≫ ProductOperators.proj =
        mapOfEnriched (Paths.source G) ≫ proj := by
      ext d S
      exact (Paths.toNerveApp_target_eq ProductOperators.isConstantOnEdges_indexFunctor
          d.unop.len S).trans
        (congrArg (fun φ => φ.app d ((mapOfEnriched (Paths.source G)).app d S)) toOperators_proj)
    exact (Category.assoc _ _ _).trans ((congrArg (sq.lift ≫ ·) hπ.symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ ProductOperators.proj) sq.fac_right)))

/-- **A diagram with all vertices extends when its diagram of products does, by operators.** -/
theorem exists_extension (hA : ∀ k : L _⦋0⦌, k ∈ A.obj (op ⦋0⦌))
    (f : (A : SSet.{u + 1}) ⟶ PrLTensor.{w, u}) (G : L ⟶ CatInfty.{u}) (ν : L ⟶ NFin.{u + 1})
    (hG : A.ι ≫ G = f ≫ inclusion ≫ CatInftyTimes.product) (hν : A.ι ≫ ν = f ≫ proj)
    (hedge : ∀ {k l : L _⦋0⦌} (e : Edge k l), e.edge ∈ A.obj (op ⦋1⦌) ∨
      ∀ (X Y : PresentableFamily.{w, u}), f.app (op ⦋0⦌) ⟨k, hA k⟩ = object X.2 →
        f.app (op ⦋0⦌) ⟨l, hA l⟩ = object Y.2 →
          ∃ (g : CatFamily.productObj (PresentableFamily.toCatFamily X) ⟶
              CatFamily.productObj (PresentableFamily.toCatFamily Y))
            (o : PresentableFamily.toCatFamily X ⟶ PresentableFamily.toCatFamily Y),
            PresentableFamily.IsMultilinear.{w} o ∧
              Straightening.arrowOfEdge (C := CatObj.{u}) (G.app (op ⦋1⦌) e.edge) = Arrow.mk g ∧
              ν.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁
                (show FinPtd.of.{u + 1} X.1 ⟶ FinPtd.of Y.1 from CatFamily.index o) ∧
              AreNaturallyEquivalent g (CatFamily.productHom o)) :
    ∃ t : L ⟶ PrLTensor.{w, u}, A.ι ≫ t = f ∧ t ≫ proj = ν := by
  let X : L _⦋0⦌ → PresentableFamily.{w, u} := fun k =>
    (show PresentableFamily.subcategory.{w, u}.Obj from
      EnrichedFunctor.obj (f.app (op ⦋0⦌) ⟨k, hA k⟩) ⟨⟨0⟩⟩)
  have hX : ∀ k, f.app (op ⦋0⦌) ⟨k, hA k⟩ = object (X k).2 := fun k =>
    CoherentNerve.vertex_ext rfl
  have hGk : ∀ k, G.app (op ⦋0⦌) k = (inclusion ≫ CatInftyTimes.product).app (op ⦋0⦌)
      (object (X k).2) := fun k =>
    (congrArg (fun φ : (A : SSet.{u + 1}) ⟶ _ => φ.app (op ⦋0⦌) ⟨k, hA k⟩) hG).trans
      (congrArg ((inclusion ≫ CatInftyTimes.product).app (op ⦋0⦌)) (hX k))
  have hνk : ∀ k, ν.app (op ⦋0⦌) k = NFin.pt (X k).1 := fun k =>
    (congrArg (fun φ : (A : SSet.{u + 1}) ⟶ _ => φ.app (op ⦋0⦌) ⟨k, hA k⟩) hν).trans
      (ComposableArrows.ext₀ rfl)
  obtain ⟨s, hs, hsν, hsv⟩ := ProductOperators.exists_lift G ν X
    (fun k => (congrArg (fun v : CatInfty.{u} _⦋0⦌ => (EnrichedFunctor.obj v ⟨⟨0⟩⟩ : CatObj.{u}))
      (hGk k)).trans rfl) hνk (fun {k l} e => by
      rcases hedge e with he | he
      · have h₁ : (A : SSet.{u + 1}).δ 1 ⟨e.edge, he⟩ = ⟨k, hA k⟩ := Subtype.ext e.src_eq
        have h₀ : (A : SSet.{u + 1}).δ 0 ⟨e.edge, he⟩ = ⟨l, hA l⟩ := Subtype.ext e.tgt_eq
        let e' : Edge (ProductOperators.object (X k)) (ProductOperators.object (X l)) :=
          Edge.mk (toOperators.app _ (f.app _ ⟨e.edge, he⟩))
            ((SSet.δ_naturality_apply (f ≫ toOperators) 1 ⟨e.edge, he⟩).symm.trans
              ((congrArg ((f ≫ toOperators).app _) h₁).trans (CoherentNerve.vertex_ext rfl)))
            ((SSet.δ_naturality_apply (f ≫ toOperators) 0 ⟨e.edge, he⟩).symm.trans
              ((congrArg ((f ≫ toOperators).app _) h₀).trans (CoherentNerve.vertex_ext rfl)))
        obtain ⟨g, o, ho, hg, hν', hgo⟩ := ProductOperators.exists_multilinear_of_edge e'
        refine ⟨g, o, ho, ?_, ?_, hgo⟩
        · refine Eq.trans (congrArg (Straightening.arrowOfEdge (C := CatObj.{u})) ?_) hg
          exact congrArg (fun φ : (A : SSet.{u + 1}) ⟶ _ => φ.app (op ⦋1⦌) ⟨e.edge, he⟩) hG
        · refine Eq.trans ?_ hν'
          refine (congrArg (fun φ : (A : SSet.{u + 1}) ⟶ _ => φ.app (op ⦋1⦌) ⟨e.edge, he⟩)
            hν).trans ?_
          exact (congrArg (fun φ : PrLTensor.{w, u} ⟶ _ => φ.app (op ⦋1⦌) (f.app _ ⟨e.edge, he⟩))
            toOperators_proj).symm
      · exact he (X k) (X l) (hX k) (hX l))
  have hsA : A.ι ≫ s = f ≫ toOperators := by
    ext d z
    refine ProductOperators.eq_of_app_eq (fun a => ?_) ?_ ?_
    · let θ : (op ⦋0⦌ : SimplexCategoryᵒᵖ).unop ⟶ d.unop :=
        SimplexCategory.const ⦋0⦌ d.unop a.down
      let k : L _⦋0⦌ := L.map θ.op z.1
      have hz : (A : SSet.{u + 1}).map θ.op z = ⟨k, hA k⟩ := rfl
      have key : ∀ φ : (A : SSet.{u + 1}) ⟶ SimplicialNerve ProductOperators.{w, u},
          (show ProductOperators.{w, u} from EnrichedFunctor.obj (φ.app d z) ⟨a⟩) =
            (show ProductOperators.{w, u} from
              EnrichedFunctor.obj (φ.app (op ⦋0⦌) ⟨k, hA k⟩) ⟨⟨0⟩⟩) := fun φ => by
        rw [← hz, NatTrans.naturality_apply φ θ.op z]
        rfl
      refine (key (A.ι ≫ s)).trans (Eq.trans ?_ (key (f ≫ toOperators)).symm)
      exact congrArg (fun v => EnrichedFunctor.obj v ⟨⟨0⟩⟩) (hsv k)
    · exact (congrArg (fun φ : L ⟶ _ => φ.app d z.1) hs).trans
        (congrArg (fun φ : (A : SSet.{u + 1}) ⟶ _ => φ.app d z) hG)
    · refine (congrArg (fun φ : L ⟶ _ => φ.app d z.1) hsν).trans
        ((congrArg (fun φ : (A : SSet.{u + 1}) ⟶ _ => φ.app d z) hν).trans ?_)
      exact (congrArg (fun φ : PrLTensor.{w, u} ⟶ _ => φ.app d (f.app d z)) toOperators_proj).symm
  obtain ⟨t, ht, htν⟩ := exists_extension_of_operators A f s hsA
  exact ⟨t, ht, htν.trans hsν⟩

end PrLTensor

end InfinityCat
