import Canon.Bridge.Proofs.InfinityCat.Rigid.OperatorCoCartesian
import Canon.Lemmas.InfinityCat.CatTransfer.WeakEquivalence
import Canon.Lemmas.InfinityCat.CoCartesianComposition
import Canon.Lemmas.InfinityCat.CoherentFullCoCartesian
import Canon.Lemmas.InfinityCat.CoherentTriangle

/-!
# Edges of the nerve of operators

The edges of the nerve of operators between two families are the operators between their
products.  Two operators over the same map of pointed finite sets with naturally equivalent
functors are homotopic, so an operator is coCartesian as soon as its functor is naturally
equivalent to the functor of products under universal operations.

## Main definitions

* `InfinityCat.ProductOperators.edgeOf f`: the edge of an operator.
* `InfinityCat.ProductOperators.functorOf f`: its functor between the products.

## Main results

* `InfinityCat.ProductOperators.exists_edgeOf_eq`: every edge is of this form.
* `InfinityCat.ProductOperators.areNaturallyEquivalent_of_compStruct`: triangles compose functors.
* `InfinityCat.ProductOperators.nonempty_compStruct_of_natEquiv`: the homotopy.
* `InfinityCat.ProductOperators.isCoCartesianEdge_of_natEquiv`: the coCartesian edges.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed SimplicialCategory
  Simplicial Opposite SSet

noncomputable section

namespace InfinityCat

namespace ProductOperators

variable {X Y Z : ProductOperators.{w, u}}

/-- The edge of an operator. -/
def edgeOf (f : X ⟶ Y) : Edge (object X) (object Y) :=
  Edge.mk ((CoherentNerve.ofNerve ProductOperators.{w, u}).app _ (ComposableArrows.mk₁ f))
    (δ_one_edge_ofNerve f)
    ((SSet.δ_naturality_apply (CoherentNerve.ofNerve ProductOperators.{w, u})
      (0 : Fin 2) (ComposableArrows.mk₁ f)).symm.trans (congrArg _ (ComposableArrows.ext₀ rfl)))

/-- The functor between the products of an operator. -/
def functorOf (f : X ⟶ Y) : product X ⟶ product Y :=
  f.1.1

/-- Every vertex is the family at it. -/
theorem exists_object_eq (x : (SimplicialNerve ProductOperators.{w, u}) _⦋0⦌) :
    ∃ X, object X = x :=
  ⟨x.obj ⟨⟨0⟩⟩, CoherentNerve.vertex_ext rfl⟩

/-- Every edge between families is an operator. -/
theorem exists_edgeOf_eq (e : Edge (object X) (object Y)) : ∃ f : X ⟶ Y, edgeOf f = e := by
  obtain ⟨f, hf⟩ := Straightening.exists_arrowOfEdge_eq e.edge e.src_eq e.tgt_eq
  refine ⟨f, Edge.ext ?_⟩
  refine Eq.trans ?_ (CoherentNerve.eq_ofOrderFunctor_mk₁ e.edge).symm
  exact congrArg
    (fun a : Arrow ProductOperators.{w, u} => CoherentNerve.ofOrderFunctor
      (CoherentNerve.down.{u} 1 ⋙ ComposableArrows.mk₁ a.hom)) hf.symm

/-- Naturally equivalent functors are joined in the mapping space. -/
theorem nonempty_edge_mappingSpace {A B : CatObj.{u}} {f g : A ⟶ B}
    (h : AreNaturallyEquivalent (X := A.carrier) (Y := B.carrier) f g) :
    Nonempty (Edge (X := (CatObj.mappingSpace A B : SSet.{u}))
      ⟨homEquiv' A.carrier B.carrier f, CatObj.homEquiv'_mem_core f⟩
      ⟨homEquiv' A.carrier B.carrier g, CatObj.homEquiv'_mem_core g⟩) := by
  obtain ⟨η, h₀, h₁, hη⟩ := h
  have hc := range_le_core_of_stdSimplex_one (curry η) hη.isInvertibleEdge_curry
  obtain ⟨e₀, e₁⟩ := CatTransfer.homVertexEquiv_symm_ends (Edge.mk' (yonedaEquiv (curry η)))
  have he : uncurry (yonedaEquiv.symm (Edge.mk' (yonedaEquiv (curry η))).edge) = η := by
    rw [Edge.mk'_edge, Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry]
  rw [he, h₀] at e₀
  rw [he, h₁] at e₁
  exact ⟨Edge.mk ⟨yonedaEquiv (curry η), hc _ ⟨_, rfl⟩⟩
    (Subtype.ext ((Equiv.eq_symm_apply _).1 e₀).symm)
    (Subtype.ext ((Equiv.eq_symm_apply _).1 e₁).symm)⟩

/-- The vertex of the mapping space at a functor. -/
theorem homEquiv'_catObj {A B : CatObj.{u}} (f : A ⟶ B) :
    homEquiv' A B f = (⟨homEquiv' A.carrier B.carrier f, CatObj.homEquiv'_mem_core f⟩ :
      (CatObj.mappingSpace A B : SSet.{u}) _⦋0⦌) :=
  (SSet.unitHomEquiv (CatObj.mappingSpace A B : SSet.{u})).apply_symm_apply _

/-- The vertex of the mapping object at an operator. -/
theorem homEquiv'_operator (f : X ⟶ Y) :
    (homEquiv' X Y f).1 = (homEquiv' (base X).fst (base Y).fst f.1.1,
      (⟨f.1.2⟩ : ULift.{u} ((base X).snd ⟶ (base Y).snd))) :=
  (congrArg Subtype.val ((SSet.unitHomEquiv
      (subcategory.{w, u}.hom X Y : SSet.{u})).apply_symm_apply
        ⟨homEquiv' (base X) (base Y) f.1, f.2⟩)).trans (homEquiv'_pair f.1)

/-- The functor of the image of the edge of an operator. -/
theorem functor_map_edgeOf (f : X ⟶ Y) :
    (CatInfty.functor ((edgeOf f).map forget)).hom = functorOf f := by
  refine Arrow.mk_injective (T := CatObj.{u}) _ _
    ((CatTransfer.arrowOfEdge_edge ((edgeOf f).map forget)).symm.trans ?_)
  obtain ⟨hX, hY, h⟩ := CoherentNerve.underlying_map_edgePath_of_eq _ f (rfl :
    (edgeOf f).edge = CoherentNerve.ofOrderFunctor
      (CoherentNerve.down.{u} 1 ⋙ ComposableArrows.mk₁ f))
  refine congrArg (Arrow.mk (T := CatObj.{u})) ((CoherentNerve.underlying_comp_map _ _ _).trans ?_)
  refine (congrArg (fun q => (CoherentNerve.underlying forgetFunctor).map q) h).trans ?_
  refine (congrArg (fun q => (CoherentNerve.underlying forgetFunctor).map q)
    (show eqToHom hX ≫ f ≫ eqToHom hY = f from (Category.id_comp _).trans
      (Category.comp_id _))).trans ?_
  refine (CoherentNerve.underlying_map forgetFunctor.{w, u} (x := X) (y := Y) f).trans ?_
  refine (homEquiv' _ _).symm_apply_eq.2 ?_
  exact congrArg Prod.fst (homEquiv'_operator f)

/-- A triangle of operators composes their functors. -/
theorem areNaturallyEquivalent_of_compStruct {f : X ⟶ Y} {g : Y ⟶ Z} {k : X ⟶ Z}
    (s : Edge.CompStruct (edgeOf f) (edgeOf g) (edgeOf k)) :
    AreNaturallyEquivalent (functorOf k) (functorOf f ≫ functorOf g) := by
  rw [← functor_map_edgeOf f, ← functor_map_edgeOf g, ← functor_map_edgeOf k]
  exact CatTransfer.areNaturallyEquivalent_functor_compStruct (s.map forget)

/-- Operators over the same map with naturally equivalent functors are joined by an edge. -/
theorem exists_edge_of_natEquiv {f g : X ⟶ Y}
    (hi : indexFunctor.map f = indexFunctor.map g)
    (h : AreNaturallyEquivalent (functorOf f) (functorOf g)) :
    ∃ ε : (sHom X Y) _⦋1⦌, (sHom X Y).δ 1 ε = homEquiv' X Y f ∧
      (sHom X Y).δ 0 ε = homEquiv' X Y g := by
  obtain ⟨e⟩ := nonempty_edge_mappingSpace (A := (base X).fst) (B := (base Y).fst) h
  let E : Edge (X := sHom (base X) (base Y)) (homEquiv' X Y f).1 (homEquiv' X Y g).1 :=
    Edge.mk (e.edge, ⟨f.1.2⟩)
      (Eq.trans (Prod.ext (y := (homEquiv' (base X).fst (base Y).fst f.1.1,
          (⟨f.1.2⟩ : ULift.{u} ((base X).snd ⟶ (base Y).snd))))
        (e.src_eq.trans (homEquiv'_catObj _).symm) rfl) (homEquiv'_operator f).symm)
      (Eq.trans (Prod.ext (y := (homEquiv' (base X).fst (base Y).fst g.1.1,
          (⟨g.1.2⟩ : ULift.{u} ((base X).snd ⟶ (base Y).snd))))
        (e.tgt_eq.trans (homEquiv'_catObj _).symm) (ULift.ext _ _ hi))
        (homEquiv'_operator g).symm)
  refine ⟨⟨E.edge, mem_fullSubcomplex_of_edge E
    ((vertex_mem_fullSubcomplex_iff _).1 (homEquiv' X Y f).2)
    ((vertex_mem_fullSubcomplex_iff _).1 (homEquiv' X Y g).2)⟩, Subtype.ext E.src_eq,
    Subtype.ext E.tgt_eq⟩

/-- **Operators over the same map with naturally equivalent functors are homotopic.** -/
theorem nonempty_compStruct_of_natEquiv {f g : X ⟶ Y}
    (hi : indexFunctor.map f = indexFunctor.map g)
    (h : AreNaturallyEquivalent (functorOf f) (functorOf g)) :
    Nonempty (Edge.CompStruct (edgeOf g) (edgeOf (𝟙 Y)) (edgeOf f)) := by
  obtain ⟨ε, h₁, h₀⟩ := exists_edge_of_natEquiv hi h
  have h₀' : (sHom X Y).δ 0 ε = homEquiv' X Y (g ≫ 𝟙 Y) := by rw [h₀, Category.comp_id]
  refine ⟨Edge.CompStruct.mk (CoherentNerve.triangle g (𝟙 Y) ε h₀')
    (CoherentNerve.δ_two_triangle g (𝟙 Y) ε h₀')
    (CoherentNerve.δ_zero_triangle g (𝟙 Y) ε h₀') ?_⟩
  refine (CoherentNerve.δ_one_triangle g (𝟙 Y) ε h₀').trans ?_
  rw [h₁, Equiv.symm_apply_apply]
  rfl

/-- The edge of an identity is degenerate. -/
theorem edgeOf_id (X : ProductOperators.{w, u}) : edgeOf (𝟙 X) = Edge.id (object X) :=
  Edge.ext ((congrArg ((CoherentNerve.ofNerve ProductOperators.{w, u}).app (op ⦋1⦌))
    (nerve.σ_zero_nerveEquiv_symm X).symm).trans
    (SSet.σ_naturality_apply (CoherentNerve.ofNerve ProductOperators.{w, u}) 0
      (nerveEquiv.symm X)))

/-- **An operator whose functor is that of universal operations is coCartesian.** -/
theorem isCoCartesianEdge_of_natEquiv {X Y : PresentableFamily.subcategory.{w, u}.Obj}
    {e : X ⟶ Y} (he : PresentableFamily.IsUniversalHom e)
    (f : (show ProductOperators.{w, u} from X) ⟶ (show ProductOperators.{w, u} from Y))
    (hi : indexFunctor.map f = CatFamily.index e.1)
    (h : AreNaturallyEquivalent (functorOf f) (CatFamily.productHom e.1)) :
    IsCoCartesianEdge proj.{w, u} (edgeOf f).edge := by
  let g := operatorHom (X := X) (Y := Y) e.1 (isMultilinear_val e)
  have hg : functorOf g = CatFamily.productHom e.1 := by
    refine piSSet_hom_ext fun j => ?_
    ext d x
    rfl
  obtain ⟨s⟩ := nonempty_compStruct_of_natEquiv (f := f) (g := g) hi (hg ▸ h)
  rw [← s.d₁]
  refine IsCoCartesianEdge.comp_triangle innerFibration_proj s.simplex ?_ ?_
  · rw [s.d₂]
    exact isCoCartesianEdge_operatorHom e he
  · rw [s.d₀, edgeOf_id, Edge.id_edge]
    have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
    exact isCoCartesianEdge_σ innerFibration_proj _

end ProductOperators

end InfinityCat
