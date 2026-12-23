import Canon.Bridge.Proofs.InfinityCat.Rigid.OperatorCoCartesian
import Canon.Lemmas.InfinityCat.CoherentPathLift

/-!
# Diagrams of operators come from the operad of presentable infinity-categories

The functor of products takes the families of presentable infinity-categories to the operators
between their products, and on every mapping object it has a retraction that is a homotopy
inverse.  So a diagram in the nerve of operators is, up to natural equivalence, the image of one in
the operad of presentable infinity-categories over the same pointed finite sets, with
coCartesian edges where the given diagram has them.

See more: Lurie, *Higher algebra*, Proposition 2.4.1.5.

## Main definitions and results

* `InfinityCat.ProductOperators.ofFamilies`: the simplicial functor of products.
* `InfinityCat.PrLTensor.exists_lift_productOperators`: the lift.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet

noncomputable section

namespace InfinityCat

namespace ProductOperators

/-- The functor of products under a simplex of morphisms of families, with their map of pointed
finite sets. -/
def productPair (X Y : PresentableFamily.{w, u}) :
    sHom (PresentableFamily.toCatFamily X) (PresentableFamily.toCatFamily Y) ⟶
      sHom (base X) (base Y) :=
  lift (CatFamily.productMap (PresentableFamily.toCatFamily X) (PresentableFamily.toCatFamily Y))
    { app := fun _ => ↾fun s => (⟨s.1⟩ : ULift.{u} (FinPtd.of.{u + 1} X.1 ⟶ FinPtd.of Y.1))
      naturality := fun _ _ _ => rfl }

/-- The functor of products under multilinear morphisms is an operator. -/
theorem productPair_mem (X Y : PresentableFamily.{w, u})
    (v : ((PresentableFamily.subcategory.{w, u}.hom X Y : SSet.{u})) _⦋0⦌) :
    ((PresentableFamily.subcategory.{w, u}.hom X Y).ι ≫ productPair X Y).app _ v ∈
      operators X Y := by
  show IsOperator X Y v.1.1 ((CatFamily.productMap _ _).app (op ⦋0⦌) v.1)
  exact ⟨v.1, rfl, (vertex_mem_fullSubcomplex_iff _).1 v.2, ⟨Edge.id _⟩⟩

/-- The functor of products on a mapping object. -/
def productOperator (X Y : PresentableFamily.{w, u}) :
    (PresentableFamily.subcategory.{w, u}.hom X Y : SSet.{u}) ⟶
      (fullSubcomplex (sHom (base X) (base Y)) (operators X Y) : SSet.{u}) :=
  Subcomplex.lift ((PresentableFamily.subcategory.{w, u}.hom X Y).ι ≫ productPair X Y)
    (range_le_fullSubcomplex _ (productPair_mem X Y))

/-- The simplicial functor of products on the families of presentable infinity-categories. -/
def ofFamilies :
    EnrichedFunctor SSet.{u} PresentableFamily.subcategory.{w, u}.Obj ProductOperators.{w, u} where
  obj X := X
  map := productOperator
  map_id X := by
    ext d ⟨⟩
    refine Subtype.ext (Prod.ext ?_ rfl)
    exact congrArg (fun φ => φ.app d PUnit.unit)
      (CatFamily.product.{u}.map_id (PresentableFamily.toCatFamily X))
  map_comp X Y Z := by
    ext d ⟨s, t⟩
    refine Subtype.ext (Prod.ext ?_ rfl)
    exact congrArg (fun φ => φ.app d (s.1, t.1))
      (CatFamily.product.{u}.map_comp (PresentableFamily.toCatFamily X)
        (PresentableFamily.toCatFamily Y) (PresentableFamily.toCatFamily Z))

variable {X Y : PresentableFamily.{w, u}}

/-- A map out of the operators between two families, given over every map of indices. -/
def piecewise {Z : SSet.{u}} (W : SSet.{u})
    (β : ∀ α, (operatorSpace X Y α : SSet.{u}) ⊗ W ⟶ Z) :
    (fullSubcomplex (sHom (base X) (base Y)) (operators X Y) : SSet.{u}) ⊗ W ⟶ Z where
  app d := ↾fun p => ConcreteCategory.hom ((β p.1.1.2.down).app d)
    (show ((operatorSpace X Y p.1.1.2.down : SSet.{u}) ⊗ W).obj d from (⟨p.1.1.1, p.1.2⟩, p.2))
  naturality d d' θ := by
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    exact NatTrans.naturality_apply (β p.1.1.2.down) θ
      (show ((operatorSpace X Y p.1.1.2.down : SSet.{u}) ⊗ W).obj d from
        (⟨p.1.1.1, p.1.2⟩, p.2))

/-- **The functor of products has on every mapping object a retraction that is a homotopy
inverse.** -/
theorem exists_retraction_ofFamilies (X Y : PresentableFamily.subcategory.{w, u}.Obj) :
    ∃ (ψ : sHom (ofFamilies.obj X) (ofFamilies.obj Y) ⟶ sHom X Y)
      (K : sHom (ofFamilies.obj X) (ofFamilies.obj Y) ⊗ Δ[1] ⟶
        sHom (ofFamilies.obj X) (ofFamilies.obj Y)),
      ofFamilies.map X Y ≫ ψ = 𝟙 _ ∧ ι₀ ≫ K = 𝟙 _ ∧ ι₁ ≫ K = ψ ≫ ofFamilies.map X Y := by
  choose ψ K hψ hK₀ hK₁ using fun α => exists_homotopy_inverse_operatorMap (X := X) (Y := Y) α
  refine ⟨lift (𝟙 _) (toUnit _) ≫
      piecewise (𝟙_ SSet.{u}) fun α =>
        fst _ _ ≫ ψ α ≫ PresentableFamily.overSpaceIncl α,
    piecewise _ fun α => K α ≫ spaceIncl α, ?_, ?_, ?_⟩
  · ext d s
    obtain ⟨s₀, hs₀⟩ := PresentableFamily.exists_overSpaceIncl_app_eq (α := s.1.1) s rfl
    change (PresentableFamily.overSpaceIncl s.1.1).app d
      ((ψ s.1.1).app d ⟨(CatFamily.productMap _ _).app d s.1, _⟩) = s
    refine Eq.trans ?_ hs₀
    refine congrArg ((PresentableFamily.overSpaceIncl s.1.1).app d) ?_
    refine Eq.trans (congrArg ((ψ s.1.1).app d) (Subtype.ext ?_))
      (congrArg (fun φ => φ.app d s₀) (hψ s.1.1))
    exact congrArg ((CatFamily.productMap _ _).app d) (congrArg Subtype.val hs₀.symm)
  · ext d x
    exact (congrArg ((spaceIncl x.1.2.down).app d)
      (congrArg (fun φ => φ.app d ⟨x.1.1, x.2⟩) (hK₀ x.1.2.down))).trans rfl
  · ext d x
    exact congrArg ((spaceIncl x.1.2.down).app d)
      (congrArg (fun φ => φ.app d ⟨x.1.1, x.2⟩) (hK₁ x.1.2.down))

end ProductOperators

namespace PrLTensor

open ProductOperators CoherentNerve

/-- The map of coherent nerves of the functor of products. -/
def toOperators : PrLTensor.{w, u} ⟶ SimplicialNerve ProductOperators.{w, u} :=
  mapOfEnriched ofFamilies

/-- The functor of products keeps the diagram of products. -/
theorem toOperators_forget :
    toOperators.{w, u} ≫ forget = inclusion ≫ CatInftyTimes.product :=
  rfl

/-- The functor of products keeps the maps of pointed finite sets. -/
theorem toOperators_proj : toOperators.{w, u} ≫ ProductOperators.proj = proj := by
  ext d S
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j f => heq_of_eq ?_
  change ProductOperators.indexFunctor.map
      ((CoherentNerve.underlying (EnrichedFunctor.comp SSet S ofFamilies)).map _) =
    CatFamily.indexFunctor.map ((CoherentNerve.underlying
      (EnrichedFunctor.comp SSet S PresentableFamily.subcategory.{w, u}.inclusion)).map _)
  let S' : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1))))
      PresentableFamily.subcategory.{w, u}.Obj := S
  refine (congrArg ProductOperators.indexFunctor.map (underlying_comp_map S' ofFamilies _)).trans
    (Eq.trans ?_ (congrArg CatFamily.indexFunctor.map
      (underlying_comp_map S' PresentableFamily.subcategory.{w, u}.inclusion _)).symm)
  rfl

/-- The ends of a path of operators lie over the same maps of pointed finite sets as its
start. -/
theorem mapOfEnriched_target_proj :
    mapOfEnriched (Paths.target ofFamilies.{w, u}) ≫ ProductOperators.proj =
      mapOfEnriched (Paths.source ofFamilies.{w, u}) ≫ proj := by
  ext d S
  exact (Paths.toNerveApp_target_eq isConstantOnEdges_indexFunctor d.unop.len S).trans
    (congrArg (fun φ => φ.app d ((mapOfEnriched (Paths.source ofFamilies)).app d S))
      toOperators_proj)

/-- **Diagrams of operators lift to the operad**, with the same families. -/
theorem exists_lift_productOperators {L : SSet.{u + 1}}
    (s : L ⟶ SimplicialNerve ProductOperators.{w, u}) :
    ∃ t : L ⟶ PrLTensor.{w, u}, t ≫ proj = s ≫ ProductOperators.proj ∧
      (∀ e, IsCoCartesianEdge ProductOperators.proj.{w, u} (s.app (op ⦋1⦌) e) →
        IsCoCartesianEdge proj.{w, u} (t.app (op ⦋1⦌) e)) ∧
      AreNaturallyEquivalent (t ≫ inclusion ≫ CatInftyTimes.product)
        (s ≫ ProductOperators.forget) ∧
      ∀ k, (show PresentableFamily.subcategory.{w, u}.Obj from
          EnrichedFunctor.obj (t.app (op ⦋0⦌) k) ⟨⟨0⟩⟩) =
        (show ProductOperators.{w, u} from EnrichedFunctor.obj (s.app (op ⦋0⦌) k) ⟨⟨0⟩⟩) := by
  have : ∀ X Y : PresentableFamily.subcategory.{w, u}.Obj, KanComplex (sHom X Y) :=
    fun X Y => inferInstance
  obtain ⟨z, hz, he⟩ := exists_lift_of_retractions ofFamilies.{w, u}
    (fun X => ⟨X, rfl⟩) exists_retraction_ofFamilies s
  let π : SimplicialNerve (Paths ofFamilies.{w, u}) ⟶ NFin.{u + 1} :=
    mapOfEnriched (Paths.target ofFamilies) ≫ ProductOperators.proj
  have hπ : π = mapOfEnriched (Paths.source ofFamilies) ≫ proj := mapOfEnriched_target_proj
  refine ⟨z ≫ mapOfEnriched (Paths.source ofFamilies), ?_, fun e hs => ?_, ?_, fun k => ?_⟩
  · refine (Category.assoc _ _ _).trans ((congrArg (z ≫ ·) hπ.symm).trans ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ ProductOperators.proj) hz)
  · have h₁ : IsCoCartesianEdge π (z.app _ e) :=
      (isCoCartesianEdge_comp_iff_of_rlp (rlp_monomorphisms_mapOfEnriched
        (Paths.target ofFamilies) (fun X => ⟨⟨X⟩, rfl⟩)
        fun X Y => Paths.rlp_monomorphisms_target X Y (exists_retraction_ofFamilies X.obj Y.obj))
        ProductOperators.proj _).2
        ((congrArg (fun φ => IsCoCartesianEdge ProductOperators.proj.{w, u} (φ.app _ e)) hz).mpr hs)
    rw [hπ] at h₁
    exact (isCoCartesianEdge_comp_iff_of_rlp (rlp_monomorphisms_mapOfEnriched
      (Paths.source ofFamilies) (fun X => ⟨⟨X⟩, rfl⟩) Paths.rlp_monomorphisms_source)
      proj _).1 h₁
  · exact he.comp_right ProductOperators.forget
  · exact congrArg
      (fun φ : L ⟶ SimplicialNerve ProductOperators.{w, u} =>
        (show ProductOperators.{w, u} from EnrichedFunctor.obj (φ.app (op ⦋0⦌) k) ⟨⟨0⟩⟩)) hz

end PrLTensor

end InfinityCat
