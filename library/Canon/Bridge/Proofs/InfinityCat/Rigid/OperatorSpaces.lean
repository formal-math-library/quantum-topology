import Canon.Bridge.Proofs.HigherCat.Morita.PredicateSpace
import Canon.Bridge.Proofs.InfinityCat.Rigid.ProductOperators
import Canon.Lemmas.InfinityCat.CatTransfer.Uniqueness
import Canon.Lemmas.InfinityCat.Colimit
import Canon.Lemmas.InfinityCat.CoreHomotopy
import Canon.Lemmas.InfinityCat.KanInvertible
import Canon.Lemmas.InfinityCat.MapEdges
import Canon.Lemmas.InfinityCat.PrLTensor.MappingObjects
import Canon.Lemmas.InfinityCat.Proofs.CocontinuousTransfer
import Canon.Lemmas.InfinityCat.Proofs.GeneratedTransformations
import Canon.Lemmas.InfinityCat.StronglyInitialContraction

/-!
# The spaces of operators are products of spaces of multilinear maps

Over a map `α` of pointed finite sets the functor of products under multilinear operations is a
homotopy equivalence from the product of the spaces of multilinear maps onto the space of
operators.  A component of an operator is recovered by evaluating it at initial objects in the
variables that `α` does not send to its index: the contraction of a product onto these objects is
constant on the variables that matter.

See more: Lurie, *Higher algebra*, Proposition 2.4.1.5.

## Main definitions

* `InfinityCat.ProductOperators.operatorSpace`: the operators over `α`.
* `InfinityCat.ProductOperators.operatorMap`: the functor of products under operations.

## Main results

* `InfinityCat.ProductOperators.exists_homotopy_inverse_operatorMap`: the homotopy equivalence.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet

noncomputable section

namespace InfinityCat

/-- A presentable quasicategory is contractible onto an object. -/
theorem PresentableObj.exists_contraction (T : PresentableObj.{w, u}) :
    ∃ (x : T.carrier _⦋0⦌) (H : T.carrier ⊗ Δ[1] ⟶ T.carrier),
      ι₀ ≫ H = SSet.const x ∧ ι₁ ≫ H = 𝟙 _ := by
  have hK : ∀ n, Small.{w} (((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}).obj n) := fun n => by
    have : IsEmpty (((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}).obj n) := ⟨fun x => x.2.elim⟩
    infer_instance
  have : IsEmpty (((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) _⦋0⦌) := ⟨fun x => x.2.elim⟩
  obtain ⟨x, hx⟩ := hasColimitsOfShape_iff_exists_isStronglyInitial_of_isEmpty.1
    (T.isPresentable.hasColimitsOfShape hK)
  obtain ⟨H, h₀, h₁, -⟩ := hx.exists_contraction
  exact ⟨x, H, h₀, h₁⟩

namespace ProductOperators

variable (X Y : PresentableFamily.{w, u}) (α : Fin X.1 → Option (Fin Y.1))

/-- The product of the inputs with index `j`. -/
abbrev inputs (j : Fin Y.1) : SSet.{u} :=
  piSSet fun i : {i : Fin X.1 // α i = some j} => (X.2 i.1).carrier

/-- The product of the members. -/
abbrev product : SSet.{u} :=
  piSSet fun i : Fin X.1 => (X.2 i).carrier

/-- The operators over `α`. -/
def operatorSpace :
    (CatObj.mappingSpace (CatFamily.productObj (PresentableFamily.toCatFamily X))
      (CatFamily.productObj (PresentableFamily.toCatFamily Y)) : SSet.{u}).Subcomplex :=
  fullSubcomplex _ {F | IsOperator X Y α F}

instance kanComplex_operatorSpace : KanComplex (operatorSpace X Y α : SSet.{u}) :=
  have : KanComplex (CatObj.mappingSpace (CatFamily.productObj (PresentableFamily.toCatFamily X))
      (CatFamily.productObj (PresentableFamily.toCatFamily Y)) : SSet.{u}) :=
    kanComplex_core _
  kanComplex_fullSubcomplex_of_closed fun hF e => IsOperator.of_edge hF e

/-- The functor of products under multilinear operations over `α`, as an operator. -/
def operatorMap : PresentableFamily.overSpace X Y α ⟶ (operatorSpace X Y α : SSet.{u}) :=
  Subcomplex.lift (PresentableFamily.overSpaceIncl α ≫
      (PresentableFamily.subcategory.{w, u}.hom X Y).ι ≫ CatFamily.productMap _ _)
    (range_le_fullSubcomplex _ fun v =>
      ⟨((PresentableFamily.overSpaceIncl α).app _ v).1, rfl,
        (vertex_mem_fullSubcomplex_iff _).1 ((PresentableFamily.overSpaceIncl α).app _ v).2,
        ⟨Edge.id _⟩⟩)

/-- The object onto which a member is contracted. -/
def origin (T : PresentableObj.{w, u}) : T.carrier _⦋0⦌ :=
  T.exists_contraction.choose

/-- The contraction of a member. -/
def contraction (T : PresentableObj.{w, u}) : T.carrier ⊗ Δ[1] ⟶ T.carrier :=
  T.exists_contraction.choose_spec.choose

theorem ι₀_contraction (T : PresentableObj.{w, u}) :
    ι₀ ≫ contraction T = SSet.const (origin T) :=
  T.exists_contraction.choose_spec.choose_spec.1

theorem ι₁_contraction (T : PresentableObj.{w, u}) : ι₁ ≫ contraction T = 𝟙 _ :=
  T.exists_contraction.choose_spec.choose_spec.2

variable {X Y}

/-- The inputs with index `j`, completed by the origins. -/
def extend (j : Fin Y.1) : inputs X Y α j ⟶ product X :=
  piSSetLift fun i => if h : α i = some j then
    piSSetProj (X := fun q : {q : Fin X.1 // α q = some j} => (X.2 q.1).carrier) ⟨i, h⟩
    else SSet.const (origin (X.2 i))

/-- The projection to the inputs with index `j`. -/
def restrict (j : Fin Y.1) : product X ⟶ inputs X Y α j :=
  piSSetLift fun i : {i : Fin X.1 // α i = some j} =>
    piSSetProj (X := fun i : Fin X.1 => (X.2 i).carrier) i.1

/-- The contraction of the variables without the index `j`. -/
def slide (j : Fin Y.1) : product X ⊗ Δ[1] ⟶ product X :=
  piSSetLift fun i => if α i = some j then
    fst _ _ ≫ piSSetProj (X := fun i : Fin X.1 => (X.2 i).carrier) i
    else piSSetProj (X := fun i : Fin X.1 => (X.2 i).carrier) i ▷ Δ[1] ≫
      contraction (X.2 i)

theorem extend_restrict (j : Fin Y.1) : extend α j ≫ restrict α j = 𝟙 _ := by
  refine piSSet_hom_ext fun i => ?_
  rw [Category.assoc, restrict, piSSetLift_proj, extend, piSSetLift_proj, dif_pos i.2,
    Category.id_comp]

theorem slide_restrict (j : Fin Y.1) : slide α j ≫ restrict α j = fst _ _ ≫ restrict α j := by
  refine piSSet_hom_ext fun i => ?_
  rw [Category.assoc, restrict, piSSetLift_proj, slide, piSSetLift_proj, if_pos i.2,
    Category.assoc, piSSetLift_proj]

theorem ι₀_slide (j : Fin Y.1) : ι₀ ≫ slide α j = restrict α j ≫ extend α j := by
  refine piSSet_hom_ext fun i => ?_
  rw [Category.assoc, Category.assoc, slide, extend, piSSetLift_proj, piSSetLift_proj]
  by_cases h : α i = some j
  · rw [if_pos h, dif_pos h, ι₀_fst_assoc]
    rfl
  · rw [if_neg h, dif_neg h, ι₀_comp_assoc, ι₀_contraction, comp_const, comp_const]

theorem ι₁_slide (j : Fin Y.1) : ι₁ ≫ slide α j = 𝟙 _ := by
  refine piSSet_hom_ext fun i => ?_
  rw [Category.assoc, slide, piSSetLift_proj, Category.id_comp]
  by_cases h : α i = some j
  · rw [if_pos h, ι₁_fst_assoc]
  · rw [if_neg h, ι₁_comp_assoc, ι₁_contraction, Category.comp_id]

/-- The component with index `j` of functors between products. -/
def component (j : Fin Y.1) :
    sHom (product X) (product Y) ⟶ sHom (inputs X Y α j) (Y.2 j).carrier where
  app d := ↾fun t =>
    { app := fun c f => ↾fun x => CatFamily.evalSimplex t c f ((extend α j).app c x) j
      naturality := fun {c c'} g f => by
        refine ConcreteCategory.hom_ext _ _ fun x => ?_
        refine Eq.trans ?_ (congrFun (ConcreteCategory.congr_hom (Functor.HomObj.naturality t g f)
          ((extend α j).app c x)) j)
        exact congrArg (fun y => CatFamily.evalSimplex t c' (f ≫ g) y j)
          (NatTrans.naturality_apply (extend α j) g x) }
  naturality _ _ _ := rfl

/-- The homotopy of functors between products that slides the irrelevant variables. -/
def slideMap : sHom (product X) (product Y) ⊗ Δ[1] ⟶ sHom (product X) (product Y) where
  app d := ↾fun t =>
    { app := fun c f => ↾fun x j => CatFamily.evalSimplex t.1 c f
        ((slide α j).app c (x, (Δ[1] : SSet.{u}).map f t.2)) j
      naturality := fun {c c'} g f => by
        refine ConcreteCategory.hom_ext _ _ fun x => ?_
        refine funext fun j => ?_
        refine Eq.trans ?_ (congrFun (ConcreteCategory.congr_hom
          (Functor.HomObj.naturality t.1 g f)
          ((slide α j).app c (x, (Δ[1] : SSet.{u}).map f t.2))) j)
        refine congrArg (fun y => CatFamily.evalSimplex t.1 c' (f ≫ g) y j) ?_
        refine Eq.trans ?_ (NatTrans.naturality_apply (slide α j) g
          (show (product X ⊗ Δ[1] : SSet.{u}).obj c from (x, (Δ[1] : SSet.{u}).map f t.2)))
        exact congrArg (fun y => (slide α j).app c' (_, y))
          (Functor.map_comp_apply (Δ[1] : SSet.{u}) f g t.2) }
  naturality d d' θ := by
    ext t
    refine Functor.functorHom_ext fun c f => ConcreteCategory.hom_ext _ _ fun x => funext fun j => ?_
    change CatFamily.evalSimplex t.1 c (θ ≫ f) ((slide α j).app c
      (x, (Δ[1] : SSet.{u}).map f ((Δ[1] : SSet.{u}).map θ t.2))) j = _
    rw [← Functor.map_comp_apply]
    rfl

/-- A component of a tuple is its entry. -/
theorem component_tuple {d : SimplexCategoryᵒᵖ}
    (s : (piSSet fun j => sHom (inputs X Y α j) (Y.2 j).carrier).obj d) (j : Fin Y.1) :
    (component α j).app d ((CatFamily.tuple (PresentableFamily.toCatFamily X)
      (PresentableFamily.toCatFamily Y) α).app d s) = s j := by
  refine Functor.functorHom_ext fun c f => ConcreteCategory.hom_ext _ _ fun x => ?_
  exact congrArg (CatFamily.evalSimplex (s j) c f)
    (ConcreteCategory.congr_hom (congr_app (extend_restrict α j) c) x)

/-- The slide fixes tuples. -/
theorem slideMap_tuple {d : SimplexCategoryᵒᵖ}
    (s : (piSSet fun j => sHom (inputs X Y α j) (Y.2 j).carrier).obj d)
    (τ : (Δ[1] : SSet.{u}).obj d) :
    (slideMap α).app d ((CatFamily.tuple (PresentableFamily.toCatFamily X)
        (PresentableFamily.toCatFamily Y) α).app d s, τ) =
      (CatFamily.tuple (PresentableFamily.toCatFamily X)
        (PresentableFamily.toCatFamily Y) α).app d s := by
  refine Functor.functorHom_ext fun c f => ConcreteCategory.hom_ext _ _ fun x => funext fun j => ?_
  exact congrArg (CatFamily.evalSimplex (s j) c f)
    (congrArg (fun φ : product X ⊗ Δ[1] ⟶ inputs X Y α j =>
      φ.app c (x, (Δ[1] : SSet.{u}).map f τ)) (slide_restrict α j))

/-- At the start the slide is the tuple of the components. -/
theorem ι₀_slideMap : ι₀ ≫ slideMap (X := X) (Y := Y) α =
    piSSetLift (component α) ≫ CatFamily.tuple (PresentableFamily.toCatFamily X)
      (PresentableFamily.toCatFamily Y) α := by
  ext d t
  refine Functor.functorHom_ext fun c f => ConcreteCategory.hom_ext _ _ fun x => funext fun j => ?_
  exact congrArg (fun y => CatFamily.evalSimplex t c f y j)
    (ConcreteCategory.congr_hom (congr_app (ι₀_slide α j) c) x)

/-- At the end the slide is the identity. -/
theorem ι₁_slideMap : ι₁ ≫ slideMap (X := X) (Y := Y) α = 𝟙 _ := by
  ext d t
  refine Functor.functorHom_ext fun c f => ConcreteCategory.hom_ext _ _ fun x => funext fun j => ?_
  exact congrArg (fun y => CatFamily.evalSimplex t c f y j)
    (ConcreteCategory.congr_hom (congr_app (ι₁_slide α j) c) x)

variable {α}

/-- The operators in the simplicial set of functors. -/
abbrev underlyingMap : (operatorSpace X Y α : SSet.{u}) ⟶ sHom (product X) (product Y) :=
  (operatorSpace X Y α).ι ≫ (CatObj.mappingSpace (CatFamily.productObj
    (PresentableFamily.toCatFamily X)) (CatFamily.productObj
      (PresentableFamily.toCatFamily Y))).ι

/-- The components of an operator are multilinear. -/
theorem component_mem (j : Fin Y.1) (F : (operatorSpace X Y α : SSet.{u}) _⦋0⦌) :
    (underlyingMap ≫ component α j).app _ F ∈ multilinearMaps.{w}
      (fun i : {i : Fin X.1 // α i = some j} => (X.2 i.1).carrier) (Y.2 j).carrier := by
  obtain ⟨f, rfl, hf, ⟨e⟩⟩ := (vertex_mem_fullSubcomplex_iff _).1 F.2
  intro i x
  let P : CatObj.{u} := (⟨inputs X Y (CatFamily.index f) j, inferInstance⟩ : SSet.QCat.{u})
  let Q : CatObj.{u} := (⟨(Y.2 j).carrier, inferInstance⟩ : SSet.QCat.{u})
  let e' := e.map (coreMap (component (CatFamily.index f) j))
  have h := CatTransfer.areNaturallyEquivalent_of_edge (X := P) (Y := Q)
    (f := CatFamily.operation f j)
    (g := (homEquiv' P.carrier Q.carrier).symm
      ((underlyingMap ≫ component (CatFamily.index f) j).app _ F))
    e'.edge
    (e'.src_eq.trans (Subtype.ext ((component_tuple (CatFamily.index f)
      (fun k => (f.2 k).1) j).trans ((homEquiv' _ _).apply_symm_apply _).symm)))
    (e'.tgt_eq.trans (Subtype.ext ((homEquiv' _ _).apply_symm_apply _).symm))
  exact preservesSmallColimits_of_areNaturallyEquivalent
    (fun K hK => (Y.2 j).isPresentable.hasColimitsOfShape hK) (hf j i x) (h.comp_left _)

/-- **The functor of products is a homotopy equivalence onto the operators.** -/
theorem exists_homotopy_inverse_operatorMap (α : Fin X.1 → Option (Fin Y.1)) :
    ∃ (ψ : (operatorSpace X Y α : SSet.{u}) ⟶ PresentableFamily.overSpace X Y α)
      (K : (operatorSpace X Y α : SSet.{u}) ⊗ Δ[1] ⟶ (operatorSpace X Y α : SSet.{u})),
      operatorMap X Y α ≫ ψ = 𝟙 _ ∧ ι₀ ≫ K = 𝟙 _ ∧
        ι₁ ≫ K = ψ ≫ operatorMap X Y α := by
  let S : SSet.{u} := operatorSpace X Y α
  have hS : Subcomplex.range (𝟙 S) ≤ core S := by
    rintro d _ ⟨s, rfl⟩ e
    exact isInvertibleEdge_of_kanComplex _
  let toCore : S ⟶ (core S : SSet.{u}) := Subcomplex.lift (𝟙 S) hS
  let g : ∀ j, S ⟶ (PresentableFamily.operations X Y α j : SSet.{u}) := fun j =>
    Subcomplex.lift (underlyingMap ≫ component α j)
      (range_le_fullSubcomplex _ (component_mem j))
  let ψ : S ⟶ PresentableFamily.overSpace X Y α :=
    piSSetLift fun j => toCore ≫ coreMap (g j)
  have hψφ : ψ ≫ operatorMap X Y α ≫ underlyingMap = ι₀ ≫ underlyingMap ▷ Δ[1] ≫ slideMap α := by
    rw [ι₀_comp_assoc, ι₀_slideMap]
    ext d t
    rfl
  have hφψ : operatorMap X Y α ≫ ψ = 𝟙 _ := by
    ext d s
    refine funext fun j => Subtype.ext (Subtype.ext ?_)
    exact component_tuple α (fun k => (s k).1.1) j
  let L : S ⊗ Δ[1] ⟶ sHom (product X) (product Y) := underlyingMap ▷ Δ[1] ≫ slideMap α
  have hL₁ : ι₁ ≫ L = underlyingMap := by
    change ι₁ ≫ underlyingMap ▷ Δ[1] ≫ slideMap α = _
    rw [ι₁_comp_assoc, ι₁_slideMap, Category.comp_id]
  have hinv : IsInvertibleTransformation L := by
    intro F
    obtain ⟨f, hfα, -, ⟨e⟩⟩ := (vertex_mem_fullSubcomplex_iff _).1 F.2
    subst hfα
    let M := CatObj.mappingSpace (CatFamily.productObj (PresentableFamily.toCatFamily X))
      (CatFamily.productObj (PresentableFamily.toCatFamily Y))
    have : KanComplex (M : SSet.{u}) := kanComplex_core _
    let h : (M : SSet.{u}) ⊗ Δ[1] ⟶ sHom (product X) (product Y) :=
      M.ι ▷ Δ[1] ≫ slideMap (CatFamily.index f)
    have hP : IsInvertibleEdge (MapEdge.component h rfl rfl
        ((CatFamily.productMap _ _).app (op ⦋0⦌) f)) := by
      refine isInvertibleEdge_of_edge_eq (f := Edge.id
        ((CatFamily.tuple (PresentableFamily.toCatFamily X) (PresentableFamily.toCatFamily Y)
          (CatFamily.index f)).app _ fun k => (f.2 k).1)) ?_ (isInvertibleEdge_id _)
      have hσ : SimplexCategory.σ (0 : Fin 1) = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 :=
        SimplexCategory.isTerminalZero.hom_ext _ _
      refine Eq.trans ?_ (slideMap_tuple (CatFamily.index f)
        (fun k => (sHom _ _).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (f.2 k).1)
        (stdSimplex.objEquiv.symm (𝟙 _))).symm
      rw [← hσ]
      rfl
    have := isInvertibleEdge_component_of_edge h e (isInvertibleEdge_of_kanComplex e) hP
    refine isInvertibleEdge_of_edge_eq ?_ this
    change SSet.yonedaEquiv _ = SSet.yonedaEquiv _
    rfl
  have hnat : AreNaturallyEquivalent underlyingMap (ψ ≫ operatorMap X Y α ≫ underlyingMap) :=
    AreNaturallyEquivalent.symm (X := sHom (product X) (product Y))
      ⟨L, hψφ.symm, hL₁, hinv⟩
  obtain ⟨H, hH₀, hH₁⟩ := hnat.exists_homotopy_coreMap
  let K' : S ⊗ Δ[1] ⟶ (CatObj.mappingSpace (CatFamily.productObj
      (PresentableFamily.toCatFamily X)) (CatFamily.productObj
        (PresentableFamily.toCatFamily Y)) : SSet.{u}) := toCore ▷ Δ[1] ≫ H
  have hK₀ : ι₀ ≫ K' = (operatorSpace X Y α).ι := by
    change ι₀ ≫ toCore ▷ Δ[1] ≫ H = _
    rw [ι₀_comp_assoc, hH₀]
    rfl
  have hK₁ : ι₁ ≫ K' = ψ ≫ operatorMap X Y α ≫ (operatorSpace X Y α).ι := by
    change ι₁ ≫ toCore ▷ Δ[1] ≫ H = _
    rw [ι₁_comp_assoc, hH₁]
    rfl
  have hrange : Subcomplex.range K' ≤ operatorSpace X Y α := by
    refine range_le_fullSubcomplex K' fun v => ?_
    obtain ⟨F, t⟩ := v
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases i
    · exact (congrArg (fun φ => φ.app _ F) hK₀).symm ▸
        (vertex_mem_fullSubcomplex_iff _).1 F.2
    · exact (congrArg (fun φ => φ.app _ F) hK₁).symm ▸
        (vertex_mem_fullSubcomplex_iff _).1 ((ψ ≫ operatorMap X Y α).app _ F).2
  refine ⟨ψ, Subcomplex.lift K' hrange, hφψ, ?_, ?_⟩
  · rw [← cancel_mono (operatorSpace X Y α).ι, Category.assoc, Subcomplex.lift_ι,
      Category.id_comp]
    exact hK₀
  · rw [← cancel_mono (operatorSpace X Y α).ι, Category.assoc, Category.assoc, Subcomplex.lift_ι]
    exact hK₁

end ProductOperators

end InfinityCat
