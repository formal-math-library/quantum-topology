import Canon.InfinityCat.PrLTensor
import Canon.Lemmas.HigherCat.KanFibration
import Canon.Lemmas.InfinityCat.CatInftyTimes.Product
import Canon.Lemmas.InfinityCat.CoherentIndexed
import Canon.Lemmas.InfinityCat.CoherentQuasicategory
import Canon.Lemmas.InfinityCat.NerveInnerFibration
import Canon.Lemmas.SSet.CodiscreteHomotopy
import Canon.Lemmas.SSet.KanHomotopy
import Canon.Bridge.Proofs.HigherCat.Morita.PredicateSpace

/-!
# Operators between products of presentable quasicategories

A finite family of presentable quasicategories has a product in the simplicial category of
quasicategories.  The operators over a map `α` of pointed finite sets are the functors between
two such products that are equivalent to the functor of products under a morphism of families
over `α` whose operations preserve small colimits in each variable.  They form a simplicial
category, whose coherent nerve maps to the infinity-category of infinity-categories and to the
nerve of pointed finite sets.  A diagram of products and operators is thus one of the first.

See more: Lurie, *Higher algebra*, Proposition 2.4.1.5 and Notation 4.8.1.2.

## Main definitions

* `InfinityCat.ProductOperators`: the simplicial category of families and operators.
* `InfinityCat.ProductOperators.forget`, `InfinityCat.ProductOperators.proj`: the two maps.

## Main results

* `InfinityCat.ProductOperators.innerFibration_proj`: the inner fibration.
-/

universe w v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet

noncomputable section

namespace InfinityCat

/-- A full simplicial subset of a Kan complex on a set of vertices closed under edges is a Kan
complex. -/
theorem kanComplex_fullSubcomplex_of_closed {K : SSet.{v}} [KanComplex K] {P : Set (K _⦋0⦌)}
    (hP : ∀ {x y : K _⦋0⦌}, x ∈ P → Edge x y → y ∈ P) :
    KanComplex (fullSubcomplex K P : SSet.{v}) := by
  refine KanComplex.iff.2 fun n i f hf => ?_
  have hf' : horn.IsCompatible fun j hj => f j hj ≫ (fullSubcomplex K P).ι := by
    rcases n with - | n
    · trivial
    · intro j k hj hk hjk
      rw [← Category.assoc, ← Category.assoc, hf j k hj hk hjk]
  obtain ⟨φ, hφ⟩ := KanComplex.iff.1 inferInstance _ hf'
  have hrange : Subcomplex.range φ ≤ fullSubcomplex K P := by
    refine range_le_fullSubcomplex φ fun y => ?_
    obtain ⟨l, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
    obtain ⟨j, hji⟩ := exists_ne i
    have key : ∀ v : (Δ[n] : SSet.{v}) _⦋0⦌,
        φ.app _ ((stdSimplex.δ j).app _ v) ∈ P := fun v => by
      rw [← NatTrans.comp_app_apply, hφ j hji]
      exact (vertex_mem_fullSubcomplex_iff _).1 ((f j hji).app _ v).2
    by_cases hlj : l = j
    · subst hlj
      let e : Edge ((stdSimplex.obj₀Equiv.{v} (n := n + 1)).symm (min l i))
          (stdSimplex.obj₀Equiv.symm (max l i)) :=
        Edge.mk (stdSimplex.edge.{v} (n + 1) (min l i) (max l i) min_le_max)
          (stdSimplex.obj₀Equiv.injective rfl) (stdSimplex.obj₀Equiv.injective rfl)
      have hi : φ.app _ (stdSimplex.obj₀Equiv.symm i) ∈ P := by
        obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq (x := i) (y := l) hji.symm
        have h := key (stdSimplex.obj₀Equiv.symm m)
        rwa [show (stdSimplex.δ l).app _ (stdSimplex.obj₀Equiv.symm m) =
          (stdSimplex.obj₀Equiv.{v} (n := n + 1)).symm i from
            stdSimplex.obj₀Equiv.injective (by rw [Equiv.apply_symm_apply]; exact hm)] at h
      rcases le_total l i with h | h
      · obtain ⟨e'⟩ := KanHomotopy.exists_edge_symm
          ((e.map φ).ofEq (congrArg (fun q => φ.app _ (stdSimplex.obj₀Equiv.symm q))
            (min_eq_left h)) (congrArg (fun q => φ.app _ (stdSimplex.obj₀Equiv.symm q))
              (max_eq_right h)))
        exact hP hi e'
      · exact hP hi ((e.map φ).ofEq (congrArg (fun q => φ.app _ (stdSimplex.obj₀Equiv.symm q))
          (min_eq_right h)) (congrArg (fun q => φ.app _ (stdSimplex.obj₀Equiv.symm q))
            (max_eq_left h)))
    · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq (x := l) (y := j) hlj
      have h := key (stdSimplex.obj₀Equiv.symm m)
      rwa [show (stdSimplex.δ j).app _ (stdSimplex.obj₀Equiv.symm m) =
        (stdSimplex.obj₀Equiv.{v} (n := n + 1)).symm (j.succAbove m) from
          stdSimplex.obj₀Equiv.injective (by rw [Equiv.apply_symm_apply]; rfl)] at h
  refine ⟨Subcomplex.lift φ hrange, fun j hj => ?_⟩
  rw [← cancel_mono (fullSubcomplex K P).ι, Category.assoc, Subcomplex.lift_ι]
  exact hφ j hj

namespace ProductOperators

/-- The pair of the product of a family and its set of indices. -/
def base (X : PresentableFamily.{w, u}) : CoherentNerve.Indexed CatObj.{u} FinPtd.{u + 1} :=
  ⟨CatFamily.productObj (PresentableFamily.toCatFamily X), FinPtd.of X.1⟩

/-- A functor between products is an operator over `α` when it is joined by an edge to the
functor of products under a multilinear morphism of families over `α`. -/
def IsOperator (X Y : PresentableFamily.{w, u}) (α : Fin X.1 → Option (Fin Y.1))
    (F : (CatObj.mappingSpace (CatFamily.productObj (PresentableFamily.toCatFamily X))
      (CatFamily.productObj (PresentableFamily.toCatFamily Y)) : SSet.{u}) _⦋0⦌) : Prop :=
  ∃ f : PresentableFamily.toCatFamily X ⟶ PresentableFamily.toCatFamily Y,
    CatFamily.index f = α ∧ PresentableFamily.IsMultilinear.{w} f ∧
      Nonempty (Edge ((CatFamily.productMap _ _).app (op ⦋0⦌) f) F)

/-- The operators, as vertices of the mapping objects of pairs. -/
def operators (X Y : PresentableFamily.{w, u}) : Set ((sHom (base X) (base Y)) _⦋0⦌) :=
  {v | IsOperator X Y v.2.down v.1}

theorem isOperator_id (X : PresentableFamily.{w, u}) :
    homEquiv' (base X) (base X) (𝟙 (base X)) ∈ operators X X := by
  refine ⟨𝟙 _, rfl, PresentableFamily.isMultilinear_id _, ⟨(Edge.id _).ofEq rfl ?_⟩⟩
  refine (congrArg (fun φ : 𝟙_ SSet.{u} ⟶ _ => φ.app (op ⦋0⦌) PUnit.unit)
    (CatFamily.product.{u}.map_id (PresentableFamily.toCatFamily X))).trans ?_
  rfl

theorem IsOperator.comp {X Y Z : PresentableFamily.{w, u}} {α : Fin X.1 → Option (Fin Y.1)}
    {β : Fin Y.1 → Option (Fin Z.1)} {F G} (hF : IsOperator X Y α F) (hG : IsOperator Y Z β G) :
    IsOperator X Z (CatFamily.compIndex α β)
      ((CatObj.mappingComp _ _ _).app (op ⦋0⦌) (F, G)) := by
  obtain ⟨f, rfl, hf, ⟨e⟩⟩ := hF
  obtain ⟨g, rfl, hg, ⟨e'⟩⟩ := hG
  refine ⟨f ≫ g, rfl, PresentableFamily.isMultilinear_comp hf hg, ⟨?_⟩⟩
  let c := CatObj.mappingComp (CatFamily.productObj (PresentableFamily.toCatFamily X))
    (CatFamily.productObj (PresentableFamily.toCatFamily Y))
    (CatFamily.productObj (PresentableFamily.toCatFamily Z))
  refine Edge.mk (c.app (op ⦋1⦌) (e.edge, e'.edge)) ?_ ?_
  · refine (SSet.δ_naturality_apply c (1 : Fin 2) (e.edge, e'.edge)).symm.trans ?_
    refine (congrArg (c.app (op ⦋0⦌)) (Prod.ext (y := ((CatFamily.productMap _ _).app (op ⦋0⦌) f,
      (CatFamily.productMap _ _).app (op ⦋0⦌) g)) e.src_eq e'.src_eq)).trans ?_
    exact Subtype.ext (Functor.functorHom_ext fun _ _ => rfl)
  · exact (SSet.δ_naturality_apply c (0 : Fin 2) (e.edge, e'.edge)).symm.trans
      (congrArg (c.app (op ⦋0⦌)) (Prod.ext (y := (F, G)) e.tgt_eq e'.tgt_eq))

/-- The simplicial subcategory of families and operators. -/
def subcategory :
    SimplicialSubcategory (CoherentNerve.Indexed CatObj.{u} FinPtd.{u + 1})
      PresentableFamily.{w, u} where
  obj := base
  hom X Y := fullSubcomplex (sHom (base X) (base Y)) (operators X Y)
  id_mem X := (vertex_mem_fullSubcomplex_iff _).2 (isOperator_id X)
  comp_mem {X Y Z d a b} ha hb v := by
    change _ ∈ operators X Z
    rw [← NatTrans.naturality_apply (sHomComp (base X) (base Y) (base Z)) v.op
      (show (sHom (base X) (base Y) ⊗ sHom (base Y) (base Z) : SSet.{u}).obj d from (a, b))]
    exact (ha v).comp (hb v)

end ProductOperators

/-- The simplicial category of operators between products of presentable quasicategories. -/
abbrev ProductOperators : Type (u + 1) :=
  ProductOperators.subcategory.{w, u}.Obj

namespace ProductOperators

/-- An operator stays one along an edge. -/
theorem IsOperator.of_edge {X Y : PresentableFamily.{w, u}} {α : Fin X.1 → Option (Fin Y.1)}
    {F G} (hF : IsOperator X Y α F) (e : Edge F G) : IsOperator X Y α G := by
  obtain ⟨f, hα, hf, ⟨e₀⟩⟩ := hF
  have : KanComplex (CatObj.mappingSpace (CatFamily.productObj (PresentableFamily.toCatFamily X))
      (CatFamily.productObj (PresentableFamily.toCatFamily Y)) : SSet.{u}) :=
    kanComplex_core _
  exact ⟨f, hα, hf, KanHomotopy.exists_edge_trans e₀ e⟩

/-- The mapping objects are Kan complexes. -/
instance kanComplex_sHom (X Y : ProductOperators.{w, u}) : KanComplex (sHom X Y) := by
  have : KanComplex (CatObj.mappingSpace (CatFamily.productObj (PresentableFamily.toCatFamily X))
      (CatFamily.productObj (PresentableFamily.toCatFamily Y)) : SSet.{u}) :=
    kanComplex_core _
  have := kanComplex_const.{u} (ULift.{u} ((base X).snd ⟶ (base Y).snd))
  have : KanComplex (sHom (base X) (base Y)) := @HigherCat.kanComplex_tensor
    (CatObj.mappingSpace (base X).fst (base Y).fst : SSet.{u})
    (CoherentNerve.Indexed.homSet.{u} (base X).snd (base Y).snd) ‹_› ‹_›
  refine @kanComplex_fullSubcomplex_of_closed _ this _ fun {v v'} hv e => ?_
  have h₁ : ((sHom (base X) (base Y)).δ 1 e.edge).2 = ((sHom (base X) (base Y)).δ 0 e.edge).2 :=
    rfl
  rw [e.src_eq, e.tgt_eq] at h₁
  change IsOperator X Y v'.2.down v'.1
  rw [← h₁]
  exact hv.of_edge (e.map (fst _ _))

/-- The simplicial functor to quasicategories that takes a family to its product. -/
def forgetFunctor : EnrichedFunctor SSet.{u} ProductOperators.{w, u} CatObj.{u} :=
  EnrichedFunctor.comp SSet subcategory.{w, u}.inclusion
    (CoherentNerve.Indexed.fstFunctor CatObj.{u} FinPtd.{u + 1})

/-- The map to the infinity-category of infinity-categories. -/
def forget : SimplicialNerve ProductOperators.{w, u} ⟶ CatInfty.{u} :=
  CoherentNerve.mapOfEnriched forgetFunctor

/-- The functor to pointed finite sets. -/
def indexFunctor : ProductOperators.{w, u} ⥤ FinPtd.{u + 1} where
  obj X := (base X).snd
  map f := f.1.2

/-- The map of pointed finite sets is constant on edges of mapping objects. -/
theorem isConstantOnEdges_indexFunctor :
    CoherentNerve.IsConstantOnEdges indexFunctor.{w, u} :=
  fun X Y e =>
    CoherentNerve.Indexed.isConstantOnEdges_sndFunctor (X := base X) (Y := base Y) e.1

/-- The map to the nerve of pointed finite sets. -/
def proj : SimplicialNerve ProductOperators.{w, u} ⟶ NFin.{u + 1} where
  app d := ↾fun S => CoherentNerve.toNerveApp isConstantOnEdges_indexFunctor d.unop.len S
  naturality d d' g := by
    ext S
    exact CoherentNerve.toNerveApp_naturality isConstantOnEdges_indexFunctor g.unop S

/-- The nerve of operators is inner fibred over pointed finite sets. -/
theorem innerFibration_proj : InnerFibration proj.{w, u} :=
  innerFibration_of_quasicategory_nerve (D := FinPtd.{u + 1}) _

end ProductOperators

end InfinityCat
