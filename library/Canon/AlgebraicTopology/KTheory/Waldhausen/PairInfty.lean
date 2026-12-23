import Canon.AlgebraicTopology.KTheory.Waldhausen.Pair
import Canon.AlgebraicTopology.SimplicialSet.TwistedArrow
import Canon.InfinityCat.CatInfty
import Canon.InfinityCat.SimplicialSubcategory
import Canon.Lemmas.InfinityCat.CoherentNerveMap
import Canon.Lemmas.InfinityCat.InvertibleEdge
import Canon.Lemmas.InfinityCat.MappingSpaces.Opposite
import Canon.Lemmas.InfinityCat.Monadicity.OppositeAdjunction
import Canon.Lemmas.InfinityCat.SectionConservative

/-!
# The infinity-category of pairs

Pairs of infinity-categories with the families of functors of pairs whose edges are invertible form
a simplicial category, and the infinity-category of pairs is its coherent nerve.  Passing to
opposite pairs reverses the direction of such families.  So a diagram of pairs and its opposite are
compared through families over `⦋n⦌ᵒᵖ ⋆ ⦋n⦌`, which have a part in each direction.

## Main definitions

* `ComplementaryLemmas.PairInfty`: the infinity-category of pairs, with `ComplementaryLemmas.PairInfty.obj` and
  `ComplementaryLemmas.PairInfty.forget`.
* `ComplementaryLemmas.pairOp`: the opposite of a pair.
* `ComplementaryLemmas.IsOppositeDiagram`: a diagram of pairs is the opposite of another one.
-/

universe w v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet InfinityCat

noncomputable section

namespace ComplementaryLemmas

/-- The simplicial category `Pair∞^Δ` of pairs: an `n`-simplex of maps from `P` to `Q` is a family
of functors `P ⟶ Q` over `Δⁿ` whose edges are invertible and whose members are functors of pairs.
See more: Barwick, On the algebraic K-theory of higher categories, Notation 1.14. -/
def pairCategory : SimplicialSubcategory CatObj.{u} Pair.{u} where
  obj P := (⟨P.carrier, P.quasicategory⟩ : SSet.QCat.{u})
  hom P Q := (P.funPair Q).preimage (core (sHom P.carrier Q.carrier)).ι
  id_mem _ := fun _ _ he => he
  comp_mem ha hb := fun v e he => hb v _ (ha v e he)

/-- The infinity-category `Pair∞` of pairs: the coherent nerve of `Pair∞^Δ`.
See more: Barwick, On the algebraic K-theory of higher categories, Notation 1.14. -/
def PairInfty : SSet.{u + 1} :=
  SimplicialNerve pairCategory.{u}.Obj

/-- The pair that a vertex of `Pair∞` is.
See more: Barwick, On the algebraic K-theory of higher categories, Notation 1.14. -/
def PairInfty.obj (v : PairInfty.{u} _⦋0⦌) : Pair.{u} :=
  show pairCategory.{u}.Obj from EnrichedFunctor.obj v ⟨⟨0⟩⟩

/-- The functor `Pair∞ ⟶ Cat∞` that forgets the ingressive edges.
See more: Barwick, On the algebraic K-theory of higher categories, Proposition 3.9. -/
def PairInfty.forget : PairInfty.{u} ⟶ CatInfty.{u} :=
  CoherentNerve.mapOfEnriched pairCategory.inclusion

/-! ### Opposites -/

/-- An equivalence of the opposite is one read backwards. -/
theorem isEquivalenceEdge_op {C : SSet.{u}} [C.Quasicategory] {e : C.op _⦋1⦌}
    (he : IsEquivalenceEdge e) : IsEquivalenceEdge (opObjEquiv e) := by
  have := SSet.JoyalHorn.quasicategory_op (S := C)
  refine (isInvertibleEdge_iff_isIso_homMk (Edge.mk' (opObjEquiv e))).1 ?_
  exact (isInvertibleEdge_iff_edge _).1 ((isInvertibleEdge_opEdge_iff (Edge.mk' (opObjEquiv e))).1
    (isInvertibleEdge_of_edge_eq (f := Edge.mk' e) rfl ((isInvertibleEdge_iff_edge (Edge.mk' e)).2
      ((isInvertibleEdge_iff_isIso_homMk (Edge.mk' e)).2 he))))

/-- The opposite of a pair: the opposite infinity-category, with the ingressive edges read
backwards.
See more: Barwick, On the algebraic K-theory of higher categories, Definition 3.8. -/
def pairOp (P : Pair.{u}) : Pair.{u} where
  carrier := P.carrier.op
  quasicategory := have := P.quasicategory; SSet.JoyalHorn.quasicategory_op
  ingressive :=
    { mem := fun e => P.ingressive.mem (opObjEquiv e)
      equivalence_mem := fun _ he => have := P.quasicategory
        P.ingressive.equivalence_mem _ (isEquivalenceEdge_op he)
      comp_mem := fun σ h₂ h₀ => by
        rw [op_δ, Equiv.apply_symm_apply] at *
        exact P.ingressive.comp_mem (opObjEquiv σ) h₀ h₂ }

/-- The opposite of a functor of pairs.
See more: Barwick, On the algebraic K-theory of higher categories, Definition 3.8. -/
def pairOpMap {P Q : Pair.{u}} (f : P ⟶ Q) : pairOp P ⟶ pairOp Q :=
  Pair.Hom.mk (opFunctor.map f.hom) fun e => f.map_ingressive (opObjEquiv e)

/-- Maps `A ⟶ B` give maps `Aᵒᵖ ⟶ Bᵒᵖ`; a family of maps over `Δⁿ` gives one over its opposite. -/
def opMaps (A B : SSet.{u}) : (sHom A B).op ⟶ sHom A.op B.op :=
  MonoidalClosed.curry (opTensor A (sHom A B) ≫ opFunctor.map ((ihom.ev A).app B))

/-- The opposites of functors of pairs: a family over `Δⁿ` gives one over its opposite. -/
def pairOpMaps (P Q : Pair.{u}) : (pairCategory.hom P Q : SSet.{u}).op ⟶
    (pairCategory.hom (pairOp P) (pairOp Q) : SSet.{u}) :=
  Subcomplex.lift (Subcomplex.lift
    (opFunctor.map ((pairCategory.hom P Q).ι ≫ (core (sHom P.carrier Q.carrier)).ι) ≫ opMaps _ _)
    (by
      rintro d _ ⟨x, rfl⟩ e
      exact isInvertibleEdge_of_edge_eq (NatTrans.naturality_apply (opMaps _ _) e.op _)
        (((opObjEquiv x).1.2 (SimplexCategory.rev.map e)).opEdge.map (opMaps _ _)))) (by
    rintro d _ ⟨x, rfl⟩ v e he
    exact (opObjEquiv x).2 (SimplexCategory.rev.map v) (opObjEquiv e) he)

/-- The edgewise subdivision of a product is the product of the edgewise subdivisions. -/
instance : SSet.edgewiseSubdivision.{v}.LaxMonoidal where
  ε := { app _ := 𝟙 _ }
  μ X Y := { app _ := 𝟙 _ }

/-- The simplicial category with the objects of a simplicial category `C` in which an `n`-simplex of
maps is a family of maps of `C` over `⦋n⦌ᵒᵖ ⋆ ⦋n⦌`. -/
abbrev TwistedMaps (C : Type w) [Category.{v} C] [SimplicialCategory C] : Type w :=
  ForgetEnrichment SSet.{v} (TransportEnrichment SSet.edgewiseSubdivision.{v} C)

/-- The simplicial functor that restricts families over `⦋n⦌ᵒᵖ ⋆ ⦋n⦌` to `⦋n⦌`. -/
def TwistedMaps.target (C : Type w) [Category.{v} C] [SimplicialCategory C] :
    EnrichedFunctor SSet.{v} (TwistedMaps C) C where
  obj X := X
  map X Y := twistedDiagonal (sHom (show C from X) (show C from Y)) ≫ snd _ _
  map_id X := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
    exact (NatTrans.naturality_apply (eId SSet (show C from X))
      (AugmentedSimplexCategory.inr' d.unop d.unop).op PUnit.unit).symm
  map_comp X Y Z := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
    exact (NatTrans.naturality_apply
      (eComp SSet (show C from X) (show C from Y) (show C from Z)) _ x).symm

/-- The simplicial functor that takes a pair to its opposite, and families over `⦋n⦌ᵒᵖ ⋆ ⦋n⦌` to the
opposites of their restrictions to `⦋n⦌ᵒᵖ`. -/
def TwistedMaps.opposite :
    EnrichedFunctor SSet.{u} (TwistedMaps pairCategory.{u}.Obj) pairCategory.{u}.Obj where
  obj X := pairOp X
  map X Y := twistedDiagonal _ ≫ fst _ _ ≫ pairOpMaps X Y
  map_id X := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
    refine Subtype.ext (Subtype.ext (Functor.functorHom_ext fun c f => ?_))
    exact ConcreteCategory.hom_ext _ _ fun a => rfl
  map_comp X Y Z := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
    refine Subtype.ext (Subtype.ext (Functor.functorHom_ext fun c f => ?_))
    exact ConcreteCategory.hom_ext _ _ fun a => rfl

/-- The diagram `G` of pairs is the *opposite* of the diagram `F`: its values are the opposite pairs
of those of `F`, its functors and their coherence are the opposites of those of `F`.  As passing to
opposites reverses the direction of families of functors, this is said through a diagram `H` of
families over `⦋n⦌ᵒᵖ ⋆ ⦋n⦌`: it is `F` on the second half, and `G` is its opposite on the first.
Every diagram has an opposite, unique up to equivalence.
See more: Barwick, On the algebraic K-theory of higher categories, Definition 3.8. -/
def IsOppositeDiagram {K : SSet.{u + 1}} (F G : K ⟶ PairInfty.{u}) : Prop :=
  ∃ H : K ⟶ SimplicialNerve (TwistedMaps pairCategory.{u}.Obj),
    H ≫ CoherentNerve.mapOfEnriched (TwistedMaps.target _) = F ∧
      H ≫ CoherentNerve.mapOfEnriched TwistedMaps.opposite = G

end ComplementaryLemmas
