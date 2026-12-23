import Canon.CobordismLurie.SegalDiagram
import Canon.Lemmas.CobordismLurie.SegalDiagram.CochainDiagram
import Canon.Lemmas.CobordismLurie.SegalDiagram.CodiscreteDiagram
import Canon.Lemmas.CobordismLurie.SegalDiagram.MonoidNerveDiagram
import Canon.Lemmas.CobordismLurie.SegalDiagram.OrderedCocycleDiagram
import Canon.Lemmas.CobordismLurie.SegalDiagram.PreorderNerveDiagram

/-!
# Tests of the Segal condition and the composition in a diagram of categories

The cocycles of an abelian group, ordered cocycles, nerves of preorders and of groups and
codiscrete colourings satisfy the Segal condition, the last though their spine functors are not
bijective on objects; the constant diagram at a discrete category with two objects does not. For
the nerve of a group the composite is the product, first factor on the left. For ordered cocycles a
morphism at an edge is an inequality, so it has a direction, and for a preorder of labels an
object at the edge from `a` to `b` is a proof of `a ≤ b`.
-/

namespace CobordismLurie.IsSegalDiagram

namespace Tests

universe v u w

open CategoryTheory CategoryTheory.Prod Opposite LabelledSimplex

/-- The diagram of cocycles satisfies the Segal condition. -/
theorem isSegalDiagram_cochain (A : Type) [AddCommGroup A] (O : Type) :
    IsSegalDiagram (CochainDiagram.diagram A O) :=
  CochainDiagram.isEquivalence_spine A O

/-- The constant diagram at a discrete category with two objects does not. -/
theorem not_isSegalDiagram_const :
    ¬ IsSegalDiagram ((Functor.const (LabelledSimplex PUnit.{1})ᵒᵖ).obj
      (Cat.of (Discrete Bool))) := fun h => by
  have := h (point PUnit.unit)
  obtain ⟨i⟩ := (this.full.map_surjective
    (X := (⟨true⟩ : Discrete Bool)) (Y := ⟨false⟩) (fun i => i.elim0))
  exact absurd (Discrete.eq_of_hom i) Bool.noConfusion

/-- The ordered cocycles of an ordered abelian group satisfy the Segal condition. -/
theorem isSegalDiagram_ordered (A : Type) [AddCommGroup A] [PartialOrder A]
    [IsOrderedAddMonoid A] (O : Type) : IsSegalDiagram (OrderedCocycleDiagram.diagram A O) :=
  OrderedCocycleDiagram.isEquivalence_spine A O

/-- The nerve of a preorder of labels satisfies the Segal condition. -/
theorem isSegalDiagram_preorderNerve (O : Type) [Preorder O] :
    IsSegalDiagram (PreorderNerveDiagram.diagram O) :=
  PreorderNerveDiagram.isEquivalence_spine O

/-- The codiscrete colourings satisfy the Segal condition; their spine functors are equivalences
and are not injective on objects. -/
theorem isSegalDiagram_codiscrete (O : Type) :
    IsSegalDiagram (CodiscreteDiagram.diagram O) :=
  CodiscreteDiagram.isEquivalence_spine O

/-- For ordered integer cocycles a morphism from `f` to `g` at an edge exists exactly when the
value of `f` is at most that of `g`. -/
theorem nonempty_hom_iff
    (f g : level (OrderedCocycleDiagram.diagram ℤ PUnit.{1}) (pair PUnit.unit PUnit.unit)) :
    Nonempty (f ⟶ g) ↔ OrderedCocycleDiagram.value f ≤ OrderedCocycleDiagram.value g :=
  OrderedCocycleDiagram.nonempty_hom_iff f g

/-- For the nerve of the order of the labels `false ≤ true` the objects at the edges follow the
order. -/
theorem nonempty_level_pair_iff (a b : Bool) :
    Nonempty (level (PreorderNerveDiagram.diagram Bool) (pair a b)) ↔ a ≤ b :=
  PreorderNerveDiagram.nonempty_iff a b

/-- For the nerve of a group the composite of two edges has the product of their elements,
that of the first one on the left. -/
theorem valEquiv_comp :
    ∀ (G : Type) [Group G]
      (hP : IsSegalDiagram (MonoidNerveDiagram.diagram G PUnit.{1}))
      (f g : level (MonoidNerveDiagram.diagram G PUnit) (pair PUnit.unit PUnit.unit)),
      MonoidNerveDiagram.valEquiv PUnit.unit PUnit.unit ((hP.compFunctor _ _ _).obj (f, g)) =
        MonoidNerveDiagram.valEquiv PUnit.unit PUnit.unit f *
          MonoidNerveDiagram.valEquiv PUnit.unit PUnit.unit g := by
  intro G _ hP f g
  have := hP.isEquivalence_pairFunctor PUnit.unit PUnit.unit PUnit.unit
  obtain ⟨T, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage
    (F := pairFunctor (MonoidNerveDiagram.diagram G PUnit.{1}) PUnit.unit PUnit.unit PUnit.unit)
    (f, g)
  refine (MonoidNerveDiagram.valEquiv_eq_of_iso ((hP.compFunctor _ _ _).mapIso e)).symm.trans ?_
  refine (MonoidNerveDiagram.valEquiv_eq_of_iso ((hP.pairIso _ _ _).app T)).trans ?_
  exact (MonoidNerveDiagram.val_long T).symm.trans (congrArg₂ (· * ·)
    (MonoidNerveDiagram.valEquiv_eq_of_iso ((CategoryTheory.Prod.fst _ _).mapIso e))
    (MonoidNerveDiagram.valEquiv_eq_of_iso ((CategoryTheory.Prod.snd _ _).mapIso e)))

/-- The nerve of a group satisfies the Segal condition. -/
theorem isSegalDiagram_monoidNerve (G : Type) [Group G] (O : Type) :
    IsSegalDiagram (MonoidNerveDiagram.diagram G O) :=
  MonoidNerveDiagram.isEquivalence_spine G O

/-- For the cocycles of the group of two elements there are two morphisms between any two objects
at an edge. -/
theorem nonempty_hom_equiv
    (f g : level (CochainDiagram.diagram (ZMod 2) PUnit.{1}) (pair PUnit.unit PUnit.unit)) :
    Nonempty ((f ⟶ g) ≃ ZMod 2) :=
  ⟨(Multiplicative.toAdd.trans
    (Equiv.ofBijective _ (CochainDiagram.bijective_steps 1))).trans (Equiv.funUnique (Fin 1) _)⟩

end Tests

end CobordismLurie.IsSegalDiagram
