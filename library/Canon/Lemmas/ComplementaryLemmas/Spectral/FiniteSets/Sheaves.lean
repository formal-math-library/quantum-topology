import Canon.AlgebraicGeometry.Spectral.Picard
import Canon.Lemmas.ComplementaryLemmas.Spectral.FiniteSets.VectorBundle
import Canon.Lemmas.InfinityCat.NerveEdges
import Canon.Lemmas.InfinityCat.SectionConservative
import Mathlib.CategoryTheory.FintypeCat

/-!
# Sheaves on finite sets

A finite set is a scheme over a field `k`, a finite disjoint union of copies of the point. The
vector bundles on finite sets form a theory of quasi-coherent sheaves, whose étale surjections are
the surjective maps. All line bundles are trivial.

## Main definitions

* `ComplementaryLemmas.Spectral.FiniteSets.sheaves`: the theory.
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open AlgebraicGeometry.Spectral (QCohStacks)

noncomputable section

namespace ComplementaryLemmas.Spectral.FiniteSets

/-- The points of a finite set. -/
abbrev Points (X : (nerve FintypeCat.Skeleton.{w}) _⦋0⦌) : Type w :=
  ULift.{w} (Fin (nerveEquiv X).len)

/-- The map of points of a map of finite sets. -/
def pointsMap {U X : (nerve FintypeCat.Skeleton.{w}) _⦋0⦌} (f : Edge U X) : Points U → Points X :=
  nerve.homEquiv f

/-- The identity is the identity on points. -/
theorem pointsMap_id (X : (nerve FintypeCat.Skeleton.{w}) _⦋0⦌) : pointsMap (Edge.id X) = id :=
  nerve.homEquiv_id X

/-- Maps of points of composites. -/
theorem pointsMap_comp {V U X : (nerve FintypeCat.Skeleton.{w}) _⦋0⦌} {g : Edge V U} {f : Edge U X}
    {h : Edge V X} (c : Edge.CompStruct g f h) : pointsMap f ∘ pointsMap g = pointsMap h :=
  nerve.homEquiv_comp c

/-- Every map of points is the map of points of an edge. -/
theorem exists_pointsMap_eq {U X : (nerve FintypeCat.Skeleton.{w}) _⦋0⦌} (f : Points U → Points X) :
    ∃ e : Edge U X, pointsMap e = f :=
  (nerve.homEquiv (x := U) (y := X)).surjective f

/-- An edge of the nerve of a category is an equivalence exactly when its morphism is an
isomorphism. -/
theorem isEquivalence_iff {C : Type w} [Category.{w} C] {x y : (nerve C) _⦋0⦌} (e : Edge x y) :
    e.IsEquivalence ↔ IsIso (nerve.homEquiv e) :=
  (SSet.isInvertibleEdge_iff_isIso_homMk e).symm.trans
    ((InfinityCat.isInvertibleEdge_iff_edge e).symm.trans
      (InfinityCat.isInvertibleEdge_iff_isIso_homEquiv e))

/-- Equal vertices are equivalent. -/
theorem areEquivalent_of_eq {X : SSet.{w}} {x y : X _⦋0⦌} (h : x = y) : AreEquivalent x y :=
  h ▸ ⟨Iso.refl _⟩

variable {k : Type w} [Field k]

/-- Equivalent vector bundles have the same ranks. -/
theorem eq_of_areEquivalent {T : Type w} {E F : (nerve (VectorBundle k T)) _⦋0⦌}
    (h : AreEquivalent E F) : E = F := by
  obtain ⟨e⟩ := h
  exact nerveEquiv.injective (VectorBundle.eq_of_iso ((Truncated.HomotopyCategory.descOfTruncation
    (𝟙 ((truncation 2).obj (nerve (VectorBundle k T))))).mapIso e))

/-- The tensor product of vector bundles on a set, as a map of nerves. -/
def tensorMap (k T : Type w) [Field k] :
    nerve (VectorBundle k T) ⊗ nerve (VectorBundle k T) ⟶ nerve (VectorBundle k T) where
  app n := ↾fun (p : (nerve (VectorBundle k T)).obj n × (nerve (VectorBundle k T)).obj n) =>
    (Functor.prod' p.1 p.2 ⋙ VectorBundle.tensor : ComposableArrows _ _)
  naturality _ _ _ := rfl

/-- The evaluation of a vector bundle on itself, as an edge. -/
def evEdge {T : Type w} (L : (nerve (VectorBundle k T)) _⦋0⦌) :
    Edge ((tensorMap k T).app _ (L, L)) (nerveEquiv.symm (VectorBundle.unit k T)) :=
  nerve.homEquiv.symm (VectorBundle.ev (nerveEquiv L))

/-- The pullback of the evaluation. -/
theorem map_evEdge {T U : Type w} (f : U → T) (L : (nerve (VectorBundle k T)) _⦋0⦌) :
    (evEdge L).map (nerveMap (VectorBundle.pullback f)) =
      evEdge ((nerveMap (VectorBundle.pullback f)).app _ L) :=
  Edge.ext (nerveMap_app_mk₁ (VectorBundle.pullback f) (VectorBundle.ev (nerveEquiv L)))

variable (k) in
/-- The theory of quasi-coherent sheaves of finite sets. -/
def sheaves : QCohStacks.{w} where
  dmStacks := nerve FintypeCat.Skeleton.{w}
  qcoh X := nerve (VectorBundle k (Points X))
  tensor X := tensorMap k (Points X)
  structureSheaf X := nerveEquiv.symm (VectorBundle.unit k (Points X))
  tensor_structureSheaf X L := areEquivalent_of_eq (nerveEquiv.injective
    (VectorBundle.ext fun x => mul_one _))
  tensor_assoc X L M N := areEquivalent_of_eq (nerveEquiv.injective
    (VectorBundle.ext fun x => mul_assoc _ _ _))
  tensor_comm X L M := areEquivalent_of_eq (nerveEquiv.injective
    (VectorBundle.ext fun x => mul_comm _ _))
  pullback f := nerveMap (VectorBundle.pullback (pointsMap f))
  pullback_structureSheaf f := areEquivalent_of_eq (nerveEquiv.injective rfl)
  pullback_tensor f L M := areEquivalent_of_eq (nerveEquiv.injective rfl)
  pullback_comp c L := areEquivalent_of_eq (nerveEquiv.injective
    (VectorBundle.ext fun x => congrArg (nerveEquiv L).rank (congrFun (pointsMap_comp c).symm x)))
  pullback_id X L := areEquivalent_of_eq (nerveEquiv.injective
    (VectorBundle.ext fun x => congrArg (nerveEquiv L).rank (congrFun (pointsMap_id X) x)))
  IsEtaleSurjection f := Function.Surjective (pointsMap f)
  isEtaleSurjection_id X := pointsMap_id X ▸ Function.surjective_id
  isEtaleSurjection_comp c hf hg := pointsMap_comp c ▸ hf.comp hg
  exists_baseChange {U X Y} f g hf := by
    obtain ⟨s, hs⟩ := hf.hasRightInverse
    obtain ⟨g', hg'⟩ := exists_pointsMap_eq (s ∘ pointsMap g)
    refine ⟨Y, Edge.id Y, g', g, pointsMap_id Y ▸ Function.surjective_id,
      ⟨Edge.CompStruct.idComp g⟩, (InfinityCat.nonempty_compStruct_iff_homEquiv g' f g).2 ?_⟩
    change pointsMap f ∘ pointsMap g' = pointsMap g
    rw [hg', ← Function.comp_assoc, hs.comp_eq_id, Function.id_comp]
  isIso_of_isIso_pullback f hf L M e he := (isEquivalence_iff e).2
    (VectorBundle.isIso_of_isIso_pullback hf ((congrArg (fun g => IsIso g)
      (InfinityCat.homEquiv_map_nerveMap (VectorBundle.pullback (pointsMap f)) e)).mp
        ((isEquivalence_iff _).1 he)))
  dual X L := L
  ev X L := evEdge L
  isIso_ev X L h := by
    obtain rfl := eq_of_areEquivalent h
    exact (isEquivalence_iff _).2 ((congrArg (fun g => IsIso g)
      (Equiv.apply_symm_apply nerve.homEquiv _)).mpr VectorBundle.isIso_ev_unit)
  pullback_ev f L _ _ := ⟨Iso.refl _, Iso.refl _, (Category.comp_id _).trans (Eq.trans
    (congrArg (fun e => Truncated.HomotopyCategory.homMk (Edge.toTruncated e))
      (map_evEdge (pointsMap f) L)) (Category.id_comp _).symm)⟩

end ComplementaryLemmas.Spectral.FiniteSets
