/-
The cocones of the values of an algebra at a cellular morphism.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Fibre.CompositeAlgebras
import Canon.Lemmas.FurtherNotions.CompositeChains.BarFactorisations

/-!
# The values of an algebra at a cellular morphism

The category of the factorisations of a cellular morphism into an active and a cellular morphism has
an initial object, the factorisation into the identity and the morphism.  So the cocone of the
values of an algebra at it is universal.

* `ComparisonTheorems.TCPresentation.isUniversalActive_of_isTerminal`: cocones on a category with a
  terminal object.
* `ComparisonTheorems.TCPresentation.isUniversalActive_of_isCellular`: the values of an algebra.
* `ComparisonTheorems.TCPresentation.isComposite_of_endPoints`: the condition for an algebra of shape
  `[2]` to be composite.
-/

universe u u' v w w'

open CategoryTheory Simplicial SSet Bicategory Published2.DuskinNerve Opposite
open InfinityCat Limits

noncomputable section

namespace ComparisonTheorems.TCPresentation

namespace Diagrams

variable {B : Type v} [Bicategory.{w, w'} B]

/-- The 1-cell of a cocone at a vertex, as a functor on the cocones. -/
@[simps]
def legFunctor {K : SSet.{u}} (X : Diagrams K B) (Z : B) (x : K _⦋0⦌) :
    (X ⟶ const K Z) ⥤ (X.as.obj x ⟶ Z) where
  obj F := leg F x
  map α := α.app x

/-- The modifications of cocones on a category with a terminal object are the 2-cells between their
1-cells at this object. -/
theorem existsUnique_hom_of_isTerminal {C : Type u} [Category.{u'} C] {p : C} (hp : IsTerminal p)
    {X : Diagrams (nerve C) B} {Z : B} {F G : X ⟶ const (nerve C) Z}
    (θ : leg F (nerveEquiv.symm p) ⟶ leg G (nerveEquiv.symm p)) :
    ∃! α : F ⟶ G, α.app (nerveEquiv.symm p) = θ :=
  existsUnique_hom_nerve (d := 𝟙 p) (d' := 𝟙 p) (fun x => ⟨hp.from x⟩)
    (fun f _ => ⟨f, .inl (Category.comp_id _), .inl (hp.hom_ext _ _)⟩) θ rfl

/-- The cocones on a category with a terminal object are their 1-cells at this object. -/
def fullyFaithfulLegFunctor {C : Type u} [Category.{u'} C] {p : C} (hp : IsTerminal p)
    (X : Diagrams (nerve C) B) (Z : B) : (legFunctor X Z (nerveEquiv.symm p)).FullyFaithful where
  preimage θ := (existsUnique_hom_of_isTerminal hp θ).choose
  map_preimage θ := (existsUnique_hom_of_isTerminal hp θ).choose_spec.1
  preimage_map α := ((existsUnique_hom_of_isTerminal hp (α.app _)).choose_spec.2 α rfl).symm

end Diagrams

/-- Composition with an identity is bijective on invertible 2-cells. -/
theorem bijective_whiskerLeftIso_of_eq_id {B : Type v} [Bicategory.{w, w'} B] {a b : B} {f : a ⟶ a}
    (hf : f = 𝟙 a) (g g' : a ⟶ b) : Function.Bijective fun θ : g ≅ g' => whiskerLeftIso f θ := by
  subst hf
  refine ⟨fun θ θ' h => Iso.ext ?_, fun ψ => ⟨(λ_ g).symm ≪≫ ψ ≪≫ λ_ g', Iso.ext (by simp)⟩⟩
  simpa using congrArg Iso.hom h

open Diagrams

/-- A cocone on a category with a terminal object is universal if its 1-cell at this object is an
identity. -/
theorem isUniversalActive_of_isTerminal {k : Type w} [CommRing k] {C : Type (w + 2)}
    [Category.{0} C] {p : C} (hp : IsTerminal p) {X : Diagrams (nerve C) (RexOp.{w} k)}
    {Z : RexOp.{w} k} {F : X ⟶ const (nerve C) Z} (h : X.as.obj (nerveEquiv.symm p) = Z)
    (hF : leg F (nerveEquiv.symm p) ≍ 𝟙 Z) : IsUniversalActive F := by
  subst h
  have hF := eq_of_heq hF
  refine ⟨fun {W} G hG => ⟨leg G (nerveEquiv.symm p), hG _, ⟨?_⟩⟩, fun {W g g'} _ _ => ?_⟩
  · exact (fullyFaithfulLegFunctor hp X _).preimageIso (whiskerRightIso (eqToIso hF) _ ≪≫ λ_ _)
  · refine (Function.Bijective.of_comp_iff' (fullyFaithfulLegFunctor hp X _).isoEquiv.bijective
      _).1 ?_
    exact bijective_whiskerLeftIso_of_eq_id hF g g'

/-- The factorisation of a cellular morphism into an identity and itself is the first one. -/
def isTerminalOfCellular {n : ℕ} {I : Fin n → SimplexCategory}
    {ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of I} (hξ : DeltaN.IsCellular ξ) :
    IsTerminal (op (DeltaN.ActCell.ofCellular ξ hξ)) :=
  .ofUniqueHom (fun a => .op ⟨a.unop.act, Category.id_comp _, a.unop.fac⟩) fun _ f =>
    Quiver.Hom.unop_inj (Subtype.ext ((Category.id_comp _).symm.trans f.unop.2.1))

/-- The cocone of the values of an algebra at a cellular morphism is universal. -/
theorem isUniversalActive_of_isCellular {k : Type w} [CommRing k] {n : ℕ}
    {I : Fin n → SimplexCategory} {ξ : DeltaN.corolla.{w + 2} n ⟶ DeltaN.of I}
    (hξ : DeltaN.IsCellular ξ) (X : Diagram (NDelta.over.{w + 2} I) (RexOp.{w} k)) :
    IsUniversalActive (valueCocone (DeltaN.ActCell.cocone ξ) X) := by
  refine isUniversalActive_of_isTerminal (isTerminalOfCellular hξ) ?_ ?_
  · exact congrArg X.obj (ComposableArrows.ext₀ rfl)
  · refine (X.map_heq (e' := .id _) ?_).trans (heq_of_eq (X.map_id _))
    refine ComposableArrows.ext₁ rfl rfl ?_
    have h {D : Type (w + 2)} [Category.{0} D] {a : D} {f : a ⟶ a} (hf : f = 𝟙 a) :
        f = eqToHom rfl ≫ 𝟙 a ≫ eqToHom rfl := by simp [hf]
    exact h rfl

open FurtherNotions.CompositeChains in
/-- **Composite algebras over `[2]`.** An algebra of shape `[2]` in the category of operators is
composite if the cocone of its values at the end points is universal. -/
theorem isComposite_of_endPoints {k : Type w} [Field k] {E : SSet.{w + 2}}
    {t : E ⟶ duskinNerve (Chains (RexOp.{w} k) ⦋0⦌)} {p : E ⟶ NDelta.{w + 2} 1}
    (sq : IsPullback t p (rowProj k ⦋0⦌) (NDelta.cut.{w + 2} 1))
    {M : NDelta.over.{w + 2} DeltaN.two ⟶ E} (hM : IsDeltaAlg (NDelta.overProj DeltaN.two) p M)
    {X : Diagram (NDelta.over.{w + 2} DeltaN.two) (RexOp.{w} k)}
    (hX : M ≫ t = Diagram.homEquiv X ≫ firstRow _)
    (h : (∀ v i, (leg (valueCocone (DeltaN.ActCell.cocone endPoints) X) v).index i ≠ none) →
      IsUniversalActive (valueCocone (DeltaN.ActCell.cocone endPoints) X)) :
    DeltaAlg.IsComposite p DeltaN.two M := by
  refine isComposite_of_isUniversalActive sq hM hX fun ξ hξ' => ?_
  by_cases hξ : DeltaN.IsCellular ξ
  · exact isUniversalActive_of_isCellular hξ X
  · obtain ⟨h₀, h₁⟩ := DeltaN.ActCell.toOrderHom_eq_of_not_isCellular ξ hξ
    obtain rfl : ξ = endPoints := funext fun k => by
      obtain rfl : k = 0 := Subsingleton.elim k 0
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
      fin_cases i
      · exact h₀
      · exact h₁
    exact h hξ'

end ComparisonTheorems.TCPresentation
