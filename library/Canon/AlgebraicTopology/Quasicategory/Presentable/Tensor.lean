import Canon.AlgebraicTopology.Quasicategory.CommMon
/-!
# Functors that preserve products or limits

The ∞-categories of functors that preserve finite products or small limits, and the map on
commutative monoid objects that a functor preserving products gives.
-/

universe w u

open CategoryTheory MonoidalClosed Simplicial

namespace SSet

/-- `Fun^Π(C, D) ⊆ Fun(C, D)`: the full part on the functors that preserve finite products.
See more: Gepner–Groth–Nikolaus, Universality of multiplicative infinite loop space machines, §1,
unnumbered (paragraph before Lemma 1.6).
Catalogue: ht-not-fun-and-funr-product-and-limit-preserving-functor-categories. -/
noncomputable def funPreservingFiniteProducts (C D : SSet.{u}) : ((ihom C).obj D).Subcomplex :=
  fullSubcomplex _ fun F => PreservesFiniteProducts (homOfVertex F)

/-- A map `F : X ⟶ Y` *preserves small limits*: for every `w`-small simplicial set `K` and limit
cone over a diagram `K ⟶ X` (a colimit cocone `c` over `p : K ⟶ X.op`), the image of `c` under
`F.op` is a colimit cocone, i.e. `F` carries it to a limit cone.
See more: Gepner–Groth–Nikolaus, Universality of multiplicative infinite loop space machines, §1,
unnumbered (paragraph before Lemma 1.6).
Catalogue: ht-not-fun-and-funr-product-and-limit-preserving-functor-categories. -/
def PreservesSmallLimits {X Y : SSet.{u}} (F : X ⟶ Y) : Prop :=
  ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ X.op) (c : (coconeSpace p) _⦋0⦌),
    IsColimitCocone c → MapsToColimit (opFunctor.map F) c

/-- `Fun^R(C, D) ⊆ Fun(C, D)`: the full part on the functors that preserve small limits.
See more: Gepner–Groth–Nikolaus, Universality of multiplicative infinite loop space machines, §1,
unnumbered (paragraph before Lemma 1.6).
Catalogue: ht-not-fun-and-funr-product-and-limit-preserving-functor-categories. -/
noncomputable def funPreservingSmallLimits (C D : SSet.{u}) : ((ihom C).obj D).Subcomplex :=
  fullSubcomplex _ fun F => PreservesSmallLimits.{w} (homOfVertex F)

/-- A map `F : X ⟶ Y` *preserves product cones*: it carries every product cone of `hX` over a
finite discrete diagram (`SSet.IsProductCone`) to a product cone of `hY`. This is the form of
finite-product preservation in which the Segal condition of `Mon_{E∞}` is stated.
See more: Gepner–Groth–Nikolaus, Universality of multiplicative infinite loop space machines, §6,
p. 15, prose.
See more: Lurie, Elliptic Cohomology I, Remark 1.3.5.
Catalogue: ht-con-extension-of-a-product-preserving-functor-to-e-monoids-and-e. -/
def PreservesProductCones {X Y : SSet.{w}} (F : X ⟶ Y) : Prop :=
  ∀ (ι : Type) [Finite ι] (D : Discrete ι ⥤ hoFunctor.obj X) (c : Limits.Cone D),
    IsProductCone c → IsProductCone ((hoFunctor.map F).toFunctor.mapCone c)

/-- The extension `F : Mon_{E∞}(X) ⟶ Mon_{E∞}(Y)` of a product-preserving `F : X ⟶ Y`:
post-composition `M ↦ F ∘ M` of Γ-objects `M : N(Fin_*) ⟶ X`, restricted to the commutative monoid
objects (a Segal Γ-object is carried to one since `F` preserves the product cones
`M⟨n⟩ → M⟨1⟩ⁿ`).
See more: Gepner–Groth–Nikolaus, Universality of multiplicative infinite loop space machines, §6,
p. 15, prose.
See more: Lurie, Elliptic Cohomology I, Remark 1.3.5.
Catalogue: ht-con-extension-of-a-product-preserving-functor-to-e-monoids-and-e. -/
noncomputable def commMonoidObjectsMap {X Y : SSet.{w}} (F : X ⟶ Y)
    (hF : PreservesProductCones F) :
    (commMonoidObjects X : SSet.{w}) ⟶ commMonoidObjects Y :=
  Subcomplex.lift ((commMonoidObjects X).ι ≫
      (ihom (nerve (AsSmall.{w} FinBasedSet.Skel))).map F) (by
    have hseg (M : nerve (AsSmall.{w} FinBasedSet.Skel) ⟶ X) (hM : IsSegalCommMonoid M) :
        IsSegalCommMonoid (M ≫ F) := by
      intro n
      rw [show segalDiagram (M ≫ F) = segalDiagram M ⋙ (hoFunctor.map F).toFunctor by
        simp only [segalDiagram, Functor.map_comp, Cat.Hom.comp_toFunctor, Functor.assoc]]
      have h := hF (Fin n) _ ((segalDiagram M).mapCone
        (Limits.Fan.mk (show FinBasedSet.Skel from n) (FinBasedSet.rho n))) (hM n)
      exact h
    rintro n _ ⟨σ, rfl⟩ f
    change IsSegalCommMonoid (homOfVertex (((ihom (nerve (AsSmall.{w} FinBasedSet.Skel))).obj
      Y).map f.op (((ihom (nerve (AsSmall.{w} FinBasedSet.Skel))).map F).app n σ.1)))
    rw [← types_comp_apply (((ihom (nerve (AsSmall.{w} FinBasedSet.Skel))).map F).app n)
      (((ihom (nerve (AsSmall.{w} FinBasedSet.Skel))).obj Y).map f.op),
      ← ((ihom (nerve (AsSmall.{w} FinBasedSet.Skel))).map F).naturality, types_comp_apply,
      homOfVertex, ← yonedaEquiv_symm_comp, uncurry_natural_right, ← Category.assoc]
    exact hseg _ (σ.2 f))

end SSet
