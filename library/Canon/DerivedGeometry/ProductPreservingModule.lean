import Canon.DerivedGeometry.AnimatedAlgebra
import Canon.Lemmas.SSet.FunctorComplexVertex

/-!
# Functors on pairs that preserve finite products

A pair of an animated algebra and a connective module over it is, by definition, a functor to
spaces on the opposite of the category of pairs of a polynomial algebra and a free module of
finite rank that preserves finite products.  The points of an ordinary algebra and an ordinary
module give such a functor.

## Main definitions

* `DerivedGeometry.IsProductPreservingModule k p`: the functor `p` preserves finite products.
* `DerivedGeometry.animatedModules k`: the infinity-category of these functors.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite

namespace DerivedGeometry

variable (k : Type u) [CommRing k]

open PolynomialModuleCat

/-- A functor to spaces on the opposite of the category of pairs of a polynomial algebra and a
free module preserves finite products: it takes the pair with no variable and no basis vector to
a contractible space and every coproduct of pairs to a product.

See more: lurie-sag, Notation 25.2.1.1 -/
def IsProductPreservingModule (p : opIndex (PolynomialModuleCat k) ⟶ SSet.infinityCategoryOfSpaces.{u}) :
    Prop :=
  TakesToPoint p ⟨⟨0⟩, 0⟩ ∧
    ∀ P Q : PolynomialModuleCat k, TakesToProduct p (inl P Q) (inr P Q)

/-- The infinity-category of pairs of an animated `k`-algebra and a connective module over it:
the functors from the opposite of the category of pairs of a polynomial algebra and a free module
of finite rank to the infinity-category of spaces that preserve finite products.

See more: lurie-sag, Notation 25.2.1.1 and Proposition 25.2.1.2
Convention: k is any commutative ring; the connective modules over an animated algebra are the fibre over it of the projection to animated algebras. -/
noncomputable abbrev animatedModules : SSet.{u + 1} :=
  (InfinityCat.fullSubcomplex ((ihom (opIndex (PolynomialModuleCat k))).obj
    SSet.infinityCategoryOfSpaces.{u}) {F | IsProductPreservingModule k (SSet.homOfVertex F)} : SSet.{u + 1})

/-- The inclusion of animated modules into all functors. -/
noncomputable def animatedModules.ι :
    animatedModules k ⟶ (ihom (opIndex (PolynomialModuleCat k))).obj SSet.infinityCategoryOfSpaces.{u} :=
  SSet.Subcomplex.ι _

section points

variable {k} (A : Type u) [CommRing A] [Algebra k A] (M : Type u) [AddCommGroup M] [Module A M]

/-- The points of the pair of an ordinary algebra and an ordinary module on pairs of a polynomial
algebra and a free module: maps of algebras together with the images of the basis vectors. -/
noncomputable def modulePointsFunctor :
    (PolynomialModuleCat k)ᵒᵖ ⥤ ObjectProperty.FullSubcategory fun Y : SSet.{u} => SSet.KanComplex Y :=
  PolynomialModuleCat.points A M ⋙ discreteKanComplex

theorem takesToPoint_modulePointsFunctor :
    TakesToPoint (spacesOfFunctor (modulePointsFunctor (k := k) A M)) ⟨⟨0⟩, 0⟩ := by
  have : IsIso (toUnit (spaceAt (spacesOfFunctor (modulePointsFunctor (k := k) A M))
      ⟨⟨0⟩, 0⟩)) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro d
    rw [isIso_iff_bijective]
    exact ⟨fun φ ψ _ => Prod.ext (MvPolynomial.algHom_ext fun i => i.elim0)
        (funext fun i => i.elim0),
      fun x => ⟨(MvPolynomial.aeval fun i => i.elim0, fun i => i.elim0),
        Subsingleton.elim (α := PUnit) _ _⟩⟩
  exact @isHomotopyEquivalence_of_isIso _ _ _ this

theorem bijective_restrict_module (P Q : PolynomialModuleCat k) :
    Function.Bijective fun x : ((P.sum Q).algebra.Ring →ₐ[k] A) × (Fin (P.rank + Q.rank) → M) =>
      (((x.1.comp (inl P Q).algebraMap,
          fun i => ∑ j, x.1 ((inl P Q).matrix i j) • x.2 j) :
        (P.algebra.Ring →ₐ[k] A) × (Fin P.rank → M)),
       ((x.1.comp (inr P Q).algebraMap,
          fun i => ∑ j, x.1 ((inr P Q).matrix i j) • x.2 j) :
        (Q.algebra.Ring →ₐ[k] A) × (Fin Q.rank → M))) := by
  classical
  have h : ∀ x : ((P.sum Q).algebra.Ring →ₐ[k] A) × (Fin (P.rank + Q.rank) → M),
      (fun i => ∑ j, x.1 ((inl P Q).matrix i j) • x.2 j) = (fun i => x.2 (Fin.castAdd Q.rank i)) ∧
      (fun i => ∑ j, x.1 ((inr P Q).matrix i j) • x.2 j) =
        (fun i => x.2 (Fin.natAdd P.rank i)) := fun x => by
    constructor <;> funext i <;> simp [inl, inr, apply_ite x.1]
  refine ⟨fun x y e => ?_, fun x => ?_⟩
  · simp only [(h x).1, (h x).2, (h y).1, (h y).2, Prod.mk.injEq] at e
    refine Prod.ext ((bijective_restrict A P.algebra Q.algebra).1 (Prod.ext e.1.1 e.2.1))
      (funext fun i => ?_)
    refine i.addCases (fun i => congrFun e.1.2 i) fun i => congrFun e.2.2 i
  · obtain ⟨φ, hφ⟩ := (bijective_restrict A P.algebra Q.algebra).2 (x.1.1, x.2.1)
    refine ⟨(φ, Fin.append x.1.2 x.2.2), ?_⟩
    simp only [(h (φ, Fin.append x.1.2 x.2.2)).1, (h (φ, Fin.append x.1.2 x.2.2)).2]
    have h₁ : φ.comp (inl P Q).algebraMap = x.1.1 := congrArg Prod.fst hφ
    have h₂ : φ.comp (inr P Q).algebraMap = x.2.1 := congrArg Prod.snd hφ
    refine Prod.ext (Prod.ext h₁ ?_) (Prod.ext h₂ ?_)
    · funext i; simp
    · funext i; simp

theorem takesToProduct_modulePointsFunctor (P Q : PolynomialModuleCat k) :
    TakesToProduct (spacesOfFunctor (modulePointsFunctor (k := k) A M)) (inl P Q) (inr P Q) := by
  rw [TakesToProduct, spaceMap_spacesOfFunctor, spaceMap_spacesOfFunctor]
  have : IsIso (lift ((modulePointsFunctor (k := k) A M).map (inl P Q).op).hom
      ((modulePointsFunctor (k := k) A M).map (inr P Q).op).hom) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro d
    rw [isIso_iff_bijective]
    exact bijective_restrict_module A M P Q
  exact @isHomotopyEquivalence_of_isIso _ _ _ this

end points

end DerivedGeometry
