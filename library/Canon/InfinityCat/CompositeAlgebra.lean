/-
Composite algebras over the objects of the n-fold simplex category.
-/
import Canon.InfinityCat.NerveHomotopy
import Canon.InfinityCat.RelativeTensor

/-!
# Composite algebras

An algebra over `Δⁿ_{/I}` in an infinity-category with `n` compatible tensor products and good
relative tensor products is *composite* if its value at every morphism from the corolla to `I`
is the colimit of its values at the cellular objects over `I` through which the morphism
factors by an active morphism: the algebra is obtained from its restriction to the cellular
objects by relative tensor products.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {n : ℕ} {C : SSet.{u}}

namespace DeltaN

variable {I : Fin n → SimplexCategory}

/-- The factorisations of a morphism `ξ` from the corolla to `I` into an active morphism
followed by a cellular morphism: a middle object, an active morphism from the corolla to it and
a cellular morphism from it to `I`, with composite `ξ`. -/
def ActCell (ξ : corolla.{u} n ⟶ of I) : Type u :=
  {t : (X : DeltaN.{u} n) × ((corolla.{u} n ⟶ X) × (X ⟶ of I)) //
    IsActive t.2.1 ∧ IsCellular t.2.2 ∧ t.2.1 ≫ t.2.2 = ξ}

namespace ActCell

variable {ξ : corolla.{u} n ⟶ of I}

/-- The object in the middle of a factorisation. -/
abbrev mid (a : ActCell ξ) : DeltaN.{u} n := a.1.1

/-- The first, active morphism of a factorisation. -/
abbrev act (a : ActCell ξ) : corolla.{u} n ⟶ a.mid := a.1.2.1

/-- The second, cellular morphism of a factorisation. -/
abbrev cell (a : ActCell ξ) : a.mid ⟶ of I := a.1.2.2

/-- The composite of the two morphisms of a factorisation of `ξ` is `ξ`. -/
theorem fac (a : ActCell ξ) : a.act ≫ a.cell = ξ := a.2.2.2

/-- The category of factorisations of `ξ` into an active and a cellular morphism: a morphism is
a morphism between the middle objects compatible with the two parts of the factorisations. -/
instance category : Category.{0} (ActCell ξ) where
  Hom a b := {g : a.mid ⟶ b.mid // a.act ≫ g = b.act ∧ g ≫ b.cell = a.cell}
  id a := ⟨𝟙 a.mid, Category.comp_id _, Category.id_comp _⟩
  comp f g := ⟨f.1 ≫ g.1, by rw [← Category.assoc, f.2.1, g.2.1],
    by rw [Category.assoc, g.2.2, f.2.2]⟩

/-- The functor from the factorisations of `ξ` to the objects over `I` that keeps the cellular
part. -/
def toOver (ξ : corolla.{u} n ⟶ of I) : ActCell ξ ⥤ Over (of.{u} I) where
  obj a := Over.mk a.cell
  map g := Over.homMk g.1 g.2.2

/-- The cocone under the opposite of the functor keeping the cellular part, with vertex `ξ`
regarded as an object over `I`: its leg at a factorisation is given by the active part. -/
def cocone (ξ : corolla.{u} n ⟶ of I) : Cocone (toOver ξ).op where
  pt := op (Over.mk ξ)
  ι :=
    { app := fun a => (Over.homMk a.unop.act a.unop.fac : Over.mk ξ ⟶ Over.mk a.unop.cell).op
      naturality := fun a b g => by
        refine Quiver.Hom.unop_inj ?_
        ext
        exact g.unop.2.1.trans (Category.comp_id _).symm }

end ActCell

end DeltaN

/-- A map `M` from the nerve of the opposite of `Δⁿ_{/I}` to `C` is a *composite algebra* of
shape `I`, for `p : C ⟶ N((Δⁿ)ᵒᵖ)`, if `p` is an infinity-category with `n` compatible tensor
products each of whose underlying monoidal infinity-categories has good relative tensor
products, `M` is an algebra, and for every morphism `ξ` from the corolla to `I` the value of
`M` at `ξ` is the colimit, in the underlying infinity-category, of the values of `M` at the
cellular objects over `I` through which `ξ` factors by an active morphism.  In detail: the
values of `M` on the factorisations of `ξ` into an active and a cellular morphism, with the
maps to the value at `ξ` given by the active parts, form a cocone in `C`; it is asked that
this cocone factors, through a map defined on the product with `Δ[2]`, as an active
pushforward followed by a cocone in the underlying infinity-category that is a colimit cocone
there.  For `n = 1` and `I = [2]` this says that the value at `(0, 2)` is the relative tensor
product of the bimodules at `(0, 1)` and `(1, 2)` over the algebra at `(1, 1)`.

Convention: the pointwise form of the source condition that the algebra is the operadic left Kan extension of its restriction to cellular objects. Good relative tensor products are asked of each underlying monoidal infinity-category, by the source's criterion; without them no algebra is composite.

See more: haugseng-higher-morita p.63 ; haugseng-higher-morita p.36 -/
def DeltaAlg.IsComposite (p : C ⟶ NDelta.{u} n) (I : Fin n → SimplexCategory)
    (M : NDelta.over.{u} I ⟶ C) : Prop :=
  IsDeltaMonoidal n p ∧
    (∀ (k : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal p k r → HasGoodRelativeTensorProducts r) ∧
    IsDeltaAlg (NDelta.overProj I) p M ∧ ∀ ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of I,
      ∃ (G : nerve (DeltaN.ActCell ξ)ᵒᵖ ⊗ Δ[2] ⟶ C)
        (h : nerve (DeltaN.ActCell ξ)ᵒᵖ ⊗ Δ[1] ⟶ (deltaUnderlying n p : SSet.{u}))
        (x : (deltaUnderlying n p : SSet.{u}) _⦋0⦌),
        (_ ◁ stdSimplex.δ 1) ≫ G = nerveCocone (DeltaN.ActCell.cocone ξ) ≫ M ∧
          IsActivePushforward p ((_ ◁ stdSimplex.δ 2) ≫ G) ∧
            (_ ◁ stdSimplex.δ 0) ≫ G = h ≫ (deltaUnderlying n p).ι ∧ IsColimitCocone h x

end InfinityCat
