/-
Partial sections pulled back along a map of simplicial sets of any size.
-/
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.RelativeNerve
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.VertexSlices

/-!
# Total sections pulled back along maps over a nerve

A map `f : X ⟶ Z` of simplicial sets over the nerve of `I`, in any universe, pulls total
sections over `Z` back to total sections over `X`, and sends slices over vertices to slices.
The map into the relative nerve of a pulled back section is the composite with `f`.

## Main definitions

* `Canon.RelativeExtension.Span.overPull`
* `Canon.RelativeExtension.PartialSection.pullTotal`
* `Canon.RelativeExtension.Span.slicePull`

## Main results

* `Canon.RelativeExtension.Span.sliceCocone_pull`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open SSet.overVertex (collapseMap)

universe u

namespace Canon.RelativeExtension

namespace Span

variable {I : Type} [SmallCategory I] {X Z : SSet.{u}} (f : X ⟶ Z)
  (r : Z ⟶ SSet.uliftFunctor.{u, 0}.obj (nerve I))

/-- The image of a simplex over an object along a map over the nerve. -/
def overPull (c : I) : (over (f ≫ r) c : SSet.{u}) ⟶ over r c where
  app m := ↾fun (x : (over (f ≫ r) c : SSet.{u}).obj m) ↦
    (⟨(f.app m (under x), x.1.2), x.2⟩ : (over r c : SSet.{u}).obj m)
  naturality m m' g := ConcreteCategory.hom_ext _ _
    fun (x : (over (f ≫ r) c : SSet.{u}).obj m) ↦ by
      apply Subtype.ext
      apply Prod.ext
      · exact NatTrans.naturality_apply f g (under x)
      · rfl

end Span

namespace PartialSection

open Span

variable {I : Type} [SmallCategory I] {X Z : SSet.{u}}
  {r : Z ⟶ SSet.uliftFunctor.{u, 0}.obj (nerve I)} {F : I ⥤ SSet.{u}}

/-- A total section pulled back along a map over the nerve. -/
def pullTotal (Φ : PartialSection r F fun {_} _ ↦ True) (f : X ⟶ Z) :
    PartialSection (f ≫ r) F fun {_} _ ↦ True where
  val c {_} x _ := Φ.val c ((overPull f r c).app _ x) trivial
  val_map g x _ _ :=
    (Φ.val_congr (NatTrans.naturality_apply (overPull f r _) g x) _ trivial).trans
      (Φ.val_map g _ trivial trivial)
  val_push {c _} a {m} x _ := Φ.val_push a ((overPull f r c).app m x) trivial

end PartialSection

namespace Span

variable {I : Type} [SmallCategory I] {X Z : SSet.{u}} (f : X ⟶ Z)
  {r : Z ⟶ SSet.uliftFunctor.{u, 0}.obj (nerve I)} {F : I ⥤ SSet.{u}}
  (P : X _⦋0⦌ → Prop) (Q : Z _⦋0⦌ → Prop) (x : X _⦋0⦌)

/-- The map of slices along a map over the nerve which keeps the properties of the vertices of
the slice. -/
def slicePull
    (hPQ : ∀ v : (slice P x : SSet.{u}) _⦋0⦌,
      Q (f.app _ ((SSet.overVertex.forget x).app _ v.1))) :
    (slice P x : SSet.{u}) ⟶ slice Q (f.app _ x) where
  app a := ↾fun σ ↦ ⟨⟨f.app _ σ.1.1,
      (NatTrans.naturality_apply f _ σ.1.1).symm.trans (congrArg (f.app _) σ.1.2)⟩, fun i ↦ by
    refine (congrArg Q ?_).mpr
      (hPQ ((slice P x : SSet.{u}).map (SimplexCategory.const ⦋0⦌ a.unop i).op σ))
    show Z.map _ (Z.map _ (f.app _ σ.1.1)) = f.app _ (X.map _ (X.map _ σ.1.1))
    simp only [NatTrans.naturality_apply]⟩
  naturality _ _ g := ConcreteCategory.hom_ext _ _ fun σ ↦ Subtype.ext (Subtype.ext
    (NatTrans.naturality_apply f _ σ.1.1))

variable {f} {P Q} {x} {c : I} (h : vertexObj (f ≫ r) x ⟶ c)

/-- The cocone on a part of a slice is that on its image. -/
theorem sliceCocone_pull {K : SSet.{u}} (T : K ⟶ slice P x) (θ : K ⟶ slice Q (f.app _ x))
    (hθ : ∀ (m : SimplexCategoryᵒᵖ) (σ : K.obj m),
      f.app _ (T.app m σ).1.1 = (θ.app m σ).1.1)
    (Φ : PartialSection (f ≫ r) F fun {_} _ ↦ True)
    (Φ' : PartialSection r F fun {_} _ ↦ True)
    (hval : ∀ (m : SimplexCategoryᵒᵖ) (q : (K ⊗ Δ[1]).obj m),
      Φ.val c ((sliceCylinder _ h).app m (T.app m q.1, q.2)) trivial =
        Φ'.val c ((overPull f r c).app m ((sliceCylinder _ h).app m (T.app m q.1, q.2))) trivial) :
    T ▷ Δ[1] ≫ sliceCocone _ Φ x h =
      θ ▷ Δ[1] ≫ sliceCocone r Φ' (f.app _ x) h := by
  refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun q ↦ ?_)
  refine (hval m q).trans (Φ'.val_congr ?_ _ _)
  refine (NatTrans.naturality_apply (overPull f r c)
    (collapseMap m.unop (SSet.stdSimplex.objEquiv q.2)).op _).trans
      (congrArg ((over r c : SSet.{u}).map _) ?_)
  have key : ∀ (τ : (slice Q (f.app _ x) : SSet.{u}).obj m),
      f.app _ (T.app m q.1).1.1 = τ.1.1 →
        (overPull f r c).app _ (extendOver (f ≫ r) h (T.app m q.1)) =
          extendOver r (x := f.app _ x) h τ := by
    rintro ⟨⟨τ, _⟩, _⟩ e
    obtain rfl : f.app _ (T.app m q.1).1.1 = τ := e
    rfl
  exact key _ (hθ m q.1)

end Span

end Canon.RelativeExtension
