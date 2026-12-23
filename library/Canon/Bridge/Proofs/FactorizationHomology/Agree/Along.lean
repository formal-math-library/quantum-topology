import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.OfNerveSection

/-!
# Partial sections along a map over the nerve

A map of simplicial sets over the nerve of a category carries simplices over an object to such
simplices, so slices over vertices map to slices, and the diagrams and cocones on these slices
are compatible.

## Main definitions

* `Canon.RelativeExtension.overAlong`
* `Canon.RelativeExtension.sliceAlong`

## Main results

* `Canon.RelativeExtension.sliceCocone_along`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open SSet.overVertex (initialFace collapseMap extendLast)

universe u

namespace Canon.RelativeExtension

variable {I : Type} [SmallCategory I] {X₀ Z₀ : SSet.{0}} (f : X₀ ⟶ Z₀) (r : Z₀ ⟶ nerve I)
  {F : I ⥤ SSet.{u}}

/-- The image of a simplex over an object along a map over the nerve. -/
def overAlong (c : I) :
    (over (upMap.{u} (f ≫ r)) c : SSet.{u}) ⟶ over (upMap.{u} r) c where
  app m := ↾fun (x : (over (upMap.{u} (f ≫ r)) c : SSet.{u}).obj m) ↦
    (⟨(⟨f.app m (under x).down⟩, x.1.2), x.2⟩ : (over (upMap.{u} r) c : SSet.{u}).obj m)
  naturality m m' g := ConcreteCategory.hom_ext _ _
    fun (x : (over (upMap.{u} (f ≫ r)) c : SSet.{u}).obj m) ↦ by
      apply Subtype.ext
      apply Prod.ext
      · show (ULift.up (f.app m' (X₀.map g (under x).down)) : ULift.{u} (Z₀.obj m')) =
          ULift.up (Z₀.map g (f.app m (under x).down))
        exact congrArg ULift.up (NatTrans.naturality_apply f g (under x).down)
      · rfl

theorem overAlong_mk {c : I} {m : SimplexCategoryᵒᵖ}
    (σ : (SSet.uliftFunctor.{u, 0}.obj X₀).obj m)
    (φ : (baseChain (upMap.{u} (f ≫ r)) σ).obj (Fin.last m.unop.len) ⟶ c) :
    (overAlong f r c).app m (mk (upMap.{u} (f ≫ r)) σ φ) =
      mk (upMap.{u} r) (m := m) ⟨f.app m σ.down⟩ φ :=
  rfl

variable (P : (SSet.uliftFunctor.{u, 0}.obj X₀) _⦋0⦌ → Prop)
  (Q : (SSet.uliftFunctor.{u, 0}.obj Z₀) _⦋0⦌ → Prop)
  (x : (SSet.uliftFunctor.{u, 0}.obj X₀) _⦋0⦌)

/-- The map of slices along a map over the nerve which keeps the properties of the vertices of
the slice. -/
def sliceAlong
    (hPQ : ∀ v : (slice P x : SSet.{u}) _⦋0⦌,
      Q ⟨f.app _ ((SSet.overVertex.forget x).app _ v.1).down⟩) :
    (slice P x : SSet.{u}) ⟶ slice Q ⟨f.app _ x.down⟩ where
  app a := ↾fun σ ↦ ⟨⟨⟨f.app _ σ.1.1.down⟩, ULift.ext _ _
      ((NatTrans.naturality_apply f _ σ.1.1.down).symm.trans
        (congrArg (fun z ↦ f.app _ z.down) σ.1.2))⟩, fun i ↦ by
    refine (congrArg Q (ULift.ext _ _ ?_)).mpr
      (hPQ ((slice P x : SSet.{u}).map (SimplexCategory.const ⦋0⦌ a.unop i).op σ))
    show Z₀.map _ (Z₀.map _ (f.app _ σ.1.1.down)) = f.app _ (X₀.map _ (X₀.map _ σ.1.1.down))
    simp only [NatTrans.naturality_apply]⟩
  naturality _ _ g := ConcreteCategory.hom_ext _ _ fun σ ↦ Subtype.ext (Subtype.ext
    (ULift.ext _ _ (NatTrans.naturality_apply f _ σ.1.1.down)))

variable {P Q x} {f r} {c : I}
  (hPQ : ∀ v : (slice P x : SSet.{u}) _⦋0⦌,
    Q ⟨f.app _ ((SSet.overVertex.forget x).app _ v.1).down⟩)
  (h : vertexObj (upMap.{u} (f ≫ r)) x ⟶ c)

omit hPQ in
/-- The cocone on a part of the slice is that on its image. -/
theorem sliceCocone_along {K : SSet.{u}} (T : K ⟶ slice P x)
    (θ : K ⟶ slice Q ⟨f.app _ x.down⟩)
    (hθ : ∀ (m : SimplexCategoryᵒᵖ) (σ : K.obj m),
      f.app _ (T.app m σ).1.1.down = (θ.app m σ).1.1.down)
    (Φ : PartialSection (upMap.{u} (f ≫ r)) F fun {_} _ ↦ True)
    (Φ' : PartialSection (upMap.{u} r) F fun {_} _ ↦ True)
    (hval : ∀ (m : SimplexCategoryᵒᵖ) (q : (K ⊗ Δ[1]).obj m),
      Φ.val c ((sliceCylinder _ h).app m (T.app m q.1, q.2)) trivial =
        Φ'.val c ((overAlong f r c).app m ((sliceCylinder _ h).app m (T.app m q.1, q.2))) trivial) :
    T ▷ Δ[1] ≫ sliceCocone _ Φ x h =
      θ ▷ Δ[1] ≫ sliceCocone (upMap.{u} r) Φ' ⟨f.app _ x.down⟩ h := by
  refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun q ↦ ?_)
  refine (hval m q).trans (Φ'.val_congr ?_ _ _)
  refine (NatTrans.naturality_apply (overAlong f r c)
    (collapseMap m.unop (SSet.stdSimplex.objEquiv q.2)).op _).trans
      (congrArg ((over (upMap.{u} r) c : SSet.{u}).map _) ?_)
  have key : ∀ (τ : (slice Q ⟨f.app _ x.down⟩ : SSet.{u}).obj m),
      f.app _ (T.app m q.1).1.1.down = τ.1.1.down →
        (overAlong f r c).app _ (extendOver (upMap.{u} (f ≫ r)) h (T.app m q.1)) =
          extendOver (upMap.{u} r) (x := ⟨f.app _ x.down⟩) h τ := by
    rintro ⟨⟨⟨τ⟩, _⟩, _⟩ e
    obtain rfl : f.app _ (T.app m q.1).1.1.down = τ := e
    rfl
  exact key _ (hθ m q.1)

end Canon.RelativeExtension
