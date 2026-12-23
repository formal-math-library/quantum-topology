import Canon.Bridge.Proofs.InfinityCat.Presheaves.Smallness
import Canon.InfinityCat.OverSlice

/-!
# Fat slices have small fibres

Where prescribed vertices leave few simplices, they leave few homotopies between two maps out of a
small simplicial set.  So a fat slice over a small diagram has small fibres, and its restriction
along a map from a small simplicial set is small.

## Main results

* `InfinityCat.HasSmallSimplices.small_homotopy`: there are few homotopies with given ends.
* `InfinityCat.HasSmallSimplices.small_restricted_slice`: the restricted fat slice is small.
* `InfinityCat.small_pullback_slice_presheaves`: the case of presheaves over a presheaf.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite MonoidalClosed
  Limits SSet

universe w u

namespace InfinityCat

variable {X : SSet.{u}}

/-- If prescribed vertices leave few simplices of `X`, there are few homotopies with given ends
between maps from a small simplicial set to `X`. -/
theorem HasSmallSimplices.small_homotopy (hX : HasSmallSimplices.{w} X) {K : SSet.{u}}
    [∀ n, Small.{w} (K.obj n)] (f g : K ⟶ X) :
    Small.{w} {G : K ⊗ Δ[1] ⟶ X // ι₀ ≫ G = f ∧ ι₁ ≫ G = g} := by
  let H : SSet.{u} := (CategoryTheory.ihom K).obj X
  let v : Fin 2 → H _⦋0⦌ := ![SSet.yonedaEquiv (curry (fst K Δ[0] ≫ f)),
    SSet.yonedaEquiv (curry (fst K Δ[0] ≫ g))]
  have : Small.{w} {σ : H _⦋1⦌ // ∀ i, H.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op σ = v i} :=
    hX.ihom K (op ⦋1⦌) v
  refine small_of_injective (β := {σ : H _⦋1⦌ //
      ∀ i, H.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op σ = v i})
    (f := fun G ↦ ⟨SSet.yonedaEquiv (curry G.1), fun i ↦ ?_⟩) fun G G' hG ↦ Subtype.ext
      (curry_injective (SSet.yonedaEquiv.injective (congrArg Subtype.val hG)))
  have hi : H.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op (SSet.yonedaEquiv (curry G.1)) =
      SSet.yonedaEquiv
        (curry (K ◁ stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) ≫ G.1)) := by
    rw [curry_natural_left]
    exact yonedaEquiv_naturality _ _
  refine hi.trans ?_
  fin_cases i
  · refine congrArg (fun k ↦ SSet.yonedaEquiv (curry k)) ?_
    exact Eq.trans rfl (congrArg (fst K Δ[0] ≫ ·) G.2.1)
  · refine congrArg (fun k ↦ SSet.yonedaEquiv (curry k)) ?_
    exact Eq.trans rfl (congrArg (fst K Δ[0] ≫ ·) G.2.2)

/-- If prescribed vertices leave few simplices of `X`, the restriction of the fat slice of `X` over
a small diagram along a map from a small simplicial set is small. -/
theorem HasSmallSimplices.small_restricted_slice (hX : HasSmallSimplices.{w} X) {Y S P : SSet.{u}}
    [∀ n, Small.{w} (Y.obj n)] [∀ n, Small.{w} (S.obj n)] {t : Y ⟶ X} {τ : S ⟶ X}
    {a : P ⟶ altSliceOver t} {b : P ⟶ S} (h : IsPullback a b (altSliceOver.forget t) τ)
    (n : SimplexCategoryᵒᵖ) : Small.{w} (P.obj n) := by
  obtain ⟨n⟩ := n
  have (m : SimplexCategoryᵒᵖ) : Small.{w} ((stdSimplex.obj n ⊗ Y).obj m) := by
    have : Small.{w} ((stdSimplex.{u}.obj n).obj m) := small_map stdSimplex.objEquiv
    exact small_prod (α := (stdSimplex.{u}.obj n).obj m) (β := Y.obj m)
  let F (s : S.obj (op n)) := {G : (stdSimplex.obj n ⊗ Y) ⊗ Δ[1] ⟶ X //
    ι₀ ≫ G = fst _ Y ≫ SSet.yonedaEquiv.symm (τ.app _ s) ∧ ι₁ ≫ G = snd _ Y ≫ t}
  have (s : S.obj (op n)) : Small.{w} (F s) := hX.small_homotopy _ _
  have hab (p : P.obj (op n)) : (a.app _ p).1.2 = SSet.yonedaEquiv.symm (τ.app _ (b.app _ p)) :=
    SSet.yonedaEquiv.eq_symm_apply.2 (ConcreteCategory.congr_hom (NatTrans.congr_app h.w _) p)
  refine small_of_injective (β := Σ s, F s) (f := fun p ↦ ⟨b.app _ p, (a.app _ p).1.1,
    hab p ▸ (a.app _ p).2⟩) fun p q hpq ↦ ?_
  have hb : b.app _ p = b.app _ q := congrArg Sigma.fst hpq
  have ha : a.app _ p = a.app _ q := Subtype.ext (Prod.ext
    (congrArg (fun z : Σ s, F s ↦ z.2.1) hpq) (by rw [hab, hab, hb]))
  refine SSet.yonedaEquiv.symm.injective (h.hom_ext ?_ ?_)
  · rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, ha]
  · rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, hb]

/-- The slice of a category of presheaves on a small simplicial set over a presheaf, restricted
along a map from a small simplicial set, is small. -/
theorem small_pullback_slice_presheaves {C S : SSet.{u + 1}} [∀ n, Small.{u} (C.obj n)]
    [∀ n, Small.{u} (S.obj n)] (F : (presheaves.{u} C) _⦋0⦌) (τ : S ⟶ presheaves.{u} C)
    (n : SimplexCategoryᵒᵖ) :
    Small.{u} ((pullback (altSliceOver.forget (SSet.yonedaEquiv.symm F)) τ).obj n) := by
  have (m : SimplexCategoryᵒᵖ) : Small.{u} ((Δ[0] : SSet.{u + 1}).obj m) :=
    small_map stdSimplex.objEquiv
  exact (hasSmallSimplices_presheaves C).small_restricted_slice (.of_hasPullback _ _) n

end InfinityCat
