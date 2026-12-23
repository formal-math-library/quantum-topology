/-
The cobar construction keeps inclusions of path components.
-/
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.InjectiveReplacement
import Canon.Lemmas.CobordismLow.DimensionOne.ComponentInclusion
import Canon.Lemmas.HigherCat.PathSpace

/-!
# Inclusions of components between injective replacements

A map of diagrams that is levelwise the inclusion of a union of path components induces such a map
on cobar constructions: a family of prisms lies in the image as soon as one of its vertices does,
every prism being determined by its factorisation.

## Main results

* `FusionFieldTheory.isComponentInclusion_replacementMap`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open Canon.InjectiveReplacement CobordismLow.DualLink HigherCat

namespace FusionFieldTheory

variable {J : Type} [SmallCategory J] {Y Z : J ⥤ SSet.{u}} {F : Y ⟶ Z}

/-- **The cobar construction keeps inclusions of components.** -/
theorem isComponentInclusion_replacementMap (hF : ∀ j, IsComponentInclusion (F.app j)) (j : J) :
    IsComponentInclusion ((Canon.InjectiveReplacement.map F).app j) where
  injective l y y' h := Family.ext' fun m σ a => by
    have := (hF σ.right).mono
    exact (cancel_mono (F.app σ.right)).1
      (congrArg (fun z : Family Z j _ => z.app σ a) h)
  mem_range := by
    rintro l (s : Family Z j (SSet.stdSimplex.obj ⦋l⦌)) v ⟨y, hy⟩
    have hprism : ∀ ⦃m : ℕ⦄ (σ : ComposableArrows J m) (a : j ⟶ σ.left),
        ∃ k : (Δ[l] : SSet.{u}) ⊗ (Δ[m] : SSet.{u}) ⟶ Y.obj σ.right,
          k ≫ F.app σ.right = s.app σ a := fun m σ a => by
      refine (hF σ.right).exists_lift _ fun ⟨t, w⟩ => ?_
      obtain ⟨θ, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective t
      -- the simplex at the vertex `w` of the string
      let e : (Δ[l] : SSet.{u}) ⟶ Δ[l] ⊗ Δ[m] := lift (𝟙 _) (SSet.const w)
      let S : (Z.obj σ.right) _⦋l⦌ := SSet.yonedaEquiv (e ≫ s.app σ a)
      have hvert : ∀ φ : (⦋0⦌ : SimplexCategory) ⟶ ⦋l⦌, (Z.obj σ.right).map φ.op S =
          (s.app σ a).app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm φ, w) := fun φ => by
        refine (NatTrans.naturality_apply (e ≫ s.app σ a) φ.op
          (SSet.stdSimplex.objEquiv.symm (𝟙 _))).symm.trans ?_
        refine congrArg ((s.app σ a).app (op ⦋0⦌)) (Prod.ext ?_ ?_)
        · exact SSet.stdSimplex.objEquiv.injective (Category.comp_id φ)
        · exact const_app_vertex (K := (Δ[l] : SSet.{u})) w (SSet.stdSimplex.objEquiv.symm φ)
      obtain ⟨x, hx⟩ : S ∈ Set.range ((F.app σ.right).app (op ⦋l⦌)) := by
        refine (hF σ.right).mem_range S v ?_
        rw [hvert v]
        refine ⟨(y.app σ a).app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 _), w), ?_⟩
        refine (congrArg (fun z : Family Z j _ => (z.app σ a).app (op ⦋0⦌)
          (SSet.stdSimplex.objEquiv.symm (𝟙 _), w)) hy).trans ?_
        exact congrArg ((s.app σ a).app (op ⦋0⦌))
          (Prod.ext (SSet.stdSimplex.objEquiv.injective (Category.id_comp v)) rfl)
      exact ⟨(Y.obj σ.right).map θ.op x, (NatTrans.naturality_apply _ _ _).trans
        ((congrArg _ hx).trans (hvert θ))⟩
    choose k hk using hprism
    refine ⟨(⟨fun m σ a => k σ a, fun m N σ a θ => ?_⟩ : Family Y j _),
      Family.ext' fun m σ a => hk σ a⟩
    have := (hF σ.right).mono
    rw [← cancel_mono (F.app σ.right), Category.assoc, hk, Category.assoc, F.naturality,
      reassoc_of% hk]
    exact s.app_restrict σ a θ

end FusionFieldTheory
