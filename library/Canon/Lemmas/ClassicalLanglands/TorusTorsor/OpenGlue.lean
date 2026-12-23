import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Gluing morphisms over a base along opens

For a scheme `W` over `B` covered by opens `U i`, morphisms over `B` out of `W` correspond to
compatible families of morphisms out of the `U i`.

## Main results

* `AlgebraicGeometry.existsUnique_openOver_glue`: the gluing.
* `AlgebraicGeometry.openOver_lift`: factoring a morphism through an open subscheme.
-/

universe u

open CategoryTheory Limits TopologicalSpace

noncomputable section

namespace AlgebraicGeometry

variable {B : Scheme.{u}} {W Y : Over B} {ι : Type*} (U : ι → W.left.Opens)

/-- An open subscheme of a scheme over `B`, as a scheme over `B`. -/
abbrev openOver (V : W.left.Opens) : Over B :=
  Over.mk (V.ι ≫ W.hom)

/-- The inclusion of an open subscheme over `B`. -/
abbrev openι (V : W.left.Opens) : openOver V ⟶ W :=
  Over.homMk V.ι rfl

/-- A morphism landing in an open subset factors uniquely through the open subscheme. -/
theorem openOver_lift {Z : Over B} (V : W.left.Opens) (p : Z ⟶ W)
    (h : Set.range p.left ⊆ (V : Set W.left)) : ∃! q : Z ⟶ openOver V, q ≫ openι V = p := by
  have h' : Set.range p.left ⊆ Set.range V.ι := by rwa [Scheme.Opens.range_ι]
  have hq : IsOpenImmersion.lift V.ι p.left h' ≫ V.ι = p.left := IsOpenImmersion.lift_fac _ _ _
  refine ⟨Over.homMk (IsOpenImmersion.lift V.ι p.left h') ?_, Over.OverMorphism.ext hq,
    fun q' hq' ↦ Over.OverMorphism.ext ((cancel_mono V.ι).1 ?_)⟩
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ W.hom) hq).trans (Over.w p))
  · exact (congrArg (fun f ↦ f.left) hq').trans hq.symm

/-- Two morphisms into an open subscheme that agree in the scheme are equal. -/
theorem openι_cancel {Z : Over B} {V : W.left.Opens} {a b : Z ⟶ openOver V}
    (h : a ≫ openι V = b ≫ openι V) : a = b :=
  Over.OverMorphism.ext ((cancel_mono V.ι).1 (congrArg (fun f ↦ f.left) h))

variable {U}

/-- Morphisms out of a scheme over `B` that agree on an open cover are equal. -/
theorem openOver_hom_ext (hU : IsOpenCover U) {f g : W ⟶ Y}
    (h : ∀ i, openι (U i) ≫ f = openι (U i) ≫ g) : f = g :=
  Over.OverMorphism.ext <| Scheme.Cover.hom_ext (W.left.openCoverOfIsOpenCover U hU) _ _
    fun i ↦ congrArg (fun f ↦ f.left) (h i)

/-- **Gluing**: compatible morphisms out of the members of an open cover come from a unique
morphism. -/
theorem existsUnique_openOver_glue (hU : IsOpenCover U) (m : ∀ i, openOver (U i) ⟶ Y)
    (hm : ∀ (i j) (Z : Over B) (a : Z ⟶ openOver (U i)) (b : Z ⟶ openOver (U j)),
      a ≫ openι (U i) = b ≫ openι (U j) → a ≫ m i = b ≫ m j) :
    ∃! f : W ⟶ Y, ∀ i, openι (U i) ≫ f = m i := by
  let 𝒰 := W.left.openCoverOfIsOpenCover U hU
  have hc : ∀ i j, pullback.fst (𝒰.f i) (𝒰.f j) ≫ (m i).left =
      pullback.snd (𝒰.f i) (𝒰.f j) ≫ (m j).left := fun i j ↦ by
    let Z : Over B := Over.mk (pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i ≫ W.hom)
    let a : Z ⟶ openOver (U i) := Over.homMk (pullback.fst (𝒰.f i) (𝒰.f j)) rfl
    let b : Z ⟶ openOver (U j) := Over.homMk (pullback.snd (𝒰.f i) (𝒰.f j)) (by
      change pullback.snd (𝒰.f i) (𝒰.f j) ≫ 𝒰.f j ≫ W.hom = _
      rw [← pullback.condition_assoc]
      rfl)
    exact congrArg (fun f ↦ f.left) (hm i j Z a b (Over.OverMorphism.ext pullback.condition))
  let f : W.left ⟶ Y.left := 𝒰.glueMorphisms (fun i ↦ (m i).left) hc
  have hf : ∀ i, (U i).ι ≫ f = (m i).left := fun i ↦ 𝒰.ι_glueMorphisms _ hc i
  have hw : f ≫ Y.hom = W.hom := Scheme.Cover.hom_ext 𝒰 _ _ fun i ↦ by
    refine (Category.assoc _ _ _).symm.trans ?_
    exact (congrArg (· ≫ Y.hom) (hf i)).trans (Over.w (m i))
  refine ⟨Over.homMk f hw, fun i ↦ Over.OverMorphism.ext (hf i), fun g hg ↦ ?_⟩
  exact openOver_hom_ext hU fun i ↦ (hg i).trans (Over.OverMorphism.ext (hf i).symm)

end AlgebraicGeometry
