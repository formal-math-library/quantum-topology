import Canon.FactorizationHomology.ChiralHomology
import Canon.Lemmas.InfinityCat.UnderlyingMap

/-!
# Chiral homology functors from maps of families

A map `F : FrOp n ⟶ V` over the nerve of pointed finite sets restricts to a map of underlying
∞-categories.  This file says when the restriction is topological chiral homology as a functor,
in terms of the cocones that `F` makes on the cubes over the framed manifolds.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace FactorizationHomology

variable {n : ℕ} {V : SSet.{w}} {q : V ⟶ NFin.{w}}

/-- For a map `F` over the nerve of pointed finite sets, the cocone of its restriction to
underlying ∞-categories on the cubes over `G` is a colimit cocone exactly when `F` makes a
colimit cocone in the underlying ∞-category with vertex the value of `F` at `G`. -/
theorem isColimitCocone_cubesCocone_underlyingMap_iff {F : FrOp.{w} n ⟶ V}
    (hF : F ≫ q = FrOp.proj n) (G : FramedManifold n) :
    IsColimitCocone (IsChiralHomology.cubesCocone G ≫ underlyingMap F hF)
        ((underlyingMap F hF).app _ (IsChiralHomology.pieceVertex (Sum.inr G))) ↔
      ∃ (h : (IsChiralHomology.cubesOver.{w} G : SSet.{w}) ⊗ Δ[1] ⟶ (underlying q : SSet.{w}))
        (x : (underlying q : SSet.{w}) _⦋0⦌),
        h ≫ (underlying q).ι =
            IsChiralHomology.cubesCocone G ≫ (underlying (FrOp.proj n)).ι ≫ F ∧
          x.1 = F.app _ (FrOp.vertex (FrFam.single (Sum.inr G))) ∧ IsColimitCocone h x := by
  constructor
  · exact fun h => ⟨_, _, by rw [Category.assoc, underlyingMap_ι], rfl, h⟩
  · rintro ⟨h, x, hh, hx, hc⟩
    obtain rfl : h = IsChiralHomology.cubesCocone G ≫ underlyingMap F hF := by
      rw [← cancel_mono (underlying q).ι, hh, Category.assoc, underlyingMap_ι]
    obtain rfl : x = (underlyingMap F hF).app _ (IsChiralHomology.pieceVertex (Sum.inr G)) :=
      Subtype.ext hx
    exact hc

/-- The restriction of a map `F` over the nerve of pointed finite sets is topological chiral
homology with coefficients in the restriction of `F` to the families of cubes exactly when that
restriction is an algebra and `F` makes a colimit cocone on the cubes over every manifold. -/
theorem isChiralHomologyFunctor_underlyingMap_iff {F : FrOp.{w} n ⟶ V}
    (hF : F ≫ q = FrOp.proj n) :
    IsChiralHomologyFunctor q ((cubeFamilies n).ι ≫ F) (underlyingMap F hF) ↔
      InfinityCat.IsSymmetricMonoidal q ∧
        IsSymMonFunctor (cubeFamilies.proj n) q ((cubeFamilies n).ι ≫ F) ∧
        ∀ G : FramedManifold n,
          ∃ (h : (IsChiralHomology.cubesOver.{w} G : SSet.{w}) ⊗ Δ[1] ⟶
              (underlying q : SSet.{w})) (x : (underlying q : SSet.{w}) _⦋0⦌),
            h ≫ (underlying q).ι =
                IsChiralHomology.cubesCocone G ≫ (underlying (FrOp.proj n)).ι ≫ F ∧
              x.1 = F.app _ (FrOp.vertex (FrFam.single (Sum.inr G))) ∧ IsColimitCocone h x :=
  ⟨fun h => ⟨h.1, h.2.1, fun G =>
      (isColimitCocone_cubesCocone_underlyingMap_iff hF G).1 (h.2.2.2 G)⟩,
    fun h => ⟨h.1, h.2.1, by rw [underlyingMap_ι]; rfl, fun G =>
      (isColimitCocone_cubesCocone_underlyingMap_iff hF G).2 (h.2.2 G)⟩⟩

/-- A map of underlying ∞-categories that agrees with `F` is the restriction of `F`. -/
theorem eq_underlyingMap {F : FrOp.{w} n ⟶ V} (hF : F ≫ q = FrOp.proj n)
    {F₁ : (underlying (FrOp.proj.{w} n) : SSet.{w}) ⟶ (underlying q : SSet.{w})}
    (h : F₁ ≫ (underlying q).ι = (underlying (FrOp.proj n)).ι ≫ F) :
    F₁ = underlyingMap F hF := by
  rw [← cancel_mono (underlying q).ι, h, underlyingMap_ι]

/-- A symmetric monoidal map of families restricts to topological chiral homology as a functor
exactly when it is an algebra on the families of cubes and makes a colimit cocone on the cubes
over every framed manifold. -/
theorem isSymMonFunctor_and_isChiralHomologyFunctor_iff {F : FrOp.{w} n ⟶ V} :
    (IsSymMonFunctor (FrOp.proj n) q F ∧
      ∃ F₁ : (underlying (FrOp.proj.{w} n) : SSet.{w}) ⟶ (underlying q : SSet.{w}),
        F₁ ≫ (underlying q).ι = (underlying (FrOp.proj n)).ι ≫ F ∧
          IsChiralHomologyFunctor q ((cubeFamilies n).ι ≫ F) F₁) ↔
      InfinityCat.IsSymmetricMonoidal q ∧ IsSymMonFunctor (FrOp.proj n) q F ∧
        IsSymMonFunctor (cubeFamilies.proj n) q ((cubeFamilies n).ι ≫ F) ∧
        ∀ G : FramedManifold n,
          ∃ (h : (IsChiralHomology.cubesOver.{w} G : SSet.{w}) ⊗ Δ[1] ⟶
              (underlying q : SSet.{w})) (x : (underlying q : SSet.{w}) _⦋0⦌),
            h ≫ (underlying q).ι =
                IsChiralHomology.cubesCocone G ≫ (underlying (FrOp.proj n)).ι ≫ F ∧
              x.1 = F.app _ (FrOp.vertex (FrFam.single (Sum.inr G))) ∧ IsColimitCocone h x := by
  constructor
  · rintro ⟨hF, F₁, hF₁, h⟩
    obtain rfl := eq_underlyingMap hF.1 hF₁
    obtain ⟨h1, h2, h3⟩ := (isChiralHomologyFunctor_underlyingMap_iff hF.1).1 h
    exact ⟨h1, hF, h2, h3⟩
  · exact fun h => ⟨h.2.1, _, underlyingMap_ι F h.2.1.1,
      (isChiralHomologyFunctor_underlyingMap_iff h.2.1.1).2 ⟨h.1, h.2.2.1, h.2.2.2⟩⟩

end FactorizationHomology
