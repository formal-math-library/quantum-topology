import Canon.InfinityCat.Adjunction
import Canon.InfinityCat.MultilinearTransformation
import Canon.LanglandsStatement.Hecke.Twist

/-!
# Hecke functors

Let `h`, `h'` and `r` be the maps of the Hecke stack over a prestack `T` of tuples of points.  The
Hecke functor of a half-twisted D-module `M` on the target of `r` takes a sheaf `F` to the
push-forward `h'_!` of `h^*F ⊗ r^*M`, where `h'_!` is left adjoint to pullback along `h'`.  For a
family of pairs `(M, F)` the values are recorded by the transformation from the pairs
`(h^*F, r^*M)` to the pullbacks of the values along `h'` that corresponds to them.

## Main definitions

* `LanglandsStatement.IsHeckeTransform`: a family of sheaves with such a transformation consists of
  the values of the Hecke functors.
-/

noncomputable section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  Opposite ClassicalLanglands DerivedGeometry SSet InfinityCat

namespace LanglandsStatement

variable {k : CommRingCat.{u}} [Algebra ℚ k] {X G : Over (Spec k)} [GrpObj G]
  [IsSeparated X.hom] {ι : Type u} [Fintype ι] (L : StackLine (bunStack X G))
  {H : ClassicalPrestack k} (ρ : StackLine H)
  (r : (heckeStack X G ι).toBasedCategory ⥤ᵇ H.toBasedCategory) {T : ClassicalPrestack k}
  (g : T.toBasedCategory ⥤ᵇ (pointsStack X ι).toBasedCategory)
  (φ : StackLine.Iso ((L.pullback (heckeSource X G ι)).tensor (ρ.pullback r))
    (L.pullback (heckeModified X G ι)))
  {K : SSet.{u + 1}}

/-- The two factors of the kernel formula: the pullback of the sheaf along `h` and that of the
kernel along `r`. -/
abbrev heckeFactors (M : K ⟶ halfTwisted ρ) (F : K ⟶ halfTwistedProd L T) :
    Fin 2 → (K ⟶ (Prestack.QCoh (heckeGerbe L ρ r g).deRham : SSet.{u + 1})) :=
  ![F ≫ (halfTwistedProd L T).ι ≫ ClassicalPrestack.dmodPullback (heckeGerbeSource L ρ r g),
    M ≫ (halfTwisted ρ).ι ≫ ClassicalPrestack.dmodPullback (heckeGerbeLocal L ρ r g)]

/-- The sheaves `N` with the transformation `u` are *the values of the Hecke functors* of the
kernels `M` at the sheaves `F`: pullback along `h'` of half-twisted D-modules has a left adjoint
`l`, and `N` is `l (h^*F ⊗ r^*M)`, naturally, with `u` the transformation from the pair to the
pullback of `N` that corresponds to this identification.

See more: gaitsgory-outline-gl2 p.34 ; glc-i-construction-functor p.10
Convention: said of families over a simplicial set `K`, so of the functor of both variables when `K` is a product; the tensor product is that of D-modules on the gerbe of pairs of roots over the Hecke stack, given by a tuple with its projections. -/
def IsHeckeTransform (M : K ⟶ halfTwisted ρ) (F N : K ⟶ halfTwistedProd L T)
    (x : K ⟶ (Prestack.QCohTensor (heckeGerbe L ρ r g).deRham : SSet.{u + 1}))
    (pr : Fin 2 → (K ⊗ Δ[1] ⟶ (Prestack.QCohTensor (heckeGerbe L ρ r g).deRham : SSet.{u + 1})))
    (u : K ⊗ Δ[1] ⟶ (Prestack.QCohTensor (heckeGerbe L ρ r g).deRham : SSet.{u + 1})) : Prop :=
  ∃ (hC : Quasicategory (heckeTwisted L ρ r g : SSet.{u + 1}))
    (hB : Quasicategory (halfTwistedProd L T : SSet.{u + 1}))
    (l : (⟨_, hC⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hB⟩)
    (adj : Adjunction l (ObjectProperty.homMk (heckePullback L ρ r g φ)))
    (P : K ⟶ (heckeTwisted L ρ r g : SSet.{u + 1}))
    (t : K ⊗ Δ[1] ⟶ (Prestack.QCohTensor (heckeGerbe L ρ r g).deRham : SSet.{u + 1}))
    (γ : K ⊗ Δ[1] ⟶ (halfTwistedProd L T : SSet.{u + 1}))
    (η : K ⊗ Δ[1] ⟶ (heckeTwisted L ρ r g : SSet.{u + 1})),
    IsPointwiseTensorOf (Prestack.qcohProj (heckeGerbe L ρ r g).deRham) (heckeFactors L ρ r g M F)
        x pr (P ≫ (heckeTwisted L ρ r g).ι) t ∧
      ι₀ ≫ γ = P ≫ l.hom ∧ ι₁ ≫ γ = N ∧ IsInvertibleTransformation γ ∧
      IsCompositeTransformation ((P ▷ Δ[1]) ≫ adj.unit) (γ ≫ heckePullback L ρ r g φ) η ∧
      IsCompositeTransformation t
        (η ≫ (heckeTwisted L ρ r g).ι ≫
          (Prestack.QCoh (heckeGerbe L ρ r g).deRham).ι) u

end LanglandsStatement

end
