import Canon.AlgebraicGeometry.AffineGrassmannian.Schubert
import Canon.AlgebraicGeometry.Group.Action.Interpolation

noncomputable section

universe u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry

variable {k : Type u} [CommRing k]

/-- The base change `X_S = X ×_{𝔸¹} S` of the family of hyperbolas `X → 𝔸¹`,
`(τ₁, τ₂) ↦ τ₁τ₂`, along a space `f : S → 𝔸¹` over `𝔸¹`: its `R`-points are the pairs
`(τ, s) ∈ X(R) × S(R)` with `τ₁τ₂ = f(s)`, Mathlib's explicit pullback of types.
See more: drinfeld-gaitsgory-braden, §2.1.2, equation (2.2).
Catalogue: rt-not-base-change-x-s-hyperbola-family. -/
def hyperbolaBaseChange (S : CommAlgCat.{u} k ⥤ Type u) (f : S ⟶ forget (CommAlgCat.{u} k)) :
    CommAlgCat.{u} k ⥤ Type u where
  obj R := Types.PullbackObj (hyperbolaFamilyProj.app R) (f.app R)
  map φ := ↾fun p => ⟨(hyperbolaFamily.map φ p.1.1, S.map φ p.1.2), by
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply, p.2]⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun p => by
    refine Subtype.ext (Prod.ext ?_ ?_)
    exacts [hyperbolaFamily.map_id_apply _ p.1.1, S.map_id_apply _ p.1.2]
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun p =>
    Subtype.ext (Prod.ext (hyperbolaFamily.map_comp_apply _ _ p.1.1) (S.map_comp_apply _ _ p.1.2))

/-- The projection `X_S ⟶ X` of the base change `X_S = X ×_{𝔸¹} S`, `(τ, s) ↦ τ`.
See more: drinfeld-gaitsgory-braden, §2.1.2, equation (2.2).
Catalogue: rt-not-base-change-x-s-hyperbola-family. -/
def hyperbolaBaseChange.fst (S : CommAlgCat.{u} k ⥤ Type u) (f : S ⟶ forget (CommAlgCat.{u} k)) :
    hyperbolaBaseChange S f ⟶ hyperbolaFamily where
  app _ := ↾fun p => p.1.1

/-- The projection `X_S ⟶ S` of the base change `X_S = X ×_{𝔸¹} S`, `(τ, s) ↦ s`: `X_S` as a
space over `S`.
See more: drinfeld-gaitsgory-braden, §2.1.2, equation (2.2).
Catalogue: rt-not-base-change-x-s-hyperbola-family. -/
def hyperbolaBaseChange.snd (S : CommAlgCat.{u} k ⥤ Type u) (f : S ⟶ forget (CommAlgCat.{u} k)) :
    hyperbolaBaseChange S f ⟶ S where
  app _ := ↾fun p => p.1.2

/-- `X_R = X ×_{𝔸¹} Spec R`: the base change of the family of hyperbolas along the map
`Spec R → 𝔸¹` given by `t ∈ R`; its `R'`-points are the `φ : R → R'` with `(τ₁, τ₂) ∈ R'²`,
`τ₁τ₂ = φ(t)`.
See more: drinfeld-gaitsgory-braden, §2.1.2, equation (2.2).
Catalogue: rt-not-base-change-x-s-hyperbola-family. -/
abbrev hyperbolaBaseChangeSpec (R : CommAlgCat.{u} k) (t : R) : CommAlgCat.{u} k ⥤ Type u :=
  hyperbolaBaseChange (coyoneda.obj (op R)) (coyonedaEquiv.symm t)

/-- The canonical section `σ₁ : 𝔸¹ → X` of the family of hyperbolas, `σ₁(t) = (1, t)`.
See more: drinfeld-gaitsgory-braden, §2.1.3(i), equation (2.3).
Catalogue: rt-not-canonical-sections-1-2-x-1. -/
def hyperbolaSection₁ : forget (CommAlgCat.{u} k) ⟶ hyperbolaFamily (k := k) where
  app _ := ↾fun t => ((1, t) : _ × _)
  naturality _ _ φ := by
    ext t <;> first | rfl | simp only [TypeCat.Fun.toFun_apply, comp_apply, TypeCat.hom_ofHom,
      TypeCat.Fun.coe_mk, map_one]

/-- The canonical section `σ₂ : 𝔸¹ → X` of the family of hyperbolas, `σ₂(t) = (t, 1)`.
See more: drinfeld-gaitsgory-braden, §2.1.3(i), equation (2.3).
Catalogue: rt-not-canonical-sections-1-2-x-1. -/
def hyperbolaSection₂ : forget (CommAlgCat.{u} k) ⟶ hyperbolaFamily (k := k) where
  app _ := ↾fun t => ((t, 1) : _ × _)
  naturality _ _ φ := by
    ext t <;> first | rfl | simp only [TypeCat.Fun.toFun_apply, comp_apply, TypeCat.hom_ofHom,
      TypeCat.Fun.coe_mk, map_one]

namespace AffineGrassmannian

open HopfAlgebra

variable (k) (H : Type*) [CommRing H] [HopfAlgebra k H]
  {HN HNm : Type*} [CommRing HN] [HopfAlgebra k HN] [CommRing HNm] [HopfAlgebra k HNm]

/-- The zastava space `Z^{λ−µ} = S_λ ∩ S⁻_µ ⊆ Gr_G(k)`: the intersection of the semi-infinite
orbit `S_λ = N(k((t))) · t^λ` with the opposite semi-infinite orbit `S⁻_µ = N⁻(k((t))) · t^µ`,
for subgroups `N, N⁻ → G` given by bialgebra maps `qN : H → H_N`, `qNm : H → H_{N⁻}` (for the
source the unipotent radicals of opposite Borels) and cocharacters `λ, µ`.
See more: zhu-intro-affine-grassmannians, Remark 5.3.12(ii), p. 67.
Catalogue: rt-def-zastava-space-3. -/
def zastavaSpace (qN : H →ₐc[k] HN) (qNm : H →ₐc[k] HNm)
    (lam mu : H →ₐc[k] LaurentPolynomial k) : Set (AffineGrassmannian k H k) :=
  (Set.range fun f : HN →ₐ[k] LaurentSeries k =>
      Points.ofAlgHom k H (f.comp (qN : H →ₐ[k] HN)) •
        (QuotientGroup.mk (tPow k H lam) : AffineGrassmannian k H k)) ∩
    Set.range fun f : HNm →ₐ[k] LaurentSeries k =>
      Points.ofAlgHom k H (f.comp (qNm : H →ₐ[k] HNm)) •
        (QuotientGroup.mk (tPow k H mu) : AffineGrassmannian k H k)

end AffineGrassmannian

end AlgebraicGeometry
