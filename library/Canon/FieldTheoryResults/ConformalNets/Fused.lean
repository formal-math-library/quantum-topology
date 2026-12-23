/-
Horizontal and vertical fusions of sectors with chosen identifications, and fused intertwiners.
-/
import Canon.FieldTheoryResults.ConformalNets.Composition

/-!
# Fusions of sectors with chosen identifications

A sector is a horizontal or a vertical fusion of two others up to a unitary. To say which
intertwiner between fused sectors is induced by two intertwiners, the unitary has to be kept. Here
a fusion is recorded with its Connes fusion over a given standard form and with this unitary.

## Main definitions

* `FieldTheoryResults.ConformalNets.HorizontalFusion`: a horizontal fusion with its identification.
* `FieldTheoryResults.ConformalNets.HorizontalFusion.IsFused`: fused intertwiners.
* `FieldTheoryResults.ConformalNets.VerticalFusion`: a vertical fusion with its identification.
* `FieldTheoryResults.ConformalNets.VerticalFusion.IsFused`: vertically fused intertwiners.
-/

open ConformalNet VonNeumannAlgebra

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

variable {A B C : Net}

section Horizontal

variable {D₁ E₁ : BicolouredNet A B} {D₂ E₂ : BicolouredNet B C} {F₁ F₂ : BicolouredNet A C}

/-- The sector `L` is presented as the horizontal fusion of `H` and `K`: a Connes fusion of the
two over the standard form `S` of the algebra of the gluing interval, with a unitary to `L` under
which the intervals of the circle act through the first and the second space.

See more: bdh-conformal-nets-iv p.13
Convention: horizontal fusion on objects, with the standard form given and the identification kept as data so that fused intertwiners are determined. -/
structure HorizontalFusion (S : StandardForm (B.alg gluingInterval).alg)
    (φ : BicolouredNet.Fusion D₁ D₂ F₁) (ψ : BicolouredNet.Fusion E₁ E₂ F₂)
    (H : Sector D₁ E₁) (K : Sector D₂ E₂) (L : Sector F₁ F₂) where
  /-- The Connes fusion over `S`. -/
  product : RelativeTensorProduct S H.firstBimodule K.secondBimodule
  /-- The identification with `L`. -/
  iso : product.toBimodule.space ≃ₗᵢ[ℂ] L.space
  /-- The intervals of the circle act through the two spaces. -/
  isHorizontalFusionUnitary :
    IsHorizontalFusionUnitary φ ψ L (⟨S, product⟩ : Sector.Gluing H K) iso

variable {S : StandardForm (B.alg gluingInterval).alg} {φ : BicolouredNet.Fusion D₁ D₂ F₁}
  {ψ : BicolouredNet.Fusion E₁ E₂ F₂} {H H' : Sector D₁ E₁} {K K' : Sector D₂ E₂}
  {L L' : Sector F₁ F₂}

/-- The intertwiner `h` is the horizontal fusion of `f` and `g`: it carries the vector of `ξ ⊠ η`
to that of `f ξ ⊠ g η`.

See more: bdh-conformal-nets-iv p.13
Convention: the value of the fusion functor on intertwiners, between fusions over one standard form; it fixes the intertwiner on vectors of dense span. -/
def HorizontalFusion.IsFused (c : HorizontalFusion S φ ψ H K L)
    (c' : HorizontalFusion S φ ψ H' K' L') (f : Sector.Hom H H') (g : Sector.Hom K K')
    (h : Sector.Hom L L') : Prop :=
  IsFusedOperator (NormalStarAlgHom.id _) c.product c'.product (LinearIsometryEquiv.refl ℂ S.space)
    f.toCLM g.toCLM
    ((c'.iso.symm.toContinuousLinearEquiv : L'.space →L[ℂ] c'.product.toBimodule.space) ∘L
      h.toCLM ∘L (c.iso.toContinuousLinearEquiv : c.product.toBimodule.space →L[ℂ] L.space))

end Horizontal

section Vertical

variable {D E F : BicolouredNet A B}

/-- The sector `L` is presented as the vertical fusion of `H` and `K`: a Connes fusion of the two
over the standard form `S` of the algebra of the half circle along which they are glued, with a
unitary to `L` that respects the actions of the two outer halves.

See more: bdh-conformal-nets-iv p.12
Convention: only the actions of the two halves are prescribed, as in `ConformalNet.Sector.IsVerticalFusion`; over conformal nets they determine those of all intervals; vertical fusion on objects, with the standard form given and the identification kept as data so that fused intertwiners are determined. -/
structure VerticalFusion (S : StandardForm (E.alg BiInterval.standard).alg)
    (H : Sector D E) (K : Sector E F) (L : Sector D F) where
  /-- The Connes fusion over `S`. -/
  product : RelativeTensorProduct S H.toBimodule K.toBimodule
  /-- The identification with `L`. -/
  iso : product.toBimodule.space ≃ₗᵢ[ℂ] L.space
  /-- It respects the actions of the two outer halves. -/
  isBimoduleUnitary : IsBimoduleUnitary product.toBimodule L.toBimodule iso

variable {S : StandardForm (E.alg BiInterval.standard).alg} {H H' : Sector D E}
  {K K' : Sector E F} {L L' : Sector D F}

/-- The intertwiner `h` is the vertical fusion of `f` and `g`: it carries the vector of `ξ ⊠ η` to
that of `f ξ ⊠ g η`.

See more: bdh-conformal-nets-iv p.12
Convention: the value of the fusion functor on intertwiners, between fusions over one standard form; it fixes the intertwiner on vectors of dense span. -/
def VerticalFusion.IsFused (c : VerticalFusion S H K L) (c' : VerticalFusion S H' K' L')
    (f : Sector.Hom H H') (g : Sector.Hom K K') (h : Sector.Hom L L') : Prop :=
  IsFusedOperator (NormalStarAlgHom.id _) c.product c'.product (LinearIsometryEquiv.refl ℂ S.space)
    f.toCLM g.toCLM
    ((c'.iso.symm.toContinuousLinearEquiv : L'.space →L[ℂ] c'.product.toBimodule.space) ∘L
      h.toCLM ∘L (c.iso.toContinuousLinearEquiv : c.product.toBimodule.space →L[ℂ] L.space))

end Vertical

end FieldTheoryResults.ConformalNets
