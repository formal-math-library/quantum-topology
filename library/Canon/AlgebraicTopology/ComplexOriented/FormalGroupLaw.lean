import Canon.RingTheory.FormalGroup.Groupoid
import Canon.RingTheory.FormalGroup.OneDimensional
import Mathlib.RingTheory.GradedAlgebra.Basic

noncomputable section

open CategoryTheory

namespace FormalGroup

variable {R : Type*} [CommRing R] {σ : Type*} [SetLike σ R] [AddSubmonoidClass σ R]

/-- A formal group law `F(x, y) = Σ a_{ij} x^i y^j` over a graded commutative ring `R_*` is
homogeneous of degree `-2`: `F(x, y)` is homogeneous of degree `-2` when `x` and `y` have degree
`-2`, i.e. every coefficient `a_{ij}` lies in degree `2(i + j - 1)`.
See more: Hill, Hopkins, Ravenel, On the non-existence of elements of Kervaire invariant one,
§11.3.1, unnumbered.
See more: Rezk, Notes on the Hopkins–Miller theorem, §6.1, unnumbered.
See more: Rezk, Notes on the Hopkins–Miller theorem, p. 12, unnumbered.
Catalogue: ht-def-graded-degree-2-formal-group-law. -/
def FGL.IsDegreeNegTwo (𝒜 : ℤ → σ) [GradedRing 𝒜] (F : FGL R) : Prop :=
  ∀ n : Fin 2 →₀ ℕ,
    MvPowerSeries.coeff n F.toFormalGroup.toPowerSeries ∈ 𝒜 (2 * (((n 0 + n 1 : ℕ) : ℤ) - 1))

/-- A formal group law over a graded ring `R_*` is of degree `0`: all its coefficients lie in
`R_0`, so it may be regarded as an ungraded formal group law over `R_0`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §6.2, unnumbered.
Catalogue: ht-def-formal-group-law-over-degree-0-ungraded-coefficients. -/
def FGL.IsDegreeZero (𝒜 : ℤ → σ) [GradedRing 𝒜] (F : FGL R) : Prop :=
  ∀ n : Fin 2 →₀ ℕ, MvPowerSeries.coeff n F.toFormalGroup.toPowerSeries ∈ 𝒜 0

/-- The periodicity twist `F̄(x, y) = u⁻¹ F(u x, u y)` of a formal group law `F` by a unit `u`
(if `F = Σ a_{ij} x^i y^j` then `F̄ = Σ a_{ij} u^{i+j-1} x^i y^j`): the transport of `F` along the
coordinate change `x ↦ u⁻¹ x`. For `F` of degree `0` and `u ∈ R_2` it is of degree `-2`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §6.2, unnumbered.
Catalogue: ht-con-periodicity-twist-of-a-formal-group-law. -/
def FGL.periodicityTwist (F : FGL R) (u : Rˣ) : FGL R :=
  F.transport (PowerSeries.C (↑u⁻¹ : R) * PowerSeries.X)
    (by rw [map_mul, PowerSeries.constantCoeff_X, mul_zero])
    (by rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_one_X, mul_one]; exact u⁻¹.isUnit)

/-- The homomorphism `ḡ(x) = u_G⁻¹ g(u_F x) : F̄ → Ḡ` of periodicity twists induced by a
homomorphism `g : F → G` of formal group laws and units `u_F`, `u_G`: the composite
`F̄ → F → G → Ḡ` of `x ↦ u_F x`, `g` and `x ↦ u_G⁻¹ x`; it satisfies `ḡ'(0) = u_G⁻¹ u_F g'(0)`.
See more: Rezk, Notes on the Hopkins–Miller theorem, p. 12, unnumbered.
See more: Rezk, Notes on the Hopkins–Miller theorem, §6.2, unnumbered.
Catalogue: ht-con-degree-2-formal-group-law-and-morphism-from-a-chosen-degree,
ht-con-periodicity-twist-of-a-formal-group-law. -/
def FGL.periodicityTwistHom {F G : FGL R} (g : F.toFormalGroup.Hom G.toFormalGroup)
    (uF uG : Rˣ) :
    (F.periodicityTwist uF).toFormalGroup.Hom (G.periodicityTwist uG).toFormalGroup :=
  let eF : F ⟶ F.periodicityTwist uF := F.transportIso _ _ _
  let eG : G ⟶ G.periodicityTwist uG := G.transportIso _ _ _
  Hom.comp ⟨eF.inv, eF.constantCoeff_inv, eF.map_inv⟩
    (Hom.comp g ⟨eG.hom, eG.constantCoeff_hom, eG.map_hom⟩)

/-- The twist `ḡ(x) = u_G⁻¹ g(u_F x) : F̄ ⟶ Ḡ` of an isomorphism `g : F ⟶ G` in the groupoid
`fgl(R)`, itself an isomorphism: the specialisation of `FGL.periodicityTwistHom` to `fgl(R)`, the
composite `F̄ ⟶ F ⟶ G ⟶ Ḡ` of `x ↦ u_F x`, `g` and `x ↦ u_G⁻¹ x`.
See more: Rezk, Notes on the Hopkins–Miller theorem, p. 12, unnumbered.
Catalogue: ht-con-degree-2-formal-group-law-and-morphism-from-a-chosen-degree. -/
def FGL.periodicityTwistMap {F G : FGL R} (g : F ⟶ G) (uF uG : Rˣ) :
    F.periodicityTwist uF ⟶ G.periodicityTwist uG :=
  Groupoid.inv (show F ⟶ F.periodicityTwist uF from F.transportIso _ _ _) ≫ g ≫
    (show G ⟶ G.periodicityTwist uG from G.transportIso _ _ _)

end FormalGroup
