import Canon.AlgebraicGeometry.AffineGrassmannian.LoopGroup.Iwahori
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

noncomputable section

open WithConv CategoryTheory

/-- The `k`-algebra map `R[z, z⁻¹] → R((t))`, `z ↦ t`.
See more: ginzburg-perverse-loop-group, §1.2, unnumbered (p.7).
Catalogue: rt-def-polynomial-loop-grassmannian-gr. -/
def LaurentPolynomial.toLaurentSeriesAlgHomOf (k R : Type*) [CommRing k] [CommRing R]
    [Algebra k R] : LaurentPolynomial R →ₐ[k] LaurentSeries R :=
  { LaurentPolynomial.eval₂ (HahnSeries.C : R →+* LaurentSeries R)
      ⟨HahnSeries.single 1 1, HahnSeries.single (-1) 1,
        by rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one, HahnSeries.single_zero_one],
        by rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one, HahnSeries.single_zero_one]⟩
    with
    commutes' := fun r => by
      change LaurentPolynomial.eval₂ _ _ (LaurentPolynomial.C (algebraMap k R r)) = _
      rw [LaurentPolynomial.eval₂_C, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
        HahnSeries.ofPowerSeries_C] }

namespace AlgebraicGeometry

open HopfAlgebra

section Polynomial

variable (k : Type*) [CommRing k] (H : Type*) [CommRing H] [HopfAlgebra k H]
  (R : Type*) [CommRing R] [Algebra k R]

/-- The polynomial loop group `LG = G(R[z, z⁻¹])`.
See more: ginzburg-perverse-loop-group, §1.2, unnumbered (p.7).
Catalogue: rt-def-polynomial-loop-grassmannian-gr. -/
abbrev PolynomialLoopGroup := Points k H (LaurentPolynomial R)

/-- The polynomial arc group `L^+G = G(R[z])`.
See more: ginzburg-perverse-loop-group, §1.2, unnumbered (p.7).
Catalogue: rt-def-polynomial-loop-grassmannian-gr. -/
abbrev PolynomialArcGroup := Points k H (Polynomial R)

/-- The inclusion `L^+G → LG`, `R[z] ⊆ R[z, z⁻¹]`.
See more: ginzburg-perverse-loop-group, §1.2, unnumbered (p.7).
Catalogue: rt-def-polynomial-loop-grassmannian-gr. -/
def PolynomialArcGroup.toPolynomialLoopGroup :
    PolynomialArcGroup k H R →* PolynomialLoopGroup k H R :=
  pointsMap k H ((Polynomial.toLaurentAlg (R := R)).restrictScalars k)

/-- The inclusion `LG → G(K)`, `z ↦ t`.
See more: ginzburg-perverse-loop-group, §1.2, unnumbered (p.7).
Catalogue: rt-def-polynomial-loop-grassmannian-gr. -/
def PolynomialLoopGroup.toLoopGroup : PolynomialLoopGroup k H R →* LoopGroup k H R :=
  pointsMap k H (LaurentPolynomial.toLaurentSeriesAlgHomOf k R)

/-- The polynomial loop Grassmannian `Gr' = LG/L^+G = G(R[z, z⁻¹])/G(R[z])`, left cosets.
See more: ginzburg-perverse-loop-group, §1.2, unnumbered (p.7).
Catalogue: rt-def-polynomial-loop-grassmannian-gr. -/
abbrev PolynomialAffineGrassmannian :=
  PolynomialLoopGroup k H R ⧸ (PolynomialArcGroup.toPolynomialLoopGroup k H R).range

/-- The comparison map `j : Gr' → Gr`, `f · L^+G ↦ f · G(O)`, induced by `LG ⊆ G(K)`.
See more: ginzburg-perverse-loop-group, §1.2, unnumbered (p.7).
Catalogue: rt-def-polynomial-loop-grassmannian-gr. -/
def PolynomialAffineGrassmannian.toAffineGrassmannian :
    PolynomialAffineGrassmannian k H R → AffineGrassmannian k H R :=
  Quotient.map' (PolynomialLoopGroup.toLoopGroup k H R) fun a b hab =>
    QuotientGroup.leftRel_apply.mpr (by
      obtain ⟨g, hg⟩ := QuotientGroup.leftRel_apply.mp hab
      refine ⟨pointsMap k H
        { (Polynomial.coeToPowerSeries.ringHom : Polynomial R →+* PowerSeries R) with
          commutes' := fun r => by
            simp only [RingHom.toMonoidHom_eq_coe, Polynomial.algebraMap_apply,
              OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe, MonoidHom.coe_coe,
              Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C,
              PowerSeries.algebraMap_apply] } g, ?_⟩
      rw [show (PolynomialLoopGroup.toLoopGroup k H R a)⁻¹ * PolynomialLoopGroup.toLoopGroup k H R b
        = PolynomialLoopGroup.toLoopGroup k H R (a⁻¹ * b) by rw [map_mul, map_inv], ← hg]
      refine Units.ext (congrArg toConv (AlgHom.ext fun h => ?_))
      have key : (HahnSeries.ofPowerSeries ℤ R).comp Polynomial.coeToPowerSeries.ringHom =
          Polynomial.eval₂RingHom HahnSeries.C (HahnSeries.single 1 1) :=
        Polynomial.ringHom_ext
          (fun a => by
            simp only [RingHom.coe_comp, Function.comp_apply,
              Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C,
              HahnSeries.ofPowerSeries_C, HahnSeries.C_apply, Polynomial.coe_eval₂RingHom,
              Polynomial.eval₂_C])
          (by
            simp only [RingHom.coe_comp, Function.comp_apply,
              Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X,
              HahnSeries.ofPowerSeries_X, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X])
      let p : Polynomial R := (g : WithConv (H →ₐ[k] Polynomial R)).ofConv h
      change HahnSeries.ofPowerSeries ℤ R (p : PowerSeries R) =
        LaurentPolynomial.eval₂ _ _ (Polynomial.toLaurent p)
      rw [LaurentPolynomial.eval₂_toLaurent]
      exact congrArg (fun φ : Polynomial R →+* LaurentSeries R => φ p) key)

end Polynomial

variable (k : Type*) [CommRing k] (H : Type*) [CommRing H] [HopfAlgebra k H]

/-- The ind-variety `M = G(K_x)/G(O_out)`, left cosets of `G(O_out)` for a `k`-algebra map
`ι : O_out → K_x = R((t))` (`O_out` the functions regular on `X ∖ {x}`); `G(K_x)` acts on the left
(`MulAction` of the quotient).
See more: ginzburg-perverse-loop-group, §6.3, p.70, unnumbered.
Catalogue: rt-def-ind-variety-m-g-g. -/
abbrev OutsideQuotient {A : Type*} [CommRing A] [Algebra k A] {R : Type*} [CommRing R]
    [Algebra k R] (ι : A →ₐ[k] LaurentSeries R) :=
  LoopGroup k H R ⧸ (pointsMap k H ι).range

section Fibre

variable (H : Type*) [CommRing H] [HopfAlgebra (PowerSeries k) H]
  (R : Type*) [CommRing R] [Algebra k R]

/-- `L^+G_x(R) = Hom_{k[[t]]}(H, R[[t]])` for a group scheme `G = Spec H` over the formal disc
`Spec k[[t]]` at a rational point `x` of a curve.
See more: heinloth-uniformization-g-bundles, §2, unnumbered, Notation paragraph after Proposition 2.
Catalogue: rt-not-fibre-notation-gr-g-x-lg-x-rational-point-x. -/
abbrev FibreArcGroup := Points (PowerSeries k) H (PowerSeries R)

/-- `LG_x(R) = (LG)_x(R) = Hom_{k[[t]]}(H, R((t)))`: the fibre at `x` of the loop group of the
family, not the loop group of the fibre `G_x`.
See more: heinloth-uniformization-g-bundles, §2, unnumbered, Notation paragraph after Proposition 2.
Catalogue: rt-not-fibre-notation-gr-g-x-lg-x-rational-point-x. -/
abbrev FibreLoopGroup := Points (PowerSeries k) H (LaurentSeries R)

/-- The inclusion `L^+G_x → LG_x`.
See more: heinloth-uniformization-g-bundles, §2, unnumbered, Notation paragraph after Proposition 2.
Catalogue: rt-not-fibre-notation-gr-g-x-lg-x-rational-point-x. -/
def FibreArcGroup.toFibreLoopGroup : FibreArcGroup k H R →* FibreLoopGroup k H R :=
  pointsMap (PowerSeries k) H { HahnSeries.ofPowerSeries ℤ R with commutes' := fun _ => rfl }

/-- `Gr_{G,x}(R) = LG_x(R)/L^+G_x(R)`, left cosets (the fpqc sheafification is not taken).
See more: heinloth-uniformization-g-bundles, §2, unnumbered, Notation paragraph after Proposition 2.
Catalogue: rt-not-fibre-notation-gr-g-x-lg-x-rational-point-x. -/
abbrev FibreAffineGrassmannian :=
  FibreLoopGroup k H R ⧸ (FibreArcGroup.toFibreLoopGroup k H R).range

end Fibre

end AlgebraicGeometry
