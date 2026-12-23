import Canon.RingTheory.HopfAlgebra.Points
import Canon.LinearAlgebra.RootSystem.Parity
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.LaurentSeries

noncomputable section

open WithConv

/-- The inclusion `R[[t]] → R((t))` as a map of `k`-algebras. This is Mathlib's
`HahnSeries.ofPowerSeriesAlg ℤ k` (same underlying function, by `rfl`) re-bundled at the
instance `HahnSeries.powerSeriesAlgebra ℤ R`, which is the one `LaurentSeries R` elaborates for
`Algebra k (LaurentSeries R)`. Mathlib's map targets `HahnSeries.instAlgebra` instead; the two
instances are propositionally equal but not defeq, so Mathlib lemmas stated for
`HahnSeries.instAlgebra` do not unify with `LoopGroup`.
See more: ben-zvi-nadler-betti, §4.4, unnumbered.
Catalogue: rt-def-affine-grassmannian-2. -/
def LaurentSeries.ofPowerSeriesAlgHom (k R : Type*) [CommRing k] [CommRing R] [Algebra k R] :
    PowerSeries R →ₐ[k] LaurentSeries R :=
  { HahnSeries.ofPowerSeries ℤ R with commutes' := fun _ => rfl }

/-- The map `k[T, T⁻¹] → k((t))`, `T ↦ t`.
See more: beilinson-drinfeld-hitchin, §4.5.8.
Catalogue: rt-con-cartan-decomposition-affine-grassmannian. -/
def LaurentPolynomial.toLaurentSeriesAlgHom (k : Type*) [CommRing k] :
    LaurentPolynomial k →ₐ[k] LaurentSeries k :=
  AddMonoidAlgebra.lift k (LaurentSeries k) ℤ
    { toFun := fun n => HahnSeries.single n.toAdd 1
      map_one' := by simp only [toAdd_one, HahnSeries.single_zero_one]
      map_mul' := fun a b => by simp only [toAdd_mul, HahnSeries.single_mul_single, mul_one] }

namespace AlgebraicGeometry

open HopfAlgebra
variable (k : Type*) [CommRing k] (H : Type*) [CommRing H] [HopfAlgebra k H]

/-- The loop group `G(K)`, `K = R((t))`, at a `k`-algebra `R`.
See more: ben-zvi-nadler-betti, §4.4, unnumbered.
Catalogue: rt-def-affine-grassmannian-2. -/
abbrev LoopGroup (R : Type*) [CommRing R] [Algebra k R] := Points k H (LaurentSeries R)

/-- The arc group `G(O)`, `O = R[[t]]`, at a `k`-algebra `R`.
See more: ben-zvi-nadler-betti, §4.4, unnumbered.
Catalogue: rt-def-affine-grassmannian-2. -/
abbrev ArcGroup (R : Type*) [CommRing R] [Algebra k R] := Points k H (PowerSeries R)

/-- The inclusion `G(O) → G(K)`.
See more: ben-zvi-nadler-betti, §4.4, unnumbered.
Catalogue: rt-def-affine-grassmannian-2. -/
def ArcGroup.toLoopGroup (R : Type*) [CommRing R] [Algebra k R] :
    ArcGroup k H R →* LoopGroup k H R :=
  pointsMap k H (LaurentSeries.ofPowerSeriesAlgHom k R)

/-- The **affine Grassmannian** `Gr_G = G(K)/G(O)` of the affine group scheme `G = Spec H` over
`k`, with `K = R((t))` and `O = R[[t]]` for a `k`-algebra `R`: the coset space of the loop group
`G(K)` by the image of the arc group `G(O)`, which acts on `G(K)` by right multiplication, so that
the points are the left cosets `g G(O)`.  For a reductive group `G` over `ℂ` with coordinate ring
`H`, the affine Grassmannian `G(ℂ((t)))/G(ℂ[[t]])` is `AffineGrassmannian ℂ H ℂ`.

See more: ben-zvi-nadler-betti p.23 -/
abbrev AffineGrassmannian (R : Type*) [CommRing R] [Algebra k R] :=
  LoopGroup k H R ⧸ (ArcGroup.toLoopGroup k H R).range

/-- The point `g G(O)` of the affine Grassmannian given by a loop `g` in `G(K)`: its coset. -/
def AffineGrassmannian.ofLoop (R : Type*) [CommRing R] [Algebra k R] (g : LoopGroup k H R) :
    AffineGrassmannian k H R :=
  QuotientGroup.mk g

/-- Reduction modulo `t`, the constant coefficient `k[[t]] → k`.
See more: bezrukavnikov-two-realizations-affine-hecke, §11.6, unnumbered.
See more: glc-iii-parabolic-induction, §6.7.2.
Catalogue: rt-con-parahoric-subgroup-i-p-partial-affine-flag-variety-f-p. -/
def ArcGroup.reduction : ArcGroup k H k →* Points k H k :=
  pointsMap k H
    { PowerSeries.constantCoeff (R := k) with
      commutes' := fun r => by
        simp only [RingHom.toMonoidHom_eq_coe, PowerSeries.algebraMap_eq, OneHom.toFun_eq_coe,
          MonoidHom.toOneHom_coe, MonoidHom.coe_coe, PowerSeries.constantCoeff_C,
          Algebra.algebraMap_self, RingHom.id_apply] }

namespace AffineGrassmannian

/-- The point `t^λ ∈ G(k((t)))` of a cocharacter `λ : 𝔾_m → G`, given as a bialgebra map
`H → k[T, T⁻¹]`.
See more: clay-harmonic-analysis-trace-formula, §2.2, unnumbered.
See more: beilinson-drinfeld-hitchin, §4.5.8.
See more: fgkv-geometric-whittaker, §5.2, unnumbered (p. 19).
Catalogue: rt-con-cartan-decomposition-affine-grassmannian. -/
def tPow (lam : H →ₐc[k] LaurentPolynomial k) : LoopGroup k H k :=
  Points.ofAlgHom k H ((LaurentPolynomial.toLaurentSeriesAlgHom k).comp (lam : H →ₐ[k] _))

/-- The `G(O)`-orbit `Orb_λ = G(O) t^λ G(O)/G(O) ⊆ Gr_G(k)` of a cocharacter `λ`.
See more: clay-harmonic-analysis-trace-formula, §2.2, unnumbered.
See more: beilinson-drinfeld-hitchin, §4.5.8.
See more: fgkv-geometric-whittaker, §5.2, unnumbered (p. 19).
Catalogue: rt-con-cartan-decomposition-affine-grassmannian. -/
def cartanOrbit (lam : H →ₐc[k] LaurentPolynomial k) : Set (AffineGrassmannian k H k) :=
  Set.range fun g : ArcGroup k H k =>
    (QuotientGroup.mk (ArcGroup.toLoopGroup k H k g * tPow k H lam) : AffineGrassmannian k H k)

/-- The stabiliser `Stab_x ⊆ G(O)` of a point `x ∈ Gr_G(k)`.
See more: beilinson-drinfeld-hitchin, §5.3.2, proof.
Catalogue: rt-con-iwahori-parabolic-stabilizer-structure-points-affine-grassma. -/
def stabilizer (x : AffineGrassmannian k H k) : Subgroup (ArcGroup k H k) :=
  (MulAction.stabilizer (LoopGroup k H k) x).comap (ArcGroup.toLoopGroup k H k)

/-- The image `P_x ⊆ G(k)` of `Stab_x` under reduction modulo `t`.
See more: beilinson-drinfeld-hitchin, §5.3.2, proof.
Catalogue: rt-con-iwahori-parabolic-stabilizer-structure-points-affine-grassma. -/
def stabilizerImage (x : AffineGrassmannian k H k) : Subgroup (Points k H k) :=
  (stabilizer k H x).map (ArcGroup.reduction k H)

end AffineGrassmannian

/-- The parahoric subgroup `I_P ⊆ G(O)`, the preimage of `P ⊆ G(k)` under reduction mod `t`.
See more: bezrukavnikov-two-realizations-affine-hecke, §11.6, unnumbered.
See more: glc-iii-parabolic-induction, §6.7.2.
Catalogue: rt-con-parahoric-subgroup-i-p-partial-affine-flag-variety-f-p. -/
def parahoricSubgroup (P : Subgroup (Points k H k)) : Subgroup (ArcGroup k H k) :=
  P.comap (ArcGroup.reduction k H)

/-- The partial affine flag variety `Fℓ_P = G(K)/I_P` (points over `k`).
See more: bezrukavnikov-two-realizations-affine-hecke, §11.6, unnumbered.
See more: glc-iii-parabolic-induction, §6.7.2.
Catalogue: rt-con-parahoric-subgroup-i-p-partial-affine-flag-variety-f-p. -/
abbrev PartialAffineFlag (P : Subgroup (Points k H k)) :=
  LoopGroup k H k ⧸ (parahoricSubgroup k H P).map (ArcGroup.toLoopGroup k H k)

end AlgebraicGeometry
