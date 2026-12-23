import Canon.AlgebraicGeometry.AffineGrassmannian.FunctorOfPoints
import Canon.AlgebraicGeometry.AffineGrassmannian.LoopGroup.Iwahori
import Canon.AlgebraicGeometry.AffineGrassmannian.Schubert
import Canon.AlgebraicGeometry.FlagVariety.RelativePosition
import Canon.RepresentationTheory.GeometricLanglands.Satake
import Mathlib.CategoryTheory.ObjectProperty.Basic
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

noncomputable section

universe w u

open CategoryTheory Limits HopfAlgebra

namespace AlgebraicGeometry.AffineGrassmannian

section Strata

variable {k : Type*} [CommRing k] {H : Type*} [CommRing H] [HopfAlgebra k H]
  {ι M N : Type*} [Finite ι] [AddCommGroup M] [AddCommGroup N] [Module.Finite ℤ M]
  [Module.Finite ℤ N]

/-- `Gr_{≤ν} ⊆ Gr_G(k)` for a coweight `ν`: the union of the `G(O)`-orbits `Orb_μ` of `t^μ` over
dominant `μ` with `ν - μ` a sum of positive coroots. For dominant `ν` it is the orbit closure
`\overline{Orb_ν}`. For other `ν` it is `Gr_{≤ν}` in the dominance order, not the closure of
`Orb_ν` (for `SL_2` and `ν = -α^∨` it is `∅`).
See more: beilinson-drinfeld-hitchin, §8.1.4, unnumbered.
Catalogue: rt-con-boundary-f-open-complement-u-schubert-cell-orb-gr. -/
def orbitClosure (G : SplitReductiveGroup k H ι M N) (b : G.rootDatum.Base) (ν : N) :
    Set (AffineGrassmannian k H k) :=
  ⋃ (μ : N) (_ : μ ∈ b.dominantCoweights ∧ ν - μ ∈ AddSubmonoid.closure (G.positiveCoroots b)),
    cartanOrbit k H ((G.cocharacter μ).comp G.torus)

/-- The boundary `F_χ = \overline{Orb_χ} \ Orb_χ` of the orbit of `χ`; for dominant `χ` its
complement `U_χ = Gr \ F_χ` (`(orbitBoundary G b χ)ᶜ`) is open and contains `Orb_χ` as a closed
subset. For other `χ` it is `Gr_{≤χ} \ Orb_χ` in the dominance order (for `SL_2` and
`χ = -α^∨` it is `∅`).
See more: beilinson-drinfeld-hitchin, §8.1.4, unnumbered.
Catalogue: rt-con-boundary-f-open-complement-u-schubert-cell-orb-gr. -/
def orbitBoundary (G : SplitReductiveGroup k H ι M N) (b : G.rootDatum.Base) (χ : N) :
    Set (AffineGrassmannian k H k) :=
  orbitClosure G b χ \ cartanOrbit k H ((G.cocharacter χ).comp G.torus)

variable (k H) in
/-- The Bruhat cell `C_λ = I⁺ · λ`: the orbit of `t^λ G(O)` under the Iwahori subgroup
`I⁺ ⊆ G(O)`, the preimage of `B ⊆ G(k)` under reduction `t ↦ 0`.
See more: ginzburg-perverse-loop-group, §6.4, unnumbered (p. 71, prose).
Catalogue: rt-def-bruhat-cell-affine-grassmannian. -/
def bruhatCell (B : Subgroup (Points k H k)) (lam : H →ₐc[k] LaurentPolynomial k) :
    Set (AffineGrassmannian k H k) :=
  Set.range fun g : parahoricSubgroup k H B =>
    (QuotientGroup.mk (ArcGroup.toLoopGroup k H k g * tPow k H lam) : AffineGrassmannian k H k)

variable (k H) in
/-- The dual Bruhat cell `C^λ = I⁻ · λ`: the orbit of `t^λ G(O)` under the Iwahori subgroup
`I⁻ ⊆ G(k[t⁻¹])` at `∞`, the preimage of `B⁻ ⊆ G(k)` under evaluation `t⁻¹ ↦ 0`.
See more: ginzburg-perverse-loop-group, §6.4, unnumbered (p. 71, prose).
Catalogue: rt-def-bruhat-cell-affine-grassmannian. -/
def oppositeBruhatCell (Bm : Subgroup (Points k H k)) (lam : H →ₐc[k] LaurentPolynomial k) :
    Set (AffineGrassmannian k H k) :=
  Set.range fun g : Bm.comap (pointsMap k H (Polynomial.aeval (0 : k))) =>
    (QuotientGroup.mk (NegativeLoopGroup.toLoopGroup k H g * tPow k H lam) :
      AffineGrassmannian k H k)

/-- The opposite Schubert variety `Gr^{≥μ} = ⋃_{λ ≥ μ} Gr^λ`: the union of the opposite Schubert
cells `Gr^λ = L⁻G · t^λ` over dominant `λ` with `λ - μ` a sum of positive coroots.
See more: zhu-intro-affine-grassmannians, §2.3, prose.
Catalogue: rt-def-opposite-schubert-variety. -/
def oppositeSchubertVariety (G : SplitReductiveGroup k H ι M N) (b : G.rootDatum.Base) (μ : N) :
    Set (AffineGrassmannian k H k) :=
  ⋃ (lam : N) (_ : lam ∈ b.dominantCoweights ∧
      lam - μ ∈ AddSubmonoid.closure (G.positiveCoroots b)),
    oppositeSchubertCell k H ((G.cocharacter lam).comp G.torus)

end Strata

section Spherical

variable {k : Type u} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ι M N : Type*} [Finite ι] [AddCommGroup M] [AddCommGroup N] [Module.Finite ℤ M]
  [Module.Finite ℤ N]

/-- The piece `P_{G(O)}(λ, k') = P_{G(O)}(Gr_λ, k')` of the filtration of
`P_{G(O)}(Gr, k') = SphericalHecke k H F perv` by dominant coweights: the objects supported on the
orbit closure `Gr_λ = \overline{Orb_λ}`.
See more: mirkovic-vilonen-geometric-satake, §11, unnumbered (p. 32).
Catalogue: rt-con-filtration-pgo-dominant-coweights. -/
def sphericalFiltration (F : ShriekSheafFormalism.{w} (CommAlgCat.{u} k ⥤ Type u))
    [ComplementaryLemmas.ShriekSheafFormalism.IsCoherent F]
    (perv : ObjectProperty (F.D (loopCosetFunctor k H)))
    (G : SplitReductiveGroup k H ι M N) (b : G.rootDatum.Base) (ν : N) :
    ObjectProperty (SphericalHecke k H F perv) :=
  (ComplementaryLemmas.supportedOn k H F (orbitClosure G b ν)).inverseImage
    (ComplementaryLemmas.sphericalSheaf k H F perv)

end Spherical

section Strata

variable {k : Type*} [CommRing k] {H : Type*} [CommRing H] [HopfAlgebra k H]
  {ι M N : Type*} [Finite ι] [AddCommGroup M] [AddCommGroup N] [Module.Finite ℤ M]
  [Module.Finite ℤ N]

/-- `Gr_n`, the closure of the `n`-dimensional `G(O)`-orbits: the union of the orbit closures of
dominant `ν` with `⟨2ρ, ν⟩ = n` (`dim Orb_ν = ⟨2ρ, ν⟩`). For `G = PGL_2` it is one orbit closure.
See more: bezrukavnikov-finkelberg-equivariant-satake, §5.1, unnumbered.
Catalogue: rt-con-rank-1-setup-g-pgl-modules-vn-orbit-closures-gr-n. -/
def rankOneSchubert [Fintype ι] (G : SplitReductiveGroup k H ι M N) (b : G.rootDatum.Base) (n : ℕ) :
    Set (AffineGrassmannian k H k) :=
  ⋃ (ν : N) (_ : ν ∈ b.dominantCoweights ∧ G.rootDatum.toLinearMap b.twoRho ν = n),
    orbitClosure G b ν

end Strata

end AlgebraicGeometry.AffineGrassmannian

open MvPolynomial in
/-- `V_n = Sym^n(k²)`, the binary forms of degree `n`, with `g ∈ SL_2(k)` acting by the substitution
`X_i ↦ Σ_j g_{ji} X_j`: the `(n + 1)`-dimensional irreducible `SL_2`-module in characteristic `0`.
See more: bezrukavnikov-finkelberg-equivariant-satake, §5.1, unnumbered.
Catalogue: rt-con-rank-1-setup-g-pgl-modules-vn-orbit-closures-gr-n. -/
def Representation.slTwoSymPow (k : Type*) [CommRing k] (n : ℕ) :
    Representation k (Matrix.SpecialLinearGroup (Fin 2) k) (homogeneousSubmodule (Fin 2) k n) where
  toFun g := (aeval fun i => ∑ j, C ((g : Matrix (Fin 2) (Fin 2) k) j i) * X j).toLinearMap.restrict
    fun p hp => (mem_homogeneousSubmodule n _).2 <| by
      have h := ((mem_homogeneousSubmodule n p).1 hp).aeval
        (fun i => ∑ j, C ((g : Matrix (Fin 2) (Fin 2) k) j i) * X j)
        fun i => IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ j
      rwa [one_mul] at h
  map_one' := LinearMap.ext fun p => Subtype.ext <| by
    have e : (fun i => ∑ j, C (((1 : Matrix.SpecialLinearGroup (Fin 2) k) :
        Matrix (Fin 2) (Fin 2) k) j i) * X j) = (X : Fin 2 → MvPolynomial (Fin 2) k) := by
      funext i
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.SpecialLinearGroup.coe_one,
          Fin.sum_univ_two, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, one_ne_zero,
          zero_ne_one, not_false_eq_true, C_1, C_0, one_mul, zero_mul, add_zero, zero_add]
    simp only [LinearMap.coe_restrict_apply, AlgHom.toLinearMap_apply, e, aeval_X_left_apply,
      Module.End.one_apply]
  map_mul' g h := LinearMap.ext fun p => Subtype.ext <| by
    simp only [LinearMap.coe_restrict_apply, AlgHom.toLinearMap_apply, Module.End.mul_apply,
      comp_aeval_apply]
    refine congrArg (fun f => aeval f (p : MvPolynomial (Fin 2) k)) (funext fun i => ?_)
    simp only [Fin.sum_univ_two, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, map_add,
      map_mul, aeval_X, aeval_C, MvPolynomial.algebraMap_eq]
    ring

namespace FlagVariety

variable {G : Type*} [Group G] {B : Subgroup G} {𝔤 : Type*} [MulAction G 𝔤]

/-- The stratum `Ñ_w` of the Springer variety `Ñ = {(x, b') | x ∈ 𝒩, x ∈ b'}` (`b' = Ad(g) 𝔟` at
`gB`): the pairs with `b'` in relative position `w` to `𝔟`, i.e. `g ∈ BwB`. With `𝔫` for `𝒩` it is
`ñ_w`, on which `B` acts through the diagonal action of `G` on `𝔤 × G/B`.
See more: frenkel-langlands-loop-groups, §9.3.2, unnumbered, p. 270.
Catalogue: rt-con-stratification-springer-variety-relative-position. -/
def springerStratum (nil bo : Set 𝔤) (w : G) : Set (𝔤 × FlagVariety B) :=
  {p | p ∈ nilpotentAlteration nil bo ∧
    relativePosition ((1 : G) : FlagVariety B) p.2 = DoubleCoset.mk B B w}

end FlagVariety

/-- The coarsening `H\Γ/K → H'\Γ/K` for `H ≤ H'`. For `Γ = GL^J_n(𝔸)`, `K = GL^J_n(O)` and
`N^J(F) ≤ P^J_1(F) ≤ GL^J_n(F)` it restricts to `ν : Q → M'_n` and `p : M'_n → M_n`, where
`Q = N^J(F)\B^J(𝔸)^+/B^J(O)` and `M'_n` are the images of `B^J(𝔸)^+ ⊆ P^J(𝔸)^+` in `H\Γ/K`.
See more: fgkv-geometric-whittaker, §2.4, prose.
Catalogue: rt-con-classical-double-coset-spaces-q-m-n-m-n-projections-p. -/
def DoubleCoset.Quotient.mapOfLE {Γ : Type*} [Group Γ] {H H' K : Subgroup Γ} (h : H ≤ H') :
    DoubleCoset.Quotient (H : Set Γ) K → DoubleCoset.Quotient (H' : Set Γ) K :=
  Quotient.lift (DoubleCoset.mk H' K) fun a b hab => by
    obtain ⟨x, hx, y, hy, rfl⟩ := DoubleCoset.rel_iff.1 hab
    exact (DoubleCoset.eq H' K a _).2 ⟨x, h hx, y, hy, rfl⟩
