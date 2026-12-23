import Canon.AlgebraicGeometry.IndCoh.SingularSupport.Codifferential
import Mathlib.RingTheory.Spectrum.Prime.Topology

universe v u u₁ v₁

open CategoryTheory MvPolynomial

namespace AlgebraicGeometry.QuasiSmooth

variable {k : Type u} [CommRing k] {σ₁ τ₁ σ₂ τ₂ : Type v} [Fintype τ₁] [Fintype σ₂] [Fintype τ₂]
  {f₁ : τ₁ → MvPolynomial σ₁ k} {f₂ : τ₂ → MvPolynomial σ₂ k} (g : ZeroLocusHom f₁ f₂)

/-- The image `Y₂ = p(Sing(f)⁻¹(Y₁)) ⊆ Sing(Z₂)` of `Y₁ ⊆ Sing(Z₁)` under a morphism `f` of
quasi-smooth DG schemes, `p : Sing(Z₂)_{Z₁} → Sing(Z₂)` the projection; closed when `f` is proper,
and `f_*^{IndCoh}` sends `IndCoh_{Y₁}(Z₁)` to `IndCoh_{Y₂}(Z₂)`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §7.8.1, prose.
Catalogue: rt-con-pushforward-image-singular-support-proper-morphism. -/
def ZeroLocusHom.singSuppPushforward (Y₁ : Set (PrimeSpectrum (SingRing f₁))) :
    Set (PrimeSpectrum (SingRing f₂)) :=
  {y | ∃ a : PrimeSpectrum (SingPullbackRing g),
    PrimeSpectrum.comap (singCodiff g).toRingHom a ∈ Y₁ ∧
      PrimeSpectrum.comap (singBaseChange g).toRingHom a = y}

/-- The canonical bound `Y_{1,can} = Sing(f)(Sing(Z₂)_{Z₁}) ⊆ Sing(Z₁)`, the image of the singular
codifferential; constructible, not closed in general, closed when `f` is also quasi-smooth.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §7.3.1, unnumbered.
Catalogue: rt-def-canonical-singular-support-bound-finite-morphism. -/
def ZeroLocusHom.canonicalSingSuppBound : Set (PrimeSpectrum (SingRing f₁)) :=
  Set.range (PrimeSpectrum.comap (singCodiff g).toRingHom)

/-- `Y₁ = Sing(f)(Y₂ ×_{Z₂} Z₁) ⊆ Sing(Z₁)` for `Y₂ ⊆ Sing(Z₂)`, `Y₂ ×_{Z₂} Z₁ = p⁻¹(Y₂)`;
closed when `f` is quasi-smooth (`Sing(f)` a closed embedding).
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §7.6.1, prose.
Catalogue: rt-con-relative-base-change-functor-attached-quasi-smooth-morphism. -/
def ZeroLocusHom.singSuppBaseChange (Y₂ : Set (PrimeSpectrum (SingRing f₂))) :
    Set (PrimeSpectrum (SingRing f₁)) :=
  {x | ∃ a : PrimeSpectrum (SingPullbackRing g),
    PrimeSpectrum.comap (singBaseChange g).toRingHom a ∈ Y₂ ∧
      PrimeSpectrum.comap (singCodiff g).toRingHom a = x}

/-- The expected singular support of `f^!(F)`: the Zariski closure of `Sing(f)(p⁻¹(Y₂))`,
`Y₂ = SingSupp(F)`, for any morphism `f` of quasi-smooth DG schemes.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §7.7.1, prose.
Catalogue: rt-con-expected-singular-support-inverse-image-pullback. -/
def ZeroLocusHom.singSuppPullback (Y₂ : Set (PrimeSpectrum (SingRing f₂))) :
    Set (PrimeSpectrum (SingRing f₁)) :=
  closure (g.singSuppBaseChange Y₂)

section Categories

variable {E₁ : Type u₁} [Category.{v₁} E₁] [Preadditive E₁] [HasShift E₁ ℤ]
  [Limits.HasZeroObject E₁] [∀ n : ℤ, (shiftFunctor E₁ n).Additive] [Pretriangulated E₁]

/-- The bound `Y₂ = p(Sing(f)⁻¹(SingSupp F)) ⊆ Sing(Z₂)` on `SingSupp(f_*^{IndCoh} F)` for `f`
finite and `F` coherent (the library's `SingSupp` is that of `Coh(Z₁)`).
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §7.3.2, unnumbered.
Catalogue: rt-con-pushforward-bound-singular-support-finite-morphism. -/
def CohomologicalOperators.pushforwardSingSuppBound (d : CohomologicalOperators f₁ E₁)
    (M : d.isCoh.FullSubcategory) : Set (PrimeSpectrum (SingRing f₂)) :=
  g.singSuppPushforward (d.singSupp M)

end Categories

end AlgebraicGeometry.QuasiSmooth
