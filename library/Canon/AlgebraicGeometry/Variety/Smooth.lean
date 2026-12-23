import Canon.AlgebraicGeometry.Variety.Support
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.Topology.KrullDimension

noncomputable section

universe u v w

open IsLocalRing

section LocalDimension

variable {T : Type u} [TopologicalSpace T]

/-- The local dimension `dim_x T` of a space `T` at a point `x`: the infimum of the Krull
dimensions of the open neighbourhoods of `x`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, p. 16, prose.
Catalogue: rt-not-local-dimension-point. -/
def localTopologicalKrullDim (x : T) : WithBot ℕ∞ :=
  ⨅ (U : Set T) (_ : IsOpen U) (_ : x ∈ U), topologicalKrullDim U

/-- The dimension `dim_Y T = sup_{x ∈ Y} dim_x T` of a space `T` along a subset `Y` (in the
source a closed subset of a variety); it is `⊥` when `Y` is empty.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §6, unnumbered, prose before
Theorem 6.8 (p. 117).
Catalogue: rt-not-dimension-variety-along-closed-subset. -/
def topologicalKrullDimAlong (Y : Set T) : WithBot ℕ∞ :=
  ⨆ x ∈ Y, localTopologicalKrullDim x

end LocalDimension

namespace IsLocalRing

variable (k : Type u) [Field k] (R : Type v) [CommRing R] [IsLocalRing R] [Algebra k R]

/-- The Zariski tangent space `T_x = (𝔪ₓ/𝔪ₓ²)^*` of a local `k`-algebra `R = 𝒪_{X,x}`: the
`k`-linear dual of the cotangent space `T*_x = 𝔪ₓ/𝔪ₓ²` (Mathlib's `CotangentSpace R`).
See more: Miličić, *Lectures on algebraic theory of D-modules*, §2, unnumbered (p. 62).
Catalogue: rt-def-zariski-tangent-space-2. -/
abbrev ZariskiTangentSpace : Type (max u v) :=
  Module.Dual k (CotangentSpace R)

variable {k R}

/-- The differential `df(x) ∈ T*_x = 𝔪ₓ/𝔪ₓ²` of a germ `f ∈ R = 𝒪_{X,x}` at a `k`-rational point
(`hR`: `k → κ(x)` is onto): the class of `f - f(x)`, where `f(x) ∈ k` is the value of `f`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §2, unnumbered (p. 63).
Catalogue: rt-def-differential-function-point. -/
def differential (hR : Function.Surjective (algebraMap k (ResidueField R))) (f : R) :
    CotangentSpace R :=
  (maximalIdeal R).toCotangent ⟨f - algebraMap k R (Function.surjInv hR (residue R f)), by
    rw [← residue_eq_zero_iff, map_sub, sub_eq_zero, ← ResidueField.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply, Function.surjInv_eq hR]⟩

variable {S : Type w} [CommRing S] [IsLocalRing S] [Algebra k S]

/-- The cotangent map `T*_x(φ) : T*_{φ(x)}(Y) → T*_x(X)` induced on `𝔪/𝔪²` by a local
homomorphism of local `k`-algebras `φ = φ_x : 𝒪_{Y,φ(x)} → 𝒪_{X,x}`, `f ↦ f ∘ φ`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §2, unnumbered (p. 63).
Catalogue: rt-def-differential-morphism-varieties. -/
def cotangentMap (φ : R →ₐ[k] S) [IsLocalHom φ] : CotangentSpace R →ₗ[k] CotangentSpace S :=
  Ideal.mapCotangent (maximalIdeal R) (maximalIdeal S) φ <| by
    intro a ha
    rw [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff]
    exact fun hu ↦ mem_nonunits_iff.1 ((mem_maximalIdeal a).1 ha) (isUnit_of_map_unit φ a hu)

/-- The tangent linear map `T_x(φ) : T_x(X) → T_{φ(x)}(Y)`, i.e. `ZariskiTangentSpace k S →
ZariskiTangentSpace k R` for `φ = φ_x : R = 𝒪_{Y,φ(x)} → S = 𝒪_{X,x}`: the transpose of the
cotangent map, so `T_x(φ)(ξ)(df(φ(x))) = ξ(d(f ∘ φ)(x))`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §2, unnumbered (p. 63).
Catalogue: rt-def-differential-morphism-varieties. -/
def tangentMap (φ : R →ₐ[k] S) [IsLocalHom φ] :
    Module.Dual k (CotangentSpace S) →ₗ[k] Module.Dual k (CotangentSpace R) :=
  (cotangentMap φ).dualMap

end IsLocalRing

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- The standing convention on varieties: a variety over `k` is a `k`-scheme `f : X ⟶ Spec k`
which is integral (reduced and irreducible, in particular nonempty), of finite type and
separated; the survey's varieties are those over `k = ℂ`, maps are morphisms over `Spec ℂ`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, p. 4, prose (standing convention).
Catalogue: rt-def-standing-convention-variety-map-coefficients. -/
class IsIrreducibleVariety (f : X ⟶ Spec (.of k)) : Prop extends
    IsIntegral X, LocallyOfFiniteType f, QuasiCompact f, IsSeparated f

/-- A smooth variety over `k`: a separated `k`-scheme `f : X ⟶ Spec k` of finite type every
closed point `x` of which is smooth, `dim T_x(X) = dim_x X`; the tangent space is measured over
the residue field, `dim_{κ(x)} 𝔪ₓ/𝔪ₓ²`, which is `dim_k T_x(X)` at a `k`-rational point.

The source fixes, at the head of the section (p. 62), the class of base fields it works over:
algebraically closed fields of characteristic zero. On that class this declaration is the
source's notion. It is stated more generally: `k` is any field, with no hypothesis. A statement
that means the source's notion carries the hypotheses that `k` is algebraically closed of
characteristic zero.
See more: Miličić, *Lectures on algebraic theory of D-modules*, p. 66, prose.
Catalogue: rt-def-smooth-variety-2. -/
structure IsSmoothVariety (f : X ⟶ Spec (.of k)) : Prop where
  locallyOfFiniteType : LocallyOfFiniteType f
  quasiCompact : QuasiCompact f
  isSeparated : IsSeparated f
  finrank_eq : ∀ x : X, IsClosed ({x} : Set X) →
    (Module.finrank (ResidueField (X.presheaf.stalk x)) (CotangentSpace (X.presheaf.stalk x)) :
      WithBot ℕ∞) = localTopologicalKrullDim x

/-- The ideal `J_p ⊆ 𝒪_{Y,p}` of the complement `Y ∖ ι(X)` at a point `p` of `Y`: the germs
vanishing at every generisation of `p` outside `ι(X)`, i.e. the intersection of the primes of
`𝒪_{Y,p}` whose point of `Y` is not in the image of `ι`.
See more: Bernstein, *Algebraic theory of D-modules*, §4.4, unnumbered (p. 32).
Catalogue: rt-def-regular-extension. -/
def Scheme.Hom.complementIdeal {Y : Scheme.{u}} (ι : X ⟶ Y) (p : Y) :
    Ideal (Y.presheaf.stalk p) :=
  ⨅ (q : PrimeSpectrum (Y.presheaf.stalk p)) (_ : Y.fromSpecStalk p q ∉ Set.range ι), q.asIdeal

/-- A regular extension of `X`: an open immersion `ι : X ⟶ Y` into a smooth variety
`g : Y ⟶ Spec k` whose boundary `X^∞ = Y ∖ X` is a divisor with normal crossings: at each closed
point `p` of `X^∞` the ideal `J_p` of `X^∞` is generated by a product of members of a regular
system of parameters `t₁, …, tₙ` of `𝒪_{Y,p}` (`n = dim 𝒪_{Y,p}`, `(t) = 𝔪_p`).

The source (§4, p. 32) does not make precise which form of the normal crossings condition is
meant. This structure takes the strict form: the parameters are taken in the Zariski local ring
`𝒪_{Y,p}`, so that each component of the boundary is nonsingular at each of its points, and a
boundary component that crosses itself is excluded (not proved here: a nodal curve in a smooth surface, at its node).
The reason is the use on p. 33, Step 1, where the boundary components are used together with
`D^ν`, which p. 32 defines only for a regular extension, a nonsingular variety: the components
are treated there as nonsingular. A statement about every regular extension therefore speaks
of this strict class, and not of a form in which the crossings are normal only over étale
neighbourhoods.
See more: Bernstein, *Algebraic theory of D-modules*, §4.4, unnumbered (p. 32).
Catalogue: rt-def-regular-extension. -/
structure IsRegularExtension {Y : Scheme.{u}} (ι : X ⟶ Y) (g : Y ⟶ Spec (.of k)) : Prop where
  isOpenImmersion : IsOpenImmersion ι
  isSmoothVariety : IsSmoothVariety g
  normalCrossings : ∀ p : Y, IsClosed ({p} : Set Y) → p ∉ Set.range ι →
    ∃ (n : ℕ) (t : Fin n → Y.presheaf.stalk p) (s : Finset (Fin n)),
      Ideal.span (Set.range t) = maximalIdeal (Y.presheaf.stalk p) ∧
      (n : WithBot ℕ∞) = ringKrullDim (Y.presheaf.stalk p) ∧
      ι.complementIdeal p = Ideal.span {∏ i ∈ s, t i}

end AlgebraicGeometry
