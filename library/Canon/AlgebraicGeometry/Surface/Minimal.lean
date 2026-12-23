import Canon.AlgebraicGeometry.AbelianVariety.GroupVariety
import Canon.AlgebraicGeometry.Surface.Basic
import Canon.AlgebraicGeometry.Variety.Geometric
import Canon.AlgebraicGeometry.Variety.RationallyConnected
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.SetTheory.Cardinal.ENat

universe u

open CategoryTheory Limits Order MonoidalCategory CartesianMonoidalCategory MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}}

namespace Scheme

/-- A regular surface `X` is relatively minimal if each proper birational morphism from `X` to a regular
surface is an isomorphism. Birational means that it restricts to an isomorphism over a dense open subset
whose preimage is dense.

Original citation: Poonen, Rational Points on Varieties, Definition 9.3.5.
See more: Stacks Project, Definition 8.4.
Catalogue: nt-def-minimal-surface-algebraic-geometry. -/
def IsRelativelyMinimal (X : Scheme.{u}) : Prop :=
  X.IsRegularSurface ∧ ∀ (Y : Scheme.{u}) (f : X ⟶ Y), Y.IsRegularSurface → IsProper f →
    (∃ V : Y.Opens, Dense (V : Set Y) ∧ Dense ((f ⁻¹ᵁ V : X.Opens) : Set X) ∧ IsIso (f ∣_ V)) →
      IsIso f

/-- A regular surface `X` over `S` is minimal if it is relatively minimal and every birational map
`Y ⇢ X` over `S` from a regular surface `Y` over `S` is a morphism over `S`. For surfaces over a field
`S` is its spectrum. A base is needed. Without one no surface of finite type over `ℚ` would be
minimal, because it is birational to surfaces which also have points of positive characteristic.

Original citation: Poonen, Rational Points on Varieties, Definition 9.3.5.
See more: Stacks Project, Definition 8.4.
Catalogue: nt-def-minimal-surface-algebraic-geometry. -/
def IsMinimal {S : Scheme.{u}} (s : X ⟶ S) : Prop :=
  X.IsRelativelyMinimal ∧ ∀ (Y : Scheme.{u}) (t : Y ⟶ S) (e : Y.PartialIso X), e.IsOver t s →
    Y.IsRegularSurface → ∃ g : Y ⟶ X, g ≫ s = t ∧ g.toRationalMap = e.toRationalMap

/-- A regular surface `X` with a proper `s : X ⟶ S` is relatively minimal over `S` if every proper
birational `S`-morphism from `X` to a regular surface proper over `S` is an isomorphism.

Original citation: Poonen, Rational Points on Varieties, §9.3.1.6.
See more: Stacks Project, chapter Models.
Catalogue: nt-def-relatively-minimal-and-minimal-surfaces-fibered-over-a-base. -/
def IsRelativelyMinimalOver {S : Scheme.{u}} (s : X ⟶ S) : Prop :=
  X.IsRegularSurface ∧ IsProper s ∧ ∀ (Y : Scheme.{u}) (t : Y ⟶ S) (f : X ⟶ Y), f ≫ t = s →
    Y.IsRegularSurface → IsProper t → IsProper f →
    (∃ V : Y.Opens, Dense (V : Set Y) ∧ Dense ((f ⁻¹ᵁ V : X.Opens) : Set X) ∧ IsIso (f ∣_ V)) →
      IsIso f

/-- A regular surface `X` proper over `S` is minimal over `S` if it is relatively minimal over `S`
and every birational `S`-map `Y ⇢ X` from a regular surface proper over `S` is an `S`-morphism.

Original citation: Poonen, Rational Points on Varieties, §9.3.1.6.
See more: Stacks Project, chapter Models.
Catalogue: nt-def-relatively-minimal-and-minimal-surfaces-fibered-over-a-base. -/
def IsMinimalOver {S : Scheme.{u}} (s : X ⟶ S) : Prop :=
  IsRelativelyMinimalOver s ∧ ∀ (Y : Scheme.{u}) (t : Y ⟶ S) (e : Y.PartialIso X), e.IsOver t s →
    Y.IsRegularSurface → IsProper t → ∃ g : Y ⟶ X, g ≫ s = t ∧ g.toRationalMap = e.toRationalMap

end Scheme
open Scheme

/-- `K` is a canonical divisor of an integral locally Noetherian `k`-scheme `X` of dimension `n`:
`K = div ω` for a nonzero rational top form `ω ∈ ⋀ⁿ Ω_{k(X)/k}`; at a codimension-one point `x`,
`g • ω ∈ ⋀ⁿ Ω_{𝒪_{X,x}/k}` iff `-K(x) ≤ ord_x g`.

Original citation: Poonen, Rational Points on Varieties, §9.1.
See more: Poonen, Lectures on rational points on curves, Definition 2.3.4; Ranganathan, Eight Weeks of
Algebraic Geometry, Definition 16.11 (reference: [Iit82, §10.5]).
Catalogue: nt-def-kodaira-dimension-2. -/
def IsCanonicalDivisor [IsIntegral X] [IsLocallyNoetherian X] (f : X ⟶ Spec (.of k))
    (K : AlgebraicCycle X ℤ) : Prop :=
  letI : Nonempty (⊤ : X.Opens) := ⟨⟨Classical.arbitrary X, trivial⟩⟩
  letI : Algebra k X.functionField :=
    ((ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.germToFunctionField ⊤).hom.toAlgebra
  K ∈ X.divisors ∧ ∃ (n : ℕ) (ω : ⋀[X.functionField]^n (Ω[X.functionField⁄k])),
    topologicalKrullDim X = n ∧ ω ≠ 0 ∧ ∀ x : X, coheight x = 1 → ∀ g : X.functionField, g ≠ 0 →
      (g • ω ∈ AddSubmonoid.closure {η | ∃ (c : X.presheaf.stalk x)
        (a : Fin n → X.presheaf.stalk x), η = algebraMap _ X.functionField c •
          exteriorPower.ιMulti X.functionField n
            (fun i ↦ KaehlerDifferential.D k X.functionField (algebraMap _ _ (a i)))} ↔
        -K x ≤ ord g x)

/-- The Kodaira dimension `κ(X) ∈ {−∞, 0, 1, …}` of a `k`-scheme `X`: the supremum over canonical
divisors `K`, `m ≥ 1` and `g₀ ∈ L(mK) = H⁰(X, ω^{⊗m}) ∖ 0` of the transcendence degree over `k`
of `k[g/g₀ : g ∈ L(mK)]`, the dimension of `φ_m(X)`; `⊥ = −∞` when every `L(mK)` is zero.

Original citation: Poonen, Rational Points on Varieties, §9.1.
See more: Abramovich, Birational geometry for number theorists, arXiv:math/0701105, Definition 1.1.2,
Propositions 1.1.3 and 1.1.5 (reference: [Iit82, §10.5]); Salamon, Spin Geometry and Seiberg-Witten
Invariants.
Catalogue: nt-def-kodaira-dimension-2. -/
noncomputable def kodairaDimension [IsIntegral X] [IsLocallyNoetherian X]
    (f : X ⟶ Spec (.of k)) : WithBot ℕ∞ :=
  letI : Nonempty (⊤ : X.Opens) := ⟨⟨Classical.arbitrary X, trivial⟩⟩
  letI : Algebra k X.functionField :=
    ((ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.germToFunctionField ⊤).hom.toAlgebra
  ⨆ (K : AlgebraicCycle X ℤ) (_ : IsCanonicalDivisor f K) (m : ℕ) (_ : 0 < m)
    (g₀ : X.functionField) (_ : g₀ ≠ 0 ∧ ∀ x, 0 ≤ ord g₀ x + m * K x),
    ((Cardinal.toENat (Algebra.trdeg k (Algebra.adjoin k
      ((· / g₀) '' {g | g ≠ 0 ∧ ∀ x, 0 ≤ ord g x + m * K x}))) : ℕ∞) : WithBot ℕ∞)

/-- The Kodaira dimension of a `k`-scheme `X` birational to a nice `k`-variety `Y`: `κ(X) := κ(Y)`,
the supremum of `κ(Y)` over all such `Y` (independent of `Y`; `⊥` if there is none).

Original citation: Poonen, Rational Points on Varieties, Definition 9.1.3.
See more: Liedtke, Algebraic surfaces in positive characteristic, arXiv:0912.4291, §4.4; Wikipedia,
Kodaira dimension.
Catalogue: nt-def-kodaira-dimension. -/
noncomputable def birationalKodairaDimension (f : X ⟶ Spec (.of k)) : WithBot ℕ∞ :=
  ⨆ (Y : Scheme.{u}) (g : Y ⟶ Spec (.of k)) (_ : g.IsNice) (_ : IsIntegral Y)
    (_ : IsLocallyNoetherian Y) (_ : BirationalOver f g), kodairaDimension g

/-- A `k`-scheme `X` is of general type (pseudo-canonical) if `κ(X) = dim X`: some nice `Y`
birational to `X` has `κ(Y) = dim X`.

Original citation: Poonen, Rational Points on Varieties, Definition 9.1.4.
See more: Fehm–Javanpeykar, Hilbert properties of varieties, arXiv:2511.18431, §1, paragraphs after
Question 1.35; also Abramovich, Birational geometry for number theorists, arXiv:math/0701105,
Definition 1.1.8; Nicolaescu, Notes on Seiberg-Witten Theory; Liedtke, Algebraic surfaces in
positive characteristic, arXiv:0912.4291, §4.4.
Catalogue: nt-def-general-type. -/
def IsGeneralType (f : X ⟶ Spec (.of k)) : Prop :=
  ∃ (Y : Scheme.{u}) (g : Y ⟶ Spec (.of k)) (_ : IsIntegral Y) (_ : IsLocallyNoetherian Y),
    g.IsNice ∧ BirationalOver f g ∧ kodairaDimension g = topologicalKrullDim X

/-- A nice variety `X` over an algebraically closed field `k`, of any dimension, is a minimal model
if its canonical divisor `K` is nef.

Original citation: Poonen, Rational Points on Varieties, Definition 9.3.17.
See more: Debarre, Introduction to Mori theory, §8.8, opening; Abramovich, Birational geometry for
number theorists, arXiv:math/0701105, Conjecture 3.4.3.
Catalogue: nt-def-minimal-model. -/
def IsMinimalModel [IsAlgClosed k] (f : X ⟶ Spec (.of k)) : Prop :=
  f.IsNice ∧ ∃ (_ : IsIntegral X) (_ : IsLocallyNoetherian X) (K : AlgebraicCycle X ℤ),
    IsCanonicalDivisor f K ∧ IsNef f K

/-- `π : X ⟶ C` is the ruled surface `P(E) → C` of a rank-2 vector bundle `E` on a nice curve `C`:
a Zariski-locally trivial `ℙ¹`-bundle, `π⁻¹(U) ≅ ℙ¹_R = Proj R[x₀, x₁]` over `Spec R ≅ U`.

Original citation: Poonen, Rational Points on Varieties, §9.3.2.1.
See more: Debarre, Introduction to Mori theory, Definition 5.4, Theorem 5.3; Wikipedia, Projective
bundle.
Catalogue: nt-con-ruled-surface. -/
def IsRuledSurface {C : Scheme.{u}} (c : C ⟶ Spec (.of k)) (π : X ⟶ C) : Prop :=
  c.IsNice ∧ topologicalKrullDim C = 1 ∧
    ∀ x : C, ∃ (R : CommRingCat.{u}) (U : C.Opens) (e : Spec R ≅ U)
      (t : (π ⁻¹ᵁ U).toScheme ≅ Proj (homogeneousSubmodule (Fin 2) R)), x ∈ U ∧
      t.hom ≫ Proj.toSpecZero _ ≫ Spec.map (CommRingCat.ofHom (algebraMap R _)) ≫ e.hom = π ∣_ U

/-- Bielliptic data on `X` over an algebraically closed `k`: elliptic curves `E₁, E₂`, a finite
subgroup scheme `G ⊆ E₁` acting on `E₂` with `E₂/G ≅ ℙ¹_k`, and `E₁ × E₂ → X` a `G`-torsor for
`g · (x, y) = (g + x, g · y)`, so `X ≅ (E₁ × E₂)/G`.

Original citation: Poonen, Rational Points on Varieties, Definition 8.6.2.
See more: Liedtke, Algebraic surfaces in positive characteristic, arXiv:0912.4291, §7.4, Definition
7.6 and following; Salamon, Spin Geometry and Seiberg-Witten Invariants.
Catalogue: nt-def-bielliptic-surface. -/
structure BiellipticData [IsAlgClosed k] (f : X ⟶ Spec (.of k)) where
  /-- The elliptic curves `E₁`, `E₂` and the finite group scheme `G`. -/
  (E₁ E₂ G : Over (Spec (.of k)))
  /-- The group structure of `E₁`: its unit is the origin of the elliptic curve. -/
  [grpE₁ : GrpObj E₁]
  /-- The group structure of `E₂`: its unit is the origin of the elliptic curve. -/
  [grpE₂ : GrpObj E₂]
  /-- The group structure of the finite group scheme `G`. -/
  [grpG : GrpObj G]
  /-- `E₁` and `E₂` are elliptic curves: one-dimensional abelian varieties (`IsAbelianVariety`). -/
  elliptic : (IsAbelianVariety E₁ ∧ topologicalKrullDim E₁.left = 1) ∧
    (IsAbelianVariety E₂ ∧ topologicalKrullDim E₂.left = 1)
  /-- `G` is finite over `k`. -/
  finite : IsFinite G.hom
  /-- `G ⊆ E₁` as a closed subgroup scheme. -/
  ι : G ⟶ E₁
  /-- `ι : G ⟶ E₁` is a closed immersion. -/
  ι_closed : IsClosedImmersion ι.left
  /-- `ι : G ⟶ E₁` is a homomorphism of group objects. -/
  ι_hom : IsMonHom ι
  /-- The action `ModObj.smul : G ⊗ E₂ ⟶ E₂` of `G` on `E₂`, unital (`1 · y = y`) and
  associative (`(g h) · y = g · (h · y)`). -/
  [modE₂ : ModObj G E₂]
  /-- `E₂ → E₂/G ≅ ℙ¹_k`, a coequalizer of the action and the projection. -/
  q : E₂ ⟶ Over.mk (Proj.toSpecZero (homogeneousSubmodule (Fin 2) k) ≫
    Spec.map (CommRingCat.ofHom (algebraMap k _)))
  /-- `q` is `G`-invariant: `q (g · y) = q y`. -/
  q_inv : ModObj.smul (M := G) (X := E₂) ≫ q = snd G E₂ ≫ q
  /-- `q` is the coequalizer of the action and the projection `G × E₂ ⟶ E₂`: `E₂/G ≅ ℙ¹_k`. -/
  q_quotient : Nonempty (IsColimit (Cofork.ofπ q q_inv))
  /-- The quotient map `E₁ × E₂ → X`. -/
  π : E₁ ⊗ E₂ ⟶ Over.mk f
  /-- `π` is `G`-invariant for `g · (x, y) = (ι g + x, g · y)`. -/
  π_inv : lift (lift (fst G _ ≫ ι) (snd G _ ≫ fst _ _) ≫ MonObj.mul)
    (lift (fst G _) (snd G _ ≫ snd _ _) ≫ ModObj.smul (M := G) (X := E₂)) ≫ π =
      snd G (E₁ ⊗ E₂) ≫ π
  /-- `π` is flat. -/
  π_flat : Flat π.left
  /-- `π` is surjective. -/
  π_surjective : Surjective π.left
  /-- `π` is a `G`-torsor: `(g, p) ↦ (g · p, p)` is an isomorphism `G × P ≅ P ×_X P`. -/
  π_torsor : IsIso (pullback.lift _ _ π_inv)

/-- A `k`-scheme `X` is bielliptic if its base change `X_{kᵃˡ}` to `kᵃˡ = AlgebraicClosure k` is
`(E₁ × E₂)/G` for bielliptic data over `kᵃˡ`.

Original citation: Poonen, Rational Points on Varieties, Definition 8.6.2.
See more: Liedtke, Algebraic surfaces in positive characteristic, arXiv:0912.4291, §7.4, Definition
7.6 and following; Salamon, Spin Geometry and Seiberg-Witten Invariants.
Catalogue: nt-def-bielliptic-surface. -/
def IsBielliptic (f : X ⟶ Spec (.of k)) : Prop :=
  Nonempty (BiellipticData
    (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))))

end AlgebraicGeometry
