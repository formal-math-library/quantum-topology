import Canon.AlgebraicGeometry.Variety.Rationality
import Canon.AlgebraicGeometry.Brauer.Basic
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.RingTheory.Kaehler.Basic

universe u

open CategoryTheory Limits Filter Order

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- A rational curve in a `k`-scheme `X`: a (possibly constant) `k`-rational map `ℙ¹ ⇢ X`, i.e. a
`k`-rational map `𝔸¹_k ⇢ X` from the dense open `𝔸¹ ⊆ ℙ¹`.

Original citation: Poonen, Rational Points on Varieties, §9.2.3.
See more: Liedtke, Algebraic surfaces in positive characteristic, arXiv:0912.4291, 12.1.
Catalogue: nt-def-rational-curve. -/
def RationalCurve (f : X ⟶ Spec (.of k)) : Type u :=
  letI : X.Over (Spec (.of k)) := ⟨f⟩
  {φ : 𝔸(ULift.{u} (Fin 1); Spec (.of k)) ⤏ X // φ.IsOver (Spec (.of k))}

/-- An algebraic family of rational curves in `X` parametrised by a `k`-scheme `g : B ⟶ Spec k`:
a `k`-rational map `F : B × ℙ¹ ⇢ X`, i.e. `𝔸¹_B ⇢ X`. Poonen's `B` is a variety over `k`.

Original citation: Poonen, Rational Points on Varieties, §9.2.3.
See more: Liedtke, Algebraic surfaces in positive characteristic, arXiv:0912.4291, 12.1.
Catalogue: nt-def-algebraic-family-of-rational-curves. -/
def FamilyOfRationalCurves {B : Scheme.{u}} (g : B ⟶ Spec (.of k)) (f : X ⟶ Spec (.of k)) :
    Type u :=
  letI : 𝔸(ULift.{u} (Fin 1); B).Over (Spec (.of k)) := ⟨𝔸(ULift.{u} (Fin 1); B) ↘ B ≫ g⟩
  letI : X.Over (Spec (.of k)) := ⟨f⟩
  {F : 𝔸(ULift.{u} (Fin 1); B) ⤏ X // F.IsOver (Spec (.of k))}

/-- Two points `x, x'` of a `k`-scheme `X` can be joined by a rational curve if some rational
curve `φ` passes through both: both lie in the closure of the image of a representative of `φ`.

Original citation: Poonen, Rational Points on Varieties, §9.2.3.
See more: Liedtke, Algebraic surfaces in positive characteristic, arXiv:0912.4291, 12.1.
Catalogue: nt-def-points-joined-by-a-rational-curve. -/
def IsJoinedByRationalCurve (f : X ⟶ Spec (.of k)) (x x' : X) : Prop :=
  ∃ (φ : RationalCurve f) (ψ : 𝔸(ULift.{u} (Fin 1); Spec (.of k)).PartialMap X),
    ψ.toRationalMap = φ.1 ∧ x ∈ closure (Set.range ψ.hom) ∧ x' ∈ closure (Set.range ψ.hom)

/-- An integral `k`-scheme `X` is rationally connected if for some `k`-variety `B` a family
`F : B × ℙ¹ ⇢ X` makes `(b, t, t') ↦ (F(b, t), F(b, t'))` dominant: for a representative
`ψ : U → X` of `F`, `U ⊆ 𝔸¹_B`, the map `U ×_B U → X ×_k X` has dense image.

Original citation: Poonen, Rational Points on Varieties, Definition 9.2.12.
See more: Debarre, Rational curves on algebraic varieties (GAeL), Definition 2.20; Abramovich,
Birational geometry for number theorists, arXiv:math/0701105, Definition 1.3.2.
Catalogue: nt-def-rationally-connected-variety. -/
def IsRationallyConnected (f : X ⟶ Spec (.of k)) : Prop :=
  ∃ (_ : IsIntegral X) (B : Scheme.{u}) (g : B ⟶ Spec (.of k)), IsAlgebraicScheme g ∧
    IsSeparated g ∧ ∃ (F : FamilyOfRationalCurves g f)
      (ψ : 𝔸(ULift.{u} (Fin 1); B).PartialMap X)
      (hψ : ψ.hom ≫ f = (ψ.domain.ι ≫ 𝔸(ULift.{u} (Fin 1); B) ↘ B) ≫ g),
      ψ.toRationalMap = F.1 ∧ IsDominant (pullback.lift (pullback.fst _ _ ≫ ψ.hom)
        (pullback.snd _ _ ≫ ψ.hom)
        (by rw [Category.assoc, Category.assoc, hψ]; exact pullback.condition_assoc g) :
          pullback (ψ.domain.ι ≫ 𝔸(ULift.{u} (Fin 1); B) ↘ B)
            (ψ.domain.ι ≫ 𝔸(ULift.{u} (Fin 1); B) ↘ B) ⟶ pullback f f)

/-- An integral `k`-scheme `X` is separably rationally connected if for some `k`-variety `B` a
family `F : B × ℙ¹ ⇢ X` makes `(b, t, t') ↦ (F(b, t), F(b, t'))` separably dominant: the map
`U ×_B U → X ×_k X` of a representative has dense image and is smooth on a dense open.

Original citation: Poonen, Rational Points on Varieties, §9.2.3.
See more: Debarre, Rational curves on algebraic varieties (GAeL), Definition 2.20; Abramovich,
Birational geometry for number theorists, arXiv:math/0701105, Definition 1.3.2.
Catalogue: nt-def-separably-rationally-connected-variety. -/
def IsSeparablyRationallyConnected (f : X ⟶ Spec (.of k)) : Prop :=
  ∃ (_ : IsIntegral X) (B : Scheme.{u}) (g : B ⟶ Spec (.of k)), IsAlgebraicScheme g ∧
    IsSeparated g ∧ ∃ (F : FamilyOfRationalCurves g f)
      (ψ : 𝔸(ULift.{u} (Fin 1); B).PartialMap X)
      (hψ : ψ.hom ≫ f = (ψ.domain.ι ≫ 𝔸(ULift.{u} (Fin 1); B) ↘ B) ≫ g),
      ψ.toRationalMap = F.1 ∧
      let Φ : pullback (ψ.domain.ι ≫ 𝔸(ULift.{u} (Fin 1); B) ↘ B)
          (ψ.domain.ι ≫ 𝔸(ULift.{u} (Fin 1); B) ↘ B) ⟶ pullback f f :=
        pullback.lift (pullback.fst _ _ ≫ ψ.hom) (pullback.snd _ _ ≫ ψ.hom)
          (by rw [Category.assoc, Category.assoc, hψ]; exact pullback.condition_assoc g)
      IsDominant Φ ∧ ∃ V : Scheme.Opens _, Dense (SetLike.coe V) ∧ Smooth (V.ι ≫ Φ)

/-- An integral `k`-scheme `X` is rationally chain connected if there are a `k`-variety `B`, a
proper `π : C → B` whose closed fibres `C_b` are connected unions of rational curves, and a rational
map `ψ : C ⇢ X` over `k`, defined on `U ⊆ C`, such that `U ×_B U → X ×_k X` has dense image.

* `C_b` is a union of rational curves if each of its points, generic points included, lies on a
  `κ(b)`-rational curve in `C_b`. For algebraically closed `k`, the usual case, `κ(b) = k`;
  for other fields this is the property over `k` itself, not over an algebraic closure.
* The usual definition does not say where `ψ` is defined. Here `U ∩ C_b` has to be connected (or empty) for
  every closed `b`. Otherwise `ψ` might send two curves of `C_b` that meet in one node to any two
  points of `X`, and every variety would be rationally chain connected.

Original citation: Poonen, Rational Points on Varieties, Definition 9.2.16.
See more: Debarre, Rational curves on algebraic varieties (GAeL), Definition 2.45.
Catalogue: nt-def-rationally-chain-connected-variety. -/
def IsRationallyChainConnected (f : X ⟶ Spec (.of k)) : Prop :=
  ∃ (_ : IsIntegral X) (B C : Scheme.{u}) (g : B ⟶ Spec (.of k)) (π : C ⟶ B),
    IsAlgebraicScheme g ∧ IsSeparated g ∧ IsProper π ∧
    (∀ b : B, IsClosed ({b} : Set B) → ConnectedSpace (π.fiber b) ∧
      ∀ c, IsJoinedByRationalCurve (π.fiberToSpecResidueField b) c c) ∧
    ∃ (ψ : C.PartialMap X) (hψ : ψ.hom ≫ f = (ψ.domain.ι ≫ π) ≫ g),
      (∀ b : B, IsClosed ({b} : Set B) → PreconnectedSpace ((ψ.domain.ι ≫ π).fiber b)) ∧
      IsDominant (pullback.lift (pullback.fst _ _ ≫ ψ.hom) (pullback.snd _ _ ≫ ψ.hom)
        (by rw [Category.assoc, Category.assoc, hψ]; exact pullback.condition_assoc g) :
          pullback (ψ.domain.ι ≫ π) (ψ.domain.ι ≫ π) ⟶ pullback f f)

/-- Fano data on an integral locally Noetherian `k`-scheme `X`: `n = dim X`, a nonzero rational
top form `ω ∈ ⋀ⁿ Ω_{k(X)/k}`, the anticanonical divisor `-K = -div ω` (at a codimension-one
point `x`, `g • ω ∈ ⋀ⁿ Ω_{𝒪_{X,x}/k}` iff `(-K)(x) ≤ ord_x g`), and ampleness of `-K`.

Original citation: Poonen, Rational Points on Varieties, Definition 9.2.19.
See more: Fehm and Javanpeykar, Hilbert properties of varieties, arXiv:2511.18431, 6.2; Araujo and
Kollár, Rational curves on varieties, arXiv:math/0203173, Example 6; Debarre, Introduction to Mori
theory, 7.2.
Catalogue: nt-def-fano-variety. -/
structure FanoData [IsIntegral X] [IsLocallyNoetherian X] (f : X ⟶ Spec (.of k)) where
  /-- The dimension `n` of `X`. -/
  dim : ℕ
  /-- `n` is the Krull dimension of `X`. -/
  dim_eq : topologicalKrullDim X = dim
  /-- A nonzero rational top form `ω`. -/
  form : letI : Nonempty (⊤ : X.Opens) := ⟨⟨Classical.arbitrary X, trivial⟩⟩
    letI : Algebra k X.functionField :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.germToFunctionField ⊤).hom.toAlgebra
    ⋀[X.functionField]^dim (Ω[X.functionField⁄k])
  /-- `ω ≠ 0`. -/
  form_ne_zero : form ≠ 0
  /-- The anticanonical divisor `-K = -div ω`. -/
  antiCanonical : AlgebraicCycle X ℤ
  /-- `-K` is supported in codimension one. -/
  antiCanonical_mem : antiCanonical ∈ X.divisors
  /-- `(-K)(x) = -ord_x ω`, `ord_x ω` measured against `⋀ⁿ Ω_{𝒪_{X,x}/k}`. -/
  antiCanonical_spec : letI : Nonempty (⊤ : X.Opens) := ⟨⟨Classical.arbitrary X, trivial⟩⟩
    letI : Algebra k X.functionField :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.germToFunctionField ⊤).hom.toAlgebra
    ∀ x : X, coheight x = 1 → ∀ g : X.functionField, g ≠ 0 →
      (g • form ∈ AddSubmonoid.closure {η | ∃ (c : X.presheaf.stalk x)
        (a : Fin dim → X.presheaf.stalk x), η = algebraMap _ X.functionField c •
          exteriorPower.ιMulti X.functionField dim
            (fun i ↦ KaehlerDifferential.D k X.functionField (algebraMap _ _ (a i)))} ↔
        antiCanonical x ≤ Scheme.ord g x)
  /-- `-K` is ample: affine `X ∖ Supp E`, `0 ≤ E ∼ -mK`, `m ≥ 1`, cover `X`. -/
  ample : ∀ x : X, ∃ (m : ℕ) (E : AlgebraicCycle X ℤ) (U : X.Opens), 0 < m ∧ E ∈ X.divisors ∧
    0 ≤ E ∧ X.LinearlyEquivalent E (m • antiCanonical) ∧ IsAffineOpen U ∧ x ∈ U ∧
    ∀ P, P ∈ U ↔ ∀ y, y ⤳ P → E y = 0

/-- A `k`-scheme `X` is Fano if it is nice (smooth, proper, geometrically integral) and its
anticanonical sheaf `ω_X^{⊗(-1)}` is ample: it carries `FanoData`.

Original citation: Poonen, Rational Points on Varieties, Definition 9.2.19.
See more: Araujo and Kollár, Rational curves on varieties, arXiv:math/0203173, Example 6; Fehm and
Javanpeykar, Hilbert properties of varieties, arXiv:2511.18431, 6.2; Debarre, Introduction to Mori
theory, 7.2.
Catalogue: nt-def-fano-variety. -/
def IsFano (f : X ⟶ Spec (.of k)) : Prop :=
  Smooth f ∧ IsProper f ∧ GeometricallyIntegral f ∧
    ∃ (_ : IsIntegral X) (_ : IsLocallyNoetherian X), Nonempty (FanoData f)

/-- The degree `(-K)ⁿ` of a Fano variety: the volume `lim_t n! · dim_k L(-tK) / tⁿ` of `-K`,
`L(D) = {g ∈ k(X) : div g + D ≥ 0}` (asymptotic Riemann–Roch for the ample `-K`).

Original citation: Poonen, Rational Points on Varieties, p. 264.
See more: Stacks Project, Varieties, Definition 33.45.10 and Proposition 33.45.13, with L = ω^{-1}.
Catalogue: nt-def-degree-of-a-fano-variety. -/
noncomputable def FanoData.degree [IsIntegral X] [IsLocallyNoetherian X]
    {f : X ⟶ Spec (.of k)} (F : FanoData f) : ℝ :=
  letI : Nonempty (⊤ : X.Opens) := ⟨⟨Classical.arbitrary X, trivial⟩⟩
  letI : Algebra k X.functionField :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.germToFunctionField ⊤).hom.toAlgebra
  limUnder atTop fun t : ℕ ↦ (F.dim.factorial : ℝ) * Module.finrank k (Submodule.span k
    {g : X.functionField | g ≠ 0 ∧ ∀ x, 0 ≤ (t : ℤ) * F.antiCanonical x + Scheme.ord g x}) /
      (t : ℝ) ^ F.dim

end AlgebraicGeometry
