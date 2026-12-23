/-
The plus homology over the integers, for the canonical equivalence class of orientation systems.
-/
import Canon.HeegaardFloer.IntegralHomology
import Canon.HeegaardFloer.Invariance

/-!
# The plus homology over the integers

Over the integers the Floer complexes of a diagram depend on a system of orientations.  One
equivalence class of systems is singled out by the complex `CF^∞` with totally twisted
coefficients: for it the homology is the Laurent polynomials `ℤ[U, U⁻¹]`, every periodic class
acting by the power of `U` of half its Maslov index, with no sign.

The twisted complex is written on triples `(y, i, P)` of a generator, a level and an integer
function on the Heegaard surface.  For a fixed generator `x₀` the triples that count are those
where `P` is the domain of a class from `x₀` to `y` less a multiple of the surface, normalised to
vanish at the basepoint: such `P` stand for the elements of `H¹(Y; ℤ)`, a class of disks being
known up to spheres by its domain.  So no complete set of paths is chosen.

## Main definitions

* `HeegaardFloer.AnalyticDiagram.twistedInfinityDifferential D or J G`: the differential of the
  totally twisted complex `CF^∞`, on all triples.
* `HeegaardFloer.AnalyticDiagram.IsCanonicalOrientation D or s`: the system `or` is in the
  canonical class for the `Spin^c` structure `s`.
* `HeegaardFloer.IsPlusHomology o s V`: `V` is `HF⁺(Y, s)` with integer coefficients, over `ℤ[U]`.
-/

open scoped Manifold ContDiff Polynomial

noncomputable section

namespace HeegaardFloer

/-- The homology of the endomorphism `δ` on the elements supported in `V` is the group of Laurent
polynomials `ℤ[U, U⁻¹]`, written as finite combinations of exponents, so that each map `t` of the
basis with `R t k` acts as multiplication by `U ^ k`. -/
def HasLaurentHomology {B : Type*} (δ : Module.End ℤ (B →₀ ℤ)) (V : Set B)
    (R : (B → B) → ℤ → Prop) : Prop :=
  ∃ e : ↥(LinearMap.ker δ ⊓ Finsupp.supported ℤ ℤ V) →ₗ[ℤ] (ℤ →₀ ℤ), Function.Surjective e ∧
    (∀ v, e v = 0 ↔ (v : B →₀ ℤ) ∈ (Finsupp.supported ℤ ℤ V).map δ) ∧
    ∀ t k, R t k → ∀ v w : ↥(LinearMap.ker δ ⊓ Finsupp.supported ℤ ℤ V),
      (w : B →₀ ℤ) = Finsupp.mapDomain t (v : B →₀ ℤ) →
      e w = Finsupp.mapDomain (fun m : ℤ => m + k) (e v)

namespace AnalyticDiagram

section Model

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {X : Type*}
  [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  (q : (Fin d → S) → X) (a b : Fin d → Set S) (z : S)

/-- The class `φ` has multiplicity `n` at the basepoint and, less `n` times the surface, the
domain `P`: multiplicity `P p + n` at each point `p` off the curves, where alone the values of
`P` matter; on the curves `P` is zero. -/
def HasNormalizedDomain {x y : X}
    (φ : WhitneyClass (torus.model q a) (torus.model q b) x y) (n : ℤ) (P : S → ℤ) : Prop :=
  HasClassMultiplicity q a b z φ n ∧
    (∀ p ∉ (⋃ i, a i) ∪ ⋃ i, b i, HasClassMultiplicity q a b p φ (P p + n)) ∧
    ∀ p ∈ (⋃ i, a i) ∪ ⋃ i, b i, P p = 0

/-- The class `φ` leads from the triple `t` to the triple `u`: off the curves its only
multiplicity is the change of the function plus the drop of the level, and on them the function
stays. -/
def twistedInfinityDifferential.CarriesDomain {x y : X}
    (φ : WhitneyClass (torus.model q a) (torus.model q b) x y) (t u : ℤ × (S → ℤ)) : Prop :=
  (∀ p ∉ (⋃ i, a i) ∪ ⋃ i, b i, ∀ n,
      HasClassMultiplicity q a b p φ n ↔ n = u.2 p - t.2 p + (t.1 - u.1)) ∧
    ∀ p ∈ (⋃ i, a i) ∪ ⋃ i, b i, u.2 p = t.2 p

open Classical in
/-- The coefficient from the triple `t` to the triple `u`: the sum of the signs `w` of the disks
in the classes of index one that lead from `t` to `u`; zero when the level would rise. -/
def twistedInfinityDifferential.count (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (w : ∀ x y : ↥(torus.model q a ∩ torus.model q b),
      WhitneyClass (torus.model q a) (torus.model q b) (x : X) y →
        Set C(Metric.closedBall (0 : ℂ) 1, X) → ℤ)
    (t u : ↥(torus.model q a ∩ torus.model q b) × ℤ × (S → ℤ)) : ℤ :=
  if t.2.1 < u.2.1 then 0 else
    ∑ᶠ φ : WhitneyClass (torus.model q a) (torus.model q b) (t.1 : X) u.1,
      if integralHomology.IsCounted q a b z φ (t.2.1 - u.2.1) ∧
          twistedInfinityDifferential.CarriesDomain q a b φ t.2 u.2 then
        ∑ᶠ O ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus.model q a) (torus.model q b)
          (t.1 : X) u.1 φ, w t.1 u.1 φ O
      else 0

open Classical in
/-- The differential of the twisted complex in a model `X` of the symmetric product, for any
signs `w`: a triple goes to the combination of the triples with a generator in `G` by their
coefficients. -/
def twistedInfinityDifferential.model (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (w : ∀ x y : ↥(torus.model q a ∩ torus.model q b),
      WhitneyClass (torus.model q a) (torus.model q b) (x : X) y →
        Set C(Metric.closedBall (0 : ℂ) 1, X) → ℤ)
    (G : Set ↥(torus.model q a ∩ torus.model q b)) :
    Module.End ℤ (↥(torus.model q a ∩ torus.model q b) × ℤ × (S → ℤ) →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun t => ∑ᶠ u : ↥(torus.model q a ∩ torus.model q b) × ℤ × (S → ℤ),
    Finsupp.single u
      (if u.1 ∈ G then twistedInfinityDifferential.count q a b z J w t u else 0)

/-- The triples of the twisted complex at `x₀` on the generators in `G`: a generator `y` in `G`,
any level and the normalised domain of some class from `x₀` to `y`. -/
def twistedBasis.model (G : Set ↥(torus.model q a ∩ torus.model q b))
    (x₀ : ↥(torus.model q a ∩ torus.model q b)) :
    Set (↥(torus.model q a ∩ torus.model q b) × ℤ × (S → ℤ)) :=
  {t | t.1 ∈ G ∧ ∃ (ψ : WhitneyClass (torus.model q a) (torus.model q b) (x₀ : X) t.1) (n : ℤ),
    HasNormalizedDomain q a b z ψ n t.2.2}

/-- The map `f` of triples is to act as `U ^ k`: it is `U` itself, lowering the level, with
`k = 1`, or it is the translation by a class `ψ` from `x₀` to itself of Maslov index `2 k`, which
lowers the level by the multiplicity of `ψ` at the basepoint and adds its normalised domain. -/
def IsUPowerShift.model (x₀ : ↥(torus.model q a ∩ torus.model q b))
    (f : ↥(torus.model q a ∩ torus.model q b) × ℤ × (S → ℤ) →
      ↥(torus.model q a ∩ torus.model q b) × ℤ × (S → ℤ)) (k : ℤ) : Prop :=
  (k = 1 ∧ f = fun t => (t.1, t.2.1 - 1, t.2.2)) ∨
    ∃ (ψ : WhitneyClass (torus.model q a) (torus.model q b) (x₀ : X) x₀) (n : ℤ) (P : S → ℤ),
      HasNormalizedDomain q a b z ψ n P ∧ HasClassMaslovIndex q a b ψ (2 * k) ∧
      f = fun t => (t.1, t.2.1 - n, t.2.2 + P)

end Model

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o)

/-- The differential of the *complex `CF^∞` with totally twisted coefficients* of the diagram, on
the triples `(x, i, P)`: such a triple goes to the sum, over the generators `y` in `G` and the
classes `φ` of Maslov index one from `x` to `y`, of the signed count of the disks in `φ` times
`(y, i - n_z(φ), P + A(φ))`, with `A(φ)` the domain of `φ` less `n_z(φ)` times the surface.

See more: ozsvath-szabo-holomorphic-disks-three p.44
Convention: `e^h [x, i]` is a triple `(x, i, P)`, `P` the domain of a class from a fixed generator to `x` less a multiple of the surface, so no complete set of paths is chosen; it is given for all functions `P` and any path and set `G`, defaults as in `AnalyticDiagram.integralHomology`. -/
def twistedInfinityDifferential (or : D.Orientations) (J : D.StructurePath)
    (G : Set D.Generator) : Module.End ℤ (D.Generator × ℤ × (D.Surface → ℤ) →₀ ℤ) :=
  twistedInfinityDifferential.model SymmetricProductSpace.mk (Set.range ∘ D.lower)
    (Set.range ∘ D.upper) D.basepoint J (fun _ _ φ O => CoherentOrientation.diskSign or J φ O) G

/-- The triples of the twisted complex of the diagram at `x₀`. -/
def twistedBasis (G : Set D.Generator) (x₀ : D.Generator) :
    Set (D.Generator × ℤ × (D.Surface → ℤ)) :=
  twistedBasis.model SymmetricProductSpace.mk (Set.range ∘ D.lower) (Set.range ∘ D.upper)
    D.basepoint G x₀

/-- The map `f` of the triples of the diagram is to act as `U ^ k` at `x₀`. -/
def IsUPowerShift (x₀ : D.Generator)
    (f : D.Generator × ℤ × (D.Surface → ℤ) → D.Generator × ℤ × (D.Surface → ℤ)) (k : ℤ) : Prop :=
  IsUPowerShift.model SymmetricProductSpace.mk (Set.range ∘ D.lower) (Set.range ∘ D.upper)
    D.basepoint x₀ f k

variable [CompactSpace M]

/-- The system of orientations `or` is in the *canonical equivalence class* for the `Spin^c`
structure `s`: the diagram is strongly admissible for `s`, and for a generic path the homology of
the totally twisted complex `CF^∞` of `s` is `ℤ[U, U⁻¹]`, `U` acting as itself and each class of
`H¹(Y; ℤ)` as the power of `U` of half the Maslov index of its periodic class, with no sign.  For
a torsion `s` this says that `H¹(Y; ℤ)` acts trivially.

See more: ozsvath-szabo-holomorphic-disks-three p.71 ; ozsvath-szabo-holomorphic-disks-three p.66
Convention: read for each `s` by itself, only a system on its generators mattering; for non-torsion `s` the class is fixed by the power of `U` in the remark after the theorem, without sign; every generator of `s` is a base point; existence and uniqueness are the theorem, not used. -/
def IsCanonicalOrientation (or : D.Orientations) (s : Manifold.VectorFieldClass (𝓡 3) M) : Prop :=
  D.IsAdmissibleFor .infinity s ∧ (D.spinGenerators s).Nonempty ∧
    D.HoldsForGenericPath fun J => ∀ x₀ ∈ D.spinGenerators s,
      HasLaurentHomology (D.twistedInfinityDifferential or J (D.spinGenerators s))
        (D.twistedBasis (D.spinGenerators s) x₀) (D.IsUPowerShift x₀)

end AnalyticDiagram

/-- The module `V` over `ℤ[U]` is the *plus Heegaard Floer homology* `HF⁺(Y, s)` with integer
coefficients of the oriented three-manifold `(Y, o)` in the `Spin^c` structure `s`: for a pointed
diagram of `(Y, o)` with a system of orientations in the canonical class and a generic path, `V`
is isomorphic over `ℤ[U]` to the homology of `CF⁺` on the generators of `s`.

See more: ozsvath-szabo-holomorphic-disks p.40 ; ozsvath-szabo-holomorphic-disks p.36
See more: ozsvath-szabo-holomorphic-disks-three p.66
Convention: the orientation system is the canonical one, so the diagram is strongly admissible, which implies the weak admissibility that `+` needs; the module is ungraded; it holds when some diagram gives `V`, and that all do is the invariance theorem, which the definition does not use. -/
def IsPlusHomology {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (o : Manifold.Orientation (𝓡 3) Y) (s : Manifold.VectorFieldClass (𝓡 3) Y)
    (V : ModuleCat ℤ[X]) : Prop :=
  ∃ (D : AnalyticDiagram o) (or : D.Orientations), D.IsCanonicalOrientation or s ∧
    D.HoldsForGenericPath fun J =>
      Nonempty (D.integralHomology or J .plus (D.spinGenerators s) ≃ₗ[ℤ[X]] V)

end HeegaardFloer
