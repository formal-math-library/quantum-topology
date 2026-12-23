/-
Embedded contact homology over the field with two elements.
-/
import Canon.EmbeddedContact.Index
import Canon.HeegaardFloer.Holomorphic.GenericPath
import Canon.MonopoleFloer.FloerComplex
import Mathlib.Data.ZMod.Basic

/-!
# Embedded contact homology

For a contact form with nondegenerate Reeb dynamics and a compatible almost complex structure `J`
the embedded contact complex of a class `Γ` in first homology is spanned over the field with two
elements by the admissible orbit sets of class `Γ`.  The differential counts, modulo two and modulo
translation, the currents of embedded contact index one.

## Main definitions

* `EmbeddedContact.differential α J Γ`: the differential of the complex of the class `Γ`.
* `EmbeddedContact.homology α J Γ`: cycles modulo boundaries.
* `EmbeddedContact.IsEmbeddedContactHomologyModTwo o α Γ V`: `V` is the homology for generic `J`.
-/

universe u

open scoped Manifold ContDiff
open Set

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
  (J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x)
  (Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))

/-- The generators of the complex of the class `Γ`: the admissible orbit sets of total class
`Γ`. -/
def Generator : Type u :=
  {m : Set M →₀ ℕ // Manifold3.IsAdmissibleOrbitSet α m ∧ Manifold3.HasOrbitSetClass α m Γ}

/-- The moduli space of currents of index one from `p` to `m`, divided by translation: the sets of
all translates of such a current. -/
def unparametrisedModuli (p m : Set M →₀ ℕ) : Set (Set (Set (ℝ × M) →₀ ℕ)) :=
  (fun 𝒞 => range fun c : ℝ => translate c 𝒞) ''
    {𝒞 | IsCurrent α J p m 𝒞 ∧ ∀ I, HasECHIndex α J p m 𝒞 I ↔ I = 1}

/-- The number modulo two of the currents of index one from the generator `p` to the generator
`m`, up to translation. -/
def countModTwo (p m : Generator α Γ) : ZMod 2 :=
  (unparametrisedModuli α J p.1 m.1).ncard

/-- The counts that enter the complex are finite: each moduli space of currents of index one
between generators is finite, and from each generator only finitely many are non-empty. -/
def HasFiniteCounts : Prop :=
  ∀ p : Generator α Γ, {m : Generator α Γ | (unparametrisedModuli α J p.1 m.1).Nonempty}.Finite ∧
    ∀ m : Generator α Γ, (unparametrisedModuli α J p.1 m.1).Finite

/-- The *differential of embedded contact homology* in the class `Γ`: it sends an admissible
orbit set `p` to the sum, over those `m` of class `Γ`, of `m` times the number modulo two of the
currents of index one from `p` at plus infinity to `m` at minus infinity, up to translation. For
generic `J` these numbers are finite: `EmbeddedContact.exists_isGδ_differential_single`.

See more: Hutchings, Lecture notes on embedded contact homology, §1.4 ; standard
Convention: coefficients in the field with two elements; a current is counted when one is its only index; an infinite count, and a sum with infinitely many non-zero terms, is zero, so the map is the differential only where the counts are finite, as the homology requires. -/
def differential : Module.End (ZMod 2) (Generator α Γ →₀ ZMod 2) :=
  MonopoleFloer.matrixEndomorphism (countModTwo α J Γ)

/-- The homology of the complex of the class `Γ` for the structure `J`: the cycles of the
differential modulo those which are boundaries. -/
def homology : ModuleCat.{u} (ZMod 2) :=
  MonopoleFloer.matrixHomology (countModTwo α J Γ)

/-- The vector space `V` over the field with two elements is the *embedded contact homology*
`ECH(M, α, Γ)`: `α` is a positive contact form with nondegenerate Reeb dynamics on the closed
oriented manifold, and for a generic compatible almost complex structure the counts are finite,
the differential squares to zero and the homology of the complex is isomorphic to `V`.  Generic
structures are those of a residual set for the `C^∞` topology:
`EmbeddedContact.isEmbeddedContactHomologyModTwo_iff_eventually_residual`.  Any two such spaces are
isomorphic, by isomorphisms that agree with one another:
`GaugeAnalysis.EchUnique.exists_transitive_system`.

See more: Hutchings, Lecture notes on embedded contact homology, §1.4 ; standard
Convention: a relation, so existence and independence of the structure are not built in; generic means on a dense countable intersection of open sets of compatible structures in the `C^∞` topology, of which some exist; coefficients are the field with two elements. -/
def IsEmbeddedContactHomologyModTwo (o : Manifold.Orientation (𝓡 3) M) (V : ModuleCat.{u} (ZMod 2)) :
    Prop :=
  CompactSpace M ∧ T2Space M ∧ Manifold3.IsContactForm o α ∧ Manifold3.IsNondegenerateReeb α ∧
    Nonempty {J : HeegaardFloer.EndomorphismField (𝓡 3) M // IsCompatibleStructure α J} ∧
    ∃ G : Set {J : HeegaardFloer.EndomorphismField (𝓡 3) M // IsCompatibleStructure α J},
      IsGδ G ∧ Dense G ∧
        ∀ J ∈ G, HasFiniteCounts α J.1 Γ ∧ differential α J.1 Γ ∘ₗ differential α J.1 Γ = 0 ∧
          Nonempty (homology α J.1 Γ ≅ V)

end EmbeddedContact
