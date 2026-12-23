/-
Embedded contact homology with integer coefficients.
-/
import Canon.EmbeddedContact.Homology
import Canon.FloerApplications.TaubesIsomorphism.Orientation
import Canon.MonopoleFloer.IntegralHomology

/-!
# Embedded contact homology over the integers

With orientation data each current of embedded contact index one, up to translation, has a sign.
The complex of a class `Γ` is the free abelian group on the admissible orbit sets of that class,
and its differential counts the currents with their signs.

## Main definitions

* `FarFloer.Taubes.differential d Γ`: the differential of the complex over the integers.
* `FarFloer.Taubes.IsEmbeddedContactHomology o α Γ V`: the abelian group `V` is `ECH(M, α, Γ)`.
-/

universe u

open scoped Manifold ContDiff
open Set EmbeddedContact

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  (d : OrientationData α J)
  (Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))

/-- The integer `σ` is the sign of a member of the translation class `P` of currents. -/
def IsClassSign (p m : Set M →₀ ℕ) (P : Set (Set (ℝ × M) →₀ ℕ)) (σ : ℤ) : Prop :=
  ∃ 𝒞 ∈ P, HasCurrentSign d p m 𝒞 σ

/-- The signed number of the currents of index one from the generator `p` to the generator `m`, up
to translation. -/
def integralCount (p m : Generator α Γ) : ℤ :=
  MonopoleFloer.signedCount (unparametrisedModuli α J p.1 m.1) (IsClassSign d p.1 m.1)

/-- Every current of index one between generators has, up to translation, exactly one sign. -/
def HasSigns : Prop :=
  ∀ p m : Generator α Γ, ∀ P ∈ unparametrisedModuli α J p.1 m.1,
    ∃! σ, IsClassSign d p.1 m.1 P σ

/-- The *differential of embedded contact homology over the integers* in the class `Γ`: it sends
an admissible orbit set `p` to the sum, over those `m` of class `Γ`, of `m` times the signed number
of the currents of index one from `p` at plus infinity to `m` at minus infinity, up to translation.
For finite counts its coefficients are the sums of the signs of these currents
(`FarFloer.Taubes.differential_single_eq_finsum`), and modulo two it is the differential over the
field with two elements (`FarFloer.Taubes.differential_modTwo`).

See more: Hutchings, Lecture notes on embedded contact homology, §1.4 ; standard
Convention: signs are those of the orientation data; a current is counted when one is its only index; infinitely many currents, a current without a unique sign and a sum with infinitely many non-zero terms count zero, so this is the differential only where counts are finite and signs exist, as the homology requires. -/
def differential : Module.End ℤ (Generator α Γ →₀ ℤ) :=
  MonopoleFloer.matrixEndomorphism (integralCount d Γ)

/-- The homology of the integral complex of the class `Γ`. -/
def homology : ModuleCat.{u} ℤ :=
  MonopoleFloer.matrixHomology (integralCount d Γ)

variable (α) in
/-- The abelian group `V` is the *embedded contact homology* `ECH(M, α, Γ)` *with integer
coefficients*: `α` is a positive contact form with nondegenerate Reeb dynamics on the closed
oriented manifold and, for a generic compatible almost complex structure, the counts are finite,
orientation data exist and, for all of them, every counted current has one sign, the differential
squares to zero and the homology of the complex is isomorphic to `V`. Generic structures are those
of a residual set for the `C^∞` topology:
`FarFloer.Taubes.isEmbeddedContactHomology_iff_eventually_residual`. Every nondegenerate contact
form has one such group (`FarFloer.Taubes.exists_linearEquiv_isHatCohomology_proved`), up to
isomorphism (`GaugeAnalysis.EchUnique.nonempty_iso_integral`).

See more: Hutchings, Lecture notes on embedded contact homology, §1.4 ; standard
Convention: a relation: one group for all structures of a generic set and all orientation data, so that some group has it, and with it independence of the choices, is a theorem, not built in; generic means a dense countable intersection of `C^∞` open sets of compatible structures, of which some exist. -/
def IsEmbeddedContactHomology (o : Manifold.Orientation (𝓡 3) M) (V : ModuleCat.{u} ℤ) : Prop :=
  CompactSpace M ∧ T2Space M ∧ Manifold3.IsContactForm o α ∧ Manifold3.IsNondegenerateReeb α ∧
    Nonempty {J : HeegaardFloer.EndomorphismField (𝓡 3) M // IsCompatibleStructure α J} ∧
    ∃ G : Set {J : HeegaardFloer.EndomorphismField (𝓡 3) M // IsCompatibleStructure α J},
      IsGδ G ∧ Dense G ∧
        ∀ J ∈ G, HasFiniteCounts α J.1 Γ ∧ Nonempty (OrientationData α J.1) ∧
          ∀ d : OrientationData α J.1, HasSigns d Γ ∧
            differential d Γ ∘ₗ differential d Γ = 0 ∧ Nonempty (homology d Γ ≅ V)

end FarFloer.Taubes

end
