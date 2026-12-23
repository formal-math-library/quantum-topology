import Canon.Lemmas.ComplementaryLemmas.Localization.MatrixAction
import Canon.Lemmas.ComplementaryLemmas.Localization.ProjDerivation
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.ProjectiveLineChart

/-!
# Differential operators on the projective line

The Lie algebra `sl₂` acts on the projective line over a ring `k`, so its enveloping algebra maps to
the ring of global differential operators.  The Casimir element goes to zero.  If `k` is noetherian,
the sheaf of differential operators is quasi-coherent.

## Main results

* `ComplementaryLemmas.Localization.projectiveLineHom`: the map from the enveloping algebra.
* `ComplementaryLemmas.Localization.projectiveLineHom_casimir`: the Casimir element goes to zero.
* `ComplementaryLemmas.Localization.isQuasicoherent_projectiveLine`: the sheaf is quasi-coherent.
-/

universe u

noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry LieAlgebra.SpecialLinear

namespace ComplementaryLemmas.Localization

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

section Over

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A] {𝒜 : ℕ → Submodule k A}
  [GradedAlgebra 𝒜] {P : Over (Spec (.of k))} (hP : P = Over.mk (projStructureMap 𝒜))
  {L : Type u} [LieRing L] [LieAlgebra k L] (ρ : L →ₗ⁅k⁆ degreeZero 𝒜)

/-- The map of `projHom` for a scheme over `k` that is `Proj` of a graded algebra. -/
def overHom : UniversalEnvelopingAlgebra k L →+*
    (Scheme.diffOpSheaf P.left (functionsOver P.hom)).obj.obj (op ⊤) :=
  hP ▸ projHom 𝒜 ρ

/-- A quadratic element of the enveloping algebra that kills all homogeneous fractions goes to
zero. -/
theorem overHom_quadratic {a b c : L}
    (h : ∀ (S : Submonoid A) (y : HomogeneousLocalization 𝒜 S),
      localDerivation S (ρ c).1 (localDerivation S (ρ c).1 y.val) +
        2 * (localDerivation S (ρ a).1 (localDerivation S (ρ b).1 y.val) +
          localDerivation S (ρ b).1 (localDerivation S (ρ a).1 y.val)) = 0) :
    overHom hP ρ (.ι k c * .ι k c + 2 • (.ι k a * .ι k b + .ι k b * .ι k a)) = 0 := by
  subst hP
  exact projHom_quadratic 𝒜 ρ h

end Over

variable (k : Type u) [CommRing k]

/-- The map from the enveloping algebra of `sl₂` to the ring of global differential operators on the
projective line. -/
def projectiveLineHom : UniversalEnvelopingAlgebra k (sl (Fin 2) k) →+*
    (Scheme.diffOpSheaf (projectiveLine k).left
      (functionsOver (projectiveLine k).hom)).obj.obj (op ⊤) :=
  overHom (P := projectiveLine k) rfl ((matrixHom k (Fin 2)).comp (sl (Fin 2) k).incl)

/-- The Casimir element of the enveloping algebra of `sl₂`. -/
def casimir : UniversalEnvelopingAlgebra k (sl (Fin 2) k) :=
  .ι k (singleSubSingle 0 1 1) * .ι k (singleSubSingle 0 1 1) +
    2 • (.ι k (single 0 1 zero_ne_one 1) * .ι k (single 1 0 one_ne_zero 1) +
      .ι k (single 1 0 one_ne_zero 1) * .ι k (single 0 1 zero_ne_one 1))

/-- The Casimir element acts on the projective line by zero. -/
theorem projectiveLineHom_casimir : projectiveLineHom k (casimir k) = 0 :=
  overHom_quadratic _ _ fun _ y ↦ casimir_val y

/-- The sheaf of differential operators on the projective line is quasi-coherent. -/
theorem isQuasicoherent_projectiveLine [IsNoetherianRing k] :
    Scheme.isQuasicoherentDModule
      (Scheme.toDiffOpSheaf (projectiveLine k).left (functionsOver (projectiveLine k).hom))
      (SheafOfModules.unit _) :=
  isQuasicoherent_diffOpSheaf_functionsOver (projectiveLine k).hom

end ComplementaryLemmas.Localization
