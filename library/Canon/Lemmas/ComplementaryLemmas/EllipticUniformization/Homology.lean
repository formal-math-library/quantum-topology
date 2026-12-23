/-
The rational homology of the elliptic curve of a lattice.
-/
import Canon.Lemmas.ComplementaryLemmas.EllipticUniformization.Uniformization
import Canon.Lemmas.ComplementaryLemmas.NeronSeveri.Datum
import Canon.Lemmas.ComplementaryLemmas.RationalHomology.Homology
import Canon.Lemmas.ComplementaryLemmas.RationalHomology.PlaneForm

/-!
# The rational homology of a complex elliptic curve

* `ComplementaryLemmas.EllipticUniformization.homology`: `H₁(E, ℚ)` of the elliptic curve `E` of a lattice.
* `ComplementaryLemmas.EllipticUniformization.homologyForm`: its determinant form.
* `ComplementaryLemmas.EllipticUniformization.exists_isPolarization`: a polarization of `E`.
-/

open CategoryTheory AlgebraicGeometry
open ComplementaryLemmas.NeronSeveri ComplementaryLemmas.Homology ComplementaryLemmas.RationalHomology
open scoped TensorProduct

noncomputable section

namespace ComplementaryLemmas.EllipticUniformization

variable (L : PeriodPair)

/-- The rational homology of the elliptic curve of `L`. -/
abbrev homology : (ellipticCurve ℚ (curve L)).HodgeStructureH1 :=
  hodgeStructureH1 (uniformization L ℚ)

/-- The determinant form on the rational homology, for a basis of periods. -/
def homologyForm : LinearMap.BilinForm ℚ (homology L).H1 := planeForm (homologyBasis L ℚ)

/-- An elliptic curve has a polarization. -/
theorem exists_isPolarization : ∃ (N : NeronSeveri (ellipticCurve ℚ (curve L))) (c : N.carrier),
    N.IsEffectivePolarization c ∧ N.IsPolarization (1 ⊗ₜ c) := by
  obtain ⟨N⟩ := nonempty_neronSeveri (ellipticCurve ℚ (curve L))
  obtain ⟨M, hM⟩ := exists_isAmple_ellipticCurve ℚ (curve L)
  have hc : N.classOf (.mk M hM.1) ∈ N.ample := ⟨M, hM.1, hM, rfl⟩
  refine ⟨N, _, ⟨1, one_pos, ?_⟩, 1, one_pos, _, hc, one_smul ℕ _⟩
  rwa [one_smul]

/-- The rational numbers act on the homology through `ℚ → End⁰(E)`. -/
theorem smul_eq_endAction (r : ℚ) (x : (homology L).H1) :
    r • x = (homology L).endAction (Algebra.ofId ℚ _ r) x :=
  (DFunLike.congr_fun (AlgHom.commutes (homology L).endAction r) x).symm

end ComplementaryLemmas.EllipticUniformization

end
