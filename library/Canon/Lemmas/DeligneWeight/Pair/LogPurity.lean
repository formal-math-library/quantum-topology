/-
Purity of the logarithmic forms on smooth projective varieties.
-/
import Canon.Lemmas.DeligneWeight.Crossing.Kaehler
import Canon.Lemmas.DeligneWeight.KaehlerForms.Purity
import Canon.Lemmas.DeligneWeight.Pair.LogConjugation
import Canon.Lemmas.DeligneWeight.Purity.ClosedExact
import Canon.Lemmas.DeligneWeight.Purity.ClosedFine
import Canon.Lemmas.DeligneWeight.Purity.LogConjugation
import Canon.Lemmas.DeligneWeight.Purity.ResidueHodge

/-!
# Purity of the logarithmic forms on smooth projective varieties

Let `D` be a divisor with normal crossings in a smooth projective variety.  The logarithmic forms
with `m` poles, modulo those with fewer, are the forms on the closed Kähler manifold of the points
of `D` with `m` ordered branches.  So the Hodge filtration of their cohomology and its conjugate are
opposed, and the weight spectral sequences degenerate.

## Main definitions

* `FurtherNotions.DeligneWeight.logPurity hD m`: purity of the logarithmic forms with `m` poles.

## Main results

* `FurtherNotions.DeligneWeight.isDegenerate_log_cone`: the weight spectral sequences of the cones of
  maps of hypercoverings degenerate.
-/

open Equiv Set TopologicalSpace
open Module.Grassmannian FurtherNotions.WeightFiltration
open scoped ContDiff Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.DeligneWeight

open LocalComplex LocalComplex.LocalFiltration

universe u

section Residue

variable {d : ℕ} {M : Type u} [TopologicalSpace M] [CompactSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * d))) M] [IsManifold (𝓡 (2 * d)) ∞ M] {D : Set M}
  {hD : IsNormalCrossings d D} {m : ℕ} {a : ℤ} {V : Set M}

theorem residue_mem_hodge {z : (residuePairs hD m).A} (hz : z ∈ (residueHodge hD m).Q a V) :
    (logResidues hD m).residue.f z ∈ (multipleHodge d D m).Q a V :=
  hz.2

/-- The residues are an isomorphism on the cohomology of the steps of the Hodge filtrations. -/
theorem isLocalQuasiIso_residue (a : ℤ) :
    (mapStep (residue_mem_hodge (hD := hD) (m := m)) a).IsLocalQuasiIso m :=
  have := MultiplePoint.compactSpace (m := m) hD
  (isLocalQuasiIso_holResidue a).comp (isLocalQuasiIso_inclusion MultiplePoint.commutesWithCharts
    MultiplePoint.continuous_point.isClosedMap MultiplePoint.finite_fiber (fun _ _ => rfl) a)
      fun _ => rfl

end Residue

attribute [local instance] Module.Grassmannian.classicalTopology

variable {X : SmoothProjectiveVariety} {c : ConnectedComponents X.points} {D : Set (Component X c)}

/-- **Purity of the logarithmic forms** on a component of a smooth projective variety. -/
def logPurity (hD : IsNormalCrossings (componentDim X c) D) (m : ℕ) :
    Purity (logForms hD).unfiltered.truncate
      (openForms.conjHom (I := 𝓡 (2 * componentDim X c)) (U := hD.compl)) (logForms.hodge hD)
      m where
  R := residuePairs hD m
  S := multipleForms _ D m
  residues := logResidues hD m
  conjS := formsOver.conjHom _ _ _ m
  isConjugation := isConjugation_logResidues hD
  QR := residueHodge hD m
  QS := multipleHodge _ D m
  log_mem := log_mem_hodge
  residue_mem := residue_mem_hodge
  isLocalQuasiIso_log := isLocalQuasiIso_log
  isLocalQuasiIso_residue := isLocalQuasiIso_residue
  isFine := isFine_step_hodgeOver _ MultiplePoint.contMDiff_point (fun _ _ => rfl) m
  isBoundedBelow_R := isBoundedBelow_residuePairs
  isBoundedBelow_S := isBoundedBelow_multipleForms
  hodgeAt :=
    have := MultiplePoint.compactSpace (m := m) hD
    let ⟨_, h⟩ := MultiplePoint.exists_isKahler
    formsOver.hodgeAt h _

/-- **The weight spectral sequences** of the cones of maps of hypercoverings degenerate, for the
logarithmic forms. -/
theorem isDegenerate_log_cone {M : Type} [TopologicalSpace M] {X : ComplexVariety M} {r : ℕ}
    {E H : CompactifiedHypercovering X r} (f : HypercoveringHom E H) :
    (logFunctor.product.cone f).IsDegenerate :=
  isDegenerate_cone_log (fun _ _ m => logPurity _ m) (fun _ _ _ => rfl) (fun _ _ _ => rfl) f

end FurtherNotions.DeligneWeight

end
