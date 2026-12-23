/-
States of gauge fixings that are equivalent up to a factor.
-/
import Canon.FieldTheory.BVBFV.InteractingTheory.Proofs.Inverse
import Canon.Lemmas.QuantisationTheory.BVBFV.ResidualFormalPreservation
import Canon.Lemmas.StatementNotions.BVBFV.ShortLoopTrace
import Canon.Lemmas.StatementNotions.BVBFV.SmoothHiddenFaces

/-!
# Equivalence of the states of two gauge fixings

The sums over graphs of two gauge fixings may be equivalent up to a constant.  It depends on the
singularities of the two propagators on the diagonal alone, as a change of the propagator by a
smooth form changes the state by an exact term.

## Main definitions

* `StatementNotions.BVBFV.FunctionalMap`: maps of functionals of boundary fields.
* `StatementNotions.BVBFV.HaveEqualSingularities`: propagators that differ by a smooth form.
* `StatementNotions.BVBFV.AreEquivalentUpToFactor`: states equivalent up to a given constant.
* `StatementNotions.BVBFV.HaveEquivalentStates`: states equivalent up to some constant.

## Main results

* `StatementNotions.BVBFV.HaveEquivalentStates.trans`,
  `StatementNotions.BVBFV.HaveEquivalentStates.symm`: equivalence is transitive and symmetric.

This file contains lemmas and auxiliary definitions only.
-/

open Manifold
open scoped Manifold ContDiff Topology
open BVBFV FurtherNotions.BVBFVTests FieldTheoryResults.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

/-- The maps of functionals of the composite boundary fields of `P`. -/
abbrev FunctionalMap {n : ℕ} (P : PolarisedManifold n) (ι : Type) : Type :=
  (List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → StateRing) →
    List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → StateRing

variable {m : ℕ} {P : PolarisedManifold (m + 1)} {g g' k k' : GaugeFixing P}

/-- The propagators have **equal singularities** on the diagonal: they differ by a smooth form. -/
def HaveEqualSingularities (g g' : GaugeFixing P) : Prop :=
  ∃ γ : P.PairForm (m + 1), IsSmoothForm ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) γ ∧
    ∀ z : P.M × P.M, z.1 ≠ z.2 → g'.propagator z = g.propagator z + γ z

theorem HaveEqualSingularities.refl (g : GaugeFixing P) : HaveEqualSingularities g g :=
  ⟨0, isSmoothForm_zero, fun _ _ => (add_zero _).symm⟩

theorem HaveEqualSingularities.symm (h : HaveEqualSingularities g g') :
    HaveEqualSingularities g' g := by
  obtain ⟨γ, hγ, he⟩ := h
  exact ⟨-γ, hγ.neg, fun z hz =>
    ((congrArg (· + -γ z) (he z hz)).trans (add_neg_cancel_right _ _)).symm⟩

theorem HaveEqualSingularities.trans (h : HaveEqualSingularities g g')
    (h' : HaveEqualSingularities g' k) : HaveEqualSingularities g k := by
  obtain ⟨γ, hγ, he⟩ := h
  obtain ⟨γ', hγ', he'⟩ := h'
  exact ⟨γ + γ', hγ.add hγ', fun z hz =>
    (he' z hz).trans ((congrArg (· + γ' z) (he z hz)).trans (add_assoc _ _ _))⟩

variable {ι : Type} [Fintype ι] {V : Interaction (m + 1) P.M ι} {z : StateRing}

/-- The states of `g` and `g'` are **equivalent up to the factor** `z`, in all coordinates. -/
def AreEquivalentUpToFactor (V : Interaction (m + 1) P.M ι) (g g' : GaugeFixing P)
    (z : StateRing) : Prop :=
  ∀ c : ResidualBases g, ∃ u, u one [] = z ∧
    AreEquivalentThrough c g' V u (sumOverGraphs V c g) (sumOverGraphs V c g')

/-- The states of `g` and `g'` are **equivalent**, up to some factor. -/
def HaveEquivalentStates (V : Interaction (m + 1) P.M ι) (g g' : GaugeFixing P) : Prop :=
  ∃ z, AreEquivalentUpToFactor V g g' z

/-- Equivalence in one system of coordinates is enough. -/
theorem areEquivalentUpToFactor_of_bases {c : ResidualBases g}
    {u : (List ((c.gaugeData.boundaryData g'.propagator).variables ι).Point → StateRing) →
      List ((c.gaugeData.boundaryData g'.propagator).variables ι).Point → StateRing}
    (h : AreEquivalentThrough c g' V u (sumOverGraphs V c g) (sumOverGraphs V c g')) :
    AreEquivalentUpToFactor V g g' (u one []) := fun c' =>
  ⟨u, rfl, AreEquivalentThrough.of_bases m.succ_ne_zero c' h⟩

/-- Equivalence of the states of gauge fixings is transitive. -/
theorem HaveEquivalentStates.trans (h : HaveEquivalentStates V g g')
    (h' : HaveEquivalentStates V g' k) : HaveEquivalentStates V g k := by
  obtain ⟨c⟩ := nonempty_residualBases g
  obtain ⟨_, h⟩ := h
  obtain ⟨_, h'⟩ := h'
  obtain ⟨u, -, hu⟩ := h c
  obtain ⟨v, -, hv⟩ := h' (transportedBases c g')
  exact ⟨_, areEquivalentUpToFactor_of_bases (AreEquivalentThrough.trans (c := c) (gf' := k)
    (u₁ := u) (u₂ := v) m.succ_ne_zero (isSymmetricFunctional_sumOverGraphs c g)
    (isSymmetricFunctional_sumOverGraphs c g') hu hv)⟩

variable [DecidableEq ι]

/-- Smooth forms added to the propagator create no hidden faces. -/
def HasSmoothShifts (V : Interaction (m + 1) P.M ι) (g : GaugeFixing P) : Prop :=
  ∀ (c : ResidualBases g) (μ : P.PairForm (m + 1)) χ χd,
    IsSmoothForm ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) μ →
      HiddenFacesVanish V (c.gaugeData.withForms (g.propagator + μ) χ χd)

section

variable (hcme : V.SatisfiesCME) (hV : V.IsUnimodular)
include hcme hV

/-- An equivalence of the sums over graphs has an inverse. -/
theorem exists_inverse_equivalence (hg : HasSmoothShifts V g) (c : ResidualBases g')
    {u : (List ((c.gaugeData.boundaryData g'.propagator).variables ι).Point → StateRing) →
      List ((c.gaugeData.boundaryData g'.propagator).variables ι).Point → StateRing}
    (h : AreEquivalentThrough (transportedBases c g) g' V u (sumOverGraphs V c g)
      (sumOverGraphs V c g')) :
    ∃ v, (∀ F ∈ symmetricFunctionals ι (c.gaugeData.boundaryData g'.propagator), v (u F) = F) ∧
      AreEquivalentThrough c g V v (sumOverGraphs V c g') (sumOverGraphs V c g) := by
  have hhidden : HiddenFacesVanish V (transportedBases c g).gaugeData :=
    (congrArg (fun η => HiddenFacesVanish V ((transportedBases c g).gaugeData.withForms η _ _))
      (add_zero g.propagator)).mp (hg (transportedBases c g) 0 _ _ isSmoothForm_zero)
  exact AreEquivalentThrough.symm (c := transportedBases c g) m.succ_ne_zero
    (isSymmetricFunctional_sumOverGraphs _ g) (isSymmetricFunctional_sumOverGraphs _ g')
    (fun F hF => isSymmetricFunctional_boundaryOperator
      (ResidualSpace.ofBases (transportedBases c g)) m.succ_ne_zero hcme hV hhidden (g := F) hF) h

/-- Equivalence of the states of gauge fixings is symmetric. -/
theorem HaveEquivalentStates.symm (hg : HasSmoothShifts V g) (h : HaveEquivalentStates V g g') :
    HaveEquivalentStates V g' g := by
  obtain ⟨c⟩ := nonempty_residualBases g'
  obtain ⟨_, h⟩ := h
  obtain ⟨u, -, hu⟩ := h (transportedBases c g)
  obtain ⟨v, -, hv⟩ := exists_inverse_equivalence hcme hV hg c hu
  exact ⟨_, areEquivalentUpToFactor_of_bases hv⟩

/-- A change of the first gauge fixing by a smooth form keeps the factor. -/
theorem AreEquivalentUpToFactor.of_left (hk : HasSmoothShifts V k)
    (hs : HaveEqualSingularities k g) (h : AreEquivalentUpToFactor V g g' z) :
    AreEquivalentUpToFactor V k g' z := fun c => by
  obtain ⟨u, hu, he⟩ := h (transportedBases c g)
  obtain ⟨γ, hγ, hγe⟩ := hs
  exact ⟨u, hu, AreEquivalentThrough.trans (c := c) (gf' := g') (u₁ := id) (u₂ := u) m.succ_ne_zero
    (isSymmetricFunctional_sumOverGraphs c k) (isSymmetricFunctional_sumOverGraphs c g)
    (areEquivalentThrough_id_of_smooth hcme hV hγ hγe (hk c)) he⟩

/-- A change of the second gauge fixing by a smooth form keeps the factor. -/
theorem AreEquivalentUpToFactor.of_right (hg' : HasSmoothShifts V g')
    (hs : HaveEqualSingularities g' k) (h : AreEquivalentUpToFactor V g g' z) :
    AreEquivalentUpToFactor V g k z := fun c => by
  obtain ⟨u, hu, he⟩ := h c
  obtain ⟨γ, hγ, hγe⟩ := hs
  exact ⟨u, hu, AreEquivalentThrough.trans (c := c) (gf' := k) (u₁ := u) (u₂ := id) m.succ_ne_zero
    (isSymmetricFunctional_sumOverGraphs c g) (isSymmetricFunctional_sumOverGraphs c g') he
    (areEquivalentThrough_id_of_smooth hcme hV hγ hγe (hg' (transportedBases c g')))⟩

end

/-- In split Chern–Simons theory smooth forms create no hidden faces where there are none. -/
theorem hasSmoothShifts_splitChernSimons {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    {P : PolarisedManifold 2} {g : GaugeFixing P} (B : LinearMap.BilinForm ℝ 𝔤)
    (e : Module.Basis (ι ⊕ ι) ℝ 𝔤) (hB : ∀ x y z : 𝔤, B x y = B y x ∧ B ⁅x, y⁆ z = B x ⁅y, z⁆)
    (hcme : (Interaction.splitChernSimons P.M B e).SatisfiesCME)
    (hU : (Interaction.splitChernSimons P.M B e).IsUnimodular)
    (h : ∀ c : ResidualBases g,
      HiddenFacesVanish (Interaction.splitChernSimons P.M B e) c.gaugeData) :
    HasSmoothShifts (Interaction.splitChernSimons P.M B e) g := fun c μ χ χd hμ => by
  rcases isEmpty_or_nonempty P.M with _ | _
  · exact fun j w x => isEmptyElim x
  · exact hiddenFacesVanish_splitChernSimons_add_smooth B e hB
      (sum_bilin_lie_eq_zero_of_isUnimodular B e hB hU) hcme hU rfl g.isPropagator.1 (h c) hμ χ χd

end StatementNotions.BVBFV
