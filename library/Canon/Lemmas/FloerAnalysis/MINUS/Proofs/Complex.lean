/-
Good paths of valid diagrams give minus complexes.
-/
import Canon.Lemmas.FloerAnalysis.HAT.DiagramLevels
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.Proofs.RegularCounts
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.SquareZeroPath
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.ValidDiagram
import Canon.Lemmas.FloerAnalysis.MINUS.RelativeGradings
import Canon.Lemmas.FloerAnalysis.MINUS.Transport
import Canon.Lemmas.FloerAnalysis.TR.DiscIndex
import Canon.Lemmas.FloerAnalysis.MINUS.GradingTransfer
import Canon.Lemmas.FloerAnalysis.MINUS.RelativeEquivalence
import Canon.Lemmas.FloerAnalysis.TR.Proofs.GenericRegularity
import Canon.Lemmas.FloerAnalysis.GLUA.EndsReduction

/-!
# The minus complex at good paths

On a valid diagram the periodic domains vanish and generators are joined, so at a good path the
counts are finite.  If moreover the degeneration parities vanish, the square of the differential
is zero and every pair of gradings makes the complex filtered; given also the two facts on the
hat homology, normalised gradings exist.

## Main results

* `FloerAnalysis.DoublyPointed.IsGood.hasFiniteCounts`: finite counts.
* `FloerAnalysis.DoublyPointed.IsGood.differential_comp_self`: the square is zero.
* `FloerAnalysis.DoublyPointed.IsGood.isFilteredComplex`: every grading filters the complex.
* `FloerAnalysis.DoublyPointed.IsGood.exists_isKnotGrading`: normalised gradings.
* `FloerAnalysis.MinusLaws.isMinusComplex_of_isGood`: for a diagram of the three-sphere.
-/

open scoped Manifold ContDiff ENNReal
open Set Metric HeegaardFloer

noncomputable section

namespace FloerAnalysis

namespace DoublyPointed

variable {P : DoublyPointed} {A : AnalyticData P.D} {J : P.Path}

private theorem two_lt_three : (2 : ℝ≥0∞) < 3 := by norm_num

private theorem three_ne_top : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num

/-- **Finite counts at a good path** of a valid diagram. -/
theorem IsGood.hasFiniteCounts (hJ : P.IsGood A J) (hP : P.IsValid) : P.HasFiniteCounts J := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have : Subsingleton (Fin P.D.k) := Fin.subsingleton_iff_le_one.2 P.k_eq_one.le
  obtain ⟨M, _, hrel⟩ := hP.exists_isRelativeGrading
  have hM := hrel.sub_two_mul_eq
  have hTR := AnalyticData.moduli_of_isMinusRegular two_lt_three three_ne_top
    (TR.hasDiscIndex_of_smooth two_lt_three three_ne_top (TR.hasSmoothDiscs A)) hJ.1 hJ.2
  exact ⟨fun x y φ hφ => A.finite_unparametrizedModuli_of_grading hJ.1 hTR P.m hM hφ,
    fun x => A.finite_classes_of_grading hJ.1 hTR P.m hM hP.periodic_null x⟩

/-- **The square of the differential vanishes at a good path** when the parities vanish. -/
theorem IsGood.differential_comp_self (hJ : P.IsGood A J) (hP : P.IsValid)
    (hparity : ∀ x : P.D.Generator, Degeneration.parity P.D.lower P.D.upper J x = 0) :
    P.differential J ∘ₗ P.differential J = 0 := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨M, _, hrel⟩ := hP.exists_isRelativeGrading
  have hM := hrel.sub_two_mul_eq
  exact P.differential_comp_self_eq_zero A two_lt_three three_ne_top hJ.1 hJ.2 hM hP.periodic_null
    hparity

/-- The discs of a good path have non-negative multiplicity at the further point. -/
theorem IsGood.exists_nonneg_multiplicity (hJ : P.IsGood A J) (hP : P.IsValid)
    {x y : P.D.Generator}
    {φ : WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) x.1 y.1}
    (hne : (unparametrizedModuli 𝓘(ℝ, Fin P.D.d → ℂ) J (torus (range ∘ P.D.lower))
      (torus (range ∘ P.D.upper)) x.1 y.1 φ).Nonempty) :
    ∃ n, 0 ≤ n ∧ HasClassMultiplicity SymmetricProductSpace.mk (range ∘ P.D.lower)
      (range ∘ P.D.upper) P.z φ n := by
  obtain ⟨hza, hzb⟩ := notMem_of_mem_offCurves hP.mem_offCurves
  obtain ⟨n, hn⟩ := CLS.exists_hasClassMultiplicity hza hzb φ
  obtain ⟨-, u, hu, rfl⟩ := hne
  exact ⟨n, GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hJ.1 hu hP.mem_offCurves hn,
    hn⟩

/-- **Every pair of gradings makes a filtered complex** at a good path. -/
theorem IsGood.isFilteredComplex (hJ : P.IsGood A J) (hP : P.IsValid)
    (hparity : ∀ x : P.D.Generator, Degeneration.parity P.D.lower P.D.upper J x = 0)
    {M : P.D.Generator → ℤ} {L : P.D.Generator → Fin 1 → ℚ} (h : P.IsKnotGrading J M L) :
    Grid.IsFilteredComplex (fun i : Fin 1 => Pi.single i (1 : ℚ)) (maslovPiece M)
      (alexanderLevel id L) (P.differential J) := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have : Subsingleton (Fin P.D.k) := Fin.subsingleton_iff_le_one.2 P.k_eq_one.le
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ P.D.lower) ∩
      torus.model SymmetricProductSpace.mk (range ∘ P.D.upper)) := P.D.finite_generator
  obtain ⟨M', _, hrel⟩ := hP.exists_isRelativeGrading
  have hM' := hrel.sub_two_mul_eq
  exact MinusDifferential.isFilteredComplex id M L
    (A.finite_indexOneDiscs_of_isMinusRegular two_lt_three three_ne_top hJ.1 hJ.2 P.m hM'
      hP.periodic_null) h.1 h.2.1
    (fun x y φ hne _ => hJ.exists_nonneg_multiplicity hP hne)
    (hJ.differential_comp_self hP hparity)

/-- **Normalised gradings at a good path**, given that at `U = 0` the complex has the homology of
the sphere up to a shift and that the totals of the hat complex are symmetric. -/
theorem IsGood.exists_isKnotGrading (hJ : P.IsGood A J) (hP : P.IsValid)
    (hparity : ∀ x : P.D.Generator, Degeneration.parity P.D.lower P.D.upper J x = 0)
    (hsphere : ∀ M : P.D.Generator → ℤ,
      (∀ (x y : P.D.Generator)
        (φ : WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) x.1 y.1) (μ : ℤ)
        (nw : Fin 1 → ℤ),
        HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ P.D.lower) (range ∘ P.D.upper) φ μ →
        (∀ i, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ P.D.lower) (range ∘ P.D.upper)
          (P.D.w P.m) φ (nw i)) → M x - M y = maslovDifference μ nw) →
      ∃ k : ℤ, IsKnotFilteredComplex.IsSphereHomology (constantPart (P.differential J))
        fun x => M x - k)
    (hsymm : ∀ (M : P.D.Generator → ℤ) (L : P.D.Generator → Fin 1 → ℚ),
      P.IsRelativeGrading M L → ∃ c : ℚ, ∀ s : Fin 1 → ℚ,
        ∑ᶠ e : ℤ, Module.finrank (ZMod 2) (hatLinkHomology.model SymmetricProductSpace.mk
          (range ∘ P.D.lower) (range ∘ P.D.upper) (fun _ : Fin 1 => P.D.w P.m)
          (fun _ : Fin 1 => P.z) J M L e fun j => c + s j) =
        ∑ᶠ e : ℤ, Module.finrank (ZMod 2) (hatLinkHomology.model SymmetricProductSpace.mk
          (range ∘ P.D.lower) (range ∘ P.D.upper) (fun _ : Fin 1 => P.D.w P.m)
          (fun _ : Fin 1 => P.z) J M L e fun j => c - s j)) :
    ∃ M L, P.IsKnotGrading J M L := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have : Subsingleton (Fin P.D.k) := Fin.subsingleton_iff_le_one.2 P.k_eq_one.le
  have : Finite P.D.Generator := P.D.finite_generator
  obtain ⟨M, _, hrel⟩ := hP.exists_isRelativeGrading
  have hM := hrel.sub_two_mul_eq
  exact (MinusLaws.exists_isGrading_and_isFilteredComplex P.D.isCurveFamily_lower
    P.D.isCurveFamily_upper P.D.crosses (P.D.w_notMem P.m) hP.mem_offCurves
    (PointedDiagram.nonempty_whitneyClass_of_isSpanned hP.isSpanned)
    (fun _ _ _ _ _ _ _ _ _ _ hμ hμ' hn hn' hm hm' =>
      P.D.rigid_of_periodic_null hP.periodic_null P.m hP.mem_offCurves hμ hμ' hn hn' hm hm')
    (A.finite_indexOneDiscs_of_isMinusRegular two_lt_three three_ne_top hJ.1 hJ.2 P.m hM
      hP.periodic_null)
    (fun x y φ hne => hJ.exists_nonneg_multiplicity hP hne)
    (hJ.differential_comp_self hP hparity) hsphere fun M L h h' => hsymm M L ⟨h, h'⟩).1

end DoublyPointed

namespace MinusLaws

/-- **The minus complex of a diagram of the three-sphere at a good path**, given the parities and
some pair of gradings. -/
theorem isMinusComplex_of_isGood (D : SphereDiagram) (hd : 0 < D.genus + 1 - 1)
    {z : D.Surface} {K : Knot.Link (𝓡 3) ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsDiagramOfKnot D z K) {J : D.StructurePath}
    (hJ : (DoublyPointed.ofAnalytic D hd z).IsGood (AnalyticBridge.data D hd) J)
    (hparity : ∀ x : (DoublyPointed.ofAnalytic D hd z).D.Generator,
      Degeneration.parity (DoublyPointed.ofAnalytic D hd z).D.lower
        (DoublyPointed.ofAnalytic D hd z).D.upper J x = 0)
    (hgrading : ∃ M L, (DoublyPointed.ofAnalytic D hd z).IsKnotGrading J M L) :
    IsMinusComplex D z J :=
  have hP : (DoublyPointed.ofAnalytic D hd z).IsValid :=
    isValid_of_isDoublyPointedDiagramOf (AnalyticBridge.isKnotDiagramOf_pointed D hd h)
  ⟨hJ.hasFiniteCounts hP, hJ.differential_comp_self hP hparity, hgrading,
    fun _ _ hg => hJ.isFilteredComplex hP hparity hg⟩

end MinusLaws

end FloerAnalysis
