/-
The counts of all multiplicities of a diagram with the families interchanged.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.SpinChain
import Canon.Lemmas.FloerAnalysis.Flavours.Transpose
import Canon.Lemmas.FloerAnalysis.MINUS.Moves.DualRegular

/-!
# Interchanging the families and plus equivalence

For the reversed path the counts of every multiplicity of the interchanged diagram are those of
the diagram with the ends exchanged, its relative degrees are the reversed ones, and reversed
regular paths are regular.  As transposes of equivalent differentials are equivalent, a diagram is
plus equivalent to another when the interchanged diagrams are.

## Main results

* `FloerAnalysis.FlavourLevels.plusCount_dual`: the counts.
* `FloerAnalysis.FlavourLevels.ArePlusEquivalent.of_dual`,
  `FloerAnalysis.FlavourLevels.ArePlusEquivalentOn.of_dual`: the relations transfer.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FloerAnalysis.FlavourLevels

variable {D D' : PointedDiagram}

/-- Reversed regular paths are regular for the interchanged diagram. -/
theorem IsPlusRegular.dual {A : AnalyticData D} {J : PlusPath D} (h : IsPlusRegular A J) :
    IsPlusRegular (Duality.dualData A) (Duality.reversePath 𝓘(ℝ, Fin D.d → ℂ) J) :=
  haveI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  ⟨Duality.isPath_reversePath h.1, PointedDiagram.IsMinusRegular.dual h.2⟩

/-- **The counts of the interchanged diagram** at the reversed path. -/
theorem plusCount_dual (m : Fin D.k) (J : PlusPath D)
    (x y : ↥(univ : Set (Duality.dual D).Generator)) (n : ℤ) :
    plusCount (Duality.dual D) m (Duality.reversePath 𝓘(ℝ, Fin D.d → ℂ) J) x y n =
      plusCount D m J ⟨Duality.dualGenerator D y.1, mem_univ _⟩
        ⟨Duality.dualGenerator D x.1, mem_univ _⟩ n := by
  simp only [plusCount, DiscLevels.count, levelCount]
  split_ifs
  · rfl
  refine Duality.diskCount_reverse (fun p p' => SymmetricProductSpace.mk_eq_mk_iff p p')
    D.isCurveFamily_lower D.isCurveFamily_upper D.crosses fun φ => ?_
  exact and_congr (forall_congr' fun μ => imp_congr (Duality.hasClassMaslovIndex_classEquiv_iff
    (fun p p' => SymmetricProductSpace.mk_eq_mk_iff p p') D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses φ μ) Iff.rfl)
    (forall_congr' fun k => iff_congr (Duality.hasClassMultiplicity_classEquiv_iff φ k) Iff.rfl)

/-- **Interchanging the families**: diagrams are plus equivalent on sets of generators when the
interchanged ones are on the corresponding sets. -/
theorem ArePlusEquivalentOn.of_dual {S : Set D.Generator} {S' : Set D'.Generator}
    (h : ArePlusEquivalentOn (Duality.dual D) (Duality.dualGenerator D ⁻¹' S) (Duality.dual D')
      (Duality.dualGenerator D' ⁻¹' S')) : ArePlusEquivalentOn D S D' S' := by
  intro A A' J J' hJ hJ' m m' N
  have := D.finite_generator
  have := D'.finite_generator
  have := (Duality.dual D).finite_generator
  have := (Duality.dual D').finite_generator
  let σ : ∀ (E : PointedDiagram) (T : Set E.Generator),
      T ≃ ↥(Duality.dualGenerator E ⁻¹' T) := fun E T =>
    ((Duality.dualGenerator E).subtypeEquiv fun _ => Iff.rfl).symm
  have key : ∀ (E : PointedDiagram) (T : Set E.Generator) [Finite E.Generator]
      [Finite (Duality.dual E).Generator] (l : Fin E.k) (L : PlusPath E),
      AreDegreeEquivalentUpTo N (setDegree E T)
        (fun x y => setDegree (Duality.dual E) (Duality.dualGenerator E ⁻¹' T) y x)
        (setCount E l L T) fun x y =>
        setCount (Duality.dual E) l (Duality.reversePath 𝓘(ℝ, Fin E.d → ℂ) L)
          (Duality.dualGenerator E ⁻¹' T) y x :=
    fun E T _ _ l L => .of_eq (σ E T) (fun x y d => by
      refine (Duality.hasDegreeDifference_dual_iff E _ _ d).trans ?_
      simp [σ, setDegree]) fun x y n _ _ => by
      refine (plusCount_dual l L ⟨(σ E T y).1, mem_univ _⟩ ⟨(σ E T x).1, mem_univ _⟩ n).trans ?_
      simp [σ, setCount]
  have hneg : ∀ (E : PointedDiagram) (l : Fin E.k) (L : PlusPath E) (T : Set E.Generator) x y n,
      n < 0 → setCount E l L T y x n = 0 := fun E l L T x y n => setCount_of_neg l L T y x n
  exact ((key D S m J).trans (h _ _ _ _ hJ.dual hJ'.dual m m' N).swap (setCount_of_neg m J S)
    (hneg (Duality.dual D) m _ _) (hneg (Duality.dual D') m' _ _)).trans (key D' S' m' J').symm
    (setCount_of_neg m J S) (hneg (Duality.dual D') m' _ _) (setCount_of_neg m' J' S')

/-- **Interchanging the families**: diagrams are plus equivalent when the interchanged ones
are. -/
theorem ArePlusEquivalent.of_dual (h : ArePlusEquivalent (Duality.dual D) (Duality.dual D')) :
    ArePlusEquivalent D D' :=
  ArePlusEquivalentOn.of_dual (S := univ) (S' := univ) h

end FloerAnalysis.FlavourLevels
