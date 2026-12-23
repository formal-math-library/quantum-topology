/-
Pointed diagrams with equivalent counts up to every multiplicity have one plus homology.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.DegreePassing
import Canon.Lemmas.FloerAnalysis.Flavours.PlusChain
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.DiagramLevels
import Canon.Lemmas.FloerAnalysis.Flavours.Truncated

/-!
# Equivalent counts up to every multiplicity

For a diagram with one basepoint we compare the counts of discs of index one, sorted by the
multiplicity at the basepoint, on all generators.  Two diagrams are plus equivalent when at
regular paths of any data these counts are equivalent up to every multiplicity by maps that pass
the relative degrees.  This relation is
symmetric and transitive, it needs no vanishing of parities, and with vanishing parities it gives
isomorphic plus homologies by compactness.

## Main definitions

* `FloerAnalysis.FlavourLevels.plusCount D m J`: the counts on all generators.
* `FloerAnalysis.FlavourLevels.ArePlusEquivalent D D'`: equivalence at all regular paths.
* `FloerAnalysis.FlavourLevels.ArePlusEquivalentUpTo N D D'`: the same up to one multiplicity.

## Main results

* `FloerAnalysis.FlavourLevels.ArePlusEquivalent.arePlusIsomorphic`: isomorphic plus homologies.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff ENNReal Polynomial

noncomputable section

namespace FloerAnalysis.FlavourLevels

variable {D D' D'' : PointedDiagram}

/-- The count of the discs of index one between generators at a drop of levels at `w m`. -/
abbrev plusCount (D : PointedDiagram) (m : Fin D.k) (J : PlusPath D)
    (x y : ↥(univ : Set D.Generator)) (n : ℤ) : ZMod 2 :=
  DiscLevels.count D.lower D.upper (D.w m) J x.1 y.1 n

/-- The counts vanish for negative drops. -/
theorem plusCount_of_neg (m : Fin D.k) (J : PlusPath D) :
    ∀ x y n, n < 0 → plusCount D m J x y n = 0 :=
  fun x y _ hn => DiscLevels.count_of_neg x.1 y.1 hn

/-- A path of the data whose non-constant discs are regular. -/
def IsPlusRegular (A : AnalyticData D) (J : PlusPath D) : Prop :=
  haveI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  A.IsPath J ∧ D.IsMinusRegular 3 J

/-- Regular paths are generic. -/
theorem holdsForGenericPath_isPlusRegular (A : AnalyticData D) :
    A.HoldsForGenericPath (IsPlusRegular A) :=
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  A.holdsForGenericPath_isMinusRegular (by norm_num) ENNReal.ofNat_ne_top

/-- Data have a regular path. -/
theorem exists_isPlusRegular (A : AnalyticData D) : ∃ J, IsPlusRegular A J := by
  obtain ⟨J, hJ, -⟩ := INV.exists_and A.toNearlySymmetricData
    (holdsForGenericPath_isPlusRegular A) (holdsForGenericPath_isPlusRegular A)
  exact ⟨J, hJ⟩

/-- At regular paths of any data the counts are equivalent up to every multiplicity by maps that
pass degrees. -/
def ArePlusEquivalent (D D' : PointedDiagram) : Prop :=
  ∀ (A : AnalyticData D) (A' : AnalyticData D') (J : PlusPath D) (J' : PlusPath D'),
    IsPlusRegular A J → IsPlusRegular A' J' → ∀ (m : Fin D.k) (m' : Fin D'.k) (N : ℕ),
      AreDegreeEquivalentUpTo N (setDegree D univ) (setDegree D' univ) (plusCount D m J)
        (plusCount D' m' J')

/-- The relation is symmetric. -/
theorem ArePlusEquivalent.symm (h : ArePlusEquivalent D D') : ArePlusEquivalent D' D :=
  fun A' A J' J hJ' hJ m' m N => (h A A' J J' hJ hJ' m m' N).symm

/-- At regular paths of any data the counts are equivalent up to the multiplicity `N` by maps
that pass degrees. -/
def ArePlusEquivalentUpTo (N : ℕ) (D D' : PointedDiagram) : Prop :=
  ∀ (A : AnalyticData D) (A' : AnalyticData D') (J : PlusPath D) (J' : PlusPath D'),
    IsPlusRegular A J → IsPlusRegular A' J' → ∀ (m : Fin D.k) (m' : Fin D'.k),
      AreDegreeEquivalentUpTo N (setDegree D univ) (setDegree D' univ) (plusCount D m J)
        (plusCount D' m' J')

/-- Plus equivalence is equivalence up to every multiplicity. -/
theorem arePlusEquivalent_iff :
    ArePlusEquivalent D D' ↔ ∀ N, ArePlusEquivalentUpTo N D D' :=
  ⟨fun h N A A' J J' hJ hJ' m m' => h A A' J J' hJ hJ' m m' N,
    fun h A A' J J' hJ hJ' m m' N => h N A A' J J' hJ hJ' m m'⟩

/-- The relation up to one multiplicity is symmetric. -/
theorem ArePlusEquivalentUpTo.symm {N : ℕ} (h : ArePlusEquivalentUpTo N D D') :
    ArePlusEquivalentUpTo N D' D :=
  fun A' A J' J hJ' hJ m' m => (h A A' J J' hJ hJ' m m').symm

/-- The relation up to one multiplicity is transitive. -/
theorem ArePlusEquivalentUpTo.trans {N : ℕ} (hk : 0 < D'.k) (h : ArePlusEquivalentUpTo N D D')
    (h' : ArePlusEquivalentUpTo N D' D'') : ArePlusEquivalentUpTo N D D'' := by
  intro A A'' J J'' hJ hJ'' m m''
  have := D.finite_generator
  have := D'.finite_generator
  have := D''.finite_generator
  obtain ⟨A'⟩ := Diag.nonempty_analyticData D'
  obtain ⟨J', hJ'⟩ := exists_isPlusRegular A'
  exact (h A A' J J' hJ hJ' m ⟨0, hk⟩).trans (h' A' A'' J' J'' hJ' hJ'' ⟨0, hk⟩ m'')
    (plusCount_of_neg m J) (plusCount_of_neg _ J') (plusCount_of_neg m'' J'')

/-- The relation is transitive. -/
theorem ArePlusEquivalent.trans (hk : 0 < D'.k) (h : ArePlusEquivalent D D')
    (h' : ArePlusEquivalent D' D'') : ArePlusEquivalent D D'' :=
  arePlusEquivalent_iff.2 fun N =>
    (arePlusEquivalent_iff.1 h N).trans hk (arePlusEquivalent_iff.1 h' N)

/-- At a regular path with vanishing parities of an admissible diagram with one basepoint the
square vanishes on `+`. -/
theorem levelMap_plusCount_sq_eq_zero (hk : D.k = 1) (hD : D.IsAdmissible) (A : AnalyticData D)
    {J : PlusPath D} (hJ : IsPlusRegular A J)
    (hparity : ∀ x, Degeneration.parity D.lower D.upper J x = 0) (m : Fin D.k)
    (v : ↥(univ : Set D.Generator) × Flavour.plus.levels →₀ ZMod 2) :
    levelMap (plusCount D m J) Flavour.plus.levels
      (levelMap (plusCount D m J) Flavour.plus.levels v) = 0 := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have := D.finite_generator
  obtain ⟨l, w, hw⟩ := A.exists_range_eq_marked
  have h := A.levelInputs_univ (by norm_num) ENNReal.ofNat_ne_top hJ.1 hJ.2 hk m hw hD hparity
  have hz : convolve (plusCount D m J) (plusCount D m J) = fun _ _ _ => 0 :=
    funext fun x => funext fun y => funext fun n =>
      h.convolve_eq_zero D.isCurveFamily_lower D.isCurveFamily_upper D.crosses x y n
  rw [← LinearMap.comp_apply,
    (levelMap_comp_hat_plus (plusCount_of_neg m J) (plusCount_of_neg m J)).2, hz]
  exact Finsupp.ext fun p => by
    rw [levelMap_apply (fun x y i _ => by simp)]
    simp

/-- **Equivalent counts give one plus homology**, when the parities of generic paths vanish. -/
theorem ArePlusEquivalent.arePlusIsomorphic
    (hparity : ∀ E : PointedDiagram, E.k = 1 → E.IsAdmissible → ∀ A : AnalyticData E,
      A.HoldsForGenericPath fun J => ∀ x, Degeneration.parity E.lower E.upper J x = 0)
    (hk : D.k = 1) (hk' : D'.k = 1) (hD : D.IsAdmissible) (hD' : D'.IsAdmissible)
    (h : ArePlusEquivalent D D') : ArePlusIsomorphic D D' := fun A A' => by
  refine ⟨_, _,
    A.toNearlySymmetricData.holdsForGenericPath_forall (P := fun i : Bool => cond i
        (IsPlusRegular A) fun J => ∀ x, Degeneration.parity D.lower D.upper J x = 0)
      (Bool.forall_bool.2 ⟨hparity D hk hD A, holdsForGenericPath_isPlusRegular A⟩),
    A'.toNearlySymmetricData.holdsForGenericPath_forall (P := fun i : Bool => cond i
        (IsPlusRegular A') fun J => ∀ x, Degeneration.parity D'.lower D'.upper J x = 0)
      (Bool.forall_bool.2 ⟨hparity D' hk' hD' A', holdsForGenericPath_isPlusRegular A'⟩),
    fun J J' hJ hJ' m m' => ?_⟩
  have := D.finite_generator
  have := D'.finite_generator
  exact nonempty_linearEquiv_plus (c := plusCount D m J) (c' := plusCount D' m' J')
    (plusCount_of_neg m J) (plusCount_of_neg m' J')
    (levelMap_plusCount_sq_eq_zero hk hD A (hJ true) (hJ false) m)
    (levelMap_plusCount_sq_eq_zero hk' hD' A' (hJ' true) (hJ' false) m')
    fun N => (h A A' J J' (hJ true) (hJ' true) m m' N).areEquivalentUpTo

end FloerAnalysis.FlavourLevels
