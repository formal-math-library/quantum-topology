/-
Chains of moves between diagrams with numbered pairs of basepoints give equivalent minus complexes.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Moves.Valid
import Canon.Lemmas.FloerAnalysis.MINUS.RelativeEquivalence
import Canon.Lemmas.FloerAnalysis.MINUS.RelativeGradings

/-!
# The minus complex of diagrams with numbered pairs of basepoints

A diagram of a link carries pairs of basepoints, each lying on a component.  Numbering the pairs
numbers the variables of the minus complex, so the complexes of diagrams that moves join are
modules over one ring.  They are compared up to shifts of the gradings, which change along a class
by `μ - 2 Σ n_w` and, for every component, by the sum of `n_z - n_w` over its pairs.

## Main definitions

* `FloerAnalysis.Link.LinkPointed k`: a diagram with `k` numbered pairs of basepoints.
* `FloerAnalysis.Link.LinkPointed.IsRelativeGrading`: gradings up to shifts.
* `FloerAnalysis.Link.LinkPointed.AreRelativelyEquivalent`: equivalence up to shifts.
* `FloerAnalysis.Link.LinkPointed.IsValid`: admissible, with relative gradings and classes
  between any two generators.

## Main results

* `FloerAnalysis.Link.LinkPointed.IsRelativeGrading.exists_eq_shift`: uniqueness up to constants.
-/

open Set
open scoped Manifold ContDiff ENNReal

open HeegaardFloer

noncomputable section

namespace FloerAnalysis.Link

/-- A pointed diagram whose basepoints are numbered, with a further point paired to each. -/
structure LinkPointed (k : ℕ) where
  /-- The diagram. -/
  D : PointedDiagram
  /-- The numbered basepoints. -/
  w : Fin k → D.Surface
  /-- The further points. -/
  z : Fin k → D.Surface
  /-- The numbering has no repetition. -/
  w_injective : Function.Injective w
  /-- The numbered points are the basepoints of the diagram. -/
  range_w : range w = range D.w

namespace LinkPointed

variable {k r : ℕ}

/-- A numbered diagram has as many basepoints as numbers. -/
theorem k_eq (P : LinkPointed k) : P.D.k = k := by
  have := congrArg Set.ncard P.range_w
  rw [ncard_range_of_injective P.w_injective, ncard_range_of_injective P.D.w_injective,
    Nat.card_fin, Nat.card_fin] at this
  exact this.symm

/-- The numbered basepoints are off the circles. -/
theorem w_mem_offCurves (P : LinkPointed k) (i : Fin k) :
    P.w i ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper) := by
  obtain ⟨m, hm⟩ := P.range_w ▸ mem_range_self i
  exact hm ▸ P.D.w_notMem m

/-- The paths of endomorphism fields on the symmetric product of the diagram. -/
abbrev Path (P : LinkPointed k) : Type :=
  ℝ → ∀ x : SymmetricProductSpace P.D.Surface P.D.d,
    TangentSpace 𝓘(ℝ, Fin P.D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin P.D.d → ℂ) x

/-- The minus differential, the variable `i` counting the multiplicity at `w i`. -/
abbrev differential (P : LinkPointed k) (J : P.Path) :=
  minusDifferential (range ∘ P.D.lower) (range ∘ P.D.upper) P.w J

/-- Gradings up to shifts: along every class they change by `μ - 2 Σ n_w` and, for each component,
by the sum of `n_z - n_w` over the pairs on it. -/
def IsRelativeGrading (P : LinkPointed k) (comp : Fin k → Fin r) (M : P.D.Generator → ℤ)
    (A : P.D.Generator → Fin r → ℚ) : Prop :=
  (∀ (x y : P.D.Generator)
    (φ : WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) x.1 y.1) (μ : ℤ)
    (nw : Fin k → ℤ),
    HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ P.D.lower) (range ∘ P.D.upper) φ μ →
    (∀ i, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ P.D.lower) (range ∘ P.D.upper)
      (P.w i) φ (nw i)) →
    M x - M y = maslovDifference μ nw) ∧
  ∀ (x y : P.D.Generator)
    (φ : WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) x.1 y.1) (j : Fin r)
    (nw nz : Fin k → ℤ),
    (∀ i, comp i = j → HasClassMultiplicity SymmetricProductSpace.mk (range ∘ P.D.lower)
      (range ∘ P.D.upper) (P.w i) φ (nw i)) →
    (∀ i, comp i = j → HasClassMultiplicity SymmetricProductSpace.mk (range ∘ P.D.lower)
      (range ∘ P.D.upper) (P.z i) φ (nz i)) →
    A x j - A y j = alexanderDifference comp nw nz j

variable {comp : Fin k → Fin r}

/-- Shifted relative gradings are relative gradings. -/
theorem IsRelativeGrading.shift {P : LinkPointed k} {M : P.D.Generator → ℤ}
    {A : P.D.Generator → Fin r → ℚ} (h : P.IsRelativeGrading comp M A) (a : ℤ) (b : Fin r → ℚ) :
    P.IsRelativeGrading comp (fun x => M x - a) (fun x => A x - b) :=
  ⟨fun x y φ μ nw hμ hn => (sub_sub_sub_cancel_right _ _ _).trans (h.1 x y φ μ nw hμ hn),
    fun x y φ j nw nz hw hz => (sub_sub_sub_cancel_right (A x j) (A y j) (b j)).trans
      (h.2 x y φ j nw nz hw hz)⟩

/-- A diagram is valid for a distribution of the pairs over components when it is admissible,
its further points are off the circles, any two generators are joined by a class and relative
gradings exist. -/
structure IsValid (P : LinkPointed k) (comp : Fin k → Fin r) : Prop where
  /-- The diagram is admissible. -/
  isAdmissible : P.D.IsAdmissible
  /-- The further points are off the circles. -/
  z_mem_offCurves : ∀ i, P.z i ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper)
  /-- Any two generators are joined by a class. -/
  joined : ∀ x y : P.D.Generator,
    Nonempty (WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) x.1 y.1)
  /-- Relative gradings exist. -/
  gradings : ∃ M A, P.IsRelativeGrading comp M A

/-- **Uniqueness.** Two pairs of relative gradings of a valid diagram differ by constants. -/
theorem IsRelativeGrading.exists_eq_shift {P : LinkPointed k} (hP : P.IsValid comp)
    {M M' : P.D.Generator → ℤ} {A A' : P.D.Generator → Fin r → ℚ}
    (h : P.IsRelativeGrading comp M A) (h' : P.IsRelativeGrading comp M' A') :
    ∃ (a : ℤ) (b : Fin r → ℚ), M' = (fun x => M x - a) ∧ A' = fun x => A x - b := by
  rcases isEmpty_or_nonempty P.D.Generator with he | ⟨⟨y⟩⟩
  · exact ⟨0, 0, funext fun x => he.elim x, funext fun x => he.elim x⟩
  refine ⟨M y - M' y, A y - A' y, funext fun x => ?_, funext fun x => funext fun j => ?_⟩
  all_goals
    obtain ⟨φ⟩ := hP.joined x y
    choose nw hnw using fun i => CLS.exists_hasClassMultiplicity
      (notMem_of_mem_offCurves (P.w_mem_offCurves i)).1
      (notMem_of_mem_offCurves (P.w_mem_offCurves i)).2 φ
  · obtain ⟨μ, hμ⟩ := (DiagramClasses.existsUnique_hasClassMaslovIndex P.D.isCurveFamily_lower
      P.D.isCurveFamily_upper P.D.crosses φ).exists
    have := (h.1 x y φ μ nw hμ hnw).trans (h'.1 x y φ μ nw hμ hnw).symm
    linarith
  · choose nz hnz using fun i => CLS.exists_hasClassMultiplicity
      (notMem_of_mem_offCurves (hP.z_mem_offCurves i)).1
      (notMem_of_mem_offCurves (hP.z_mem_offCurves i)).2 φ
    have := (h.2 x y φ j nw nz (fun i _ => hnw i) fun i _ => hnz i).trans
      (h'.2 x y φ j nw nz (fun i _ => hnw i) fun i _ => hnz i).symm
    simp only [Pi.sub_apply]
    linarith

/-- The minus complexes are equivalent up to shifts, for all relative gradings. -/
def AreRelativelyEquivalent (comp : Fin k → Fin r) (P : LinkPointed k) (J : P.Path)
    (Q : LinkPointed k) (J' : Q.Path) : Prop :=
  ∀ M A, P.IsRelativeGrading comp M A → ∀ M' A', Q.IsRelativeGrading comp M' A' →
    ∃ (a : ℤ) (b : Fin r → ℚ), FilteredHomotopyEquivalent
      (fun i : Fin k => Pi.single (comp i) (1 : ℚ)) (maslovPiece M) (alexanderLevel comp A)
      (P.differential J) (maslovPiece fun x => M' x - a) (alexanderLevel comp fun x => A' x - b)
      (Q.differential J')

variable {P Q R : LinkPointed k} {J : P.Path} {J' : Q.Path} {J'' : R.Path}

/-- The equivalence up to shifts is symmetric. -/
theorem AreRelativelyEquivalent.symm (h : AreRelativelyEquivalent comp P J Q J') :
    AreRelativelyEquivalent comp Q J' P J := fun M' A' hQ M A hP => by
  obtain ⟨a, b, e⟩ := h M A hP M' A' hQ
  have := P.D.finite_generator
  have := Q.D.finite_generator
  have he := (e.shift (-a) (-b)).symm
  beta_reduce at he
  rw [show (fun x => M' x - a - -a) = M' from funext fun x => by ring,
    show (fun x => A' x - b - -b) = A' from funext fun x => by abel] at he
  exact ⟨-a, -b, he⟩

/-- The equivalence up to shifts is transitive through a diagram with relative gradings. -/
theorem AreRelativelyEquivalent.trans (h : AreRelativelyEquivalent comp P J Q J')
    (h' : AreRelativelyEquivalent comp Q J' R J'')
    (hQ : ∃ M A, Q.IsRelativeGrading comp M A) :
    AreRelativelyEquivalent comp P J R J'' := fun M A hP M'' A'' hR => by
  obtain ⟨M', A', hQ⟩ := hQ
  obtain ⟨a, b, e⟩ := h M A hP M' A' hQ
  obtain ⟨a', b', e'⟩ := h' M' A' hQ M'' A'' hR
  have := Q.D.finite_generator
  have := R.D.finite_generator
  have he := e'.shift a b
  beta_reduce at he
  rw [show (fun x => M'' x - a' - a) = fun x => M'' x - (a' + a) from funext fun x => by ring,
    show (fun x => A'' x - b' - b) = fun x => A'' x - (b' + b) from funext fun x => by abel] at he
  exact ⟨a' + a, b' + b, e.trans he⟩

/-- A path of structures for the data all whose non-constant discs between generators are
regular in the Sobolev exponent three. -/
def IsGood (P : LinkPointed k) (A : AnalyticData P.D) (J : P.Path) : Prop :=
  haveI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  A.IsPath J ∧ P.D.IsMinusRegular 3 J

variable (Good : ∀ P : LinkPointed k, AnalyticData P.D → P.Path → Prop) (comp)

/-- The minus complexes of all good paths for all data of two diagrams are equivalent up to
shifts. -/
def AreEquivalentForGoodPaths (P Q : LinkPointed k) : Prop :=
  ∀ (A : AnalyticData P.D) (A' : AnalyticData Q.D) (J : P.Path) (J' : Q.Path),
    Good P A J → Good Q A' J' → AreRelativelyEquivalent comp P J Q J'

variable {Good comp}

/-- The relation is symmetric. -/
theorem AreEquivalentForGoodPaths.symm (h : AreEquivalentForGoodPaths comp Good P Q) :
    AreEquivalentForGoodPaths comp Good Q P :=
  fun A A' J J' hJ hJ' => (h A' A J' J hJ' hJ).symm

/-- The relation is transitive through a valid diagram with a good path. -/
theorem AreEquivalentForGoodPaths.trans (h : AreEquivalentForGoodPaths comp Good P Q)
    (h' : AreEquivalentForGoodPaths comp Good Q R) (hg : ∃ A J, Good Q A J)
    (hQ : Q.IsValid comp) : AreEquivalentForGoodPaths comp Good P R := by
  obtain ⟨B, I, hI⟩ := hg
  exact fun A A' J J' hJ hJ' => (h A B J I hJ hI).trans (h' B A' I J' hI hJ') hQ.gradings

end LinkPointed

/-- A doubly pointed diagram as a diagram with one numbered pair. -/
def ofDoublyPointed (P : DoublyPointed) : LinkPointed 1 where
  D := P.D
  w := fun _ => P.D.w P.m
  z := fun _ => P.z
  w_injective := fun i j _ => Subsingleton.elim i j
  range_w := by
    have : Subsingleton (Fin P.D.k) := by rw [P.k_eq_one]; infer_instance
    rw [range_const]
    exact Set.eq_singleton_iff_unique_mem.2
      ⟨mem_range_self _, fun x ⟨m, hm⟩ => hm ▸ congrArg P.D.w (Subsingleton.elim m P.m)⟩ |>.symm

end FloerAnalysis.Link
