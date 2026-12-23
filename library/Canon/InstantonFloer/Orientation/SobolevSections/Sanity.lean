/-
Tests of the framings of operators on weighted spaces of sections over `ℝ × S³`.
-/
import Canon.InstantonFloer.Orientation.SobolevSections
import Canon.Lemmas.InstantonFloer.BijectiveFraming
import Canon.Lemmas.InstantonFloer.ComplexFraming
import Canon.Lemmas.InstantonFloer.FramingIndex
import Canon.Lemmas.InstantonFloer.SobolevSections.EmptyPart
import Canon.Lemmas.InstantonFloer.SobolevSections.Examples
import Canon.Lemmas.InstantonFloer.SobolevSections.Orientations
import Canon.Lemmas.InstantonFloer.TrivialConnection.ComplexSigns
import Canon.Lemmas.InstantonFloer.TrivialConnection.Crossing
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Framings on weighted Sobolev spaces: tests

Over the part of the cylinder without points every space of sections is zero.  So a border is a
framing when it is an invertible matrix, the relative signs are the signs of determinants, and a
family of framings is transported with a sign exactly when this sign is constant from some time on.

Over the cylinder on the round sphere the linearised operator of the trivial connection is
invertible for all small positive weights, although constant functions lie in the kernel of the
Hessian, and so are the operators that join it to its complex linear part.  So the border without
unknowns and equations is a framing of them all; a border with as many equations as unknowns is one
when the matrix of its integrals is invertible, and transport keeps the signs of the determinants.
Transport along a path of operators that meets one with a kernel reverses the orientation.

A pointwise norm is the square root of a quadratic form in the value at the point: a sum of two
lengths, the length at another point and the square of a length are none.  For a metric the form is
positive definite, the length is a norm, and the weighted spaces are vector spaces.  The norms
follow the laws of weights, volumes and conformal changes, and `exp(-δ t)` on `t ≥ 0` lies in the
space of the weight `ε` exactly when `ε < δ`.  Relative signs and signs of transport are unique.
For closable operators between norms that are given by quadratic forms, a framing gives the index of
a Fredholm operator, and its orientations are two: relative signs are units, symmetric and
multiplicative.
-/

namespace SingularInstanton.SobolevSectionsTests

noncomputable section

open scoped Quaternion Topology
open MeasureTheory Filter Metric TrivialConnection

/-- The part of the cylinder without points. -/
def emptyPart : SobolevData where
  slice _ := ∅
  density _ _ := 1
  density_nonneg _ _ := zero_le_one
  norm u t := pairNorm 1 (u t)
  isPointwiseNorm_norm := exists_pairNorm_eq 1
  valueNorm u t := pairNorm 1 (u t)
  isPointwiseNorm_valueNorm := exists_pairNorm_eq 1

/-- It is the part over the empty set of the cylinder with the round metric. -/
theorem emptyPart_eq : emptyPart = cylinderData ∅ 1 := by
  simp [emptyPart, cylinderData]

/-- The border with `k` unknowns and `k` equations between them. -/
def matrixBorder {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) : Border PairPath PairPath :=
  ⟨k, k, 0, 0, M⟩

/-- On classes it is the same matrix. -/
theorem classBorder_matrixBorder {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) :
    classBorder (matrixBorder M) = ⟨k, k, 0, 0, M⟩ := by
  have e : (fun j => toClass ((matrixBorder M).ψ j)) = 0 := funext fun _ => toClass_zero
  exact congrArg (fun ψ => (⟨k, k, ψ, 0, M⟩ : Border SectionClass SectionClass)) e

section EmptyPart

variable {D : PairPath → PairPath} (hD : D 0 = 0)
include hD

/-- Over the empty part a border is a framing exactly when its vectors and functions are zero and
its matrix is invertible. -/
theorem isFraming_emptyPart {b : Border PairPath PairPath} :
    emptyPart.IsFraming D b ↔ b.ψ = 0 ∧ b.Q = 0 ∧ Function.Bijective b.M.mulVec := by
  rw [emptyPart_eq]
  exact isFraming_empty_iff hD

/-- Over the empty part all spaces are zero. -/
theorem emptyPart_spaces (ε : ℝ) : emptyPart.extend D ε = (fun _ => 0) ∧
    emptyPart.domain D ε = {0} ∧ emptyPart.values ε = {0} ∧ emptyPart.forms = {fun _ => 0} := by
  rw [emptyPart_eq]
  exact ⟨extend_empty hD ε, domain_empty hD ε, squareIntegrable_empty 1 ε, forms_empty 1⟩

/-- Over the empty part the relative sign of a matrix and of the border without unknowns is the sign
of the determinant. -/
theorem hasRelSign_matrixBorder {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) :
    emptyPart.HasRelSign D (matrixBorder M) (matrixBorder (0 : Matrix (Fin 0) (Fin 0) ℝ))
      (SignType.sign M.det : ℤ) := by
  refine Eventually.of_forall fun ε => ?_
  obtain ⟨h1, h2, h3, h4⟩ := emptyPart_spaces hD ε
  rw [h1, h2, h3, h4, classBorder_matrixBorder, classBorder_matrixBorder]
  exact relSign_matrix M

end EmptyPart

/-- Over the empty part transport carries the matrices `M T` to the border without unknowns with the
sign that their determinants have for all large `T`; if there is none, with no sign. -/
theorem isTransportSign_matrixBorder {D : ℝ → ℝ → PairPath → PairPath} (hD : ∀ T r, D T r 0 = 0)
    {k : ℝ → ℕ} {M : ∀ T, Matrix (Fin (k T)) (Fin (k T)) ℝ} {s : ℤ} (hs : s ≠ 0) :
    emptyPart.IsTransportSign D (fun T => matrixBorder (M T))
      (fun _ => matrixBorder (0 : Matrix (Fin 0) (Fin 0) ℝ)) s ↔
        ∀ᶠ T in atTop, (SignType.sign (M T).det : ℤ) = s := by
  have e : ∀ ε T : ℝ, TransportSign (fun r => emptyPart.extend (D T r) ε)
      (⋂ r ∈ Set.Icc (0 : ℝ) 1, emptyPart.domain (D T r) ε) (emptyPart.values ε) emptyPart.forms
      (classBorder (matrixBorder (M T))) (classBorder (matrixBorder (0 : Matrix (Fin 0) (Fin 0) ℝ)))
      s ↔ (SignType.sign (M T).det : ℤ) = s := fun ε T => by
    have h := fun r => emptyPart_spaces (hD T r) ε
    rw [(h 0).2.2.1, (h 0).2.2.2, classBorder_matrixBorder, classBorder_matrixBorder,
      ← transportSign_matrix_iff (U := SectionClass) (T := SectionClass) (M T) hs]
    simp only [(h _).1, (h _).2.1]
    have hi : ⋂ r ∈ Set.Icc (0 : ℝ) 1, ({0} : Set SectionClass) = {0} := by
      rw [Set.biInter_const (Set.nonempty_Icc.2 zero_le_one)]
    rw [hi]
  simp only [SobolevData.IsTransportSign, e, ← eventually_atTop, eventually_const]

/-- Over the empty part a complex framing has the sign of the border without unknowns, since the
determinant of a complex matrix as a real matrix is positive. -/
theorem hasRelSign_of_isComplexFraming {D J JT : PairPath → PairPath} (hD : D 0 = 0)
    (hJ : mapClass J 0 = 0) (hJT : mapClass JT 0 = 0) {b : Border PairPath PairPath}
    (hb : emptyPart.IsComplexFraming D J JT b) :
    emptyPart.HasRelSign D b (matrixBorder (0 : Matrix (Fin 0) (Fin 0) ℝ)) 1 := by
  refine hb.2.mono fun ε h => ?_
  obtain ⟨h1, h2, h3, h4⟩ := emptyPart_spaces hD ε
  rw [h1, h2, h3, h4] at h ⊢
  obtain ⟨k, l, ψ, Q, M, e, hQ, hf⟩ := h
  rw [e] at hf ⊢
  rw [classBorder_matrixBorder]
  refine relSign_ofComplex_of_bijOn (U0 := ⊥) (T0 := ⊥) (J := mapClass J)
    ⟨fun _ _ => (add_zero _).symm, fun _ _ => (smul_zero _).symm⟩ ?_ ?_ ?_ hQ hf
    ((isFraming_matrix_iff (0 : Matrix (Fin 0) (Fin 0) ℝ)).2 (by simp)) ⟨rfl, rfl⟩
  · rintro u rfl
    exact hJ
  · rintro u rfl
    exact hJT.symm
  · simp [Set.BijOn, Set.MapsTo, Set.InjOn, Set.SurjOn]

/-! ### The trivial connection over the round cylinder -/

/-- The linearised operator of the trivial connection over the round sphere. -/
abbrev linearisation : PairPath → PairPath :=
  linearizedOperator (sphere 0 1) 1 (fun _ => 0) fun _ => 0

/-- It is the first of the operators `d/dt + K^s`, `0 ≤ s ≤ 1`, of the trivial connection. -/
theorem linearisation_eq : linearisation = trivialOperator 0 := by
  funext u t
  simp [trivialOperator, transitionOperator, linearizedOperator]

section TrivialConnection

variable {k l : ℕ} {u η : Fin k → PairPath} {v ζ : Fin l → PairPath}
  (hu : ∀ j, u j ∈ roundData.testSections) (hη : ∀ i, η i ∈ roundData.testSections)
  (hv : ∀ j, v j ∈ roundData.testSections) (hζ : ∀ i, ζ i ∈ roundData.testSections)
  (M : Matrix (Fin k) (Fin k) ℝ) (N : Matrix (Fin l) (Fin l) ℝ)
include hu hη

/-- The border of the vectors `D (u j)`, of the integrals against the sections `η i` and of the
matrix `M` frames the linearised operator `D` exactly when the matrix with the entries `M i j - ∫ ⟨η
i, u j⟩` is invertible.  So the border without unknowns and equations is a framing. -/
theorem isFraming_linearisation : roundData.IsFraming linearisation
    (squareBorder linearisation u η M) ↔ (pairingMatrix u η M).det ≠ 0 := by
  rw [linearisation_eq]
  exact isFraming_trivialOperator_iff ⟨le_rfl, zero_le_one⟩ hu hη M

/-- Its relative sign to the border without unknowns and equations is that of the determinant. -/
theorem hasRelSign_linearisation : roundData.HasRelSign linearisation
    (squareBorder linearisation u η M) (squareBorder linearisation Fin.elim0 Fin.elim0 0)
      (SignType.sign (pairingMatrix u η M).det : ℤ) := by
  rw [linearisation_eq]
  exact hasRelSign_trivialOperator ⟨le_rfl, zero_le_one⟩ hu hη M _ _

include hv hζ

/-- Transport along the operators `d/dt + K^s` from the linearised operator to its complex linear
part keeps the signs of the determinants: no eigenvalue of `K^s` meets the small positive weights.
-/
theorem isTransportSign_trivialOperator : roundData.IsTransportSign (fun _ s => trivialOperator s)
    (fun _ => squareBorder (trivialOperator 0) u η M)
    (fun _ => squareBorder (trivialOperator 1) v ζ N)
    (SignType.sign (pairingMatrix u η M).det * SignType.sign (pairingMatrix v ζ N).det) :=
  TrivialConnection.isTransportSign_trivialOperator hu hη M hv hζ N

end TrivialConnection

/-- Complex framings of the complex linear part have the sign of the border without unknowns and
equations. -/
theorem hasRelSign_complexFraming {b : Border PairPath PairPath}
    (hb : roundData.IsComplexFraming (trivialOperator 1) fieldStructure fieldStructure b) :
    roundData.HasRelSign (trivialOperator 1) b
      (squareBorder (trivialOperator 1) Fin.elim0 Fin.elim0 0) 1 :=
  TrivialConnection.hasRelSign_of_isComplexFraming hb _ _

/-- The border of a real matrix frames the complex linear part exactly when the matrix is
invertible, and its relative sign to the border without unknowns and equations is that of the
determinant. -/
theorem matrixBorder_trivialOperator {k : ℕ} (R : Matrix (Fin k) (Fin k) ℝ) :
    (roundData.IsFraming (trivialOperator 1) (matrixBorder R) ↔ R.det ≠ 0) ∧
      roundData.HasRelSign (trivialOperator 1) (matrixBorder R)
        (squareBorder (trivialOperator 1) Fin.elim0 Fin.elim0 0) (SignType.sign R.det : ℤ) := by
  have h0 : ∀ _ : Fin k, (0 : PairPath) ∈ roundData.testSections := fun _ =>
    SobolevData.zero_mem_testSections
  have h1 (u : PairPath) : integralAgainst 0 u = 0 := by
    simp [integralAgainst, valueAt]
  have h2 : squareBorder (trivialOperator 1) 0 0 R = matrixBorder R := by
    refine congrArg₂ (fun ψ Q => (⟨k, k, ψ, Q, R⟩ : Border PairPath PairPath))
      (funext fun _ => (isClosable_trivialOperator 1).map_zero)
      (funext fun u => funext fun _ => h1 u)
  have h3 : (pairingMatrix 0 0 R).det = R.det := congrArg Matrix.det
    ((congrArg (R - ·) (funext fun _ => funext fun _ => h1 0)).trans (sub_zero R))
  rw [← h2, ← h3]
  exact ⟨isFraming_trivialOperator_iff ⟨zero_le_one, le_rfl⟩ h0 h0 R,
    hasRelSign_trivialOperator ⟨zero_le_one, le_rfl⟩ h0 h0 R Fin.elim0 Fin.elim0⟩

/-- What fails: a real matrix with negative determinant is a framing, but no complex one. -/
theorem not_isComplexFraming_matrixBorder {k : ℕ} {R : Matrix (Fin k) (Fin k) ℝ}
    (hR : R.det < 0) : roundData.IsFraming (trivialOperator 1) (matrixBorder R) ∧
      ¬ roundData.IsComplexFraming (trivialOperator 1) fieldStructure fieldStructure
        (matrixBorder R) := by
  have h := matrixBorder_trivialOperator R
  refine ⟨h.1.2 hR.ne, fun h1 => ?_⟩
  obtain ⟨ε, h2, h3⟩ := (h.2.and (hasRelSign_complexFraming h1)).exists
  rw [h2, sign_neg hR] at h3
  exact absurd h3 (by decide)

/-- The complex structure carries zero to zero. -/
theorem fieldStructure_zero : fieldStructure 0 = 0 ∧ mapClass fieldStructure 0 = 0 := by
  refine ⟨funext fun t => ?_, AEEqFun.ext ?_⟩
  · rw [fieldStructure, complexStructure_one_firstField]
    refine Prod.ext (funext fun x => neg_zero) (funext fun a => funext fun x => ?_)
    fin_cases a <;> simp
  · filter_upwards [weighted_mapClass 0 0, AEEqFun.coeFn_zero (α := ℝ × EuclideanSpace ℝ (Fin 4))
      (β := ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) (μ := cylinderMeasure)] with p h1 h2
    simpa [weighted, h2] using h1

/-- The border of a complex matrix is a complex framing of the complex linear part exactly when the
matrix is invertible. -/
theorem isComplexFraming_ofComplex_iff {k : ℕ} (M : Matrix (Fin k) (Fin k) ℂ) :
    roundData.IsComplexFraming (trivialOperator 1) fieldStructure fieldStructure
      (Border.ofComplex fieldStructure k k 0 0 M) ↔ M.det ≠ 0 := by
  obtain ⟨h0, h0'⟩ := fieldStructure_zero
  obtain ⟨R, h1, h2, h3⟩ : ∃ R : Matrix (Fin (k * 2)) (Fin (k * 2)) ℝ,
      Border.ofComplex fieldStructure k k 0 0 M = matrixBorder R ∧
      Border.ofComplex (mapClass fieldStructure) k k 0 0 M =
        (⟨k * 2, k * 2, 0, 0, R⟩ : Border SectionClass SectionClass) ∧
      R.det = Complex.normSq M.det := by
    refine ⟨_, congrArg₂ (fun ψ Q => (⟨k * 2, k * 2, ψ, Q, _⟩ : Border PairPath PairPath))
      (funext fun j => ?_) (funext fun u => funext fun i => ite_self 0),
      congrArg₂ (fun ψ Q => (⟨k * 2, k * 2, ψ, Q, _⟩ : Border SectionClass SectionClass))
      (funext fun j => ?_) (funext fun u => funext fun i => ite_self 0), det_realification M⟩
    · exact (congrArg (ite _ 0) h0).trans (ite_self 0)
    · exact (congrArg (ite _ 0) h0').trans (ite_self 0)
  have h4 := (matrixBorder_trivialOperator R).1
  rw [h3, Ne, Complex.normSq_eq_zero] at h4
  rw [h1]
  refine ⟨fun h => h4.1 ⟨h.1, h.2.mono fun ε ⟨_, _, _, _, _, _, _, h5⟩ => h5⟩, fun h => ?_⟩
  have h5 := h4.2 h
  exact ⟨h5.1, h5.2.mono fun ε h6 => ⟨k, k, 0, 0, M, (classBorder_matrixBorder R).trans h2.symm,
    fun _ _ _ => (mul_zero _).symm, h6⟩⟩

/-- Two sections with the identity matrix frame the complex linear part. -/
private theorem isFraming_pair {v w : PairPath} (hv : v ∈ roundData.testSections)
    (hw : w ∈ roundData.testSections) : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (classBorder ⟨2, 2, ![v, w], 0, 1⟩).IsFraming (roundData.extend (trivialOperator 1) ε)
        (roundData.domain (trivialOperator 1) ε) (roundData.values ε) roundData.forms := by
  have hq := isQuadratic_roundData
  have hc := isClosable_trivialOperator 1
  have hψ (j : Fin 2) : ![v, w] j ∈ roundData.testSections := by
    fin_cases j
    exacts [hv, hw]
  have h0 (u : PairPath) : integralAgainst 0 u = 0 := by
    simp [integralAgainst, valueAt]
  filter_upwards [eventually_bijOn_trivialOperator ⟨zero_le_one, le_rfl⟩] with ε hb
  choose g hg hg' using fun j => hb.surjOn (hq.toClass_mem ε (hψ j))
  have h1 : (1 - Matrix.of fun i j => (0 : SectionClass → Fin 2 → ℝ) (g j) i).det ≠ 0 :=
    (congrArg Matrix.det (sub_zero (1 : Matrix (Fin 2) (Fin 2) ℝ))).trans_ne (by simp)
  exact (isFraming_iff_of_bijOn (U0 := SobolevData.domainSubmodule hq hq hc.toIsTestOperator ε)
    (T0 := hq.squareSubmodule ε) (Q0 := roundData.forms) (SobolevData.isLinearMap_extend hq hq
      hc.toIsTestOperator (hc.eq_zero_of_isImage ε)) hb hg hg' (Q := 0) (M := 1)
    (fun i => ⟨_, ⟨0, SobolevData.zero_mem_testSections, rfl⟩, funext fun u => (h0 _).symm⟩)
    ⟨fun _ _ => (add_zero _).symm, fun _ _ => (smul_zero _).symm⟩).2 h1

/-- The complex structure acts on the class of a smooth section. -/
private theorem mapClass_fieldStructure {v : PairPath} (hv : v ∈ roundData.testSections) :
    mapClass fieldStructure (toClass v) = toClass (fieldStructure v) := by
  have h (u : PairPath) (q) : valueAt (fieldStructure u) q = complexValue (valueAt u q) := by
    rw [valueAt, fieldStructure, complexStructure_one_firstField]
    rfl
  refine toClass_congr ?_
  filter_upwards [valueAt_ofClass_toClass (SobolevData.aestronglyMeasurable_of_test hv)] with q hq
  rw [h, h, hq]

/-- The border of two sections and the identity matrix is a complex framing of the complex linear
part exactly when the second section is the first times the imaginary unit. -/
theorem isComplexFraming_pair_iff {v w : PairPath} (hv : v ∈ roundData.testSections)
    (hw : w ∈ roundData.testSections) :
    roundData.IsComplexFraming (trivialOperator 1) fieldStructure fieldStructure
      ⟨2, 2, ![v, w], 0, 1⟩ ↔ toClass w = toClass (fieldStructure v) := by
  rw [← mapClass_fieldStructure hv]
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨ε, k, l, ψ, Q, M, e, -⟩ := h.exists
    obtain rfl : k = 1 := by
      have h1 : 2 = k * 2 := congrArg Sigma.fst e
      omega
    have h1 (j : Fin 2) := congrFun (congrArg (fun b => b.padψ 2) e) j
    have h2 : toClass v = ψ 0 := by
      simpa [classBorder, Border.padψ, Border.ofComplex, Border.m, Border.ψ, Fin.divNat] using h1 0
    rw [h2]
    simpa [classBorder, Border.padψ, Border.ofComplex, Border.m, Border.ψ, Fin.modNat,
      Fin.divNat] using h1 1
  · intro h
    refine ⟨⟨fun j => ?_, fun i => ?_⟩, (isFraming_pair hv hw).mono fun ε hf =>
      ⟨1, 1, fun _ => toClass v, 0, fun _ _ => 1, ?_, fun _ _ _ => (mul_zero _).symm, hf⟩⟩
    · fin_cases j
      exacts [hv, hw]
    · exact ⟨0, SobolevData.zero_mem_testSections, funext fun u => by
        simp [integralAgainst, valueAt, Border.Q]⟩
    · refine congrArg (fun x => (⟨2, 2, x⟩ : Border SectionClass SectionClass))
        (Prod.ext (funext fun j => ?_) (Prod.ext (funext₂ fun u i => ?_) ?_))
      · fin_cases j
        · rfl
        · exact h
      · exact (ite_self 0).symm
      · ext i j
        change (1 : Matrix (Fin 2) (Fin 2) ℝ) i j = _
        fin_cases i <;> fin_cases j <;> simp [Fin.modNat]

/-- Transport can reverse an orientation: there is a path of operators from the linearised one, with
a kernel in its middle, along which the border without unknowns and equations, a framing at both
ends, is carried to itself with the sign `-1`. -/
theorem exists_isTransportSign_neg : ∃ D : ℝ → PairPath → PairPath, D 0 = linearisation ∧
    (∃ u ∈ roundData.testSections, u ≠ 0 ∧ D (1 / 2) u = 0) ∧
    ∀ e : Border PairPath PairPath, e.m = 0 ∧ e.n = 0 →
      roundData.IsFraming (D 0) e ∧ roundData.IsFraming (D 1) e ∧
        roundData.IsTransportSign (fun _ => D) (fun _ => e) (fun _ => e) (-1) :=
  linearisation_eq ▸ exists_isTransportSign_neg_one

/-! ### Pointwise norms -/

/-- The norm of pairs of a function and a 1-form for a metric on the sphere is a pointwise norm. -/
theorem isPointwiseNorm_pairNorm (G : Gram) : IsPointwiseNorm fun u t => pairNorm G (u t) :=
  exists_pairNorm_eq G

/-- Each metric on the sphere gives the data of the pairs over a part of the cylinder. -/
theorem exists_sobolevData (V : Set ℍ[ℝ]) (G : Gram) : ∃ S : SobolevData,
    S.slice = (fun _ => V) ∧ S.density = (fun _ x => Real.sqrt (G x).det) ∧
      S.norm = (fun u t => pairNorm G (u t)) ∧ S.valueNorm = S.norm :=
  ⟨cylinderData V G, rfl, rfl, rfl, rfl⟩

/-- A pointwise norm is not negative and homogeneous, and it depends on the value at the point
alone. -/
theorem isPointwiseNorm_laws {N : PairPath → ℝ → ℍ[ℝ] → ℝ} (h : IsPointwiseNorm N) (u v : PairPath)
    (c t : ℝ) (x : ℍ[ℝ]) : 0 ≤ N u t x ∧ N (c • u) t x = |c| * N u t x ∧
      ((u t).1 x = (v t).1 x → (∀ a, (u t).2 a x = (v t).2 a x) → N u t x = N v t x) := by
  obtain ⟨q, hq⟩ := h
  refine ⟨?_, ?_, fun h1 h2 => ?_⟩
  · rw [hq]
    exact Real.sqrt_nonneg _
  · have h1 : (((c • u) t).1 x, fun a => ((c • u) t).2 a x) =
        c • ((u t).1 x, fun a => (u t).2 a x) := rfl
    rw [hq, hq, h1, QuadraticMap.map_smul, smul_eq_mul, Real.sqrt_mul (mul_self_nonneg c),
      Real.sqrt_mul_self_eq_abs]
  · rw [hq, hq, h1, funext h2]

/-- What fails: the sum of the lengths of two components comes from no quadratic form, the length at
the antipodal point belongs to another point, and the square of a length is not homogeneous. -/
theorem not_isPointwiseNorm : (¬ IsPointwiseNorm fun u t x => ‖(u t).1 x‖ + ‖(u t).2 0 x‖) ∧
    (¬ IsPointwiseNorm fun u t x => ‖(u t).1 (-x)‖) ∧
      ¬ IsPointwiseNorm fun u t x => ‖(u t).1 x‖ ^ 2 := by
  refine ⟨fun ⟨q, hq⟩ => ?_, fun h => ?_, fun h => ?_⟩
  · have h (a b : ℍ[ℝ]) (hab : 0 < ‖a‖ + ‖b‖) : q 0 0 (a, fun _ => b) = (‖a‖ + ‖b‖) ^ 2 := by
      rw [sq, (Real.sqrt_eq_iff_mul_self_eq_of_pos hab).1
        (hq (fun _ => (fun _ => a, fun _ _ => b)) 0 0).symm]
    have h1 := QuadraticMap.polar_neg_right (q 0 0) (1, fun _ => 0) (0, fun _ => 1)
    have e (b : ℍ[ℝ]) : ((1 : ℍ[ℝ]), fun _ : Fin 3 => (0 : ℍ[ℝ])) + (0, fun _ => b) =
        (1, fun _ => b) := by
      simp [Pi.add_def]
    have e1 : -((0 : ℍ[ℝ]), fun _ : Fin 3 => (1 : ℍ[ℝ])) = (0, fun _ => -1) := by
      simp [Pi.neg_def]
    rw [QuadraticMap.polar, QuadraticMap.polar, e1, e, e] at h1
    rw [h _ _ (by simp), h _ _ (by simp), h _ _ (by simp), h _ _ (by simp), h _ _ (by simp)] at h1
    norm_num at h1
  · have h1 := (isPointwiseNorm_laws h (fun _ => (Set.indicator {1} 1, 0)) 0 0 0 (-1)).2.2
    have h2 : (-1 : ℍ[ℝ]) = 1 := by simpa using h1
    exact absurd (congrArg QuaternionAlgebra.re h2) (by norm_num)
  · have h1 := (isPointwiseNorm_laws h (fun _ => (1, 0)) 0 2 0 0).2.1
    norm_num at h1

/-- So these are the lengths of no data. -/
theorem norm_ne (S : SobolevData) : (S.norm ≠ fun u t x => ‖(u t).1 x‖ + ‖(u t).2 0 x‖) ∧
    (S.norm ≠ fun u t x => ‖(u t).1 (-x)‖) ∧ S.norm ≠ fun u t x => ‖(u t).1 x‖ ^ 2 :=
  ⟨fun h => not_isPointwiseNorm.1 (h ▸ S.isPointwiseNorm_norm),
    fun h => not_isPointwiseNorm.2.1 (h ▸ S.isPointwiseNorm_norm),
    fun h => not_isPointwiseNorm.2.2 (h ▸ S.isPointwiseNorm_norm)⟩

/-- The norms of sections and of their values are homogeneous on classes of sections. -/
theorem normSq_smul {S : SobolevData} {N : PairPath → ℝ → ℍ[ℝ] → ℝ}
    (hN : N = S.norm ∨ N = S.valueNorm) (c ε : ℝ) (u : SectionClass) :
    S.normSq N ε (c • u) = ENNReal.ofReal (c ^ 2) * S.normSq N ε u := by
  have h : IsPointwiseNorm N := by
    rcases hN with rfl | rfl
    exacts [S.isPointwiseNorm_norm, S.isPointwiseNorm_valueNorm]
  rw [SobolevData.normSq, SobolevData.normSq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae ((AEEqFun.coeFn_smul c u).mono fun p hp => ?_)
  have h1 : valueAt (ofClass (c • u)) p = valueAt (c • ofClass u) p := by
    rw [valueAt_smul, Pi.smul_apply, valueAt_ofClass, valueAt_ofClass, hp, Pi.smul_apply]
  have h2 := isPointwiseNorm_laws h (ofClass u) 0 c p.1 (toQuaternion p.2)
  have h3 := (isPointwiseNorm_laws h (ofClass (c • u)) (c • ofClass u) c p.1
    (toQuaternion p.2)).2.2 (congrArg Prod.fst h1) (congrFun (congrArg Prod.snd h1))
  dsimp only
  rw [h3, h2.2.1, mul_pow, sq_abs, ← ENNReal.ofReal_mul (sq_nonneg c), mul_left_comm]

/-- A length that vanishes at a point only for the value zero is a norm there: the length of a sum
is at most the sum of the lengths. -/
theorem length_add_le {S : SobolevData} {N : PairPath → ℝ → ℍ[ℝ] → ℝ}
    (hN : N = S.norm ∨ N = S.valueNorm) {t : ℝ} {x : ℍ[ℝ]}
    (h0 : ∀ u, N u t x = 0 → (u t).1 x = 0 ∧ ∀ a, (u t).2 a x = 0) (u v : PairPath) :
    N (u + v) t x ≤ N u t x + N v t x := by
  obtain ⟨q, hq⟩ : IsPointwiseNorm N := by
    rcases hN with rfl | rfl
    exacts [S.isPointwiseNorm_norm, S.isPointwiseNorm_valueNorm]
  have h1 (w : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) : 0 ≤ q t x w := by
    by_contra! h2
    obtain ⟨h3, h4⟩ := h0 (fun _ => (fun _ => w.1, fun a _ => w.2 a))
      ((hq _ _ _).trans (Real.sqrt_eq_zero_of_nonpos h2.le))
    rw [show w = 0 from Prod.ext h3 (funext h4), QuadraticMap.map_zero] at h2
    exact h2.false
  set a : ℍ[ℝ] × (Fin 3 → ℍ[ℝ]) := ((u t).1 x, fun a => (u t).2 a x)
  set b : ℍ[ℝ] × (Fin 3 → ℍ[ℝ]) := ((v t).1 x, fun a => (v t).2 a x)
  have h2 := LinearMap.BilinForm.apply_sq_le_of_symm (QuadraticMap.associated (R := ℝ) (q t x))
    (fun w => (h1 w).trans_eq (QuadraticMap.associated_eq_self_apply ℝ _ w).symm)
    ⟨QuadraticMap.associated_isSymm ℝ (q t x)⟩ a b
  rw [QuadraticMap.associated_eq_self_apply, QuadraticMap.associated_eq_self_apply] at h2
  have h3 : q t x (a + b) = q t x a + q t x b + 2 * QuadraticMap.associated (q t x) a b := by
    rw [QuadraticMap.associated_apply]
    simp
  rw [hq, hq, hq, show ((((u + v) t).1 x, fun a => ((u + v) t).2 a x) :
    ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) = a + b from rfl, h3]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt (h1 a), Real.sq_sqrt (h1 b), mul_assoc, ← Real.sqrt_mul (h1 a)]
  linarith [Real.le_sqrt_of_sq_le h2]

/-- The length that a metric defines vanishes only for the value zero, where its Gram matrix is
positive definite. -/
theorem cylinderData_norm_eq_zero_iff (V : Set ℍ[ℝ]) {G : Gram} {x : ℍ[ℝ]} (hG : (G x).PosDef)
    (u : PairPath) (t : ℝ) :
    (cylinderData V G).norm u t x = 0 ↔ (u t).1 x = 0 ∧ ∀ a, (u t).2 a x = 0 := by
  refine ⟨fun h => ?_, fun ⟨h1, h2⟩ => by simp [cylinderData, pairNorm, h1, h2]⟩
  by_contra h1
  have h2 : ((u t).1 x, fun a => (u t).2 a x) ≠ (0 : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) := fun h2 =>
    h1 ⟨congrArg Prod.fst h2, congrFun (congrArg Prod.snd h2)⟩
  exact (Real.sqrt_pos.2 (valueForm_pos hG h2)).ne' h

/-- Over an open part of the sphere with a smooth metric the weighted spaces are vector spaces. -/
theorem add_smul_mem_values {U : Set ℍ[ℝ]} (hU : IsOpen U) {G : Gram}
    (hG : ∀ a d, SmoothOn (fun y => G y a d) (U ∩ sphere 0 1))
    (hpos : ∀ x ∈ U ∩ sphere 0 1, (G x).PosDef) {ε : ℝ} {u w : SectionClass}
    (hu : u ∈ (cylinderData (U ∩ sphere 0 1) G).values ε)
    (hw : w ∈ (cylinderData (U ∩ sphere 0 1) G).values ε) (c : ℝ) :
    u + c • w ∈ (cylinderData (U ∩ sphere 0 1) G).values ε :=
  (isQuadratic_cylinderData hU rfl hG hpos).add_smul_mem hu hw c

/-- The images of sections under the operator zero have norm zero. -/
theorem normSq_eq_zero_of_isImage {S : SobolevData} {ε : ℝ} {u w : SectionClass}
    (h : S.IsImage 0 ε u w) : S.normSq S.valueNorm ε w = 0 := by
  obtain ⟨_, _, φ, _, _, h1⟩ := h
  have h2 : (0 : SectionClass) - w = (-1 : ℝ) • w :=
    (zero_sub w).trans (neg_one_smul ℝ w).symm
  simp only [Pi.zero_apply, toClass_zero, h2, normSq_smul (Or.inr rfl)] at h1
  simpa using tendsto_nhds_unique tendsto_const_nhds h1

/-- More volume gives larger norms. -/
theorem normSq_le_of_density_eq_add {S S' T : SobolevData} (h : T.density = S.density + S'.density)
    (N : PairPath → ℝ → ℍ[ℝ] → ℝ) (ε : ℝ) (u : SectionClass) : S.normSq N ε u ≤ T.normSq N ε u := by
  refine lintegral_mono fun p => ENNReal.ofReal_le_ofReal ?_
  rw [h]
  have h1 := S'.density_nonneg p.1 (toQuaternion p.2)
  gcongr
  exact le_add_of_nonneg_right h1

/-! ### Weights, volumes and metrics -/

/-- The square of the norm is a quadratic function of the pointwise norm. -/
theorem normSq_const_mul (S : SobolevData) (N : PairPath → ℝ → ℍ[ℝ] → ℝ) (c ε : ℝ)
    (u : SectionClass) : S.normSq (fun v t x => c * N v t x) ε u =
      ENNReal.ofReal (c ^ 2) * S.normSq N ε u := by
  rw [SobolevData.normSq, SobolevData.normSq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun p => ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg c)]
  ring_nf

/-- It is proportional to the volume. -/
theorem normSq_density_mul {S T : SobolevData} {c : ℝ} (hc : 0 ≤ c)
    (h : T.density = c • S.density) (N : PairPath → ℝ → ℍ[ℝ] → ℝ) (ε : ℝ) (u : SectionClass) :
    T.normSq N ε u = ENNReal.ofReal c * S.normSq N ε u := by
  rw [SobolevData.normSq, SobolevData.normSq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun p => ?_
  rw [← ENNReal.ofReal_mul hc, h]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring_nf

/-- A pointwise norm that is `exp(-c t)` times another one gives for the weight `ε + c` what the
other one gives for the weight `ε`. -/
theorem normSq_exp_mul (S : SobolevData) (N : PairPath → ℝ → ℍ[ℝ] → ℝ) (c ε : ℝ)
    (u : SectionClass) :
    S.normSq (fun v t x => Real.exp (-c * t) * N v t x) (ε + c) u = S.normSq N ε u := by
  refine lintegral_congr fun p => congrArg ENNReal.ofReal ?_
  have h : Real.exp (2 * (ε + c) * p.1) = Real.exp (2 * ε * p.1) * Real.exp (c * p.1) ^ 2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have h1 : Real.exp (c * p.1) * Real.exp (-c * p.1) = 1 := by
    rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
  rw [h, show ∀ a b d e n : ℝ, a * b ^ 2 * d * (e * n) ^ 2 = a * d * n ^ 2 * (b * e) ^ 2 from
    fun a b d e n => by ring, h1, one_pow, mul_one]

/-- The function `exp(-δ t)` on `t ≥ 0`, times a fixed 1-form, lies in the space of the weight `ε`
exactly when `ε < δ`. -/
theorem toClass_exp_mem_values_iff {δ ε : ℝ} :
    toClass (fun t => restrict (sphere 0 1)
      (thetaPair ((Set.Ici 0).indicator (fun s => Real.exp (-δ * s)) t))) ∈ roundData.values ε ↔
      ε < δ := by
  rw [toClass_theta_mem_values_iff (Measurable.indicator (by fun_prop) measurableSet_Ici)]
  have h (t : ℝ) : ENNReal.ofReal (3 * Real.exp (2 * ε * t) *
      (Set.Ici 0).indicator (fun s => Real.exp (-δ * s)) t ^ 2) =
        (Set.Ici 0).indicator (fun s => ENNReal.ofReal (3 * Real.exp (2 * (ε - δ) * s))) t := by
    by_cases ht : t ∈ Set.Ici (0 : ℝ)
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, ← Real.exp_nat_mul, mul_assoc,
        ← Real.exp_add]
      congr 3
      push_cast
      ring
    · simp [Set.indicator_of_notMem ht]
  simp only [h]
  rw [lintegral_indicator measurableSet_Ici]
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · by_contra h2
    refine h1.ne (top_le_iff.1 (le_of_eq_of_le (b := ∫⁻ _ in Set.Ici (0 : ℝ), 1) (by simp) ?_))
    refine setLIntegral_mono' measurableSet_Ici fun t ht => ENNReal.one_le_ofReal.2 ?_
    have h3 := Real.one_le_exp (x := 2 * (ε - δ) * t) (mul_nonneg (by linarith) ht)
    linarith
  · have h2 : IntegrableOn (fun t : ℝ => 3 * Real.exp (2 * (ε - δ) * t)) (Set.Ici 0) :=
      (integrableOn_Ici_iff_integrableOn_Ioi (by simp)).2
        ((integrableOn_exp_mul_Ioi (by linarith) 0).const_mul 3)
    exact (lintegral_mono fun t => le_of_eq (Real.enorm_eq_ofReal (by positivity)).symm).trans_lt
      h2.2

/-- The border with the one unknown `p`, the vector `u` and the equation `p = 0`. -/
def vectorBorder (u : PairPath) : Border PairPath PairPath := ⟨1, 1, fun _ => u, 0, 1⟩

/-- A 1-form that grows like `exp (-t / T)` as `t → -∞` and is zero for `t > 0`. -/
def growingForm (T : ℝ) : PairPath := fun t =>
  thetaPair ((Set.Iic 0).indicator (fun s => Real.exp (-s / T)) t)

/-- It lies in the space of the weight `ε` exactly when `1 / T < ε`. -/
theorem growingForm_mem_values_iff {ε T : ℝ} :
    toClass (growingForm T) ∈ roundData.values ε ↔ 1 / T < ε := by
  have h0 : valueAt (growingForm T) =ᵐ[cylinderMeasure]
      valueAt fun t => restrict (sphere 0 1) (growingForm T t) := by
    filter_upwards [SobolevData.ae_norm_eq_one] with p hp
    refine Prod.ext (congrFun (restrict_thetaPair_fst _ _) _).symm (funext fun a => ?_)
    exact (restrict_thetaPair_snd_of_mem _ a (mem_sphere_zero_iff_norm.2 hp)).symm
  rw [toClass_congr h0]
  refine (toClass_theta_mem_values_iff
    (Measurable.indicator (by fun_prop) measurableSet_Iic) ε).trans ?_
  have h (t : ℝ) : ENNReal.ofReal (3 * Real.exp (2 * ε * t) *
      (Set.Iic 0).indicator (fun s => Real.exp (-s / T)) t ^ 2) =
        (Set.Iic 0).indicator (fun s => ENNReal.ofReal (3 * Real.exp (2 * (ε - 1 / T) * s))) t := by
    by_cases ht : t ∈ Set.Iic (0 : ℝ)
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, ← Real.exp_nat_mul, mul_assoc,
        ← Real.exp_add]
      congr 3
      push_cast
      ring
    · simp [Set.indicator_of_notMem ht]
  simp only [h]
  rw [lintegral_indicator measurableSet_Iic]
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · by_contra h2
    refine h1.ne (top_le_iff.1 (le_of_eq_of_le (b := ∫⁻ _ in Set.Iic (0 : ℝ), 1) (by simp) ?_))
    refine setLIntegral_mono' measurableSet_Iic fun t ht => ENNReal.one_le_ofReal.2 ?_
    have h3 := Real.one_le_exp (x := 2 * (ε - 1 / T) * t)
      (mul_nonneg_of_nonpos_of_nonpos (by linarith) ht)
    linarith
  · exact (lintegral_mono fun t => (Real.enorm_eq_ofReal (by positivity)).ge).trans_lt
      ((integrableOn_exp_mul_Iic (by linarith) 0).const_mul 3).2

/-- The weight comes before the length: for each small weight the border with that vector frames the
linearised operator as soon as `T` is large, and transport keeps the orientation, although for no
positive `T` the vector lies in the spaces of all small weights. -/
theorem isTransportSign_growingForm :
    roundData.IsTransportSign (fun _ _ => linearisation) (fun T => vectorBorder (growingForm T))
      (fun T => vectorBorder (growingForm T)) 1 := by
  rw [linearisation_eq]
  have hq := isQuadratic_roundData
  have hc := isClosable_trivialOperator 0
  filter_upwards [eventually_bijOn_trivialOperator (s := 0) ⟨le_rfl, zero_le_one⟩,
    self_mem_nhdsWithin] with ε hb hε
  refine ⟨1 / ε + 1, fun T hT => ?_⟩
  have h2 : 1 / ε < T := (lt_add_one _).trans_le hT
  have hl := SobolevData.isLinearMap_extend hq hq hc.toIsTestOperator (hc.eq_zero_of_isImage ε)
  obtain ⟨g, hg, hgz⟩ := hb.surjOn (growingForm_mem_values_iff.2
    ((one_div_lt hε ((one_div_pos.2 hε).trans h2)).1 h2))
  have h0 : (fun _ => (0 : ℝ)) ∈ roundData.forms :=
    ⟨_, ⟨0, SobolevData.zero_mem_testSections, rfl⟩, by
      funext u
      simp [integralAgainst, valueAt]⟩
  set E := SobolevData.domainSubmodule hq hq hc.toIsTestOperator ε
  set F := hq.squareSubmodule ε
  have hf : (classBorder (vectorBorder (growingForm T))).IsFraming
      (roundData.extend (trivialOperator 0) ε) (E : Set SectionClass) F roundData.forms :=
    (isFraming_iff_of_bijOn (U0 := E) (T0 := F) hl hb (fun _ => hg) (fun _ => hgz) (fun _ => h0)
      ⟨fun _ _ => (add_zero _).symm, fun _ _ => (smul_zero _).symm⟩).2 (by
        show ((1 : Matrix (Fin 1) (Fin 1) ℝ) - 0).det ≠ 0
        simp)
  have h1 := transportSign_constant hl (g := classBorder (vectorBorder (growingForm T))) hf
  rw [relSign_self hf E.zero_mem F.zero_mem hl.map_zero] at h1
  rw [Set.biInter_const (Set.nonempty_Icc.2 zero_le_one)]
  exact h1

/-- The space of values depends on the norm of the values and not on that of the unknowns. -/
theorem values_congr {S T : SobolevData} (hs : S.slice = T.slice) (hd : S.density = T.density)
    (hn : S.valueNorm = T.valueNorm) : S.values = T.values := by
  funext ε
  simp only [SobolevData.values, SobolevData.squareIntegrable, SobolevData.normSq, hs, hd, hn]

/-- When the norm of the values is `exp t` times that of the unknowns, the function `exp(-δ t)` on
`t ≥ 0` lies in the space of values of the weight `ε` exactly when `ε + 1 < δ`. -/
theorem exists_valueNorm_exp : ∃ S : SobolevData, S.slice = roundData.slice ∧
    S.density = roundData.density ∧ S.norm = roundData.norm ∧
    (∀ u t x, S.valueNorm u t x = Real.exp t * S.norm u t x) ∧ ∀ δ ε : ℝ,
      toClass (fun t => restrict (sphere 0 1)
        (thetaPair ((Set.Ici 0).indicator (fun s => Real.exp (-δ * s)) t))) ∈ S.values ε ↔
        ε + 1 < δ := by
  obtain ⟨q, hq⟩ := roundData.isPointwiseNorm_valueNorm
  refine ⟨{ roundData with
    valueNorm := fun u t x => Real.exp (-(-1) * t) * roundData.valueNorm u t x
    isPointwiseNorm_valueNorm := ⟨fun t x => Real.exp (-(-1) * t) ^ 2 • q t x, fun u t x => ?_⟩ },
    rfl, rfl, rfl, fun u t x => ?_, fun δ ε => ?_⟩
  · beta_reduce
    rw [hq, smul_apply, smul_eq_mul, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (Real.exp_pos _).le]
  · simp [cylinderData]
  · have h := normSq_exp_mul roundData roundData.valueNorm (-1) (ε + 1)
    rw [← toClass_exp_mem_values_iff]
    refine and_congr Iff.rfl (iff_of_eq (congrArg (· < ⊤) ?_))
    rw [← h, add_neg_cancel_right]
    rfl

/-- Images are limits in the norm of the values: if it vanishes, every value is an image of zero,
and no operator is closable. -/
theorem isImage_zero_of_valueNorm_eq_zero {S : SobolevData} (hS : S.valueNorm = 0)
    (D : PairPath → PairPath) {ε : ℝ} {w : SectionClass} (hw : w ∈ S.values ε) :
    S.IsImage D ε 0 w := by
  have h1 : S.normSq S.norm ε 0 = 0 := by
    have h : (0 : ℝ) • (0 : SectionClass) = 0 := zero_smul ℝ (0 : SectionClass)
    simpa [h] using normSq_smul (S := S) (Or.inl rfl) 0 ε 0
  have h2 (u : SectionClass) : S.normSq S.valueNorm ε u = 0 := by
    simp [hS, SobolevData.normSq]
  refine ⟨⟨?_, h1 ▸ ENNReal.zero_lt_top⟩, hw, fun _ => 0,
    fun _ => SobolevData.zero_mem_testSections, ?_, ?_⟩
  · filter_upwards [AEEqFun.coeFn_zero (α := ℝ × EuclideanSpace ℝ (Fin 4))
      (β := ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) (μ := cylinderMeasure)] with p hp
    simp [hp]
  · simp [toClass_zero, h1]
  · simp [h2]

/-- The metric `r²` times the round one gives `r³` times the square of the norm of a function, and
`r` times that of a 1-form. -/
theorem normSq_scaled {r : ℝ} (hr : 0 < r) (ε : ℝ) (u : SectionClass) :
    ((∀ᵐ p ∂cylinderMeasure, (u p).2 = 0) →
      (cylinderData (sphere 0 1) fun _ => r ^ 2 • 1).normSq
        (cylinderData (sphere 0 1) fun _ => r ^ 2 • 1).norm ε u =
          ENNReal.ofReal (r ^ 3) * roundData.normSq roundData.norm ε u) ∧
    ((∀ᵐ p ∂cylinderMeasure, (u p).1 = 0) →
      (cylinderData (sphere 0 1) fun _ => r ^ 2 • 1).normSq
        (cylinderData (sphere 0 1) fun _ => r ^ 2 • 1).norm ε u =
          ENNReal.ofReal r * roundData.normSq roundData.norm ε u) := by
  have hp : ((r ^ 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by positivity)
  have hd : Real.sqrt ((r ^ 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det = r ^ 3 := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, ← pow_mul,
      show r ^ (2 * 3) = (r ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hi : ((r ^ 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹ = (r ^ 2)⁻¹ • 1 := by
    refine Matrix.inv_eq_right_inv ?_
    rw [smul_mul_smul_comm, mul_one, mul_inv_cancel₀ (by positivity), one_smul]
  have h (c : ℝ) (hc : 0 ≤ c) (h1 : ∀ᵐ p ∂cylinderMeasure,
      r ^ 3 * valueForm (fun _ => r ^ 2 • 1) (toQuaternion p.2) (u p) =
        c * valueForm 1 (toQuaternion p.2) (u p)) :
      (cylinderData (sphere 0 1) fun _ => r ^ 2 • 1).normSq
        (cylinderData (sphere 0 1) fun _ => r ^ 2 • 1).norm ε u =
          ENNReal.ofReal c * roundData.normSq roundData.norm ε u := by
    rw [SobolevData.normSq_eq, SobolevData.normSq_eq,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae (h1.mono fun p h2 => ?_)
    dsimp only
    rw [energy_cylinderData hp, energy_cylinderData (by exact Matrix.PosDef.one), valueAt_ofClass,
      hd, h2, ← ENNReal.ofReal_mul hc]
    simp
    ring_nf
  refine ⟨fun h1 => h _ (by positivity) (h1.mono fun p h2 => ?_),
    fun h1 => h _ hr.le (h1.mono fun p h2 => ?_)⟩
  · simp [valueForm, hi, h2]
  · simp only [valueForm, hi, h2, norm_zero, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      inv_one, Pi.one_apply]
    rw [← Finset.mul_sum]
    field_simp
    simp

/-! ### The index and the two orientations -/

/-- Two borders have one relative sign over an operator. -/
theorem hasRelSign_unique {S : SobolevData} {D : PairPath → PairPath}
    {b b' : Border PairPath PairPath} {s s' : ℤ} (h : S.HasRelSign D b b' s)
    (h' : S.HasRelSign D b b' s') : s = s' :=
  h.unique h'

/-- Transport along a family of operators has one sign. -/
theorem isTransportSign_unique {S : SobolevData} {D : ℝ → ℝ → PairPath → PairPath}
    {b b' : ℝ → Border PairPath PairPath} {s s' : ℤ} (h : S.IsTransportSign D b b' s)
    (h' : S.IsTransportSign D b b' s') : s = s' :=
  h.unique h'

section Orientations

variable {S : SobolevData} {D : PairPath → PairPath} (hN : S.IsQuadratic S.norm)
  (hV : S.IsQuadratic S.valueNorm) (hD : S.IsClosable D) {b b' b'' : Border PairPath PairPath}
  {s s' : ℤ}
include hN hV hD

/-- The index is that of a Fredholm operator: for all small weights the sections that the operator
carries to a space of finite dimension, with the vectors of a framing in it, form a space whose
dimension is greater by the number of equations minus that of unknowns. -/
theorem finrank_preimage_of_isFraming (hb : S.IsFraming D b) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ F : Submodule ℝ SectionClass, FiniteDimensional ℝ F →
      (F : Set SectionClass) ⊆ S.values ε → (∀ j, toClass (b.ψ j) ∈ F) →
        ∃ E : Submodule ℝ SectionClass,
          (E : Set SectionClass) = {u | u ∈ S.domain D ε ∧ S.extend D ε u ∈ F} ∧
            FiniteDimensional ℝ E ∧ Module.finrank ℝ E + b.m = Module.finrank ℝ F + b.n := by
  filter_upwards [hb.2, hD.isLinear hN hV] with ε h ⟨⟨E, hE, hl⟩, T, hT⟩ F hF hFT hψ
  rw [← hE, ← hT] at h
  rw [← hT] at hFT
  rw [← hE]
  exact h.exists_finrank_eq hl F hFT hψ

/-- All framings of an operator have one index. -/
theorem index_eq_of_isFraming (hb : S.IsFraming D b) (hb' : S.IsFraming D b') :
    (b.n : ℤ) - b.m = b'.n - b'.m := by
  obtain ⟨ε, h1, h2, ⟨⟨E, hE, hl⟩, F, hF⟩⟩ :=
    (hb.2.and (hb'.2.and (hD.isLinear hN hV))).exists
  rw [← hE, ← hF] at h1 h2
  have h3 : b.n + b'.m = b'.n + b.m := h1.index_eq hl h2
  omega

/-- A framing gives one of two orientations: relative signs of framings are `1` or `-1`, symmetric
and multiplicative, a framing has the sign `1` to itself, and some framing has the sign `-1` to
it. -/
theorem hasRelSign_laws (hb : S.IsFraming D b) (hb' : S.IsFraming D b') (hb'' : S.IsFraming D b'')
    (h : S.HasRelSign D b b' s) (h' : S.HasRelSign D b' b'' s') :
    IsUnit s ∧ S.HasRelSign D b' b s ∧ S.HasRelSign D b b'' (s * s') ∧ S.HasRelSign D b b 1 ∧
      ∃ c, S.IsFraming D c ∧ S.HasRelSign D c b (-1) :=
  have hl := hD.isLinear hN hV
  ⟨h.isUnit hl hb hb', h.symm hl, h.mul hl hb hb' hb'' h', SobolevData.hasRelSign_self hl hb,
    SobolevData.exists_opposite hl hb⟩

/-- Along a constant family of operators transport compares framings by their relative sign. -/
theorem isTransportSign_const_iff (hb : S.IsFraming D b) :
    S.IsTransportSign (fun _ _ => D) (fun _ => b) (fun _ => b') s ↔ S.HasRelSign D b b' s := by
  have hl := hD.isLinear hN hV
  have h (ε : ℝ) : ⋂ r ∈ Set.Icc (0 : ℝ) 1, S.domain D ε = S.domain D ε :=
    Set.biInter_const (Set.nonempty_Icc.2 zero_le_one) _
  refine eventually_congr ?_
  filter_upwards [hb.2, hl] with ε h1 ⟨⟨E, hE, hl⟩, F, hF⟩
  rw [h]
  rw [← hE, ← hF] at h1 ⊢
  have h2 := transportSign_constant (g := classBorder b') hl h1
  exact ⟨fun ⟨T₀, h3⟩ => h2.eq_sign (h3 T₀ le_rfl), fun h3 => ⟨0, fun _ _ => h3 ▸ h2⟩⟩

end Orientations

end

end SingularInstanton.SobolevSectionsTests
