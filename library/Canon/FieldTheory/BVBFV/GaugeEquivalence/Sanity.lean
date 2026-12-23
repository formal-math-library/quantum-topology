/-
Tests for changes of gauge fixing.
-/
import Canon.FieldTheory.BVBFV.GaugeEquivalence
import Canon.FieldTheory.BVBFV.BoundaryOperator.Sanity
import Canon.FieldTheory.BVBFV.FeynmanData.Sanity
import Canon.Lemmas.FieldTheory.BVBFV.Glued.Formal
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.ConjugationExtension
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.Existence
import Canon.Lemmas.FieldTheory.BVBFV.TorusBases
import Canon.Lemmas.FieldTheory.BVBFV.Transition
import Canon.Lemmas.FurtherNotions.BVBFVTests.BoundaryConjugation
import Canon.Lemmas.QuantisationTheory.BVBFV.StateScaling

/-!
# Tests for `BVBFV.IsBoundaryConjugation`, `BVBFV.AreGaugeEquivalent` and
`BVBFV.ResidualBases.transition`

* The identity conjugates `Ω` into itself and, without interaction, into the operator of any
  propagator, as do a constant series starting with one and a change of scale of the boundary
  fields; conjugations compose; the zero map, the map counting variables, for a source
  interaction, and maps that change degrees, are not additive or leave the formal functionals are
  none.
* The path ordered exponential of the infinitesimal rule is a conjugation. Every conjugation is
  invertible, and a constant factor of it can be moved to the constant of an equivalence.
* A function symmetric in the letters vanishes on a repeated odd letter, here a `B`-letter.
* `u ⊗ 1` takes solutions of the master equation to solutions, and equivalence is transitive.
* A state is equivalent to itself, to its multiples by a unit and to itself plus an exact term;
  without residual fields the constant one and zero are not equivalent, nor is zero equivalent to
  a functional with a first coefficient off degree zero.
* `u ⊗ 1` at the identity is the identity on formal functions and moves with the Koszul sign.
* The transition of bases to themselves is the identity; scaling the first bases by `t` divides
  their coordinates by `t` and multiplies the conjugate ones by `t`.
* Transitions compose and keep the BV Laplacian. For a shear of the bases, which exists on the
  torus, the transition is not diagonal.
-/

noncomputable section

namespace BVBFV.GaugeEquivalenceSanity

open Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

section Operators

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} (G : GaugeData n M N)
  (η : (p : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The boundary data keep the boundary and have composite fields only. -/
theorem boundaryData_spec :
    (G.boundaryData η).incl = G.incl ∧ (G.boundaryData η).aPart = G.aPart ∧
      (G.boundaryData η).eta = η ∧
      ∀ x : ((G.boundaryData η).variables ι).Point, (CompositeIndex.block? x.1).isSome := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  rintro ⟨(⟨_, _, r⟩ | c), v⟩
  · exact (r : Empty).elim
  · rfl

/-- Sorting by two keys moves the entries with key zero to the front, with the Koszul sign. -/
theorem sortingSign_mul_apply {W : GradedSpace} {R : Type*} [CommRing R] [Algebra ℝ R]
    (p : W.Point → Bool) (l : List W.Point) :
    ∀ F ∈ formalFunctionals W R,
      (((sortingSign (l.map fun x => (W.degree x.1, if p x then (0 : ℕ) else 1))) : ℤˣ) : ℤ) *
        F (l.filter p ++ l.filter fun x => !p x) = F l := by
  induction l with
  | nil => intro F _; simp [sortingSign, sortingParity]
  | cons x l ih =>
    intro F hF
    have h : ((sortingSign (l.map fun x => (W.degree x.1, if p x then (0 : ℕ) else 1)) : ℤˣ) : ℤ) *
        F (x :: (l.filter p ++ l.filter fun x => !p x)) = F (x :: l) :=
      ih (insertion x F) (insertion_mem hF x)
    cases hp : p x with
    | true =>
      have hs : sortingSign ((x :: l).map fun x => (W.degree x.1, if p x then (0 : ℕ) else 1)) =
          sortingSign (l.map fun x => (W.degree x.1, if p x then (0 : ℕ) else 1)) := by
        simp [sortingSign, sortingParity, hp]
      rw [hs, List.filter_cons_of_pos hp, List.filter_cons_of_neg (by simp [hp]), List.cons_append]
      exact h
    | false =>
      have hf : (((l.map fun x => (W.degree x.1, if p x then (0 : ℕ) else 1)).filter
          fun y => y.2 < 1).map Prod.fst).sum = W.listDegree (l.filter p) := by
        rw [GradedSpace.listDegree, List.filter_map, List.map_map]
        refine congrArg List.sum (congrArg (List.map _) (List.filter_congr fun y _ => ?_))
        cases hy : p y <;> simp [hy]
      have hs : sortingSign ((x :: l).map fun x => (W.degree x.1, if p x then (0 : ℕ) else 1)) =
          (W.degree x.1 * W.listDegree (l.filter p)).negOnePow *
            sortingSign (l.map fun x => (W.degree x.1, if p x then (0 : ℕ) else 1)) := by
        rw [← hf]
        simp [sortingSign, sortingParity, hp, Int.negOnePow_add]
      rw [hs, List.filter_cons_of_neg (by simp [hp]), List.filter_cons_of_pos (by simp [hp]),
        formalFunctionals_perm_cons hF, ← h, koszulSign_comm]
      have hk := koszulSign_mul_self (R := R) (W.degree x.1) (W.listDegree (l.filter p))
      simp only [koszulSign] at hk ⊢
      push_cast
      linear_combination ((((sortingSign
        (l.map fun x => (W.degree x.1, if p x then (0 : ℕ) else 1))) : ℤˣ) : ℤ) : R) *
          F (x :: (l.filter p ++ l.filter fun x => !p x)) * hk

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Moving back the boundary entries gives the boundary entries of the list. -/
theorem map_boundaryInclusion (l : List (G.variables ι).Point) :
    (l.filterMap (boundaryPart? G η)).map (boundaryInclusion G η) =
      l.filter fun x => (boundaryPart? G η x).isSome := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨(r | c), v⟩ := x
    · exact ih
    · exact congrArg (List.cons _) ih

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- `1 ⊗ 1` is the identity on formal functions. -/
theorem extendToResidual_id {F : List (G.variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals (G.variables ι) StateRing) :
    extendToResidual G η id F = F := by
  funext l
  show _ * F (_ ++ _) = _
  rw [map_boundaryInclusion]
  convert sortingSign_mul_apply (R := StateRing) (fun x => (boundaryPart? G η x).isSome) l F hF
    using 4
  exact List.filter_congr fun y _ => by cases boundaryPart? G η y <;> rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The dependence on the boundary fields at fixed residual arguments is a formal function. -/
theorem restriction_mem {F : List (G.variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals (G.variables ι) StateRing) (R : List (G.variables ι).Point) :
    (fun b => F (b.map (boundaryInclusion G η) ++ R)) ∈
      formalFunctionals ((G.boundaryData η).variables ι) StateRing := by
  refine ⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x y => ?_⟩
  · obtain (⟨_, _, r⟩ | i) := i
    · exact (r : Empty).elim
    · simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append]
      exact hF.1 _ _ (Sum.inr i) v v'
  · obtain (⟨_, _, r⟩ | i) := i
    · exact (r : Empty).elim
    · simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append]
      exact hF.2.1 _ _ (Sum.inr i) c v
  · obtain ⟨(⟨_, _, r⟩ | i), v⟩ := x
    · exact (r : Empty).elim
    obtain ⟨(⟨_, _, r⟩ | j), w⟩ := y
    · exact (r : Empty).elim
    simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append]
    exact hF.2.2 _ _ ⟨Sum.inr i, v⟩ ⟨Sum.inr j, w⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The zero function is symmetric in the letters. -/
theorem isWordSymmetric_zero : IsWordSymmetric G (0 : List (G.variables ι).Point → StateRing) :=
  fun _ _ _ _ _ _ _ _ _ => (mul_zero _).symm

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The constant one is symmetric in the letters. -/
theorem isWordSymmetric_one : IsWordSymmetric G (one : List (G.variables ι).Point → StateRing) :=
  fun _ _ _ _ _ _ _ _ _ => by simp [one]

variable {G η} in
omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Multiples of symmetric functions are symmetric. -/
theorem isWordSymmetric_smul (a : StateRing) {F : List (G.variables ι).Point → StateRing}
    (hF : IsWordSymmetric G F) : IsWordSymmetric G (a • F) :=
  fun pre post inA u v x y q α =>
    (congrArg (a * ·) (hF pre post inA u v x y q α)).trans (mul_left_comm a _ _)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The dependence on the boundary fields of a symmetric function is symmetric. -/
theorem restriction_wordSymmetric {F : List (G.variables ι).Point → StateRing}
    (hF : IsWordSymmetric G F) (R : List (G.variables ι).Point) :
    IsWordSymmetric (G.boundaryData η) fun b => F (b.map (boundaryInclusion G η) ++ R) := by
  intro pre post inA u v a b q α
  simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append]
  exact hF _ _ inA u v a b q α

variable {G} in
omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The letters of a `B`-word are odd: a symmetric function vanishes where one is repeated. -/
theorem isWordSymmetric_repeat {F : List (G.variables ι).Point → StateRing}
    (hF : IsWordSymmetric G F) (a : ι) (q : ℕ) (α : sideForms n N G.aPartᶜ q) :
    F [⟨Sum.inr (false, ⟨[a, a], by simp⟩, q), α⟩] = 0 := by
  have h : F [⟨Sum.inr (false, ⟨[a, a], by simp⟩, q), α⟩] =
      koszulSign StateRing 1 1 * F [⟨Sum.inr (false, ⟨[a, a], by simp⟩, q), α⟩] :=
    hF [] [] false [] [] a a q α
  have h1 : koszulSign StateRing 1 1 = -1 := by simp [koszulSign]
  rw [h1, neg_one_mul, eq_neg_iff_add_eq_zero, ← two_smul ℝ] at h
  have h2 := congrArg (fun x => (2⁻¹ : ℝ) • x) h
  simpa only [smul_smul, inv_mul_cancel₀ (two_ne_zero' ℝ), one_smul, smul_zero] using h2

variable [T2Space N] [CompactSpace N] [Fintype ι] (V : Interaction n M ι)
  (oN : Manifold.Orientation (𝓡 n) N)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [Fintype ι] in
/-- The identity conjugates `Ω` into itself. -/
theorem isBoundaryConjugation_id : IsBoundaryConjugation G G.eta V oN id :=
  fun _ hF hW => ⟨hF, hW, fun _ _ _ => rfl, fun _ => rfl, fun _ h => h, fun _ => rfl, rfl⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [Fintype ι] in
/-- Without interaction the boundary operator is the unperturbed one, for every propagator. -/
theorem boundaryOperator_boundaryData [IsEmpty V.Monomial]
    (F : List ((G.boundaryData η).variables ι).Point → StateRing) :
    boundaryOperator V (G.boundaryData η) oN F =
      boundaryDeRhamOperator (G.boundaryData η) F := by
  funext l
  exact (congrArg (_ + ·) (BoundaryOperatorSanity.perturbative_of_isEmpty ..)).trans (add_zero _)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space N] [CompactSpace N] [Fintype ι] in
/-- `Ω₀` on the boundary fields does not see the propagator. -/
theorem boundaryDeRhamOperator_boundaryData
    (η' : (p : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ)
    (F : List ((G.boundaryData η).variables ι).Point → StateRing) :
    boundaryDeRhamOperator (G.boundaryData η') F = boundaryDeRhamOperator (G.boundaryData η) F := by
  have h : ∀ (l pre : List ((G.boundaryData η).variables ι).Point),
      boundaryDeRhamAux (G.boundaryData η') F pre l =
        boundaryDeRhamAux (G.boundaryData η) F pre l := by
    intro l
    induction l with
    | nil => intro pre; rfl
    | cons x l ih =>
      intro pre
      rw [boundaryDeRhamAux]
      refine Eq.trans ?_ (boundaryDeRhamAux.eq_2 ..).symm
      refine congrArg₂ (· + ·) ?_ (ih _)
      obtain ⟨(r | c), v⟩ := x <;> rfl
  funext l
  exact congrArg (constantCoefficient _ 1 * ·) (h l [])

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [Fintype ι] in
/-- Without interaction the identity conjugates the operators of any two propagators. -/
theorem isBoundaryConjugation_id_of_isEmpty [IsEmpty V.Monomial] :
    IsBoundaryConjugation G η V oN id := fun F hF hW =>
  ⟨hF, hW, fun _ _ _ => rfl, fun _ => rfl, fun _ h => h, fun _ => rfl,
    (boundaryOperator_boundaryData G G.eta V oN F).trans
      ((boundaryDeRhamOperator_boundaryData G η G.eta F).trans
        (boundaryOperator_boundaryData G η V oN F).symm)⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space N] [CompactSpace N] [Fintype ι] in
/-- `Ω₀` commutes with constant series. -/
theorem boundaryDeRhamAux_smul (a : StateRing) (F : List (G.variables ι).Point → StateRing)
    (l : List (G.variables ι).Point) : ∀ pre,
      boundaryDeRhamAux G (a • F) pre l = a * boundaryDeRhamAux G F pre l := by
  induction l with
  | nil => intro pre; simp [boundaryDeRhamAux]
  | cons x l ih =>
    intro pre
    rw [boundaryDeRhamAux, boundaryDeRhamAux, ih, mul_add]
    simp only [Pi.smul_apply, smul_eq_mul, List.sum_map_mul_left]
    ring

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [Fintype ι] in
/-- Without interaction a constant series starting with one conjugates too. -/
theorem isBoundaryConjugation_smul_of_isEmpty [IsEmpty V.Monomial] {a : StateRing}
    (ha : PowerSeries.coeff 0 a = 1) : IsBoundaryConjugation G η V oN fun F => a • F := by
  intro F hF hW
  refine ⟨Submodule.smul_mem _ a hF, isWordSymmetric_smul a hW, fun F' _ _ => smul_add a F F',
    fun b => smul_comm a b F,
    fun m h l hl => (congrArg (a * ·) (h l hl)).trans (mul_zero a), fun l => ?_, ?_⟩
  · show PowerSeries.coeff 0 (a * F l) = _
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, ha, one_mul]
  · refine Eq.trans ?_ (boundaryOperator_boundaryData G η V oN (a • F)).symm
    refine (congrArg (a • ·) ((boundaryOperator_boundaryData G G.eta V oN F).trans
      (boundaryDeRhamOperator_boundaryData G η G.eta F))).trans ?_
    funext l
    exact (mul_left_comm a _ _).trans
      (congrArg (_ * ·) (boundaryDeRhamAux_smul _ a F l []).symm)

variable {G η V oN}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [Fintype ι] in
/-- Conjugations compose. -/
theorem isBoundaryConjugation_comp
    {η' : (p : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ}
    {u u' : (List ((G.boundaryData η).variables ι).Point → StateRing) →
      List ((G.boundaryData η).variables ι).Point → StateRing}
    (h : IsBoundaryConjugation G η V oN u)
    (h' : IsBoundaryConjugation { G with eta := η } η' V oN u') :
    IsBoundaryConjugation G η' V oN (u' ∘ u) :=
  StatementNotions.BVBFV.isBoundaryConjugation_comp h h'

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [Fintype ι] in
/-- A conjugation takes zero to zero. -/
theorem isBoundaryConjugation_map_zero
    {u : (List ((G.boundaryData η).variables ι).Point → StateRing) →
      List ((G.boundaryData η).variables ι).Point → StateRing}
    (h : IsBoundaryConjugation G η V oN u) : u 0 = 0 := by
  have e := (h 0 (Submodule.zero_mem _) (isWordSymmetric_zero _)).2.2.2.1 0
  rwa [smul_zero, zero_smul] at e

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [Fintype ι] in
/-- A conjugation takes closed functions to closed ones. -/
theorem isBoundaryConjugation_closed
    {u : (List ((G.boundaryData η).variables ι).Point → StateRing) →
      List ((G.boundaryData η).variables ι).Point → StateRing}
    (h : IsBoundaryConjugation G η V oN u)
    {F : List ((G.boundaryData η).variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals ((G.boundaryData η).variables ι) StateRing)
    (hW : IsWordSymmetric (G.boundaryData η) F)
    (hc : boundaryOperator V (G.boundaryData G.eta) oN F = 0) :
    boundaryOperator V (G.boundaryData η) oN (u F) = 0 := by
  have e := (h F hF hW).2.2.2.2.2.2
  refine e.symm.trans (Eq.trans (congrArg u ?_) (isBoundaryConjugation_map_zero h))
  exact hc

variable (G η V oN)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [Fintype ι] in
/-- The zero operator is no conjugation. -/
theorem not_isBoundaryConjugation_zero : ¬ IsBoundaryConjugation G η V oN (fun _ => 0) :=
  fun h => zero_ne_one (α := LaurentPolynomial ℂ)
    (by simpa [one] using (h one one_mem (isWordSymmetric_one _)).2.2.2.2.2.1 [])

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- `ħ² Δ + Ω` kills zero. -/
theorem masterOperator_zero :
    masterOperator V G oN (0 : List (G.variables ι).Point → StateRing) = 0 := by
  classical
  have hdR : ∀ (l pre : List (G.variables ι).Point),
      boundaryDeRhamAux G (0 : List (G.variables ι).Point → StateRing) pre l = 0 := by
    intro l
    induction l with
    | nil => intro pre; rfl
    | cons x l ih => intro pre; simp [boundaryDeRhamAux, ih]
  have hc : ∀ k l, collapseTerm V G oN k (0 : List (G.variables ι).Point → StateRing) l = 0 := by
    intro k l
    refine Finset.sum_eq_zero fun inA _ => Finset.sum_eq_zero fun A _ => Finset.sum_eq_zero
      fun τ _ => Finset.sum_eq_zero fun P _ => mul_eq_zero_of_right _ ?_
    rw [collapsedValue]
    split_ifs <;> simp
  funext l
  simp [masterOperator, boundaryOperator, residualLaplacian, boundaryDeRhamOperator, hdR,
    perturbativeBoundaryOperator, hc, PowerSeries.ext_iff]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A state is equivalent to itself plus an exact term, for the identity and the factor one. -/
theorem areGaugeEquivalent_add_exact (hu : IsBoundaryConjugation G η V oN id)
    {Ψ ξ : List (G.variables ι).Point → StateRing}
    (hΨ : Ψ ∈ formalFunctionals (G.variables ι) StateRing)
    (hξ : ξ ∈ formalFunctionals (G.variables ι) StateRing) (hw : IsWordSymmetric G ξ)
    (hd : HasDegree (-1) ξ) :
    AreGaugeEquivalent G η V oN Ψ (Ψ + masterOperator V { G with eta := η } oN ξ) :=
  ⟨id, 1, ξ, hu, isUnit_one, hξ, hw, hd, by
    rw [extendToResidual_id G η hΨ, one_smul, add_sub_cancel_left]⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A state is equivalent to its multiples by a constant with an inverse. -/
theorem areGaugeEquivalent_smul {Ψ : List (G.variables ι).Point → StateRing}
    (hΨ : Ψ ∈ formalFunctionals (G.variables ι) StateRing) (c : StateRingˣ) :
    AreGaugeEquivalent G G.eta V oN Ψ ((c : StateRing) • Ψ) :=
  ⟨id, (c⁻¹ : StateRingˣ), 0, isBoundaryConjugation_id G V oN, Units.isUnit _,
    Submodule.zero_mem _, isWordSymmetric_zero _, fun _ _ => rfl, by
    rw [extendToResidual_id G G.eta hΨ, smul_smul, Units.inv_mul, one_smul, sub_self]
    exact (masterOperator_zero _ V oN).symm⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A state is equivalent to itself. -/
theorem areGaugeEquivalent_refl {Ψ : List (G.variables ι).Point → StateRing}
    (hΨ : Ψ ∈ formalFunctionals (G.variables ι) StateRing) :
    AreGaugeEquivalent G G.eta V oN Ψ Ψ := by
  simpa using areGaugeEquivalent_smul G V oN hΨ 1

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Without interaction a state is the same for every propagator up to exact terms. -/
theorem areGaugeEquivalent_of_isEmpty [IsEmpty V.Monomial]
    {Ψ ξ : List (G.variables ι).Point → StateRing}
    (hΨ : Ψ ∈ formalFunctionals (G.variables ι) StateRing)
    (hξ : ξ ∈ formalFunctionals (G.variables ι) StateRing) (hw : IsWordSymmetric G ξ)
    (hd : HasDegree (-1) ξ) :
    AreGaugeEquivalent G η V oN Ψ (Ψ + masterOperator V { G with eta := η } oN ξ) :=
  areGaugeEquivalent_add_exact G η V oN (isBoundaryConjugation_id_of_isEmpty G η V oN) hΨ hξ hw hd

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The first coefficient of `(ħ² Δ + Ω) ξ` on residual arguments is that of `ħ² Δ ξ`. -/
theorem coeff_zero_masterOperator (ξ : List (G.variables ι).Point → StateRing)
    {l : List (G.variables ι).Point} (hl : ∀ x ∈ l, CompositeIndex.block? x.1 = none) :
    PowerSeries.coeff 0 (masterOperator V G oN ξ l) =
      hbarMonomial 1 2 * PowerSeries.coeff 0 (residualLaplacian G ξ l) := by
  have hd : ∀ l' : List (G.variables ι).Point, (∀ x ∈ l', CompositeIndex.block? x.1 = none) →
      ∀ pre, boundaryDeRhamAux G ξ pre l' = 0 := by
    intro l'
    induction l' with
    | nil => intros; rfl
    | cons x l' ih =>
      intro h pre
      obtain ⟨(r | c), v⟩ := x
      · simp [boundaryDeRhamAux, boundaryDifferential,
          ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
      · exact absurd (h _ List.mem_cons_self) (by simp [CompositeIndex.block?])
  simp only [masterOperator, boundaryOperator, boundaryDeRhamOperator, Pi.add_apply,
    hd l hl, mul_zero, zero_add, map_add, perturbativeBoundaryOperator, PowerSeries.coeff_mk,
    Finset.sum_range_zero, add_zero]
  exact BoundaryOperatorSanity.coeff_zero_constantCoefficient_mul _ _ _

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [Fintype ι] in
/-- On residual arguments the first coefficient of `(u ⊗ 1) Ψ` is that of `Ψ`. -/
theorem coeff_zero_extendToResidual
    {u : (List ((G.boundaryData η).variables ι).Point → StateRing) →
      List ((G.boundaryData η).variables ι).Point → StateRing}
    (hu : IsBoundaryConjugation G η V oN u) {F : List (G.variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals (G.variables ι) StateRing) (hW : IsWordSymmetric G F)
    {l : List (G.variables ι).Point} (hl : ∀ x ∈ l, CompositeIndex.block? x.1 = none) :
    PowerSeries.coeff 0 (extendToResidual G η u F l) = PowerSeries.coeff 0 (F l) := by
  have hl : ∀ x ∈ l, boundaryPart? G η x = none := fun x hx => by
    obtain ⟨(r | c), v⟩ := x
    · rfl
    · exact absurd (hl _ hx) (by simp [CompositeIndex.block?])
  have hs : sortingSign (l.map fun x => ((G.variables ι).degree x.1,
      if (boundaryPart? G η x).isSome then (0 : ℕ) else 1)) = 1 := by
    clear hF hW
    rename_i hb
    clear hb
    induction l with
    | nil => simp [sortingSign, sortingParity]
    | cons x l ih =>
      have hf : ((l.map fun x => ((G.variables ι).degree x.1,
          if (boundaryPart? G η x).isSome then (0 : ℕ) else 1)).filter fun y => y.2 < 1) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
        simp [hl z (List.mem_cons_of_mem _ hz)]
      have hx : boundaryPart? G η x = none := hl x List.mem_cons_self
      rw [← ih fun y hy => hl y (List.mem_cons_of_mem _ hy)]
      simp only [sortingSign, List.map_cons, sortingParity, hx, Option.isSome_none,
        Bool.false_eq_true, if_false, hf, List.map_nil, List.sum_nil, mul_zero, zero_add]
  have hn : l.filterMap (boundaryPart? G η) = [] := List.filterMap_eq_nil_iff.2 hl
  have hR : l.filter (fun x => (boundaryPart? G η x).isNone) = l :=
    List.filter_eq_self.2 fun x hx => by rw [hl x hx]; rfl
  simp only [extendToResidual, hs, hn, hR, Units.val_one, Int.cast_one, one_mul]
  exact ((hu _ (restriction_mem G η hF l)
    (restriction_wordSymmetric G η hW l)).2.2.2.2.2.1 []).trans
    rfl

/-- A constant with an inverse has a first coefficient with an inverse. -/
theorem coeff_zero_ne_zero {z : StateRing} (hz : IsUnit z) : PowerSeries.coeff 0 z ≠ 0 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff]
  exact (hz.map PowerSeries.constantCoeff).ne_zero

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Without residual fields zero is not equivalent to the constant one. -/
theorem not_areGaugeEquivalent_zero_one [IsEmpty G.Res] :
    ¬ AreGaugeEquivalent G η V oN (0 : List (G.variables ι).Point → StateRing) one := by
  rintro ⟨u, z, ξ, hu, hz, -, -, -, he⟩
  have h := congrArg (fun F => PowerSeries.coeff 0 (F [])) he
  simp only [Pi.sub_apply, Pi.smul_apply, map_sub] at h
  rw [coeff_zero_masterOperator { G with eta := η } V oN ξ (l := []) (by simp),
    coeff_zero_extendToResidual G η V oN hu (Submodule.zero_mem _) (isWordSymmetric_zero _)
      (l := []) (by simp)] at h
  simp [one, residualLaplacian] at h
  exact coeff_zero_ne_zero hz (by simpa [PowerSeries.coeff_zero_eq_constantCoeff] using h)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Without residual fields the constant one is not equivalent to zero. -/
theorem not_areGaugeEquivalent_one_zero [IsEmpty G.Res] :
    ¬ AreGaugeEquivalent G η V oN one (0 : List (G.variables ι).Point → StateRing) := by
  rintro ⟨u, z, ξ, hu, -, -, -, -, he⟩
  have h := congrArg (fun F => PowerSeries.coeff 0 (F [])) he
  simp only [Pi.sub_apply, Pi.smul_apply, map_sub] at h
  rw [coeff_zero_masterOperator { G with eta := η } V oN ξ (l := []) (by simp),
    coeff_zero_extendToResidual G η V oN hu one_mem (isWordSymmetric_one _) (l := []) (by simp)]
    at h
  simp [one, residualLaplacian] at h

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- What is equivalent to zero has its first coefficient in degree zero on residual arguments. -/
theorem coeff_zero_of_areGaugeEquivalent_zero {Ψ' : List (G.variables ι).Point → StateRing}
    (h : AreGaugeEquivalent G η V oN 0 Ψ') {l : List (G.variables ι).Point}
    (hl : ∀ x ∈ l, CompositeIndex.block? x.1 = none) (hdeg : (G.variables ι).listDegree l ≠ 0) :
    PowerSeries.coeff 0 (Ψ' l) = 0 := by
  obtain ⟨u, z, ξ, hu, hz, -, -, hd, he⟩ := h
  have h := congrArg (fun F => PowerSeries.coeff 0 (F l)) he
  simp only [Pi.sub_apply, Pi.smul_apply, map_sub] at h
  rw [coeff_zero_masterOperator { G with eta := η } V oN ξ hl,
    coeff_zero_extendToResidual G η V oN hu (Submodule.zero_mem _) (isWordSymmetric_zero _) hl]
    at h
  have hΔ : residualLaplacian { G with eta := η } ξ l = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun r _ => mul_eq_zero_of_right _
      (hd _ ?_)
    show (G.deg r : ℤ) - 2 + (1 - (G.deg r : ℤ) + (G.variables ι).listDegree l) ≠ -1
    omega
  rw [hΔ, map_zero, mul_zero, Pi.zero_apply, map_zero, sub_zero] at h
  rw [smul_eq_mul, PowerSeries.coeff_zero_eq_constantCoeff, map_mul] at h
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact (mul_eq_zero.1 h).resolve_left (by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact coeff_zero_ne_zero hz)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [Fintype ι] in
/-- **Conjugations are invertible** on the formal functions symmetric in the letters. -/
theorem isBoundaryConjugation_bijOn
    {u : (List ((G.boundaryData η).variables ι).Point → StateRing) →
      List ((G.boundaryData η).variables ι).Point → StateRing}
    (hu : IsBoundaryConjugation G η V oN u) :
    Set.BijOn u
      {F | F ∈ formalFunctionals ((G.boundaryData η).variables ι) StateRing ∧
        IsWordSymmetric (G.boundaryData η) F}
      {F | F ∈ formalFunctionals ((G.boundaryData η).variables ι) StateRing ∧
        IsWordSymmetric (G.boundaryData η) F} :=
  FurtherNotions.BVBFVTests.bijOn_of_isBoundaryConjugation hu

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [Fintype ι] in
/-- **A change of scale of the boundary fields** by `1 + x`, where `x` is the vertex variable, is a
conjugation without interaction. -/
theorem isBoundaryConjugation_scale [IsEmpty V.Monomial] :
    IsBoundaryConjugation G η V oN fun F l => (1 + PowerSeries.X) ^ l.length * F l :=
  FurtherNotions.BVBFVTests.isBoundaryConjugation_scaleFields
    (c := fun k => (1 + PowerSeries.X) ^ k) fun k => by simp

open scoped Polynomial in
omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [Fintype ι] in
/-- **The infinitesimal rule**: let `Ω_t` be operators from the boundary operator of the one
propagator to that of the other with `dΩ/dt = [τ, Ω]`, for operators `τ` of degree zero that start
in order one of the vertex variable. Then the path ordered exponential of `τ` is a conjugation. -/
theorem isBoundaryConjugation_exponential
    {τ Ω : (List ((G.boundaryData η).variables ι).Point →
        PowerSeries (LaurentPolynomial ℂ)[X]) →ₗ[PowerSeries (LaurentPolynomial ℂ)[X]]
      (List ((G.boundaryData η).variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X])}
    (hτ : ∀ F l, PowerSeries.constantCoeff (τ F l) = 0)
    (hmem : ∀ F ∈ timeFunctionals ι (G.boundaryData η),
      τ F ∈ timeFunctionals ι (G.boundaryData η))
    (hdeg : ∀ m, ∀ F ∈ timeFunctionals ι (G.boundaryData η), HasDegree m F → HasDegree m (τ F))
    (hΩ : ∀ F ∈ timeFunctionals ι (G.boundaryData η),
      timeDeriv ∘ Ω F - Ω (timeDeriv ∘ F) = τ (Ω F) - Ω (τ F))
    (h₀ : ∀ F ∈ timeFunctionals ι (G.boundaryData η),
      evalTime 0 ∘ Ω F = boundaryOperator V (G.boundaryData G.eta) oN (evalTime 0 ∘ F))
    (h₁ : ∀ F ∈ timeFunctionals ι (G.boundaryData η),
      evalTime 1 ∘ Ω F = boundaryOperator V (G.boundaryData η) oN (evalTime 1 ∘ F)) :
    IsBoundaryConjugation G η V oN (pathExponential τ) :=
  isBoundaryConjugation_pathExponential V η oN hτ hmem hdeg hΩ h₀ h₁

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **A constant factor of a conjugation**, such as two, can be moved to the constant of the
equivalence. That conjugations start with the identity is a normalisation. -/
theorem areGaugeEquivalent_of_smul
    {u : (List ((G.boundaryData η).variables ι).Point → StateRing) →
      List ((G.boundaryData η).variables ι).Point → StateRing}
    (hu : IsBoundaryConjugation G η V oN u) (a z : StateRingˣ)
    {Ψ Ψ' ξ : List (G.variables ι).Point → StateRing}
    (hξ : ξ ∈ formalFunctionals (G.variables ι) StateRing) (hw : IsWordSymmetric G ξ)
    (hd : HasDegree (-1) ξ)
    (h : (z : StateRing) • Ψ' - extendToResidual G η (fun F => (a : StateRing) • u F) Ψ =
      masterOperator V { G with eta := η } oN ξ) : AreGaugeEquivalent G η V oN Ψ Ψ' := by
  refine ⟨u, (a⁻¹ * z : StateRingˣ), ((a⁻¹ : StateRingˣ) : StateRing) • ξ, hu, Units.isUnit _,
    Submodule.smul_mem _ _ hξ, isWordSymmetric_smul _ hw,
    fun l hl => (congrArg (_ * ·) (hd l hl)).trans (mul_zero _), ?_⟩
  have e : extendToResidual G η (fun F => (a : StateRing) • u F) Ψ =
      (a : StateRing) • extendToResidual G η u Ψ := by
    funext l
    simp only [extendToResidual, Pi.smul_apply, smul_eq_mul]
    exact mul_left_comm _ _ _
  rw [QuantisationTheory.BVBFV.StateScaling.masterOperator_smul, ← h, e, smul_sub, smul_smul,
    smul_smul, Units.inv_mul, one_smul, Units.val_mul]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **A conjugation keeps the master equation**: `u ⊗ 1` takes solutions of `(ħ² Δ + Ω) Ψ = 0` to
solutions for the other propagator. -/
theorem masterOperator_extendToResidual_eq_zero (hn : n ≠ 0) (hA : IsClopen G.aPart)
    {u : (List ((G.boundaryData η).variables ι).Point → StateRing) →
      List ((G.boundaryData η).variables ι).Point → StateRing}
    (hu : IsBoundaryConjugation G η V oN u) {Ψ : List (G.variables ι).Point → StateRing}
    (hΨ : Ψ ∈ formalFunctionals (G.variables ι) StateRing) (hw : IsWordSymmetric G Ψ) {k : ℤ}
    (hd : HasDegree k Ψ) (h : masterOperator V G oN Ψ = 0) :
    masterOperator V { G with eta := η } oN (extendToResidual G η u Ψ) = 0 :=
  StatementNotions.BVBFV.masterOperator_extendToResidual_eq_zero (η := G.eta) hu hn hA ⟨hΨ, hw⟩ hd h

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **Gauge equivalence is transitive** on the functionals symmetric in the letters. -/
theorem areGaugeEquivalent_trans (hn : n ≠ 0) (hA : IsClopen G.aPart)
    {η' : (p : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ}
    {Ψ Ψ₁ Ψ' : List (G.variables ι).Point → StateRing}
    (hΨ : Ψ ∈ formalFunctionals (G.variables ι) StateRing) (hw : IsWordSymmetric G Ψ)
    (hΨ₁ : Ψ₁ ∈ formalFunctionals (G.variables ι) StateRing) (hw₁ : IsWordSymmetric G Ψ₁)
    (h : AreGaugeEquivalent G η V oN Ψ Ψ₁)
    (h' : AreGaugeEquivalent { G with eta := η } η' V oN Ψ₁ Ψ') :
    AreGaugeEquivalent G η' V oN Ψ Ψ' :=
  StatementNotions.BVBFV.areGaugeEquivalent_trans hn hA ⟨hΨ, hw⟩ ⟨hΨ₁, hw₁⟩ h h'

end Operators

section Counting

open CollapseSanity BoundaryOperatorSanity

/-- The value of the one letter composite `B`-field on a point, a linear functional. -/
def dotEvaluation : List ((rayData ∅).variables Unit).Point → StateRing
  | [⟨Sum.inr (false, ⟨[_], _⟩, 0), α⟩] => algebraMap ℝ StateRing (α.1 0 ![])
  | _ => 0

/-- Linear functionals are formal. -/
theorem dotEvaluation_mem :
    dotEvaluation ∈ formalFunctionals ((rayData ∅).variables Unit) StateRing := by
  refine ⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x y => ?_⟩
  · rcases pre with _ | ⟨a, _ | ⟨b, pre⟩⟩ <;> rcases post with _ | ⟨d, post⟩
    · obtain (r | ⟨(_ | _), ⟨(_ | ⟨j, (_ | ⟨k, J⟩)⟩), hJ⟩, (_ | q)⟩) := i <;>
        simp [dotEvaluation]
      exact map_add (algebraMap ℝ StateRing) _ _
    all_goals simp [dotEvaluation]
  · rcases pre with _ | ⟨a, _ | ⟨b, pre⟩⟩ <;> rcases post with _ | ⟨d, post⟩
    · obtain (r | ⟨(_ | _), ⟨(_ | ⟨j, (_ | ⟨k, J⟩)⟩), hJ⟩, (_ | q)⟩) := i <;>
        simp [dotEvaluation, Algebra.smul_def]
      exact map_mul (algebraMap ℝ StateRing) _ _
    all_goals simp [dotEvaluation]
  · rcases pre with _ | ⟨a, _ | ⟨b, pre⟩⟩ <;> simp [dotEvaluation]

/-- A linear functional on one-letter words is symmetric in the letters. -/
theorem dotEvaluation_wordSymmetric : IsWordSymmetric (rayData ∅) dotEvaluation := by
  intro pre post inA u v a b q α
  rcases pre with _ | ⟨x, _ | ⟨y, pre⟩⟩ <;> rcases post with _ | ⟨z, post⟩ <;>
    rcases u with _ | ⟨c, _ | ⟨d, u⟩⟩ <;> cases inA <;> cases q <;> simp [dotEvaluation]

/-- The first coefficient of a collapse term depends only on that of the function. -/
theorem coeff_zero_collapseTerm_congr (c : ℝ) (k : ℕ)
    {F F' : List ((rayData ∅).variables Unit).Point → StateRing}
    (h : ∀ l, PowerSeries.coeff 0 (F l) = PowerSeries.coeff 0 (F' l))
    (l : List ((rayData ∅).variables Unit).Point) :
    PowerSeries.coeff 0 (collapseTerm (sourceInteraction c) (rayData ∅)
        (Manifold.Orientation.euclidean 0) k F l) =
      PowerSeries.coeff 0 (collapseTerm (sourceInteraction c) (rayData ∅)
        (Manifold.Orientation.euclidean 0) k F' l) := by
  classical
  simp only [collapseTerm, map_sum, coeff_zero_constantCoefficient_mul]
  refine Finset.sum_congr rfl fun inA _ => Finset.sum_congr rfl fun A _ =>
    Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun P _ => congrArg _ ?_
  simp only [collapsedValue]
  rw [finsum_eq_single _ (0 : Dot) fun y hy => absurd (Subsingleton.elim y 0) hy,
    finsum_eq_single _ (0 : Dot) fun y hy => absurd (Subsingleton.elim y 0) hy]
  split_ifs <;> simp [coeff_zero_constantCoefficient_mul, h]

/-- Adding the vertex variable times the number of arguments keeps linearity, degrees and the
first order, and does not commute with `Ω` of a source. -/
def countingOperator (F : List ((rayData ∅).variables Unit).Point → StateRing) :
    List ((rayData ∅).variables Unit).Point → StateRing :=
  fun l => F l + PowerSeries.X * (l.length : StateRing) * F l

/-- The counting operator has every property of a conjugation but the commutation. -/
theorem countingOperator_spec {F : List ((rayData ∅).variables Unit).Point → StateRing}
    (hF : F ∈ formalFunctionals ((rayData ∅).variables Unit) StateRing) :
    countingOperator F ∈ formalFunctionals ((rayData ∅).variables Unit) StateRing ∧
      (∀ F', countingOperator (F + F') = countingOperator F + countingOperator F') ∧
      (∀ a : StateRing, countingOperator (a • F) = a • countingOperator F) ∧
      (∀ m, HasDegree m F → HasDegree m (countingOperator F)) ∧
      ∀ l, PowerSeries.coeff 0 (countingOperator F l) = PowerSeries.coeff 0 (F l) := by
  refine ⟨⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x y => ?_⟩,
    fun F' => ?_, fun a => ?_, fun m h l hl => ?_, fun l => ?_⟩
  · simp only [countingOperator, hF.1, List.length_append, List.length_cons]; ring
  · simp only [countingOperator, hF.2.1, List.length_append, List.length_cons, Algebra.smul_def]
    ring
  · simp only [countingOperator, hF.2.2 pre post x y, List.length_append, List.length_cons]; ring
  · funext l; simp only [countingOperator, Pi.add_apply]; ring
  · funext l; simp only [countingOperator, Pi.smul_apply, smul_eq_mul]; ring
  · simp [countingOperator, h l hl]
  · simp [countingOperator, PowerSeries.coeff_zero_eq_constantCoeff]

/-- The counting operator does not commute with `Ω` of the source `A`. -/
theorem countingOperator_not_commute :
    countingOperator (boundaryOperator (sourceInteraction 1) (rayData ∅)
        (Manifold.Orientation.euclidean 0) dotEvaluation) ≠
      boundaryOperator (sourceInteraction 1) (rayData ∅)
        (Manifold.Orientation.euclidean 0) (countingOperator dotEvaluation) := by
  intro h
  have h2 := congrArg (fun F => PowerSeries.coeff 2 (F [])) h
  simp only [countingOperator, List.length_nil, Nat.cast_zero, mul_zero, zero_mul, add_zero] at h2
  simp only [boundaryOperator, boundaryDeRhamOperator, boundaryDeRhamAux, Pi.add_apply, mul_zero,
    zero_add, perturbativeBoundaryOperator, PowerSeries.coeff_mk, Finset.sum_range_succ,
    Finset.sum_range_zero] at h2
  rw [coeff_zero_collapseTerm_congr 1 1
    (fun l => ((countingOperator_spec dotEvaluation_mem).2.2.2.2 l).symm), collapseTerm_source,
    collapseTerm_source, constantCoefficient, show 2 - (0 + 1) = 1 from rfl,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at h2
  have hv : dotEvaluation [dotPointB 1] = 1 := by
    show algebraMap ℝ StateRing (1 : ℝ) = 1
    exact map_one _
  have h3 := add_right_cancel h2
  simp only [countingOperator, hv, List.length_singleton, Nat.cast_one, mul_one, map_add,
    PowerSeries.coeff_one, PowerSeries.coeff_one_X] at h3
  have h4 : hbarMonomial (-Complex.I) 1 = 0 :=
    (by simpa using h3 : 0 = hbarMonomial (-Complex.I) 1).symm
  rw [hbarMonomial] at h4
  exact ((Ne.isUnit (neg_ne_zero.2 Complex.I_ne_zero)).map LaurentPolynomial.C).mul
    (LaurentPolynomial.isUnit_T 1) |>.ne_zero h4

/-- The counting operator is no conjugation. -/
theorem not_isBoundaryConjugation_counting :
    ¬ IsBoundaryConjugation (rayData ∅) (rayData ∅).eta (sourceInteraction 1)
      (Manifold.Orientation.euclidean 0) countingOperator :=
  fun h => countingOperator_not_commute
    (h dotEvaluation dotEvaluation_mem dotEvaluation_wordSymmetric).2.2.2.2.2.2

/-- The `B`-field on a point has degree `-1`. -/
theorem dotEvaluation_hasDegree : HasDegree (-1) dotEvaluation := fun l hl => by
  rcases l with _ | ⟨⟨i, α⟩, _ | ⟨y, l⟩⟩
  · rfl
  · obtain (r | ⟨(_ | _), ⟨(_ | ⟨j, (_ | ⟨k, J⟩)⟩), hJ⟩, (_ | q)⟩) := i
    all_goals first | rfl | exact absurd (add_zero _) hl
  · simp [dotEvaluation]

/-- **Conjugations keep degrees**: to add the vertex variable times the value with one more boundary
field does not. -/
theorem not_isBoundaryConjugation_insertion (V : Interaction 0 Ray Unit) :
    ¬ IsBoundaryConjugation (rayData ∅) (rayData ∅).eta V (Manifold.Orientation.euclidean 0)
      fun F l => F l + PowerSeries.X * F (dotPointB 1 :: l) := fun h => by
  have h1 : (0 : StateRing) + PowerSeries.X * algebraMap ℝ StateRing 1 = 0 :=
    (h dotEvaluation dotEvaluation_mem dotEvaluation_wordSymmetric).2.2.2.2.1 (-1)
      dotEvaluation_hasDegree [] (by simp [GradedSpace.listDegree])
  simp [PowerSeries.X_ne_zero] at h1

open scoped Classical in
/-- **Conjugations are additive**: to change the scale of the functionals with a constant term alone
is compatible with constant series, but no conjugation. -/
theorem not_isBoundaryConjugation_selective (V : Interaction 0 Ray Unit) :
    ¬ IsBoundaryConjugation (rayData ∅) (rayData ∅).eta V (Manifold.Orientation.euclidean 0)
      fun F => if F [] = 0 then F else (1 + PowerSeries.X : StateRing) • F := by
  intro h
  have h1 := (h one one_mem (isWordSymmetric_one _)).2.2.1 dotEvaluation dotEvaluation_mem
    dotEvaluation_wordSymmetric
  have e0 : (one + dotEvaluation : List ((rayData ∅).variables Unit).Point → StateRing) [] ≠ 0 := by
    simp [one, dotEvaluation]
  have e1 : (one : List ((rayData ∅).variables Unit).Point → StateRing) [] ≠ 0 := by simp [one]
  have h2 : (1 + PowerSeries.X : StateRing) • (one + dotEvaluation) =
      (1 + PowerSeries.X : StateRing) • one + dotEvaluation :=
    (if_neg e0).symm.trans (h1.trans (congrArg₂ (· + ·) (if_neg e1) (if_pos rfl)))
  have hv : dotEvaluation [dotPointB 1] = 1 := map_one (algebraMap ℝ StateRing)
  have h3 := congrFun h2 [dotPointB 1]
  simp [hv, one, PowerSeries.X_ne_zero] at h3

open scoped Classical in
/-- **Conjugations keep formal functionals**: to change the scale of the value at one boundary field
alone destroys linearity in this field. -/
theorem not_isBoundaryConjugation_spot (V : Interaction 0 Ray Unit) :
    ¬ IsBoundaryConjugation (rayData ∅) (rayData ∅).eta V (Manifold.Orientation.euclidean 0)
      fun F l => if l = [dotPointB 1] then (1 + PowerSeries.X) * F l else F l := by
  intro h
  have hv : dotEvaluation [dotPointB 1] = 1 := map_one (algebraMap ℝ StateRing)
  have e2 := dotEvaluation_mem.2.1 [] [] (dotPointB 1).1 2 (dotPointB 1).2
  have h1 := (h dotEvaluation dotEvaluation_mem dotEvaluation_wordSymmetric).1.2.1 [] []
    (dotPointB 1).1 2 (dotPointB 1).2
  have hne : ([] ++ ⟨(dotPointB 1).1, (2 : ℝ) • (dotPointB 1).2⟩ :: [] :
      List ((rayData ∅).variables Unit).Point) ≠ [dotPointB 1] := fun e => by
    have h3 : (2 : ℝ) • (1 : StateRing) = (1 : ℝ) • 1 :=
      ((congrArg _ hv).symm.trans e2.symm).trans
        ((congrArg _ e).trans (hv.trans (one_smul ℝ _).symm))
    exact absurd (smul_left_injective ℝ one_ne_zero h3) (by norm_num)
  have h2 : (2 : ℝ) • dotEvaluation [dotPointB 1] =
      (2 : ℝ) • ((1 + PowerSeries.X) * dotEvaluation [dotPointB 1]) :=
    e2.symm.trans ((if_neg hne).symm.trans (h1.trans (congrArg _ (if_pos rfl))))
  have h3 := smul_right_injective _ (two_ne_zero' ℝ) h2
  simp [hv, PowerSeries.X_ne_zero] at h3

/-- **There are conjugations that are no multiples of the identity**: here the change of scale. -/
theorem exists_isBoundaryConjugation_ne_smul (V : Interaction 0 Ray Unit) [IsEmpty V.Monomial] :
    ∃ u, IsBoundaryConjugation (rayData ∅) (rayData ∅).eta V (Manifold.Orientation.euclidean 0) u ∧
      ∀ a : StateRing, u ≠ fun F => a • F := by
  refine ⟨_, isBoundaryConjugation_scale (rayData ∅) (rayData ∅).eta V _, fun a h => ?_⟩
  have h0 : (1 + PowerSeries.X : StateRing) ^ 0 * 1 = a * 1 := congrFun (congrFun h one) []
  have h1 : (1 + PowerSeries.X : StateRing) ^ 1 * algebraMap ℝ StateRing 1 =
      a * algebraMap ℝ StateRing 1 := congrFun (congrFun h dotEvaluation) [dotPointB 1]
  rw [map_one, pow_one, mul_one, ← h0, pow_zero, mul_one, add_eq_left] at h1
  exact PowerSeries.X_ne_zero h1

end Counting

section Transition

variable {n : ℕ} {P : PolarisedManifold n} {gf : GaugeFixing P} {ι : Type}

/-- The value at a multiple of a residual argument. -/
theorem apply_smul_id {m : ℕ} {M N : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) N] [IsManifold (𝓡 m) ∞ N] {G : GaugeData m M N}
    {F : List (G.variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals (G.variables ι) StateRing) (r : Bool × ι × G.Res) (a v : ℝ) :
    F [⟨Sum.inl r, (a • LinearMap.id (R := ℝ) (M := ℝ)) v⟩] = a • F [⟨Sum.inl r, v⟩] :=
  hF.2.1 [] [] (Sum.inl r) a v

/-- The transition to the same bases fixes every coordinate and every composite field. -/
theorem comap_transition_self (c : ResidualBases gf)
    {F : List (c.gaugeData.variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals (c.gaugeData.variables ι) StateRing)
    (x : (c.gaugeData.variables ι).Point) :
    comap (ResidualBases.transition ι c c) F [x] = F [x] := by
  classical
  obtain ⟨(⟨(_ | _), i, ⟨p, j⟩⟩ | a), v⟩ := x
  case' inr => exact add_zero (M := StateRing) (F [⟨Sum.inr a, v⟩])
  all_goals
    simp only [comap, GradedMap.choices, GradedMap.apply, ResidualBases.transition,
      List.map_cons, List.map_nil, Function.comp_def, ← List.map_eq_flatMap, List.map_ofFn,
      List.sum_ofFn]
  · refine (Finset.sum_eq_single j (fun j' _ hj => ?_) (by simp)).trans ?_
    · refine (apply_smul_id hF _ _ v).trans ?_
      simp [Ne.symm hj]
    · refine (apply_smul_id hF _ _ v).trans ?_
      simp
  · refine (Finset.sum_eq_single j (fun j' _ hj => ?_) (by simp)).trans ?_
    · refine (apply_smul_id hF _ _ v).trans ?_
      simp [Ne.symm hj]
    · refine (apply_smul_id hF _ _ v).trans ?_
      simp

/-- The bases scaled by `t` and `t⁻¹` are dual again. -/
def scaledBases (c : ResidualBases gf) (t : ℝˣ) : ResidualBases gf where
  rank := c.rank
  basisA p := (c.basisA p).unitsSMul fun _ => t
  basisB p := (c.basisB p).unitsSMul fun _ => t⁻¹
  duality p i j := by
    obtain ⟨Φ, hΦ⟩ := P.exists_cohomologyPairing p (n + 1 - p)
    have e : ∀ (x : P.cohomologyA p) (y : P.cohomologyB (n + 1 - p)),
        P.wedgeIntegral (gf.repB _ y).1.1 (gf.repA _ x).1.1 = Φ y x := fun x y => by
      rw [← hΦ, gf.classA_repA, gf.classB_repB]
    simp only [e, Basis.unitsSMul_apply, Units.smul_def]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [← e, c.duality, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

/-- A coordinate of the `A`-field is divided by `t`, its conjugate multiplied. -/
theorem comap_transition_scaled (c : ResidualBases gf) (t : ℝˣ)
    {F : List ((scaledBases c t).gaugeData.variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals ((scaledBases c t).gaugeData.variables ι) StateRing)
    (inA : Bool) (i : ι) (p : Fin (n + 2)) (j : Fin (c.rank p)) :
    comap (ResidualBases.transition ι c (scaledBases c t)) F
        [residualPoint c.gaugeData inA i ⟨p, j⟩] =
      (bif inA then ((t⁻¹ : ℝˣ) : ℝ) else (t : ℝ)) •
        F [residualPoint (scaledBases c t).gaugeData inA i ⟨p, j⟩] := by
  classical
  have hA : ∀ j' : Fin (c.rank p), ((scaledBases c t).basisA p).repr (c.basisA p j) j' =
      if j = j' then ((t⁻¹ : ℝˣ) : ℝ) else 0 := fun j' => by
    refine (Basis.repr_unitsSMul (c.basisA p) (fun _ => t) (c.basisA p j) j').trans ?_
    rw [Basis.repr_self, Finsupp.single_apply]
    split_ifs <;> simp [Units.smul_def]
  have hB : ∀ j' : Fin (c.rank p), ((scaledBases c t).basisB p).repr (c.basisB p j) j' =
      if j = j' then (t : ℝ) else 0 := fun j' => by
    refine (Basis.repr_unitsSMul (c.basisB p) (fun _ => t⁻¹) (c.basisB p j) j').trans ?_
    rw [Basis.repr_self, Finsupp.single_apply]
    split_ifs <;> simp [Units.smul_def]
  cases inA
  all_goals
    simp only [comap, residualPoint, GradedMap.choices, GradedMap.apply, ResidualBases.transition,
      List.map_cons, List.map_nil, List.map_map, Function.comp_def, ← List.map_eq_flatMap]
    refine ((congrArg List.sum (List.map_map.trans List.map_ofFn)).trans List.sum_ofFn).trans ?_
    refine (Finset.sum_eq_single (show Fin ((scaledBases c t).rank p) from j)
      (fun j' _ hj => ?_) fun hj => absurd (Finset.mem_univ _) hj).trans ?_
  · refine (apply_smul_id hF _ _ (1 : ℝ)).trans ?_
    rw [show ((scaledBases c t).basisB p).repr (c.basisB p j) j' = 0 from
      (hB j').trans (if_neg fun h => hj h.symm)]
    exact zero_smul ℝ _
  · exact (apply_smul_id hF _ _ (1 : ℝ)).trans (congrArg (· • _) ((hB j).trans (if_pos rfl)))
  · refine (apply_smul_id hF _ _ (1 : ℝ)).trans ?_
    rw [show ((scaledBases c t).basisA p).repr (c.basisA p j) j' = 0 from
      (hA j').trans (if_neg fun h => hj h.symm)]
    exact zero_smul ℝ _
  · exact (apply_smul_id hF _ _ (1 : ℝ)).trans (congrArg (· • _) ((hA j).trans (if_pos rfl)))

/-- **Changes of coordinates compose.** -/
theorem transition_comp {gf' gf'' : GaugeFixing P} (c : ResidualBases gf) (c' : ResidualBases gf')
    (c'' : ResidualBases gf'') {F : List (c''.gaugeData.variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals (c''.gaugeData.variables ι) StateRing) :
    comap (ResidualBases.transition ι c c') (comap (ResidualBases.transition ι c' c'') F) =
      comap (ResidualBases.transition ι c c'') F :=
  comap_transition_transition hF

/-- **Changes of coordinates keep the BV form**: the Laplacian is the same in all of them. -/
theorem transition_residualLaplacian [Fintype ι] {gf' : GaugeFixing P} (c : ResidualBases gf)
    (c' : ResidualBases gf') {F : List (c'.gaugeData.variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals (c'.gaugeData.variables ι) StateRing) :
    residualLaplacian c.gaugeData (comap (ResidualBases.transition ι c c') F) =
      comap (ResidualBases.transition ι c c') (residualLaplacian c'.gaugeData F) :=
  residualLaplacian_comap_transition hF

/-- **A change that is not diagonal**: let the new first basis have `χ_i + t χ_j` in place of
`χ_i`. Then the argument `χ_i` becomes `χ_i - t χ_j`, and of the conjugate ones `χ^j` becomes
`χ^j + t χ^i`. -/
theorem transition_sheared (c : ResidualBases gf) {p : Fin (n + 2)} {i j : Fin (c.rank p)}
    (h : i ≠ j) (t : ℝ) {F : List ((c.sheared h t).gaugeData.variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals ((c.sheared h t).gaugeData.variables ι) StateRing) (k : ι)
    (a : Fin (c.rank p)) :
    comap (ResidualBases.transition ι c (c.sheared h t)) F
        [residualPoint c.gaugeData true k ⟨p, a⟩] =
      F [residualPoint (c.sheared h t).gaugeData true k ⟨p, a⟩] -
        (if a = i then t else 0) • F [residualPoint (c.sheared h t).gaugeData true k ⟨p, j⟩] ∧
    comap (ResidualBases.transition ι c (c.sheared h t)) F
        [residualPoint c.gaugeData false k ⟨p, a⟩] =
      F [residualPoint (c.sheared h t).gaugeData false k ⟨p, a⟩] +
        (if a = j then t else 0) • F [residualPoint (c.sheared h t).gaugeData false k ⟨p, i⟩] :=
  comap_transition_sheared h t hF k a

/-- **On the torus there is a change that is not diagonal.** -/
theorem transition_torus : ∃ (gf : GaugeFixing TorusModel.torus) (c : ResidualBases gf)
    (i j : Fin (c.rank 1)) (h : i ≠ j), ∀ (t : ℝ)
    (F : List ((c.sheared h t).gaugeData.variables Unit).Point → StateRing),
    F ∈ formalFunctionals ((c.sheared h t).gaugeData.variables Unit) StateRing →
    comap (ResidualBases.transition Unit c (c.sheared h t)) F
        [residualPoint c.gaugeData true () ⟨1, i⟩] =
      F [residualPoint (c.sheared h t).gaugeData true () ⟨1, i⟩] -
        t • F [residualPoint (c.sheared h t).gaugeData true () ⟨1, j⟩] := by
  obtain ⟨gf, ⟨c⟩⟩ := FeynmanDataSanity.exists_residualBases TorusModel.torus
  have hr := TorusModel.two_le_rank_one c
  refine ⟨gf, c, ⟨0, by omega⟩, ⟨1, by omega⟩, by simp, fun t F hF => ?_⟩
  simpa using (transition_sheared c (by simp) t hF () ⟨0, by omega⟩).1

end Transition

section Interval

open IntervalModel FeynmanDataSanity

/-- Abelian theory on the interval. -/
def freeTheory : Interaction 0 free.M Unit where
  Monomial := Empty
  arity t := t.elim
  field t := t.elim
  coeffDegree t := t.elim
  coeff t := t.elim
  degree_eq t := t.elim
  isSmooth t := t.elim
  closed t := t.elim

instance : IsEmpty freeTheory.Monomial := inferInstanceAs (IsEmpty Empty)

/-- A residual coordinate of the interval as a functional. -/
def intervalCoord (inA : Bool) : List (intervalBases.gaugeData.variables Unit).Point → StateRing
  | [⟨Sum.inl (a, _, _), t⟩] => if a = inA then algebraMap ℝ StateRing t else 0
  | _ => 0

/-- Residual coordinates are formal functionals. -/
theorem intervalCoord_mem (inA : Bool) :
    intervalCoord inA ∈ formalFunctionals (intervalBases.gaugeData.variables Unit) StateRing := by
  refine ⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x y => ?_⟩
  · rcases pre with _ | ⟨a, _ | ⟨b, pre⟩⟩ <;> rcases post with _ | ⟨d, post⟩
    · obtain (⟨a, i, r⟩ | q) := i
      · show ite _ _ _ = ite _ _ _ + ite _ _ _
        split_ifs
        · exact map_add (algebraMap ℝ StateRing) _ _
        · exact (add_zero _).symm
      · simp [intervalCoord]
    all_goals simp [intervalCoord]
  · rcases pre with _ | ⟨a, _ | ⟨b, pre⟩⟩ <;> rcases post with _ | ⟨d, post⟩
    · obtain (⟨a, i, r⟩ | q) := i
      · show ite _ _ _ = c • ite _ _ _
        split_ifs
        · rw [Algebra.smul_def]; exact map_mul (algebraMap ℝ StateRing) _ _
        · exact (smul_zero _).symm
      · simp [intervalCoord]
    all_goals simp [intervalCoord]
  · rcases pre with _ | ⟨a, _ | ⟨b, pre⟩⟩ <;> simp [intervalCoord]

/-- The functional `z z⁺`, of degree `-1`. -/
def intervalPair : List (intervalBases.gaugeData.variables Unit).Point → StateRing :=
  mul (intervalCoord true) (intervalCoord false)

/-- The residual coordinate `z` or `z⁺` of the interval. -/
def intervalPoint (inA : Bool) : (intervalBases.gaugeData.variables Unit).Point :=
  residualPoint intervalBases.gaugeData inA () ⟨(0 : Fin 2), (0 : Fin 1)⟩

/-- The degree of a product is the sum of the degrees. -/
theorem hasDegree_mul {W : GradedSpace} {R : Type*} [CommRing R] (l : List W.Point) :
    ∀ {a b : ℤ} {f g : List W.Point → R}, HasDegree a f → HasDegree b g →
      W.listDegree l ≠ a + b → mul f g l = 0 := by
  induction l with
  | nil =>
    intro a b f g hf hg hl
    rw [mul_nil]
    by_cases ha : a = 0
    · refine mul_eq_zero_of_right _ (hg _ ?_)
      subst ha
      simpa using hl
    · exact mul_eq_zero_of_left (hf [] fun h => ha
        (by simpa [GradedSpace.listDegree] using h.symm)) _
  | cons x l ih =>
    intro a b f g hf hg hl
    have h1 : HasDegree (a - W.degree x.1) (insertion x f) := fun m hm => hf _ (by
      rw [listDegree_cons]; omega)
    have h2 : HasDegree (b - W.degree x.1) (insertion x g) := fun m hm => hg _ (by
      rw [listDegree_cons]; omega)
    have h3 : HasDegree a (twist (W.degree x.1) f) := fun m hm => by simp [twist, hf m hm]
    rw [listDegree_cons] at hl
    rw [mul_cons, ih h1 hg (by omega), ih h3 h2 (by omega), add_zero]

/-- The coordinates `z` and `z⁺` of the interval have degrees `1` and `-2`. -/
theorem intervalCoord_hasDegree (inA : Bool) :
    HasDegree (if inA then 1 else -2) (intervalCoord inA) := by
  intro l hl
  rcases l with _ | ⟨⟨(⟨a, u, r⟩ | p), v⟩, _ | ⟨y, l⟩⟩
  all_goals try rfl
  · show ite _ _ _ = (0 : StateRing)
    refine if_neg fun ha => hl ?_
    subst ha
    show (if a then 1 - (intervalBases.gaugeData.deg r : ℤ)
      else (intervalBases.gaugeData.deg r : ℤ) - 2) + 0 = _
    rw [interval_coordinates.2 r, add_zero]
    cases a <;> rfl

/-- The pair has degree `-1`. -/
theorem intervalPair_hasDegree : HasDegree (-1) intervalPair := fun l hl =>
  hasDegree_mul l (intervalCoord_hasDegree true) (intervalCoord_hasDegree false) hl

/-- A residual coordinate vanishes on a list with a composite field. -/
theorem intervalCoord_eq_zero (inA : Bool)
    {l : List (intervalBases.gaugeData.variables Unit).Point}
    (h : ∃ x ∈ l, (CompositeIndex.block? x.1).isSome) : intervalCoord inA l = 0 := by
  rcases l with _ | ⟨⟨(r | c), v⟩, _ | ⟨y, l⟩⟩
  · simp at h
  · simp [CompositeIndex.block?] at h
  all_goals simp [intervalCoord]

/-- A piece of a division of a list keeps the entries with composite fields. -/
theorem exists_isSome_of_mem_splits {W : GradedSpace} (p : W.Point → Bool) :
    ∀ l : List W.Point, (∃ x ∈ l, p x) → ∀ s ∈ splits StateRing l,
      (∃ x ∈ s.1, p x) ∨ ∃ x ∈ s.2.1, p x
  | [], h, _, _ => by simp at h
  | x :: l, h, s, hs => by
    obtain ⟨t, ht, hst⟩ := List.mem_flatMap.1 hs
    rcases hp : p x with _ | _
    · obtain ⟨y, hy, hpy⟩ := h
      rcases List.mem_cons.1 hy with rfl | hy
      · simp [hp] at hpy
      rcases exists_isSome_of_mem_splits p l ⟨y, hy, hpy⟩ t ht with ⟨z, hz, hpz⟩ | ⟨z, hz, hpz⟩ <;>
        rcases List.mem_cons.1 hst with rfl | hst <;>
          first
            | (exact Or.inl ⟨z, List.mem_cons_of_mem _ hz, hpz⟩)
            | (exact Or.inr ⟨z, hz, hpz⟩)
            | (obtain rfl := List.mem_singleton.1 hst
               first
                 | exact Or.inl ⟨z, hz, hpz⟩
                 | exact Or.inr ⟨z, List.mem_cons_of_mem _ hz, hpz⟩)
    · rcases List.mem_cons.1 hst with rfl | hst
      · exact Or.inl ⟨x, List.mem_cons_self, hp⟩
      · obtain rfl := List.mem_singleton.1 hst
        exact Or.inr ⟨x, List.mem_cons_self, hp⟩

/-- The pair vanishes where a composite field stands. -/
theorem intervalPair_wordSymmetric : IsWordSymmetric intervalBases.gaugeData intervalPair := by
  have h0 : ∀ l, (∃ x ∈ l, (CompositeIndex.block? x.1).isSome) → intervalPair l = 0 := by
    intro l hl
    refine List.sum_eq_zero fun y hy => ?_
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hy
    rcases exists_isSome_of_mem_splits (fun x => (CompositeIndex.block? x.1).isSome) l hl s hs with
      h | h <;> simp [intervalCoord_eq_zero _ h]
  intro pre post inA u v a b q α
  refine (h0 _ ?_).trans (mul_eq_zero_of_right _ (h0 _ ?_)).symm <;>
    exact ⟨_, List.mem_append_right _ List.mem_cons_self, rfl⟩

/-- On the interval `ħ² Δ (z z⁺)` is a constant other than zero, equivalent to zero. -/
theorem interval_exact :
    AreGaugeEquivalent intervalBases.gaugeData intervalBases.gaugeData.eta freeTheory
      free.boundaryOrientation 0
      (masterOperator freeTheory intervalBases.gaugeData free.boundaryOrientation intervalPair) ∧
    PowerSeries.coeff 0 (masterOperator freeTheory intervalBases.gaugeData
      free.boundaryOrientation intervalPair []) ≠ 0 := by
  constructor
  · have h := areGaugeEquivalent_of_isEmpty intervalBases.gaugeData intervalBases.gaugeData.eta
      freeTheory free.boundaryOrientation (Submodule.zero_mem _)
      (mul_mem (intervalCoord_mem true) (intervalCoord_mem false)) intervalPair_wordSymmetric
      intervalPair_hasDegree
    rwa [zero_add] at h
  · rw [coeff_zero_masterOperator _ _ _ _ (by simp)]
    have hu : ∀ r : intervalBases.gaugeData.Res, r = ⟨(0 : Fin 2), (0 : Fin 1)⟩ := fun r =>
      Fintype.card_le_one_iff.1 interval_coordinates.1.le _ _
    have hΔ : residualLaplacian intervalBases.gaugeData intervalPair [] =
        koszulSign StateRing 1 1 * intervalPair [intervalPoint false, intervalPoint true] := by
      rw [residualLaplacian, Fintype.sum_unique]
      refine (Finset.sum_eq_single_of_mem
        (⟨(0 : Fin 2), (0 : Fin 1)⟩ : intervalBases.gaugeData.Res) (Finset.mem_univ _)
        fun r _ hr => absurd (hu r) hr).trans ?_
      simp [intervalPoint]
    rw [hΔ]
    simp [intervalPair, intervalPoint, residualPoint, mul, splits, intervalCoord, koszulSign,
      GradedSpace.listDegree, hbarMonomial, PowerSeries.coeff_zero_eq_constantCoeff]
    exact (LaurentPolynomial.isUnit_T 2).ne_zero

/-- An odd boundary argument behind an odd residual one moves to the front with a sign. -/
theorem extendToResidual_swap (F : List (intervalBases.gaugeData.variables Unit).Point → StateRing)
    (v : sideForms 0 free.N ((∅ : Set free.N)ᶜ) 0) :
    extendToResidual intervalBases.gaugeData intervalBases.gaugeData.eta id F
        [intervalPoint true, ⟨Sum.inr (false, ⟨[()], List.cons_ne_nil _ _⟩, 0), v⟩] =
      -F [⟨Sum.inr (false, ⟨[()], List.cons_ne_nil _ _⟩, 0), v⟩, intervalPoint true] := by
  show (((sortingSign [((1 : ℤ) - ((0 : ℕ) : ℤ), (1 : ℕ)),
    (compositeDegree 0 false 1 - ((0 : ℕ) : ℤ), 0)] : ℤˣ) : ℤ) : StateRing) * F [_, _] = _
  simp [sortingSign, sortingParity, compositeDegree]
  rfl

/-- On the interval zero is not equivalent to the coordinate `z⁺`, of degree `-2`. -/
theorem interval_not_equivalent :
    ¬ AreGaugeEquivalent intervalBases.gaugeData intervalBases.gaugeData.eta freeTheory
      free.boundaryOrientation 0 (intervalCoord false) := by
  intro h
  have h0 := coeff_zero_of_areGaugeEquivalent_zero _ _ _ _ h (l := [intervalPoint false])
    (by simp [intervalPoint, residualPoint, CompositeIndex.block?]) (by
      show ((0 : ℕ) : ℤ) - 2 + 0 ≠ 0
      decide)
  simp [intervalCoord, intervalPoint, residualPoint] at h0

end Interval

end BVBFV.GaugeEquivalenceSanity

end

/-! ### The part of order zero -/

namespace Supplements.FieldTheory.BVBFV.GaugeEquivalence

open _root_.BVBFV _root_.BVBFV.GaugeEquivalenceSanity _root_.BVBFV.CollapseSanity
  _root_.BVBFV.BoundaryOperatorSanity
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

section OrderZero

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {ι : Type}
  {G : GaugeData n M N}
  {η : (p : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ}
  {V : Interaction n M ι} {oN : Manifold.Orientation (𝓡 n) N}

/-- `u ⊗ 1` is the identity at order zero. -/
theorem coeff_zero_extendToResidual_eq
    {u : (List ((G.boundaryData η).variables ι).Point → StateRing) →
      List ((G.boundaryData η).variables ι).Point → StateRing}
    (hu : IsBoundaryConjugation G η V oN u) {F : List (G.variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals (G.variables ι) StateRing) (hW : IsWordSymmetric G F)
    (l : List (G.variables ι).Point) :
    PowerSeries.coeff 0 (extendToResidual G η u F l) = PowerSeries.coeff 0 (F l) := by
  rw [← congrFun (extendToResidual_id G η hF) l]
  simp only [extendToResidual, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul]
  refine congrArg _ ?_
  simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using
    (hu _ (restriction_mem G η hF _) (restriction_wordSymmetric G η hW _)).2.2.2.2.2.1 _

/-- **At order zero a state changes by an exact term alone**, up to a constant factor. This part is
the state of abelian `BF` theory, where every change of the gauge fixing has `τ = 0` (p. 42 of the
source). -/
theorem exists_coeff_zero_eq_of_areGaugeEquivalent [Fintype ι]
    {Ψ Ψ' : List (G.variables ι).Point → StateRing}
    (hΨ : Ψ ∈ formalFunctionals (G.variables ι) StateRing) (hW : IsWordSymmetric G Ψ)
    (h : AreGaugeEquivalent G η V oN Ψ Ψ') :
    ∃ z : StateRing, IsUnit z ∧ ∃ ξ ∈ formalFunctionals (G.variables ι) StateRing,
      HasDegree (-1) ξ ∧ ∀ l, PowerSeries.coeff 0 (z * Ψ' l) = PowerSeries.coeff 0 (Ψ l) +
        PowerSeries.coeff 0 (constantCoefficient 1 2 * residualLaplacian G ξ l +
          boundaryDeRhamOperator G ξ l) := by
  obtain ⟨u, z, ξ, hu, hz, hξ, -, hdeg, he⟩ := h
  refine ⟨z, hz, ξ, hξ, hdeg, fun l => ?_⟩
  have hd : ∀ (l pre : List (G.variables ι).Point),
      boundaryDeRhamAux { G with eta := η } ξ pre l = boundaryDeRhamAux G ξ pre l := by
    intro l
    induction l with
    | nil => intro pre; rfl
    | cons x l ih =>
      intro pre
      refine (boundaryDeRhamAux.eq_2 ..).trans (Eq.trans ?_ (boundaryDeRhamAux.eq_2 ..).symm)
      refine congrArg₂ (· + ·) ?_ (ih _)
      obtain ⟨(r | c), v⟩ := x <;> rfl
  have h := congrArg (PowerSeries.coeff 0) (congrFun he l)
  simp only [masterOperator, boundaryOperator, boundaryDeRhamOperator, Pi.sub_apply, Pi.add_apply,
    map_sub, hd] at h
  rw [coeff_zero_extendToResidual_eq hu hΨ hW, sub_eq_iff_eq_add', ← add_assoc] at h
  exact h.trans (congrArg (_ + ·) ((map_add (PowerSeries.coeff 0) _ _).trans
    ((congrArg (_ + ·) (coeff_zero_perturbative V { G with eta := η } oN ξ l)).trans (add_zero _))))

end OrderZero

/-- **To multiply each boundary field by two is no change of the gauge fixing**: without interaction
this commutes with the boundary operator, but it is not the identity at order zero. -/
theorem not_isBoundaryConjugation_scaleTwo (V : Interaction 0 Ray Unit) [IsEmpty V.Monomial] :
    (∀ F : List ((rayData ∅).variables Unit).Point → StateRing,
      boundaryOperator V (rayData ∅) (Manifold.Orientation.euclidean 0)
        (fun l => 2 ^ l.length * F l) = fun l => 2 ^ l.length *
          boundaryOperator V (rayData ∅) (Manifold.Orientation.euclidean 0) F l) ∧
    ¬ IsBoundaryConjugation (rayData ∅) (rayData ∅).eta V (Manifold.Orientation.euclidean 0)
      fun F l => 2 ^ l.length * F l := by
  refine ⟨fun F => ?_, fun h => ?_⟩
  · rw [FurtherNotions.BVBFVTests.boundaryOperator_of_isEmpty,
      FurtherNotions.BVBFVTests.boundaryOperator_of_isEmpty]
    funext l
    refine (congrArg (_ * ·) ((FurtherNotions.BVBFVTests.boundaryDeRhamAux_scaleFields (rayData ∅)
      (fun k => 2 ^ k) F l []).trans (congrArg (2 ^ · * _) (Nat.zero_add l.length)))).trans ?_
    exact mul_left_comm _ _ _
  · have h1 : PowerSeries.coeff 0 ((2 : StateRing) ^ 1 * algebraMap ℝ StateRing 1) =
        PowerSeries.coeff 0 (algebraMap ℝ StateRing 1) :=
      (h dotEvaluation dotEvaluation_mem dotEvaluation_wordSymmetric).2.2.2.2.2.1 [dotPointB 1]
    rw [map_one, pow_one, mul_one, ← one_add_one_eq_two, map_add, add_eq_left] at h1
    simp at h1

/-- The functional `1 + 𝔹` of the field on a point. -/
noncomputable def onePlusField : List ((rayData ∅).variables Unit).Point → StateRing :=
  one + dotEvaluation

/-- In dimension one the functionals `1 + 𝔹` and `1 + 2𝔹` are not equivalent, for any interaction
and any propagator. -/
theorem not_areGaugeEquivalent_scaleTwo (V : Interaction 0 Ray Unit)
    (η : (p : Ray × Ray) → TangentSpace ((𝓡∂ (0 + 1)).prod (𝓡∂ (0 + 1))) p [⋀^Fin 0]→L[ℝ] ℝ) :
    ¬ AreGaugeEquivalent (rayData ∅) η V (Manifold.Orientation.euclidean 0)
      onePlusField fun l => 2 ^ l.length * onePlusField l := by
  intro h
  obtain ⟨z, -, ξ, -, hdeg, h⟩ := exists_coeff_zero_eq_of_areGaugeEquivalent
    (Submodule.add_mem _ one_mem dotEvaluation_mem) (fun pre post inA u v a b q α => by
      exact (congrArg₂ (· + ·) (isWordSymmetric_one (rayData ∅) pre post inA u v a b q α)
        (dotEvaluation_wordSymmetric pre post inA u v a b q α)).trans (mul_add _ _ _).symm) h
  have hd : boundaryDeRhamOperator (rayData ∅) ξ [dotPointB 1] = 0 := by
    refine mul_eq_zero_of_right _ ((add_zero _).trans (mul_eq_zero_of_right _ ?_))
    exact (add_zero _).trans (hdeg _ (by decide))
  have key : ∀ l, boundaryDeRhamOperator (rayData ∅) ξ l = 0 →
      PowerSeries.coeff 0 (z * (2 ^ l.length * onePlusField l)) =
        PowerSeries.coeff 0 (onePlusField l) := fun l hl => by
    refine (h l).trans ((congrArg (_ + ·) ?_).trans (add_zero _))
    rw [hl, add_zero, show residualLaplacian (rayData ∅) ξ l = 0 from
      Finset.sum_eq_zero fun _ _ => Finset.sum_of_isEmpty _]
    exact (congrArg _ (mul_zero _)).trans (map_zero _)
  have h0 := key [] (mul_zero _)
  have h1 := key [dotPointB 1] hd
  rw [show onePlusField [] = 1 from add_zero (1 : StateRing), List.length_nil, pow_zero, mul_one,
    mul_one] at h0
  rw [show onePlusField [dotPointB 1] = 1 from
      (zero_add (algebraMap ℝ StateRing 1)).trans (map_one _), List.length_singleton, pow_one,
    mul_one, mul_two, map_add, h0, add_eq_left] at h1
  simp at h1

end Supplements.FieldTheory.BVBFV.GaugeEquivalence
