/-
Examples of functionals and of boundary operators of BF-like theories.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Closure
import Canon.Lemmas.FieldTheory.BVBFV.Equivalence.Degree
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.Existence
import Canon.Lemmas.QuantisationTheory.BVBFV.LinearFunctional
import Canon.Lemmas.FieldTheoryResults.BVBFV.NoVertices
import Canon.FieldTheoryResults.BVBFV.BoundaryOperator

/-!
# Examples of functionals and of boundary operators

Without interaction the boundary operator of a BF-like theory is a multiple of the derivation by the
de Rham differential.  It takes the functional `φ(𝔸)` to `(-1) ^ (d - 1) iħ φ(d𝔸)`.  On a closed
manifold it is zero for every interaction.  The BV Laplacian takes the product of a residual
coordinate with its conjugate to a constant.

## Main definitions

* `FieldTheoryResults.BVBFV.fieldValue`: the functional `φ(𝔸)`.
* `FieldTheoryResults.BVBFV.coordinate`: a residual coordinate.

## Main results

* `FieldTheoryResults.BVBFV.coordinateLaplacian_pair`
* `FieldTheoryResults.BVBFV.ResidualSpace.boundaryOperator_free`
* `FieldTheoryResults.BVBFV.ResidualSpace.boundaryOperator_fieldValue`
* `FieldTheoryResults.BVBFV.ResidualSpace.boundaryOperator_of_isEmpty`
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι ρ : Type} {deg : ρ → ℕ}

instance : IsEmpty (freeTheory P ι).Monomial :=
  inferInstanceAs (IsEmpty Empty)

variable (P) in
/-- Every polarised manifold has a space of residual fields. -/
theorem nonempty_residualSpace : Nonempty (ResidualSpace P) := by
  obtain ⟨gf⟩ := nonempty_gaugeFixing (P := P)
  obtain ⟨-, -, -, ⟨r, eA, eB, hd, -⟩, -⟩ := gf.isPropagator
  exact ⟨ResidualSpace.ofBases { rank := r, basisA := eA, basisB := eB, duality := hd }⟩

/-- A monomial in `ħ` with a coefficient other than zero is not zero. -/
theorem hbarPower_ne_zero {c : ℂ} (hc : c ≠ 0) (e : ℤ) : hbarPower c e ≠ 0 := fun h => by
  have h1 := congrArg PowerSeries.constantCoeff h
  rw [hbarPower, PowerSeries.constantCoeff_C, map_zero, hbarMonomial] at h1
  exact (((Ne.isUnit hc).map LaurentPolynomial.C).mul (LaurentPolynomial.isUnit_T e)).ne_zero h1

/-- The functional `φ(𝔸)` for a linear functional `φ` of the forms of degree `q` on the `A`-part. -/
def fieldValue (q : ℕ) (φ : sideForms n P.N P.aPart q →ₗ[ℝ] ℝ) :
    List (compositeSpace n P.N Unit Empty P.aPart Empty.elim).Point → StateRing
  | [⟨Sum.inr (true, ⟨[_], _⟩, q'), α⟩] =>
      if h : q' = q then algebraMap ℝ StateRing (φ (h ▸ (show sideForms n P.N P.aPart q' from α)))
      else 0
  | _ => 0

/-- A field `𝔸` of one component, a form of degree `q`. -/
def fieldPoint {q : ℕ} (α : sideForms n P.N P.aPart q) :
    (compositeSpace n P.N Unit Empty P.aPart Empty.elim).Point :=
  ⟨Sum.inr (true, ⟨[()], List.cons_ne_nil _ _⟩, q), α⟩

variable {q : ℕ} (φ : sideForms n P.N P.aPart q →ₗ[ℝ] ℝ)

/-- The value on a field. -/
theorem fieldValue_fieldPoint (α : sideForms n P.N P.aPart q) :
    fieldValue q φ [fieldPoint α] = algebraMap ℝ StateRing (φ α) :=
  dif_pos rfl

/-- Only lists of one field have a value. -/
theorem fieldValue_of_length {l : List (compositeSpace n P.N Unit Empty P.aPart Empty.elim).Point}
    (h : l.length ≠ 1) : fieldValue q φ l = 0 := by
  rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩
  · rfl
  · exact absurd rfl h
  · simp [fieldValue]

/-- Only lists of fields with one letter have a value. -/
theorem fieldValue_of_word (pre post) (inA : Bool) (I : {I : List Unit // I ≠ []})
    (hI : 1 < I.1.length) (q' : ℕ) (α : sideForms n P.N (bif inA then P.aPart else P.aPartᶜ) q') :
    fieldValue q φ (pre ++ ⟨Sum.inr (inA, I, q'), α⟩ :: post) = 0 := by
  by_cases h : pre = [] ∧ post = []
  · obtain ⟨rfl, rfl⟩ := h
    obtain ⟨(_ | ⟨j, (_ | ⟨k, J⟩)⟩), hJ⟩ := I
    · exact absurd rfl hJ
    · simp at hI
    · cases inA <;> simp [fieldValue]
  · refine fieldValue_of_length φ fun h1 => h ?_
    rw [List.length_append, List.length_cons] at h1
    exact ⟨List.length_eq_zero_iff.1 (by omega), List.length_eq_zero_iff.1 (by omega)⟩

/-- It is a formal function. -/
theorem fieldValue_mem :
    fieldValue q φ ∈ formalFunctions (compositeSpace n P.N Unit Empty P.aPart Empty.elim)
      StateRing := by
  have h0 : ∀ pre post x, ¬ (pre = [] ∧ post = []) → fieldValue q φ (pre ++ x :: post) = 0 := by
    intro pre post x hp
    refine fieldValue_of_length φ fun h1 => hp ?_
    rw [List.length_append, List.length_cons] at h1
    exact ⟨List.length_eq_zero_iff.1 (by omega), List.length_eq_zero_iff.1 (by omega)⟩
  refine ⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x y => ?_⟩
  · by_cases hp : pre = [] ∧ post = []
    · obtain ⟨rfl, rfl⟩ := hp
      obtain (r | ⟨(_ | _), ⟨(_ | ⟨j, (_ | ⟨k, J⟩)⟩), hJ⟩, q'⟩) := i <;> simp [fieldValue]
      by_cases h : q' = q
      · subst h
        rw [dif_pos rfl, dif_pos rfl, dif_pos rfl]
        exact (congrArg _ (map_add φ _ _)).trans (map_add (algebraMap ℝ StateRing) _ _)
      · rw [dif_neg h, dif_neg h, dif_neg h, add_zero]
    · rw [h0 _ _ _ hp, h0 _ _ _ hp, h0 _ _ _ hp, add_zero]
  · by_cases hp : pre = [] ∧ post = []
    · obtain ⟨rfl, rfl⟩ := hp
      obtain (r | ⟨(_ | _), ⟨(_ | ⟨j, (_ | ⟨k, J⟩)⟩), hJ⟩, q'⟩) := i <;> simp [fieldValue]
      by_cases h : q' = q
      · subst h
        rw [dif_pos rfl, dif_pos rfl]
        exact (congrArg _ (map_smul φ _ _)).trans ((map_mul (algebraMap ℝ StateRing) _ _).trans
          (Algebra.smul_def _ _).symm)
      · rw [dif_neg h, dif_neg h]
    · rw [h0 _ _ _ hp, h0 _ _ _ hp, smul_zero]
  · rw [fieldValue_of_length φ (by simp; omega), fieldValue_of_length φ (by simp; omega), mul_zero]

/-- The derivation by the de Rham differential on one field. -/
theorem derivation_fieldValue (φ : sideForms n P.N P.aPart 1 →ₗ[ℝ] ℝ)
    (α : sideForms n P.N P.aPart 0) :
    (deRhamField P Unit Empty Empty.elim).derivation (fieldValue 1 φ) [fieldPoint α] =
      -algebraMap ℝ StateRing (φ (LinearFunctional.derivative α)) := by
  classical
  have hz : ∀ i, fieldValue 1 φ [⟨i, 0⟩] = 0 := fun i => by
    simpa using (fieldValue_mem φ).2.1 [] [] i 0 0
  refine (congrArg (_ + ·) (mul_zero _)).trans ((add_zero _).trans ?_)
  refine (DFinsupp.sum_single_index (hz _)).trans ?_
  have h : signedDeriv (s := P.aPart) P.isClopen_aPart.1 (compositeDegree n true 1 - ((0 : ℕ) : ℤ))
      0 α = -LinearFunctional.derivative α := by
    rw [show compositeDegree n true 1 - ((0 : ℕ) : ℤ) = 1 by simp [compositeDegree]]
    exact (neg_one_smul ℤ (LinearFunctional.derivative α))
  exact (congrArg (algebraMap ℝ StateRing ∘ φ) h).trans (by simp)

/-- The coordinate `z` or `z⁺` of a residual field as a functional. -/
def coordinate (inA : Bool) (deg : Unit → ℕ) :
    List (compositeSpace n P.N Unit Unit P.aPart deg).Point → StateRing
  | [⟨Sum.inl (b, _, _), c⟩] => if b = inA then algebraMap ℝ StateRing c else 0
  | _ => 0

/-- Only lists of one variable have a value. -/
theorem coordinate_of_length (inA : Bool) (deg : Unit → ℕ)
    (l : List (compositeSpace n P.N Unit Unit P.aPart deg).Point) (h : l.length ≠ 1) :
    coordinate inA deg l = 0 := by
  rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩
  · rfl
  · exact absurd rfl h
  · simp [coordinate]

/-- It is a formal function. -/
theorem coordinate_mem (inA : Bool) (deg : Unit → ℕ) :
    coordinate (P := P) inA deg ∈
      formalFunctions (compositeSpace n P.N Unit Unit P.aPart deg) StateRing := by
  have h0 := coordinate_of_length (P := P) inA deg
  refine ⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x y => ?_⟩
  · rcases pre with _ | ⟨a, pre⟩ <;> rcases post with _ | ⟨b, post⟩
    · obtain (⟨b, -, -⟩ | c) := i
      · by_cases h : b = inA
        · simp only [List.nil_append, coordinate, if_pos h]
          exact map_add (algebraMap ℝ StateRing) _ _
        · simp [coordinate, if_neg h]
      · simp [coordinate]
    all_goals rw [h0 _ (by simp), h0 _ (by simp), h0 _ (by simp), add_zero]
  · rcases pre with _ | ⟨a, pre⟩ <;> rcases post with _ | ⟨b, post⟩
    · obtain (⟨b, -, -⟩ | c) := i
      · by_cases h : b = inA
        · simp only [List.nil_append, coordinate, if_pos h]
          exact (map_mul (algebraMap ℝ StateRing) _ _).trans (Algebra.smul_def _ _).symm
        · simp [coordinate, if_neg h]
      · simp [coordinate]
    all_goals rw [h0 _ (by simp), h0 _ (by simp), smul_zero]
  · rw [h0 _ (by simp; omega), h0 _ (by simp; omega), mul_zero]

/-- Its degree. -/
theorem hasDegree_coordinate (inA : Bool) (deg : Unit → ℕ) :
    HasDegree (if inA then 1 - (deg () : ℤ) else deg () - 2) (coordinate (P := P) inA deg) := by
  intro l hl
  rcases l with _ | ⟨⟨(⟨b, i, r⟩ | c), x⟩, _ | ⟨y, l⟩⟩
  · rfl
  · refine if_neg fun h => hl ?_
    subst h
    simp [GradedSpace.listDegree, compositeSpace]
  · rfl
  · simp [coordinate]
  · simp [coordinate]

/-- The Laplacian of the product of a coordinate with its conjugate is a constant. -/
theorem coordinateLaplacian_pair (deg : Unit → ℕ) :
    coordinateLaplacian (mul (coordinate (P := P) false deg) (coordinate true deg)) =
      koszulSign StateRing 1 (1 + n * (1 - deg ())) •
        (one : List (compositeSpace n P.N Unit Unit P.aPart deg).Point → StateRing) := by
  funext l
  simp only [coordinateLaplacian, Finset.univ_unique, Finset.sum_singleton, Pi.smul_apply,
    smul_eq_mul]
  congr 1
  rcases l with _ | ⟨x, l⟩
  · simp [mul, splits, coordinate, one, GradedSpace.listDegree, koszulSign]
  · exact (mul_eq_zero_of_length (coordinate_of_length _ _) (coordinate_of_length _ _) _
      (by simp)).trans (if_neg (by simp)).symm

namespace ResidualSpace

variable {V : BFLikeTheory n P.M (1 : ι → ℤ)} (W : ResidualSpace P)

/-- Without interaction the boundary operator is the quantised de Rham differential. -/
theorem boundaryOperator_free [IsEmpty V.Monomial]
    (F : List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing)
    (l : List (compositeSpace n P.N ι ρ P.aPart deg).Point) :
    W.boundaryOperator V F l =
      hbarPower ((-1) ^ (n + 1) * Complex.I) 1 * (deRhamField P ι ρ deg).derivation F l := by
  have h0 : ∀ k, W.collapseTerm V k F l = 0 := fun k => by
    have hE : ∀ {inA : Bool} {m : ℕ} (I : Fin m → List ι), IsEmpty (CollapsingGraph V inA k I) :=
      fun I => ⟨fun Γ => isEmptyElim (Γ.monomial 0)⟩
    refine Finset.sum_eq_zero fun inA _ => List.sum_eq_zero fun y hy => ?_
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 hy
    have := hE (inA := inA) fun b : Fin s.1.length => fieldWord (s.1.get b)
    split_ifs
    · exact Fintype.sum_empty _
    · rfl
  have h : W.perturbationOperator V F l = 0 := PowerSeries.ext fun K => by
    simp [ResidualSpace.perturbationOperator, h0]
  exact (congrArg (_ + ·) h).trans (add_zero _)

/-- Without interaction `Ω` takes `φ(𝔸)` to `(-1) ^ (d - 1) iħ φ(d𝔸)`. -/
theorem boundaryOperator_fieldValue {V : BFLikeTheory n P.M (1 : Unit → ℤ)} [IsEmpty V.Monomial]
    (φ : sideForms n P.N P.aPart 1 →ₗ[ℝ] ℝ) (α : sideForms n P.N P.aPart 0) :
    W.boundaryOperator V (fieldValue 1 φ) [fieldPoint α] = hbarPower ((-1) ^ n * Complex.I) 1 *
      algebraMap ℝ StateRing (φ (LinearFunctional.derivative α)) := by
  rw [boundaryOperator_free, derivation_fieldValue, mul_neg, ← neg_mul]
  congr 1
  simp [hbarPower, hbarMonomial, pow_succ]

section Closed

variable [IsEmpty P.N]

/-- Without boundary the composite fields are zero. -/
theorem _root_.FieldTheoryResults.BVBFV.apply_field_of_isEmpty {R : Type} [CommRing R] [Algebra ℝ R]
    {F : List (compositeSpace n P.N ι ρ P.aPart deg).Point → R}
    (hF : F ∈ formalFunctions (compositeSpace n P.N ι ρ P.aPart deg) R)
    (pre post : List (compositeSpace n P.N ι ρ P.aPart deg).Point) (c)
    (α : (compositeSpace n P.N ι ρ P.aPart deg).space (Sum.inr c)) :
    F (pre ++ ⟨Sum.inr c, α⟩ :: post) = 0 := by
  have h := hF.2.1 pre post (Sum.inr c) 0 α
  rw [zero_smul] at h
  exact (congrArg (fun β => F (pre ++ ⟨Sum.inr c, β⟩ :: post))
    (Subtype.ext (funext fun y => isEmptyElim y))).trans h

variable (V) in
/-- Without boundary the boundary operator is zero, for every interaction. -/
theorem boundaryOperator_of_isEmpty
    {F : List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing}
    (hF : F ∈ formalFunctions (compositeSpace n P.N ι ρ P.aPart deg) StateRing) :
    W.boundaryOperator V F = 0 := by
  classical
  have hd : ∀ (l : List (compositeSpace n P.N ι ρ P.aPart deg).Point)
      (G : List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing),
      (deRhamField P ι ρ deg).derivation G l = 0 := by
    intro l
    induction l with
    | nil => exact fun _ => rfl
    | cons x l ih =>
      intro G
      have hx : (deRhamField P ι ρ deg).toFun x.1 x.2 = 0 := by
        obtain ⟨r | c, α⟩ := x
        · rfl
        · refine (congrArg _ (Subtype.ext (funext fun y => isEmptyElim y))).trans (map_zero _)
      rw [GradedLinearMap.derivation, ih, mul_zero, add_zero, GradedLinearMap.sumImage, hx]
      exact DFinsupp.sum_zero_index
  have hI : ∀ {q : ℕ} (α : (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ),
      Manifold.integral (𝓡 n) P.boundaryOrientation α = 0 := fun {q} α => by
    unfold Manifold.integral
    split_ifs
    · exact finsum_of_isEmpty _
    · rfl
  have hv : ∀ (inA : Bool) (J : List ι)
      (σ : StateRing × SideForm n P.N (bif inA then P.aPart else P.aPartᶜ)) (rest),
      valueAtField P.boundaryOrientation inA J σ F rest = 0 := fun inA J σ rest => by
    rw [valueAtField]
    split_ifs with hJ hn
    · rw [finsum_of_isEmpty, mul_zero]
    · rw [hI]
      simp
    · exact mul_eq_zero_of_right _ (apply_field_of_isEmpty hF [] _ _ _)
  have hc : ∀ k l, W.collapseTerm V k F l = 0 := fun k l =>
    Finset.sum_eq_zero fun inA _ => List.sum_eq_zero fun y hy => by
      obtain ⟨s, -, rfl⟩ := List.mem_map.1 hy
      split_ifs
      · exact Finset.sum_eq_zero fun Γ _ => by rw [hv, mul_zero, mul_zero]
      · rfl
  funext l
  have h : W.perturbationOperator V F l = 0 := PowerSeries.ext fun K => by
    simp [ResidualSpace.perturbationOperator, hc]
  refine (congrArg₂ (· + ·) ?_ h).trans (add_zero (0 : StateRing))
  show hbarPower _ _ * _ = 0
  rw [hd, mul_zero]

end Closed

end ResidualSpace

end FieldTheoryResults.BVBFV

end
