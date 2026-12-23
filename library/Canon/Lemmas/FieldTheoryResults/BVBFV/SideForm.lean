/-
Composite fields with given forms: products, units and zero.
-/
import Canon.FieldTheoryResults.BVBFV.SideForm
import Canon.Lemmas.FieldTheoryResults.BVBFV.ResidualStates
import Canon.Lemmas.Manifold.LocalCohomology.ExternalWedge
import Canon.Lemmas.Manifold.DifferentialForm.Constant
import Canon.Lemmas.Manifold.Integral.Segment
import Canon.Lemmas.QuantisationTheory.BVBFV.UnionParts

/-!
# Composite fields with given forms

Lemmas on the divisions of a list of variables, on products of forms with fields and on the values
of functionals at fields.

## Main definitions

* `FieldTheoryResults.BVBFV.fieldVariable`: a composite field with a form, as a variable.
* `FieldTheoryResults.BVBFV.wedgeSide`: the product of two forms.
* `FieldTheoryResults.BVBFV.unitForm`: the function one on a part of the boundary.
* `FieldTheoryResults.BVBFV.oneTerm`: coefficients for one list of words.
-/

open scoped Manifold ContDiff Classical

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV

section Splits

variable {W : GradedSpace.{0}} {R : Type} [CommRing R]

/-- Among the divisions of a list one has an empty first part. -/
theorem sum_splits_nil (g : List W.Point → R) (l : List W.Point) :
    ((splits R l).map fun s => s.2.2 * if s.1 = [] then g s.2.1 else 0).sum = g l := by
  induction l generalizing g with
  | nil => simp [splits]
  | cons x l ih =>
    rw [splits, List.map_flatMap, ← ih fun r => g (x :: r)]
    induction splits R l with
    | nil => simp
    | cons s L _ =>
      simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons]
      congr 1
      by_cases h : s.1 = []
      · simp [h, GradedSpace.listDegree, koszulSign]
      · simp [h]

/-- Among the divisions of a list one has an empty second part. -/
theorem sum_splits_all (g : List W.Point → R) (l : List W.Point) :
    ((splits R l).map fun s => s.2.2 * if s.2.1 = [] then g s.1 else 0).sum = g l := by
  induction l generalizing g with
  | nil => simp [splits]
  | cons x l ih =>
    rw [splits, List.map_flatMap, ← ih fun r => g (x :: r)]
    induction splits R l with
    | nil => simp
    | cons s L _ =>
      simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons]
      congr 1
      by_cases h : s.2.1 = [] <;> simp [h]

/-- Moving one variable of a kind to the front in all possible ways counts the variables of this
kind. -/
theorem sum_splits_singleton [Algebra ℝ R] (p : W.Point → Prop) {f : List W.Point → R}
    (hf : f ∈ formalFunctionals W R) (l : List W.Point) :
    ((splits R l).map fun s => s.2.2 *
      if ∃ x, s.1 = [x] ∧ p x then f (s.1 ++ s.2.1) else 0).sum =
        (l.countP fun x => p x) * f l := by
  induction l generalizing f with
  | nil => simp [splits]
  | cons x l ih =>
    have h1 := sum_splits_nil (fun r => if p x then f (x :: r) else 0) l
    have h2 := ih (insertion_mem hf x)
    have h : (((x :: l).countP fun x => p x : ℕ) : R) * f (x :: l) =
        (if p x then f (x :: l) else 0) + (l.countP fun x => p x) * insertion x f l := by
      by_cases hx : p x <;> simp [hx, insertion, add_mul, add_comm]
    rw [h, ← h1, ← h2, splits, List.map_flatMap]
    induction splits R l with
    | nil => simp
    | cons s L ihL =>
      simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons] at ihL ⊢
      rw [ihL]
      have e1 : (∃ y, x :: s.1 = [y] ∧ p y) ↔ s.1 = [] ∧ p x := by
        constructor
        · rintro ⟨y, hy, hp⟩
          obtain ⟨rfl, h⟩ := List.cons.inj hy
          exact ⟨h, hp⟩
        · rintro ⟨h, hp⟩
          exact ⟨x, by rw [h], hp⟩
      have e2 : koszulSign R (W.degree x.1) (W.listDegree s.1) * s.2.2 *
          (if ∃ y, s.1 = [y] ∧ p y then f (s.1 ++ x :: s.2.1) else 0) =
            s.2.2 * if ∃ y, s.1 = [y] ∧ p y then insertion x f (s.1 ++ s.2.1) else 0 := by
        split_ifs with hy
        · obtain ⟨y, hy, -⟩ := hy
          rw [hy, insertion, show x :: ([y] ++ s.2.1) = [] ++ x :: y :: s.2.1 from rfl,
            hf.2.2 [] s.2.1 x y]
          simp [GradedSpace.listDegree]
          ring
        · simp
      simp only [e1, e2]
      by_cases h1 : s.1 = [] <;> by_cases h2 : p x <;> simp [h1, h2]
      all_goals ring

end Splits

/-- The integral over finitely many points is the sum of those over the single points. -/
theorem finsum_integral_point {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) N] [IsManifold (𝓡 0) ∞ N] [T2Space N] [CompactSpace N]
    (oN : Manifold.Orientation (𝓡 0) N) {k : ℕ}
    (α : (y : N) → TangentSpace (𝓡 0) y [⋀^Fin k]→L[ℝ] ℝ) :
    ∑ᶠ y, Manifold.integral (𝓡 0) oN (fun z => if z = y then α z else 0) =
      Manifold.integral (𝓡 0) oN α := by
  have := ChartedSpace.discreteTopology (EuclideanSpace ℝ (Fin 0)) N
  have : Finite N := finite_of_compact_of_discrete
  have := Fintype.ofFinite N
  rcases k with _ | k
  · rw [finsum_eq_sum_of_fintype]
    simp only [Manifold.integral_eq_sum_of_zero_dim]
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun x _ => ?_)
    rw [Finset.sum_eq_single x (fun y _ hy => ?_) (by simp), if_pos rfl]
    rw [if_neg hy.symm]
    exact mul_zero _
  · have h : ∀ β : (y : N) → TangentSpace (𝓡 0) y [⋀^Fin (k + 1)]→L[ℝ] ℝ,
        Manifold.integral (𝓡 0) oN β = 0 := fun β => dif_neg (by simp)
    simp only [h, finsum_zero]

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι ρ : Type} {aPart : Set N} {deg : ρ → ℕ}

/-- The coefficients of one term: the form `f` for the words `Is`, zero for all others. -/
def oneTerm {s : Set N} (Is : List (List ι)) (f : SideForm n N s) (Is' : List (List ι)) :
    SideForm n N s :=
  if Is' = Is then f else ⟨f.1, 0⟩

/-- A composite field in one form degree, as a variable. -/
def fieldVariable (inA : Bool) (I : {I : List ι // I ≠ []})
    (α : SideForm n N (bif inA then aPart else aPartᶜ)) :
    (compositeSpace n N ι ρ aPart deg).Point :=
  ⟨Sum.inr (inA, I, α.1), α.2⟩

theorem fieldWord_awayFrom (hn : n = 0) (y : N) (x : (compositeSpace n N ι ρ aPart deg).Point) :
    fieldWord (awayFrom hn y x) = fieldWord x := by
  obtain ⟨_ | _, _⟩ := x <;> rfl

/-- The product of two forms, the first one on a part. -/
def wedgeSide {s t : Set N} (α : SideForm n N s) (β : SideForm n N t) : SideForm n N s :=
  ⟨α.1 + β.1, _, wedgeForms_mem_sideForms α.2 β.2.2.1⟩

/-- The product of a form with a field. -/
theorem timesField_fieldVariable {R : Type} [Ring R] {s : Set N} (L : R × SideForm n N s)
    (inA : Bool) (I : {I : List ι // I ≠ []})
    (α : SideForm n N (bif inA then aPart else aPartᶜ)) :
    timesField L (fieldVariable (ρ := ρ) (deg := deg) inA I α) =
      (L.1 * koszulSign R L.2.1 (compositeDegree n inA I.1.length - α.1), wedgeSide L.2 α) :=
  rfl

/-- The product of the zero form with fields is zero. -/
theorem foldl_timesField_zero {R : Type} [Ring R] {s : Set N} (c : R) (k : ℕ)
    (S : List (compositeSpace n N ι ρ aPart deg).Point) :
    ∃ (c' : R) (k' : ℕ), S.foldl timesField (c, (⟨k, 0⟩ : SideForm n N s)) = (c', ⟨k', 0⟩) := by
  induction S generalizing c k with
  | nil => exact ⟨c, k, rfl⟩
  | cons x S ih =>
    obtain ⟨r | ⟨inA, I, q⟩, α⟩ := x
    · exact ih c k
    · rw [List.foldl_cons]
      have h : timesField (ι := ι) (ρ := ρ) (aPart := aPart) (deg := deg)
          (c, (⟨k, 0⟩ : SideForm n N s)) ⟨Sum.inr (inA, I, q), α⟩ =
            (c * koszulSign R k (compositeDegree n inA I.1.length - q), ⟨k + q, 0⟩) := by
        refine Prod.ext rfl (Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun y => ?_))))
        have h := Manifold.WedgeAlgebra.wedgeAt_smul_left (E := EuclideanSpace ℝ (Fin n)) (0 : ℝ)
          (0 : EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ)
          (show EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ from
            (show sideForms n N (bif inA then aPart else aPartᶜ) q from α).1 y)
        rw [zero_smul, zero_smul] at h
        exact h
      rw [h]
      exact ih _ _

/-- A constant is multiplied with a form. -/
theorem wedgeAt_const_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℕ} (c : ℝ)
    (b : E [⋀^Fin q]→L[ℝ] ℝ) (v : Fin (0 + q) → E) :
    Manifold.wedgeAt (ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) c) b v =
      c * b (v ∘ Fin.cast (Nat.zero_add q).symm) := by
  have h := Manifold.WedgeAlgebra.altSum_comp_equiv (A := ℝ) (finCongr (Nat.zero_add q).symm)
    (c • b) v
  rw [Manifold.WedgeAlgebra.altSum_map] at h
  have hq : (q.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 q.factorial_ne_zero
  rw [Manifold.WedgeAlgebra.wedgeAt_apply]
  have h' : Manifold.WedgeAlgebra.altSum (fun u : Fin (0 + q) → E =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) c (u ∘ Fin.castAdd q) *
        b (u ∘ Fin.natAdd 0)) v = q.factorial * (c * b (v ∘ Fin.cast (Nat.zero_add q).symm)) := by
    refine (congrArg (Manifold.WedgeAlgebra.altSum · v) (funext fun u => ?_)).trans h.symm
    have : Fin.natAdd 0 = ⇑(finCongr (Nat.zero_add q).symm) := by
      funext i
      ext
      simp
    rw [this]
    rfl
  rw [h', Nat.factorial_zero, Nat.cast_one, one_mul, smul_eq_mul, inv_mul_cancel_left₀ hq]

/-- The function one on a part that is open and closed. -/
def unitForm {s : Set N} (hs : IsClopen s) : SideForm n N s :=
  ⟨0, fun y => if y ∈ s then ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) (1 : ℝ) else 0,
    QuantisationTheory.BVBFV.Union.isSmoothForm_indicator hs
      (Manifold.isSmoothForm_constOfIsEmpty_const 1), fun _ hy => if_neg hy⟩

/-- The function one is a unit. -/
theorem wedgeSide_unitForm {s : Set N} (hs : IsClopen s) (α : SideForm n N s) :
    wedgeSide (unitForm hs) α = α := by
  have h : ∀ (q q' : ℕ) (hq : q' = q) (β : sideForms n N s q) (γ : sideForms n N s q'),
      (∀ y (v : Fin q' → EuclideanSpace ℝ (Fin n)), γ.1 y v = β.1 y (v ∘ Fin.cast hq.symm)) →
        (⟨q', γ⟩ : SideForm n N s) = ⟨q, β⟩ := by
    rintro q _ rfl β γ h
    exact congrArg _ (Subtype.ext (funext fun y => ContinuousAlternatingMap.ext fun v => h y v))
  refine h α.1 _ (Nat.zero_add _) α.2 _ fun y v => ?_
  have h' := wedgeAt_const_left (E := EuclideanSpace ℝ (Fin n)) 1
    (show EuclideanSpace ℝ (Fin n) [⋀^Fin α.1]→L[ℝ] ℝ from α.2.1 y) v
  rw [one_mul] at h'
  by_cases hy : y ∈ s
  · have h1 : (unitForm (n := n) hs).2.1 y =
        ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin n)) (Fin 0) (1 : ℝ) :=
      if_pos hy
    rw [← h1] at h'
    exact h'
  · have h2 := (wedgeForms_mem_sideForms (unitForm (n := n) hs).2 α.2.2.1).2 y hy
    have h3 := α.2.2.2 y hy
    exact (DFunLike.congr_fun h2 v).trans (DFunLike.congr_fun h3 _).symm

/-- A formal functional vanishes at the zero form. -/
theorem field_zero {F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ}
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ))
    (inA : Bool) (J : {J : List ι // J ≠ []}) (k : ℕ)
    (rest : List (compositeSpace n N ι ρ aPart deg).Point) :
    F (fieldVariable inA J ⟨k, 0⟩ :: rest) = 0 :=
  ResidualStates.map_zero_vector hF [] rest (Sum.inr (inA, J, k))

/-- The variable is the composite field of the word `I`, in some form degree. -/
def IsFieldOf (inA : Bool) (I : {I : List ι // I ≠ []})
    (x : (compositeSpace n N ι ρ aPart deg).Point) : Prop :=
  ∃ q, x.1 = Sum.inr (inA, I, q)

theorem isFieldOf_inr {inA : Bool} {I : {I : List ι // I ≠ []}} {c : FieldKind ι}
    {α : sideForms n N (bif c.1 then aPart else aPartᶜ) c.2.2} :
    IsFieldOf inA I (⟨Sum.inr c, α⟩ : (compositeSpace n N ι ρ aPart deg).Point) ↔
      c.1 = inA ∧ c.2.1 = I := by
  obtain ⟨b, J, q⟩ := c
  refine ⟨?_, ?_⟩
  · rintro ⟨q', h⟩
    exact ⟨(Prod.ext_iff.1 (Sum.inr.inj h)).1,
        (Prod.ext_iff.1 (Prod.ext_iff.1 (Sum.inr.inj h)).2).1⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨q, rfl⟩

variable [T2Space N] [CompactSpace N]

/-- The value at a field. -/
theorem valueAtField_field {R : Type} [Ring R] [Module ℂ R] (oN : Manifold.Orientation (𝓡 n) N)
    (inA : Bool) (J : {J : List ι // J ≠ []})
    (σ : R × SideForm n N (bif inA then aPart else aPartᶜ))
    (F : List (compositeSpace n N ι ρ aPart deg).Point → R)
    (rest : List (compositeSpace n N ι ρ aPart deg).Point) :
    valueAtField oN inA J.1 σ F rest = σ.1 * F (fieldVariable inA J σ.2 :: rest) := by
  rw [valueAtField, dif_neg J.2]
  rfl

/-- The value where nothing is derived. -/
theorem valueAtField_nil {R : Type} [Ring R] [Module ℂ R] (hn : n ≠ 0)
    (oN : Manifold.Orientation (𝓡 n) N) (inA : Bool)
    (σ : R × SideForm n N (bif inA then aPart else aPartᶜ))
    (F : List (compositeSpace n N ι ρ aPart deg).Point → R)
    (rest : List (compositeSpace n N ι ρ aPart deg).Point) :
    valueAtField oN inA [] σ F rest =
      σ.1 * ((Manifold.integral (𝓡 n) oN σ.2.2.1 : ℝ) : ℂ) • F rest := by
  rw [valueAtField, dif_pos rfl, dif_neg hn]

/-- Where the points of the fields that are left do not matter nothing is taken off. -/
theorem valueAtField_integral {R : Type} [Ring R] [Module ℂ R]
    (oN : Manifold.Orientation (𝓡 n) N) (inA : Bool)
    (σ : R × SideForm n N (bif inA then aPart else aPartᶜ))
    {F : List (compositeSpace n N ι ρ aPart deg).Point → R}
    {rest : List (compositeSpace n N ι ρ aPart deg).Point}
    (h : ∀ (hn : n = 0) y, F (rest.map (awayFrom hn y)) = F rest) :
    valueAtField oN inA [] σ F rest =
      σ.1 * ((Manifold.integral (𝓡 n) oN σ.2.2.1 : ℝ) : ℂ) • F rest := by
  by_cases hn : n = 0
  · subst hn
    rw [valueAtField, dif_pos rfl, dif_pos rfl]
    simp only [h rfl]
    have := ChartedSpace.discreteTopology (EuclideanSpace ℝ (Fin 0)) N
    have : Finite N := finite_of_compact_of_discrete
    have := Fintype.ofFinite N
    rw [← finsum_integral_point, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
      ← Finset.sum_smul, Complex.ofReal_sum]
  · exact valueAtField_nil hn ..

/-- The integral of the zero form is zero. -/
theorem integral_zero_form (oN : Manifold.Orientation (𝓡 n) N) (k : ℕ) :
    Manifold.integral (𝓡 n) oN (0 : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin k]→L[ℝ] ℝ) = 0 := by
  by_cases hk : k = Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
  · rw [← zero_smul ℝ (0 : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin k]→L[ℝ] ℝ),
      Manifold.LocalCohomology.integral_smul_form _ _ _ hk, zero_mul]
  · simp only [Manifold.integral, dif_neg hk]

/-- Where a functional vanishes at the zero form the value at it vanishes. -/
theorem valueAtField_zero_form (oN : Manifold.Orientation (𝓡 n) N) (inA : Bool) (J : List ι)
    (c : LaurentSeries ℂ) (k : ℕ)
    {F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ}
    {rest : List (compositeSpace n N ι ρ aPart deg).Point}
    (hF : ∀ hJ : J ≠ [], F (fieldVariable inA ⟨J, hJ⟩ ⟨k, 0⟩ :: rest) = 0) :
    valueAtField oN inA J (c, ⟨k, 0⟩) F rest = 0 := by
  have h0 : ∀ (x : LaurentSeries ℂ),
      ((Manifold.integral (𝓡 n) oN (0 : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin k]→L[ℝ] ℝ) : ℝ) : ℂ) •
        x = 0 := fun x => by
    rw [integral_zero_form, Complex.ofReal_zero, zero_smul]
  unfold valueAtField
  split_ifs with hJ hn
  · refine (congrArg (c * ·) (finsum_eq_zero_of_forall_eq_zero fun y => ?_)).trans (mul_zero c)
    refine Eq.trans ?_ (h0 (F (rest.map (awayFrom hn y))))
    exact congrArg (fun f => ((Manifold.integral (𝓡 n) oN f : ℝ) : ℂ) • F
        (rest.map (awayFrom hn y)))
      (funext fun z => ite_self _)
  · exact (congrArg (c * ·) (h0 (F rest))).trans (mul_zero c)
  · exact (congrArg (c * ·) (hF hJ)).trans (mul_zero c)

/-- A term of an operator with the coefficient of other words is zero where the functional vanishes
at the zero form. -/
theorem valueAtField_oneTerm_eq_zero (oN : Manifold.Orientation (𝓡 n) N) (inA : Bool)
    {F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ}
    {Is₀ Is : List (List ι)} (h : Is ≠ Is₀)
    (u : SideForm n N (bif inA then aPart else aPartᶜ)) (J : List ι) (c : LaurentSeries ℂ)
    (S rest : List (compositeSpace n N ι ρ aPart deg).Point)
    (hF : ∀ (hJ : J ≠ []) (k : ℕ), F (fieldVariable inA ⟨J, hJ⟩ ⟨k, 0⟩ :: rest) = 0) :
    valueAtField oN inA J (S.foldl timesField (c, oneTerm Is₀ u Is)) F rest = 0 := by
  obtain ⟨c', k', h'⟩ := foldl_timesField_zero (R := LaurentSeries ℂ) (n := n) (N := N)
    (s := bif inA then aPart else aPartᶜ) c u.1 S
  rw [oneTerm, if_neg h, h']
  exact valueAtField_zero_form oN inA J c' k' fun hJ => hF hJ k'

end FieldTheoryResults.BVBFV
