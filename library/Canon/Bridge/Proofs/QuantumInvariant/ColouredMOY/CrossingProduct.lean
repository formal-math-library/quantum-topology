/-
Products over the crossings of a drawn diagram in terms of framings and linking numbers.
-/
import Canon.Bridge.Proofs.ShadowStateSum.RowSurgery.Signature
import Canon.Bridge.Proofs.Surgery.Linking
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.QuantumInvariant.Proofs.ColouredMOY.SweptLink
import Canon.LinkPoly.FoamEvaluation.ColouredInvariant

/-!
# Products over crossings

The signs of the crossings of a diagram, added over the crossings of a component with itself, give
the framing number of the component for the framing of the plane; added over the crossings of two
components they give twice their linking number.  So a product over the crossings whose factors
depend on the components only is a product over the components and their pairs.

## Main results

* `Canon.BeadCalculus.Sweep.Steps.wordForm_eq`: the linking form of the word of a sweep.
* `GlFoam.DrawnSweep.sum_crossings`: signed sums over the crossings.
-/

open FoamCat Set Function
open Canon.BeadCalculus.Sweep Canon.SlicedTangle
open scoped Manifold

noncomputable section

namespace Canon.BeadCalculus.Sweep

/-- The linking form of the word of a sweep is a sum over its crossings. -/
theorem Steps.wordForm_eq {n : ℕ} {N : Fin n → ℕ} {C : Type} [DecidableEq C] {P : Picture N C}
    {w : List (Slice (Fin n) (NoCoupon (Fin n)))} {L : List (Ev N)} {B : Finset (Ev N)}
    {D : Finset C} (h : Steps P w L B D) (z : Fin n → ℝ) {f : C → ℝ}
    (hf : ∀ p q c, P.kind p = some (c, P.leftOver c) → P.kind q = some (c, !P.leftOver c) →
      f c = (if P.leftOver c then 1 else -1) * flux z [P.ty p] * flux z [P.ty q]) :
    wordForm z w = ∑ c ∈ D, f c := by
  induction h with
  | nil => rfl
  | @cross w A R B D a b a' b' c h hpB hqB hpq hc hka hkb hla hlb hua hub _ _ ih =>
    rw [wordForm_append, ih, Finset.sum_insert hc, hf _ _ c hka hkb, add_comm]
    have ha : P.ty (P.upper a) = P.ty a := Prod.ext (P.upper_fst a) (Picture.up_upper hla hua)
    have hb : P.ty (P.upper b) = P.ty b := Prod.ext (P.upper_fst b) (Picture.up_upper hlb hub)
    simp [Slice.crossingForm, ha, hb]
  | cup _ _ _ _ _ _ _ _ ih => simp [ih, Slice.crossingForm]
  | cap _ _ _ _ _ _ ih => simp [ih, Slice.crossingForm]

end Canon.BeadCalculus.Sweep

/-- Let the quadratic form of a symmetric integer matrix be a signed sum of products of two
coordinates.  Then the same sum of the entries of any symmetric matrix is its scalar product with
the matrix. -/
theorem Canon.IntegralForm.sum_eq_of_realForm {n : ℕ} {ι : Type*} (s : Finset ι) (ε : ι → ℤ)
    (a b : ι → Fin n) {A : Matrix (Fin n) (Fin n) ℤ} (hA : A.IsSymm)
    (h : ∀ z, realForm A z = ∑ c ∈ s, (ε c : ℝ) * z (a c) * z (b c)) {g : Fin n → Fin n → ℤ}
    (hg : ∀ i j, g i j = g j i) : ∑ c ∈ s, ε c * g (a c) (b c) = ∑ i, ∑ j, A i j * g i j := by
  have polar : ∀ x y : Fin n → ℝ, ∑ k, ∑ l, (x k * (A k l * y l) + y k * (A k l * x l)) =
      ∑ c ∈ s, (ε c : ℝ) * (x (a c) * y (b c) + y (a c) * x (b c)) := by
    intro x y
    have h1 : realForm A (x + y) - realForm A x - realForm A y =
        ∑ k, ∑ l, (x k * (A k l * y l) + y k * (A k l * x l)) := by
      simp only [realForm_apply, ← Finset.sum_sub_distrib, Pi.add_apply]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [← h1, h, h, h, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c _ => by simp only [Pi.add_apply]; ring
  have hite : ∀ (p q : Prop) [Decidable p] [Decidable q], (if p then (1 : ℝ) else 0) *
      (if q then 1 else 0) = ((if p ∧ q then 1 else 0 : ℤ) : ℝ) := fun p q _ _ => by
    by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
  have key : ∀ i j, 2 * A i j = ∑ c ∈ s, ε c *
      ((if a c = i ∧ b c = j then 1 else 0) + if a c = j ∧ b c = i then 1 else 0) := by
    intro i j
    have h1 := polar (Pi.single i 1) (Pi.single j 1)
    have h2 : ∀ k l : Fin n, (Pi.single i 1 : Fin n → ℝ) k * (Pi.single j 1 : Fin n → ℝ) l +
        (Pi.single j 1 : Fin n → ℝ) k * (Pi.single i 1 : Fin n → ℝ) l =
          (((if k = i ∧ l = j then 1 else 0) + if k = j ∧ l = i then 1 else 0 : ℤ) : ℝ) :=
      fun k l => by
        simp only [Pi.single_apply, hite]
        push_cast
        rfl
    have h3 : A j i = A i j := hA.apply i j
    simp only [h2] at h1
    simp only [Pi.single_apply, Finset.sum_add_distrib, ite_mul, mul_ite, one_mul, mul_one,
      zero_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, h3] at h1
    rw [two_mul]
    exact_mod_cast h1
  refine mul_left_cancel₀ (two_ne_zero (α := ℤ)) ?_
  have h1 : ∀ i j, 2 * (A i j * g i j) = ∑ c ∈ s, ε c *
      ((if a c = i ∧ b c = j then g i j else 0) + if a c = j ∧ b c = i then g i j else 0) := by
    intro i j
    rw [← mul_assoc, key, Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ => by split_ifs <;> ring
  simp only [Finset.mul_sum, h1]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, ite_and, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [hg (b c) (a c)]
  ring

/-- A symmetric sum over pairs. -/
theorem Finset.sum_sum_eq_of_symm {n : ℕ} {F : Fin n → Fin n → ℤ} (hF : ∀ i j, F i j = F j i) :
    ∑ i, ∑ j, F i j = ∑ i, F i i + ∑ i, ∑ j, if i < j then 2 * F i j else 0 := by
  have h1 : ∀ i j, F i j = (if i = j then F i j else 0) + ((if i < j then F i j else 0) +
      if j < i then F j i else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.ne, h.not_gt]
    · simp
    · simp [h, h.ne', h.not_gt, hF i j]
  have h2 : ∑ i, ∑ j, (if j < i then F j i else 0) = ∑ i, ∑ j, if i < j then F i j else 0 :=
    Finset.sum_comm
  calc ∑ i, ∑ j, F i j = ∑ i, ∑ j, ((if i = j then F i j else 0) +
        ((if i < j then F i j else 0) + if j < i then F j i else 0)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h1 i j
    _ = _ := by
        simp only [Finset.sum_add_distrib, h2, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        congr 1
        simp only [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          split_ifs <;> ring

namespace GlFoam.DrawnSweep

variable {n : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {D : DrawnDiagram} {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {S : HalfTimes D L h} (X : DrawnSweep S)
include X

/-- **The linking form of a drawn link** with the framing of the plane is the form of the crossings
of the diagram. -/
theorem realForm_linkingMatrix (hD : Draws D L h)
    (himm : ∀ i t, deriv (L.toPeriodOne.shadow i) t ≠ 0) (z : Fin n → ℝ) :
    Canon.IntegralForm.realForm (L.toPeriodOne.blackboard himm).linkingMatrix z =
      ∑ c, (D.crossingSign c : ℝ) * z (S.comp (D.overEdge c)) * z (S.comp (D.underEdge c)) := by
  refine ((X.isNumberedDiagram hD himm).realForm_linkingMatrix z).trans
    (X.steps.wordForm_eq z fun p q c hp hq => ?_)
  have h1 := X.up_eq p
  have h2 := X.up_eq q
  have h3 := X.leftOver_eq c
  have h4 := X.comp_half p
  have h5 := X.comp_half q
  rw [(X.kind_eq p c _).1 hp] at h1 h4
  rw [(X.kind_eq q c _).1 hq] at h2 h5
  simp only [flux_cons, flux_nil, add_zero, Picture.ty, ← h4, ← h5, DrawnDiagram.crossingSign]
  by_cases hpos : D.IsPositive c <;> by_cases ho : PointsDown (D.dir (D.overEdge c)) <;>
    by_cases hu : PointsDown (D.dir (D.underEdge c)) <;>
    cases hl : X.picture.leftOver c <;> simp_all <;> ring

/-- **A signed sum over the crossings** of numbers that depend on the components only, in terms of
the framings of the plane and the linking numbers. -/
theorem sum_crossings (hD : Draws D L h) (himm : ∀ i t, deriv (L.toPeriodOne.shadow i) t ≠ 0)
    {g : Fin n → Fin n → ℤ} (hg : ∀ i j, g i j = g j i) :
    ∑ c, D.crossingSign c * g (S.comp (D.overEdge c)) (S.comp (D.underEdge c)) =
      ∑ i : Fin n, (L.toPeriodOne.blackboard himm).framingNumber i * g i i +
        ∑ i, ∑ j, if i < j then 2 * (L.linkingNumber i j * g i j) else 0 := by
  let A : Matrix (Fin n) (Fin n) ℤ := (L.toPeriodOne.blackboard himm).linkingMatrix
  have hdiag : ∀ i, A i i = (L.toPeriodOne.blackboard himm).framingNumber i := fun i =>
    dif_pos rfl
  have hoff : ∀ {i j}, i ≠ j → A i j = L.linkingNumber i j := fun hij =>
    (dif_neg hij).trans (L.linkingNumber_toPeriodOne hij)
  have hA : A.IsSymm := Matrix.IsSymm.ext fun i j => by
    rcases eq_or_ne i j with rfl | hij
    · rfl
    · rw [hoff hij, hoff hij.symm, L.linkingNumber_symm]
  rw [Canon.IntegralForm.sum_eq_of_realForm Finset.univ D.crossingSign _ _ hA
    (X.realForm_linkingMatrix hD himm) hg, Finset.sum_sum_eq_of_symm fun i j => by
      rw [hg i j, hA.apply i j]]
  simp only [hdiag]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hij
  · rw [hoff hij.ne]
  · rfl

end GlFoam.DrawnSweep
