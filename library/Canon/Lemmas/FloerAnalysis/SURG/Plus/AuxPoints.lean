/-
The points of the labels and the loops of the auxiliary quadruple in one list.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Plus.AuxLensValues
import Canon.Lemmas.FloerAnalysis.SURG.Plus.ProductZero

/-!
# The list of points

The basepoint, the four points of the labels and in every band two points next to the auxiliary
graph and two next to that of the longitude are one list.  With steps at the label points and signs
at the loop points its weighted sums read the label and the loops of every function, and with the
value `U` at the basepoint and one elsewhere weights count the basepoint alone.

## Main definitions

* `FloerAnalysis.Surgery.auxPlaceEquiv`, `FloerAnalysis.Surgery.TriangleFrame.auxPoints`: the list.
* `FloerAnalysis.Surgery.auxSteps`, `auxLoopValues`, `auxValues`: its weights.

## Main results

* `FloerAnalysis.Surgery.TriangleFrame.sum_auxSteps`, `sum_auxLoopValues`: what they read.
* `FloerAnalysis.Surgery.TriangleFrame.auxPoints_notMem`: the points are off the four families.
* `FloerAnalysis.Surgery.TriangleFrame.loopOperator_auxLoop_eq_zero`,
  `loopOperator_auxLoop_three_eq`: the loop operators of the pairs.
-/

open Set Function Manifold Manifold3 HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold ContDiff Real
open FloerAnalysis.Degeneration (Gen Disc)
open FloerAnalysis.Weighted

noncomputable section

namespace FloerAnalysis.Surgery

/-- The names of the points: the basepoint, the four label points, and in band `i` the point
`(i, third, upper)` next to the graph of the auxiliary family or of the longitude. -/
abbrev AuxPlace (t : ℕ) : Type :=
  Unit ⊕ Fin 4 ⊕ (Fin t × Bool × Bool)

/-- The length of the list. -/
abbrev auxCount (t : ℕ) : ℕ :=
  Fintype.card (AuxPlace t)

/-- The list of the names. -/
def auxPlaceEquiv (t : ℕ) : Fin (auxCount t) ≃ AuxPlace t :=
  (Fintype.equivFin _).symm

/-- The place of the basepoint. -/
def auxBaseIndex (t : ℕ) : Fin (auxCount t) :=
  (auxPlaceEquiv t).symm (.inl ())

/-- The steps of the labels. -/
def auxSteps (t : ℕ) (k : Fin (auxCount t)) : ℤ × ℤ :=
  Sum.elim (fun _ => 0) (Sum.elim labelStep fun _ => 0) (auxPlaceEquiv t k)

/-- The signs of the loop `i` next to the auxiliary graph, or with `third` next to the one of the
longitude. -/
def auxLoopSign {t : ℕ} (third : Bool) (i : Fin t) : AuxPlace t → ℤ :=
  Sum.elim (fun _ => 0) <| Sum.elim (fun _ => 0) fun p =>
    if p.1 = i ∧ p.2.1 = third then (if p.2.2 then 1 else -1) else 0

variable {Λ : Type*} [CommRing Λ]

/-- The functional of a loop. -/
def auxLoopValues {t : ℕ} (third : Bool) (i : Fin t) (k : Fin (auxCount t)) : Λ :=
  (auxLoopSign third i (auxPlaceEquiv t k) : Λ)

/-- The values of the points. -/
def auxValues (t : ℕ) (U : Λ) (k : Fin (auxCount t)) : Λ :=
  if k = auxBaseIndex t then U else 1

/-- The values are `U` at the basepoint and one elsewhere. -/
theorem auxValues_apply (t : ℕ) (U : Λ) : auxValues t U (auxBaseIndex t) = U ∧
    ∀ k, k ≠ auxBaseIndex t → auxValues t U k = 1 :=
  ⟨if_pos rfl, fun _ hk => if_neg hk⟩

/-- The family of a loop. -/
def auxLoopFamily (third : Bool) : Fin 4 :=
  if third then 3 else 0

namespace TriangleFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} (F : TriangleFrame S t)
  {ε : ℝ}

/-- The point with a name. -/
def auxPoint (ε : ℝ) : AuxPlace t → S :=
  Sum.elim (fun _ => F.base) <| Sum.elim (F.labelPoint ε) fun p =>
    F.loopPoint ε p.1 (if p.2.2 then ε / 10 else -(ε / 10)) (auxLoopFamily p.2.1)

/-- **The list of points.** -/
def auxPoints (ε : ℝ) (k : Fin (auxCount t)) : S :=
  F.auxPoint ε (auxPlaceEquiv t k)

/-- The basepoint is in the list and marked. -/
theorem auxPoints_base (ε : ℝ) (a b : Fin 4) : F.auxPoints ε (auxBaseIndex t) = F.base ∧
    F.auxPoints ε (auxBaseIndex t) ∈ F.auxMarked ε a b := by
  have h : F.auxPoints ε (auxBaseIndex t) = F.base := by simp [auxPoints, auxBaseIndex, auxPoint]
  exact ⟨h, h ▸ mem_insert _ _⟩

/-- **The steps read the label.** -/
theorem sum_auxSteps (ε : ℝ) (g : S → ℤ) :
    ∑ k, g (F.auxPoints ε k) • auxSteps t k = F.label ε g := by
  refine ((auxPlaceEquiv t).sum_comp fun p =>
    g (F.auxPoint ε p) • Sum.elim (fun _ => 0) (Sum.elim labelStep fun _ => 0) p).trans ?_
  simp [Fintype.sum_sum_type, auxPoint, label]

/-- **The signs read the loops.** -/
theorem sum_auxLoopValues (ε : ℝ) (third : Bool) (i : Fin t) (g : S → ℤ) :
    ∑ k, g (F.auxPoints ε k) • (auxLoopValues third i k : Λ) =
      (F.loopJump ε i (auxLoopFamily third) g : Λ) := by
  refine ((auxPlaceEquiv t).sum_comp fun p =>
    g (F.auxPoint ε p) • (auxLoopSign third i p : Λ)).trans ?_
  simp only [auxLoopSign, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Int.cast_zero,
    smul_zero, Finset.sum_const_zero, zero_add, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i (fun l _ hl => by simp [hl])
    fun h => absurd (Finset.mem_univ i) h]
  cases third <;> simp [auxPoint, auxLoopFamily, loopJump, zsmul_eq_mul, sub_eq_add_neg]

/-- **The points are off the four families.** -/
theorem auxPoints_notMem (hε : 0 < ε) (hε' : ε ≤ 1) (hε8 : ε < 1 / 8) (hr : ε ≤ F.radius)
    (k : Fin (auxCount t)) (a : Fin 4) :
    F.auxPoints ε k ∉ circleSet (F.auxFamilies hε hε' a) := by
  unfold auxPoints
  rcases auxPlaceEquiv t k with u | j | ⟨i, third, up⟩ <;> intro h <;>
    simp only [auxPoint, Sum.elim_inl, Sum.elim_inr] at h
  · exact F.base_outside (F.circleSet_auxFamilies_subset_inner hε hε' hε8 hr a h)
  · exact F.labelPoint_notMem hε hε' (by linarith) hr j (mem_iUnion.2 ⟨a, h⟩)
  · exact F.loopPoint_notMem hε hε' hε8 hr i _
      (by cases up <;> simp <;> linarith) (mem_iUnion.2 ⟨a, h⟩)

variable [RiemannSurface S] [Nonempty S] [Algebra (ZMod 2) Λ]

omit [Algebra (ZMod 2) Λ] in
/-- **A loop off a pair has the operator zero** on its non-negative discs. -/
theorem loopOperator_auxLoop_eq_zero (hε : 0 < ε) (hε' : ε ≤ 1) (hε8 : ε < 1 / 8)
    (hr : ε ≤ F.radius) (U : Λ) {i j : Fin 4} {third : Bool} (hi : auxLoopFamily third ≠ i)
    (hj : auxLoopFamily third ≠ j)
    {J : ℝ → ∀ x : SymmetricProductSpace S (t + 1),
      TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
    (hnn : ∀ x y (d : Disc (F.auxFamilies hε hε' i) (F.auxFamilies hε hε' j) J x y) k n,
      IsClassMultiplicity (range ∘ F.auxFamilies hε hε' i) (range ∘ F.auxFamilies hε hε' j)
        (F.auxPoints ε k) d.1.1 n → 0 ≤ n) (n : Fin t) :
    loopOperator (auxValues t U) (F.auxFamilies hε hε' i) (F.auxFamilies hε hε' j)
      (F.auxPoints ε) J (auxLoopValues third n) = 0 := by
  ext x y
  refine finsum_eq_zero_of_forall_eq_zero fun d => ?_
  rw [derivedWeight, F.sum_exponent_loop_eq_zero hε hε' hε8 hr (F.auxPoints_notMem hε hε' hε8 hr)
    (F.sum_auxLoopValues ε third n) hi hj d.1.1 (hnn x y d), mul_zero]

/-- **The two kinds of loops act alike** on the non-negative discs of the auxiliary family and the
longitude. -/
theorem loopOperator_auxLoop_three_eq (hε : 0 < ε) (hε' : ε ≤ 1) (hε8 : ε < 1 / 8)
    (hr : ε ≤ F.radius) (U : Λ)
    {J : ℝ → ∀ x : SymmetricProductSpace S (t + 1),
      TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
    (hnn : ∀ x y (d : Disc (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 3) J x y) k n,
      IsClassMultiplicity (range ∘ F.auxFamilies hε hε' 0) (range ∘ F.auxFamilies hε hε' 3)
        (F.auxPoints ε k) d.1.1 n → 0 ≤ n) (n : Fin t) :
    loopOperator (auxValues t U) (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 3)
        (F.auxPoints ε) J (auxLoopValues true n) =
      loopOperator (auxValues t U) (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 3)
        (F.auxPoints ε) J (auxLoopValues false n) := by
  ext x y
  refine finsum_congr fun d => congrArg (_ * ·) ?_
  have h := F.sum_exponent_loop_add hε hε' hε8 hr (F.auxPoints_notMem hε hε' hε8 hr)
    (F.sum_auxLoopValues (Λ := Λ) ε false n) (F.sum_auxLoopValues (Λ := Λ) ε true n) d.1.1
    (hnn x y d)
  rw [add_eq_zero_iff_eq_neg, ZModModule.neg_eq_self] at h
  exact h.symm

end TriangleFrame

end FloerAnalysis.Surgery

end
