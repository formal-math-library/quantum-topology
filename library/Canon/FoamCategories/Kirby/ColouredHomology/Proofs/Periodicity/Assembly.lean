/-
Periodicity of the cabled homology modulo 2.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Invariant.Assembly
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Periodicity.Turn
import Canon.Lemmas.Knot.LinkingNumber

/-!
# Periodicity modulo 2

A class congruent to another modulo `2` is reached from it by turning copies one at a time, and
each turn moves the regrading by the linking form by its shift.  So the cabled homologies at
congruent classes, regraded by their linking forms, are isomorphic in every bidegree.

Route: Hogancamp–Rose–Wedrich read the dependence on the parity alone from the Kirby colour; here
the cabled homology is seen through one copy of the component.

## Main results

* `Lasagna.form_sub_single`: the linking form across one turn.
* `FoamCat.KirbyColour.hasPeriodicity_of`: periodicity, given turns, the saddle relation and
  braids that act through permutations.
-/

open scoped Manifold ContDiff Matrix
open Metric

noncomputable section

namespace Lasagna

variable {n : ℕ}

/-- The shift of the bidegree across a turn of the `i`-th component at the class `α`. -/
def turnShift (M : Matrix (Fin n) (Fin n) ℤ) (α : Fin n → ℤ) (i : Fin n) : ℤ :=
  2 * (M *ᵥ α) i - 2 * M i i

/-- **The linking form across one turn.** -/
theorem form_sub_single {M : Matrix (Fin n) (Fin n) ℤ} (hM : M.IsSymm) (α : Fin n → ℤ)
    (i : Fin n) :
    (α - Pi.single i 2) ⬝ᵥ (M *ᵥ (α - Pi.single i 2)) / 2 =
      α ⬝ᵥ (M *ᵥ α) / 2 - turnShift M α i := by
  have hcol : α ⬝ᵥ (M *ᵥ Pi.single i 2) = 2 * (M *ᵥ α) i := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq, dotProduct_single, mul_comm]
  have e : (α - Pi.single i 2) ⬝ᵥ (M *ᵥ (α - Pi.single i 2)) =
      α ⬝ᵥ (M *ᵥ α) + 2 * (-turnShift M α i) := by
    have hdiag : (M *ᵥ Pi.single i 2) i = 2 * M i i := by
      simp [Matrix.mulVec, dotProduct_single, mul_comm]
    rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hcol,
      single_dotProduct, single_dotProduct, hdiag, turnShift]
    ring
  rw [e, Int.add_mul_ediv_left _ _ (by norm_num)]
  ring

end Lasagna

namespace FoamCat.KirbyColour

open Lasagna

variable {k : Type} [Field k] [CharZero k] {n : ℕ}

/-- **The cabled homology is periodic modulo `2`**, regraded by the linking form, given turns, the
saddle relation and braids that act through permutations. -/
theorem hasPeriodicity_of {A : Theory.{0} k 2} (hA : A.IsKhRTwo)
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (hfac : ∀ (T : Knot.Tube L.toLink) (l : (Fin n → ℕ) × (Fin n → ℕ)),
      A.FactorsThroughSymmetricGroups T l)
    (hsad : ∀ (T : Knot.Tube L.toLink) (x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)),
      A.IsDot x → HasSaddleRelation A T x)
    (hturn : ∀ T : Knot.Tube L.toLink, L.IsFramedBy T →
      ∀ x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1), A.IsDot x →
        HasTurns A T (turnShift (L.toLink.linkingMatrix L.framing)) x) :
    HasPeriodicity A L := by
  intro T hT α β hdvd
  obtain ⟨x, hx⟩ := Theory.exists_isDot_of_isKhRTwo hA
  have hstep : ∀ (γ : Fin n → ℤ) (i : Fin n) (p : ℤ × ℤ),
      Nonempty (↥(CabledHomology.gradedPiece A T γ (p - formDegree L γ)) ≃ₗ[k]
        ↥(CabledHomology.gradedPiece A T (turnClass γ i)
          (p - formDegree L (turnClass γ i)))) := by
    intro γ i p
    obtain ⟨θ, hθ⟩ := hturn T hT x hx γ i
    obtain ⟨e⟩ := nonempty_gradedPiece_equiv_of_isTurn (hfac T) hθ hA (hsad T x hx) hx
      (p - formDegree L γ)
    refine ⟨e.trans (LinearEquiv.ofEq _ _ (congrArg _ ?_))⟩
    simp only [formDegree, turnClass,
      form_sub_single (Knot.Link.linkingMatrix_isSymm L.toLink L.framing)]
    refine Prod.ext ?_ ?_ <;> simp <;> ring
  suffices ∀ N, ∀ α β : Fin n → ℤ, ∑ j, (α j - β j).natAbs = N → (∀ j, (2 : ℤ) ∣ α j - β j) →
      ∀ p, Nonempty (↥(CabledHomology.gradedPiece A T α (p - formDegree L α)) ≃ₗ[k]
        ↥(CabledHomology.gradedPiece A T β (p - formDegree L β))) from this _ α β rfl hdvd
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro α β hN hdvd p
    by_cases heq : α = β
    · subst heq
      exact ⟨LinearEquiv.refl k _⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.1 heq
    have h2 := hdvd i
    have hsum : ∀ α' β' : Fin n → ℤ, (∀ j, j ≠ i → α' j - β' j = α j - β j) →
        (α' i - β' i).natAbs < (α i - β i).natAbs →
        ∑ j, (α' j - β' j).natAbs < N := fun α' β' hrest hlt => hN ▸
      Finset.sum_lt_sum (fun j _ => by
        rcases eq_or_ne j i with rfl | hj
        · exact hlt.le
        · rw [hrest j hj]) ⟨i, Finset.mem_univ i, hlt⟩
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · obtain ⟨e⟩ := ih _ (hsum α (turnClass β i) (fun j hj => by simp [turnClass, hj]) (by
          simp [turnClass]
          omega)) α (turnClass β i) rfl (fun j => by
        rcases eq_or_ne j i with rfl | hj
        · simp [turnClass]
          omega
        · simpa [turnClass, hj] using hdvd j) p
      obtain ⟨e'⟩ := hstep β i p
      exact ⟨e.trans e'.symm⟩
    · obtain ⟨e⟩ := hstep α i p
      obtain ⟨e'⟩ := ih _ (hsum (turnClass α i) β (fun j hj => by simp [turnClass, hj]) (by
          simp [turnClass]
          omega)) (turnClass α i) β rfl (fun j => by
        rcases eq_or_ne j i with rfl | hj
        · simp [turnClass]
          omega
        · simpa [turnClass, hj] using hdvd j) p
      exact ⟨e.trans e'⟩

end FoamCat.KirbyColour

end
