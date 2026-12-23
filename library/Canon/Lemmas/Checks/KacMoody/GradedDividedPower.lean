/-
The powers of a letter and its graded divided powers in Rouquier's 2-category.
-/
import Canon.Lemmas.KacMoody.DividedPowerClasses

/-!
# The graded divided powers of Rouquier

In the split Grothendieck category of the shifted 1-morphisms of Rouquier's 2-category `A`, the
power `E_i^n` is the graded divided power `E_i^{(n)}` taken `[n]_i !` times, with the quantum
factorial invariant under `T ↦ T⁻¹`.  With the opposite grading shift of the image of `b_n` the
relation has the factor `T^{n (n - 1) d_i}` besides.

## Main results

* `Checks.gradedDivClass_replicate`: `[E_{±i}^n 1_λ] = [n]_i ! [E_{±i}^{(n)} 1_λ]`.
* `Checks.gradedDivClass_replicate_opposite`: the same relation for the opposite shift.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory QuantumGroup KacMoody

namespace Checks

variable {I : Type u} {X : Type v} [AddCommGroup X] (k : Type w) [CommRing k] (α : I → X)
  (h : I → X →+ ℤ) (Q : I → I → MvPolynomial (Fin 2) k) (C : CartanDatum I)
  (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

/-- In Rouquier's 2-category `A` with its grading, the class of the `n`-th power of `E_i` (sign
`1`) or of `F_i` (sign `-1`) is the quantum factorial `[n]_i !` at `T ^ d_i` times the class of
the graded divided power. -/
theorem gradedDivClass_replicate (e : ℤˣ) (i : I) (n : ℕ) (lam mu : X)
    (hw' : lam + Udot.wtDiv α (List.replicate n (e, i, 1)) = mu)
    (hw : lam + Udot.wtDiv α [(e, i, n)] = mu) :
    A.gradedDivClass k α h Q C hα hQ0 hQ (List.replicate n (e, i, 1)) lam mu hw' =
      qFactorial ((LaurentPolynomial.isUnit_T 1).unit ^ C.d i : (LaurentPolynomial ℤ)ˣ) n •
        A.gradedDivClass k α h Q C hα hQ0 hQ [(e, i, n)] lam mu hw := by
  let _ := A.grading k α h Q C hα hQ0 hQ
  have hR : ∀ lam x y, coreRel (Ex := InvGen h) k α Q lam x y ⊆
      coreRel k α Q lam x y ∪ invRel k α h lam x y := fun _ _ _ => Set.subset_union_left
  have hRh : ∀ lam x y ρ, ρ ∈ coreRel (Ex := InvGen h) k α Q lam x y ∪ invRel k α h lam x y →
      ρ ∈ cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
        lam x y → ∃ m, ρ ∈ PreCell.homogeneousPart k (Gen.deg C h (invDeg C h)) m :=
    fun lam x y _ hρ _ => hρ.elim (coreRel_homogeneous (invDeg C h) hα
      (isHomogeneous_of_isWeightedHomogeneous C hQ) hQ0 lam x y)
      (invRel_homogeneous hα lam x y)
  have h1 := A.gradedDivClass_eq_classOfShiftedIdem k α h Q C hα hQ0 hQ [(e, i, n)] lam mu hw
  have hT : ∀ m t : ℤ, -((C.d i : ℤ) * ((n.choose 2 : ℕ) : ℤ)) + m = t →
      (LaurentPolynomial.T m : LaurentPolynomial ℤ) •
          A.gradedDivClass k α h Q C hα hQ0 hQ [(e, i, n)] lam mu hw =
        SplitGrothendieck.classOfShiftedIdem (A.word k α h Q [(e, i, n)] lam mu hw) t
          (KacMoody.divIdem [(e, i, n)] lam mu hw)
          (KacMoody.divIdem_comp_self Q (fun _ _ _ => Set.subset_union_left) hQ0
            [(e, i, n)] lam mu hw)
          (by exact divIdem_mem_grading_deg C (invDeg C h) hα _ [(e, i, n)] lam mu hw) :=
    fun m t hm => (congrArg _ h1).trans <|
      (SplitGrothendieck.T_smul_classOfShiftedIdem _ (divShift C [(e, i, n)]) m _ _ _).trans
        (SplitGrothendieck.classOfShiftedIdem_congr _ (by rw [← hm]; simp [divShift]) rfl _ _ _ _)
  have hword : A.word k α h Q (List.replicate n (e, i, 1)) lam mu hw' =
      A.word k α h Q [(e, i, n)] lam mu hw := divHom_replicate_eq e i n lam mu hw' hw
  have h2 : A.gradedDivClass k α h Q C hα hQ0 hQ (List.replicate n (e, i, 1)) lam mu hw' =
      SplitGrothendieck.classOf (Shifted.Hom.mk (A.word k α h Q [(e, i, n)] lam mu hw) 0 :
        Shifted.Hom (Shifted.mk (A.obj k α h Q lam)) (Shifted.mk (A.obj k α h Q mu))) := by
    rw [← hword]
    have h0 : ∀ s ∈ List.replicate n (e, i, 1), s.2.2 ≤ 1 :=
      fun s hs => (List.mem_replicate.1 hs).2 ▸ le_rfl
    refine (A.gradedDivClass_eq_classOfShiftedIdem k α h Q C hα hQ0 hQ _ lam mu hw').trans ?_
    refine SplitGrothendieck.classOfShiftedIdem_congr (B := A k α h Q) _
      (divShift_eq_zero_of_le_one C _ h0) ?_ _ _ (Category.id_comp _) (Grading.id_mem _)
    exact divIdem_eq_id_of_le_one _ h0 lam mu hw'
  rw [h2, qFactorial_T_pow]
  obtain rfl | rfl := Int.units_eq_one_or e
  · obtain ⟨ι, _, d, hc, hcl, -⟩ := exists_classOfShiftedIdem_divHom_single i n lam mu hw Q hR
      hQ0 C (invDeg C h) hα hRh
    rw [← sum_T_eq_prod_quantum (C.d i : ℤ) n d (hc _ _), Finset.sum_smul]
    exact (hcl 0).trans (Finset.sum_congr rfl fun j _ => (hT _ _ (by ring)).symm)
  · obtain ⟨ι, _, d, hc, hcl, -⟩ := exists_classOfShiftedIdem_divHom_single_down i n lam mu hw
      Q hR hQ0 C (invDeg C h) hα hRh
    rw [← sum_T_eq_prod_quantum (C.d i : ℤ) n d (hc _ _), Finset.sum_smul]
    exact (hcl 0).trans (Finset.sum_congr rfl fun j _ => (hT _ _ (by ring)).symm)

/-- With the opposite grading shift of the image of Rouquier's idempotent, the `n`-th power of a
letter `i` is `T ^ (n (n - 1) d_i) [n]_i !` times the class of that image. -/
theorem gradedDivClass_replicate_opposite (e : ℤˣ) (i : I) (n : ℕ) (lam mu : X)
    (hw' : lam + Udot.wtDiv α (List.replicate n (e, i, 1)) = mu)
    (hw : lam + Udot.wtDiv α [(e, i, n)] = mu) :
    letI := A.grading k α h Q C hα hQ0 hQ
    A.gradedDivClass k α h Q C hα hQ0 hQ (List.replicate n (e, i, 1)) lam mu hw' =
      (LaurentPolynomial.T ((n : ℤ) * (n - 1) * C.d i) *
          qFactorial ((LaurentPolynomial.isUnit_T 1).unit ^ C.d i : (LaurentPolynomial ℤ)ˣ) n) •
        SplitGrothendieck.classOfShiftedIdem (A.word k α h Q [(e, i, n)] lam mu hw)
          (-A.divPowShift C [(e, i, n)]) (A.divIdem k α h Q [(e, i, n)] lam mu hw)
          (A.divIdem_comp_self k α h Q hQ0 [(e, i, n)] lam mu hw)
          (A.divIdem_mem_deg k α h Q C hα hQ0 hQ [(e, i, n)] lam mu hw) := by
  let _ := A.grading k α h Q C hα hQ0 hQ
  have h2 : (2 : ℤ) * (n.choose 2 : ℕ) = n * (n - 1) := by
    rcases n with _ | n
    · simp
    · rw [Nat.choose_two_right]
      have h4 := Nat.div_mul_cancel (Nat.even_mul_pred_self (n + 1)).two_dvd
      rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_mul, mul_comm 2, h4]
      push_cast
      simp
  rw [gradedDivClass_replicate k α h Q C hα hQ0 hQ e i n lam mu hw' hw, mul_comm, mul_smul]
  refine congrArg _ (Eq.trans ?_
    (SplitGrothendieck.T_smul_classOfShiftedIdem (B := A k α h Q) _ _ _ _ _ _).symm)
  refine SplitGrothendieck.classOfShiftedIdem_congr (B := A k α h Q) _ ?_ rfl _ _ _ _
  simp only [A.divPowShift, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [← h2]
  ring

end Checks
