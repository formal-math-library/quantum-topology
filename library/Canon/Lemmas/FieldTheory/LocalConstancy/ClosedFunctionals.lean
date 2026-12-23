/-
Closed functionals that are exact for want of ghosts, and closed observables.
-/
import Canon.Lemmas.FieldTheory.BV.CESquare
import Canon.Lemmas.FieldTheory.BV.EllipticRetraction.Globalise
import Canon.Lemmas.FieldTheory.BV.Quantum.TwoPoint
import Canon.Lemmas.FieldTheory.LocalConstancy.CELeading
import Canon.Lemmas.FieldTheory.LocalConstancy.Homogeneous
import Canon.Lemmas.FieldTheory.LocalConstancy.ProductForms

/-!
# Closed functionals of large degree

Let the fields have degree at least `-1`, and let a homotopy of the linear operator make those of
degree `-1` constant.  A symmetric functional is alternating in the constants, so when its degree
is larger than their number it vanishes on arrays that are constant in degree `-1`, and if closed it
is exact.  Then closed coefficients of one degree less begin closed observables.

## Main results

* `BVTheory.koszulSign_swap_of_eq`: the sign of the exchange of two equal odd letters.
* `BVTheory.exists_opDerivationSmooth_eq`: closed functionals of large degree are exact.
* `BVTheory.LInfinityTheory.exists_ceDifferential_eq_zero`: closed observables with a given
  coefficient.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace BVTheory

section Sign

universe u

variable {n k : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M}

/-- The exchange of two equal letters of odd degree has sign `-1`. -/
theorem koszulSign_swap_of_eq {α : Fin k → Fin E.size} {i j : Fin k} (hij : i ≠ j)
    (h : α i = α j) (hodd : Odd (E.degree (α i))) : koszulSign (Equiv.swap i j) α = -1 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = 2 + m := ⟨k - 2, by
    have := i.2
    have := j.2
    have : (i : ℕ) ≠ j := fun e => hij (Fin.ext e)
    omega⟩
  let a : Fin (2 + m) := Fin.castAdd m 0
  let b : Fin (2 + m) := Fin.castAdd m 1
  have hab : a ≠ b := fun e => by simp [a, b, Fin.ext_iff] at e
  let σ : Equiv.Perm (Fin (2 + m)) := Equiv.swap a i * Equiv.swap b (Equiv.swap a i j)
  have hja : Equiv.swap a i j ≠ a := fun e => hij (by
    have := congrArg (Equiv.swap a i) e
    rw [Equiv.swap_apply_self, Equiv.swap_apply_left] at this
    exact this.symm)
  have hσa : σ a = i := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hab hja.symm, Equiv.swap_apply_left]
  have hσb : σ b = j := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_self]
  have hα : α ∘ Equiv.swap i j = α := funext fun l => by
    rcases eq_or_ne l i with rfl | hl
    · simp [h]
    · rcases eq_or_ne l j with rfl | hl'
      · simp [h]
      · simp [Equiv.swap_apply_of_ne_of_ne hl hl']
  have e1 : Equiv.swap i j * σ = σ * Equiv.swap a b := by
    rw [Equiv.mul_swap_eq_swap_mul, hσa, hσb]
  have e2 := congrArg (fun π => koszulSign π α) e1
  simp only [koszulSign_mul, hα] at e2
  have hne : koszulSign σ α ≠ 0 := by
    rw [koszulSign_eq_zpow]
    exact zpow_ne_zero _ (by norm_num)
  rw [mul_comm] at e2
  rw [mul_left_cancel₀ hne e2]
  have e3 : Equiv.swap a b = blockPerm (Equiv.swap (0 : Fin 2) 1) (1 : Equiv.Perm (Fin m)) :=
    Equiv.ext fun l => Fin.addCases (fun l => by
      rw [blockPerm_castAdd]
      fin_cases l <;> simp [a, b]) (fun l => by
      have h0 : Fin.natAdd 2 l ≠ a := fun e => by
        have := congrArg Fin.val e
        simp [a] at this
      have h1 : Fin.natAdd 2 l ≠ b := fun e => by
        have := congrArg Fin.val e
        simp only [b, Fin.val_natAdd, Fin.val_castAdd, Fin.val_one] at this
        omega
      rw [blockPerm_natAdd, Equiv.Perm.one_apply, Equiv.swap_apply_of_ne_of_ne h0 h1]) l
  have e4 : α ∘ σ = Fin.append (fun l => α (σ (Fin.castAdd m l))) fun l => α (σ (Fin.natAdd 2 l)) :=
    funext fun l => Fin.addCases (fun l => by simp) (fun l => by simp) l
  rw [e3, e4, koszulSign_blockPerm, koszulSign_one, mul_one, koszulSign_swap_two]
  have ha : α (σ (Fin.castAdd m 0)) = α i := congrArg α hσa
  have hb : α (σ (Fin.castAdd m 1)) = α i := (congrArg α hσb).trans h.symm
  rw [ha, hb]
  exact (hodd.mul hodd).neg_one_zpow

end Sign

section Slots

variable {n k : ℕ} {E : FieldBundle n (EuclideanSpace ℝ (Fin n))} {Q H : FieldOp E}
  {U : Set (EuclideanSpace ℝ (Fin n))} {q : ℤ} {F : Functional E k}

/-- In the `j`-th place the components of an array with a letter of degree `-1` there are constant
over `U`. -/
def IsConstantAt (U : Set (EuclideanSpace ℝ (Fin n))) (j : Fin k) (s : Kernel E k) : Prop :=
  ∀ x α, E.degree (α j) = -1 → x j ∈ U → ∀ y ∈ U, s (update x j y) α = s x α

/-- A map in one place with constant values in degree `-1` makes arrays constant there, and keeps
those that are constant in other places. -/
theorem IsConstantAt.applyAt {R : FieldOp E}
    (hR : ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → ∀ a, E.degree a = -1 →
      ∀ x ∈ U, ∀ y ∈ U, R u x a = R u y a)
    {w : Kernel E k} (hw : IsSmoothKernel w) {i j : Fin k} (h : j = i ∨ IsConstantAt U j w) :
    IsConstantAt U j (BVTheory.applyAt 0 R i w) := by
  intro x α hα hx y hy
  simp only [applyAt_eq, zero_mul, zpow_zero, one_mul]
  rcases eq_or_ne j i with rfl | hij
  · have e : slotField j (update x j y) α w = slotField j x α w := by
      funext z c
      simp [slotField]
    rw [e, update_self]
    exact hR _ (hw.contMDiff_slotField j x α) _ hα _ hy _ hx
  · have hw' := h.resolve_left hij
    have e : slotField i (update x j y) α w = slotField i x α w := by
      funext z c
      simp only [slotField]
      rw [update_comm hij]
      exact hw' _ _ (by rwa [update_of_ne hij]) (by rwa [update_of_ne hij]) y hy
    rw [e, update_of_ne hij.symm]

/-- **A homotopy in some places of a closed functional.** Up to the derivation of a functional the
values are those at arrays that are constant in degree `-1` in these places. -/
theorem exists_add_opDerivationSmooth_apply (hQ : IsFieldOperator 1 Q)
    (hQ2 : ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → Q (Q u) = 0)
    (hH : IsProperFieldMap H) (hH' : IsHomogeneousFieldMap (-1) H) (hU : IsOpen U)
    (hHU : KeepsCompactsIn H U)
    (hR : ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → ∀ a, E.degree a = -1 →
      ∀ x ∈ U, ∀ y ∈ U, homotopyRemainder Q H u x a = homotopyRemainder Q H u y a)
    (hF : F ∈ slotTerms E (fun _ : Fin k => U) q) (hQF : opDerivationSmooth Q F = 0)
    (S : Finset (Fin k)) :
    ∃ G ∈ slotTerms E (fun _ : Fin k => U) (q - 1), ∀ w, IsSmoothKernel w →
      ∃ s, IsSmoothKernel s ∧ (F + opDerivationSmooth Q G) w = F s ∧
        ∀ j, j ∈ S ∨ IsConstantAt U j w → IsConstantAt U j s := by
  classical
  have hRp : IsProperFieldMap (homotopyRemainder Q H) := by
    rw [homotopyRemainder_eq]
    exact (isProperFieldMap_mul_projectField contMDiff_const).add
      (((hQ.isProperFieldMap.comp hH).const_smul _).add
        ((hH.comp hQ.isProperFieldMap).const_smul _))
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨0, zero_mem _, fun w hw => ⟨w, hw, by simp, fun j h => h.resolve_left (by simp)⟩⟩
  | @insert i S hi ih =>
    obtain ⟨G, hG, h⟩ := ih
    set F' := F + opDerivationSmooth Q G with hF'
    have hF'm : F' ∈ slotTerms E (fun _ : Fin k => U) q :=
      add_mem hF (hQ.opDerivationSmooth_mem_slotTerms hG (by omega))
    have hQF' : opDerivationSmooth Q F' = 0 := by
      rw [hF', map_add, hQF, zero_add, opDerivationSmooth_opDerivationSmooth hQ hQ2 hG.1 hG.2.1]
    refine ⟨G + slotDerivation H i F', add_mem hG (slotDerivation_mem' hH hH' hU hHU i hF'm
      (by omega)), fun w hw => ?_⟩
    have e := add_slotDerivation_homotopy hQ hH hH' i hF'm.1 hF'm.2.1
    have h0 : slotDerivation H i (opDerivationSmooth Q F') = 0 := by
      rw [hQF']
      funext v
      simp [slotDerivation]
    rw [h0, add_zero] at e
    obtain ⟨s, hs, hFs, hc⟩ := h _ (hRp.isSmoothKernel_applyAt 0 i hw)
    refine ⟨s, hs, ?_, fun j hj => hc j ?_⟩
    · rw [map_add, ← add_assoc, ← hF', e, slotMap_apply _ _ i F' hw, hFs]
    · rcases hj with hj | hj
      · rcases Finset.mem_insert.1 hj with rfl | hj
        · exact .inr (IsConstantAt.applyAt hR hw (.inl rfl))
        · exact .inl hj
      · exact .inr (IsConstantAt.applyAt hR hw (.inr hj))

/-- **A symmetric functional on constants of degree `-1`**, of degree larger than their number,
vanishes. -/
theorem apply_eq_zero_of_isConstantAt (hF : F ∈ observableTerms E k U q) (hU : IsOpen U)
    (hlow : ∀ a, -1 ≤ E.degree a)
    (hcard : ((Finset.univ.filter fun a => E.degree a = -1).card : ℤ) < q) {s : Kernel E k}
    (hs : IsSmoothKernel s) (hc : ∀ j, IsConstantAt U j s) : F s = 0 := by
  classical
  have hFc := hF.2.1.isCompact_distSupport
  let t : (Fin k → Fin E.size) → Kernel E k := fun α x β => if β = α then s x β else 0
  have ht : ∀ α, IsSmoothKernel (t α) := fun α => contMDiff_pi_space.2 fun β => by
    by_cases h : β = α
    · simpa [t, h] using contMDiff_pi_space.1 hs α
    · simpa [t, h] using contMDiff_const
  have hsum : s = ∑ α, t α := by
    funext x β
    simp [t, Finset.sum_apply]
  rw [hsum, hF.1.map_sum hFc _ fun α _ => ht α]
  refine Finset.sum_eq_zero fun α _ => ?_
  by_cases hα : E.wordDegree α + q = 0
  · -- two letters of degree `-1` agree
    let P := Finset.univ.filter fun i => E.degree (α i) = -1
    have hP : q ≤ P.card := by
      have h1 : ∀ i, -(if E.degree (α i) = -1 then 1 else 0 : ℤ) ≤ E.degree (α i) := fun i => by
        have := hlow (α i)
        split_ifs with h
        · omega
        · omega
      have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i
      rw [Finset.sum_neg_distrib, Finset.sum_boole] at h2
      have h3 : E.wordDegree α = ∑ i, E.degree (α i) := rfl
      have h4 : (P.card : ℤ) = (Finset.univ.filter fun i => E.degree (α i) = -1).card := rfl
      omega
    obtain ⟨i, hi, j, hj, hij, h⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (t := Finset.univ.filter fun a => E.degree a = -1) (s := P) (f := α) (by omega)
      fun i hi => by simpa [P] using hi
    have hi' : E.degree (α i) = -1 := (Finset.mem_filter.1 hi).2
    have hj' : E.degree (α j) = -1 := (Finset.mem_filter.1 hj).2
    have hα' : α ∘ Equiv.swap i j = α := funext fun l => by
      rcases eq_or_ne l i with rfl | hl
      · simp [h]
      · rcases eq_or_ne l j with rfl | hl'
        · simp [h]
        · simp [Equiv.swap_apply_of_ne_of_ne hl hl']
    have e := hF.2.2.1.apply_reindex hF.1 hFc (Equiv.swap i j) (ht α)
    have e' : F (reindex (Equiv.swap i j) (t α)) = F ((-1 : ℝ) • t α) := by
      refine hF.1.apply_congr hFc ((ht α).reindex _) ((ht α).const_smul _) fun x hx => ?_
      obtain ⟨C, hCU, -, hC⟩ := hF.2.1
      have hev : ∀ l : Fin k, ∀ᶠ z in 𝓝 x, z l ∈ U := fun l =>
        ((continuous_apply l).tendsto x).eventually (hU.mem_nhds (hCU (hC hx l trivial)))
      filter_upwards [hev i, hev j] with z hzi hzj
      funext β
      show koszulSign _ β * (if β ∘ Equiv.swap i j = α then s (z ∘ Equiv.swap i j)
        (β ∘ Equiv.swap i j) else 0) = -1 * if β = α then s z β else 0
      by_cases hβ : β = α
      · subst hβ
        rw [if_pos hα', if_pos rfl, koszulSign_swap_of_eq hij h (by rw [hi']; exact odd_one.neg),
          hα']
        have e1 : z ∘ Equiv.swap i j = update (update z i (z j)) j (z i) := funext fun l => by
          rcases eq_or_ne l j with rfl | hl
          · simp
          · rcases eq_or_ne l i with rfl | hl'
            · simp [hl]
            · simp [Equiv.swap_apply_of_ne_of_ne hl' hl, hl, hl']
        rw [e1, hc j _ _ hj' (by rwa [update_of_ne hij.symm]) _ hzi, hc i _ _ hi' hzi _ hzj]
      · rw [if_neg hβ, if_neg fun h' => hβ (by
          have := congrArg (· ∘ Equiv.swap i j) h'
          simp only [comp_assoc, hα'] at this
          simpa [← Equiv.Perm.coe_mul] using this)]
        simp
    rw [e', hF.1.map_smul _ _ ((isAdmissible_iff hFc).2 (ht α))] at e
    linarith
  · refine hF.2.2.2.apply_eq_zero hF.1 hFc (ht α) fun x β hβ => if_neg ?_
    rintro rfl
    exact hα hβ

/-- **Closed functionals of large degree are exact** when the fields of degree `-1` have a homotopy
to constants: a symmetric functional is odd in the constants, and there are fewer of them than the
degree. -/
theorem exists_opDerivationSmooth_eq (hQ : IsFieldOperator 1 Q)
    (hQ2 : ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → Q (Q u) = 0)
    (hH : IsProperFieldMap H) (hH' : IsHomogeneousFieldMap (-1) H) (hU : IsOpen U)
    (hHU : KeepsCompactsIn H U)
    (hR : ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → ∀ a, E.degree a = -1 →
      ∀ x ∈ U, ∀ y ∈ U, homotopyRemainder Q H u x a = homotopyRemainder Q H u y a)
    (hlow : ∀ a, -1 ≤ E.degree a)
    (hcard : ((Finset.univ.filter fun a => E.degree a = -1).card : ℤ) < q)
    (hF : F ∈ observableTerms E k U q) (hQF : opDerivationSmooth Q F = 0) :
    ∃ P ∈ observableTerms E k U (q - 1), opDerivationSmooth Q P = F := by
  have hFs := observableTerms_le_slotTerms hF
  obtain ⟨G, hG, h⟩ := exists_add_opDerivationSmooth_apply hQ hQ2 hH hH' hU hHU hR hFs hQF
    Finset.univ
  have e : opDerivationSmooth Q G = -F := by
    rw [eq_neg_iff_add_eq_zero, add_comm]
    funext w
    by_cases hw : IsSmoothKernel w
    · obtain ⟨s, hs, hFs, hc⟩ := h w hw
      rw [hFs]
      exact apply_eq_zero_of_isConstantAt hF hU hlow hcard hs fun j =>
        hc j (.inl (Finset.mem_univ j))
    · have hm := add_mem hFs (hQ.opDerivationSmooth_mem_slotTerms hG (by omega))
      exact hm.1.apply_of_not_isAdmissible w fun ha => hw ha.1
  refine ⟨-symmetrise G, neg_mem (mem_observableTerms_of_slotTerms (symmetrise_mem hG)
    (isSymmetric_symmetrise G)), ?_⟩
  rw [map_neg, opDerivationSmooth_symmetrise hQ, e]
  have := symmetrise_sub (0 : Functional E k) F
  rw [zero_sub] at this
  rw [this, symmetrise_eq_self hFs hF.2.2.1]
  have h0 : symmetrise (0 : Functional E k) = 0 :=
    symmetrise_eq_self (U := U) (q := q) (zero_mem _) fun _ _ _ => rfl
  rw [h0, zero_sub, neg_neg]

end Slots

section Closed

open MeasureTheory

variable {n : ℕ} (T : LInfinityTheory n (EuclideanSpace ℝ (Fin n)))
  {U : Set (EuclideanSpace ℝ (Fin n))} {q : ℤ}

/-- **A closed coefficient begins a closed observable** when the closed coefficients of the next
degree are exact. -/
theorem LInfinityTheory.exists_ceDifferential_eq_zero
    (hex : ∀ (k : ℕ) (F : Functional T.bundle k), F ∈ observableTerms T.bundle k U (q + 1) →
      opDerivationSmooth (T.bracket 1).toFieldOp F = 0 →
        ∃ P ∈ observableTerms T.bundle k U q, opDerivationSmooth (T.bracket 1).toFieldOp P = F)
    {m : ℕ} {F : Functional T.bundle m} (hF : F ∈ observableTerms T.bundle m U q)
    (hQF : opDerivationSmooth (T.bracket 1).toFieldOp F = 0) :
    ∃ O, IsClassicalObservable U q O ∧ T.ceDifferential O = 0 ∧ O m = F := by
  classical
  have hsub : ∀ A A' : Jet T.bundle,
      T.ceDifferential (A - A') = T.ceDifferential A - T.ceDifferential A' := fun A A' => by
    rw [eq_sub_iff_add_eq, ← T.ceDifferential_add, sub_add_cancel]
  let Inv : ℕ → Jet T.bundle → Prop := fun j O => IsClassicalObservable U q O ∧
    (∀ i, m + j < i → O i = 0) ∧ ∀ i ≤ m + j, T.ceDifferential O i = 0
  have hzero : Inv 0 (Pi.single m F) := by
    have h := isClassicalObservable_single hF
    have hb : ∀ i < m, (Pi.single m F : Jet T.bundle) i = 0 := fun i hi =>
      Pi.single_eq_of_ne hi.ne F
    refine ⟨h, fun i hi => Pi.single_eq_of_ne (by omega) F, fun i hi => ?_⟩
    rcases eq_or_lt_of_le hi with rfl | hlt
    · rw [add_zero] at *
      rw [T.ceDifferential_leading h hb, Pi.single_eq_same, hQF]
    · exact T.ceDifferential_eq_zero h hb (by omega)
  have hstep : ∀ j O, Inv j O → ∃ P, Inv (j + 1) (O - Pi.single (m + j + 1) P) := by
    rintro j O ⟨hO, hO0, hd⟩
    have hdO := T.ceDifferential_mem hO
    obtain ⟨P, hP, hPe⟩ := hex _ (T.ceDifferential O (m + j + 1)) (hdO.coeff _) (by
      rw [← T.ceDifferential_leading hdO fun i hi => hd i (by omega),
        T.ceDifferential_ceDifferential hO]
      rfl)
    have hs := isClassicalObservable_single hP
    have hb : ∀ i < m + j + 1, (Pi.single (m + j + 1) P : Jet T.bundle) i = 0 := fun i hi =>
      Pi.single_eq_of_ne hi.ne P
    refine ⟨P, isClassicalObservable_of_coeff fun i => sub_mem (hO.coeff i) (hs.coeff i),
      fun i hi => ?_, fun i hi => ?_⟩
    · rw [Pi.sub_apply, hO0 i (by omega), Pi.single_eq_of_ne (by omega), sub_zero]
    · rw [hsub, Pi.sub_apply]
      rcases eq_or_lt_of_le hi with rfl | hlt
      · rw [← add_assoc, T.ceDifferential_leading hs hb, Pi.single_eq_same, hPe, sub_self]
      · rw [hd i (by omega), T.ceDifferential_eq_zero hs hb (by omega), sub_zero]
  choose! P hP using hstep
  let seq : ℕ → Jet T.bundle := fun j =>
    Nat.rec (Pi.single m F) (fun j O => O - Pi.single (m + j + 1) (P j O)) j
  have hseq : ∀ j, Inv j (seq j) := fun j => by
    induction j with
    | zero => exact hzero
    | succ j ih => exact hP j _ ih
  have hst : ∀ i j j', i ≤ m + j → j ≤ j' → seq j' i = seq j i := fun i j j' hi hj => by
    induction j', hj using Nat.le_induction with
    | base => rfl
    | succ j' hj ih =>
      rw [← ih]
      show (seq j' - Pi.single (m + j' + 1) (P j' (seq j')) : Jet T.bundle) i = seq j' i
      rw [Pi.sub_apply, Pi.single_eq_of_ne (by omega), sub_zero]
  let O : Jet T.bundle := fun i => seq i i
  refine ⟨O, isClassicalObservable_of_coeff fun i => (hseq i).1.coeff i, funext fun i => ?_, ?_⟩
  · rw [T.ceDifferential_congr (m := i) (A := O) (B := seq (i + 1)) fun l hl =>
      (hst l l (i + 1) (by omega) hl).symm]
    exact (hseq (i + 1)).2.2 i (by omega)
  · exact (hst m 0 m (by omega) (by omega)).trans (Pi.single_eq_same m F)

end Closed

end BVTheory
