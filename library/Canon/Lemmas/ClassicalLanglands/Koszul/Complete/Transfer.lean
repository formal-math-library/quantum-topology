/-
Koszul complexes of modules with good filtrations.
-/
import Canon.Lemmas.ClassicalLanglands.Koszul.Complete.Completion
import Canon.Lemmas.ClassicalLanglands.Koszul.Complete.Exact
import Canon.Lemmas.ClassicalLanglands.Koszul.Complete.Multiples
import Canon.Lemmas.ClassicalLanglands.Koszul.FiniteAt

/-!
# Koszul complexes of modules with good filtrations

The completion of a module with a good filtration has a Koszul complex in one degree. So has the
module, if the Koszul complex is exact, with bounds, in the low degrees of the filtration.

## Main result

* `Koszul.IsGood.isExactAt`
-/

open MvPolynomial

namespace Koszul

variable {n : ℕ} {M : Type*} [AddCommGroup M] {β : Fin n → ℤ} {K : ℤ → AddSubgroup M}

/-- **The Koszul complex of a module with a good filtration** lives in one degree if it is exact in
low degrees of the filtration. Its cohomology there is finitely generated over the coefficients. -/
theorem IsGood.isExactAt {A : Type*} [CommRing A] [IsNoetherianRing A] [Algebra ℚ A]
    [Module A M] [Module (MvPolynomial (Fin n) A) M] [IsScalarTower A (MvPolynomial (Fin n) A) M]
    {H : Finset (Fin n)} {D u : Fin n → Module.End A M} {δ : Fin n → ℤ} (hK : IsGood A β K)
    (hβ : ∀ i, i ∈ H ↔ 0 < β i) (hδ : ∀ i ∈ H, δ i < 0)
    (hD : ∀ i j x, D i ((X j : MvPolynomial (Fin n) A) • x) =
      (X j : MvPolynomial (Fin n) A) • D i x + if i = j then x else 0)
    (hDD : ∀ i ∈ H, ∀ j ∈ H, Commute (D i) (D j))
    (hDK : ∀ i m, ∀ x ∈ K m, D i x ∈ K (m + δ i))
    (huH : ∀ i ∈ H, u i = D i) (hu : ∀ i ∉ H, ∀ x, u i x = (X i : MvPolynomial (Fin n) A) • x)
    (hlow : ∃ c m₀ : ℤ, ∀ m ≤ m₀, ∀ a : Finset (Fin n) → M, (∀ t, a t ∈ K m) → deriv u a = 0 →
      ∃ b : Finset (Fin n) → M, (∀ t, b t ∈ K (m + c)) ∧ deriv u b = a) :
    (∀ p ≠ Hᶜ.card, IsExactAt u Finset.univ p) ∧
      (IsExactAt u Finset.univ Hᶜ.card → ∀ m x, x ∈ K m) ∧
        IsFiniteAt (fun (r : A) x => r • x) u Finset.univ Hᶜ.card := by
  classical
  obtain ⟨c, m₀, hlow⟩ := hlow
  obtain ⟨L, _, _, _, _, K', g, D', hK', hgK, hgL, hDg, hDK', hD', hDD'⟩ :=
    hK.exists_completion D hD hDK
  let u' (i : Fin n) : Module.End A L := if i ∈ H then D' i else
    (LinearMap.lsmul (MvPolynomial (Fin n) A) L (X i)).restrictScalars A
  have huH' (i : Fin n) (hi : i ∈ H) : u' i = D' i := if_pos hi
  have hu' (i : Fin n) (hi : i ∉ H) (y : L) : u' i y = (X i : MvPolynomial (Fin n) A) • y :=
    LinearMap.congr_fun (if_neg hi) y
  have hug (i : Fin n) (x : M) : u' i (g x) = g (u i x) := by
    by_cases hi : i ∈ H
    · rw [huH' i hi, huH i hi, hDg]
    · rw [hu' i hi, hu i hi, map_smul]
  have hc (i j : Fin n) : Commute (u i) (u j) := by
    have h1 (i : Fin n) (hi : i ∈ H) (j : Fin n) (hj : j ∉ H) : Commute (u i) (u j) := by
      refine LinearMap.ext fun x => ?_
      rw [Module.End.mul_apply, Module.End.mul_apply, hu j hj, hu j hj, huH i hi, hD, if_neg,
        add_zero]
      rintro rfl
      exact hj hi
    by_cases hi : i ∈ H <;> by_cases hj : j ∈ H
    · rw [huH i hi, huH j hj]
      exact hDD i hi j hj
    · exact h1 i hi j hj
    · exact (h1 j hj i hi).symm
    · refine LinearMap.ext fun x => ?_
      rw [Module.End.mul_apply, Module.End.mul_apply, hu i hi, hu i hi, hu j hj, hu j hj, smul_comm]
  have huK' (i : Fin n) {m : ℤ} {y : L} (hy : y ∈ K' m) : u' i y ∈ K' m := by
    by_cases hi : i ∈ H
    · rw [huH' i hi]
      exact hK'.monotone (by linarith [hδ i hi]) (hDK' i m y hy)
    · rw [hu' i hi]
      exact hK'.monotone (by linarith [not_lt.1 (mt (hβ i).2 hi)]) (hK'.X_smul_mem i hy)
  have hdg (a : Finset (Fin n) → M) (t : Finset (Fin n)) :
      deriv u' (fun t => g (a t)) t = g (deriv u a t) := by
    rw [deriv_apply, deriv_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hug, map_zsmul]
  have hdK {m : ℤ} {a : Finset (Fin n) → L} (ha : ∀ t, a t ∈ K' m) (t : Finset (Fin n)) :
      deriv u' a t ∈ K' m := by
    rw [deriv_apply]
    exact sum_mem fun i _ => zsmul_mem (huK' i (ha _)) _
  obtain ⟨h1, ⟨m₁, hm₁⟩, h2, N, hN, hN'⟩ := hK'.isExactAt hβ hD'
    (fun i hi j hj => hDD' i j (hDD i hi j hj))
    (fun i hi m y hy => hK'.monotone (by linarith [hδ i hi]) (hDK' i m y hy)) huH' hu'
  have h3 {a : Finset (Fin n) → M} (ha : ∀ t ⊆ Finset.univ, deriv u a t = 0)
      (h : ∃ b, ∀ t ⊆ Finset.univ, deriv u' b t = g (a t)) :
      ∃ b, ∀ t ⊆ Finset.univ, deriv u b t = a t := by
    obtain ⟨b, hb⟩ := h
    choose e he using fun t => hgL m₀ (b t)
    obtain ⟨b', -, hb'⟩ := hlow m₀ le_rfl (a - deriv u e) (fun t => (hgK m₀ _).1 (by
      have h3 := hdK he t
      rw [show (fun t => b t - g (e t)) = b - fun t => g (e t) from rfl, map_sub, Pi.sub_apply,
        hb t (Finset.subset_univ t), hdg, ← map_sub] at h3
      exact h3)) (by
        rw [map_sub, deriv_deriv hc, sub_zero]
        exact funext fun t => ha t (Finset.subset_univ t))
    exact ⟨b' + e, fun t _ => by rw [map_add, hb', sub_add_cancel]⟩
  refine ⟨fun p hp a ha ha0 => h3 ha0 (h1 p hp _ (fun t ht h => by rw [ha t ht h, map_zero])
    fun t ht => by rw [hdg, ha0 t ht, map_zero]), fun h m x => ?_, isFiniteAt_of_coFG (t₀ := Hᶜ)
      (.ker (N.mkQ ∘ₗ g.restrictScalars A)) fun a ha ha0 h => h3 ha0 ?_⟩
  rotate_left
  · exact (hN' (fun t => g (a t)) (fun t ht => by rw [ha t (Finset.subset_univ t) ht, map_zero])
      (funext fun t => by rw [hdg, ha0 t (Finset.subset_univ t), map_zero]; rfl)
        ((Submodule.Quotient.mk_eq_zero N).1 h)).imp fun c hc t _ => congrFun hc t
  have h3 : IsExactAt u' Finset.univ Hᶜ.card := fun a ha ha0 => by
    let N := min m₀ (min m₁ (m₁ - c))
    choose e₀ he₀ using fun t => hgL N (a t)
    let e (t : Finset (Fin n)) : M := if t.card = Hᶜ.card then e₀ t else 0
    have he (t : Finset (Fin n)) : a t - g (e t) ∈ K' N := by
      by_cases ht : t.card = Hᶜ.card
      · rw [show e t = e₀ t from if_pos ht]
        exact he₀ t
      · rw [show e t = 0 from if_neg ht, ha t (Finset.subset_univ t) ht, map_zero, sub_zero]
        exact zero_mem _
    have hde (t : Finset (Fin n)) : deriv u e t ∈ K N := (hgK N _).1 (by
      have h4 := hdK he t
      rw [show (fun t => a t - g (e t)) = a - fun t => g (e t) from rfl, map_sub, Pi.sub_apply,
        ha0 t (Finset.subset_univ t), hdg, zero_sub, neg_mem_iff] at h4
      exact h4)
    obtain ⟨b, hb, hbe⟩ := hlow N (min_le_left _ _) (deriv u e) hde (deriv_deriv hc e)
    let b' (t : Finset (Fin n)) : M := if t.card = Hᶜ.card then b t else 0
    have hb' (t : Finset (Fin n)) : b' t ∈ K (N + c) := by
      by_cases ht : t.card = Hᶜ.card
      · rw [show b' t = b t from if_pos ht]
        exact hb t
      · rw [show b' t = 0 from if_neg ht]
        exact zero_mem _
    have hbe' : deriv u b' = deriv u e := funext fun t => by
      by_cases ht : t.card = Hᶜ.card + 1
      · rw [← hbe, deriv_apply, deriv_apply]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [show b' (t.erase i) = b (t.erase i) from if_pos (by
          rw [Finset.card_erase_of_mem hi, ht, Nat.add_sub_cancel])]
      · rw [deriv_apply, deriv_apply]
        refine Finset.sum_congr rfl fun i hi => ?_
        have h4 : (t.erase i).card ≠ Hᶜ.card := fun h4 => ht (by
          rw [← h4, Finset.card_erase_add_one hi])
        rw [show b' (t.erase i) = 0 from if_neg h4, show e (t.erase i) = 0 from if_neg h4]
    obtain ⟨c₀, hc₀⟩ := h (e - b') (fun t _ ht => by
      rw [Pi.sub_apply, show b' t = 0 from if_neg ht, show e t = 0 from if_neg ht, sub_zero])
      fun t _ => by rw [map_sub, hbe', sub_self, Pi.zero_apply]
    obtain ⟨c₁, hc₁⟩ := hm₁ (fun t => a t - g (e t) + g (b' t)) (fun t => add_mem
      (hK'.monotone ((min_le_right _ _).trans (min_le_left _ _)) (he t))
      (hK'.monotone (by
        have : N ≤ m₁ - c := (min_le_right _ _).trans (min_le_right _ _)
        linarith) ((hgK _ _).2 (hb' t)))) (funext fun t => by
        rw [show (fun t => a t - g (e t) + g (b' t)) = a - (fun t => g (e t)) + fun t => g (b' t)
          from rfl, map_add, map_sub, Pi.add_apply, Pi.sub_apply, hdg, hdg, hbe',
          ha0 t (Finset.subset_univ t), sub_add_cancel, Pi.zero_apply])
    refine ⟨c₁ + fun t => g (c₀ t), fun t ht => ?_⟩
    rw [map_add, Pi.add_apply, hc₁, hdg, hc₀ t ht, Pi.sub_apply, map_sub, add_assoc, add_sub_cancel,
      sub_add_cancel]
  refine (hgK m x).1 (hK'.toIsGood.mem_of_forall_exists_sum (D := fun i => (D' i).toAddMonoidHom)
    hD' (fun i a y => ?_) (fun i => ⟨δ i, hDK' i⟩) (fun y => ?_) m (g x))
  · have h4 (y : L) : (C a : MvPolynomial (Fin n) A) • y = a • y := algebraMap_smul _ a y
    rw [h4, h4]
    exact map_smul (D' i) a y
  · obtain ⟨z, hz⟩ := h2 h3 y
    refine ⟨fun j => if j ∈ H then 0 else z j, ?_⟩
    rw [← hz, ← Finset.sum_subset (Finset.subset_univ Hᶜ) fun j _ hj =>
      (congrArg _ (if_pos (by simpa using hj))).trans (smul_zero _)]
    exact Finset.sum_congr rfl fun j hj => congrArg _ (if_neg (Finset.mem_compl.1 hj))

end Koszul
