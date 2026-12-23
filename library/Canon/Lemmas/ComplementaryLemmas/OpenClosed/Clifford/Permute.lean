/-
The amplitudes of a surface for two orders of its strings.
-/
import Canon.Lemmas.ComplementaryLemmas.OpenClosed.Clifford.Amplitude

/-!
# Another order of the strings

The states of the open strings are odd or even, and so a change of the order of the strings changes
an amplitude by the Koszul signs of their parities.

## Main definitions and results

* `ComplementaryLemmas.Clifford.relabel`: a kernel for another order of the strings.
* `ComplementaryLemmas.Clifford.koszulSign_add`: the Koszul sign and a change of one parity.
* `ComplementaryLemmas.Clifford.IsAmplitude.permIn`, `ComplementaryLemmas.Clifford.IsAmplitude.permOut`: the
  amplitudes for two orders.
-/

open Finset

noncomputable section

namespace ComplementaryLemmas.Clifford

open OpenClosedTopologicalFieldTheory OpenClosedBorderedSurface _root_.OpenClosedTFT

section Relabel

variable {I I' J J' : Type*} [Fintype I] [LinearOrder I] [Fintype I'] [LinearOrder I'] [Fintype J]
  [LinearOrder J] [Fintype J'] [LinearOrder J'] (e : I' ≃ I) (f : J' ≃ J)
  (κ : (I → ZMod 2) → ℂ) (μ : (J → ZMod 2) → ℂ)

/-- The function `κ` is the sign of a change of the order: it changes with a parity as the signs of
the multiplications do. -/
def IsOrderSign : Prop :=
  ∀ x i, κ (x + Pi.single (e i) 1) = sgn (after (e i) x + after i (x ∘ e)) * κ x

/-- A kernel for another order of the strings. -/
def relabel (K : Kernel I' J') : Kernel I J := fun z => κ z.1 * μ z.2 * K (z.1 ∘ e, z.2 ∘ f)

variable {e f κ μ}

omit [Fintype I] [Fintype I'] in
theorem single_comp (x : I → ZMod 2) (i : I') :
    (x + Pi.single (e i) 1) ∘ e = x ∘ e + Pi.single i 1 := by
  funext k
  simp only [Function.comp_apply, Pi.add_apply, Pi.single_apply, EmbeddingLike.apply_eq_iff_eq]

omit [Fintype J] [LinearOrder J] [Fintype J'] [LinearOrder J'] in
theorem actIn_relabel (h : IsOrderSign e κ) (i : I') (c : Bool) (K : Kernel I' J') :
    actIn (e i) c (relabel e f κ μ K) = relabel e f κ μ (actIn i c K) := by
  funext ⟨x, y⟩
  rw [actIn_apply, relabel, relabel, h, single_comp, actIn_apply, sgn_add, sgn_add, sgn_add]
  have h1 := sgn_mul_self (after (e i) x)
  simp only [Function.comp_apply]
  linear_combination (sgn (if c then 0 else x (e i)) * sgn (after i (x ∘ e)) * κ x * μ y *
    K (x ∘ e + Pi.single i 1, y ∘ f)) * h1

omit [Fintype I] [LinearOrder I] [Fintype I'] [LinearOrder I'] in
theorem actOut_relabel (h : IsOrderSign f μ) (j : J') (c : Bool) (K : Kernel I' J') :
    actOut (f j) c (relabel e f κ μ K) = relabel e f κ μ (actOut j c K) := by
  funext ⟨x, y⟩
  rw [actOut_apply, relabel, relabel, h, single_comp, actOut_apply, sgn_add, sgn_add, sgn_add]
  have h1 := sgn_mul_self (after (f j) y)
  simp only [Function.comp_apply]
  linear_combination (sgn (if c then 0 else y (f j) + 1) * sgn (after j (y ∘ f)) * κ x * μ y *
    K (x ∘ e, y ∘ f + Pi.single j 1)) * h1

theorem leave_relabel (h : IsOrderSign e κ) (h' : IsOrderSign f μ) (s : I' ⊕ J')
    (K : Kernel I' J') :
    leave (Sum.map e f s) (relabel e f κ μ K) = relabel e f κ μ (leave s K) := by
  rcases s with i | j
  · exact actIn_relabel h i true K
  · exact actOut_relabel h' j false K

theorem enter_relabel (h : IsOrderSign e κ) (h' : IsOrderSign f μ) (s : I' ⊕ J')
    (K : Kernel I' J') :
    enter (Sum.map e f s) (relabel e f κ μ K) = relabel e f κ μ (enter s K) := by
  rcases s with i | j
  · exact actIn_relabel h i false K
  · exact actOut_relabel h' j true K

theorem norm_relabel (h : ∀ x, κ x * κ x = 1) (h' : ∀ y, μ y * μ y = 1) (K : Kernel I' J') :
    norm (relabel e f κ μ K) = norm K := by
  rw [norm, norm, ← Equiv.sum_comp (Equiv.prodCongr (e.symm.arrowCongr (.refl (ZMod 2)))
    (f.symm.arrowCongr (.refl (ZMod 2)))) fun z => K z * K z]
  refine sum_congr rfl fun z _ => ?_
  change κ z.1 * μ z.2 * K (z.1 ∘ e, z.2 ∘ f) * (κ z.1 * μ z.2 * K (z.1 ∘ e, z.2 ∘ f)) =
    K (z.1 ∘ e, z.2 ∘ f) * K (z.1 ∘ e, z.2 ∘ f)
  linear_combination (μ z.2 * μ z.2 * K (z.1 ∘ e, z.2 ∘ f) * K (z.1 ∘ e, z.2 ∘ f)) * h z.1 +
    (K (z.1 ∘ e, z.2 ∘ f) * K (z.1 ∘ e, z.2 ∘ f)) * h' z.2

/-- Without a change of the order there is no sign. -/
theorem isOrderSign_refl : IsOrderSign (Equiv.refl J) fun _ => 1 := fun y j => by
  rw [Equiv.refl_apply, Equiv.coe_refl, Function.comp_id, add_self, sgn_zero, one_mul]

end Relabel

section Koszul

variable {m : ℕ}

theorem pow_val (c : ZMod 2) : (-1 : ℂ) ^ c.val = sgn c := by
  rcases eq_zero_or_one c with rfl | rfl
  · simp
  · simp [ZMod.val_one]

/-- The pairs of places whose order is reversed. -/
def reversed (σ : Equiv.Perm (Fin m)) : Finset (Fin m × Fin m) :=
  univ.filter fun p => p.1 < p.2 ∧ σ.symm p.2 < σ.symm p.1

theorem koszulSign_eq (σ : Equiv.Perm (Fin m)) (d : Fin m → ZMod 2) :
    koszulSign σ d = sgn (∑ p ∈ reversed σ, d p.1 * d p.2) :=
  (prod_congr rfl fun _ _ => pow_val _).trans (prod_sgn _ _)

/-- The Koszul sign and a change of one parity. -/
theorem koszulSign_add (σ : Equiv.Perm (Fin m)) (d : Fin m → ZMod 2) (i : Fin m) :
    koszulSign σ (d + Pi.single i 1) =
      sgn (∑ k with i < k, d k + ∑ k with σ.symm i < σ.symm k, d k) * koszulSign σ d := by
  rw [koszulSign_eq, koszulSign_eq, ← sgn_add]
  congr 1
  have h1 : ∀ p ∈ reversed σ, (d + Pi.single i 1 : Fin m → ZMod 2) p.1 *
      (d + Pi.single i 1 : Fin m → ZMod 2) p.2 =
      (if p.1 = i then d p.2 else 0) + (if p.2 = i then d p.1 else 0) + d p.1 * d p.2 := by
    intro p hp
    have h2 : p.1 ≠ p.2 := ((mem_filter.1 hp).2.1).ne
    simp only [Pi.add_apply, Pi.single_apply]
    by_cases h3 : p.1 = i
    · have h4 : p.2 ≠ i := fun h => h2 (h3.trans h.symm)
      simp only [h3, h4, if_true, if_false]
      ring
    · simp only [h3, if_false]
      split_ifs <;> ring
  rw [sum_congr rfl h1, sum_add_distrib, sum_add_distrib, reversed, sum_filter, sum_filter,
    sum_filter, sum_filter, sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type_right,
    sum_eq_single i (fun k _ hk => sum_eq_zero fun l _ => by simp [hk])
      (fun h => absurd (mem_univ i) h),
    sum_eq_single i (fun k _ hk => sum_eq_zero fun l _ => by simp [hk])
      (fun h => absurd (mem_univ i) h), ← sum_add_distrib, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rcases lt_trichotomy i k with h2 | rfl | h2
  · rcases (σ.symm.injective.ne h2.ne).lt_or_gt with h3 | h3 <;>
      simp [h2, h2.not_gt, h3, h3.not_gt, add_self]
  · simp
  · rcases (σ.symm.injective.ne h2.ne).lt_or_gt with h3 | h3 <;>
      simp [h2, h2.not_gt, h3, h3.not_gt]

variable {L : Type*} {a : Fin m → Option (L × L)}

/-- The parities of the open strings as parities of all strings: closed strings are even. -/
def extend (x : Open a → ZMod 2) (i : Fin m) : ZMod 2 :=
  if h : (a i).isSome then x ⟨i, h⟩ else 0

theorem extend_coe (x : Open a → ZMod 2) (i : Open a) : extend x i.1 = x i := dif_pos i.2

theorem extend_add_single (x : Open a → ZMod 2) (i : Open a) :
    extend (x + Pi.single i 1) = extend x + Pi.single i.1 1 := by
  funext k
  by_cases hk : (a k).isSome
  · rw [extend, dif_pos hk, Pi.add_apply, Pi.add_apply, extend, dif_pos hk, Pi.single_apply,
      Pi.single_apply]
    simp only [← Subtype.coe_inj]
  · have hki : k ≠ i.1 := fun h => hk (h ▸ i.2)
    rw [extend, dif_neg hk, Pi.add_apply, extend, dif_neg hk, Pi.single_eq_of_ne hki, add_zero]

/-- A sum over the open strings. -/
theorem sum_extend (P : Fin m → Prop) [DecidablePred P] (x : Open a → ZMod 2) :
    ∑ i with P i, extend x i = ∑ i : Open a with P i.1, x i := by
  have h1 : ∑ i : Open a with P i.1, x i = ∑ i : Open a, if P i.1 then extend x i.1 else 0 := by
    rw [sum_filter]
    exact sum_congr rfl fun i _ => by rw [extend_coe]
  rw [h1, sum_filter, ← sum_subtype (univ.filter fun i => (a i).isSome) (by simp)
    fun i => if P i then extend x i else 0]
  refine (sum_filter_of_ne fun i _ h => ?_).symm
  by_contra hi
  rw [extend, dif_neg hi, ite_self] at h
  exact h rfl

/-- The open strings in another order. -/
def permuteOpen (σ : Equiv.Perm (Fin m)) : Open (fun i => a (σ i)) ≃ Open a :=
  σ.subtypeEquiv fun _ => Iff.rfl

/-- The Koszul sign is the sign of a change of the order. -/
theorem isOrderSign_koszulSign (σ : Equiv.Perm (Fin m)) :
    IsOrderSign (permuteOpen (a := a) σ) fun x => koszulSign σ (extend x) := by
  intro x i
  have h1 : after i (x ∘ permuteOpen σ) = ∑ k : Open a with i.1 < σ.symm k.1, x k := by
    rw [after, sum_filter, sum_filter, ← Equiv.sum_comp (permuteOpen σ)
      fun k => if i.1 < σ.symm k.1 then x k else 0]
    refine sum_congr rfl fun k _ => ?_
    have h2 : σ.symm (permuteOpen σ k).1 = k.1 := σ.symm_apply_apply k.1
    rw [h2]
    rfl
  have h3 : σ.symm (permuteOpen σ i).1 = i.1 := σ.symm_apply_apply i.1
  change koszulSign σ (extend (x + Pi.single (permuteOpen σ i) 1)) = _
  rw [extend_add_single, koszulSign_add, sum_extend, sum_extend, h1, h3]
  rfl

theorem koszulSign_mul_self (σ : Equiv.Perm (Fin m)) (d : Fin m → ZMod 2) :
    koszulSign σ d * koszulSign σ d = 1 := by
  rw [koszulSign_eq, sgn_mul_self]

end Koszul

variable {L : Type*} {m n : ℕ} {a : Fin m → Option (L × L)} {b : Fin n → Option (L × L)}
  {S : OpenClosedBorderedSurface.{0} L} {inc : Fin m → Fin S.n} {out : Fin n → Fin S.n}

/-- The amplitudes of a surface for two orders of the incoming strings. -/
theorem IsAmplitude.permIn (σ : Equiv.Perm (Fin m)) {K : Kernel (Open fun i => a (σ i)) (Open b)}
    (hK : IsAmplitude S (fun i => inc (σ i)) out K) : IsAmplitude S inc out
      (relabel (permuteOpen σ) (.refl _) (fun x => koszulSign σ (extend x)) (fun _ => 1) K) := by
  refine ⟨fun s t hst => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨s, rfl⟩ := (Sum.map_surjective.2 ⟨(permuteOpen σ).surjective,
      (Equiv.refl (Open b)).surjective⟩) s
    obtain ⟨t, rfl⟩ := (Sum.map_surjective.2 ⟨(permuteOpen σ).surjective,
      (Equiv.refl (Open b)).surjective⟩) t
    rw [leave_relabel (isOrderSign_koszulSign σ) isOrderSign_refl,
      enter_relabel (isOrderSign_koszulSign σ) isOrderSign_refl, hK.leave_eq s t]
    rcases s with i | i <;> rcases t with j | j <;> exact hst
  · rw [hK.eq_zero h]
    exact funext fun _ => mul_zero _
  · rw [norm_relabel (fun x => koszulSign_mul_self σ _) fun _ => one_mul 1, hK.norm_eq h,
      Fintype.card_congr (permuteOpen σ)]

/-- The amplitudes of a surface for two orders of the outgoing strings. -/
theorem IsAmplitude.permOut (τ : Equiv.Perm (Fin n)) {K : Kernel (Open a) (Open fun j => b (τ j))}
    (hK : IsAmplitude S inc (fun j => out (τ j)) K) : IsAmplitude S inc out
      (relabel (.refl _) (permuteOpen τ) (fun _ => 1) (fun y => koszulSign τ (extend y)) K) := by
  refine ⟨fun s t hst => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨s, rfl⟩ := (Sum.map_surjective.2 ⟨(Equiv.refl (Open a)).surjective,
      (permuteOpen τ).surjective⟩) s
    obtain ⟨t, rfl⟩ := (Sum.map_surjective.2 ⟨(Equiv.refl (Open a)).surjective,
      (permuteOpen τ).surjective⟩) t
    rw [leave_relabel isOrderSign_refl (isOrderSign_koszulSign τ),
      enter_relabel isOrderSign_refl (isOrderSign_koszulSign τ), hK.leave_eq s t]
    rcases s with i | i <;> rcases t with j | j <;> exact hst
  · rw [hK.eq_zero h]
    exact funext fun _ => mul_zero _
  · rw [norm_relabel (fun _ => one_mul 1) fun x => koszulSign_mul_self τ _, hK.norm_eq h]

end ComplementaryLemmas.Clifford
