import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Ideals stable under a frame of derivations

Let `R` be a Noetherian local ring in which the positive integers are units, `x i` generators of
the maximal ideal and `D i` derivations with `D i (x j) ≡ δᵢⱼ`. A proper ideal stable under the
`D i` is zero, because the Euler derivation `∑ x i D i` multiplies an element of order `n` by `n`.

For a line bundle with connection on an abelian variety this replaces the theorem that group
schemes are reduced in characteristic zero: the ideal of the locus where the translates of the
bundle are trivial is stable under the invariant derivations.

## Main results

* `IsLocalRing.derivation_sub_nsmul_mem_pow`: an Euler derivation on an element of order `n`.
* `IsLocalRing.eq_bot_of_stable_under_frame`: stable proper ideals vanish.
* `IsLocalRing.eq_bot_of_stable_of_detecting`: the same for derivations detecting the cotangent
  space.
-/

namespace IsLocalRing

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R] [IsLocalRing R]

/-- A derivation which is the identity on `m/m²` is multiplication by `n` on `mⁿ/mⁿ⁺¹`. -/
theorem derivation_sub_nsmul_mem_pow (E : Derivation k R R)
    (hE : ∀ a ∈ maximalIdeal R, E a - a ∈ maximalIdeal R ^ 2) (hmem : ∀ a, E a ∈ maximalIdeal R)
    (n : ℕ) {f : R} (hf : f ∈ maximalIdeal R ^ n) :
    E f - n • f ∈ maximalIdeal R ^ (n + 1) := by
  induction n generalizing f with
  | zero => simpa using hmem f
  | succ n ih =>
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on hf (fun a ha b hb => ?_) (fun a b ha hb => ?_)
    · have h₁ : a * (E b - b) ∈ maximalIdeal R ^ (n + 1 + 1) := by
        rw [show n + 1 + 1 = n + 2 from rfl, pow_add]
        exact Ideal.mul_mem_mul ha (hE b hb)
      have h₂ : (E a - n • a) * b ∈ maximalIdeal R ^ (n + 1 + 1) := by
        rw [pow_succ]
        exact Ideal.mul_mem_mul (ih ha) hb
      convert Ideal.add_mem _ h₁ h₂ using 1
      rw [E.leibniz, smul_eq_mul, smul_eq_mul, nsmul_eq_mul, nsmul_eq_mul]
      push_cast
      ring
    · convert Ideal.add_mem _ ha hb using 1
      simp only [map_add, nsmul_add]
      abel

variable [IsNoetherianRing R] {ι : Type*} [Fintype ι]

/-- A proper ideal stable under derivations dual to generators of the maximal ideal is zero when
the positive integers are units. -/
theorem eq_bot_of_stable_under_frame (hchar : ∀ n : ℕ, 0 < n → IsUnit (n : R)) (x : ι → R)
    (D : ι → Derivation k R R) (hx : Ideal.span (Set.range x) = maximalIdeal R)
    (hdiag : ∀ i, D i (x i) - 1 ∈ maximalIdeal R)
    (hoff : ∀ i j, i ≠ j → D i (x j) ∈ maximalIdeal R) {I : Ideal R} (hI : I ≠ ⊤)
    (hstable : ∀ i, ∀ f ∈ I, D i f ∈ I) : I = ⊥ := by
  classical
  have hxmem : ∀ i, x i ∈ maximalIdeal R := fun i => hx ▸ Ideal.subset_span ⟨i, rfl⟩
  let E : Derivation k R R := ∑ i, x i • D i
  have hEapply : ∀ a, E a = ∑ i, x i * D i a := fun a => by
    rw [show E a = (Derivation.coeFnAddMonoidHom E : R → R) a from rfl, map_sum, Finset.sum_apply]
    rfl
  have hmem : ∀ a, E a ∈ maximalIdeal R := fun a => by
    rw [hEapply]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (hxmem i)
  have hE : ∀ a ∈ maximalIdeal R, E a - a ∈ maximalIdeal R ^ 2 := by
    intro a ha
    rw [← hx] at ha
    rw [sq]
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨j, rfl⟩ := ha
      rw [hEapply, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      convert Ideal.add_mem _ (Ideal.mul_mem_mul (hxmem j) (hdiag j))
        (Ideal.sum_mem _ (f := fun i => x i * D i (x j)) fun i (hi : i ∈ Finset.univ.erase j) =>
          Ideal.mul_mem_mul (hxmem i) (hoff i j (Finset.ne_of_mem_erase hi))) using 1
      ring
    | zero => simp
    | add a b _ _ ha hb =>
      convert Ideal.add_mem _ ha hb using 1
      rw [map_add]
      abel
    | smul c a hmem_a ha =>
      have h₁ := Ideal.mul_mem_left _ c ha
      have h₂ := Ideal.mul_mem_mul (hx ▸ hmem_a : a ∈ maximalIdeal R) (hmem c)
      convert Ideal.add_mem _ h₁ h₂ using 1
      rw [smul_eq_mul, E.leibniz, smul_eq_mul, smul_eq_mul]
      ring
  have hpow : ∀ n, I ≤ maximalIdeal R ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simpa using le_maximalIdeal hI
      intro f hf
      have h₁ : E f ∈ maximalIdeal R ^ (n + 1) := by
        rw [hEapply, pow_succ']
        exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_mul (hxmem i) (ih (hstable i f hf))
      have h₂ : n • f ∈ maximalIdeal R ^ (n + 1) := by
        convert Ideal.sub_mem _ h₁ (derivation_sub_nsmul_mem_pow E hE hmem n (ih hf)) using 1
        abel
      rwa [nsmul_eq_mul, Ideal.unit_mul_mem_iff_mem _ (hchar n hn)] at h₂
  rw [eq_bot_iff, ← Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal R)
    (maximalIdeal.isMaximal R).ne_top]
  exact le_iInf hpow

/-- A proper ideal stable under derivations which detect the cotangent space is zero when the
positive integers are units. -/
theorem eq_bot_of_stable_of_detecting (hchar : ∀ n : ℕ, 0 < n → IsUnit (n : R))
    (D : ι → Derivation k R R)
    (hdetect : ∀ a ∈ maximalIdeal R, (∀ i, D i a ∈ maximalIdeal R) → a ∈ maximalIdeal R ^ 2)
    {I : Ideal R} (hI : I ≠ ⊤) (hstable : ∀ i, ∀ f ∈ I, D i f ∈ I) : I = ⊥ := by
  classical
  let κ := ResidueField R
  -- the derivations read on the cotangent space
  let ev : CotangentSpace R → ι → κ := fun x i => residue R
    (D i ((maximalIdeal R).toCotangent_surjective x).choose.1)
  have hev : ∀ (a : maximalIdeal R) i, ev ((maximalIdeal R).toCotangent a) i = residue R (D i a) := by
    intro a i
    set b := ((maximalIdeal R).toCotangent_surjective ((maximalIdeal R).toCotangent a)).choose
    have hb := ((maximalIdeal R).toCotangent_surjective ((maximalIdeal R).toCotangent a)).choose_spec
    rw [(maximalIdeal R).toCotangent_eq, sq] at hb
    change residue R (D i b.1) = _
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, ← map_sub]
    refine Submodule.mul_induction_on hb (fun c hc d hd => ?_) fun c d hc hd => ?_
    · rw [Derivation.leibniz]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hc) (Ideal.mul_mem_right _ _ hd)
    · rw [map_add]
      exact Ideal.add_mem _ hc hd
  let Φ : CotangentSpace R →ₗ[κ] ι → κ :=
    { toFun := ev
      map_add' := fun x y => funext fun i => by
        obtain ⟨a, rfl⟩ := (maximalIdeal R).toCotangent_surjective x
        obtain ⟨b, rfl⟩ := (maximalIdeal R).toCotangent_surjective y
        simp [← map_add, hev]
      map_smul' := fun c x => funext fun i => by
        obtain ⟨a, rfl⟩ := (maximalIdeal R).toCotangent_surjective x
        obtain ⟨r, rfl⟩ := residue_surjective c
        have e : residue R r • (maximalIdeal R).toCotangent a =
            (maximalIdeal R).toCotangent (r • a) := by
          rw [map_smul, ← ResidueField.algebraMap_eq, algebraMap_smul]
        rw [e, hev, RingHom.id_apply, Pi.smul_apply, hev, SetLike.val_smul, smul_eq_mul,
          Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
          (residue_eq_zero_iff (a : R)).2 a.2, zero_mul, add_zero, smul_eq_mul] }
  have hΦ : Function.Injective Φ := (injective_iff_map_eq_zero Φ).2 fun x hx => by
    obtain ⟨a, rfl⟩ := (maximalIdeal R).toCotangent_surjective x
    exact (maximalIdeal R).toCotangent_eq_zero a |>.2 (hdetect a.1 a.2 fun i =>
      (residue_eq_zero_iff _).1 ((hev a i).symm.trans (congrFun hx i)))
  -- a basis of the cotangent space, and combinations of the derivations dual to it
  let b := Module.finBasis κ (CotangentSpace R)
  obtain ⟨P, hP⟩ := Φ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hΦ)
  choose x hx using fun l => (maximalIdeal R).toCotangent_surjective (b l)
  choose c hc using fun l i => residue_surjective (R := R) (b.repr (P (Pi.single i 1)) l)
  let E := fun l => ∑ i, c l i • D i
  have hEapply : ∀ l a, E l a = ∑ i, c l i * D i a := fun l a => by
    rw [show E l a = (Derivation.coeFnAddMonoidHom (E l) : R → R) a from rfl, map_sum,
      Finset.sum_apply]
    rfl
  have hdual : ∀ l j, residue R (E l (x j)) = if l = j then 1 else 0 := fun l j => by
    have hsum : P (Φ (b j)) = ∑ i, (Φ (b j)) i • P (Pi.single i 1) := by
      conv_lhs => rw [pi_eq_sum_univ' (Φ (b j))]
      simp only [map_sum, map_smul]
    have h := congrArg (fun y => b.repr y l) ((LinearMap.congr_fun hP (b j)).symm.trans hsum)
    simp only [LinearMap.id_apply, b.repr_self, map_sum, map_smul, Finsupp.coe_finsetSum,
      Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at h
    rw [hEapply, map_sum]
    refine Eq.trans ?_ (h.symm.trans (by simp [Finsupp.single_apply, eq_comm]))
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, hc, mul_comm, ← hx j, ← hev]
    rfl
  refine eq_bot_of_stable_under_frame hchar (fun l => (x l : R)) E ?_ (fun l => ?_)
    (fun l j hlj => ?_) hI fun l f hf => ?_
  · refine le_antisymm (Ideal.span_le.2 (by rintro _ ⟨l, rfl⟩; exact (x l).2)) fun a ha => ?_
    have htop : Submodule.span κ ((maximalIdeal R).toCotangent '' Set.range x) = ⊤ := by
      rw [← Set.range_comp, ← b.span_eq]
      exact congrArg _ (congrArg _ (funext hx))
    rw [CotangentSpace.span_image_eq_top_iff] at htop
    have h' := Submodule.apply_mem_span_image_of_mem_span (maximalIdeal R).subtype
      (htop ▸ Submodule.mem_top (x := (⟨a, ha⟩ : maximalIdeal R)))
    rwa [← Set.range_comp] at h'
  · rw [← residue_eq_zero_iff, map_sub, hdual, if_pos rfl, map_one, sub_self]
  · rw [← residue_eq_zero_iff, hdual, if_neg hlj]
  · rw [hEapply]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hstable i f hf)

end IsLocalRing
