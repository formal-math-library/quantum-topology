/-
An extension of algebras of finite type with one point in the general fibre has degree one.
-/
import Canon.Lemmas.RingTheory.OpenOrbit
import Mathlib.Algebra.CharP.Algebra
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Extensions with one point in the general fibre

Let `φ : B → A` be an injective map of domains of finite type over an algebraically closed field
of characteristic zero, such that two points of `A` with the same restriction to `B` agree where a
non-zero element of `B` does not vanish.  For `θ : A` the points of `B[x]` killing the relations
of `θ` lift to `A` on an open set.  A relation of least degree has, at a general point of `B`, as
many distinct roots as its degree, so this degree is one: `θ` is a fraction of elements of `B`.

## Main results

* `OpenOrbit.exists_mul_eq_map`: every element of `A` is a fraction of elements of `B`.
* `OpenOrbit.exists_bijective_awayMap`: `A` and `B` agree after inverting one element of `B`.
-/

noncomputable section

universe u

open Polynomial

namespace OpenOrbit

variable {k : Type u} [Field k] {B A : Type u} [CommRing B] [Algebra k B] [CommRing A]
  [Algebra k A] [IsDomain A] [IsDomain B]

/-- A relation of least degree divides every other up to a power of its leading coefficient. -/
theorem exists_pow_smul_eq_mul {R S : Type*} [CommRing R] [IsDomain R] [CommRing S]
    (ψ : R[X] →+* S) {q : R[X]} (hq : ψ q = 0)
    (hmin : ∀ p : R[X], p ≠ 0 → ψ p = 0 → q.natDegree ≤ p.natDegree) (hq0 : q ≠ 0)
    (p : R[X]) (hp : ψ p = 0) :
    ∃ (N : ℕ) (s : R[X]), C q.leadingCoeff ^ N * p = q * s := by
  induction h : p.natDegree using Nat.strong_induction_on generalizing p with
  | _ n ih =>
    rcases eq_or_ne p 0 with rfl | hp0
    · exact ⟨0, 0, by simp⟩
    have hd := hmin p hp0 hp
    let r := C q.leadingCoeff * p - q * (C p.leadingCoeff * X ^ (p.natDegree - q.natDegree))
    have hr : ψ r = 0 := by rw [map_sub, map_mul, map_mul, hp, hq, mul_zero, zero_mul, sub_zero]
    rcases eq_or_ne r 0 with hr0 | hr0
    · exact ⟨1, C p.leadingCoeff * X ^ (p.natDegree - q.natDegree), by
        rw [pow_one]; exact sub_eq_zero.1 hr0⟩
    have hlt : r.natDegree < p.natDegree := by
      have ha : C q.leadingCoeff * p ≠ 0 :=
        mul_ne_zero (C_ne_zero.2 (leadingCoeff_ne_zero.2 hq0)) hp0
      have hb : q * (C p.leadingCoeff * X ^ (p.natDegree - q.natDegree)) ≠ 0 :=
        mul_ne_zero hq0 (mul_ne_zero (C_ne_zero.2 (leadingCoeff_ne_zero.2 hp0))
          (pow_ne_zero _ X_ne_zero))
      refine natDegree_lt_natDegree hr0 (lt_of_lt_of_eq (degree_sub_lt_left ?_ ha ?_) ?_)
      · rw [degree_eq_natDegree ha, degree_eq_natDegree hb,
          natDegree_C_mul (leadingCoeff_ne_zero.2 hq0),
          natDegree_mul hq0 (right_ne_zero_of_mul hb),
          natDegree_C_mul_X_pow _ _ (leadingCoeff_ne_zero.2 hp0), Nat.add_sub_cancel' hd]
      · rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_C_mul_X_pow,
          mul_comm]
      · rw [degree_mul, degree_C (leadingCoeff_ne_zero.2 hq0), zero_add]
    obtain ⟨N, s, hs⟩ := ih r.natDegree (h ▸ hlt) r hr rfl
    refine ⟨N + 1, s + C q.leadingCoeff ^ N *
      (C p.leadingCoeff * X ^ (p.natDegree - q.natDegree)), ?_⟩
    linear_combination hs

variable [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k B] [Algebra.FiniteType k A]

/-- If points of `A` with one restriction to `B` agree where `b` does not vanish, every element of
`A` is a fraction of elements of `B`. -/
theorem exists_mul_eq_map (φ : B →ₐ[k] A) (hφ : Function.Injective φ) {b : B} (hb : b ≠ 0)
    (huniq : ∀ h h' : A →ₐ[k] k, h.comp φ = h'.comp φ → h (φ b) ≠ 0 → h = h') (θ : A) :
    ∃ c d : B, c ≠ 0 ∧ φ c * θ = φ d := by
  classical
  by_contra hθ
  push Not at hθ
  let _ : Algebra B A := φ.toRingHom.toAlgebra
  have : IsScalarTower k B A := IsScalarTower.of_algebraMap_eq fun c ↦ (φ.commutes c).symm
  have : FaithfulSMul B A := (faithfulSMul_iff_algebraMap_injective B A).2 hφ
  have : Algebra.FiniteType k B[X] :=
    Algebra.FiniteType.trans (S := B) ‹_› inferInstance
  let ψ : B[X] →ₐ[k] A := (Polynomial.aeval (R := B) θ).restrictScalars k
  have hψ : ∀ p, ψ p = Polynomial.aeval θ p := fun _ ↦ rfl
  have hC : ∀ c, ψ (C c) = φ c := fun c ↦ aeval_C θ c
  obtain ⟨f, hf, hlift⟩ := exists_basicOpen_subset_range_comap ψ
  have hCh : CharZero B := charZero_of_injective_ringHom (algebraMap k B).injective
  -- two points over one point of `B` contradict the hypothesis
  have key : ∀ y : B →ₐ[k] k, y b ≠ 0 → ∀ c c' : k, c ≠ c' →
      (∀ x, x = c ∨ x = c' → (f.map (y : B →+* k)).eval x ≠ 0 ∧
        ∀ p, ψ p = 0 → (p.map (y : B →+* k)).eval x = 0) → False := by
    intro y hy c c' hcc H
    have hex : ∀ x, x = c ∨ x = c' → ∃ h : A →ₐ[k] k, h.comp φ = y ∧ h θ = x := by
      intro x hx
      obtain ⟨hfx, hkx⟩ := H x hx
      let e : B →ₐ[k] k := y
      let z : B[X] →ₐ[k] k :=
        { (Polynomial.evalRingHom x).comp (Polynomial.mapRingHom (y : B →+* k)) with
          commutes' := fun r ↦ by
            simp [Polynomial.algebraMap_apply] }
      have hz : ∀ p, z p = (p.map (y : B →+* k)).eval x := fun _ ↦ rfl
      obtain ⟨h, hh⟩ := exists_eq_comp_of_mem_range_comap ψ z
        (hlift ⟨RingHom.ker z, (ker_isMaximal z).isPrime⟩
          (fun p hp ↦ (hz p).trans (hkx p hp)) (fun hm ↦ hfx ((hz f).symm.trans hm)))
      refine ⟨h, AlgHom.ext fun a ↦ ?_, ?_⟩
      · have := AlgHom.congr_fun hh (C a)
        rw [hz, map_C, eval_C, AlgHom.comp_apply, hC] at this
        exact this.symm
      · have := AlgHom.congr_fun hh X
        rw [hz, map_X, eval_X, AlgHom.comp_apply, hψ, aeval_X] at this
        exact this.symm
    obtain ⟨h, h1, h2⟩ := hex c (Or.inl rfl)
    obtain ⟨h', h1', h2'⟩ := hex c' (Or.inr rfl)
    refine hcc (h2 ▸ h2' ▸ congrArg (· θ) (huniq h h' (h1.trans h1'.symm) ?_))
    rwa [← AlgHom.comp_apply, h1]
  by_cases halg : ∀ p, ψ p = 0 → p = 0
  · -- no relation: a general line over a general point lies in the image
    have hf0 : f ≠ 0 := fun h ↦ hf (by rw [h, map_zero])
    obtain ⟨y, hy⟩ : ∃ y : B →ₐ[k] k, y (b * f.leadingCoeff) ≠ 0 := by
      by_contra! H
      exact mul_ne_zero hb (leadingCoeff_ne_zero.2 hf0) (eq_zero_of_forall_point _ H)
    rw [map_mul, mul_ne_zero_iff] at hy
    have hfy : f.map (y : B →+* k) ≠ 0 := fun h ↦ hy.2 (by
      simpa [coeff_map] using congrArg (fun p ↦ p.coeff f.natDegree) h)
    have hinf : {x : k | (f.map (y : B →+* k)).eval x ≠ 0}.Infinite :=
      (finite_setOfPred_isRoot hfy).infinite_compl
    obtain ⟨c, hc⟩ := hinf.nonempty
    obtain ⟨c', hc', hne⟩ := (hinf.sdiff (Set.finite_singleton c)).nonempty
    refine key y hy.1 c c' (fun h ↦ hne h.symm) fun x hx ↦ ⟨?_, fun p hp ↦ by simp [halg p hp]⟩
    rcases hx with rfl | rfl
    exacts [hc, hc']
  -- a relation of least degree
  push Not at halg
  obtain ⟨q, hq, hq0, hmin⟩ : ∃ q, ψ q = 0 ∧ q ≠ 0 ∧
      ∀ p, ψ p = 0 → p ≠ 0 → q.natDegree ≤ p.natDegree := by
    have hP : ∃ d, ∃ p, ψ p = 0 ∧ p ≠ 0 ∧ p.natDegree = d := by
      obtain ⟨p, h, h'⟩ := halg
      exact ⟨_, p, h, h', rfl⟩
    obtain ⟨q, hq, hq0, hdeg⟩ := Nat.find_spec hP
    exact ⟨q, hq, hq0, fun p h h' ↦ hdeg ▸ Nat.find_min' hP ⟨p, h, h', rfl⟩⟩
  have hd : 2 ≤ q.natDegree := by
    by_contra! hlt
    obtain ⟨c₀, c₁, rfl⟩ : ∃ c₀ c₁, q = C c₁ * X + C c₀ :=
      ⟨_, _, eq_X_add_C_of_natDegree_le_one (by omega)⟩
    rw [map_add, map_mul, hC, hC, hψ X, aeval_X] at hq
    rcases eq_or_ne c₁ 0 with rfl | hc₁
    · rw [map_zero, zero_mul, zero_add, map_eq_zero_iff φ hφ] at hq
      exact hq0 (by simp [hq])
    · exact hθ c₁ (-c₀) hc₁ (by rw [map_neg]; exact eq_neg_of_add_eq_zero_left hq)
  have hd' : ψ (derivative q) ≠ 0 := fun h ↦ by
    rcases eq_or_ne (derivative q) 0 with h0 | h0
    · exact absurd (derivative_eq_zero.1 h0) (by omega)
    · exact absurd (hmin _ h h0) (not_le.2 (natDegree_derivative_lt (by omega)))
  -- a multiple of `f q'` modulo the relations lies in `B`
  obtain ⟨b₂, hb₂, hdvd⟩ : ∃ b₂ : B, b₂ ≠ 0 ∧
      ∃ u : B[X], ψ (u * (f * derivative q) - C b₂) = 0 := by
    let S := Algebra.adjoin B ({θ} : Set A)
    have hmem : ∀ p, ψ p ∈ S := fun p ↦ by
      rw [hψ, show S = _ from Algebra.adjoin_singleton_eq_range_aeval B θ]
      exact ⟨p, rfl⟩
    let s : S := ⟨ψ (f * derivative q), hmem _⟩
    have hs0 : (s : A) ≠ 0 := by
      show ψ (f * derivative q) ≠ 0
      rw [map_mul]
      exact mul_ne_zero hf hd'
    have hθalg : IsAlgebraic B θ := ⟨q, hq0, hq⟩
    have hsalg : IsAlgebraic B s := by
      refine (isAlgebraic_algHom_iff S.val Subtype.val_injective).1 ?_
      exact Algebra.isAlgebraic_adjoin_singleton_iff.2 hθalg _ (hmem _)
    obtain ⟨r, hr, w, hw⟩ := hsalg.exists_nonzero_dvd
      (mem_nonZeroDivisors_of_ne_zero (fun h ↦ hs0 (congrArg Subtype.val h)))
    obtain ⟨u, hu⟩ : ∃ u : B[X], ψ u = w := by
      exact (Algebra.adjoin_singleton_eq_range_aeval B θ).le w.2
    refine ⟨r, hr, u, ?_⟩
    rw [map_sub, map_mul, hC, hu, sub_eq_zero, mul_comm]
    exact (congrArg Subtype.val hw).symm
  obtain ⟨u, hu⟩ := hdvd
  obtain ⟨y, hy⟩ : ∃ y : B →ₐ[k] k, y (b * q.leadingCoeff * b₂) ≠ 0 := by
    by_contra! H
    exact mul_ne_zero (mul_ne_zero hb (leadingCoeff_ne_zero.2 hq0)) hb₂
      (eq_zero_of_forall_point _ H)
  rw [map_mul, map_mul, mul_ne_zero_iff, mul_ne_zero_iff] at hy
  have hroot : ∀ x, ((q.map (y : B →+* k)).eval x = 0) →
      ∀ p, ψ p = 0 → (p.map (y : B →+* k)).eval x = 0 := by
    intro x hx p hp
    obtain ⟨N, s, hs⟩ := exists_pow_smul_eq_mul (ψ : B[X] →+* A) hq
      (fun p hp0 hp ↦ hmin p hp hp0) hq0 p hp
    have := congrArg (fun p ↦ (p.map (y : B →+* k)).eval x) hs
    simp only [Polynomial.map_mul, Polynomial.map_pow, map_C, eval_mul, eval_pow, eval_C, hx,
      zero_mul] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hy.1.2)
  set Q := q.map (y : B →+* k)
  have hdeg : Q.natDegree = q.natDegree := natDegree_map_of_leadingCoeff_ne_zero _ hy.1.2
  have hgood : ∀ x, Q.eval x = 0 →
      (f.map (y : B →+* k)).eval x ≠ 0 ∧ (derivative Q).eval x ≠ 0 := by
    intro x hx
    have h := hroot x hx _ hu
    simp only [Polynomial.map_sub, Polynomial.map_mul, map_C, eval_sub, eval_mul, eval_C,
      sub_eq_zero] at h
    have h' : (f.map (y : B →+* k)).eval x * ((derivative q).map (y : B →+* k)).eval x ≠ 0 :=
      fun h0 ↦ hy.2 (by rw [h0, mul_zero] at h; exact h.symm)
    rw [derivative_map]
    exact mul_ne_zero_iff.1 h'
  have hQ0 : Q ≠ 0 := fun h ↦ by simp [h] at hdeg; omega
  have hnodup : Q.roots.Nodup := Multiset.nodup_iff_count_le_one.2 fun a ↦ by
    rw [count_roots]
    by_contra! hlt
    have ha := one_lt_rootMultiplicity_iff_isRoot hQ0 |>.1 hlt
    exact (hgood a ha.1).2 ha.2
  have hcard : Q.roots.card = q.natDegree :=
    hdeg ▸ (IsAlgClosed.splits Q).natDegree_eq_card_roots.symm
  obtain ⟨c, hc, c', hc', hne⟩ := Finset.one_lt_card.1
    (show 1 < Q.roots.toFinset.card by rw [Multiset.toFinset_card_of_nodup hnodup]; omega)
  refine key y hy.1.1 c c' hne fun x hx ↦ ?_
  have hx0 : Q.eval x = 0 := by
    rcases hx with rfl | rfl
    exacts [(mem_roots hQ0).1 (Multiset.mem_toFinset.1 hc),
      (mem_roots hQ0).1 (Multiset.mem_toFinset.1 hc')]
  exact ⟨(hgood x hx0).1, hroot x hx0⟩

/-- If points of `A` with one restriction to `B` agree where `b` does not vanish, then `A` and
`B` agree after inverting one non-zero multiple of `b`. -/
theorem exists_bijective_awayMap (φ : B →ₐ[k] A) (hφ : Function.Injective φ) {b : B} (hb : b ≠ 0)
    (huniq : ∀ h h' : A →ₐ[k] k, h.comp φ = h'.comp φ → h (φ b) ≠ 0 → h = h') :
    ∃ c : B, b ∣ c ∧ c ≠ 0 ∧ ∀ (B' A' : Type u) [CommRing B'] [Algebra B B']
      [IsLocalization.Away c B'] [CommRing A'] [Algebra A A']
      [IsLocalization.Away ((φ : B →+* A) c) A'],
      Function.Bijective (IsLocalization.Away.map B' A' (φ : B →+* A) c) := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := A)
  choose den num hden hnum using exists_mul_eq_map φ hφ hb huniq
  let c := b * ∏ θ ∈ s, den θ
  have hc : c ≠ 0 := mul_ne_zero hb (Finset.prod_ne_zero_iff.2 fun θ _ ↦ hden θ)
  let T : Subalgebra k A :=
    { carrier := {a | ∃ (n : ℕ) (d : B), φ c ^ n * a = φ d}
      mul_mem' := fun {x x'} ⟨n, d, h⟩ ⟨n', d', h'⟩ ↦ ⟨n + n', d * d', by
        rw [map_mul φ d, ← h, ← h']; ring⟩
      add_mem' := fun {x x'} ⟨n, d, h⟩ ⟨n', d', h'⟩ ↦ ⟨n + n', c ^ n' * d + c ^ n * d', by
        rw [map_add φ, map_mul φ (c ^ n'), map_mul φ (c ^ n), map_pow φ c, map_pow φ c, ← h,
          ← h']; ring⟩
      algebraMap_mem' := fun r ↦ ⟨0, algebraMap k B r, by simp⟩ }
  have hT : T = ⊤ := by
    refine top_le_iff.1 (hs ▸ Algebra.adjoin_le fun θ hθ ↦ ?_)
    refine ⟨1, b * (∏ θ' ∈ s.erase θ, den θ') * num θ, ?_⟩
    rw [pow_one, show c = b * (∏ θ' ∈ s.erase θ, den θ') * den θ by
      rw [mul_assoc, Finset.prod_erase_mul s den hθ]]
    rw [map_mul _ _ (den θ), mul_assoc, hnum θ, ← map_mul]
  refine ⟨c, dvd_mul_right _ _, hc, ?_⟩
  intro B' A' _ _ _ _ _ _
  have hcomp : ∀ x, IsLocalization.Away.map B' A' (φ : B →+* A) c (algebraMap B B' x) =
      algebraMap A A' (φ x) := IsLocalization.map_eq _
  refine ⟨IsLocalization.map_injective_of_injective' _ _ _ _ ?_ ?_, fun z ↦ ?_⟩
  · rintro ⟨n, hn⟩
    exact pow_ne_zero n ((map_ne_zero_iff (φ : B →+* A) hφ).2 hc) hn
  · exact hφ
  · obtain ⟨⟨a, _, n, rfl⟩, ha⟩ := IsLocalization.surj (Submonoid.powers ((φ : B →+* A) c)) z
    obtain ⟨m, d, hd⟩ : a ∈ T := hT ▸ Algebra.mem_top
    have hu : IsUnit (algebraMap A A' (φ c)) :=
      IsLocalization.Away.algebraMap_isUnit (S := A') ((φ : B →+* A) c)
    obtain ⟨v, hv⟩ := IsLocalization.Away.algebraMap_isUnit (S := B') c
    refine ⟨algebraMap B B' d * ((v⁻¹ : B'ˣ) : B') ^ (m + n),
      (hu.pow (m + n)).mul_left_inj.1 ?_⟩
    rw [← hcomp c, ← map_pow, ← map_mul, mul_assoc, ← mul_pow, ← hv, Units.inv_mul, one_pow,
      mul_one, hcomp, ← hd, map_mul, map_pow, hv, map_pow, hcomp]
    simp only [map_pow, RingHom.coe_coe] at ha
    rw [← ha]
    ring

end OpenOrbit
