import Canon.Lemmas.DerivedGeometry.Cells.Basic
import Canon.Lemmas.DerivedGeometry.DGHom.Derivation
import Mathlib.LinearAlgebra.Finsupp.Supported

/-!
# Derivations of free extensions

An odd derivation of the coefficients acts coefficientwise on a free extension, and values on the
generators give the contraction, an odd derivation that vanishes on the coefficients.  On
generators of degree two the partial derivatives are derivations of degree `-2`.

* `DerivedGeometry.FreeExtension.mapCoeff`, `contraction`, `partialEven`: the three operators.
* `DerivedGeometry.FreeExtension.monomialsIn`: the span of the monomials in a set of generators.
* `DerivedGeometry.FreeExtension.eq_zero_of_leibniz`: derivations are determined by their values.
-/

universe u

open CategoryTheory DirectSum

namespace DerivedGeometry.FreeExtension

variable {k : Type u} [CommRing k] {B : CommDGAlgCat.{u} k} {ι : Type u} {n : ι → ℕ}

variable (n) in
/-- An operator on the coefficients, applied coefficientwise. -/
noncomputable def mapCoeff (δ : B.obj.carrier →ₗ[k] B.obj.carrier) :
    FreeExtension B n →ₗ[k] FreeExtension B n :=
  Finsupp.mapRange.linearMap δ

theorem mapCoeff_monomial (δ : B.obj.carrier →ₗ[k] B.obj.carrier) (e : ι →₀ ℕ)
    (a : B.obj.carrier) : mapCoeff n δ (monomial B n e a) = monomial B n e (δ a) := by
  by_cases he : IsAllowed n e
  · rw [monomial_coe ⟨e, he⟩, monomial_coe ⟨e, he⟩]
    exact Finsupp.mapRange_single (hf := map_zero δ)
  · simp [monomial_of_not_isAllowed he]

open Classical in
/-- The partial derivative by a generator, forgetting the order of the factors. -/
noncomputable def partialEven (l : ι) : FreeExtension B n →ₗ[k] FreeExtension B n :=
  Finsupp.lsum k fun e : Exponent n => (e.1 l) • monomial B n (e.1 - Finsupp.single l 1)

open Classical in
theorem partialEven_monomial (l : ι) (e : ι →₀ ℕ) (a : B.obj.carrier) :
    partialEven l (monomial B n e a) =
      if IsAllowed n e then (e l) • monomial B n (e - Finsupp.single l 1) a else 0 := by
  by_cases he : IsAllowed n e
  · rw [monomial_coe ⟨e, he⟩, if_pos he]
    exact Finsupp.lsum_single _ _ _ _
  · rw [monomial_of_not_isAllowed he, map_zero, if_neg he]

variable (B n) in
/-- The combinations of monomials in the generators of a set. -/
noncomputable def monomialsIn (s : Set ι) : Submodule k (FreeExtension B n) :=
  Finsupp.supported B.obj.carrier k {e : Exponent n | ↑e.1.support ⊆ s}

theorem monomial_mem_monomialsIn {s : Set ι} {e : ι →₀ ℕ} (he : ↑e.support ⊆ s)
    (a : B.obj.carrier) : monomial B n e a ∈ monomialsIn B n s := by
  by_cases h : IsAllowed n e
  · rw [monomial_coe ⟨e, h⟩]
    exact Finsupp.single_mem_supported _ _ he
  · rw [monomial_of_not_isAllowed h]
    exact zero_mem _

theorem monomialsIn_mono {s t : Set ι} (h : s ⊆ t) : monomialsIn B n s ≤ monomialsIn B n t :=
  Finsupp.supported_mono fun _ he => he.trans h

theorem mem_monomialsIn_univ (p : FreeExtension B n) : p ∈ monomialsIn B n Set.univ :=
  (Finsupp.mem_supported _ _).2 fun _ _ => Set.subset_univ _

/-- The combinations of monomials in no generators are the coefficients. -/
theorem exists_eq_monomial_zero {p : FreeExtension B n} (hp : p ∈ monomialsIn B n ∅) :
    ∃ a, monomial B n 0 a = p := by
  refine ⟨coeff ⟨0, isAllowed_zero⟩ p, ext fun e => ?_⟩
  by_cases he : e.1 = 0
  · obtain rfl : e = ⟨0, isAllowed_zero⟩ := Subtype.ext he
    exact coeff_monomial_self ⟨0, isAllowed_zero⟩ _
  · rw [coeff_monomial_of_ne (Ne.symm he)]
    refine (Finsupp.notMem_support_iff.1 fun h => he ?_).symm
    exact Finsupp.support_eq_empty.1 (Finset.coe_eq_empty.1
      (Set.subset_empty_iff.1 ((Finsupp.mem_supported _ _).1 hp h)))

/-- Induction on the combinations of monomials in a set of generators. -/
theorem monomialsIn_induction {s : Set ι} {C : FreeExtension B n → Prop}
    {p : FreeExtension B n} (hp : p ∈ monomialsIn B n s) (zero : C 0)
    (add : ∀ p q, C p → C q → C (p + q))
    (mono : ∀ (e : ι →₀ ℕ) (i : ℤ) (a : B.obj.carrier), a ∈ B.obj.deg i → ↑e.support ⊆ s →
      C (monomial B n e a)) : C p := by
  have h : (p : Exponent n →₀ B.obj.carrier).sum Finsupp.single = p :=
    Finsupp.sum_single (p : Exponent n →₀ B.obj.carrier)
  rw [← h]
  refine Finset.sum_induction _ C add zero fun e he => ?_
  rw [← monomial_coe]
  obtain ⟨c, hc⟩ : ∃ c, DFunLike.coe (F := Exponent n →₀ B.obj.carrier) p e = c := ⟨_, rfl⟩
  rw [hc]
  clear hc
  induction c using DirectSum.Decomposition.inductionOn B.obj.deg with
  | zero => rw [map_zero]; exact zero
  | add a b ha hb => rw [map_add]; exact add _ _ ha hb
  | @homogeneous i a => exact mono e.1 i a.1 a.2 ((Finsupp.mem_supported _ _).1 hp he)

variable [LinearOrder ι]

theorem mul_mem_monomialsIn {s : Set ι} {p q : FreeExtension B n} (hp : p ∈ monomialsIn B n s)
    (hq : q ∈ monomialsIn B n s) : p * q ∈ monomialsIn B n s := by
  classical
  refine monomialsIn_induction (C := fun p => p * q ∈ monomialsIn B n s) hp (by simp)
    (fun a b ha hb => by rw [add_mul]; exact add_mem ha hb) fun e i a ha he => ?_
  refine monomialsIn_induction (C := fun q => monomial B n e a * q ∈ monomialsIn B n s) hq
    (by simp) (fun x y hx hy => by rw [mul_add]; exact add_mem hx hy) fun f j b hb hf => ?_
  rw [monomial_mul_monomial_of_mem e f a hb]
  refine zsmul_mem (monomial_mem_monomialsIn (fun x hx => ?_) _) _
  rcases Finset.mem_union.1 (Finsupp.support_add (Finset.mem_coe.1 hx)) with h | h
  exacts [he h, hf h]

/-- A term is a multiple of a generator that occurs in it. -/
theorem monomial_eq_gen_mul {l : ι} {e : ι →₀ ℕ} (hl : l ∈ e.support) {i : ℤ}
    {a : B.obj.carrier} (ha : a ∈ B.obj.deg i) :
    ∃ s : ℤ, monomial B n e a = s • (gen B n l * monomial B n (e - Finsupp.single l 1) a) := by
  have he : Finsupp.single l 1 + (e - Finsupp.single l 1) = e :=
    add_tsub_cancel_of_le (Finsupp.single_le_iff.2
      (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hl)))
  refine ⟨(((crossing n (Finsupp.single l 1) (e - Finsupp.single l 1) : ℤ) +
    weight n (Finsupp.single l 1) * i).negOnePow : ℤ), ?_⟩
  rw [gen, monomial_mul_monomial_of_mem _ _ _ ha, smul_smul, ← Units.val_mul,
    Int.units_mul_self, Units.val_one, one_smul, he, one_mul]

/-- Induction on the combinations of monomials in a set of generators, one factor at a time. -/
theorem monomialsIn_induction_mul {s : Set ι} {C : FreeExtension B n → Prop}
    {p : FreeExtension B n} (hp : p ∈ monomialsIn B n s)
    (add : ∀ p q, C p → C q → C (p + q)) (zsmul : ∀ (c : ℤ) p, C p → C (c • p))
    (coeff : ∀ (i : ℤ) (a : B.obj.carrier), a ∈ B.obj.deg i → C (monomial B n 0 a))
    (gen_mul : ∀ l ∈ s, ∀ p ∈ monomialsIn B n s, C p → C (gen B n l * p)) : C p := by
  classical
  have zero : C 0 := by simpa using coeff 0 0 (zero_mem _)
  refine monomialsIn_induction hp zero add fun e i a ha he => ?_
  obtain ⟨N, hN⟩ : ∃ N, (e.sum fun _ r => r) = N := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing e with
  | _ N ih =>
    rcases eq_or_ne e 0 with rfl | hne
    · exact coeff i a ha
    obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.2 hne
    obtain ⟨c, hc⟩ := monomial_eq_gen_mul hl ha
    rw [hc]
    have hsub : ↑(e - Finsupp.single l 1).support ⊆ s :=
      fun x hx => he (Finsupp.support_tsub hx)
    refine zsmul c _ (gen_mul l (he hl) _ (monomial_mem_monomialsIn hsub a) (ih _ ?_ _ hsub rfl))
    have hle : Finsupp.single l 1 ≤ e := Finsupp.single_le_iff.2
      (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hl))
    have h := Finsupp.sum_add_index' (f := e - Finsupp.single l 1) (g := Finsupp.single l 1)
      (h := fun _ (r : ℕ) => r) (fun _ => rfl) fun _ _ _ => rfl
    rw [tsub_add_cancel_of_le hle, hN, Finsupp.sum_single_index rfl] at h
    omega

/-- A map obeying the Leibniz rule of degree `ε` that vanishes on the coefficients and on a set
of generators vanishes on the monomials in them. -/
theorem eq_zero_of_leibniz (h : FreeExtension B n →ₗ[k] FreeExtension B n) (ε : ℤ)
    (hmul : ∀ {N : ℤ} {p : FreeExtension B n} (q : FreeExtension B n), p ∈ deg B n N →
      h (p * q) = h p * q + ((ε * N).negOnePow : ℤ) • (p * h q))
    (hB : ∀ a, h (monomial B n 0 a) = 0) {s : Set ι} (hgen : ∀ i ∈ s, h (gen B n i) = 0)
    {p : FreeExtension B n} (hp : p ∈ monomialsIn B n s) : h p = 0 :=
  monomialsIn_induction_mul (C := fun p => h p = 0) hp (fun p q a b => by rw [map_add, a, b, add_zero])
    (fun c p a => by rw [map_zsmul, a, smul_zero]) (fun _ a _ => hB a) fun l hl p _ a => by
      rw [hmul p (gen_mem l), hgen l hl, a, zero_mul, mul_zero, smul_zero, add_zero]

theorem mapCoeff_mem {δ : oddDerivations B.obj} {N : ℤ} {p : FreeExtension B n}
    (hp : p ∈ deg B n N) : mapCoeff n δ.1 p ∈ deg B n (N - 1) := by
  refine deg_induction (C := fun p => mapCoeff n δ.1 p ∈ deg B n (N - 1)) hp (by simp)
    (fun p q h h' => by rw [map_add]; exact add_mem h h') fun e a ha => ?_
  rw [mapCoeff_monomial]
  exact monomial_mem_deg (δ.2.1 ha) (by ring)

theorem mapCoeff_mul (δ : oddDerivations B.obj) {N : ℤ} {p : FreeExtension B n}
    (q : FreeExtension B n) (hp : p ∈ deg B n N) :
    mapCoeff n δ.1 (p * q) =
      mapCoeff n δ.1 p * q + (N.negOnePow : ℤ) • (p * mapCoeff n δ.1 q) := by
  refine deg_induction (C := fun p => mapCoeff n δ.1 (p * q) =
    mapCoeff n δ.1 p * q + (N.negOnePow : ℤ) • (p * mapCoeff n δ.1 q)) hp (by simp)
    (fun p p' h h' => ?_) fun e a ha => ?_
  · rw [add_mul, map_add, h, h', map_add, add_mul, add_mul, smul_add]
    abel
  induction q using induction_homogeneous with
  | zero => simp
  | add q q' h h' =>
    rw [mul_add, map_add, h, h', map_add, mul_add, mul_add, smul_add]
    abel
  | mono f j b hb =>
    have hab : δ.1 (a * b) =
        δ.1 a * b + ((N - weight n e).negOnePow : ℤ) • (a * δ.1 b) := by
      rw [δ.2.2.1, Twist.twist_apply ha, smul_mul_assoc]
    rw [monomial_mul_monomial_of_mem e f a hb, map_zsmul, mapCoeff_monomial, mapCoeff_monomial,
      mapCoeff_monomial, monomial_mul_monomial_of_mem e f _ hb,
      monomial_mul_monomial_of_mem e f a (δ.2.1 hb), hab, map_add, map_zsmul,
      smul_add, smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul, ← Int.negOnePow_add,
      ← Int.negOnePow_add]
    congr 3
    rw [Int.negOnePow_eq_iff]
    exact ⟨0, by ring⟩

section Contraction

variable [Algebra ℚ k] {v : ι → FreeExtension B n}
  (hv : ∀ i, v i ∈ deg B n ((n i : ℤ) - 1))

/-- The derivation with given values on the generators that vanishes on the coefficients. -/
noncomputable def contraction : FreeExtension B n →ₗ[k] FreeExtension B n :=
  deriv hv - coeffD B n

theorem contraction_coeff (a : B.obj.carrier) : contraction hv (monomial B n 0 a) = 0 := by
  rw [contraction, LinearMap.sub_apply, deriv_coeff, coeffD_monomial, sub_self]

theorem contraction_gen (i : ι) : contraction hv (gen B n i) = v i := by
  rw [contraction, LinearMap.sub_apply, deriv_gen, coeffD_gen, sub_zero]

theorem contraction_mem {N : ℤ} {p : FreeExtension B n} (hp : p ∈ deg B n N) :
    contraction hv p ∈ deg B n (N - 1) :=
  sub_mem (deriv_mem hv hp) ((freeExtension B n).obj.d_mem hp)

theorem contraction_mul {N : ℤ} {p : FreeExtension B n} (q : FreeExtension B n)
    (hp : p ∈ deg B n N) :
    contraction hv (p * q) =
      contraction hv p * q + (N.negOnePow : ℤ) • (p * contraction hv q) := by
  simp only [contraction, LinearMap.sub_apply, deriv_mul hv q hp, coeffD_mul q hp, sub_mul,
    mul_sub, smul_sub]
  abel

/-- A contraction kills the monomials in the generators it kills. -/
theorem contraction_eq_zero {s : Set ι} (hs : ∀ i ∈ s, v i = 0) {p : FreeExtension B n}
    (hp : p ∈ monomialsIn B n s) : contraction hv p = 0 :=
  eq_zero_of_leibniz (contraction hv) 1
    (fun {N} _ q hp => by rw [contraction_mul hv q hp, one_mul]) (contraction_coeff hv)
    (fun i hi => by rw [contraction_gen, hs i hi]) hp

end Contraction

section Even

variable (hn : ∀ i, n i = 2)
include hn

omit [LinearOrder ι] in
theorem isAllowed_of_two (e : ι →₀ ℕ) : IsAllowed n e := fun i h =>
  absurd (hn i ▸ h) (by decide)

omit [LinearOrder ι] in
theorem even_weight (e : ι →₀ ℕ) : Even (weight n e) :=
  ⟨e.sum fun _ r => r, by
    rw [← two_mul, Finsupp.mul_sum, weight]
    exact Finsupp.sum_congr fun i _ => by rw [hn i, mul_comm]⟩

theorem monomial_mul_monomial_two (e f : ι →₀ ℕ) (a b : B.obj.carrier) :
    monomial B n e a * monomial B n f b = monomial B n (e + f) (a * b) := by
  induction b using DirectSum.Decomposition.inductionOn B.obj.deg with
  | zero => simp
  | add x y hx hy => simp only [map_add, mul_add, hx, hy]
  | @homogeneous j b =>
    rw [monomial_mul_monomial_of_mem e f a b.2, Int.negOnePow_even, Units.val_one, one_smul]
    refine Even.add (Even.natCast ?_) ((Even.natCast (even_weight hn e)).mul_right _)
    exact Finset.even_sum _ fun i _ => Finset.even_sum _ fun j _ => by
      dsimp only
      split_ifs
      · exact ⟨2 * (e i * f j), by rw [hn i, hn j]; ring⟩
      · exact Even.zero

/-- The partial derivatives are derivations. -/
theorem partialEven_mul (l : ι) (p q : FreeExtension B n) :
    partialEven l (p * q) = partialEven l p * q + p * partialEven l q := by
  induction p using induction_homogeneous with
  | zero => simp
  | add p p' h h' =>
    simp only [add_mul, map_add, h, h']
    abel
  | mono e i a _ =>
    induction q using induction_homogeneous with
    | zero => simp
    | add q q' h h' =>
      simp only [mul_add, map_add, h, h']
      abel
    | mono f j b _ =>
      simp only [monomial_mul_monomial_two hn, partialEven_monomial, if_pos (isAllowed_of_two hn _),
        Finsupp.add_apply, smul_mul_assoc, mul_smul_comm, add_smul]
      congr 1
      · rcases Nat.eq_zero_or_pos (e l) with h | h
        · simp [h]
        · rw [tsub_add_eq_add_tsub (Finsupp.single_le_iff.2 h)]
      · rcases Nat.eq_zero_or_pos (f l) with h | h
        · simp [h]
        · rw [add_tsub_assoc_of_le (Finsupp.single_le_iff.2 h)]

theorem partialEven_mem (l : ι) {N : ℤ} {p : FreeExtension B n} (hp : p ∈ deg B n N) :
    partialEven l p ∈ deg B n (N - 2) := by
  refine deg_induction (C := fun p => partialEven l p ∈ deg B n (N - 2)) hp (by simp)
    (fun p q h h' => by rw [map_add]; exact add_mem h h') fun e a ha => ?_
  rw [partialEven_monomial, if_pos (isAllowed_of_two hn e)]
  rcases Nat.eq_zero_or_pos (e l) with h | h
  · simp [h]
  · refine Submodule.smul_of_tower_mem _ _ (monomial_mem_deg ha ?_)
    have hw := congrArg (weight n) (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 h) :
      e - Finsupp.single l 1 + Finsupp.single l 1 = e)
    rw [weight_add, weight_single, hn l, one_mul] at hw
    omega

theorem partialEven_coeff (l : ι) (a : B.obj.carrier) :
    partialEven l (monomial B n 0 a) = 0 := by
  rw [partialEven_monomial, if_pos (isAllowed_of_two hn 0), Finsupp.zero_apply, zero_smul]

omit [LinearOrder ι] in
theorem partialEven_mem_monomialsIn (l : ι) {s : Set ι} {p : FreeExtension B n}
    (hp : p ∈ monomialsIn B n s) : partialEven l p ∈ monomialsIn B n s := by
  refine monomialsIn_induction (C := fun p => partialEven l p ∈ monomialsIn B n s) hp (by simp)
    (fun p q h h' => by rw [map_add]; exact add_mem h h') fun e i a _ he => ?_
  rw [partialEven_monomial, if_pos (isAllowed_of_two hn e)]
  exact Submodule.smul_of_tower_mem _ _
    (monomial_mem_monomialsIn (fun x hx => he (Finsupp.support_tsub hx)) a)

omit [LinearOrder ι] in
theorem coeff_partialEven (l : ι) (e : Exponent n) (p : FreeExtension B n) :
    coeff e (partialEven l p) = (e.1 l + 1) •
      coeff ⟨e.1 + Finsupp.single l 1, isAllowed_of_two hn _⟩ p := by
  induction p using induction_homogeneous with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq, smul_add]
  | mono f i a _ =>
    rw [partialEven_monomial, if_pos (isAllowed_of_two hn f), map_nsmul]
    by_cases hf : f = e.1 + Finsupp.single l 1
    · subst hf
      rw [add_tsub_cancel_right, coeff_monomial_self,
        coeff_monomial_self ⟨e.1 + Finsupp.single l 1, isAllowed_of_two hn _⟩]
      simp
    · rw [coeff_monomial_of_ne (e := ⟨e.1 + Finsupp.single l 1, isAllowed_of_two hn _⟩) hf,
        smul_zero]
      rcases Nat.eq_zero_or_pos (f l) with h | h
      · rw [h, zero_smul]
      · rw [coeff_monomial_of_ne, smul_zero]
        intro h'
        exact hf (by rw [← h', tsub_add_cancel_of_le (Finsupp.single_le_iff.2 h)])

variable [Algebra ℚ k]

/-- The kernel of a partial derivative. -/
theorem mem_monomialsIn_of_partialEven_eq_zero {l : ι} {s : Set ι} {p : FreeExtension B n}
    (hp : p ∈ monomialsIn B n (insert l s)) (h : partialEven l p = 0) :
    p ∈ monomialsIn B n s := by
  refine (Finsupp.mem_supported _ _).2 fun e he x hx => ?_
  rcases (Finsupp.mem_supported _ _).1 hp he hx with rfl | hxs
  swap
  · exact hxs
  exfalso
  have hpos : Finsupp.single x 1 ≤ e.1 := Finsupp.single_le_iff.2
    (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hx))
  have h0 := coeff_partialEven hn x ⟨e.1 - Finsupp.single x 1, isAllowed_of_two hn _⟩ p
  rw [h, map_zero] at h0
  have hc : coeff e p = 0 := by
    have he' : (⟨e.1 - Finsupp.single x 1 + Finsupp.single x 1, isAllowed_of_two hn _⟩ :
        Exponent n) = e := Subtype.ext (tsub_add_cancel_of_le hpos)
    rw [he'] at h0
    let m : ℕ := (e.1 - Finsupp.single x 1 : ι →₀ ℕ) x + 1
    have hm : IsUnit ((m : k)) := by
      have h₁ : (m : k) = algebraMap ℚ k (m : ℚ) := (map_natCast _ m).symm
      rw [h₁]
      exact (isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _))).map _
    obtain ⟨c, hc⟩ := hm.exists_left_inv
    have := congrArg (c • ·) h0
    rw [smul_zero, ← Nat.cast_smul_eq_nsmul k, smul_smul, hc, one_smul] at this
    exact this.symm
  exact Finsupp.mem_support_iff.1 he hc

/-- The partial derivatives are onto, in each degree and set of generators. -/
theorem exists_partialEven_eq {l : ι} {s : Set ι} (hl : l ∈ s) {N : ℤ} {p : FreeExtension B n}
    (hp : p ∈ monomialsIn B n s) (hpN : p ∈ deg B n N) :
    ∃ q ∈ monomialsIn B n s, q ∈ deg B n (N + 2) ∧ partialEven l q = p := by
  classical
  let M : Submodule k (FreeExtension B n) :=
    ((monomialsIn B n s) ⊓ deg B n (N + 2)).map (partialEven l)
  suffices h : p ∈ M by
    obtain ⟨q, hq, hqp⟩ := h
    exact ⟨q, hq.1, hq.2, hqp⟩
  have h : (p : Exponent n →₀ B.obj.carrier).sum Finsupp.single = p :=
    Finsupp.sum_single (p : Exponent n →₀ B.obj.carrier)
  rw [← h]
  refine Finset.sum_induction _ (· ∈ M) (fun _ _ => add_mem) (zero_mem _) fun e he => ?_
  have ha := hpN e
  have hes : ↑e.1.support ⊆ s := (Finsupp.mem_supported _ _).1 hp he
  obtain ⟨a, hpe⟩ : ∃ a, DFunLike.coe (F := Exponent n →₀ B.obj.carrier) p e = a := ⟨_, rfl⟩
  rw [hpe, ← monomial_coe]
  change coeff e p ∈ _ at ha
  rw [show coeff e p = a from hpe] at ha
  let m : ℕ := e.1 l + 1
  have hm : IsUnit ((m : k)) := by
    have h₁ : (m : k) = algebraMap ℚ k (m : ℚ) := (map_natCast _ m).symm
    rw [h₁]
    exact (isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _))).map _
  obtain ⟨c, hc⟩ := hm.exists_left_inv
  refine ⟨c • monomial B n (e.1 + Finsupp.single l 1) a, ⟨Submodule.smul_mem _ c
      (monomial_mem_monomialsIn (fun x hx => ?_) a), Submodule.smul_mem _ c
      (monomial_mem_deg ha ?_)⟩, ?_⟩
  · rcases Finset.mem_union.1 (Finsupp.support_add (Finset.mem_coe.1 hx)) with h | h
    · exact hes h
    · rwa [Finset.mem_singleton.1 (Finsupp.support_single_subset h)]
  · rw [weight_add, weight_single, hn l]
    push_cast
    ring
  · rw [map_smul, partialEven_monomial, if_pos (isAllowed_of_two hn _), Finsupp.add_apply,
      Finsupp.single_eq_same, add_tsub_cancel_right, ← Nat.cast_smul_eq_nsmul k, smul_smul, hc,
      one_smul]

end Even

end DerivedGeometry.FreeExtension
