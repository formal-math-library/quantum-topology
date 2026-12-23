import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.LefschetzNumber
import Canon.RepresentationTheory.FiniteReductive.DeligneLusztig
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Deligne–Lusztig induction for a unipotent radical stable under Frobenius

If the unipotent radical `U` of a parabolic subgroup is stable under `F`, then its Deligne–Lusztig
variety is `G^F U`, and Deligne–Lusztig induction is Harish-Chandra induction. Nothing is assumed
on the group `G` but the theorem of Lang for `U` and the number of fixed points of the translates of
`u ↦ l⁻¹ F^n(u) l` on `U`; both hold when `U` is a root subgroup.

## Main results

* `ComplementaryLemmas.deligneLusztigTrace_eq_card_cosets`
* `ComplementaryLemmas.deligneLusztigInduction_eq_harishChandraInduction`
* `ComplementaryLemmas.deligneLusztigInduction_root_eq_harishChandraInduction`: for a root subgroup `U`.
-/

noncomputable section

open Multiplicative Polynomial

namespace ComplementaryLemmas

variable {G : Type*} [Group G] {F : G →* G} {U : Subgroup G}

/-- When `u ↦ u⁻¹ F(u)` maps `U` onto `U`, every point of the Deligne–Lusztig variety of `U` is the
product of a fixed point of `F` and an element of `U`. -/
theorem exists_fixed_inv_mul_mem (hlang : ∀ u ∈ U, ∃ v ∈ U, v⁻¹ * F v = u) {y : G}
    (hy : y ∈ F.deligneLusztigVariety U) :
    ∃ x : F.eqLocus (MonoidHom.id G), (x : G)⁻¹ * y ∈ U := by
  obtain ⟨v, hv, h⟩ := hlang _ hy
  refine ⟨⟨y * v⁻¹, ?_⟩, by simpa using hv⟩
  have h' : F v = v * (y⁻¹ * F y) := by rw [← inv_mul_eq_iff_eq_mul, h]; rfl
  show F (y * v⁻¹) = y * v⁻¹
  rw [map_mul, map_inv, h']
  group

/-- A power of `F` commutes with the multiplication by a fixed point of `F`. -/
theorem iterate_fixed_mul (x : F.eqLocus (MonoidHom.id G)) (u : G) (n : ℕ) :
    F^[n] (x * u) = x * F^[n] u := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hx : F x = x := x.2
    rw [Function.iterate_succ_apply', ih, map_mul, hx, Function.iterate_succ_apply']

/-- The fixed points of `g F^n l` on the Deligne–Lusztig variety of an `F`-stable subgroup `U` with
`u ↦ u⁻¹ F(u)` onto, when each translate of `u ↦ l⁻¹ F^n(u) l` has the same number of fixed
points on `U`. -/
theorem card_mul_deligneLusztigFixedPoints (hF : ∀ u ∈ U, F u ∈ U)
    (hlang : ∀ u ∈ U, ∃ v ∈ U, v⁻¹ * F v = u) (g : G) {l : G} (hl : ∀ u ∈ U, l⁻¹ * u * l ∈ U)
    {n N : ℕ} (hN₀ : N ≠ 0)
    (hN : ∀ w ∈ U, Nat.card {u : U // w * (l⁻¹ * F^[n] u * l) = u} = N) :
    Nat.card (U.subgroupOf (F.eqLocus (MonoidHom.id G))) * deligneLusztigFixedPoints F U g l n =
      Nat.card {x : F.eqLocus (MonoidHom.id G) // (x : G)⁻¹ * g * x * l ∈ U} * N := by
  have hFn : ∀ u ∈ U, F^[n] u ∈ U := fun u hu => by
    clear hN
    induction n with
    | zero => exact hu
    | succ n ih => exact Function.iterate_succ_apply' F n u ▸ hF _ ih
  -- pairs of a fixed point `x` of `F` and an element `u` of `U` whose product is a fixed point
  let T := {p : F.eqLocus (MonoidHom.id G) × U // g * F^[n] (p.1 * p.2) * l = p.1 * p.2}
  have h₁ : Nat.card T = Nat.card (U.subgroupOf (F.eqLocus (MonoidHom.id G))) *
      deligneLusztigFixedPoints F U g l n := by
    choose! x hx using fun y (hy : y ∈ F.deligneLusztigVariety U) =>
      exists_fixed_inv_mul_mem hlang hy
    have hmem : ∀ p : F.eqLocus (MonoidHom.id G) × U,
        (p.1 * p.2 : G) ∈ F.deligneLusztigVariety U := fun p => by
      have hp : F p.1 = p.1 := p.1.2
      show (p.1 * p.2 : G)⁻¹ * F (p.1 * p.2) ∈ U
      rw [map_mul, hp, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
      exact U.mul_mem (U.inv_mem p.2.2) (hF _ p.2.2)
    rw [deligneLusztigFixedPoints, ← Nat.card_prod]
    exact Nat.card_congr
      { toFun p := ⟨⟨(x (p.1.1 * p.1.2))⁻¹ * p.1.1, by
            have := U.mul_mem (hx _ (hmem p.1)) (U.inv_mem p.1.2.2)
            rwa [← mul_assoc, mul_inv_cancel_right] at this⟩, p.1.1 * p.1.2, hmem p.1, p.2⟩
        invFun p := ⟨(x p.2 * p.1, ⟨(p.1 : G)⁻¹ * ((x p.2 : G)⁻¹ * p.2),
            U.mul_mem (U.inv_mem p.1.2) (hx _ p.2.2.1)⟩), by
          have h : ((x p.2 * p.1 : F.eqLocus (MonoidHom.id G)) : G) *
              ((p.1 : G)⁻¹ * ((x p.2 : G)⁻¹ * p.2)) = p.2 := by
            rw [Subgroup.coe_mul, mul_assoc, mul_inv_cancel_left, mul_inv_cancel_left]
          rw [h]
          exact p.2.2.2⟩
        left_inv p := Subtype.ext <| Prod.ext
          (by
            simp only
            exact mul_inv_cancel_left _ _)
          (Subtype.ext (by
            simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, inv_inv]
            group))
        right_inv p := by
          have h : ((x p.2 * p.1 : F.eqLocus (MonoidHom.id G)) : G) *
              ((p.1 : G)⁻¹ * ((x p.2 : G)⁻¹ * p.2)) = p.2 := by
            rw [Subgroup.coe_mul, mul_assoc, mul_inv_cancel_left, mul_inv_cancel_left]
          refine Prod.ext (Subtype.ext ?_) (Subtype.ext h)
          simp only [h]
          exact inv_mul_cancel_left _ _ }
  rw [← h₁]
  have hT : ∀ p : F.eqLocus (MonoidHom.id G) × U, g * F^[n] (p.1 * p.2) * l = p.1 * p.2 ↔
      (p.1 : G)⁻¹ * g * p.1 * l * (l⁻¹ * F^[n] p.2 * l) = p.2 := fun p => by
    rw [iterate_fixed_mul, ← inv_mul_eq_iff_eq_mul]
    simp only [mul_assoc, mul_inv_cancel_left]
  have e : T ≃ Σ x : {x : F.eqLocus (MonoidHom.id G) // (x : G)⁻¹ * g * x * l ∈ U},
      {u : U // (x.1 : G)⁻¹ * g * x.1 * l * (l⁻¹ * F^[n] u * l) = u} :=
    { toFun p := ⟨⟨p.1.1, by
          have h := U.mul_mem p.1.2.2 (U.inv_mem (hl _ (hFn _ p.1.2.2)))
          rwa [← eq_mul_inv_of_mul_eq ((hT p.1).1 p.2)] at h⟩, p.1.2, (hT p.1).1 p.2⟩
      invFun p := ⟨(p.1, p.2), (hT (p.1, p.2)).2 p.2.2⟩
      left_inv p := rfl
      right_inv p := rfl }
  rw [Nat.card_congr (e.trans (Equiv.sigmaEquivProdOfEquiv fun x =>
    have := Nat.finite_of_card_ne_zero ((hN _ x.2).trans_ne hN₀)
    Finite.equivFinOfCardEq (hN _ x.2))), Nat.card_prod, Nat.card_fin]

/-- The fixed points `x` of `F` with `x⁻¹ g x l ∈ U` form cosets of the fixed points in `U`. -/
theorem card_eq_card_mul_card_cosets (g : G) {l : G} (hl : ∀ u ∈ U, l⁻¹ * u * l ∈ U) :
    Nat.card {x : F.eqLocus (MonoidHom.id G) // (x : G)⁻¹ * g * x * l ∈ U} =
      Nat.card (U.subgroupOf (F.eqLocus (MonoidHom.id G))) *
        Nat.card ((QuotientGroup.mk : F.eqLocus (MonoidHom.id G) →
          F.eqLocus (MonoidHom.id G) ⧸ U.subgroupOf (F.eqLocus (MonoidHom.id G))) ''
            {x | (x : G)⁻¹ * g * x * l ∈ U}) := by
  rw [← Nat.card_prod, ← Nat.card_congr (QuotientGroup.preimageMkEquivSubgroupProdSet _ _)]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ⟨fun hx => ⟨x, hx, rfl⟩, ?_⟩)
  rintro ⟨y, hy : (y : G)⁻¹ * g * y * l ∈ U, hyx⟩
  have hv : y⁻¹ * x ∈ U.subgroupOf _ := QuotientGroup.eq.1 hyx
  rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv] at hv
  have h := U.mul_mem (U.mul_mem (U.inv_mem hv) hy) (hl _ hv)
  convert h using 1
  group

/-- For an `F`-stable subgroup `U` the trace of `(g, l)` is the number of the cosets `x U^F` of
fixed points `x` of `F` with `x⁻¹ g x l ∈ U`. -/
theorem deligneLusztigTrace_eq_card_cosets (hF : U.map F = U)
    (hlang : ∀ u ∈ U, ∃ v ∈ U, v⁻¹ * F v = u) [Finite (U.subgroupOf (F.eqLocus (MonoidHom.id G)))]
    (g : G) {l : G} (hl : ∀ u ∈ U, l⁻¹ * u * l ∈ U) {Q : ℕ} (hQ : Q ≠ 0)
    (hN : ∀ n ≠ 0, ∀ w ∈ U, Nat.card {u : U // w * (l⁻¹ * F^[n] u * l) = u} = Q ^ n) :
    deligneLusztigTrace F U g l =
      Nat.card ((QuotientGroup.mk : F.eqLocus (MonoidHom.id G) →
          F.eqLocus (MonoidHom.id G) ⧸ U.subgroupOf (F.eqLocus (MonoidHom.id G))) ''
            {x | (x : G)⁻¹ * g * x * l ∈ U}) := by
  have hper : Function.minimalPeriod (Subgroup.map F) U = 1 :=
    Function.minimalPeriod_eq_one_iff_isFixedPt.2 hF
  set M : ℕ := Nat.card ((QuotientGroup.mk : F.eqLocus (MonoidHom.id G) →
    F.eqLocus (MonoidHom.id G) ⧸ U.subgroupOf (F.eqLocus (MonoidHom.id G))) ''
      {x | (x : G)⁻¹ * g * x * l ∈ U}) with hM
  refine IsLefschetzNumber.lefschetzNumber_eq (isLefschetzNumber_of_sum {()} (fun _ => (Q : ℂ))
    (fun _ => (M : ℂ)) (by simpa using hQ) (fun n hn => ?_) (by simp))
  have h := card_mul_deligneLusztigFixedPoints (fun u hu => hF ▸ Subgroup.mem_map_of_mem F hu)
    hlang g hl (pow_ne_zero n hQ) (hN n (by omega))
  rw [card_eq_card_mul_card_cosets g hl, mul_assoc] at h
  simp only [hper, one_mul, Nat.eq_of_mul_eq_mul_left Nat.card_pos h]
  simp [hM]

/-- Deligne–Lusztig induction for an `F`-stable subgroup `U` is Harish-Chandra induction. -/
theorem deligneLusztigInduction_eq_harishChandraInduction (K : Type*) [Field K] [CharZero K]
    [Fintype (F.eqLocus (MonoidHom.id G))] {L : Subgroup G} (hF : U.map F = U)
    (hlang : ∀ u ∈ U, ∃ v ∈ U, v⁻¹ * F v = u) (hL : ∀ l ∈ L, ∀ u ∈ U, l⁻¹ * u * l ∈ U) {Q : ℕ}
    (hQ : Q ≠ 0) (hN : ∀ l ∈ L, F l = l → ∀ n ≠ 0, ∀ w ∈ U,
      Nat.card {u : U // w * (l⁻¹ * F^[n] u * l) = u} = Q ^ n) :
    deligneLusztigInduction F U L K =
      harishChandraInduction K (U.subgroupOf (F.eqLocus (MonoidHom.id G)))
        (L.subgroupOf (F.eqLocus (MonoidHom.id G))) := by
  have h : (fun gl : F.eqLocus (MonoidHom.id G) × L.subgroupOf (F.eqLocus (MonoidHom.id G)) =>
      (deligneLusztigTrace F U gl.1 (gl.2 : F.eqLocus (MonoidHom.id G)) : K)) =
      harishChandraCharacter K (U.subgroupOf (F.eqLocus (MonoidHom.id G)))
        (L.subgroupOf (F.eqLocus (MonoidHom.id G))) := funext fun gl => by
    have hcard : (Nat.card (U.subgroupOf (F.eqLocus (MonoidHom.id G))) : K) ≠ 0 :=
      Nat.cast_ne_zero.2 Nat.card_pos.ne'
    have hl : ((gl.2 : F.eqLocus (MonoidHom.id G)) : G) ∈ L := gl.2.2
    have h := card_eq_card_mul_card_cosets (F := F) (gl.1 : G) (hL _ hl)
    rw [deligneLusztigTrace_eq_card_cosets hF hlang (gl.1 : G) (hL _ hl) hQ
      (hN _ hl gl.2.1.2), harishChandraCharacter, ← div_eq_inv_mul, eq_div_iff hcard, mul_comm]
    exact_mod_cast h.symm
  unfold deligneLusztigInduction harishChandraInduction
  rw [h]
  congr!

/-- Over an algebraically closed field `k` the equation `w + a b ^ q = b` with `a ≠ 0` has `q`
solutions when `q > 1` is zero in `k`. -/
theorem card_add_mul_pow_eq {k : Type*} [Field k] [IsAlgClosed k] {q : ℕ} (hq : 1 < q)
    (hk : (q : k) = 0) {a : k} (ha : a ≠ 0) (w : k) :
    Nat.card {b : k // w + a * b ^ q = b} = q := by
  classical
  let P : k[X] := C a * X ^ q + (C w - X)
  have hlt : (C w - X : k[X]).degree < (C a * X ^ q).degree := by
    rw [degree_C_mul_X_pow q ha]
    refine (degree_sub_le _ _).trans_lt (max_lt (degree_C_le.trans_lt ?_) ?_)
    · exact_mod_cast (by omega : 0 < q)
    · rw [degree_X]
      exact_mod_cast hq
  have hdeg : P.natDegree = q := by
    rw [natDegree_eq_of_degree_eq (degree_add_eq_left_of_degree_lt hlt),
      natDegree_C_mul_X_pow q a ha]
  have hP : P ≠ 0 := fun h => by
    rw [h, natDegree_zero] at hdeg
    omega
  have hsep : P.Separable := by
    have : P.derivative = -1 := by
      simp [P, derivative_X_pow, hk]
    rw [Polynomial.Separable, this]
    exact isCoprime_one_right.neg_right
  have h := card_rootSet_eq_natDegree (K := k) hsep (IsAlgClosed.splits _)
  rw [hdeg, ← Nat.card_eq_fintype_card] at h
  refine Eq.trans (Nat.card_congr (Equiv.subtypeEquivRight fun b => ?_)) h
  rw [mem_rootSet_of_ne hP]
  simp only [P, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, Algebra.algebraMap_self,
    RingHom.id_apply]
  constructor <;> intro h <;> linear_combination h

/-- The powers of `F` on a root subgroup on which `F` raises the coordinate to the power `q`. -/
theorem iterate_root {k : Type*} [Field k] {q : ℕ} {x : Multiplicative k →* G}
    (hF : ∀ b, F (x (ofAdd b)) = x (ofAdd (b ^ q))) (n : ℕ) (b : k) :
    F^[n] (x (ofAdd b)) = x (ofAdd (b ^ q ^ n)) := by
  induction n with
  | zero => rw [pow_zero, pow_one, Function.iterate_zero_apply]
  | succ n ih => rw [Function.iterate_succ_apply', ih, hF, pow_succ, pow_mul]

/-- Deligne–Lusztig induction is Harish-Chandra induction when the unipotent radical is a root
subgroup on which `F` raises the coordinate to the power `q`. -/
theorem deligneLusztigInduction_root_eq_harishChandraInduction (K : Type*) [Field K] [CharZero K]
    [Fintype (F.eqLocus (MonoidHom.id G))] {k : Type*} [Field k] [IsAlgClosed k] {q : ℕ}
    (hq : 1 < q) (hk : (q : k) = 0) {x : Multiplicative k →* G} (hx : Function.Injective x)
    (hF : ∀ b, F (x (ofAdd b)) = x (ofAdd (b ^ q))) {L : Subgroup G}
    (hL : ∀ l ∈ L, ∃ c : k, c ≠ 0 ∧ ∀ b, l⁻¹ * x (ofAdd b) * l = x (ofAdd (c * b))) :
    deligneLusztigInduction F x.range L K =
      harishChandraInduction K (x.range.subgroupOf (F.eqLocus (MonoidHom.id G)))
        (L.subgroupOf (F.eqLocus (MonoidHom.id G))) := by
  refine deligneLusztigInduction_eq_harishChandraInduction K (Q := q) ?_ ?_ ?_ (by omega) ?_
  · ext u
    constructor
    · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
      exact ⟨ofAdd (b.toAdd ^ q), (hF b.toAdd).symm⟩
    · rintro ⟨b, rfl⟩
      obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq b.toAdd (by omega : 0 < q)
      exact ⟨x (ofAdd c), ⟨_, rfl⟩, by rw [hF, hc]; rfl⟩
  · rintro _ ⟨b, rfl⟩
    have := card_add_mul_pow_eq hq hk one_ne_zero (-b.toAdd)
    obtain ⟨⟨c, hc⟩⟩ := (Nat.card_ne_zero.1 (this.trans_ne (by omega))).1
    refine ⟨x (ofAdd c), ⟨_, rfl⟩, ?_⟩
    rw [hF, ← map_inv, ← map_mul]
    congr 1
    show -c + c ^ q = b.toAdd
    linear_combination hc
  · rintro l hl _ ⟨b, rfl⟩
    obtain ⟨c, -, hc⟩ := hL l hl
    exact ⟨_, (hc b.toAdd).symm⟩
  · rintro l hl - n hn _ ⟨w, rfl⟩
    obtain ⟨c, hc, hcl⟩ := hL l hl
    have hqn : 1 < q ^ n := one_lt_pow₀ hq hn
    refine Eq.trans (Nat.card_congr ?_) (card_add_mul_pow_eq hqn
      (by rw [Nat.cast_pow, hk, zero_pow hn]) hc w.toAdd)
    refine (Equiv.subtypeEquiv ((ofAdd : k ≃ Multiplicative k).trans
      (MonoidHom.ofInjective hx).toEquiv) fun b => ?_).symm
    show _ ↔ x w * (l⁻¹ * F^[n] (x (ofAdd b)) * l) = x (ofAdd b)
    rw [iterate_root hF, hcl, ← map_mul, hx.eq_iff]
    exact Iff.rfl

end ComplementaryLemmas
