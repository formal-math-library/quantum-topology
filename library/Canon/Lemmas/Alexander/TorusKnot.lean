/-
The Alexander polynomials of the torus knots.
-/
import Canon.Lemmas.Alexander.FoxCrowell
import Canon.Lemmas.Alexander.GroupPolynomial
import Canon.Lemmas.Alexander.SpacePolynomial
import Canon.Lemmas.Knot.TorusKnotGroup

/-!
# The Alexander polynomials of the torus knots

For coprime nonzero integers `p` and `q`, the Alexander polynomial of the torus knot `T(p, q)` is

`(t ^ (p q) - 1) (t - 1) / ((t ^ p - 1) (t ^ q - 1))`,

up to units `± t ^ k`.  The group of the knot is `⟨x, y | x ^ p = y ^ q⟩`
(`Canon.Lemmas.Knot.TorusKnotGroup`); it maps onto the infinite cyclic group by `x ↦ t ^ q`,
`y ↦ t ^ p`, with kernel the commutator subgroup.  The Alexander matrix of this presentation has
one row, with entries `(t ^ (p q) - 1) / (t ^ q - 1)` and `-(t ^ (p q) - 1) / (t ^ p - 1)`, and
these two entries generate the principal ideal of the quotient above, because
`(t ^ p - 1) / (t - 1)` and `(t ^ q - 1) / (t - 1)` generate the unit ideal.  By the theorem of
Fox and Crowell (`Canon.Lemmas.Alexander.FoxCrowell`) the generators of this ideal are the orders
of the Alexander module.

## Main results

* `Alexander.ker_torusGroupHom`: the abelianisation of `⟨x, y | x ^ p = y ^ q⟩` is infinite
  cyclic, through `x ↦ t ^ q`, `y ↦ t ^ p`.
* `Alexander.isAlexanderPolynomialOfGroup_torusGroup_iff`: the Alexander polynomials of the group
  `⟨x, y | x ^ p = y ^ q⟩`.
* `Alexander.isAlexanderPolynomial_torusKnot_complement_iff`: the Alexander polynomials of the
  complement of the torus knot `Knot.torusKnot p q h`.
* `Alexander.isAlexanderPolynomial_torusKnot_two_three_complement_iff`: the Alexander polynomials
  of the trefoil `T(2, 3)` are the Laurent polynomials `± t ^ k (t ^ 2 - t + 1)`; likewise for
  `T(3, 2)` and its mirror image `T(-3, 2)`, and `t ^ 4 - t ^ 3 + t ^ 2 - t + 1` for `T(2, 5)`.
* `Alexander.not_isAlexanderPolynomial_torusKnot_two_three_complement_of_isUnit`: no unit is an
  Alexander polynomial of the trefoil.
-/

open LaurentPolynomial

namespace Alexander

/-! ### The group `⟨x, y | x ^ p = y ^ q⟩` and its map to the integers -/

section Group

variable (p q : ℤ)

/-- The relator `x ^ p * (y ^ q)⁻¹` is killed by the assignment `x ↦ t ^ q`, `y ↦ t ^ p`. -/
theorem lift_zpowRelator_eq_one :
    ∀ r ∈ ({FreeGroup.zpowRelator p q} : Set (FreeGroup (Fin 2))),
      FreeGroup.lift ![Multiplicative.ofAdd q, Multiplicative.ofAdd p] r = 1 := by
  intro r hr
  rw [Set.mem_singleton_iff] at hr
  subst hr
  rw [FreeGroup.zpowRelator, map_mul, map_inv, map_zpow, map_zpow, FreeGroup.lift_apply_of,
    FreeGroup.lift_apply_of, mul_inv_eq_one]
  change Multiplicative.ofAdd q ^ p = Multiplicative.ofAdd p ^ q
  rw [← Int.ofAdd_mul, ← Int.ofAdd_mul, mul_comm]

/-- The homomorphism from the group `⟨x, y | x ^ p = y ^ q⟩` to the infinite cyclic group `⟨t⟩`
with `x ↦ t ^ q` and `y ↦ t ^ p`. -/
noncomputable def torusGroupHom :
    PresentedGroup {FreeGroup.zpowRelator p q} →* Multiplicative ℤ :=
  PresentedGroup.toGroup (lift_zpowRelator_eq_one p q)

/-- The homomorphism sends `x` to `t ^ q`. -/
theorem torusGroupHom_of_zero :
    torusGroupHom p q (PresentedGroup.of 0) = Multiplicative.ofAdd q :=
  PresentedGroup.toGroup.of (lift_zpowRelator_eq_one p q)

/-- The homomorphism sends `y` to `t ^ p`. -/
theorem torusGroupHom_of_one :
    torusGroupHom p q (PresentedGroup.of 1) = Multiplicative.ofAdd p :=
  PresentedGroup.toGroup.of (lift_zpowRelator_eq_one p q)

variable {p q}

/-- For coprime `p` and `q` the homomorphism `x ↦ t ^ q`, `y ↦ t ^ p` is surjective. -/
theorem surjective_torusGroupHom (h : IsCoprime p q) :
    Function.Surjective (torusGroupHom p q) := by
  obtain ⟨u, w, huw⟩ := h
  intro z
  refine ⟨(PresentedGroup.of 0 ^ w * PresentedGroup.of 1 ^ u) ^ Multiplicative.toAdd z, ?_⟩
  rw [map_zpow, map_mul, map_zpow, map_zpow, torusGroupHom_of_zero, torusGroupHom_of_one,
    ← Int.ofAdd_mul, ← Int.ofAdd_mul, ← ofAdd_add]
  have h1 : q * w + p * u = 1 := by linarith
  rw [h1, ← Int.ofAdd_mul, one_mul, ofAdd_toAdd]

/-- For coprime `p` and `q` the kernel of the homomorphism `x ↦ t ^ q`, `y ↦ t ^ p` is the
commutator subgroup: the group `⟨x, y | x ^ p = y ^ q⟩` has infinite cyclic abelianisation. -/
theorem ker_torusGroupHom (h : IsCoprime p q) :
    (torusGroupHom p q).ker = commutator (PresentedGroup {FreeGroup.zpowRelator p q}) := by
  obtain ⟨u, w, huw⟩ := h
  apply le_antisymm
  · intro g hg
    rw [← Abelianization.ker_of, MonoidHom.mem_ker]
    have hrel : (Abelianization.of (PresentedGroup.of 0 :
        PresentedGroup {FreeGroup.zpowRelator p q})) ^ p =
        Abelianization.of (PresentedGroup.of 1) ^ q := by
      rw [← map_zpow, ← map_zpow, PresentedGroup.of_zero_zpow_eq_of_one_zpow]
    have key : ((zpowersHom (Abelianization (PresentedGroup {FreeGroup.zpowRelator p q})))
        (Abelianization.of (PresentedGroup.of 0) ^ w *
          Abelianization.of (PresentedGroup.of 1) ^ u)).comp
        (Abelianization.lift (torusGroupHom p q)) = MonoidHom.id _ := by
      apply Abelianization.hom_ext
      apply PresentedGroup.ext
      intro i
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, Abelianization.lift_apply_of,
        MonoidHom.comp_apply, MonoidHom.id_apply, zpowersHom_apply]
      fin_cases i
      · change (_ * _) ^ Multiplicative.toAdd (torusGroupHom p q (PresentedGroup.of 0)) =
          Abelianization.of (PresentedGroup.of 0)
        rw [torusGroupHom_of_zero, toAdd_ofAdd, mul_zpow, ← zpow_mul, ← zpow_mul,
          mul_comm u q, zpow_mul _ q u, ← hrel, ← zpow_mul, ← zpow_add]
        have h1 : w * q + p * u = 1 := by linarith
        rw [h1, zpow_one]
      · change (_ * _) ^ Multiplicative.toAdd (torusGroupHom p q (PresentedGroup.of 1)) =
          Abelianization.of (PresentedGroup.of 1)
        rw [torusGroupHom_of_one, toAdd_ofAdd, mul_zpow, ← zpow_mul, ← zpow_mul,
          mul_comm w p, zpow_mul _ p w, hrel, ← zpow_mul, ← zpow_add]
        have h1 : q * w + u * p = 1 := by linarith
        rw [h1, zpow_one]
    have h2 := DFunLike.congr_fun key (Abelianization.of g)
    rw [MonoidHom.comp_apply, Abelianization.lift_apply_of, MonoidHom.mem_ker.1 hg, map_one,
      MonoidHom.id_apply] at h2
    exact h2.symm
  · exact Abelianization.commutator_subset_ker _

end Group

/-! ### The polynomials `(t ^ n - 1) / (t - 1)` -/

section GeomDvd

/-- `(t ^ n - 1) / (t - 1)` is not zero for `n ≠ 0`. -/
theorem geom_ne_zero {n : ℤ} (hn : n ≠ 0) : geom n ≠ 0 := by
  intro h
  have h1 := geom_mul n
  rw [h, zero_mul] at h1
  have h2 : (T n : ℤ[T;T⁻¹]) = T 0 := by
    rw [T_zero]
    exact (sub_eq_zero.1 h1.symm)
  exact hn (LaurentPolynomial.T_injective h2)

/-- `(t ^ n - 1) / (t - 1)` divides `(t ^ (k n) - 1) / (t - 1)`. -/
theorem geom_dvd_geom_mul (k n : ℤ) : geom n ∣ geom (k * n) := by
  induction k using Int.induction_on with
  | zero => rw [zero_mul, geom_zero]; exact dvd_zero _
  | succ k ih =>
    rw [add_mul, one_mul, geom_add]
    exact dvd_add ih (Dvd.intro_left _ rfl)
  | pred k ih =>
    have h1 : geom (-n) = -(T (-n) * geom n) := by
      have h := geom_add (-n) n
      rw [neg_add_cancel, geom_zero] at h
      exact eq_neg_of_add_eq_zero_left h.symm
    have h2 : (-(k : ℤ) - 1) * n = -(k : ℤ) * n + -n := by ring
    rw [h2, geom_add, h1]
    exact dvd_add ih (Dvd.intro_left (T (-(k : ℤ) * n) * -T (-n)) (by ring))

/-- For coprime `p` and `q` the polynomials `(t ^ p - 1) / (t - 1)` and `(t ^ q - 1) / (t - 1)`
generate the unit ideal. -/
theorem exists_mul_geom_add_mul_geom_eq_one {p q : ℤ} (h : IsCoprime p q) :
    ∃ a b : ℤ[T;T⁻¹], a * geom p + b * geom q = 1 := by
  obtain ⟨u, w, huw⟩ := h
  obtain ⟨a, ha⟩ := geom_dvd_geom_mul u p
  obtain ⟨b, hb⟩ := geom_dvd_geom_mul w q
  refine ⟨a, T (u * p) * b, ?_⟩
  have h1 := geom_add (u * p) (w * q)
  rw [huw, geom_one, ha, hb] at h1
  rw [h1]
  ring

end GeomDvd

/-! ### Fox derivatives of powers of a generator -/

section FoxPower

variable {α : Type*} [DecidableEq α] (ψ : FreeGroup α →* Multiplicative ℤ)

/-- The abelianised Fox differential of a power of a generator vanishes at the other
generators. -/
theorem laurentRow_of_zpow_apply_of_ne {a j : α} (hj : j ≠ a) (n : ℤ) :
    laurentRow ψ (FreeGroup.of a ^ n) j = 0 := by
  have h := laurentRow_zpow_mem ψ
    (LinearMap.ker (LinearMap.proj j : (α → ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹]))
    (u := FreeGroup.of a) (by
      rw [LinearMap.mem_ker, laurentRow_of]
      exact Pi.single_eq_of_ne hj 1) n
  exact h

/-- The abelianised Fox derivative of `x ^ n` with respect to `x`, for `ψ x = t ^ s`, is
`(t ^ (n s) - 1) / (t ^ s - 1)`. -/
theorem laurentRow_of_zpow_apply_self_mul_geom [Fintype α] (a : α) (n : ℤ) :
    laurentRow ψ (FreeGroup.of a ^ n) a * geom (Multiplicative.toAdd (ψ (FreeGroup.of a))) =
      geom (n * Multiplicative.toAdd (ψ (FreeGroup.of a))) := by
  have h := laurentRow_dotProduct_geom ψ (FreeGroup.of a ^ n)
  rw [dotProduct, Finset.sum_eq_single a (fun j _ hj => by
    rw [laurentRow_of_zpow_apply_of_ne ψ hj, zero_mul]) (fun ha => absurd (Finset.mem_univ a) ha),
    map_zpow, toAdd_zpow, smul_eq_mul] at h
  exact h

end FoxPower

/-! ### The Alexander matrix of `⟨x, y | x ^ p = y ^ q⟩` -/

section TorusGroup

variable {p q : ℤ}

/-- The first elementary ideal of the Alexander matrix of the presentation
`⟨x, y | x ^ p = y ^ q⟩`, for coprime nonzero `p` and `q` and `x ↦ t ^ q`, `y ↦ t ^ p`, is
principal, generated by the quotient of `(t ^ (p q) - 1) / (t - 1)` by the product of
`(t ^ p - 1) / (t - 1)` and `(t ^ q - 1) / (t - 1)`. -/
theorem exists_elementaryIdeal_one_torusGroup (h : IsCoprime p q) (hp : p ≠ 0) (hq : q ≠ 0) :
    ∃ Δ : ℤ[T;T⁻¹], Δ * (geom p * geom q) = geom (p * q) ∧
      (laurentMatrix (fun _ : Unit => FreeGroup.zpowRelator p q)
        ((torusGroupHom p q).comp
          (PresentedGroup.mk {FreeGroup.zpowRelator p q}))).elementaryIdeal 1 =
        Ideal.span {Δ} := by
  set ψ : FreeGroup (Fin 2) →* Multiplicative ℤ :=
    (torusGroupHom p q).comp (PresentedGroup.mk {FreeGroup.zpowRelator p q}) with hψ
  have hψ0 : ψ (FreeGroup.of 0) = Multiplicative.ofAdd q := torusGroupHom_of_zero p q
  have hψ1 : ψ (FreeGroup.of 1) = Multiplicative.ofAdd p := torusGroupHom_of_one p q
  have hA : laurentRow ψ (FreeGroup.of 0 ^ p) 0 * geom q = geom (p * q) := by
    have h1 := laurentRow_of_zpow_apply_self_mul_geom ψ 0 p
    rwa [hψ0, toAdd_ofAdd] at h1
  have hB : laurentRow ψ (FreeGroup.of 1 ^ q) 1 * geom p = geom (p * q) := by
    have h1 := laurentRow_of_zpow_apply_self_mul_geom ψ 1 q
    rwa [hψ1, toAdd_ofAdd, mul_comm q p] at h1
  have hrow : laurentRow ψ (FreeGroup.zpowRelator p q) =
      laurentRow ψ (FreeGroup.of 0 ^ p) - laurentRow ψ (FreeGroup.of 1 ^ q) := by
    have h1 : ψ (FreeGroup.of 0 ^ p) * ψ (FreeGroup.of 1 ^ q)⁻¹ = 1 := by
      rw [← map_mul]
      change ψ (FreeGroup.zpowRelator p q) = 1
      rw [hψ, MonoidHom.comp_apply, PresentedGroup.one_of_mem (Set.mem_singleton _), map_one]
    have h2 : Multiplicative.toAdd (ψ (FreeGroup.of 0 ^ p)) +
        Multiplicative.toAdd (ψ (FreeGroup.of 1 ^ q)⁻¹) = 0 := by
      rw [← toAdd_mul, h1, toAdd_one]
    rw [FreeGroup.zpowRelator, laurentRow_mul, laurentRow_inv, smul_neg, smul_smul, ← T_add, h2,
      T_zero, one_smul, sub_eq_add_neg]
  obtain ⟨a, b, hab⟩ := exists_mul_geom_add_mul_geom_eq_one h
  set A := laurentRow ψ (FreeGroup.of 0 ^ p) 0 with hAdef
  set B := laurentRow ψ (FreeGroup.of 1 ^ q) 1 with hBdef
  have hΔ : (a * A + b * B) * (geom p * geom q) = geom (p * q) := by
    linear_combination (a * geom p) * hA + (b * geom q) * hB + geom (p * q) * hab
  have hAΔ : A = (a * A + b * B) * geom p := by
    apply mul_right_cancel₀ (geom_ne_zero hq)
    linear_combination hA - hΔ
  have hBΔ : B = (a * A + b * B) * geom q := by
    apply mul_right_cancel₀ (geom_ne_zero hp)
    linear_combination hB - hΔ
  have h0 : laurentMatrix (fun _ : Unit => FreeGroup.zpowRelator p q) ψ () 0 = A := by
    rw [laurentMatrix_row, hrow, Pi.sub_apply,
      laurentRow_of_zpow_apply_of_ne ψ (by decide : (0 : Fin 2) ≠ 1), sub_zero]
  have h1 : laurentMatrix (fun _ : Unit => FreeGroup.zpowRelator p q) ψ () 1 = -B := by
    rw [laurentMatrix_row, hrow, Pi.sub_apply,
      laurentRow_of_zpow_apply_of_ne ψ (by decide : (1 : Fin 2) ≠ 0), zero_sub]
  refine ⟨a * A + b * B, hΔ, ?_⟩
  rw [Matrix.elementaryIdeal_eq_span_entries 1 _ (by simp)]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨⟨⟨⟩, j⟩, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_span_singleton]
    fin_cases j
    · change _ ∣ laurentMatrix (fun _ : Unit => FreeGroup.zpowRelator p q) ψ () 0
      rw [h0]
      exact Dvd.intro _ hAΔ.symm
    · change _ ∣ laurentMatrix (fun _ : Unit => FreeGroup.zpowRelator p q) ψ () 1
      rw [h1, dvd_neg]
      exact Dvd.intro _ hBΔ.symm
  · rw [Ideal.span_singleton_le_iff_mem]
    have h2 : a * A + b * B = a * laurentMatrix (fun _ : Unit => FreeGroup.zpowRelator p q) ψ () 0 +
        (-b) * laurentMatrix (fun _ : Unit => FreeGroup.zpowRelator p q) ψ () 1 := by
      rw [h0, h1]
      ring
    rw [h2]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨((), 0), rfl⟩))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨((), 1), rfl⟩))

end TorusGroup

section TorusOrder

variable {p q : ℤ}

/-- The orders of the Alexander module of the group `⟨x, y | x ^ p = y ^ q⟩`, for coprime nonzero
`p` and `q` and `x ↦ t ^ q`, `y ↦ t ^ p`: the Laurent polynomials `d` for which
`d (t ^ p - 1) (t ^ q - 1)` agrees up to a unit with `(t ^ (p q) - 1) (t - 1)`. -/
theorem isOrder_module_torusGroupHom_iff (h : IsCoprime p q) (hp : p ≠ 0) (hq : q ≠ 0)
    (d : ℤ[T;T⁻¹]) :
    _root_.Module.IsOrderB ℤ[T;T⁻¹]
        (Alexander.Module (torusGroupHom p q) (surjective_torusGroupHom h)) d ↔
      Associated (d * ((T p - 1) * (T q - 1))) ((T (p * q) - 1) * (T 1 - 1)) := by
  obtain ⟨Δ, hΔ, hE⟩ := exists_elementaryIdeal_one_torusGroup h hp hq
  have hker : (PresentedGroup.mk {FreeGroup.zpowRelator p q}).ker =
      Subgroup.normalClosure (Set.range fun _ : Unit => FreeGroup.zpowRelator p q) := by
    rw [Set.range_const]
    exact QuotientGroup.ker_mk' _
  rw [isOrder_module_iff_elementaryIdeal_one (fun _ : Unit => FreeGroup.zpowRelator p q)
    (PresentedGroup.mk {FreeGroup.zpowRelator p q}) (PresentedGroup.mk_surjective _) hker
    (torusGroupHom p q) (surjective_torusGroupHom h) d, hE]
  have h1 : (T 1 - 1 : ℤ[T;T⁻¹]) ≠ 0 := by
    intro h2
    have h3 : (T 1 : ℤ[T;T⁻¹]) = T 0 := by rw [T_zero]; exact sub_eq_zero.1 h2
    exact one_ne_zero (LaurentPolynomial.T_injective h3)
  have hc : geom p * geom q ≠ 0 := mul_ne_zero (geom_ne_zero hp) (geom_ne_zero hq)
  have e1 : ∀ x : ℤ[T;T⁻¹], x * ((T p - 1) * (T q - 1)) =
      x * (geom p * geom q) * ((T 1 - 1) * (T 1 - 1)) := by
    intro x
    rw [← geom_mul p, ← geom_mul q]
    ring
  have e2 : (T (p * q) - 1) * (T 1 - 1) = geom (p * q) * ((T 1 - 1) * (T 1 - 1)) := by
    rw [← geom_mul (p * q)]
    ring
  rw [e1, e2]
  constructor
  · rintro ⟨h2, h3⟩
    have h4 : Associated d Δ :=
      associated_of_dvd_dvd (Ideal.span_singleton_le_span_singleton.1 h2) (h3 Δ le_rfl)
    rw [← hΔ]
    exact (h4.mul_right _).mul_right _
  · intro h2
    have h3 : Associated (d * (geom p * geom q)) (Δ * (geom p * geom q)) := by
      rw [hΔ]
      exact h2.of_mul_right (Associated.refl _) (mul_ne_zero h1 h1)
    have h4 : Associated d Δ := h3.of_mul_right (Associated.refl _) hc
    exact ⟨Ideal.span_singleton_le_span_singleton.2 h4.dvd,
      fun e he => (Ideal.span_singleton_le_span_singleton.1 he).trans h4.symm.dvd⟩

/-- `t ^ (-n) - 1` and `t ^ n - 1` agree up to a unit. -/
theorem associated_T_neg_sub_one (n : ℤ) : Associated (T (-n) - 1 : ℤ[T;T⁻¹]) (T n - 1) := by
  refine (Associated.symm ?_)
  have hu : IsUnit (-T (-n) : ℤ[T;T⁻¹]) := (isUnit_T (-n)).neg
  refine ⟨hu.unit, ?_⟩
  rw [IsUnit.unit_spec, mul_neg, sub_mul, ← T_add, add_neg_cancel, T_zero, one_mul]
  ring

/-- **The Alexander polynomials of the group of a torus knot.**  For coprime nonzero `p` and `q`,
the Alexander polynomials of the group `⟨x, y | x ^ p = y ^ q⟩` are the Laurent polynomials `Δ`
for which `Δ (t ^ p - 1) (t ^ q - 1)` agrees up to a unit with `(t ^ (p q) - 1) (t - 1)`. -/
theorem isAlexanderPolynomialOfGroup_torusGroup_iff (h : IsCoprime p q) (hp : p ≠ 0)
    (hq : q ≠ 0) (Δ : ℤ[T;T⁻¹]) :
    IsAlexanderPolynomialOfGroup (PresentedGroup {FreeGroup.zpowRelator p q}) Δ ↔
      Associated (Δ * ((T p - 1) * (T q - 1))) ((T (p * q) - 1) * (T 1 - 1)) := by
  constructor
  · rintro ⟨φ, hφ, hker, hΔ⟩
    rcases eq_or_eq_inv_of_ker_eq (surjective_torusGroupHom h) hφ
      ((ker_torusGroupHom h).trans hker.symm) with rfl | rfl
    · exact (isOrder_module_torusGroupHom_iff h hp hq Δ).1 hΔ
    · have h1 := (isOrder_module_torusGroupHom_iff h hp hq (invert Δ)).1
        ((isOrder_inv_iff (torusGroupHom p q) (surjective_torusGroupHom h) hφ Δ).2 hΔ)
      have h2 := h1.map (invert : ℤ[T;T⁻¹] ≃ₐ[ℤ] ℤ[T;T⁻¹])
      rw [map_mul, map_mul, map_mul, involutive_invert Δ, map_sub, map_sub, map_sub, map_sub,
        map_one, invert_T, invert_T, invert_T, invert_T] at h2
      have h3 : Associated (Δ * ((T p - 1) * (T q - 1)))
          (Δ * ((T (-p) - 1) * (T (-q) - 1))) :=
        Associated.mul_left _
          ((associated_T_neg_sub_one p).symm.mul_mul (associated_T_neg_sub_one q).symm)
      exact (h3.trans h2).trans
        ((associated_T_neg_sub_one (p * q)).mul_mul (associated_T_neg_sub_one 1))
  · intro hΔ
    exact ⟨torusGroupHom p q, surjective_torusGroupHom h, ker_torusGroupHom h,
      (isOrder_module_torusGroupHom_iff h hp hq Δ).2 hΔ⟩

end TorusOrder

/-! ### The Alexander polynomials of the torus knots -/

section TorusKnot

/-- **The Alexander polynomials of a torus knot.**  For coprime nonzero `p` and `q`, the
Alexander polynomials of the complement of the torus knot `T(p, q)` in the 3-sphere are the
Laurent polynomials `Δ` for which `Δ (t ^ p - 1) (t ^ q - 1)` agrees up to a unit `± t ^ k`
with `(t ^ (p q) - 1) (t - 1)`. -/
theorem isAlexanderPolynomial_torusKnot_complement_iff (p q : ℤ) (h : Int.gcd p q = 1)
    (hp : p ≠ 0) (hq : q ≠ 0) (Δ : ℤ[T;T⁻¹]) :
    IsAlexanderPolynomial ↥(Knot.torusKnot p q h).complement Δ ↔
      Associated (Δ * ((T p - 1) * (T q - 1))) ((T (p * q) - 1) * (T 1 - 1)) := by
  have hpc := Knot.pathConnectedSpace_complement_torusKnot p q h
  obtain ⟨x⟩ := hpc.nonempty
  obtain ⟨e⟩ := Knot.nonempty_mulEquiv_fundamentalGroup_complement_torusKnot p q h x
  rw [isAlexanderPolynomial_iff_of_pathConnectedSpace x Δ,
    ← isAlexanderPolynomialOfGroup_torusGroup_iff (Int.isCoprime_iff_gcd_eq_one.2 h) hp hq]
  exact ⟨fun hΔ => hΔ.congr e, fun hΔ => hΔ.congr e.symm⟩

/-- `t ^ n - 1` is not zero for `n ≠ 0`. -/
theorem T_sub_one_ne_zero {n : ℤ} (hn : n ≠ 0) : (T n - 1 : ℤ[T;T⁻¹]) ≠ 0 := by
  intro h
  have h1 : (T n : ℤ[T;T⁻¹]) = T 0 := by rw [T_zero]; exact sub_eq_zero.1 h
  exact hn (LaurentPolynomial.T_injective h1)

/-- If `Δ₀ (t ^ p - 1) (t ^ q - 1) = (t ^ (p q) - 1) (t - 1)`, for coprime nonzero `p` and `q`,
the Alexander polynomials of the complement of the torus knot `T(p, q)` are the Laurent
polynomials `± t ^ k Δ₀`. -/
theorem isAlexanderPolynomial_torusKnot_complement_iff_associated (p q : ℤ)
    (h : Int.gcd p q = 1) (hp : p ≠ 0) (hq : q ≠ 0) {Δ₀ : ℤ[T;T⁻¹]}
    (hΔ₀ : Δ₀ * ((T p - 1) * (T q - 1)) = (T (p * q) - 1) * (T 1 - 1)) (Δ : ℤ[T;T⁻¹]) :
    IsAlexanderPolynomial ↥(Knot.torusKnot p q h).complement Δ ↔ Associated Δ Δ₀ := by
  rw [isAlexanderPolynomial_torusKnot_complement_iff p q h hp hq, ← hΔ₀]
  exact ⟨fun h1 => h1.of_mul_right (Associated.refl _)
    (mul_ne_zero (T_sub_one_ne_zero hp) (T_sub_one_ne_zero hq)), fun h1 => h1.mul_right _⟩

/-- **The Alexander polynomial of the trefoil.**  The Alexander polynomials of the complement of
the torus knot `T(2, 3)` are the Laurent polynomials `± t ^ k (t ^ 2 - t + 1)`. -/
theorem isAlexanderPolynomial_torusKnot_two_three_complement_iff (h : Int.gcd 2 3 = 1)
    (Δ : ℤ[T;T⁻¹]) :
    IsAlexanderPolynomial ↥(Knot.torusKnot 2 3 h).complement Δ ↔
      Associated Δ (T 2 - T 1 + 1) := by
  refine isAlexanderPolynomial_torusKnot_complement_iff_associated 2 3 h (by norm_num)
    (by norm_num) ?_ Δ
  have e2 : (T 2 : ℤ[T;T⁻¹]) = T 1 ^ 2 := by rw [T_pow]; norm_num
  have e3 : (T 3 : ℤ[T;T⁻¹]) = T 1 ^ 3 := by rw [T_pow]; norm_num
  have e6 : (T (2 * 3) : ℤ[T;T⁻¹]) = T 1 ^ 6 := by rw [T_pow]; norm_num
  rw [e2, e3, e6]
  ring

/-- The Alexander polynomials of the complement of the torus knot `T(3, 2)` are the Laurent
polynomials `± t ^ k (t ^ 2 - t + 1)`. -/
theorem isAlexanderPolynomial_torusKnot_three_two_complement_iff (h : Int.gcd 3 2 = 1)
    (Δ : ℤ[T;T⁻¹]) :
    IsAlexanderPolynomial ↥(Knot.torusKnot 3 2 h).complement Δ ↔
      Associated Δ (T 2 - T 1 + 1) := by
  refine isAlexanderPolynomial_torusKnot_complement_iff_associated 3 2 h (by norm_num)
    (by norm_num) ?_ Δ
  have e2 : (T 2 : ℤ[T;T⁻¹]) = T 1 ^ 2 := by rw [T_pow]; norm_num
  have e3 : (T 3 : ℤ[T;T⁻¹]) = T 1 ^ 3 := by rw [T_pow]; norm_num
  have e6 : (T (3 * 2) : ℤ[T;T⁻¹]) = T 1 ^ 6 := by rw [T_pow]; norm_num
  rw [e2, e3, e6]
  ring

/-- The Alexander polynomials of the complement of the torus knot `T(-3, 2)`, the mirror image of
`T(3, 2)`, are again the Laurent polynomials `± t ^ k (t ^ 2 - t + 1)`. -/
theorem isAlexanderPolynomial_torusKnot_neg_three_two_complement_iff (h : Int.gcd (-3) 2 = 1)
    (Δ : ℤ[T;T⁻¹]) :
    IsAlexanderPolynomial ↥(Knot.torusKnot (-3) 2 h).complement Δ ↔
      Associated Δ (T 2 - T 1 + 1) := by
  have h1 : Associated (T (-3) * (T 2 - T 1 + 1) : ℤ[T;T⁻¹]) (T 2 - T 1 + 1) :=
    ⟨(isUnit_T 3).unit, by
      rw [IsUnit.unit_spec, mul_comm, ← mul_assoc, ← T_add]
      norm_num⟩
  rw [isAlexanderPolynomial_torusKnot_complement_iff_associated (-3) 2 h (by norm_num)
    (by norm_num) (Δ₀ := T (-3) * (T 2 - T 1 + 1)) ?_ Δ]
  · exact ⟨fun h2 => h2.trans h1, fun h2 => h2.trans h1.symm⟩
  · have e2 : (T 2 : ℤ[T;T⁻¹]) = T 1 ^ 2 := by rw [T_pow]; norm_num
    have e3 : (T (-3) : ℤ[T;T⁻¹]) * T 1 ^ 3 = 1 := by
      rw [T_pow, ← T_add]
      norm_num
    have e6 : (T (-3 * 2) : ℤ[T;T⁻¹]) = T (-3) ^ 2 := by rw [T_pow]; norm_num
    rw [e2, e6]
    linear_combination ((T (-3) : ℤ[T;T⁻¹]) - 1) * (T 1 - 1) * e3

/-- The Alexander polynomials of the complement of the torus knot `T(2, 5)` are the Laurent
polynomials `± t ^ k (t ^ 4 - t ^ 3 + t ^ 2 - t + 1)`. -/
theorem isAlexanderPolynomial_torusKnot_two_five_complement_iff (h : Int.gcd 2 5 = 1)
    (Δ : ℤ[T;T⁻¹]) :
    IsAlexanderPolynomial ↥(Knot.torusKnot 2 5 h).complement Δ ↔
      Associated Δ (T 4 - T 3 + T 2 - T 1 + 1) := by
  refine isAlexanderPolynomial_torusKnot_complement_iff_associated 2 5 h (by norm_num)
    (by norm_num) ?_ Δ
  have e2 : (T 2 : ℤ[T;T⁻¹]) = T 1 ^ 2 := by rw [T_pow]; norm_num
  have e3 : (T 3 : ℤ[T;T⁻¹]) = T 1 ^ 3 := by rw [T_pow]; norm_num
  have e4 : (T 4 : ℤ[T;T⁻¹]) = T 1 ^ 4 := by rw [T_pow]; norm_num
  have e5 : (T 5 : ℤ[T;T⁻¹]) = T 1 ^ 5 := by rw [T_pow]; norm_num
  have e10 : (T (2 * 5) : ℤ[T;T⁻¹]) = T 1 ^ 10 := by rw [T_pow]; norm_num
  rw [e2, e3, e4, e5, e10]
  ring

/-- No unit of `ℤ[T;T⁻¹]`, in particular not the constant `1`, is an Alexander polynomial of the
complement of the torus knot `T(2, 3)`: the Alexander polynomial tells the trefoil from the
unknot. -/
theorem not_isAlexanderPolynomial_torusKnot_two_three_complement_of_isUnit
    (h : Int.gcd 2 3 = 1) {u : ℤ[T;T⁻¹]} (hu : IsUnit u) :
    ¬ IsAlexanderPolynomial ↥(Knot.torusKnot 2 3 h).complement u := by
  intro h1
  have h2 : IsUnit (T 2 - T 1 + 1 : ℤ[T;T⁻¹]) :=
    ((isAlexanderPolynomial_torusKnot_two_three_complement_iff h u).1 h1).isUnit hu
  have h3 := h2.map (eval₂ (RingHom.id ℤ) (-1))
  rw [map_add, map_sub, map_one, eval₂_T, eval₂_T] at h3
  norm_num at h3
  rw [Int.isUnit_iff] at h3
  omega

end TorusKnot

end Alexander
