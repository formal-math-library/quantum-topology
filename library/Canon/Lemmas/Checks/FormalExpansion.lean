/-
Expansions of fractions of a group ring as formal series with essentially positive support.
-/
import Canon.Lemmas.GroupRing.Expansion

/-!
# The `t`-expansion as a quotient of formal series

Turaev expands an element `a` of the ring `Q` as a formal series `∑ a_h h` whose support has only
finitely many `t`-negative elements.  Such a series may be multiplied by elements of `ℤ[H]`, and
the expansion of `a` is the only one with `x a^t = y` for all `x` and `y` in `ℤ[H]` with `x a = y`
in `Q`.  The functions with essentially `t`-positive support are the Hahn series over `H`, and
the expansion depends on `t` only modulo torsion.

## Main definitions

* `Checks.groupRingMul x c`: the product of an element `x` of `ℤ[H]` and a formal series `c`.

## Main results

* `Checks.isPWO_of_finite_isTNegative`: an essentially `t`-positive set is partially well-ordered.
* `Checks.tExpansion_unique`: the expansion is the only solution of `x c = y`, for one fraction
  `y / x` which represents the given element.
* `Checks.eq_tExpansion_iff`: the characterisation of the expansion.
* `Checks.tExpansion_eq_of_isOfFinOrder`: the expansion depends on `t` modulo torsion.
-/

open GroupRing

noncomputable section

namespace Checks

variable {H : Type*} [CommGroup H] {t : H}

/-- The product of an element `x` of the integral group ring and a formal series `c`: the
coefficient of `h` is the sum of the numbers `x_g c_(g⁻¹ h)`. -/
def groupRingMul (x : MonoidAlgebra ℤ H) (c : H → ℚ) (h : H) : ℚ :=
  x.coeff.sum fun g n => n * c (g⁻¹ * h)

/-- A set of elements of `H` with finitely many `t`-negative elements is partially well-ordered by
`t`-positivity, when `t` generates `H` up to finite torsion. -/
theorem isPWO_of_finite_isTNegative [Finite (CommGroup.torsion H)] (ht : ¬ IsOfFinOrder t)
    (hgen : ∀ g : H, ∃ K : ℤ, IsOfFinOrder (g / t ^ K)) {S : Set H}
    (hS : {h | h ∈ S ∧ IsTNegative t h}.Finite) : (TOrdered.of t '' S).IsPWO := by
  choose deg hdeg using hgen
  intro f
  choose u hu huf using fun n => (f n).2
  by_contra hbad
  push Not at hbad
  have hlt : ∀ m n, m < n → ¬ TOrdered.of t (u m) ≤ TOrdered.of t (u n) := fun m n hmn => by
    rw [huf, huf]
    exact hbad m n hmn
  have hinj : Function.Injective u := by
    intro m n h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hmn | hmn
    · exact hlt m n hmn (by rw [h])
    · exact hlt n m hmn (by rw [h])
  -- the degrees do not exceed the first one
  have hle : ∀ n, deg (u n) ≤ deg (u 0) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact le_rfl
    · by_contra hcon
      refine hlt 0 n hn (TOrdered.of_le_of_iff.2 (Or.inr ⟨ht, deg (u n) - deg (u 0), by omega, ?_⟩))
      have := (hdeg (u n)).mul (hdeg (u 0)).inv
      rwa [div_zpow_mul_inv_div_zpow] at this
  have hfin : ({h | h ∈ S ∧ IsTNegative t h} ∪
      ⋃ K ∈ Finset.Icc 0 (deg (u 0)), {h : H | IsOfFinOrder (h / t ^ K)}).Finite :=
    hS.union ((Finset.Icc 0 (deg (u 0))).finite_toSet.biUnion fun K _ =>
      finite_setOf_isOfFinOrder_div_zpow t K)
  refine Set.infinite_range_of_injective hinj (hfin.subset ?_)
  rintro _ ⟨n, rfl⟩
  rcases lt_or_ge (deg (u n)) 0 with h | h
  · exact Or.inl ⟨hu n, deg (u n), h, hdeg _⟩
  · refine Or.inr (Set.mem_iUnion₂.2 ⟨deg (u n), Finset.mem_Icc.2 ⟨h, hle n⟩, hdeg _⟩)

/-- The Hahn series of a formal series with essentially `t`-positive support. -/
def toSeries [Finite (CommGroup.torsion H)] (ht : ¬ IsOfFinOrder t)
    (hgen : ∀ g : H, ∃ K : ℤ, IsOfFinOrder (g / t ^ K)) (c : H → ℚ)
    (hc : {h | c h ≠ 0 ∧ IsTNegative t h}.Finite) : HahnSeries (TOrdered t) ℚ where
  coeff a := c (TOrdered.toMul t a)
  isPWO_support' := by
    refine (isPWO_of_finite_isTNegative ht hgen (S := {h | c h ≠ 0}) hc).mono ?_
    intro a ha
    exact ⟨TOrdered.toMul t a, ha, rfl⟩

/-- The coefficients of the product of an element of `ℤ[H]` and a Hahn series. -/
theorem coeff_toHahnSeries_mul (x : MonoidAlgebra ℤ H) (s : HahnSeries (TOrdered t) ℚ) (h : H) :
    (toHahnSeries t x * s).coeff (TOrdered.of t h) =
      groupRingMul x (fun g => s.coeff (TOrdered.of t g)) h := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [groupRingMul]
  | add x y hx hy =>
    rw [map_add, add_mul, HahnSeries.coeff_add, hx, hy, groupRingMul, groupRingMul, groupRingMul,
      MonoidAlgebra.coeff_add, Finsupp.sum_add_index']
    · simp
    · intro g m n
      push_cast
      ring
  | single g n =>
    have h1 : MonoidAlgebra.single g n = n • MonoidAlgebra.of ℤ H g := by
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    have h2 : TOrdered.of t h = TOrdered.of t (g⁻¹ * h) + TOrdered.of t g := by
      rw [← TOrdered.of_mul, inv_mul_cancel_comm]
    rw [groupRingMul, MonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp), h1,
      map_zsmul, toHahnSeries_of, smul_mul_assoc, HahnSeries.coeff_smul, h2,
      HahnSeries.coeff_single_mul_add, one_mul, zsmul_eq_mul]

/-- **Uniqueness of the expansion.**  If `x` is a product of non-zero integers and elements `g - 1`
with `g` of infinite order, and `x a = y`, then the expansion of `a` is the only formal series `c`
with essentially `t`-positive support and `x c = y`. -/
theorem tExpansion_unique [Finite (CommGroup.torsion H)] (ht : ¬ IsOfFinOrder t)
    (hgen : ∀ g : H, ∃ K : ℤ, IsOfFinOrder (g / t ^ K)) {a : expansionSubalgebra H}
    {x y : MonoidAlgebra ℤ H} (hx : x ∈ expansionDenominators H)
    (hxy : algebraMap (MonoidAlgebra ℤ H) (expansionSubalgebra H) x * a =
      algebraMap (MonoidAlgebra ℤ H) (expansionSubalgebra H) y) {c : H → ℚ}
    (hc : {h | c h ≠ 0 ∧ IsTNegative t h}.Finite) (h : ∀ g, groupRingMul x c g = y.coeff g) :
    c = tExpansion t a := by
  have h1 : toHahnSeries t x * toSeries ht hgen c hc = toHahnSeries t y := by
    ext b
    obtain ⟨g, rfl⟩ := TOrdered.of_surjective b
    rw [coeff_toHahnSeries_mul, coeff_toHahnSeries]
    exact h g
  have h2 : toHahnSeries t x * tExpansionSeries t a = toHahnSeries t y := by
    rw [← tExpansionSeries_algebraMap ht hgen, ← tExpansionSeries_mul ht hgen, hxy,
      tExpansionSeries_algebraMap ht hgen]
  have h3 := (isUnit_toHahnSeries_of_mem_expansionDenominators ht hgen hx).mul_left_cancel
    (h1.trans h2.symm)
  funext g
  exact congrArg (fun s => s.coeff (TOrdered.of t g)) h3

/-- The expansion of `a` satisfies `x a^t = y` for all elements `x` and `y` of `ℤ[H]` with
`x a = y`. -/
theorem groupRingMul_tExpansion (ht : ¬ IsOfFinOrder t)
    (hgen : ∀ g : H, ∃ K : ℤ, IsOfFinOrder (g / t ^ K)) {a : expansionSubalgebra H}
    {x y : MonoidAlgebra ℤ H}
    (hxy : algebraMap (MonoidAlgebra ℤ H) (expansionSubalgebra H) x * a =
      algebraMap (MonoidAlgebra ℤ H) (expansionSubalgebra H) y) (g : H) :
    groupRingMul x (tExpansion t a) g = y.coeff g := by
  rw [← coeff_toHahnSeries (t := t) y g, ← tExpansionSeries_algebraMap ht hgen y, ← hxy,
    tExpansionSeries_mul ht hgen, tExpansionSeries_algebraMap ht hgen, coeff_toHahnSeries_mul]
  rfl

/-- Every element of the ring `Q` is a fraction with an admissible denominator. -/
theorem exists_fraction (a : expansionSubalgebra H) : ∃ x ∈ expansionDenominators H,
    ∃ y : MonoidAlgebra ℤ H, algebraMap (MonoidAlgebra ℤ H) (expansionSubalgebra H) x * a =
      algebraMap (MonoidAlgebra ℤ H) (expansionSubalgebra H) y := by
  obtain ⟨x, hx, y, hxy⟩ := mem_expansionSubalgebra_iff.1 a.2
  exact ⟨x, hx, y, Subtype.ext ((mul_comm _ _).trans hxy)⟩

/-- **The expansion of a fraction.**  For every element `a` of the ring `Q` exactly one formal
series `c` has essentially `t`-positive support and satisfies `x c = y` whenever `x a = y` for
elements `x` and `y` of `ℤ[H]`: the `t`-expansion of `a`. -/
theorem eq_tExpansion_iff [Finite (CommGroup.torsion H)] (ht : ¬ IsOfFinOrder t)
    (hgen : ∀ g : H, ∃ K : ℤ, IsOfFinOrder (g / t ^ K)) (a : expansionSubalgebra H) (c : H → ℚ) :
    c = tExpansion t a ↔ {h | c h ≠ 0 ∧ IsTNegative t h}.Finite ∧ ∀ x y : MonoidAlgebra ℤ H,
      algebraMap (MonoidAlgebra ℤ H) (expansionSubalgebra H) x * a =
        algebraMap (MonoidAlgebra ℤ H) (expansionSubalgebra H) y →
      ∀ g, groupRingMul x c g = y.coeff g := by
  constructor
  · rintro rfl
    exact ⟨finite_tExpansion_ne_zero_isTNegative ht a, fun x y hxy =>
      groupRingMul_tExpansion ht hgen hxy⟩
  · rintro ⟨hc, h⟩
    obtain ⟨x, hx, y, hxy⟩ := exists_fraction a
    exact tExpansion_unique ht hgen hx hxy hc (h x y hxy)

/-- Changing `t` by a torsion element changes the class of `g / t ^ K` by a torsion element. -/
theorem isOfFinOrder_div_zpow_congr {t' : H} (h : IsOfFinOrder (t' / t)) {g : H} {K : ℤ}
    (hg : IsOfFinOrder (g / t ^ K)) : IsOfFinOrder (g / t' ^ K) := by
  have h1 : g / t' ^ K = g / t ^ K * ((t' / t) ^ K)⁻¹ := by
    rw [div_zpow, inv_div, div_mul_div_cancel]
  rw [h1]
  exact hg.mul h.zpow.inv

/-- **The expansion depends on `t` only modulo torsion.** -/
theorem tExpansion_eq_of_isOfFinOrder [Finite (CommGroup.torsion H)] (ht : ¬ IsOfFinOrder t)
    (hgen : ∀ g : H, ∃ K : ℤ, IsOfFinOrder (g / t ^ K)) {t' : H} (h : IsOfFinOrder (t' / t))
    (a : expansionSubalgebra H) : tExpansion t' a = tExpansion t a := by
  have ht' : ¬ IsOfFinOrder t' := fun h' => ht (by
    have := h.inv.mul h'
    rwa [inv_div, div_mul_cancel] at this)
  have hgen' : ∀ g : H, ∃ K : ℤ, IsOfFinOrder (g / t' ^ K) := fun g =>
    (hgen g).imp fun _ => isOfFinOrder_div_zpow_congr h
  obtain ⟨x, hx, y, hxy⟩ := exists_fraction a
  refine tExpansion_unique ht hgen hx hxy
    ((finite_tExpansion_ne_zero_isTNegative ht' a).subset ?_)
    (groupRingMul_tExpansion ht' hgen' hxy)
  rintro g ⟨hg, K, hK, hfin⟩
  exact ⟨hg, K, hK, isOfFinOrder_div_zpow_congr h hfin⟩

end Checks
