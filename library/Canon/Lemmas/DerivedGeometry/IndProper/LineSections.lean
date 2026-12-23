import Mathlib.Algebra.Exact.Basic
import Mathlib.Data.Finsupp.Fintype
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Abel

/-!
# Sections of twists on a projective line with arbitrary coefficients

With coefficients in a module `N` the two charts of a projective line carry `ℕ →₀ N`, the
coefficients of polynomials in `t` resp. `t⁻¹`, and their intersection carries `ℤ →₀ N`.  For the
twist `j - 1`, where `j : ℕ`, the difference of the two restrictions is split surjective and its
kernel is `N ^ j`.  The splitting is given by formulas that commute with every additive map of the
coefficients, so it applies verbatim to dg modules: pullback to the line takes the value `N` on
`O` and `N ⊕ N` on `O(1)`.

## Main definitions and results

* `DerivedGeometry.LineSections.difference`: the Čech differential of the twist `j - 1`.
* `DerivedGeometry.LineSections.inclusion`, `retraction`, `lift`: the kernel and the splitting.
* `DerivedGeometry.LineSections.exact_inclusion_difference`: the split short exact sequence.
* `DerivedGeometry.LineSections.mapRange_difference` and its companions: naturality.
-/

noncomputable section

open Finsupp

namespace DerivedGeometry.LineSections

variable (R : Type*) [Semiring R] {N N' : Type*} [AddCommGroup N] [Module R N] [AddCommGroup N']
  (j : ℕ)

/-- The sections on the two charts: coefficients of `t ^ n` and of `t⁻¹ ^ n` times the frame. -/
abbrev Charts (N : Type*) [AddCommGroup N] : Type _ := (ℕ →₀ N) × (ℕ →₀ N)

/-- The exponent on the intersection of the `n`th coefficient of the second chart. -/
def reindex (n : ℕ) : ℤ := (j : ℤ) - 1 - n

theorem reindex_injective : Function.Injective (reindex j) := fun a b h => by
  unfold reindex at h
  omega

/-- The difference of the restrictions of the sections of the twist `j - 1` on the two charts. -/
def difference : Charts N →ₗ[R] ℤ →₀ N :=
  lmapDomain N R (Nat.cast : ℕ → ℤ) ∘ₗ LinearMap.fst R _ _ -
    lmapDomain N R (reindex j) ∘ₗ LinearMap.snd R _ _

variable {R} {j}

theorem difference_apply (x : Charts N) :
    difference R j x = x.1.mapDomain (Nat.cast : ℕ → ℤ) - x.2.mapDomain (reindex j) :=
  rfl

/-- The difference at a non-negative exponent below `j`. -/
theorem difference_natCast_of_lt (x : Charts N) {n : ℕ} (h : n < j) :
    difference R j x n = x.1 n - x.2 (j - 1 - n) := by
  rw [difference_apply, Finsupp.sub_apply, Finsupp.mapDomain_apply Nat.cast_injective]
  have : ((n : ℤ)) = reindex j (j - 1 - n) := by unfold reindex; omega
  conv_lhs => arg 2; rw [this, Finsupp.mapDomain_apply (reindex_injective j)]

/-- The difference at an exponent of at least `j` is the coefficient of the first chart. -/
theorem difference_natCast_of_le (x : Charts N) {n : ℕ} (h : j ≤ n) :
    difference R j x n = x.1 n := by
  rw [difference_apply, Finsupp.sub_apply, Finsupp.mapDomain_apply Nat.cast_injective,
    Finsupp.mapDomain_of_notMem_range, sub_zero]
  rintro ⟨m, hm⟩
  unfold reindex at hm
  omega

/-- The difference at a negative exponent is minus the coefficient of the second chart. -/
theorem difference_reindex_add (x : Charts N) (n : ℕ) :
    difference R j x (reindex j (j + n)) = -x.2 (j + n) := by
  rw [difference_apply, Finsupp.sub_apply, Finsupp.mapDomain_apply (reindex_injective j),
    Finsupp.mapDomain_of_notMem_range, zero_sub]
  rintro ⟨m, hm⟩
  unfold reindex at hm
  omega

variable (R j)

/-- The global sections: the monomial `i` has exponent `i` on the first chart and `j - 1 - i` on
the second. -/
def inclusion : (Fin j → N) →ₗ[R] Charts N where
  toFun a := (∑ i, single i.1 (a i), ∑ i, single i.rev.1 (a i))
  map_add' a b := by simp [Finset.sum_add_distrib]
  map_smul' r a := by simp [Finset.smul_sum, Finsupp.smul_single]

/-- The coefficients of `t ^ i` on the first chart for `i < j`. -/
def retraction : Charts N →ₗ[R] Fin j → N :=
  LinearMap.pi fun i => Finsupp.lapply i.1 ∘ₗ LinearMap.fst R _ _

/-- A preimage under the difference: the exponents below `j` go to the second chart. -/
def lift : (ℤ →₀ N) →ₗ[R] Charts N where
  toFun f :=
    ((f.filter ((j : ℤ) ≤ ·)).comapDomain (Nat.cast : ℕ → ℤ) Nat.cast_injective.injOn,
      -f.comapDomain (reindex j) (reindex_injective j).injOn)
  map_add' f g := by
    refine Prod.ext (Finsupp.ext fun n => ?_) (Finsupp.ext fun n => ?_) <;>
      simp [Finsupp.filter_add, add_comm]
  map_smul' r f := by
    refine Prod.ext (Finsupp.ext fun n => ?_) (Finsupp.ext fun n => ?_) <;>
      simp [Finsupp.filter_smul, smul_neg]

variable {R j}

theorem retraction_apply (x : Charts N) (i : Fin j) : retraction R j x i = x.1 i.1 :=
  rfl

theorem inclusion_fst_of_lt (a : Fin j → N) {n : ℕ} (h : n < j) :
    (inclusion R j a).1 n = a ⟨n, h⟩ := by
  simp only [inclusion, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single ⟨n, h⟩]
  · simp
  · exact fun i _ hi => Finsupp.single_eq_of_ne fun e => hi (Fin.ext e.symm)
  · simp

theorem inclusion_fst_of_le (a : Fin j → N) {n : ℕ} (h : j ≤ n) : (inclusion R j a).1 n = 0 := by
  simp only [inclusion, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne (by omega)

theorem inclusion_snd_of_lt (a : Fin j → N) {n : ℕ} (h : n < j) :
    (inclusion R j a).2 n = a (Fin.rev ⟨n, h⟩) := by
  simp only [inclusion, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single (Fin.rev ⟨n, h⟩)]
  · simp [Fin.rev_rev]
  · exact fun i _ hi => Finsupp.single_eq_of_ne fun e =>
      hi (by rw [← Fin.rev_rev i]; exact congrArg Fin.rev (Fin.ext e.symm))
  · simp

theorem inclusion_snd_of_le (a : Fin j → N) {n : ℕ} (h : j ≤ n) : (inclusion R j a).2 n = 0 := by
  simp only [inclusion, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne (by omega)

/-- The retraction undoes the inclusion of the sections. -/
theorem retraction_inclusion (a : Fin j → N) : retraction R j (inclusion R j a) = a :=
  funext fun i => (retraction_apply (R := R) _ i).trans (inclusion_fst_of_lt (R := R) a i.2)

/-- The lift is a preimage. -/
theorem difference_lift (f : ℤ →₀ N) : difference R j (lift R j f) = f := by
  refine Finsupp.ext fun k => ?_
  rcases lt_or_ge k 0 with hk | hk
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = reindex j (j + n) := ⟨(-1 - k).toNat, by unfold reindex; omega⟩
    rw [difference_reindex_add]
    simp [lift]
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    rcases lt_or_ge n j with hn | hn
    · rw [difference_natCast_of_lt _ hn]
      have : reindex j (j - 1 - n) = n := by unfold reindex; omega
      simp [lift, this, hn]
    · rw [difference_natCast_of_le _ hn]
      simp [lift, hn]

/-- The sections are killed by the difference. -/
theorem difference_inclusion (a : Fin j → N) : difference R j (inclusion R j a) = 0 := by
  refine Finsupp.ext fun k => ?_
  rcases lt_or_ge k 0 with hk | hk
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = reindex j (j + n) := ⟨(-1 - k).toNat, by unfold reindex; omega⟩
    rw [difference_reindex_add, inclusion_snd_of_le a (j.le_add_right n), neg_zero]
    rfl
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    rcases lt_or_ge n j with hn | hn
    · rw [difference_natCast_of_lt _ hn, inclusion_fst_of_lt a hn,
        inclusion_snd_of_lt a (show j - 1 - n < j by omega), Finsupp.coe_zero, Pi.zero_apply,
        sub_eq_zero]
      exact congrArg a (Fin.ext (by simp only [Fin.val_rev]; omega))
    · rw [difference_natCast_of_le _ hn, inclusion_fst_of_le a hn]
      rfl

/-- The sum of the two projections is the identity. -/
theorem inclusion_retraction_add_lift_difference (x : Charts N) :
    inclusion R j (retraction R j x) + lift R j (difference R j x) = x := by
  refine Prod.ext (Finsupp.ext fun n => ?_) (Finsupp.ext fun n => ?_)
  · simp only [Prod.fst_add, Finsupp.add_apply]
    rcases lt_or_ge n j with hn | hn
    · rw [inclusion_fst_of_lt _ hn]
      simp [lift, retraction_apply, hn]
    · rw [inclusion_fst_of_le _ hn]
      simp [lift, difference_natCast_of_le _ hn, hn]
  · simp only [Prod.snd_add, Finsupp.add_apply]
    rcases lt_or_ge n j with hn | hn
    · rw [inclusion_snd_of_lt _ hn]
      have e : reindex j n = ((j - 1 - n : ℕ) : ℤ) := by unfold reindex; omega
      have h' : (Fin.rev ⟨n, hn⟩ : Fin j).1 = j - 1 - n := by simp only [Fin.val_rev]; omega
      have e' : j - 1 - (j - 1 - n) = n := by omega
      simp only [lift, retraction_apply, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.neg_apply,
        Finsupp.comapDomain_apply]
      rw [e, difference_natCast_of_lt x (show j - 1 - n < j by omega), h', e']
      abel
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [inclusion_snd_of_le _ hn]
      simp [lift, difference_reindex_add]

/-- The sections, the two charts and their intersection form a split short exact sequence. -/
theorem exact_inclusion_difference :
    Function.Injective (inclusion R j : (Fin j → N) →ₗ[R] Charts N) ∧
      Function.Exact (inclusion R j : (Fin j → N) →ₗ[R] Charts N) (difference R j) ∧
      Function.Surjective (difference R j : Charts N →ₗ[R] ℤ →₀ N) :=
  ⟨Function.LeftInverse.injective retraction_inclusion,
    fun x => ⟨fun hx => ⟨retraction R j x, by
      simpa [hx] using inclusion_retraction_add_lift_difference (R := R) (j := j) x⟩, by
      rintro ⟨a, rfl⟩
      exact difference_inclusion a⟩,
    Function.RightInverse.surjective difference_lift⟩

section Naturality

variable [Module R N'] (φ : N →+ N')

/-- An additive map of the coefficients, on the sections on the charts. -/
def mapCharts : Charts N →+ Charts N' :=
  (Finsupp.mapRange.addMonoidHom φ).prodMap (Finsupp.mapRange.addMonoidHom φ)

/-- The difference commutes with additive maps of the coefficients, such as differentials. -/
theorem mapRange_difference (x : Charts N) :
    Finsupp.mapRange.addMonoidHom φ (difference R j x) = difference R j (mapCharts φ x) := by
  simp only [difference_apply, mapCharts, map_sub, AddMonoidHom.coe_prodMap, Prod.map,
    Finsupp.mapRange.addMonoidHom_apply]
  rw [Finsupp.mapDomain_mapRange _ _ _ _ (map_add φ),
    Finsupp.mapDomain_mapRange _ _ _ _ (map_add φ)]

/-- The inclusion of the sections commutes with additive maps of the coefficients. -/
theorem mapCharts_inclusion (a : Fin j → N) :
    mapCharts φ (inclusion R j a) = inclusion R j (φ ∘ a) := by
  refine Prod.ext ?_ ?_ <;>
    simp [mapCharts, inclusion, map_sum, Finsupp.mapRange_single]

/-- The retraction commutes with additive maps of the coefficients. -/
theorem retraction_mapCharts (x : Charts N) :
    retraction R j (mapCharts φ x) = φ ∘ retraction R j x :=
  funext fun _ => by simp [retraction_apply, mapCharts]

/-- The lift commutes with additive maps of the coefficients. -/
theorem mapCharts_lift (f : ℤ →₀ N) :
    mapCharts φ (lift R j f) = lift R j (Finsupp.mapRange.addMonoidHom φ f) := by
  refine Prod.ext (Finsupp.ext fun n => ?_) (Finsupp.ext fun n => ?_) <;>
    simp [mapCharts, lift, Finsupp.filter_apply, apply_ite φ]

end Naturality

end DerivedGeometry.LineSections
