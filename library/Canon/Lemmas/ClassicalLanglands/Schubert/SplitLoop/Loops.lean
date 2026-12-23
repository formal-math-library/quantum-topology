/-
Translations and filtered root subgroups in the loop group of a group with a big cell.
-/
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.Relations
import Canon.AlgebraicGeometry.AffineGrassmannian.Basic

/-!
# Translations and root subgroups of a loop group

For a group with a big cell over a field `k`, the loop group `G(k((t)))` has translations
`t^y`, indexed by the cocharacters of the torus, the integral points `T₀` of the torus and, for
each root `i` and integer `n`, the points `x_i(r)` with `r` divisible by `t^n`.

## Main results

* `LaurentSeries.mem_degreeGE_zero_iff`: the series without polar part are the power series.
* `HopfAlgebra.CellDatum.tpow_loopRoot`: translations shift the filtration of root subgroups.
* `HopfAlgebra.CellDatum.exists_tpow_mul`: a torus loop is a translation times an integral one.
-/

noncomputable section

open Multiplicative (ofAdd)
open AlgebraicGeometry (LoopGroup ArcGroup)

universe u

namespace LaurentSeries

variable {k : Type*} [Field k]

/-- The series whose coefficients below degree `n` vanish. -/
def degreeGE (n : ℤ) : AddSubgroup (LaurentSeries k) where
  carrier := {r | ∀ m < n, r.coeff m = 0}
  zero_mem' := by simp
  add_mem' hr hs m hm := by simp [hr m hm, hs m hm]
  neg_mem' hr m hm := by simp [hr m hm]

/-- Membership in the filtration. -/
theorem mem_degreeGE {n : ℤ} {r : LaurentSeries k} :
    r ∈ degreeGE n ↔ ∀ m < n, r.coeff m = 0 :=
  Iff.rfl

/-- The filtration decreases. -/
theorem degreeGE_anti {m n : ℤ} (h : m ≤ n) : (degreeGE n : AddSubgroup (LaurentSeries k)) ≤
    degreeGE m := fun _ hr j hj => hr j (hj.trans_le h)

/-- The series without polar part are the power series. -/
theorem mem_degreeGE_zero_iff {r : LaurentSeries k} :
    r ∈ degreeGE 0 ↔ ∃ f : PowerSeries k, ofPowerSeriesAlgHom k k f = r := by
  constructor
  · intro hr
    refine ⟨PowerSeries.mk fun n => r.coeff n, HahnSeries.ext (funext fun m => ?_)⟩
    change (HahnSeries.ofPowerSeries ℤ k _).coeff m = _
    rw [PowerSeries.coeff_coe]
    split_ifs with h
    · exact (hr m h).symm
    · rw [PowerSeries.coeff_mk, Int.natCast_natAbs, abs_of_nonneg (not_lt.1 h)]
  · rintro ⟨f, rfl⟩ m hm
    change (HahnSeries.ofPowerSeries ℤ k f).coeff m = 0
    rw [PowerSeries.coeff_coe, if_pos hm]

/-- Monomials lie in the filtration from their degree on. -/
theorem single_mem_degreeGE (n : ℤ) (c : k) : HahnSeries.single n c ∈ degreeGE (k := k) n :=
  fun _ hm => HahnSeries.coeff_single_of_ne hm.ne

/-- Constants have no polar part. -/
theorem algebraMap_mem_degreeGE (c : k) :
    algebraMap k (LaurentSeries k) c ∈ degreeGE (k := k) 0 :=
  mem_degreeGE_zero_iff.2 ⟨PowerSeries.C c, by
    rw [← PowerSeries.algebraMap_eq, AlgHom.commutes]⟩

/-- Products add degrees. -/
theorem mul_mem_degreeGE {m n : ℤ} {r s : LaurentSeries k} (hr : r ∈ degreeGE m)
    (hs : s ∈ degreeGE n) : r * s ∈ degreeGE (m + n) := by
  classical
  intro j hj
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  obtain ⟨-, -, hp⟩ := Finset.mem_antidiagonal.1 hp
  rcases lt_or_ge p.1 m with h | h
  · rw [hr _ h, zero_mul]
  · rw [hs _ (by omega), mul_zero]

/-- A constant multiple keeps the degree. -/
theorem algebraMap_mul_mem_degreeGE {n : ℤ} {r : LaurentSeries k} (c : k) (hr : r ∈ degreeGE n) :
    algebraMap k (LaurentSeries k) c * r ∈ degreeGE n := by
  simpa using mul_mem_degreeGE (algebraMap_mem_degreeGE c) hr

/-- Powers multiply degrees. -/
theorem pow_mem_degreeGE {n : ℤ} {r : LaurentSeries k} (hr : r ∈ degreeGE n) :
    ∀ a : ℕ, r ^ a ∈ degreeGE (a * n)
  | 0 => by simpa using algebraMap_mem_degreeGE (1 : k)
  | a + 1 => by
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mul_mem_degreeGE (pow_mem_degreeGE hr a) hr

/-- A series is its leading term and a series of higher degree. -/
theorem sub_single_mem_degreeGE {n : ℤ} {r : LaurentSeries k} (hr : r ∈ degreeGE n) :
    r - HahnSeries.single n (r.coeff n) ∈ degreeGE (n + 1) := by
  intro m hm
  rcases eq_or_lt_of_le (Int.lt_add_one_iff.1 hm) with rfl | h
  · simp
  · simp [hr m h, HahnSeries.coeff_single_of_ne h.ne]

variable (k) in
/-- The series `t` as a unit. -/
def unitT : (LaurentSeries k)ˣ where
  val := HahnSeries.single 1 1
  inv := HahnSeries.single (-1) 1
  val_inv := by simp [HahnSeries.single_mul_single]
  inv_val := by simp [HahnSeries.single_mul_single]

/-- The powers of `t`. -/
theorem coe_unitT_zpow (n : ℤ) :
    (((unitT k) ^ n : (LaurentSeries k)ˣ) : LaurentSeries k) = HahnSeries.single n 1 := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul, ih]
    simp [unitT, HahnSeries.single_mul_single]
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul, ih]
    simp [unitT, HahnSeries.single_mul_single, sub_eq_add_neg]

end LaurentSeries

namespace HopfAlgebra.CellDatum

open LaurentSeries

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y)

/-- The translation `t^y`. -/
def tpow : Multiplicative Y →* LoopGroup k H k where
  toFun y := D.tor (cocharacterPoint (D.P.toLinearMap.flip y.toAdd) (unitT k))
  map_one' := by
    rw [tor]
    convert torusPoint_one D.torus (R := LaurentSeries k)
    ext x; simp [cocharacterPoint]
  map_mul' y z := by
    rw [tor, tor, tor, ← torusPoint_mul]
    congr 1
    ext x; simp [cocharacterPoint, zpow_add]

/-- The translation by a coroot is the coroot at `t`. -/
theorem tpow_coroot (i : ι) : D.tpow (ofAdd (D.P.coroot i)) = D.cotor i (unitT k) :=
  congrArg D.tor (MonoidHom.ext fun x => by simp [cocharacterPoint])

/-- The integral points of the torus. -/
def torusArcs : Subgroup (LoopGroup k H k) where
  carrier := {g | ∃ t : Multiplicative X →* LaurentSeries k,
    (∀ x, t x ∈ degreeGE 0) ∧ D.tor t = g}
  one_mem' := ⟨1, fun _ => by simpa using algebraMap_mem_degreeGE (1 : k), by
    rw [tor, torusPoint_one]⟩
  mul_mem' := by
    rintro _ _ ⟨t, ht, rfl⟩ ⟨s, hs, rfl⟩
    exact ⟨t * s, fun x => by simpa using mul_mem_degreeGE (ht x) (hs x), by
      rw [tor, tor, tor, torusPoint_mul]⟩
  inv_mem' := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨(Units.coeHom _).comp t.toHomUnits⁻¹, fun x => ?_, ?_⟩
    · rw [MonoidHom.comp_apply, MonoidHom.inv_apply, ← map_inv]
      exact ht x⁻¹
    · refine eq_inv_of_mul_eq_one_right ?_
      rw [tor, tor, ← torusPoint_mul, ← torusPoint_one D.torus]
      refine congrArg _ (MonoidHom.ext fun x => ?_)
      change t x * ↑((t.toHomUnits x)⁻¹) = 1
      exact Units.mul_inv (t.toHomUnits x)

/-- The points `x_i(r)` with `r` divisible by `t^n`. -/
def loopRoot (i : ι) (n : ℤ) : Subgroup (LoopGroup k H k) where
  carrier := {g | ∃ r ∈ degreeGE (k := k) n, D.x i r = g}
  one_mem' := ⟨0, zero_mem _, D.x_zero i⟩
  mul_mem' := by
    rintro _ _ ⟨r, hr, rfl⟩ ⟨s, hs, rfl⟩
    exact ⟨r + s, add_mem hr hs, D.x_add i r s⟩
  inv_mem' := by
    rintro _ ⟨r, hr, rfl⟩
    exact ⟨-r, neg_mem hr, (D.x_inv i r).symm⟩

/-- Root points in the filtration. -/
theorem x_mem_loopRoot {i : ι} {n : ℤ} {r : LaurentSeries k} (hr : r ∈ degreeGE n) :
    D.x i r ∈ D.loopRoot i n :=
  ⟨r, hr, rfl⟩

/-- Integral root points are arcs. -/
theorem loopRoot_le_range {i : ι} {n : ℤ} (hn : 0 ≤ n) :
    D.loopRoot i n ≤ (ArcGroup.toLoopGroup k H k).range := by
  rintro _ ⟨r, hr, rfl⟩
  obtain ⟨f, rfl⟩ := mem_degreeGE_zero_iff.1 (degreeGE_anti hn hr)
  exact ⟨D.x i f, D.map_x _ i f⟩

/-- Integral torus points are arcs. -/
theorem torusArcs_le_range : D.torusArcs ≤ (ArcGroup.toLoopGroup k H k).range := by
  rintro _ ⟨t, ht, rfl⟩
  choose f hf using fun x => mem_degreeGE_zero_iff.1 (ht x)
  have hinj : Function.Injective (ofPowerSeriesAlgHom k k) := HahnSeries.ofPowerSeries_injective
  refine ⟨D.tor ⟨⟨f, hinj (by rw [hf, map_one, map_one])⟩,
    fun x y => hinj (by rw [hf, map_mul, map_mul, hf, hf])⟩, ?_⟩
  rw [ArcGroup.toLoopGroup, map_tor]
  exact congrArg D.tor (MonoidHom.ext hf)

/-- Weyl representatives are arcs. -/
theorem w_mem_range (i : ι) :
    (D.w i : LoopGroup k H k) ∈ (ArcGroup.toLoopGroup k H k).range :=
  ⟨D.w i, D.map_w _ i⟩

/-- Translations shift the filtration. -/
theorem tpow_loopRoot (y : Y) {i : ι} {n : ℤ} {g : LoopGroup k H k} (hg : g ∈ D.loopRoot i n) :
    D.tpow (ofAdd y) * g * (D.tpow (ofAdd y))⁻¹ ∈ D.loopRoot i (n + D.P.root' i y) := by
  obtain ⟨r, hr, rfl⟩ := hg
  refine ⟨HahnSeries.single (D.P.root' i y) 1 * r, ?_, ?_⟩
  · rw [add_comm]
    exact mul_mem_degreeGE (single_mem_degreeGE _ _) hr
  · rw [← coe_unitT_zpow]
    exact (D.tor_x (cocharacterPoint (D.P.toLinearMap.flip y) (unitT k)) i r).symm

/-- Translations fix the torus. -/
theorem tpow_torusArcs (y : Y) {g : LoopGroup k H k} (hg : g ∈ D.torusArcs) :
    D.tpow (ofAdd y) * g * (D.tpow (ofAdd y))⁻¹ = g := by
  obtain ⟨t, -, rfl⟩ := hg
  change D.tor _ * D.tor t * _ = _
  rw [D.tor_comm, mul_assoc]
  exact mul_eq_left.2 (mul_inv_cancel _)

/-- A Weyl representative moves translations by the reflection. -/
theorem w_tpow (i : ι) (y : Y) :
    D.w i * D.tpow (ofAdd y) = D.tpow (ofAdd (D.P.coreflection i y)) * D.w i := by
  change D.w i * D.tor _ = D.tor _ * D.w i
  rw [w_tor]
  congr 2
  ext x
  simp [reflect, cocharacterPoint, RootPairing.reflection_apply,
    RootPairing.coreflection_apply, mul_comm]

/-- A Weyl representative fixes the integral torus. -/
theorem w_torusArcs (i : ι) {g : LoopGroup k H k} (hg : g ∈ D.torusArcs) :
    D.w i * g * (D.w i)⁻¹ ∈ D.torusArcs := by
  obtain ⟨t, ht, rfl⟩ := hg
  rw [w_tor, mul_inv_cancel_right]
  refine ⟨D.reflect i t, fun x => ?_, rfl⟩
  simp only [reflect, MonoidHom.comp_apply]
  exact ht _

/-- A coroot at a unit without polar part and with such an inverse is integral. -/
theorem cotor_mem_torusArcs (i : ι) {a : (LaurentSeries k)ˣ}
    (ha : (a : LaurentSeries k) ∈ degreeGE (k := k) 0)
    (ha' : ((a⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k) ∈ degreeGE (k := k) 0) :
    D.cotor i a ∈ D.torusArcs := by
  refine ⟨_, fun x => ?_, rfl⟩
  change ((a ^ D.P.coroot' i x.toAdd : (LaurentSeries k)ˣ) : LaurentSeries k) ∈ _
  cases D.P.coroot' i x.toAdd with
  | ofNat n => simpa using pow_mem_degreeGE ha n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]
    simpa using pow_mem_degreeGE ha' (n + 1)

/-- A torus loop is a translation times an integral torus point. -/
theorem exists_tpow_mul [Module.Finite ℤ X] (t : Multiplicative X →* LaurentSeries k) :
    ∃ y, (D.tpow (ofAdd y))⁻¹ * D.tor t ∈ D.torusArcs := by
  have hne : ∀ x, t x ≠ 0 := fun x => (t.toHomUnits x).ne_zero
  let d : X →ₗ[ℤ] ℤ := ({
    toFun := fun x => (t (ofAdd x)).order
    map_zero' := by simp
    map_add' := fun x y => by
      rw [ofAdd_add, map_mul, HahnSeries.order_mul (hne _) (hne _)] } : X →+ ℤ).toIntLinearMap
  obtain ⟨y, hy⟩ : ∃ y, D.P.toLinearMap.flip y = d :=
    (LinearMap.IsPerfPair.bijective_right D.P.toLinearMap).2 d
  refine ⟨y, (cocharacterPoint (D.P.toLinearMap.flip y) (unitT k)⁻¹) * t, fun x => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ : ∃ z, ofAdd z = x := ⟨x.toAdd, rfl⟩
    have h1 : t (ofAdd x) ∈ degreeGE (d x) := fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm
    have h2 := mul_mem_degreeGE (single_mem_degreeGE (-d x) (1 : k)) h1
    rw [neg_add_cancel] at h2
    rw [← coe_unitT_zpow, zpow_neg, ← inv_zpow] at h2
    simpa [cocharacterPoint, hy] using h2
  · rw [tor, torusPoint_mul]
    refine congrArg₂ (· * ·) (eq_inv_of_mul_eq_one_right ?_) rfl
    change D.tor _ * _ = 1
    rw [tor, ← torusPoint_mul, ← torusPoint_one D.torus]
    refine congrArg _ (MonoidHom.ext fun x => ?_)
    simp [cocharacterPoint, mul_inv_cancel₀, (unitT k).ne_zero, zpow_ne_zero]

end HopfAlgebra.CellDatum
