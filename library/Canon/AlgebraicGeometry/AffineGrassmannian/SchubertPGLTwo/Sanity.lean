import Canon.AlgebraicGeometry.AffineGrassmannian.SchubertPGLTwo
import Mathlib.RingTheory.HahnSeries.Valuation

noncomputable section

open HopfAlgebra AlgebraicGeometry AlgebraicGeometry.AffineGrassmannian
open scoped MatrixGroups

namespace SchubertPGLTwoSanity

section Orbit

variable {k : Type*} [CommRing k] {H : Type*} [CommRing H] [HopfAlgebra k H]
  {ι M N : Type*} [Finite ι] [AddCommGroup M] [AddCommGroup N] [Module.Finite ℤ M]
  [Module.Finite ℤ N]

/-- The orbit `Gr_ν` lies in its Schubert variety `Ḡr_ν` (the `μ = ν` term).
Catalogue: rt-con-schubert-variety-affine-grassmannian. -/
theorem cartanOrbit_subset_orbitClosure (G : SplitReductiveGroup k H ι M N)
    (b : G.rootDatum.Base) (ν : N) (hν : ν ∈ b.dominantCoweights) :
    cartanOrbit k H ((G.cocharacter ν).comp G.torus) ⊆ orbitClosure G b ν :=
  fun _ hx => Set.mem_iUnion₂.2 ⟨ν, ⟨hν, by rw [sub_self]; exact AddSubmonoid.zero_mem _⟩, hx⟩

end Orbit

section Cells

variable (k : Type*) [CommRing k] (H : Type*) [CommRing H] [HopfAlgebra k H]
  (U B : Subgroup (Points k H k))

/-- The cell of `w = 1` is the base point (dimension `l(1) = 0`) when `U ≤ B`.
Catalogue: rt-con-schubert-stratification-x-canonical-trivialization-d-cells. -/
theorem schubertCell_one (hUB : U ≤ B) :
    PartialAffineFlag.schubertCell k H U B 1 =
      {(QuotientGroup.mk 1 : PartialAffineFlag k H B)} := by
  ext x
  constructor
  · rintro ⟨g, rfl⟩
    have h := Subgroup.mem_map_of_mem (ArcGroup.toLoopGroup k H k)
      (inv_mem (Subgroup.comap_mono (f := ArcGroup.reduction k H) hUB g.2))
    rw [map_inv] at h
    rw [Set.mem_singleton_iff, QuotientGroup.eq, mul_one, mul_one]
    exact h
  · rintro rfl
    exact ⟨1, by simp only [OneMemClass.coe_one, map_one, one_mul]⟩

/-- The cell `Y_w` contains `wI`, and its lift contains `wI₀`.
Catalogue: rt-con-schubert-stratification-x-canonical-trivialization-d-cells. -/
theorem mem_schubertCell (w : LoopGroup k H k) :
    (QuotientGroup.mk w : PartialAffineFlag k H B) ∈ PartialAffineFlag.schubertCell k H U B w ∧
      (QuotientGroup.mk w : ExtendedAffineFlag k H U) ∈
        ExtendedAffineFlag.schubertCellLift k H U w :=
  ⟨⟨1, by simp only [OneMemClass.coe_one, map_one, one_mul]⟩,
    ⟨1, by simp only [OneMemClass.coe_one, map_one, one_mul]⟩⟩

/-- The lift of the cell of `w = 1` is the base point of `X† = G(K)/I₀`: `I₀` fixes `I₀`.
Catalogue: rt-con-schubert-stratification-x-canonical-trivialization-d-cells. -/
theorem schubertCellLift_one :
    ExtendedAffineFlag.schubertCellLift k H U 1 =
      {(QuotientGroup.mk 1 : ExtendedAffineFlag k H U)} := by
  ext x
  constructor
  · rintro ⟨g, rfl⟩
    have h := Subgroup.mem_map_of_mem (ArcGroup.toLoopGroup k H k) (inv_mem g.2)
    rw [map_inv] at h
    rw [Set.mem_singleton_iff, QuotientGroup.eq, mul_one, mul_one]
    exact h
  · rintro rfl
    exact ⟨1, by simp only [OneMemClass.coe_one, map_one, one_mul]⟩

/-- For `U ≤ B`, the projection `X† = G(K)/I₀ → X = G(K)/I_B` maps the lift of `Y_w` onto `Y_w`:
the lift lies over `Y_w` and is a section of `X†` over it.
Catalogue: rt-con-schubert-stratification-x-canonical-trivialization-d-cells. -/
theorem image_schubertCellLift (hUB : U ≤ B) (w : LoopGroup k H k) :
    (Quotient.map' id fun _ _ h => QuotientGroup.leftRel_apply.2
        (Subgroup.map_mono (Subgroup.comap_mono hUB) (QuotientGroup.leftRel_apply.1 h)) :
        ExtendedAffineFlag k H U → PartialAffineFlag k H B) ''
      ExtendedAffineFlag.schubertCellLift k H U w =
      PartialAffineFlag.schubertCell k H U B w := by
  rw [ExtendedAffineFlag.schubertCellLift, ← Set.range_comp]
  rfl

end Cells

section PGLTwo

variable (k : Type*) [Field k]

/-- `u ↦ (-1)^{ord_t u}` on `k((t))^×`. -/
def ordSign : (LaurentSeries k)ˣ →* ℤˣ where
  toFun u := (-1 : ℤˣ) ^ (u : LaurentSeries k).order
  map_one' := by rw [Units.val_one, HahnSeries.order_one, zpow_zero]
  map_mul' u v := by
    rw [Units.val_mul, HahnSeries.order_mul_of_ne_zero (mul_ne_zero
      (HahnSeries.leadingCoeff_ne_zero.2 u.ne_zero) (HahnSeries.leadingCoeff_ne_zero.2 v.ne_zero)),
      zpow_add]

/-- `g ↦ (-1)^{ord_t det g}` on `PGL₂(k((t)))`. -/
def parity : PGL(2, LaurentSeries k) →* ℤˣ :=
  Matrix.ProjGenLinGroup.lift ((ordSign k).comp Matrix.GeneralLinearGroup.det)
    (MonoidHom.ext fun u => by
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, Matrix.GeneralLinearGroup.det_scalar,
        Fintype.card_fin, map_pow, Int.units_sq, MonoidHom.one_apply])

theorem parity_mk (g : GL (Fin 2) (LaurentSeries k)) :
    parity k (Matrix.ProjGenLinGroup.mk g) = ordSign k (Matrix.GeneralLinearGroup.det g) := rfl

theorem order_ofPowerSeries_unit (v : (PowerSeries k)ˣ) :
    (HahnSeries.ofPowerSeries ℤ k (v : PowerSeries k)).order = 0 := by
  have hc : ∀ w : (PowerSeries k)ˣ, (HahnSeries.ofPowerSeries ℤ k (w : PowerSeries k)).order ≤ 0 :=
    fun w => HahnSeries.order_le_of_coeff_ne_zero (g := ((0 : ℕ) : ℤ)) (by
      rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact (w.isUnit.map PowerSeries.constantCoeff).ne_zero)
  have hne : ∀ w : (PowerSeries k)ˣ, HahnSeries.ofPowerSeries ℤ k (w : PowerSeries k) ≠ 0 :=
    fun w h => (w.isUnit.map (HahnSeries.ofPowerSeries ℤ k)).ne_zero h
  have hsum := HahnSeries.order_mul_of_ne_zero (mul_ne_zero
    (HahnSeries.leadingCoeff_ne_zero.2 (hne v)) (HahnSeries.leadingCoeff_ne_zero.2 (hne v⁻¹)))
  rw [← map_mul, Units.mul_inv, map_one, HahnSeries.order_one] at hsum
  have := hc v
  have := hc v⁻¹
  omega

theorem parity_map (g : PGL(2, PowerSeries k)) :
    parity k (Matrix.ProjGenLinGroup.map (HahnSeries.ofPowerSeries ℤ k) g) = 1 := by
  induction g using Matrix.ProjGenLinGroup.induction_on with | mk g =>
  rw [Matrix.ProjGenLinGroup.map_mk, parity_mk, Matrix.GeneralLinearGroup.map_det]
  show (-1 : ℤˣ) ^ (HahnSeries.ofPowerSeries ℤ k
    ((Matrix.GeneralLinearGroup.det g : (PowerSeries k)ˣ) : PowerSeries k)).order = 1
  rw [order_ofPowerSeries_unit, zpow_zero]

theorem parity_diagTPow (m : ℤ) :
    parity k (Matrix.ProjGenLinGroup.mk (PGLTwo.diagTPow k m)) = (-1) ^ m := by
  rw [parity_mk]
  show (-1 : ℤˣ) ^ ((Matrix.GeneralLinearGroup.det (PGLTwo.diagTPow k m) : LaurentSeries k)).order
    = _
  simp [PGLTwo.diagTPow, Matrix.det_fin_two_of, HahnSeries.order_single]

theorem parity_upperRight (a : LaurentSeries k) :
    parity k (Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.upperRightHom a)) = 1 := by
  have h : Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.upperRightHom a) = 1 := by
    ext
    simp [Matrix.det_fin_two_of]
  rw [parity_mk, h, map_one]

theorem parity_toPGL (g : SL(2, LaurentSeries k)) :
    parity k (Matrix.SpecialLinearGroup.toPGL g) = 1 := by
  have h : Matrix.GeneralLinearGroup.det (Matrix.SpecialLinearGroup.toGL g) = 1 := by
    ext
    simp
  rw [MonoidHom.comp_apply, parity_mk, h, map_one]

/-- The component `x ↦ (-1)^{ord_t det x}` of a point of `Gr_{PGL₂}`. -/
def grParity (x : PGLTwo k) : ℤˣ :=
  Quotient.liftOn' x (parity k) fun a b hab => by
    obtain ⟨g, hg⟩ := MonoidHom.mem_range.1 (QuotientGroup.leftRel_apply.1 hab)
    have hb : b = a * Matrix.ProjGenLinGroup.map (HahnSeries.ofPowerSeries ℤ k) g := by
      rw [hg, mul_inv_cancel_left]
    rw [hb, map_mul, parity_map, mul_one]

/-- The points `⟦g⟧`, `g ∈ SL₂(k((t)))`: the neutral component `Gr^(0) = Gr_{SL₂}`. -/
def neutralComponent : Set (PGLTwo k) :=
  Set.range fun g : SL(2, LaurentSeries k) =>
    (QuotientGroup.mk (Matrix.SpecialLinearGroup.toPGL g) : PGLTwo k)

theorem grParity_neutral {x : PGLTwo k} (hx : x ∈ neutralComponent k) : grParity k x = 1 := by
  obtain ⟨g, rfl⟩ := hx
  exact parity_toPGL k g

theorem grParity_orbit (n : ℕ) {x : PGLTwo k} (hx : x ∈ PGLTwo.orbit k n) :
    grParity k x = (-1) ^ (n : ℤ) := by
  obtain ⟨g, rfl⟩ := hx
  show parity k _ = _
  rw [map_mul, parity_map, parity_diagTPow, one_mul]

theorem diagTPow_zero : PGLTwo.diagTPow k 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [PGLTwo.diagTPow]

/-- `Gr_0` is a point, the base point `PGL₂[[t]]`.
Catalogue: rt-con-pgl-2-t-orbits-gr-n-affine-grassmannian-pgl-2. -/
theorem orbit_zero : PGLTwo.orbit k 0 = {(QuotientGroup.mk 1 : PGLTwo k)} := by
  ext x
  constructor
  · rintro ⟨g, rfl⟩
    rw [Set.mem_singleton_iff, QuotientGroup.eq, Nat.cast_zero, diagTPow_zero, map_one, mul_one,
      mul_one]
    exact inv_mem ⟨g, rfl⟩
  · rintro rfl
    exact ⟨1, by simp only [map_one, one_mul, Nat.cast_zero, diagTPow_zero]⟩

/-- Test (odd case): `Gr_1` lies in `Gr^(1)`, disjoint from `Gr^(0) = Gr_{SL₂}`.
Catalogue: rt-con-pgl-2-t-orbits-gr-n-affine-grassmannian-pgl-2. -/
theorem orbit_one_disjoint_neutral : Disjoint (PGLTwo.orbit k 1) (neutralComponent k) :=
  Set.disjoint_left.2 fun x hx hy => by
    have h := (grParity_orbit k 1 hx).symm.trans (grParity_neutral k hy)
    exact absurd h (by decide)

theorem mem_schubertVariety_iff (n : ℕ) (x : PGLTwo k) :
    x ∈ PGLTwo.schubertVariety k n ↔ ∃ m : ℕ, (m ≤ n ∧ m % 2 = n % 2) ∧ x ∈ PGLTwo.orbit k m := by
  simp only [PGLTwo.schubertVariety, AddSubmonoid.mem_closure_singleton, Set.mem_iUnion,
    exists_prop]
  refine exists_congr fun m => and_congr_left fun _ => ⟨?_, ?_⟩
  · rintro ⟨j, hj⟩
    rw [nsmul_eq_mul] at hj
    omega
  · rintro ⟨h1, h2⟩
    exact ⟨(n - m) / 2, by rw [nsmul_eq_mul]; omega⟩

/-- `Ḡr_n` is the union of the `Gr_m`, `m ≤ n` of the same parity as `n`.
Catalogue: rt-con-n-orbits-s-m-pgl-2-affine-grassmannian-stratification-r-n. -/
theorem schubertVariety_eq (n : ℕ) : PGLTwo.schubertVariety k n =
    ⋃ (m : ℕ) (_ : m ≤ n ∧ m % 2 = n % 2), PGLTwo.orbit k m := by
  ext x
  rw [mem_schubertVariety_iff]
  simp only [Set.mem_iUnion, exists_prop]

/-- Non-instance: `Ḡr_1 = Gr_1` misses the base point; it is disjoint from `Gr^(0)`.
Catalogue: rt-con-n-orbits-s-m-pgl-2-affine-grassmannian-stratification-r-n. -/
theorem schubertVariety_one_disjoint_neutral :
    Disjoint (PGLTwo.schubertVariety k 1) (neutralComponent k) :=
  Set.disjoint_left.2 fun x hx hy => by
    obtain ⟨m, ⟨h1, h2⟩, hm⟩ := (mem_schubertVariety_iff k 1 x).1 hx
    obtain rfl : m = 1 := by omega
    exact Set.disjoint_left.1 (orbit_one_disjoint_neutral k) hm hy

/-- `t^m = diag(t^m, 1)` lies on `S_m`.
Catalogue: rt-con-n-orbits-s-m-pgl-2-affine-grassmannian-stratification-r-n. -/
theorem diagTPow_mem_semiInfiniteOrbit (m : ℤ) :
    (QuotientGroup.mk (Matrix.ProjGenLinGroup.mk (PGLTwo.diagTPow k m)) : PGLTwo k) ∈
      PGLTwo.semiInfiniteOrbit k m :=
  ⟨0, by simp only [AddChar.map_zero_eq_one, one_mul]⟩

/-- Non-instance: `S_1` is disjoint from `Gr^(0)` (it lies in `Gr^(1)`).
Catalogue: rt-con-n-orbits-s-m-pgl-2-affine-grassmannian-stratification-r-n. -/
theorem semiInfiniteOrbit_one_disjoint_neutral :
    Disjoint (PGLTwo.semiInfiniteOrbit k 1) (neutralComponent k) :=
  Set.disjoint_left.2 fun x hx hy => by
    obtain ⟨a, rfl⟩ := hx
    have h' : parity k (Matrix.ProjGenLinGroup.mk
        (Matrix.GeneralLinearGroup.upperRightHom a * PGLTwo.diagTPow k 1)) = 1 :=
      grParity_neutral k hy
    rw [map_mul, map_mul, parity_upperRight, parity_diagTPow, one_mul] at h'
    exact absurd h' (by decide)

/-- The stratum `Ḡr_0 ∩ S_0` is a point (`ℂ^{(0+0)/2}`).
Catalogue: rt-con-n-orbits-s-m-pgl-2-affine-grassmannian-stratification-r-n. -/
theorem schubertVariety_zero_inter_semiInfiniteOrbit_zero :
    PGLTwo.schubertVariety k 0 ∩ PGLTwo.semiInfiniteOrbit k 0 =
      {(QuotientGroup.mk 1 : PGLTwo k)} := by
  have h0 : PGLTwo.schubertVariety k 0 = PGLTwo.orbit k 0 := by
    ext x
    rw [mem_schubertVariety_iff]
    constructor
    · rintro ⟨m, ⟨h1, _⟩, hm⟩
      obtain rfl : m = 0 := by omega
      exact hm
    · exact fun hx => ⟨0, ⟨le_rfl, rfl⟩, hx⟩
  rw [h0, orbit_zero]
  refine Set.inter_eq_left.2 (Set.singleton_subset_iff.2 ?_)
  have h := diagTPow_mem_semiInfiniteOrbit k 0
  rwa [diagTPow_zero, map_one] at h

/-- `v = ord_t` on `k((t))`, with `v 0 = ⊤`. -/
abbrev val : AddValuation (LaurentSeries k) (WithTop ℤ) := HahnSeries.addVal ℤ k

/-- All entries of `M` have `ord_t ≥ j`. -/
def EntriesGe (j : ℤ) (M : Matrix (Fin 2) (Fin 2) (LaurentSeries k)) : Prop :=
  ∀ a b, (j : WithTop ℤ) ≤ val k (M a b)

section Content

variable {k}

theorem entriesGe_mul {i j : ℤ} {A M : Matrix (Fin 2) (Fin 2) (LaurentSeries k)}
    (hA : EntriesGe k i A) (hM : EntriesGe k j M) : EntriesGe k (i + j) (A * M) := fun a b => by
  rw [Matrix.mul_apply]
  refine AddValuation.map_le_sum _ fun c _ => ?_
  rw [AddValuation.map_mul, WithTop.coe_add]
  exact add_le_add (hA a c) (hM c b)

theorem EntriesGe.mono {i j : ℤ} {M : Matrix (Fin 2) (Fin 2) (LaurentSeries k)}
    (hM : EntriesGe k j M) (hij : i ≤ j) : EntriesGe k i M :=
  fun a b => (WithTop.coe_le_coe.2 hij).trans (hM a b)

theorem val_ofPowerSeries_nonneg (x : PowerSeries k) :
    0 ≤ val k (HahnSeries.ofPowerSeries ℤ k x) := by
  rw [HahnSeries.addVal_apply, ← WithTop.coe_zero]
  exact HahnSeries.le_orderTop_iff_forall.2 fun j hj => by
    rw [PowerSeries.coeff_coe, if_pos (by exact_mod_cast hj)]

theorem entriesGe_map (A : GL (Fin 2) (PowerSeries k)) :
    EntriesGe k 0 (Matrix.GeneralLinearGroup.map (HahnSeries.ofPowerSeries ℤ k) A :
      Matrix (Fin 2) (Fin 2) (LaurentSeries k)) := fun a b => by
  rw [Matrix.GeneralLinearGroup.map_apply, WithTop.coe_zero]
  exact val_ofPowerSeries_nonneg _

theorem entriesGe_scalar {e : ℤ} (u : (LaurentSeries k)ˣ) (hu : val k u = e) :
    EntriesGe k e (Matrix.GeneralLinearGroup.scalar (Fin 2) u :
      Matrix (Fin 2) (Fin 2) (LaurentSeries k)) := fun a b => by
  fin_cases a <;> fin_cases b <;> simp [hu]

theorem entriesGe_diagTPow (n : ℕ) :
    EntriesGe k 0 (PGLTwo.diagTPow k n : Matrix (Fin 2) (Fin 2) (LaurentSeries k)) :=
  fun a b => by
  fin_cases a <;> fin_cases b <;> simp [PGLTwo.diagTPow]

theorem not_entriesGe_diagTPow (m : ℤ) :
    ¬ EntriesGe k 1 (PGLTwo.diagTPow k m : Matrix (Fin 2) (Fin 2) (LaurentSeries k)) :=
  fun h => by
  have h11 := h 1 1
  simp only [PGLTwo.diagTPow] at h11
  simp at h11
  exact absurd (WithTop.coe_le_coe.1 h11) (by norm_num)

theorem val_det_diagTPow (m : ℤ) :
    val k (Matrix.GeneralLinearGroup.det (PGLTwo.diagTPow k m) : LaurentSeries k) = m := by
  rw [Matrix.GeneralLinearGroup.val_det_apply]
  simp [PGLTwo.diagTPow, Matrix.det_fin_two_of]

theorem val_det_map (A : GL (Fin 2) (PowerSeries k)) :
    val k (Matrix.GeneralLinearGroup.det
      (Matrix.GeneralLinearGroup.map (HahnSeries.ofPowerSeries ℤ k) A) : LaurentSeries k) =
        0 := by
  rw [Matrix.GeneralLinearGroup.map_det, HahnSeries.addVal_apply_of_ne (Units.ne_zero _)]
  exact congrArg _ (order_ofPowerSeries_unit k _)

/-- `A diag(t^n, 1) u = diag(t^m, 1) B` with `A, B ∈ GL₂(k[[t]])`, `u ∈ k((t))^×` forces `n = m`:
`ord_t det` gives `n + 2 ord_t u = m`, and `min ord_t (entries)`, which is `0` on both sides
and shifted by `ord_t u`, gives `ord_t u = 0`. -/
theorem eq_of_map_mul_diagTPow {n m : ℕ} (A B : GL (Fin 2) (PowerSeries k))
    (u : (LaurentSeries k)ˣ)
    (h : Matrix.GeneralLinearGroup.map (HahnSeries.ofPowerSeries ℤ k) A *
      PGLTwo.diagTPow k n * Matrix.GeneralLinearGroup.scalar (Fin 2) u =
        PGLTwo.diagTPow k m *
          Matrix.GeneralLinearGroup.map (HahnSeries.ofPowerSeries ℤ k) B) :
    n = m := by
  obtain ⟨e, he⟩ : ∃ e : ℤ, val k u = e :=
    ⟨(u : LaurentSeries k).order, HahnSeries.addVal_apply_of_ne u.ne_zero⟩
  have hdet := congrArg (fun g => val k (Matrix.GeneralLinearGroup.det g : LaurentSeries k)) h
  simp only [map_mul, Units.val_mul, AddValuation.map_mul, val_det_map, val_det_diagTPow,
    Matrix.GeneralLinearGroup.det_scalar, Units.val_pow_eq_pow_val, AddValuation.map_pow, he,
    zero_add, add_zero, Fintype.card_fin] at hdet
  have hdet' : (n : ℤ) + 2 * e = m := by
    exact_mod_cast hdet
  have hQ : ¬ EntriesGe k 1 ((PGLTwo.diagTPow k m *
      Matrix.GeneralLinearGroup.map (HahnSeries.ofPowerSeries ℤ k) B :
        GL (Fin 2) (LaurentSeries k)) : Matrix (Fin 2) (Fin 2) (LaurentSeries k)) := fun hq => by
    have e1 : PGLTwo.diagTPow k m =
        PGLTwo.diagTPow k m * Matrix.GeneralLinearGroup.map (HahnSeries.ofPowerSeries ℤ k) B *
          Matrix.GeneralLinearGroup.map (HahnSeries.ofPowerSeries ℤ k) B⁻¹ := by
      rw [map_inv, mul_inv_cancel_right]
    have := entriesGe_mul hq (entriesGe_map B⁻¹)
    rw [add_zero, ← Units.val_mul, ← e1] at this
    exact not_entriesGe_diagTPow m this
  have hP : ¬ EntriesGe k 1 ((Matrix.GeneralLinearGroup.map (HahnSeries.ofPowerSeries ℤ k) A *
      PGLTwo.diagTPow k n :
        GL (Fin 2) (LaurentSeries k)) : Matrix (Fin 2) (Fin 2) (LaurentSeries k)) := fun hp => by
    have e1 : PGLTwo.diagTPow k n =
        Matrix.GeneralLinearGroup.map (HahnSeries.ofPowerSeries ℤ k) A⁻¹ *
          (Matrix.GeneralLinearGroup.map (HahnSeries.ofPowerSeries ℤ k) A *
            PGLTwo.diagTPow k n) := by
      rw [map_inv, inv_mul_cancel_left]
    have := entriesGe_mul (entriesGe_map A⁻¹) hp
    rw [zero_add, ← Units.val_mul, ← e1] at this
    exact not_entriesGe_diagTPow n this
  have hP0 : EntriesGe k 0 ((Matrix.GeneralLinearGroup.map (HahnSeries.ofPowerSeries ℤ k) A *
      PGLTwo.diagTPow k n :
        GL (Fin 2) (LaurentSeries k)) : Matrix (Fin 2) (Fin 2) (LaurentSeries k)) := by
    rw [Units.val_mul, ← add_zero (0 : ℤ)]
    exact entriesGe_mul (entriesGe_map A) (entriesGe_diagTPow n)
  have hQ0 : EntriesGe k 0 ((PGLTwo.diagTPow k m *
      Matrix.GeneralLinearGroup.map (HahnSeries.ofPowerSeries ℤ k) B :
        GL (Fin 2) (LaurentSeries k)) : Matrix (Fin 2) (Fin 2) (LaurentSeries k)) := by
    rw [Units.val_mul, ← add_zero (0 : ℤ)]
    exact entriesGe_mul (entriesGe_diagTPow m) (entriesGe_map B)
  have he0 : e = 0 := by
    rcases lt_trichotomy e 0 with hlt | heq | hgt
    · refine absurd ?_ hP
      have e1 : Matrix.GeneralLinearGroup.map (HahnSeries.ofPowerSeries ℤ k) A *
          PGLTwo.diagTPow k n =
            PGLTwo.diagTPow k m *
              Matrix.GeneralLinearGroup.map (HahnSeries.ofPowerSeries ℤ k) B *
                Matrix.GeneralLinearGroup.scalar (Fin 2) u⁻¹ := by
        rw [← h, map_inv, mul_inv_cancel_right]
      have hv : val k ((u⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k) =
          ((-e : ℤ) : WithTop ℤ) := by
        rw [HahnSeries.addVal_apply_of_ne (Units.ne_zero _), WithTop.coe_inj]
        have := HahnSeries.order_mul (Units.ne_zero u) (Units.ne_zero u⁻¹)
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one, HahnSeries.order_one] at this
        rw [HahnSeries.addVal_apply_of_ne u.ne_zero, WithTop.coe_inj] at he
        omega
      rw [e1, Units.val_mul]
      exact (entriesGe_mul hQ0 (entriesGe_scalar _ hv)).mono (by omega)
    · exact heq
    · refine absurd ?_ hQ
      rw [← h, Units.val_mul]
      exact (entriesGe_mul hP0 (entriesGe_scalar u he)).mono (by omega)
  omega

end Content

/-- The orbits `Gr_n`, `n ∈ ℤ_+`, are pairwise disjoint (`n` is
`ord_t det - 2 min ord_t (entries)` on `Gr_n`).
Catalogue: rt-con-schubert-variety-affine-grassmannian. -/
theorem orbit_pairwise_disjoint :
    Pairwise (Function.onFun Disjoint fun m : ℕ => PGLTwo.orbit k m) := by
  intro m n hmn
  refine Set.disjoint_left.2 ?_
  rintro x ⟨g1, rfl⟩ ⟨g2, h2⟩
  obtain ⟨g3, hg3⟩ := QuotientGroup.eq.1 h2
  obtain ⟨A, hA⟩ := Matrix.ProjGenLinGroup.mk_surjective (g2⁻¹ * g1)
  obtain ⟨B, hB⟩ := Matrix.ProjGenLinGroup.mk_surjective g3
  have e : Matrix.ProjGenLinGroup.mk
      (Matrix.GeneralLinearGroup.map (HahnSeries.ofPowerSeries ℤ k) A * PGLTwo.diagTPow k m) =
      Matrix.ProjGenLinGroup.mk
        (PGLTwo.diagTPow k n * Matrix.GeneralLinearGroup.map (HahnSeries.ofPowerSeries ℤ k) B) := by
    rw [map_mul, map_mul, ← Matrix.ProjGenLinGroup.map_mk, ← Matrix.ProjGenLinGroup.map_mk, hA,
      hB, hg3, map_mul, map_inv]
    group
  obtain ⟨u, hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.1 e
  exact hmn (eq_of_map_mul_diagTPow A B u hu)

/-- `t^b ∈ k((t))^×`. -/
def tUnit (b : ℤ) : (LaurentSeries k)ˣ :=
  ⟨HahnSeries.single b 1, HahnSeries.single (-b) 1,
    by rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one, HahnSeries.single_zero_one],
    by rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one, HahnSeries.single_zero_one]⟩

/-- `diag(t^a, t^b) ∈ GL₂(k((t)))`, written out. -/
def diagT (a b : ℤ) : GL (Fin 2) (LaurentSeries k) :=
  ⟨!![HahnSeries.single a 1, 0; 0, HahnSeries.single b 1],
    !![HahnSeries.single (-a) 1, 0; 0, HahnSeries.single (-b) 1],
    by simp [Matrix.one_fin_two, HahnSeries.single_mul_single],
    by simp [Matrix.one_fin_two, HahnSeries.single_mul_single]⟩

/-- Test (labelling): `diag(t^a, t^b) ∈ Gr_{a-b}` for `b ≤ a`. At `(a, b) = (j, -j)` this is
the source's `diag(t^j, t^{-j}) ∈ Gr_{2j} ⊆ Gr_{SL₂}`; at `(1, 0)`, `diag(t, 1) ∈ Gr_1`.
Catalogue: rt-con-pgl-2-t-orbits-gr-n-affine-grassmannian-pgl-2. -/
theorem diagT_mem_orbit (a b : ℤ) (h : b ≤ a) :
    (QuotientGroup.mk (Matrix.ProjGenLinGroup.mk (diagT k a b)) : PGLTwo k) ∈
      PGLTwo.orbit k (a - b).toNat := by
  refine ⟨1, ?_⟩
  show QuotientGroup.mk (_ * _) = _
  rw [map_one, one_mul]
  congr 1
  refine Matrix.ProjGenLinGroup.mk_eq_mk_iff.2 ⟨tUnit k b, ?_⟩
  ext i j
  rw [Int.toNat_of_nonneg (sub_nonneg.2 h)]
  fin_cases i <;> fin_cases j <;>
    simp [PGLTwo.diagTPow, diagT, tUnit, Matrix.mul_apply, HahnSeries.single_mul_single]

/-- `[[1, 1], [0, 1]]` over `k[[t]]` maps to `[[1, 1], [0, 1]]` over `k((t))`. -/
theorem map_upperRightHom_one :
    Matrix.GeneralLinearGroup.map (HahnSeries.ofPowerSeries ℤ k)
      (Matrix.GeneralLinearGroup.upperRightHom (1 : PowerSeries k)) =
      Matrix.GeneralLinearGroup.upperRightHom 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `[[t, 1], [0, 1]] = [[1, 1], [0, 1]] diag(t, 1) ∈ Gr_1`, by `[[1, 1], [0, 1]] ∈ PGL₂[[t]]`. -/
theorem upperRight_mem_orbit_one :
    (QuotientGroup.mk (Matrix.ProjGenLinGroup.mk
      (Matrix.GeneralLinearGroup.upperRightHom 1 * PGLTwo.diagTPow k 1)) : PGLTwo k) ∈
      PGLTwo.orbit k 1 := by
  refine ⟨Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.upperRightHom 1), ?_⟩
  simp only [Matrix.ProjGenLinGroup.map_mk, map_upperRightHom_one, Nat.cast_one, ← map_mul]

/-- `[diag(t, 1)] ≠ [[t, 1], [0, 1]]` in `Gr_{PGL₂}`: `diag(t, 1) A u = [[t, 1], [0, 1]]` with
`A ∈ GL₂(k[[t]])`, `u ∈ k((t))^×` forces `ord_t u = 0` (by `ord_t det`), and then the entry
`(0, 1)` has `ord_t ≥ 1` on the left and `0` on the right. -/
theorem diagTPow_one_ne_upperRight :
    (QuotientGroup.mk (Matrix.ProjGenLinGroup.mk (PGLTwo.diagTPow k 1)) : PGLTwo k) ≠
      QuotientGroup.mk (Matrix.ProjGenLinGroup.mk
        (Matrix.GeneralLinearGroup.upperRightHom 1 * PGLTwo.diagTPow k 1)) := by
  intro h
  obtain ⟨g, hg⟩ := QuotientGroup.eq.1 h
  obtain ⟨A, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective g
  have e : Matrix.ProjGenLinGroup.mk
      (PGLTwo.diagTPow k 1 * Matrix.GeneralLinearGroup.map (HahnSeries.ofPowerSeries ℤ k) A) =
      Matrix.ProjGenLinGroup.mk
        (Matrix.GeneralLinearGroup.upperRightHom 1 * PGLTwo.diagTPow k 1) := by
    rw [map_mul, ← Matrix.ProjGenLinGroup.map_mk, hg, mul_inv_cancel_left]
  obtain ⟨u, hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.1 e
  obtain ⟨e, he⟩ : ∃ e : ℤ, val k u = e :=
    ⟨(u : LaurentSeries k).order, HahnSeries.addVal_apply_of_ne u.ne_zero⟩
  have hU : Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.upperRightHom
      (1 : LaurentSeries k)) = 1 := by
    ext
    simp [Matrix.det_fin_two_of]
  have hdet := congrArg (fun g => val k (Matrix.GeneralLinearGroup.det g : LaurentSeries k)) hu
  simp only [map_mul, Units.val_mul, AddValuation.map_mul, val_det_map, val_det_diagTPow,
    Matrix.GeneralLinearGroup.det_scalar, Units.val_pow_eq_pow_val, AddValuation.map_pow, he,
    add_zero, Fintype.card_fin, hU, Units.val_one, AddValuation.map_one, zero_add] at hdet
  have he0 : e = 0 := by
    have : (1 : ℤ) + 2 * e = 1 := by exact_mod_cast hdet
    omega
  have h01 := congrArg (fun g : GL (Fin 2) (LaurentSeries k) =>
    val k ((g : Matrix (Fin 2) (Fin 2) (LaurentSeries k)) 0 1)) hu
  simp [PGLTwo.diagTPow, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] at h01
  have ho : ((u : LaurentSeries k).order : WithTop ℤ) = 0 := by
    rw [← HahnSeries.addVal_apply_of_ne u.ne_zero, he, he0, WithTop.coe_zero]
  rw [ho, add_zero] at h01
  have h1 : (1 : WithTop ℤ) ≤ 1 + val k (HahnSeries.ofPowerSeries ℤ k
      ((A : Matrix (Fin 2) (Fin 2) (PowerSeries k)) 0 1)) :=
    le_add_of_nonneg_right (val_ofPowerSeries_nonneg _)
  rw [h01] at h1
  exact absurd h1 (by decide)

/-- Test (the `N((t))` factor): the stratum `Ḡr_1 ∩ S_1 ≅ 𝔸^{(1+1)/2} = 𝔸^1` has more than
one point. It contains `[[t, 0], [0, 1]]` (`a = 0`) and `[[t, 1], [0, 1]]` (`a = 1`), both in
`Gr_1`.
Catalogue: rt-con-n-orbits-s-m-pgl-2-affine-grassmannian-stratification-r-n. -/
theorem schubertVariety_one_inter_semiInfiniteOrbit_one_nontrivial :
    (PGLTwo.schubertVariety k 1 ∩ PGLTwo.semiInfiniteOrbit k 1).Nontrivial := by
  refine ⟨_, ⟨(mem_schubertVariety_iff k 1 _).2 ⟨1, ⟨le_rfl, rfl⟩, ?_⟩,
    diagTPow_mem_semiInfiniteOrbit k 1⟩, _,
    ⟨(mem_schubertVariety_iff k 1 _).2 ⟨1, ⟨le_rfl, rfl⟩, upperRight_mem_orbit_one k⟩, 1, rfl⟩,
    diagTPow_one_ne_upperRight k⟩
  exact ⟨1, by simp only [map_one, one_mul, Nat.cast_one]⟩

end PGLTwo

section AdjointMap

/-- `b⁻ ⊆ 𝔤𝔩₂(ℚ)`, the lower triangular matrices. -/
def borelMinus : Set (Matrix (Fin 2) (Fin 2) ℚ) := {x | x 0 1 = 0}

/-- `p(x, 1) = x`.
Catalogue: rt-con-morphism-p-b-n-g. -/
theorem borelUnipotentMap_one {G 𝔤 : Type*} [Group G] [MulAction G 𝔤] (bm : Set 𝔤)
    (Np : Subgroup G) (x : bm) : MulAction.borelUnipotentMap bm Np (x, 1) = x :=
  one_smul G (x : 𝔤)

/-- `p(h, u) = u h u⁻¹` for `h = diag(1, -1)`, `u = [[1, 1], [0, 1]]`: `[[1, -2], [0, -1]]`.
Catalogue: rt-con-morphism-p-b-n-g. -/
theorem borelUnipotentMap_sl2 :
    MulAction.borelUnipotentMap borelMinus (⊤ : Subgroup (ConjAct (GL (Fin 2) ℚ)))
      (⟨!![1, 0; 0, -1], by simp [borelMinus]⟩,
        ⟨ConjAct.toConjAct (Matrix.GeneralLinearGroup.upperRightHom 1), trivial⟩) =
      !![1, -2; 0, -1] := by
  simp only [MulAction.borelUnipotentMap, ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

end AdjointMap

section Compactification

variable {G : Type*} [Group G] (N Kn : Subgroup G)

/-- Indiscrete topology: the closure of the orbit is everything, so `N(K)^{G(O)_n} = G`.
Catalogue: rt-con-ind-proper-compactification-n-g-n-compactified-action-map. -/
theorem orbitClosurePreimage_indiscrete :
    @QuotientGroup.orbitClosurePreimage G _ N Kn ⊤ = Set.univ := by
  ext g
  simp only [QuotientGroup.orbitClosurePreimage, Set.mem_preimage, Set.mem_univ, iff_true]
  rw [@mem_closure_iff _ ⊤]
  intro o ho hg
  rcases (TopologicalSpace.isOpen_top_iff o).1 ho with rfl | rfl
  · simp at hg
  · exact ⟨_, Set.mem_univ _, 1, rfl⟩

/-- Discrete topology: no compactification, `N(K)^{G(O)_n} = N · G(O)_n`.
Catalogue: rt-con-ind-proper-compactification-n-g-n-compactified-action-map. -/
theorem orbitClosurePreimage_discrete :
    @QuotientGroup.orbitClosurePreimage G _ N Kn ⊥ =
      {g | ∃ x : N, (QuotientGroup.mk (x : G) : G ⧸ Kn) = QuotientGroup.mk g} := by
  let _t : TopologicalSpace (G ⧸ Kn) := ⊥
  have _d : DiscreteTopology (G ⧸ Kn) := ⟨rfl⟩
  ext g
  simp only [QuotientGroup.orbitClosurePreimage, closure_discrete, Set.mem_preimage,
    Set.mem_range, Set.mem_ofPred_eq]

/-- The balanced product identifies `(g, x)` with `(g h⁻¹, h x)`, and `act` is `g x` on both.
Catalogue: rt-con-ind-proper-compactification-n-g-n-compactified-action-map. -/
theorem balancedProduct_mk_eq {S : Set G} {X : Type*} [MulAction G X] (g : G) (hg : g ∈ S)
    (h : Kn) (hgh : g * (h : G)⁻¹ ∈ S) (x : X) :
    (Quot.mk _ (⟨g, hg⟩, x) : MulAction.BalancedProduct S Kn X) =
        Quot.mk _ (⟨g * (h : G)⁻¹, hgh⟩, (h : G) • x) ∧
      MulAction.BalancedProduct.act
        (Quot.mk _ (⟨g * (h : G)⁻¹, hgh⟩, (h : G) • x) : MulAction.BalancedProduct S Kn X) =
        g • x :=
  ⟨Quot.sound ⟨h, rfl, rfl⟩, by
    show (g * (h : G)⁻¹) • (h : G) • x = g • x
    rw [mul_smul, inv_smul_smul]⟩

/-- `G ×^G X ≅ X`: for `S = G` and `K = G`, `act` is a bijection.
Catalogue: rt-con-ind-proper-compactification-n-g-n-compactified-action-map. -/
theorem balancedProduct_act_bijective {X : Type*} [MulAction G X] :
    Function.Bijective
      (MulAction.BalancedProduct.act : MulAction.BalancedProduct (Set.univ : Set G) ⊤ X → X) := by
  refine ⟨fun p q hpq => ?_, fun x => ⟨Quot.mk _ (⟨1, trivial⟩, x), one_smul G x⟩⟩
  induction p using Quot.ind with | mk p =>
  induction q using Quot.ind with | mk q =>
  change (p.1 : G) • p.2 = (q.1 : G) • q.2 at hpq
  refine Quot.sound ⟨⟨(q.1 : G)⁻¹ * p.1, trivial⟩, ?_, ?_⟩
  · simp only [mul_inv_rev, inv_inv, mul_inv_cancel_left]
  · rw [mul_smul, hpq, inv_smul_smul]

end Compactification

section RootsOfUnity

/-- Non-instance: `1/2 ∉ O` for `k = ℚ` (the roots of unity of `ℚ` are `±1`, so `O = ℤ`).
Catalogue: rt-def-ring-o-z-linear-combinations-n-th-roots-unity. -/
theorem half_not_mem_rootsOfUnityClosure (n : ℕ) [NeZero n] :
    (1 / 2 : ℚ) ∉ Subring.rootsOfUnityClosure ℚ n := by
  intro h
  have hle : Subring.rootsOfUnityClosure ℚ n ≤ (Int.castRingHom ℚ).range := by
    refine Subring.closure_le.2 fun x (hx : x ^ n = 1) => ?_
    rcases pow_eq_one_iff_cases.1 hx with h0 | rfl | ⟨rfl, _⟩
    · exact absurd h0 (NeZero.ne n)
    · exact ⟨1, by simp⟩
    · exact ⟨-1, by simp⟩
  obtain ⟨m, hm⟩ := hle h
  have h2 : ((2 * m : ℤ) : ℚ) = 1 := by
    push_cast
    rw [show (Int.castRingHom ℚ) m = (m : ℚ) from rfl] at hm
    rw [hm]
    norm_num
  have : 2 * m = 1 := by exact_mod_cast h2
  omega

/-- `i ∈ O` for `k = ℂ`, `n = 4`.
Catalogue: rt-def-ring-o-z-linear-combinations-n-th-roots-unity. -/
theorem I_mem_rootsOfUnityClosure : Complex.I ∈ Subring.rootsOfUnityClosure ℂ 4 :=
  Subring.subset_closure Complex.I_pow_four

end RootsOfUnity

section RepresentationRing

open Polynomial

/-- `b_0 b_j = b_j` (`b_0` is the unit, the trivial representation).
Catalogue: rt-con-representation-ring-sl2. -/
theorem slTwoRepBasis_zero_mul (j : ℕ) : slTwoRepBasis 0 * slTwoRepBasis j = slTwoRepBasis j := by
  rw [slTwoRepBasis, Nat.cast_zero, Chebyshev.S_zero, one_mul]

/-- `b_j` has dimension `j + 1`: its value at `X = 2 = dim V_1`.
Catalogue: rt-con-representation-ring-sl2. -/
theorem slTwoRepBasis_eval_two (j : ℕ) : (slTwoRepBasis j).eval 2 = (j : ℤ) + 1 := by
  simp only [slTwoRepBasis, Chebyshev.S_eval_two, Int.cast_id]

/-- Clebsch–Gordan: `b_1 b_2 = b_3 + b_1`.
Catalogue: rt-con-representation-ring-sl2. -/
theorem slTwoRepBasis_one_mul_two :
    slTwoRepBasis 1 * slTwoRepBasis 2 = slTwoRepBasis 3 + slTwoRepBasis 1 := by
  have h3 := Chebyshev.S_add_two ℤ 1
  norm_num only at h3
  simp only [slTwoRepBasis, Nat.cast_ofNat, Nat.cast_one, h3, Chebyshev.S_two, Chebyshev.S_one]
  ring

theorem S_comp_neg_X : ∀ n : ℕ, (Chebyshev.S ℤ n).comp (-X) = (-1) ^ n * Chebyshev.S ℤ n
  | 0 => by simp
  | 1 => by simp
  | n + 2 => by
    have h := Chebyshev.S_add_two ℤ n
    have ih1 := S_comp_neg_X (n + 1)
    have ih0 := S_comp_neg_X n
    push_cast at ih1 ⊢
    rw [h, sub_comp, mul_comp, X_comp, ih1, ih0]
    ring

/-- The even polynomials. -/
def evenPolys : AddSubgroup ℤ[X] where
  carrier := {p | p.comp (-X) = p}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, add_comp] at ha hb ⊢
    rw [ha, hb]
  zero_mem' := by simp
  neg_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq, neg_comp] at ha ⊢
    rw [ha]

/-- `1 = b_0 ∈ R'` (the trivial representation of `PGL₂`).
Catalogue: rt-con-representation-ring-pgl2. -/
theorem one_mem_pglTwoRepRing : (1 : ℤ[X]) ∈ pglTwoRepRing :=
  AddSubgroup.subset_closure
    ⟨0, by simp only [slTwoRepBasis, mul_zero, Nat.cast_zero, Chebyshev.S_zero]⟩

/-- Non-instance: `b_1 = X ∉ R'` (the standard representation does not factor through `PGL₂`).
Catalogue: rt-con-representation-ring-pgl2. -/
theorem X_not_mem_pglTwoRepRing : (X : ℤ[X]) ∉ pglTwoRepRing := by
  intro hX
  have hle : pglTwoRepRing ≤ evenPolys := (AddSubgroup.closure_le _).2 (by
    rintro _ ⟨j, rfl⟩
    show (Chebyshev.S ℤ ((2 * j : ℕ) : ℤ)).comp (-X) = Chebyshev.S ℤ ((2 * j : ℕ) : ℤ)
    rw [S_comp_neg_X, pow_mul, neg_one_sq, one_pow, one_mul])
  have h : (X : ℤ[X]).comp (-X) = X := hle hX
  rw [X_comp] at h
  have h1 := congrArg (coeff · 1) h
  norm_num at h1

/-- Closure under the product in an instance: `b_2 b_2 = b_4 + b_2 + b_0 ∈ R'`.
Catalogue: rt-con-representation-ring-pgl2. -/
theorem slTwoRepBasis_two_mul_two_mem :
    slTwoRepBasis 2 * slTwoRepBasis 2 ∈ pglTwoRepRing := by
  have h3 := Chebyshev.S_add_two ℤ 1
  have h4 := Chebyshev.S_add_two ℤ 2
  norm_num only at h3 h4
  have e : slTwoRepBasis 2 * slTwoRepBasis 2 =
      slTwoRepBasis (2 * 2) + slTwoRepBasis (2 * 1) + slTwoRepBasis (2 * 0) := by
    simp only [slTwoRepBasis, Nat.reduceMul, Nat.cast_ofNat, Nat.cast_zero, h4, h3,
      Chebyshev.S_two, Chebyshev.S_one, Chebyshev.S_zero]
    ring
  rw [e]
  exact add_mem (add_mem (AddSubgroup.subset_closure ⟨2, rfl⟩)
    (AddSubgroup.subset_closure ⟨1, rfl⟩)) (AddSubgroup.subset_closure ⟨0, rfl⟩)

end RepresentationRing

end SchubertPGLTwoSanity
