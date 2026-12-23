/-
Closed unions of Iwahori cells.
-/
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.Sweep
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.Triangular

/-!
# Closed unions of cells

A root point moving along a line is a polynomial curve of lattices.  So the sweep at a wall of
the alcove carries a closed union of Iwahori cells to a closed union, and every cell lies in a
closed union of cells in its class modulo coroots.

## Main definitions

* `HopfAlgebra.CellDatum.cells`: a finite union of cells.

## Main results

* `HopfAlgebra.WeightRep.exists_isPolyCurve`: lines of root points are polynomial curves.
* `HopfAlgebra.WeightRep.exists_isClosedSet_cells`: closed unions of cells in one class.
-/

noncomputable section

open Multiplicative (ofAdd)
open AlgebraicGeometry (LoopGroup ArcGroup)
open LaurentSeries
open scoped Matrix

universe u

namespace HopfAlgebra.WeightRep

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] {D : CellDatum k H ι X Y} {n : ℕ} (V : WeightRep D.torus n)

/-- The degree of an inverse. -/
theorem degree_inv (g : LoopGroup k H k) : V.degree g⁻¹ = -V.degree g := by
  have h := V.degree_mul g g⁻¹
  rw [mul_inv_cancel, ← map_one (ArcGroup.toLoopGroup k H k), degree_toLoopGroup] at h
  omega

/-- Arcs have degree zero. -/
theorem degree_eq_zero_of_mem_range {g : LoopGroup k H k}
    (h : g ∈ (ArcGroup.toLoopGroup k H k).range) : V.degree g = 0 := by
  obtain ⟨a, rfl⟩ := h
  exact V.degree_toLoopGroup a

/-- Root points have degree zero. -/
theorem degree_x (i : ι) (r : LaurentSeries k) : V.degree (D.x i r) = 0 := by
  obtain ⟨j, hj⟩ : ∃ j : ℕ, r ∈ degreeGE (-j : ℤ) := by
    refine ⟨(-r.order).toNat, fun m hm => ?_⟩
    by_contra hne
    have := HahnSeries.order_le_of_coeff_ne_zero hne
    omega
  have h := D.tpow_loopRoot ((j : ℤ) • D.P.coroot i) (D.x_mem_loopRoot hj (i := i))
  have h0 : 0 ≤ (-j : ℤ) + D.P.root' i ((j : ℤ) • D.P.coroot i) := by
    rw [map_zsmul, RootPairing.root'_coroot_eq_pairing, RootPairing.pairing_same, smul_eq_mul]
    omega
  have h1 := V.degree_eq_zero_of_mem_range (D.loopRoot_le_range h0 h)
  rw [degree_mul, degree_mul, degree_inv] at h1
  omega

/-- A constant curve is polynomial. -/
theorem exists_isPolyCurve_const (g : LoopGroup k H k) :
    ∃ M, V.IsPolyCurve M fun _ => g := by
  obtain ⟨M, hM⟩ := V.exists_poles_le g
  exact ⟨M, fun _ i j => hM i j, fun i j m => ⟨Polynomial.C ((V.mat g i j).coeff m),
    fun s => (Polynomial.eval_C).symm⟩⟩

variable [NeZero (2 : k)]

/-- A line of monomial root points, translated, is a polynomial curve. -/
theorem exists_isPolyCurve (a : ι) (m : ℤ) (c : k) (g : LoopGroup k H k) :
    ∃ M, V.IsPolyCurve M fun s => D.x a (HahnSeries.single m (c * s)) * g := by
  classical
  choose P hP hsupp h0 using fun l p => V.exists_mat_x a l p
  set B := Finset.univ.sup fun q : Fin n × Fin n => (P q.1 q.2).natDegree
  obtain ⟨Mg, hMg⟩ := V.exists_poles_le g
  set Mx := B * m.natAbs
  have hval : ∀ l p (u : k), V.mat (D.x a (HahnSeries.single m u)) l p =
      ∑ q ∈ Finset.range ((P l p).natDegree + 1),
        HahnSeries.single ((q : ℤ) * m) ((P l p).coeff q * u ^ q) := by
    intro l p u
    rw [hP, Polynomial.aeval_eq_sum_range]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Algebra.smul_def, HahnSeries.single_pow, nsmul_eq_mul,
      show algebraMap k (LaurentSeries k) ((P l p).coeff q) =
        HahnSeries.single 0 ((P l p).coeff q) by
        simp [HahnSeries.algebraMap_apply'],
      HahnSeries.single_mul_single, zero_add]
  have hxp : ∀ l p (u : k),
      V.mat (D.x a (HahnSeries.single m u)) l p ∈ degreeGE (-Mx : ℤ) := by
    intro l p u
    rw [hval]
    refine sum_mem fun q hq => degreeGE_anti ?_ (single_mem_degreeGE _ _)
    have h1 : q ≤ B := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hq)).trans
      (Finset.le_sup (f := fun q : Fin n × Fin n => (P q.1 q.2).natDegree)
        (Finset.mem_univ (l, p)))
    have h2 : |(q : ℤ) * m| ≤ (Mx : ℤ) := by
      rw [abs_mul, Nat.abs_cast, Nat.cast_mul, Int.natCast_natAbs]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (abs_nonneg _)
    have := abs_le.1 h2
    omega
  refine ⟨Mx + Mg, fun s l p => ⟨?_, ?_⟩, fun l p q' => ?_⟩
  · rw [mat_mul, Matrix.mul_apply]
    exact sum_mem fun q _ => degreeGE_anti (by omega) (mul_mem_degreeGE (hxp l q _) (hMg q p).1)
  · rw [mul_inv_rev, D.x_inv, ← HahnSeries.single_neg, mat_mul, Matrix.mul_apply]
    exact sum_mem fun q _ => degreeGE_anti (by omega) (mul_mem_degreeGE (hMg l q).2 (hxp q p _))
  · refine ⟨∑ j, ∑ q ∈ Finset.range ((P l j).natDegree + 1),
      Polynomial.C ((P l j).coeff q * c ^ q * (V.mat g j p).coeff (q' - (q : ℤ) * m)) *
        Polynomial.X ^ q, fun s => ?_⟩
    rw [mat_mul, Matrix.mul_apply, HahnSeries.coeff_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hval, Finset.sum_mul, HahnSeries.coeff_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [HahnSeries.coeff_single_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, mul_pow]
    ring

end HopfAlgebra.WeightRep

namespace HopfAlgebra.CellDatum

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y) (b : D.P.Base)
  [Infinite k] [Finite ι] [D.P.IsReduced] [Module.Finite ℤ X]

/-- A finite union of cells. -/
def cells (F : Finset Y) : Set (LoopGroup k H k) :=
  {g | ∃ y ∈ F, g ∈ (D.iwahoriDatum b).cell y}

/-- Membership in a cell. -/
theorem mem_cell_iff {g : LoopGroup k H k} {y : Y} :
    g ∈ (D.iwahoriDatum b).cell y ↔ ∃ i ∈ D.iwahori b, ∃ c ∈ (ArcGroup.toLoopGroup k H k).range,
      g = i * D.tpow (ofAdd y) * c :=
  DoubleCoset.mem_doubleCoset

/-- Cells are stable under the Iwahori subgroup on the left. -/
theorem mul_mem_cell {i g : LoopGroup k H k} {y : Y} (hi : i ∈ D.iwahori b)
    (hg : g ∈ (D.iwahoriDatum b).cell y) : i * g ∈ (D.iwahoriDatum b).cell y := by
  obtain ⟨i', hi', c, hc, rfl⟩ := (D.mem_cell_iff b).1 hg
  exact (D.mem_cell_iff b).2 ⟨i * i', mul_mem hi hi', c, hc, by group⟩

omit [Infinite k] [Finite ι] [D.P.IsReduced] [Module.Finite ℤ X] in
/-- The coroot at a power of `t` is a translation. -/
theorem cotor_unitT_zpow (a : ι) (m : ℤ) :
    D.cotor a (unitT k ^ m) = D.tpow (ofAdd (m • D.P.coroot a)) := by
  change D.tor _ = D.tor _
  refine congrArg _ (MonoidHom.ext fun y => ?_)
  simp only [cocharacterPoint, MonoidHom.comp_apply, Units.coeHom_apply, zpowersHom_apply,
    ← zpow_mul]
  refine congrArg (fun n : ℤ => ((unitT k ^ n : (LaurentSeries k)ˣ) : LaurentSeries k)) ?_
  simp

/-- The reflection in an affine wall. -/
def wallMap (a : ι) (m : ℤ) (y : Y) : Y := D.P.coreflection a y + m • D.P.coroot a

/-- A representative of the reflection in an affine wall. -/
def wallRep (a : ι) (m : ℤ) : LoopGroup k H k := (D.cotor a (unitT k ^ m) * D.w a)⁻¹

omit [Module.Finite ℤ X] [Finite ι] [D.P.IsReduced] [Infinite k] in
/-- The representative moves translations by the reflection. -/
theorem wallRep_tpow (a : ι) (m : ℤ) (y : Y) :
    D.wallRep a m * D.tpow (ofAdd y) = D.tpow (ofAdd (D.wallMap a m y)) * (D.w a)⁻¹ := by
  have h := D.w_tpow a (D.wallMap a m y)
  have he : D.P.coreflection a (D.wallMap a m y) = y - m • D.P.coroot a := by
    rw [wallMap, map_add, RootPairing.coreflection_same, map_zsmul,
      RootPairing.coreflection_apply_self, smul_neg, sub_eq_add_neg]
  rw [he, sub_eq_add_neg, add_comm y, ofAdd_add, map_mul, ofAdd_neg, map_inv,
    ← D.cotor_unitT_zpow] at h
  rw [wallRep, mul_inv_rev, mul_assoc, inv_mul_eq_iff_eq_mul, ← mul_assoc, h, mul_assoc,
    mul_inv_cancel, mul_one]

omit [Module.Finite ℤ X] [Finite ι] in
/-- The representative carries filtered root subgroups to those of the reflected affine root,
from both sides. -/
theorem wallRep_loopRoot (a : ι) (m : ℤ) {i : ι} {p : ℤ} {g : LoopGroup k H k}
    (hg : g ∈ D.loopRoot i p) :
    D.wallRep a m * g * (D.wallRep a m)⁻¹ ∈
        D.loopRoot (D.P.reflectionPerm a i) (p - m * D.P.pairing i a) ∧
      (D.wallRep a m)⁻¹ * g * D.wallRep a m ∈
        D.loopRoot (D.P.reflectionPerm a i) (p - m * D.P.pairing i a) := by
  have hneg : D.P.root' i (-(m • D.P.coroot a)) = -(m * D.P.pairing i a) := by
    rw [map_neg, map_zsmul, RootPairing.root'_coroot_eq_pairing, smul_eq_mul]
  have hrefl : D.P.root' (D.P.reflectionPerm a i) (m • D.P.coroot a) = -(m * D.P.pairing i a) := by
    rw [map_zsmul, RootPairing.root'_coroot_eq_pairing,
      ← RootPairing.pairing_reflectionPerm, RootPairing.pairing_reflectionPerm_self_right,
      smul_eq_mul, mul_neg]
  constructor
  · have h := D.w_inv_loopRoot a i (D.tpow_loopRoot (-(m • D.P.coroot a)) hg)
    rw [hneg, ← sub_eq_add_neg] at h
    convert h using 1
    rw [wallRep, inv_inv, mul_inv_rev, D.cotor_unitT_zpow, ofAdd_neg, map_inv]
    group
  · have h := D.tpow_loopRoot (m • D.P.coroot a) (D.w_loopRoot a i hg)
    rw [hrefl, ← sub_eq_add_neg] at h
    convert h using 1
    rw [wallRep, inv_inv, D.cotor_unitT_zpow]
    group

omit [Module.Finite ℤ X] [Finite ι] [D.P.IsReduced] [Infinite k] in
/-- The representative normalises the torus arcs. -/
theorem wallRep_torusArcs (a : ι) (m : ℤ) {g : LoopGroup k H k} (hg : g ∈ D.torusArcs) :
    D.wallRep a m * g * (D.wallRep a m)⁻¹ ∈ D.torusArcs ∧
      (D.wallRep a m)⁻¹ * g * D.wallRep a m ∈ D.torusArcs := by
  constructor
  · have h2 := D.tpow_torusArcs (-(m • D.P.coroot a)) hg
    have h := D.w_inv_torusArcs a (h2.symm ▸ hg)
    convert h using 1
    rw [wallRep, inv_inv, mul_inv_rev, D.cotor_unitT_zpow, ofAdd_neg, map_inv]
    group
  · have h2 := D.w_torusArcs a hg
    have h := D.tpow_torusArcs (m • D.P.coroot a) h2
    rw [← h] at h2
    convert h2 using 1
    rw [wallRep, inv_inv, D.cotor_unitT_zpow]
    group

omit [Module.Finite ℤ X] [Finite ι] in
/-- The monomial points of an affine root pass to those of the opposite one at inverse
parameters, up to its wall representative and elements of the Iwahori subgroup. -/
theorem exists_x_single_eq (a : ι) {m : ℤ} (hm : D.IsPosAffine b a m) :
    ∃ d : k, ∀ c : k, c ≠ 0 →
      (∃ j ∈ D.iwahori b, D.x a (HahnSeries.single m c) * D.wallRep a m =
        D.x (D.opp a) (HahnSeries.single (-m) (d * c⁻¹)) * j) ∧
      ∃ j ∈ D.iwahori b, D.wallRep a m * D.x a (HahnSeries.single m c) =
        j * D.x (D.opp a) (HahnSeries.single (-m) c⁻¹) := by
  obtain ⟨d, hd⟩ := D.exists_x_eq a
  refine ⟨d, fun c hc => ?_⟩
  set cu : (LaurentSeries k)ˣ :=
    Units.map (algebraMap k (LaurentSeries k) : k →* LaurentSeries k) (Units.mk0 c hc) with hcu
  set u : (LaurentSeries k)ˣ := cu * unitT k ^ m with hu
  have halg : ∀ (c : k) (p : ℤ), algebraMap k (LaurentSeries k) c *
      ((unitT k ^ p : (LaurentSeries k)ˣ) : LaurentSeries k) = HahnSeries.single p c :=
          fun c p => by
    rw [coe_unitT_zpow, ← AlgHom.commutes (ofPowerSeriesAlgHom k k) c, PowerSeries.algebraMap_eq]
    change HahnSeries.ofPowerSeries ℤ k (PowerSeries.C c) * _ = _
    rw [HahnSeries.ofPowerSeries_C, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add,
      mul_one]
  have hval : (u : LaurentSeries k) = HahnSeries.single m c := by
    rw [hu, Units.val_mul, hcu, Units.coe_map]
    exact halg c m
  have hinv : ((u⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k) = HahnSeries.single (-m) c⁻¹ := by
    rw [hu, mul_inv, ← zpow_neg, hcu, ← map_inv, Units.val_mul, Units.coe_map,
      Units.val_inv_eq_inv_val, Units.val_mk0]
    exact halg _ _
  have hdu : algebraMap k (LaurentSeries k) d * (↑u⁻¹ : LaurentSeries k) =
      HahnSeries.single (-m) (d * c⁻¹) := by
    rw [hinv, ← halg c⁻¹ (-m), ← mul_assoc, ← map_mul, halg]
  have hx : D.x a (HahnSeries.single m c) = D.x (D.opp a) (HahnSeries.single (-m) (d * c⁻¹)) *
      D.cotor a cu * (D.wallRep a m)⁻¹ * D.x (D.opp a) (HahnSeries.single (-m) c⁻¹) := by
    rw [← hval, hd u, hdu, hinv, wallRep, inv_inv]
    simp only [hu, D.cotor_mul, mul_assoc]
  have hck : D.cotor a cu ∈ D.torusArcs := D.cotor_mem_torusArcs a
    (by rw [hcu, Units.coe_map]; exact algebraMap_mem_degreeGE _)
    (by rw [hcu, ← map_inv, Units.coe_map]; exact algebraMap_mem_degreeGE _)
  have hpair : -m - m * D.P.pairing (D.opp a) a = m := by
    rw [RootPairing.pairing_reflectionPerm_self_left, RootPairing.pairing_same]; ring
  have hmem : ∀ c' : k, D.x (D.opp a) (HahnSeries.single (-m) c') ∈ D.loopRoot (D.opp a) (-m) :=
    fun c' => D.x_mem_loopRoot (single_mem_degreeGE _ _)
  have hroot : ∀ {g : LoopGroup k H k}, g ∈ D.loopRoot (D.P.reflectionPerm a (D.opp a))
      (-m - m * D.P.pairing (D.opp a) a) → g ∈ D.iwahori b := fun {g} h => by
    rw [hpair, opp, RootPairing.reflectionPerm_self] at h
    exact D.loopRoot_le_iwahori b hm h
  constructor
  · refine ⟨D.cotor a cu * ((D.wallRep a m)⁻¹ * D.x (D.opp a) (HahnSeries.single (-m) c⁻¹) *
      D.wallRep a m), mul_mem (D.torusArcs_le_iwahori b hck)
      (hroot (D.wallRep_loopRoot a m (hmem _)).2), ?_⟩
    rw [hx]
    group
  · refine ⟨(D.wallRep a m * D.x (D.opp a) (HahnSeries.single (-m) (d * c⁻¹)) *
      (D.wallRep a m)⁻¹) * (D.wallRep a m * D.cotor a cu * (D.wallRep a m)⁻¹),
      mul_mem (hroot (D.wallRep_loopRoot a m (hmem _)).1)
        (D.torusArcs_le_iwahori b (D.wallRep_torusArcs a m hck).1), ?_⟩
    rw [hx]
    group

/-- The union of cells swept along an affine wall. -/
theorem cells_union_image [DecidableEq Y] {a : ι} {m : ℤ} (hm : D.IsPosAffine b a m)
    (hpos : ∀ i p, D.IsPosAffine b i p → (i, p) ≠ (a, m) →
      D.IsPosAffine b (D.P.reflectionPerm a i) (p - m * D.P.pairing i a)) (F : Finset Y) :
    D.cells b (F ∪ F.image (D.wallMap a m)) =
      (⋃ c : k, (fun z => D.x a (HahnSeries.single m c) * D.wallRep a m * z) '' D.cells b F) ∪
        D.cells b F := by
  set r := D.wallRep a m with hr
  have hJ : ∀ j ∈ D.iwahoriAway b a m, r * j * r⁻¹ ∈ D.iwahori b ∧ r⁻¹ * j * r ∈ D.iwahori b := by
    intro j hj
    have hle : D.iwahoriAway b a m ≤ (D.iwahori b).comap (MulAut.conj r).toMonoidHom ⊓
        (D.iwahori b).comap (MulAut.conj r⁻¹).toMonoidHom := by
      refine (Subgroup.closure_le _).2 ?_
      rintro g (hg | ⟨i, p, hip, hne, hg⟩)
      · exact ⟨D.torusArcs_le_iwahori b (D.wallRep_torusArcs a m hg).1,
          D.torusArcs_le_iwahori b (by simpa [hr] using (D.wallRep_torusArcs a m hg).2)⟩
      · exact ⟨D.loopRoot_le_iwahori b (hpos i p hip hne) (D.wallRep_loopRoot a m hg).1,
          D.loopRoot_le_iwahori b (hpos i p hip hne)
            (by simpa [hr] using (D.wallRep_loopRoot a m hg).2)⟩
    have h : r⁻¹ * j * r⁻¹⁻¹ ∈ D.iwahori b := (hle hj).2
    exact ⟨(hle hj).1, by rwa [inv_inv] at h⟩
  have hv : ∀ c : k, D.x a (HahnSeries.single m c) ∈ D.iwahori b := fun c =>
    D.loopRoot_le_iwahori b hm (D.x_mem_loopRoot (single_mem_degreeGE m c))
  refine Set.Subset.antisymm ?_ ?_
  · rintro g ⟨y, hy, hg⟩
    rcases Finset.mem_union.1 hy with hy | hy
    · exact Or.inr ⟨y, hy, hg⟩
    · obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨i, hi, c, hc, rfl⟩ := (D.mem_cell_iff b).1 hg
      obtain ⟨j, hj, v, ⟨s, rfl⟩, hjv⟩ := D.exists_mul_of_mem_iwahori hm (inv_mem hi)
      refine Or.inl (Set.mem_iUnion.2 ⟨-s, r⁻¹ * j⁻¹ * r * D.tpow (ofAdd y₀) * (D.w a * c),
        ⟨y₀, hy₀, (D.mem_cell_iff b).2 ⟨_, (hJ _ (inv_mem hj)).2, D.w a * c,
          mul_mem (D.w_mem_range a) hc, rfl⟩⟩, ?_⟩)
      have hi' : i = D.x a (HahnSeries.single m (-s)) * j⁻¹ := by
        rw [HahnSeries.single_neg, ← D.x_inv, ← mul_inv_rev, ← hjv, inv_inv]
      have ht : D.tpow (ofAdd (D.wallMap a m y₀)) = r * D.tpow (ofAdd y₀) * D.w a := by
        rw [hr, D.wallRep_tpow, inv_mul_cancel_right]
      rw [hi', ht]
      group
  · rintro g (hg | ⟨y, hy, hg⟩)
    · obtain ⟨c₀, z, ⟨y, hy, hz⟩, rfl⟩ := Set.mem_iUnion.1 hg
      suffices h : ∃ y' ∈ F ∪ F.image (D.wallMap a m), r * z ∈ (D.iwahoriDatum b).cell y' by
        obtain ⟨y', hy', h⟩ := h
        refine ⟨y', hy', ?_⟩
        change D.x a (HahnSeries.single m c₀) * r * z ∈ _
        rw [mul_assoc]
        exact D.mul_mem_cell b (hv c₀) h
      obtain ⟨i, hi, k', hk', rfl⟩ := (D.mem_cell_iff b).1 hz
      obtain ⟨j, hj, v, ⟨c, rfl⟩, rfl⟩ := D.exists_mul_of_mem_iwahori hm hi
      have conj : ∀ {i : ι} {p : ℤ} {g : LoopGroup k H k}, g ∈ D.loopRoot i p →
          0 ≤ p - D.P.root' i y →
          (D.tpow (ofAdd y))⁻¹ * g * D.tpow (ofAdd y) ∈ (ArcGroup.toLoopGroup k H k).range := by
        intro i p g hg h
        refine D.loopRoot_le_range (i := i) (n := p + D.P.root' i (-y))
          (by rw [map_neg]; omega) ?_
        have := D.tpow_loopRoot (-y) hg
        rwa [ofAdd_neg, map_inv, inv_inv] at this
      by_cases hle : c = 0 ∨ D.P.root' a y ≤ m
      · refine ⟨_, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy),
          (D.mem_cell_iff b).2 ⟨r * j * r⁻¹, (hJ j hj).1, (D.w a)⁻¹ * ((D.tpow (ofAdd y))⁻¹ *
            D.x a (HahnSeries.single m c) * D.tpow (ofAdd y)) * k', ?_, ?_⟩⟩
        · refine mul_mem (mul_mem (inv_mem (D.w_mem_range a)) ?_) hk'
          rcases hle with rfl | hle
          · simp [D.x_zero]
          · exact conj (D.x_mem_loopRoot (single_mem_degreeGE m c)) (by omega)
        · rw [show D.tpow (ofAdd (D.wallMap a m y)) = r * D.tpow (ofAdd y) * D.w a by
            rw [hr, D.wallRep_tpow, inv_mul_cancel_right]]
          group
      · push Not at hle
        obtain ⟨d, hd⟩ := D.exists_x_single_eq b a hm
        obtain ⟨-, j', hj', he⟩ := hd c hle.1
        refine ⟨y, Finset.mem_union_left _ hy, (D.mem_cell_iff b).2
          ⟨r * j * r⁻¹ * j', mul_mem (hJ j hj).1 hj', (D.tpow (ofAdd y))⁻¹ *
            D.x (D.opp a) (HahnSeries.single (-m) c⁻¹) * D.tpow (ofAdd y) * k',
            mul_mem (conj (D.x_mem_loopRoot (single_mem_degreeGE _ _)) ?_) hk', ?_⟩⟩
        · rw [show D.P.root' (D.opp a) y = -D.P.root' a y by
            rw [opp, RootPairing.root', RootPairing.root_reflectionPerm,
              RootPairing.reflection_apply_self, map_neg]
            rfl]
          omega
        · calc r * (j * D.x a (HahnSeries.single m c) * D.tpow (ofAdd y) * k')
              = r * j * r⁻¹ * (r * D.x a (HahnSeries.single m c)) * D.tpow (ofAdd y) * k' := by
                group
            _ = _ := by rw [he]; group
    · exact ⟨y, Finset.mem_union_left _ hy, hg⟩

end HopfAlgebra.CellDatum

namespace HopfAlgebra.WeightRep

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] {D : CellDatum k H ι X Y} {n : ℕ} (V : WeightRep D.torus n)
  (b : D.P.Base) [IsAlgClosed k] [NeZero (2 : k)] [NeZero n] [Finite ι] [D.P.IsReduced]
  [Module.Finite ℤ X]

omit [IsAlgClosed k] [NeZero (2 : k)] [NeZero n] [Finite ι] [D.P.IsReduced] [Module.Finite ℤ X] in
/-- The representative of a wall has degree zero. -/
theorem degree_wallRep (a : ι) (m : ℤ) : V.degree (D.wallRep a m) = 0 := by
  rw [CellDatum.wallRep, degree_inv, ← D.x_mul_x_mul_x, degree_mul, degree_mul, degree_x,
    degree_x]
  simp

omit [NeZero (2 : k)] [NeZero n] in
/-- The cell of the unit is closed. -/
theorem isClosedSet_cells_zero : V.IsClosedSet (D.cells b {0}) := by
  classical
  have hmem : ∀ g ∈ D.cells b {0}, g ∈ (ArcGroup.toLoopGroup k H k).range := by
    rintro g ⟨y, hy, hg⟩
    obtain ⟨i, hi, c, hc, rfl⟩ := (D.mem_cell_iff b).1 hg
    rw [Finset.mem_singleton.1 hy, ofAdd_zero, map_one, mul_one]
    exact mul_mem (D.iwahori_le_range b hi) hc
  have hlat : ∀ g ∈ D.cells b {0}, V.lattice g = V.lattice 1 := fun g hg =>
    (V.lattice_eq_iff.2 (by simpa using hmem g hg)).symm
  refine ⟨0, 0, fun g hg => ⟨?_, V.degree_eq_zero_of_mem_range (hmem g hg)⟩, fun N d _ _ _ => ?_⟩
  · rw [hlat g hg, lattice_one]
    exact ⟨bound_anti (by simp), bound_anti (by simp)⟩
  · let := AffineVariety.projectiveTopology k (Fin d → Fin n × Fin (2 * N))
    have := AffineVariety.t1Space_projective (k := k) (σ := Fin d → Fin n × Fin (2 * N))
    refine Set.Finite.isClosed ((Set.finite_singleton
      (Grassmannian.pluckerPoint d (bandWindow N (V.lattice 1)))).subset ?_)
    rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    simp only [hlat g hg]
    rfl

/-- A normaliser carries a closed union of cells to a closed union. -/
theorem isClosedSet_cells_image [DecidableEq Y] (hsurj : Function.Surjective D.torus)
    {F : Finset Y} (hF : V.IsClosedSet (D.cells b F)) {g : LoopGroup k H k}
    (hg : ∀ h ∈ D.iwahori b, g * h * g⁻¹ ∈ D.iwahori b) {e : Y → Y}
    (he : (D.iwahoriDatum b).MovesBy g e) : V.IsClosedSet (D.cells b (F.image e)) := by
  obtain ⟨M, hM⟩ := V.exists_isPolyCurve_const g
  convert hF.sweep V b hM hM (δ := V.degree g) (fun _ => rfl) (fun _ => rfl)
    (fun s _ h => Iff.rfl) using 1
  refine Set.Subset.antisymm (fun h hh => Or.inr ?_) ?_
  · obtain ⟨y', hy', hh⟩ := hh
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hy'
    obtain ⟨z, hz⟩ := (D.iwahoriDatum b).exists_cell (g⁻¹ * h)
    refine ⟨g⁻¹ * h, ⟨z, ?_, hz⟩, by simp⟩
    have h1 := (D.iwahoriDatum b).normaliser_mul_mem_cell hg he hz
    rw [mul_inv_cancel_left] at h1
    have h2 : e z = e y := CellDatum.cell_unique V b hsurj h1 hh
    have he0 : ∀ x, (D.tpow (ofAdd (e x)))⁻¹ * g * D.tpow (ofAdd x) ∈
        (ArcGroup.toLoopGroup k H k).range := he.1
    have h3 := mul_mem (inv_mem (he0 z)) (he0 y)
    rw [h2, mul_inv_rev, mul_inv_rev, inv_inv] at h3
    have h4 : (D.tpow (ofAdd z))⁻¹ * 1 * D.tpow (ofAdd y) ∈
        (ArcGroup.toLoopGroup k H k).range := by
      convert h3 using 1
      group
    rw [D.eq_of_tpow_mul_mem_range b hsurj (one_mem _) h4]
    exact hy
  · have himage : ∀ z ∈ D.cells b F, g * z ∈ D.cells b (F.image e) := by
      rintro z ⟨y, hy, hz⟩
      exact ⟨e y, Finset.mem_image_of_mem e hy,
        (D.iwahoriDatum b).normaliser_mul_mem_cell hg he hz⟩
    rintro h (hh | ⟨z, hz, rfl⟩)
    · obtain ⟨s, z, hz, rfl⟩ := Set.mem_iUnion.1 hh
      exact himage z hz
    · exact himage z hz

/-- The sweep at a wall carries a closed union of cells to a closed union. -/
theorem isClosedSet_cells_wallMap [DecidableEq Y] {a : ι} {m : ℤ} (hm : D.IsPosAffine b a m)
    (hpos : ∀ i p, D.IsPosAffine b i p → (i, p) ≠ (a, m) →
      D.IsPosAffine b (D.P.reflectionPerm a i) (p - m * D.P.pairing i a))
    {F : Finset Y} (hF : V.IsClosedSet (D.cells b F)) :
    V.IsClosedSet (D.cells b (F ∪ F.image (D.wallMap a m))) := by
  obtain ⟨d, hd⟩ := D.exists_x_single_eq b a hm
  obtain ⟨MA, hA⟩ := V.exists_isPolyCurve a m 1 (D.wallRep a m)
  obtain ⟨MB, hB⟩ := V.exists_isPolyCurve (D.opp a) (-m) d 1
  simp only [one_mul] at hA
  simp only [mul_one] at hB
  have mono : ∀ {γ : k → LoopGroup k H k} {M M' : ℕ}, M ≤ M' → V.IsPolyCurve M γ →
      V.IsPolyCurve M' γ := fun h hγ =>
    ⟨fun s i j => ⟨degreeGE_anti (by omega) (hγ.1 s i j).1,
      degreeGE_anti (by omega) (hγ.1 s i j).2⟩, hγ.2⟩
  rw [D.cells_union_image b hm hpos F]
  convert hF.sweep V b (δ := 0) (mono (le_max_left MA MB) hA) (mono (le_max_right MA MB) hB)
    (fun s => by rw [degree_mul, degree_x, degree_wallRep]; rfl) (fun s => V.degree_x _ _)
    (fun s hs g => ?_) using 2
  · simp only [mul_zero, HahnSeries.single_eq_zero, D.x_zero, one_mul, Set.image_id']
  · obtain ⟨⟨j, hj, hj'⟩, -⟩ := hd s hs
    constructor
    · rintro ⟨z, ⟨y, hy, hz⟩, h⟩
      exact ⟨j * z, ⟨y, hy, D.mul_mem_cell b hj hz⟩, by rw [h, hj', mul_assoc]⟩
    · rintro ⟨z, ⟨y, hy, hz⟩, h⟩
      exact ⟨j⁻¹ * z, ⟨y, hy, D.mul_mem_cell b (inv_mem hj) hz⟩, by
        rw [h, hj', mul_assoc, mul_inv_cancel_left]⟩

/-- Every cell lies in a closed union of cells in its class modulo coroots. -/
theorem exists_isClosedSet_cells [DecidableEq Y] (hsurj : Function.Surjective D.torus) (x : Y) :
    ∃ F : Finset Y, V.IsClosedSet (D.cells b F) ∧ x ∈ F ∧
      ∀ y ∈ F, y - x ∈ b.corootLattice := by
  have hinj : ∀ y z, (D.tpow (ofAdd y))⁻¹ * D.tpow (ofAdd z) ∈
      (ArcGroup.toLoopGroup k H k).range → y = z := fun y z h =>
    D.eq_of_tpow_mul_mem_range b hsurj (one_mem _) (by rwa [mul_one])
  refine (D.iwahoriDatum b).exists_finset_superset (p := fun F => V.IsClosedSet (D.cells b F))
    (V.isClosedSet_cells_zero b) hinj
    (fun g hg e he F hF => V.isClosedSet_cells_image b hsurj hF hg.1 he)
    (fun s hs e he F hF => ?_) x
  -- the reflection of the wall is the map of its representative
  have uniq : ∀ {a : ι} {m : ℤ}, (∀ y, (D.tpow (ofAdd (D.wallMap a m y)))⁻¹ * s *
      D.tpow (ofAdd y) ∈ (ArcGroup.toLoopGroup k H k).range) → e = D.wallMap a m := by
    intro a m h
    funext y
    refine hinj _ _ ?_
    have he0 : (D.tpow (ofAdd (e y)))⁻¹ * s * D.tpow (ofAdd y) ∈
        (ArcGroup.toLoopGroup k H k).range := he.1 y
    have h1 := mul_mem he0 (inv_mem (h y))
    convert h1 using 1
    group
  rcases hs with ⟨j, hj, rfl⟩ | ⟨θ, hθ, rfl⟩
  · have hjp := b.isPos_of_mem_support hj
    have hpos : ∀ i p, D.IsPosAffine b i p → (i, p) ≠ (j, 0) →
        D.IsPosAffine b (D.P.reflectionPerm j i) (p - 0 * D.P.pairing i j) := by
      intro i p hip hne
      rw [zero_mul, sub_zero]
      rcases hip with h | ⟨rfl, hi⟩
      · exact Or.inl h
      · exact Or.inr ⟨rfl, hi.reflectionPerm hj fun h => hne (by rw [h])⟩
    rw [uniq (a := j) (m := 0) fun y => ?_]
    · exact V.isClosedSet_cells_wallMap b (Or.inr ⟨rfl, hjp⟩) hpos hF
    · rw [show D.wallMap j 0 y = D.P.coreflection j y by simp [CellDatum.wallMap]]
      exact ((D.iwahoriDatum b).movesBy_rep_inv j).1 y
  · have hpos : ∀ i p, D.IsPosAffine b i p → (i, p) ≠ (D.opp θ, 1) →
        D.IsPosAffine b (D.P.reflectionPerm (D.opp θ) i)
          (p - 1 * D.P.pairing i (D.opp θ)) := by
      intro i p hip hne
      rw [one_mul, RootPairing.pairing_reflectionPerm_self_right, sub_neg_eq_add]
      have hperm : D.P.reflectionPerm (D.opp θ) i = D.P.reflectionPerm θ i :=
        D.P.root.injective (by
          simp [RootPairing.root_reflectionPerm, RootPairing.reflection_apply, RootPairing.coroot',
            CellDatum.opp, RootPairing.coroot_reflectionPerm, RootPairing.coreflection_apply_self]
          module)
      rw [hperm]
      exact D.isPosAffine_affineWall hθ hip hne
    rw [uniq (a := D.opp θ) (m := 1) fun y => ?_]
    · exact V.isClosedSet_cells_wallMap b (Or.inl one_pos) hpos hF
    · have h := (((D.iwahoriDatum b).movesBy_tpow (-D.P.coroot θ)).mul (D.iwahoriDatum b)
        ((D.iwahoriDatum b).movesBy_rep θ)).1 (D.wallMap (D.opp θ) 1 y)
      have he' : -D.P.coroot θ + D.P.coreflection θ (D.wallMap (D.opp θ) 1 y) = y := by
        simp [CellDatum.wallMap, CellDatum.opp, RootPairing.coreflection_apply,
          RootPairing.coroot_reflectionPerm, RootPairing.root', RootPairing.root_reflectionPerm,
              map_add, map_smul]
      rw [Function.comp_apply, he'] at h
      have h1 : ((D.tpow (ofAdd y))⁻¹ * (D.tpow (ofAdd (-D.P.coroot θ)) * D.w θ) *
          D.tpow (ofAdd (D.wallMap (D.opp θ) 1 y)))⁻¹ ∈ (ArcGroup.toLoopGroup k H k).range :=
        inv_mem h
      rw [mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc] at h1
      exact h1

end HopfAlgebra.WeightRep
