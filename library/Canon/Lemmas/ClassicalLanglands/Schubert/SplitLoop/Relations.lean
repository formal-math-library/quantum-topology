/-
Weyl representatives and commutator relations in a group with a big cell.
-/
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Relations of a split reductive group

## Main results

* `HopfAlgebra.CellDatum.w_tor`: a Weyl representative reflects the torus.
* `HopfAlgebra.CellDatum.exists_w_x`: it carries a root subgroup to that of the reflected root.
* `HopfAlgebra.CellDatum.x_neg_eq`, `HopfAlgebra.CellDatum.x_swap`: the rank-one identities.
* `HopfAlgebra.CellDatum.exists_commutator`: the commutator relations.
-/

noncomputable section

open Multiplicative (ofAdd)

universe u

namespace HopfAlgebra.CellDatum

variable {k : Type*} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y)
  {R S : Type*} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

/-- The index of the opposite root. -/
abbrev opp (i : ι) : ι := D.P.reflectionPerm i i

/-- Root points add. -/
theorem x_add (i : ι) (r s : R) : D.x i (r + s) = D.x i r * D.x i s :=
  (D.isRootHom i).rootPoint_add r s

/-- The root point at zero is the unit. -/
theorem x_zero (i : ι) : D.x i (0 : R) = 1 :=
  (D.isRootHom i).rootPoint_zero

/-- The inverse of a root point. -/
theorem x_inv (i : ι) (r : R) : (D.x i r)⁻¹ = D.x i (-r) :=
  inv_eq_of_mul_eq_one_right (by rw [← x_add, add_neg_cancel, x_zero])

/-- Root points determine their parameter. -/
theorem x_injective (i : ι) : Function.Injective (D.x i : R → Points k H R) := by
  intro r s h
  obtain ⟨a, ha⟩ := (D.isRootHom i).1 Polynomial.X
  have := congrArg (fun g => Points.toAlgHom g a) h
  simpa [x, rootPoint, Points.toAlgHom_ofAlgHom, ha] using this

/-- The Weyl representative `x_i(1) x_{-i}(-1) x_i(1)`. -/
def w (i : ι) : Points k H R :=
  D.x i 1 * D.x (D.opp i) (-1) * D.x i 1

/-- Weyl representatives are natural. -/
theorem map_w (φ : R →ₐ[k] S) (i : ι) : pointsMap k H φ (D.w i) = D.w i := by
  simp [w, map_x]

/-- The coroot of `i` at a unit. -/
def cotor (i : ι) (a : Rˣ) : Points k H R :=
  D.tor (cocharacterPoint (D.P.coroot' i) a)

/-- The defining relation of Weyl representatives. -/
theorem x_mul_x_mul_x (i : ι) (a : Rˣ) :
    D.x i (a : R) * D.x (D.opp i) (-(↑a⁻¹ : R)) * D.x i (a : R) = D.cotor i a * D.w i := by
  let φ : LaurentPolynomial k →ₐ[k] R := AddMonoidAlgebra.lift k R ℤ
    ((Units.coeHom R).comp (zpowersHom Rˣ a))
  have hu : φ (universalUnit k : LaurentPolynomial k) = a := by
    rw [universalUnit, IsUnit.unit_spec, LaurentPolynomial.T]
    show φ (AddMonoidAlgebra.single 1 1) = _
    rw [AddMonoidAlgebra.lift_single, one_smul]
    simp
  have hU : Units.map (φ : LaurentPolynomial k →* R) (universalUnit k) = a := Units.ext hu
  have hu' : φ (↑(universalUnit k)⁻¹ : LaurentPolynomial k) = ↑a⁻¹ := by
    rw [← hU, ← map_inv]; rfl
  have h := congrArg (pointsMap k H φ) (D.relation i)
  simp only [map_mul, map_inv, pointsMap_rootPoint, pointsMap_torusPoint, map_one, map_neg, hu,
    hu'] at h
  rw [mul_inv_eq_iff_eq_mul] at h
  refine h.trans (congrArg₂ (· * ·) (congrArg _ (MonoidHom.ext fun y => ?_)) rfl)
  show φ (cocharacterPoint (D.P.coroot' i) (universalUnit k) y) = _
  simp only [cocharacterPoint, MonoidHom.comp_apply, Units.coeHom_apply, zpowersHom_apply]
  exact (Units.coe_map (φ : LaurentPolynomial k →* R) _).symm.trans (congrArg Units.val
    ((map_zpow _ _ _).trans (congrArg (· ^ _) (Units.ext hu))))

/-- The composite of a torus point with a reflection. -/
def reflect (i : ι) (t : Multiplicative X →* R) : Multiplicative X →* R :=
  t.comp (AddMonoidHom.toMultiplicative (D.P.reflection i).toLinearMap.toAddMonoidHom)

/-- A Weyl representative reflects the torus. -/
theorem w_tor (i : ι) (t : Multiplicative X →* R) :
    D.w i * D.tor t = D.tor (D.reflect i t) * D.w i := by
  let tu : Multiplicative X →* Rˣ := t.toHomUnits
  have htu : ∀ y, (tu y : R) = t y := fun y => rfl
  set α : Multiplicative X := ofAdd (D.P.root i) with hα
  set t' : Multiplicative X →* R := (Units.coeHom R).comp tu⁻¹ with ht'
  have hprod : t * t' = 1 := MonoidHom.ext fun y => by
    simp [ht', ← htu, MonoidHom.inv_apply]
  have hinv : D.tor t' = (D.tor t)⁻¹ := by
    refine eq_inv_of_mul_eq_one_right ?_
    rw [tor, tor, ← torusPoint_mul, hprod, torusPoint_one]
  have hopp : t' (ofAdd (D.P.root (D.opp i))) = t α := by
    simp [ht', opp, hα, MonoidHom.inv_apply, ← htu, ofAdd_neg]
  have h : D.tor t' * D.w i * (D.tor t')⁻¹ = D.cotor i (tu α)⁻¹ * D.w i := by
    rw [← x_mul_x_mul_x, w, ← MulAut.conj_apply, map_mul, map_mul]
    simp only [MulAut.conj_apply, tor_x, hopp, inv_inv, mul_one, mul_neg, htu]
    simp [ht', hα, MonoidHom.inv_apply]
  have hrefl : D.tor (D.reflect i t) = D.tor t * D.cotor i (tu α)⁻¹ := by
    rw [cotor, tor, tor, tor, ← torusPoint_mul]
    refine congrArg _ (MonoidHom.ext fun y => ?_)
    simp only [reflect, MonoidHom.comp_apply, cocharacterPoint, MonoidHom.mul_apply]
    obtain ⟨y, rfl⟩ : ∃ z, ofAdd z = y := ⟨y.toAdd, rfl⟩
    simp only [← htu, hα, Units.coeHom_apply]
    rw [← Units.val_mul]
    refine congrArg Units.val ?_
    simp [RootPairing.reflection_apply, sub_eq_add_neg, ofAdd_add, ofAdd_neg]
  rw [hinv, inv_inv, mul_assoc, inv_mul_eq_iff_eq_mul, ← mul_assoc] at h
  rw [hrefl, h]

/-- A Weyl representative inverts its own coroot. -/
theorem w_cotor (i : ι) (a : Rˣ) : D.w i * D.cotor i a = D.cotor i a⁻¹ * D.w i := by
  rw [cotor, w_tor]
  congr 2
  ext y
  simp [reflect, cocharacterPoint, RootPairing.reflection_apply,
    show ∀ m : ℤ, m - m * 2 = -m from fun m => by ring]

/-- The coroot acts on its root by the square. -/
theorem cotor_x (i : ι) (a : Rˣ) (r : R) :
    D.cotor i a * D.x i r * (D.cotor i a)⁻¹ = D.x i ((a : R) ^ 2 * r) := by
  rw [cotor, tor_x]
  simp [cocharacterPoint, sq]

/-- A coroot is multiplicative. -/
theorem cotor_mul (i : ι) (a b : Rˣ) : D.cotor i (a * b) = D.cotor i a * D.cotor i b := by
  rw [cotor, cotor, cotor, tor, tor, tor, ← torusPoint_mul]
  congr 1
  ext y
  simp [cocharacterPoint, mul_zpow]

/-- A root point of a negative root through the Weyl representative. -/
theorem x_neg_eq (i : ι) (b : Rˣ) :
    D.x (D.opp i) (b : R) =
      D.x i (↑b⁻¹ : R) * D.cotor i (-b⁻¹) * D.w i * D.x i (↑b⁻¹ : R) := by
  have h := D.x_mul_x_mul_x i (-b⁻¹)
  simp only [Units.val_neg, inv_neg, inv_inv, neg_neg] at h
  rw [mul_assoc (D.x i _) (D.cotor i _), ← h]
  simp only [← mul_assoc, ← x_add, add_neg_cancel, x_zero, one_mul]
  simp only [mul_assoc, ← x_add, neg_add_cancel, x_zero, mul_one]

/-- Exchanging opposite root points over a field. -/
theorem x_swap {F : Type*} [Field F] [Algebra k F] (i : ι) (p q : F) (h : 1 + p * q ≠ 0) :
    D.x i p * D.x (D.opp i) q = D.x (D.opp i) (q / (1 + p * q)) *
      D.cotor i (Units.mk0 (1 + p * q) h) * D.x i (p / (1 + p * q)) := by
  rcases eq_or_ne q 0 with rfl | hq
  · have h1 : Units.mk0 (1 + p * 0) h = 1 := Units.ext (by simp)
    have h2 : D.cotor i (1 : Fˣ) = 1 := by
      rw [cotor, tor]
      convert torusPoint_one D.torus (R := F)
      ext y; simp [cocharacterPoint]
    simp [x_zero, h2]
  set e := Units.mk0 (1 + p * q) h with he
  set q' : F := q / (1 + p * q) with hq'
  have hq'0 : q' ≠ 0 := div_ne_zero hq h
  have h1 := D.x_neg_eq i (Units.mk0 q hq)
  have h2 := D.x_neg_eq i (Units.mk0 q' hq'0)
  simp only [Units.val_mk0, Units.val_inv_eq_inv_val] at h1 h2
  have hsplit : D.cotor i (-(Units.mk0 q hq)⁻¹) * D.w i =
      D.cotor i (-(Units.mk0 q' hq'0)⁻¹) * D.w i * D.cotor i e := by
    rw [mul_assoc, w_cotor, ← mul_assoc, ← cotor_mul]
    congr 2
    refine Units.ext ?_
    simp [he, hq']
    field_simp
    rw [mul_comm q p, div_self h]
  have hconj : D.cotor i e * D.x i q⁻¹ =
      D.x i ((1 + p * q) ^ 2 * q⁻¹) * D.cotor i e :=
    mul_inv_eq_iff_eq_mul.1 (D.cotor_x i e q⁻¹)
  have hconj' : D.cotor i e * D.x i (p / (1 + p * q)) =
      D.x i ((1 + p * q) ^ 2 * (p / (1 + p * q))) * D.cotor i e :=
    mul_inv_eq_iff_eq_mul.1 (D.cotor_x i e _)
  rw [h2, h1]
  simp only [mul_assoc]
  rw [← mul_assoc (D.x i p), ← x_add, ← mul_assoc (D.cotor i _) (D.w i), hsplit]
  simp only [mul_assoc]
  rw [hconj, hconj']
  simp only [← mul_assoc]
  have e1 : p + q⁻¹ = q'⁻¹ := by rw [hq']; field_simp; ring
  have e2 : (1 + p * q) ^ 2 * q⁻¹ = q'⁻¹ + (1 + p * q) ^ 2 * (p / (1 + p * q)) := by
    rw [hq']; field_simp
  rw [e1, e2, x_add]
  simp only [← mul_assoc]

variable [Finite ι] [D.P.IsReduced]

omit [Finite ι] [D.P.IsReduced] in
/-- A coordinate supported at one root gives that root point. -/
theorem cellPt_single [DecidableEq ι] (l : ι) (r : R) :
    D.cellPt 1 (Pi.single l r) = D.x l r := by
  have key : ∀ L : List ι, L.Nodup →
      (L.map fun i => rootPoint (D.root i) (Pi.single (M := fun _ : ι => R) l r i)).prod =
        if l ∈ L then D.x l r else 1 := by
    intro L hL
    induction L with
    | nil => simp
    | cons a L ih =>
      rw [List.nodup_cons] at hL
      rw [List.map_cons, List.prod_cons, ih hL.2]
      rcases eq_or_ne a l with rfl | ha
      · simp [hL.1, x]
      · simp [Ne.symm ha]
        rw [(D.isRootHom a).rootPoint_zero]
        simp
  rw [cellPt, cellPoint, key _ D.lneg_nodup, key _ D.lpos_nodup, torusPoint_one, mul_one]
  by_cases h : l ∈ D.lpos
  · simp [h, (D.mem_lneg_iff l).not.2 (not_not.2 h)]
  · simp [h, (D.mem_lneg_iff l).2 h]

omit [Finite ι] in
/-- A root is not a multiple of another one other than itself. -/
theorem eq_of_root_eq_nsmul {i l : ι} {n : ℕ} (h : D.P.root l = n • D.P.root i) :
    n = 1 ∧ l = i := by
  have : Module.IsReflexive ℤ X := .of_isPerfPair D.P.toLinearMap
  have : IsAddTorsionFree X := .of_isTorsionFree ℤ X
  match n, h with
  | 0, h => exact absurd (by simpa using h) (D.P.ne_zero l)
  | 1, h => exact ⟨rfl, D.P.root.injective (by simpa using h)⟩
  | (m + 2), h => exact absurd ⟨l, h⟩ (D.P.nsmul_notMem_range_root (n := m + 2) (i := i))

variable [Infinite k] (hsep : ∀ y : X, y ≠ 0 → ∃ φ : X →+ ℤ, φ y ≠ 0)

omit [Finite ι] in
include hsep in
/-- A Weyl representative carries a root subgroup to that of the reflected root. -/
theorem exists_w_x (i j : ι) :
    ∃ c : k, c ≠ 0 ∧ ∀ (R : Type u) [CommRing R] [Algebra k R] (r : R),
      D.w i * D.x j r * (D.w i)⁻¹ = D.x (D.P.reflectionPerm i j) (algebraMap k R c * r) := by
  classical
  have : Module.IsReflexive ℤ X := .of_isPerfPair D.P.toLinearMap
  have : IsAddTorsionFree X := .of_isTorsionFree ℤ X
  set l := D.P.reflectionPerm i j with hl
  set V : MvPolynomial Unit k := MvPolynomial.X () with hV
  set z : Points k H (MvPolynomial Unit k) := D.w i * D.x j V * (D.w i)⁻¹ with hz
  have hz0 : pointsMap k H (MvPolynomial.aeval (0 : Unit → k)) z = 1 := by
    simp [hz, map_w, map_x, x_zero, hV]
  obtain ⟨t, a, hta, ha, ht⟩ := D.exists_coords (fun _ : Unit => D.P.root l) hsep z hz0 (by
    intro s
    set s' := (Algebra.ofId k (MvPolynomial Unit k) : k →* MvPolynomial Unit k).comp s
    rw [hz, map_mul, map_mul, map_inv, map_w, map_x]
    set s'' := D.reflect i s' with hs''
    have hw : D.tor s' * D.w i = D.w i * D.tor s'' := by
      rw [w_tor]
      congr 2
      ext y
      simp [hs'', reflect]
    calc D.tor s' * (D.w i * D.x j V * (D.w i)⁻¹) * (D.tor s')⁻¹
        = D.tor s' * D.w i * D.x j V * (D.tor s' * D.w i)⁻¹ := by group
      _ = D.w i * (D.tor s'' * D.x j V * (D.tor s'')⁻¹) * (D.w i)⁻¹ := by rw [hw]; group
      _ = _ := by
        rw [tor_x]
        congr 3
        simp [hs'', s', reflect, rescalePoly, hV, hl, Algebra.ofId_apply,
          MvPolynomial.algebraMap_eq])
  set ψ : MvPolynomial Unit k →ₐ[k] MvPowerSeries Unit k :=
    MvPolynomial.coeToMvPowerSeries.algHom k with hψ
  let ε : MvPowerSeries Unit k →ₐ[k] k :=
    { MvPowerSeries.constantCoeff (σ := Unit) (R := k) with
      commutes' := fun r => by simp [MvPowerSeries.algebraMap_apply] }
  have hconst : ∀ y, t y = MvPowerSeries.C (MvPowerSeries.constantCoeff (t y)) := by
    intro y
    ext d
    rw [MvPowerSeries.coeff_C]
    split_ifs with hd
    · rw [hd, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    · by_contra hne
      have h1 := ht y d hne
      rw [Finsupp.sum_fintype _ _ (by simp)] at h1
      simp only [Finset.univ_unique, Finset.sum_singleton] at h1
      exact hd (Finsupp.unique_ext ((smul_eq_zero_iff_left (D.P.ne_zero l)).1 h1))
  have hε : ε.comp ψ = MvPolynomial.aeval (0 : Unit → k) := MvPolynomial.algHom_ext fun u => by
    simp [ε, hψ, MvPolynomial.coeToMvPowerSeries.algHom_apply]
  have h1 := congrArg (pointsMap k H ε) hta
  rw [pointsMap_pointsMap, hε, hz0, map_cellPt] at h1
  have ht1 : t = 1 := by
    refine MonoidHom.ext fun y => ?_
    obtain ⟨y, rfl⟩ : ∃ z, ofAdd z = y := ⟨y.toAdd, rfl⟩
    rw [hconst]
    have h2 := (D.cellPoint_inj (h1.symm.trans (D.cellPt_one_zero (R := k)).symm)).1
    have h3 : MvPowerSeries.constantCoeff (t (ofAdd y)) = 1 := DFunLike.congr_fun h2 (ofAdd y)
    rw [h3, map_one]; rfl
  set c : k := MvPowerSeries.coeff (Finsupp.single () 1) (a l) with hc
  have hmono : a = Pi.single l (ψ (MvPolynomial.C c * V)) := by
    funext m
    ext d
    have hd : d = Finsupp.single () (d ()) := Finsupp.unique_single d
    by_cases hne : MvPowerSeries.coeff d (a m) = 0
    · rw [hne]
      rcases eq_or_ne m l with rfl | hm
      · rw [Pi.single_eq_same, hψ, MvPolynomial.coeToMvPowerSeries.algHom_apply, hV]
        simp only [Algebra.algebraMap_self, MvPowerSeries.map_id, RingHom.id_apply,
          MvPolynomial.coeff_coe, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
        split_ifs with h <;> simp [hc, h, hne]
      · simp [Pi.single_eq_of_ne hm]
    · have h2 := ha m d hne
      rw [Finsupp.sum_fintype _ _ (by simp)] at h2
      simp only [Finset.univ_unique, Finset.sum_singleton] at h2
      obtain ⟨hn, rfl⟩ := D.eq_of_root_eq_nsmul h2
      have hd' : d = Finsupp.single () 1 := hd.trans (congrArg _ hn)
      rw [Pi.single_eq_same, hψ, MvPolynomial.coeToMvPowerSeries.algHom_apply, hV, hd', hc]
      simp
  rw [ht1, hmono, cellPt_single, ← map_x] at hta
  have hinjψ : Function.Injective ψ := fun p q h => by
    simpa [hψ, MvPolynomial.coeToMvPowerSeries.algHom_apply] using h
  have hzc : z = D.x l (MvPolynomial.C c * V) := pointsMap_injective hinjψ hta
  have hgen : ∀ (R : Type u) [CommRing R] [Algebra k R] (r : R),
      D.w i * D.x j r * (D.w i)⁻¹ = D.x l (algebraMap k R c * r) := by
    intro R _ _ r
    have := congrArg (pointsMap k H (MvPolynomial.aeval fun _ : Unit => r)) hzc
    simpa [hz, hV, map_w, map_x] using this
  refine ⟨c, fun hc0 => ?_, hgen⟩
  rw [hc0, map_zero, zero_mul, x_zero, hz, mul_inv_eq_one] at hzc
  have h2 := mul_eq_left.1 hzc
  rw [← D.x_zero j] at h2
  exact MvPolynomial.X_ne_zero () (D.x_injective j h2)

omit [Finite ι] in
include hsep in
/-- The commutator relations: for roots that are not opposite, the commutator of root points is a
product of root points of positive combinations with monomial parameters. -/
theorem exists_commutator {i j : ι} (hij : j ≠ D.opp i) {R : Type u} [CommRing R] [Algebra k R]
    (p q : R) :
    D.x i p * D.x j q * (D.x i p)⁻¹ * (D.x j q)⁻¹ ∈ Subgroup.closure
      {g | ∃ (l : ι) (a b : ℕ) (c : k), 1 ≤ a ∧ 1 ≤ b ∧
        D.P.root l = a • D.P.root i + b • D.P.root j ∧
        g = D.x l (algebraMap k R c * (p ^ a * q ^ b))} := by
  classical
  rcases eq_or_ne i j with rfl | hne
  · rw [← x_add, add_comm, x_add, mul_inv_cancel_right, mul_inv_cancel]
    exact one_mem _
  have : Module.IsReflexive ℤ X := .of_isPerfPair D.P.toLinearMap
  have : IsAddTorsionFree X := .of_isTorsionFree ℤ X
  have hli : LinearIndependent ℤ ![D.P.root i, D.P.root j] :=
    RootPairing.IsReduced.linearIndependent D.P hne fun h => hij (D.P.root.injective (by
      rw [opp, RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, h, neg_neg]))
  have huniq : ∀ a b : ℤ, a • D.P.root i + b • D.P.root j = 0 → a = 0 ∧ b = 0 :=
    LinearIndependent.pair_iff.1 hli
  set P₀ : MvPolynomial (Fin 2) k := MvPolynomial.X 0 with hP
  set Q₀ : MvPolynomial (Fin 2) k := MvPolynomial.X 1 with hQ
  set z : Points k H (MvPolynomial (Fin 2) k) :=
    D.x i P₀ * D.x j Q₀ * (D.x i P₀)⁻¹ * (D.x j Q₀)⁻¹ with hz
  set γ : Fin 2 → X := ![D.P.root i, D.P.root j] with hγ
  have hz0 : pointsMap k H (MvPolynomial.aeval (0 : Fin 2 → k)) z = 1 := by
    simp [hz, map_x, x_zero, hP, hQ]
  obtain ⟨t, a, hta, ha, ht⟩ := D.exists_coords γ hsep z hz0 (by
    intro s
    rw [hz, ← MulAut.conj_apply]
    simp only [map_mul, map_inv, MulAut.conj_apply, tor_x, map_x]
    simp [rescalePoly, hP, hQ, hγ, Algebra.ofId_apply, MvPolynomial.algebraMap_eq])
  set ψ : MvPolynomial (Fin 2) k →ₐ[k] MvPowerSeries (Fin 2) k :=
    MvPolynomial.coeToMvPowerSeries.algHom k with hψ
  have hsum : ∀ d : Fin 2 →₀ ℕ, (d.sum fun m n => n • γ m) =
      d 0 • D.P.root i + d 1 • D.P.root j := fun d => by
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
    simp [hγ]
  -- killing a variable kills the family
  have hkill : ∀ (e : Fin 2) (m : ι) (d : Fin 2 →₀ ℕ), d e = 0 →
      MvPowerSeries.coeff d (a m) = 0 := by
    intro e m d hd
    set v : Fin 2 → k := fun e' => if e' = e then 0 else 1 with hv
    let ρ : MvPowerSeries (Fin 2) k →ₐ[k] MvPowerSeries (Fin 2) k :=
      { MvPowerSeries.rescale v with
        commutes' := fun r => by
          ext d
          simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
            MonoidHom.coe_coe, MvPowerSeries.coeff_rescale, MvPowerSeries.algebraMap_apply,
            Algebra.algebraMap_self, RingHom.id_apply, MvPowerSeries.coeff_C]
          split_ifs with h <;> simp [h] }
    have hρ : ρ.comp ψ = ψ.comp (MvPolynomial.aeval fun e' =>
        MvPolynomial.C (v e') * MvPolynomial.X e') := by
      refine MvPolynomial.algHom_ext fun e' => ?_
      ext d
      simp [ρ, hψ, MvPolynomial.coeToMvPowerSeries.algHom_apply, MvPowerSeries.coeff_rescale,
        MvPowerSeries.coeff_X, MvPowerSeries.coeff_C_mul]
      split_ifs with h <;> simp [h]
      fin_cases e' <;> simp
    have h1 := congrArg (pointsMap k H ρ) hta
    rw [pointsMap_pointsMap, hρ, ← pointsMap_pointsMap, map_cellPt] at h1
    have h2 : pointsMap k H (MvPolynomial.aeval fun e' =>
        MvPolynomial.C (v e') * MvPolynomial.X e') z = 1 := by
      fin_cases e <;> simp [hz, hv, hP, hQ, map_x, x_zero]
    rw [h2, map_one, ← D.cellPt_one_zero] at h1
    have h3 := congrArg (MvPowerSeries.coeff d) (congr_fun (D.cellPoint_inj h1).2 m)
    simp only [Pi.zero_apply, map_zero, ρ, AlgHom.coe_mk, MvPowerSeries.coeff_rescale] at h3
    have h4 : (d.prod fun s n => v s ^ n) = 1 := Finset.prod_eq_one fun s hs => by
      have : s ≠ e := fun h => (Finsupp.mem_support_iff.1 hs) (h ▸ hd)
      simp [hv, this]
    rw [h4, one_mul] at h3
    exact h3.symm
  let ε : MvPowerSeries (Fin 2) k →ₐ[k] k :=
    { MvPowerSeries.constantCoeff (σ := Fin 2) (R := k) with
      commutes' := fun r => by simp [MvPowerSeries.algebraMap_apply] }
  have hε : ε.comp ψ = MvPolynomial.aeval (0 : Fin 2 → k) := MvPolynomial.algHom_ext fun u => by
    simp [ε, hψ, MvPolynomial.coeToMvPowerSeries.algHom_apply]
  have h1 := congrArg (pointsMap k H ε) hta
  rw [pointsMap_pointsMap, hε, hz0, map_cellPt] at h1
  have ht1 : t = 1 := by
    refine MonoidHom.ext fun y => ?_
    obtain ⟨y, rfl⟩ : ∃ z, ofAdd z = y := ⟨y.toAdd, rfl⟩
    have h2 := DFunLike.congr_fun
      (D.cellPoint_inj (h1.symm.trans (D.cellPt_one_zero (R := k)).symm)).1 (ofAdd y)
    change MvPowerSeries.constantCoeff (t (ofAdd y)) = 1 at h2
    ext d
    rcases eq_or_ne d 0 with rfl | hd
    · rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, h2]; simp
    · rw [MonoidHom.one_apply, MvPowerSeries.coeff_one, if_neg hd]
      by_contra hne
      have := ht _ d hne
      rw [hsum] at this
      obtain ⟨h0, h1⟩ := huniq (d 0) (d 1) (by simpa using this)
      exact hd (Finsupp.ext fun e => by fin_cases e <;> simp <;> omega)
  -- the exponent of each coordinate
  let dd : ι → Fin 2 →₀ ℕ := fun m =>
    if h : ∃ d, MvPowerSeries.coeff d (a m) ≠ 0 then h.choose else 0
  let cc : ι → k := fun m => MvPowerSeries.coeff (dd m) (a m)
  let mon : ι → MvPolynomial (Fin 2) k := fun m => MvPolynomial.monomial (dd m) (cc m)
  have hmon : a = fun m => ψ (mon m) := by
    funext m
    ext d
    simp only [hψ, MvPolynomial.coeToMvPowerSeries.algHom_apply, mon, Algebra.algebraMap_self,
      MvPowerSeries.map_id, RingHom.id_apply, MvPolynomial.coeff_coe, MvPolynomial.coeff_monomial]
    split_ifs with h
    · simp [cc, h]
    · by_contra hne
      have hex : ∃ d, MvPowerSeries.coeff d (a m) ≠ 0 := ⟨d, hne⟩
      have hdd : MvPowerSeries.coeff (dd m) (a m) ≠ 0 := by
        simp only [dd, dif_pos hex]; exact hex.choose_spec
      have e1 := ha m d hne
      have e2 := ha m _ hdd
      rw [hsum] at e1 e2
      obtain ⟨h0, h1⟩ := huniq ((d 0 : ℤ) - dd m 0) ((d 1 : ℤ) - dd m 1) (by
        simp only [sub_smul, natCast_zsmul]
        rw [show d 0 • D.P.root i - dd m 0 • D.P.root i +
          (d 1 • D.P.root j - dd m 1 • D.P.root j) = (d 0 • D.P.root i + d 1 • D.P.root j) -
            (dd m 0 • D.P.root i + dd m 1 • D.P.root j) by abel, ← e1, ← e2, sub_self])
      exact h (Finsupp.ext fun e => by fin_cases e <;> simp <;> omega)
  rw [ht1, hmon] at hta
  have hmap := D.map_cellPt ψ 1 mon
  rw [show (ψ : MvPolynomial (Fin 2) k →* MvPowerSeries (Fin 2) k).comp 1 = 1 from
    MonoidHom.ext fun _ => map_one ψ] at hmap
  have hinjψ : Function.Injective ψ := fun p q h => by
    simpa [hψ, MvPolynomial.coeToMvPowerSeries.algHom_apply] using h
  have hzc : z = D.cellPt 1 mon := pointsMap_injective hinjψ (hta.trans hmap.symm)
  have hR := congrArg (pointsMap k H (MvPolynomial.aeval ![p, q])) hzc
  rw [map_cellPt] at hR
  simp only [hz, hP, hQ, map_mul, map_inv, map_x, MvPolynomial.aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hR
  rw [hR]
  have hone : ((MvPolynomial.aeval ![p, q] : MvPolynomial (Fin 2) k →ₐ[k] R) :
      MvPolynomial (Fin 2) k →* R).comp (1 : Multiplicative X →* _) = 1 :=
    MonoidHom.ext fun _ => by simp
  rw [hone, cellPt, cellPoint, torusPoint_one, mul_one]
  refine mul_mem ?_ ?_ <;>
  · refine list_prod_mem fun g hg => ?_
    obtain ⟨m, -, rfl⟩ := List.mem_map.1 hg
    rcases eq_or_ne (cc m) 0 with h0 | h0
    · simp only [mon, h0, map_zero]
      rw [(D.isRootHom m).rootPoint_zero]
      exact one_mem _
    refine Subgroup.subset_closure ⟨m, dd m 0, dd m 1, cc m, ?_, ?_, ?_, ?_⟩
    · exact Nat.one_le_iff_ne_zero.2 fun h => h0 (hkill 0 m _ h)
    · exact Nat.one_le_iff_ne_zero.2 fun h => h0 (hkill 1 m _ h)
    · rw [← hsum]; exact ha m _ h0
    · show rootPoint _ _ = rootPoint _ _
      congr 1
      rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
      simp

end HopfAlgebra.CellDatum
