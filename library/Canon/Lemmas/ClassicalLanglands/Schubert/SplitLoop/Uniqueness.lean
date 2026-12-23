/-
Uniqueness in the Iwasawa decomposition of a split loop group.
-/
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.Iwasawa

/-!
# Uniqueness in the Iwasawa decomposition

A cocharacter positive on the positive roots contracts `N` to the unit.  Contracting `u t`, for
`u` in `N` and `t` in the torus, shows that `t` is an arc when `u t` is, so the translation in
the Iwasawa decomposition is unique.

## Main results

* `HopfAlgebra.CellDatum.exists_contraction`: the contraction of an element of `N`.
* `HopfAlgebra.CellDatum.tor_mem_of_mul_mem_range`: the torus part of an arc in `N T` is integral.
* `HopfAlgebra.CellDatum.eq_of_tpow_mul_mem_range`: uniqueness of the translation.
-/

noncomputable section

open Multiplicative (ofAdd)
open AlgebraicGeometry (LoopGroup ArcGroup)
open LaurentSeries

universe u

namespace RootPairing.Base

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N} (b : P.Base)
  [Finite ι] [P.IsReduced]

/-- Some coweight is positive on all positive roots. -/
theorem exists_forall_root'_pos : ∃ r : N, ∀ i, b.IsPos i → 0 < P.root' i r := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨∑ᶠ m ∈ {m | b.IsPos m}, P.coroot m, fun i hi => ?_⟩
  set r : N := ∑ᶠ m ∈ {m | b.IsPos m}, P.coroot m with hr
  have hdom : b.IsDominantCoweight r := fun j hj => by
    rw [hr, b.root'_finsum_coroot_isPos hj]; norm_num
  refine lt_of_le_of_ne (b.root'_nonneg_of_isPos hdom hi) fun he => P.ne_zero i ?_
  exact b.eq_zero_of_pairing_eq_zero (b.root_mem_rootCone hi)
    (fun j hj => by rw [hr, b.root'_finsum_coroot_isPos hj]; norm_num) he.symm

end RootPairing.Base

namespace HopfAlgebra.CellDatum

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y) (b : D.P.Base)

/-- A cocharacter positive on the positive roots contracts an element of `N` to the unit along
`k((t))[s]`. -/
theorem exists_contraction {n : X →ₗ[ℤ] ℤ} (hn : ∀ i, b.IsPos i → 0 < n (D.P.root i))
    {g : LoopGroup k H k} (hg : g ∈ D.loopUnipotent b) :
    ∃ z : Points k H (Polynomial (LaurentSeries k)),
      pointsMap k H ((Polynomial.aeval (0 : LaurentSeries k)).restrictScalars k) z = 1 ∧
      pointsMap k H (Polynomial.toLaurentAlg.restrictScalars k) z =
        D.tor (cocharacterPoint n (universalUnit (LaurentSeries k))) *
          pointsMap k H (IsScalarTower.toAlgHom k (LaurentSeries k)
            (LaurentPolynomial (LaurentSeries k))) g *
          (D.tor (cocharacterPoint n (universalUnit (LaurentSeries k))))⁻¹ := by
  induction hg using Subgroup.closure_induction with
  | mem g h =>
    obtain ⟨i, hi, r, rfl⟩ := h
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (hn i hi).le
    have hm0 : m ≠ 0 := by
      rintro rfl
      exact (hn i hi).ne' hm
    refine ⟨D.x i (Polynomial.C r * Polynomial.X ^ m), ?_, ?_⟩
    · rw [map_x]
      simp [hm0, x_zero]
    · rw [map_x, map_x, tor_x]
      congr 1
      have he : cocharacterPoint n (universalUnit (LaurentSeries k)) (ofAdd (D.P.root i)) =
          LaurentPolynomial.T (m : ℤ) := by
        simp only [cocharacterPoint, MonoidHom.comp_apply, Units.coeHom_apply, zpowersHom_apply,
          AddMonoidHom.toMultiplicative_apply_apply, toAdd_ofAdd, LinearMap.toAddMonoidHom_coe,
          hm, zpow_natCast, Units.val_pow_eq_pow_val]
        change LaurentPolynomial.T 1 ^ m = _
        rw [LaurentPolynomial.T_pow, mul_one]
      rw [he, AlgHom.coe_restrictScalars', Polynomial.toLaurentAlg_apply,
        Polynomial.toLaurent_C_mul_X_pow, IsScalarTower.toAlgHom_apply,
        LaurentPolynomial.algebraMap_apply, mul_comm]
      rfl
  | one => exact ⟨1, map_one _, by simp⟩
  | mul g g' _ _ hg hg' =>
    obtain ⟨z, hz, hz'⟩ := hg
    obtain ⟨w, hw, hw'⟩ := hg'
    exact ⟨z * w, by rw [map_mul, hz, hw, one_mul], by rw [map_mul, hz', hw', map_mul]; group⟩
  | inv g _ hg =>
    obtain ⟨z, hz, hz'⟩ := hg
    exact ⟨z⁻¹, by rw [map_inv, hz, inv_one], by rw [map_inv, hz', map_inv]; group⟩

variable [Finite ι] [D.P.IsReduced]

/-- If an element of `N` times a torus loop is an arc, then the torus loop is integral. -/
theorem tor_mem_of_mul_mem_range (hsurj : Function.Surjective D.torus)
    {u : LoopGroup k H k} (hu : u ∈ D.loopUnipotent b)
    {t : Multiplicative X →* LaurentSeries k}
    (h : u * D.tor t ∈ (ArcGroup.toLoopGroup k H k).range) :
    ∀ x, t x ∈ degreeGE (k := k) 0 := by
  obtain ⟨r, hr⟩ := b.exists_forall_root'_pos
  set n : X →ₗ[ℤ] ℤ := D.P.toLinearMap.flip r
  obtain ⟨z, hz0, hz⟩ := D.exists_contraction b (n := n) hr hu
  obtain ⟨g, hg⟩ := h
  set F := LaurentSeries k
  set cL := IsScalarTower.toAlgHom k F (LaurentPolynomial F) with hcL
  set toL : Polynomial F →ₐ[k] LaurentPolynomial F := Polynomial.toLaurentAlg.restrictScalars k
    with htoL
  set ev : Polynomial F →ₐ[k] F := (Polynomial.aeval (0 : F)).restrictScalars k with hev
  set cP := IsScalarTower.toAlgHom k F (Polynomial F) with hcP
  set ψ : LaurentPolynomial (PowerSeries k) →ₐ[k] LaurentPolynomial F :=
    AddMonoidAlgebra.mapAlgHom ℤ (ofPowerSeriesAlgHom k k) with hψ
  set lamO := cocharacterPoint n (universalUnit (PowerSeries k)) with hlamO
  set gO : Points k H (LaurentPolynomial (PowerSeries k)) := D.tor lamO *
    pointsMap k H (IsScalarTower.toAlgHom k (PowerSeries k)
      (LaurentPolynomial (PowerSeries k))) g * (D.tor lamO)⁻¹
  set z' : Points k H (Polynomial F) := z * pointsMap k H cP (D.tor t) with hz'
  have hlam : (ψ : LaurentPolynomial (PowerSeries k) →* _).comp lamO =
      cocharacterPoint n (universalUnit F) := by
    have hU : Units.map (ψ : LaurentPolynomial (PowerSeries k) →* LaurentPolynomial F)
        (universalUnit (PowerSeries k)) = universalUnit F := by
      ext1
      simp [universalUnit, hψ, LaurentPolynomial.T, -LaurentPolynomial.single_eq_C_mul_T]
    refine MonoidHom.ext fun x => ?_
    simp only [hlamO, cocharacterPoint, MonoidHom.comp_apply, Units.coeHom_apply,
      zpowersHom_apply]
    rw [← hU, ← map_zpow, Units.coe_map]
  have hcomp : ψ.comp (IsScalarTower.toAlgHom k (PowerSeries k)
      (LaurentPolynomial (PowerSeries k))) = cL.comp (ofPowerSeriesAlgHom k k) := by
    refine AlgHom.ext fun f => ?_
    simp [hψ, hcL,
      -LaurentPolynomial.single_eq_C_mul_T]
  have htoLc : toL.comp cP = cL := by
    refine AlgHom.ext fun f => ?_
    simp [htoL, hcP, hcL, LaurentPolynomial.algebraMap_apply]
  have key : pointsMap k H toL z' = pointsMap k H ψ gO := by
    rw [hz', map_mul, hz, pointsMap_pointsMap, htoLc, map_mul, map_mul, map_inv, map_tor, map_tor, hlam,
      pointsMap_pointsMap, hcomp, ← pointsMap_pointsMap, show pointsMap k H
        (ofPowerSeriesAlgHom k k) g = u * D.tor t from hg, map_mul, map_tor]
    simp only [mul_assoc]
    exact congrArg (_ * ·) (congrArg (_ * ·)
      (Commute.inv_left (D.tor_comm (cocharacterPoint n (universalUnit F)) _)).eq)
  have hev : ev.comp cP = AlgHom.id k F := AlgHom.ext fun f => by simp [hev, hcP]
  have h0 : pointsMap k H ev z' = D.tor t := by
    rw [hz', map_mul, hz0, one_mul, pointsMap_pointsMap, hev, map_tor]
    exact congrArg _ (MonoidHom.ext fun _ => rfl)
  intro x
  obtain ⟨a, ha⟩ := hsurj (AddMonoidAlgebra.single x.toAdd 1)
  have e1 := congrArg (fun p => p.toAlgHom a) h0
  have e2 := congrArg (fun p => p.toAlgHom a) key
  simp only [Points.toAlgHom_pointsMap, AlgHom.comp_apply] at e1 e2
  have e3 : (D.tor t).toAlgHom a = t x := by
    change AddMonoidAlgebra.lift k F X t (D.torus a) = t x
    rw [ha]
    exact AddMonoidAlgebra.lift_of t x
  rw [e3] at e1
  have e4 := congrArg (fun p : LaurentPolynomial F => p.coeff 0) e2
  simp only [htoL, hψ, AlgHom.coe_restrictScalars', Polynomial.toLaurentAlg_apply,
    LaurentPolynomial.coeff_toLaurent, AddMonoidAlgebra.coeff_mapAlgHom] at e4
  rw [show (0 : ℤ) = Nat.castEmbedding 0 from rfl, Finsupp.mapDomain_apply
    Nat.castEmbedding.injective] at e4
  rw [← e1]
  refine mem_degreeGE_zero_iff.2 ⟨(gO.toAlgHom a).coeff ((0 : ℕ) : ℤ), e4.symm.trans ?_⟩
  simp only [Polynomial.toFinsupp_apply, Polynomial.coeff_zero_eq_eval_zero]
  rfl

/-- The translation in the Iwasawa decomposition is unique. -/
theorem eq_of_tpow_mul_mem_range (hsurj : Function.Surjective D.torus)
    {u : LoopGroup k H k} (hu : u ∈ D.loopUnipotent b) {y z : Y}
    (h : (D.tpow (ofAdd y))⁻¹ * u * D.tpow (ofAdd z) ∈ (ArcGroup.toLoopGroup k H k).range) :
    y = z := by
  have hu' := D.tpow_loopUnipotent b (ofAdd y)⁻¹ hu
  rw [map_inv, inv_inv] at hu'
  have he : (D.tpow (ofAdd y))⁻¹ * u * D.tpow (ofAdd z) = (D.tpow (ofAdd y))⁻¹ * u *
      D.tpow (ofAdd y) * D.tpow (ofAdd (z - y)) := by
    rw [mul_assoc _ (D.tpow (ofAdd y)), ← map_mul, ← ofAdd_add, add_sub_cancel]
  rw [he] at h
  have hint := D.tor_mem_of_mul_mem_range b hsurj hu' h
  have hzero : D.P.toLinearMap.flip (z - y) = 0 := by
    refine LinearMap.ext fun x => ?_
    have hge : ∀ x, 0 ≤ D.P.toLinearMap.flip (z - y) x := fun x => by
      have h1 := hint (ofAdd x)
      simp only [cocharacterPoint, MonoidHom.comp_apply, Units.coeHom_apply, zpowersHom_apply,
        AddMonoidHom.toMultiplicative_apply_apply, toAdd_ofAdd] at h1
      by_contra hlt
      have := h1 _ (not_le.1 hlt)
      erw [coe_unitT_zpow, HahnSeries.coeff_single_same] at this
      exact one_ne_zero this
    have h1 := hge x
    have h2 := hge (-x)
    rw [map_neg] at h2
    rw [LinearMap.zero_apply]
    omega
  exact (sub_eq_zero.1 ((LinearMap.IsPerfPair.bijective_right D.P.toLinearMap).1
    (hzero.trans (map_zero _).symm))).symm

end HopfAlgebra.CellDatum
