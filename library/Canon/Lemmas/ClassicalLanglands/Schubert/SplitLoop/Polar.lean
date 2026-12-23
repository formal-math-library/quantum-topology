/-
Polar normal forms in the unipotent loops.
-/
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.Uniqueness
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Polar normal forms

In any order of the positive roots, products of root points with purely polar parameters
represent pairwise different classes of `N(k((t)))` modulo arcs.  Contract by a cocharacter
positive on the positive roots: modulo `s^(m+1)` the parameters of weight `m` become central, and
their differences are read off as coordinates on the big cell.

## Main results

* `HopfAlgebra.CellDatum.list_prod_x_add`: central parameters split off.
* `HopfAlgebra.CellDatum.polar_injective`: purely polar parameters are unique.
-/

noncomputable section

open Multiplicative (ofAdd)
open AlgebraicGeometry (LoopGroup ArcGroup)
open LaurentSeries
open scoped Polynomial

universe u

namespace HopfAlgebra.CellDatum

/-- A polynomial with a unit constant term is a unit wherever the variable is nilpotent. -/
theorem isUnit_map_of_coeff_zero {S R : Type*} [CommRing S] [CommRing R] (φ : Polynomial S →+* R)
    (hX : IsNilpotent (φ Polynomial.X)) (P : Polynomial S) (h : IsUnit (P.coeff 0)) :
    IsUnit (φ P) := by
  rw [← Polynomial.X_mul_divX_add P, map_add, map_mul]
  exact (Commute.isNilpotent_mul_right (Commute.all _ _) hX).isUnit_add_right_of_commute
    ((Polynomial.isUnit_C.2 h).map φ) (Commute.all _ _)

section Points

variable {k : Type*} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {A B : Type*} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

/-- A point with coordinates in the image of an injective map of algebras comes from it. -/
theorem exists_pointsMap_eq {φ : A →ₐ[k] B} (hφ : Function.Injective φ) (g : Points k H B)
    (h : ∀ a, g.toAlgHom a ∈ φ.range) : ∃ g', pointsMap k H φ g' = g := by
  refine ⟨Points.ofAlgHom k H ((AlgEquiv.ofInjective φ hφ).symm.toAlgHom.comp
    (g.toAlgHom.codRestrict φ.range h)), Units.ext (WithConv.ofConv_injective
      (AlgHom.ext fun a => ?_))⟩
  exact congrArg Subtype.val ((AlgEquiv.ofInjective φ hφ).apply_symm_apply _)

end Points

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y)

/-- Root points of roots that are not opposite commute when the parameters multiply into a zero
power of `s`. -/
theorem commute_x_of_pow_eq_zero [Infinite k] [D.P.IsReduced] {i j : ι} (hij : j ≠ D.opp i)
    {R : Type u} [CommRing R] [Algebra k R] {s : R} {m : ℕ} (hs : s ^ (m + 1) = 0) (c c' : R)
    {e : ℕ} (he : 0 < e) : Commute (D.x i (c * s ^ m)) (D.x j (c' * s ^ e)) := by
  have hc := D.exists_commutator D.exists_addMonoidHom_ne_zero hij (c * s ^ m) (c' * s ^ e)
  rw [Subgroup.closure_eq_bot_iff.2 ?_, Subgroup.mem_bot] at hc
  · exact commutatorElement_eq_one_iff_commute.1 hc
  · rintro _ ⟨l, p, p', w, hp, hp', -, rfl⟩
    have hz : (c * s ^ m) ^ p * (c' * s ^ e) ^ p' = 0 := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_mul_mul_comm, ← pow_add,
        pow_eq_zero_of_le ?_ hs, mul_zero]
      have h1 := Nat.le_mul_of_pos_right m hp
      have h2 := Nat.mul_pos he hp'
      omega
    rw [Set.mem_singleton_iff, hz, mul_zero, x_zero]

/-- Parameters whose root points commute with all factors split off a product of root points. -/
theorem list_prod_x_add {R : Type u} [CommRing R] [Algebra k R] (p d : ι → R) :
    ∀ L : List ι, (∀ i ∈ L, ∀ j ∈ L, Commute (D.x i (d i)) (D.x j (p j))) →
      (L.map fun i => D.x i (p i + d i)).prod =
        (L.map fun i => D.x i (p i)).prod * (L.map fun i => D.x i (d i)).prod
  | [], _ => by simp
  | i :: L, h => by
    have hc : Commute (D.x i (d i)) (L.map fun j => D.x j (p j)).prod :=
      Commute.list_prod_right _ _ fun z hz => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hz
        exact h i List.mem_cons_self j (List.mem_cons_of_mem _ hj)
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, List.map_cons,
      List.prod_cons, list_prod_x_add p d L fun a ha c hc =>
        h a (List.mem_cons_of_mem _ ha) c (List.mem_cons_of_mem _ hc), D.x_add]
    calc D.x i (p i) * D.x i (d i) * ((L.map fun j => D.x j (p j)).prod *
          (L.map fun j => D.x j (d j)).prod)
        = D.x i (p i) * (D.x i (d i) * (L.map fun j => D.x j (p j)).prod) *
            (L.map fun j => D.x j (d j)).prod := by group
      _ = _ := by rw [hc.eq]; group

/-- Commuting root points over all roots give the point of the cell with these coordinates. -/
theorem list_prod_x_eq_cellPt [DecidableEq ι] {R : Type u} [CommRing R] [Algebra k R]
    {L : List ι} (hL : L.Nodup) {d : ι → R} (hd : ∀ i, i ∉ L → d i = 0)
    (hc : ∀ i j, Commute (D.x i (d i)) (D.x j (d j))) :
    (L.map fun i => D.x i (d i)).prod = D.cellPt 1 d := by
  have hcell : D.cellPt 1 d = ((D.lneg ++ D.lpos).map fun i => D.x i (d i)).prod := by
    rw [cellPt, cellPoint, torusPoint_one, mul_one, List.map_append, List.prod_append]
    rfl
  rw [hcell]
  set L' := (D.lneg ++ D.lpos).filter fun i => i ∉ L
  have hnd : (D.lneg ++ D.lpos).Nodup := List.nodup_append.2
    ⟨D.lneg_nodup, D.lpos_nodup, fun i hi j hj h => (D.mem_lneg_iff i).1 hi (h ▸ hj)⟩
  have hperm : (L ++ L').Perm (D.lneg ++ D.lpos) := by
    refine (List.perm_ext_iff_of_nodup (List.nodup_append.2
      ⟨hL, hnd.filter _, fun i hi j hj h => ?_⟩) hnd).2 fun i => ?_
    · rw [List.mem_filter] at hj
      exact absurd (h ▸ hi) (by simpa using hj.2)
    · have hall : i ∈ D.lneg ++ D.lpos := by
        rw [List.mem_append, D.mem_lneg_iff]
        exact (em' (i ∈ D.lpos))
      simp only [List.mem_append, List.mem_filter, decide_eq_true_eq]
      constructor
      · exact fun _ => List.mem_append.1 hall
      · intro _
        exact (em (i ∈ L)).imp id fun h => ⟨List.mem_append.1 hall, h⟩
  rw [← (hperm.map fun i => D.x i (d i)).prod_eq' ?_, List.map_append, List.prod_append,
    List.prod_eq_one (l := L'.map _) fun z hz => ?_, mul_one]
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hz
    rw [hd i (by simpa using (List.mem_filter.1 hi).2), x_zero]
  · rw [List.pairwise_map]
    exact List.pairwise_of_forall fun _ _ => hc _ _

variable [Infinite k] [Finite ι] [D.P.IsReduced] (b : D.P.Base)

/-- Products of positive root points with purely polar parameters represent different classes
modulo arcs. -/
theorem polar_injective {L : List ι} (hL : L.Nodup) (hpos : ∀ i ∈ L, b.IsPos i)
    {a a' : ι → LaurentSeries k} (ha : ∀ i ∈ L, ∀ m : ℤ, 0 ≤ m → (a i).coeff m = 0)
    (ha' : ∀ i ∈ L, ∀ m : ℤ, 0 ≤ m → (a' i).coeff m = 0)
    (h : (L.map fun i => D.x i (a i)).prod⁻¹ * (L.map fun i => D.x i (a' i)).prod ∈
      (ArcGroup.toLoopGroup k H k).range) :
    ∀ i ∈ L, a i = a' i := by
  classical
  obtain ⟨r, hr⟩ := b.exists_forall_root'_pos
  set ι₀ := ofPowerSeriesAlgHom k k
  set n : X →ₗ[ℤ] ℤ := D.P.toLinearMap.flip r
  set N : ι → ℕ := fun i => (n (D.P.root i)).toNat
  have hN : ∀ i ∈ L, (N i : ℤ) = n (D.P.root i) ∧ 0 < N i := fun i hi => by
    have h1 : 0 < n (D.P.root i) := hr i (hpos i hi)
    constructor
    · exact Int.toNat_of_nonneg h1.le
    · exact Int.lt_toNat.2 h1
  set Φ : Polynomial (PowerSeries k) →ₐ[k] Polynomial (LaurentSeries k) :=
    Polynomial.mapAlgHom ι₀
  set U : (ι → LaurentSeries k) → Points k H (Polynomial (LaurentSeries k)) :=
    fun c => (L.map fun i => D.x i (Polynomial.C (c i) * Polynomial.X ^ N i)).prod
  -- the contracted quotient has integral coordinates
  obtain ⟨g, hg⟩ : ∃ g, pointsMap k H Φ g = (U a)⁻¹ * U a' := by
    refine exists_pointsMap_eq (Polynomial.map_injective _ HahnSeries.ofPowerSeries_injective) _
      fun e => ?_
    obtain ⟨g₀, hg₀⟩ := h
    set ψ : LaurentPolynomial (PowerSeries k) →ₐ[k] LaurentPolynomial (LaurentSeries k) :=
      AddMonoidAlgebra.mapAlgHom ℤ ι₀ with hψ
    set toL : Polynomial (LaurentSeries k) →ₐ[k] LaurentPolynomial (LaurentSeries k) :=
      Polynomial.toLaurentAlg.restrictScalars k with htoL
    set cL := IsScalarTower.toAlgHom k (LaurentSeries k) (LaurentPolynomial (LaurentSeries k))
    set lamO := cocharacterPoint n (universalUnit (PowerSeries k)) with hlamO
    set lamF := D.tor (cocharacterPoint n (universalUnit (LaurentSeries k)))
    set gO : Points k H (LaurentPolynomial (PowerSeries k)) := D.tor lamO *
      pointsMap k H (IsScalarTower.toAlgHom k (PowerSeries k)
        (LaurentPolynomial (PowerSeries k))) g₀ * (D.tor lamO)⁻¹
    have hlam : pointsMap k H ψ (D.tor lamO) = lamF := by
      rw [map_tor]
      refine congrArg _ (MonoidHom.ext fun x => ?_)
      have hU : Units.map
          (ψ : LaurentPolynomial (PowerSeries k) →* LaurentPolynomial (LaurentSeries k))
          (universalUnit (PowerSeries k)) = universalUnit (LaurentSeries k) := by
        ext1
        simp [universalUnit, hψ, LaurentPolynomial.T, -LaurentPolynomial.single_eq_C_mul_T]
      simp only [hlamO, cocharacterPoint, MonoidHom.comp_apply, Units.coeHom_apply,
        zpowersHom_apply]
      rw [← hU, ← map_zpow, Units.coe_map]
    have hcomp : ψ.comp (IsScalarTower.toAlgHom k (PowerSeries k)
        (LaurentPolynomial (PowerSeries k))) = cL.comp ι₀ := by
      refine AlgHom.ext fun f => ?_
      simp [hψ, cL, -LaurentPolynomial.single_eq_C_mul_T]
    have hU : ∀ c : ι → LaurentSeries k, pointsMap k H toL (U c) =
        lamF * pointsMap k H cL (L.map fun i => D.x i (c i)).prod * lamF⁻¹ := by
      intro c
      rw [← MulAut.conj_apply]
      simp only [U, map_list_prod, List.map_map]
      refine congrArg List.prod (List.map_congr_left fun i hi => ?_)
      simp only [Function.comp_apply, MulAut.conj_apply, map_x]
      rw [D.tor_x]
      refine congrArg (D.x i) ?_
      have he : cocharacterPoint n (universalUnit (LaurentSeries k)) (ofAdd (D.P.root i)) =
          LaurentPolynomial.T (N i : ℤ) := by
        simp only [cocharacterPoint, MonoidHom.comp_apply, Units.coeHom_apply, zpowersHom_apply,
          AddMonoidHom.toMultiplicative_apply_apply, toAdd_ofAdd, LinearMap.toAddMonoidHom_coe,
          ← (hN i hi).1, zpow_natCast, Units.val_pow_eq_pow_val]
        change LaurentPolynomial.T 1 ^ N i = _
        rw [LaurentPolynomial.T_pow, mul_one]
      rw [he, htoL, AlgHom.coe_restrictScalars', Polynomial.toLaurentAlg_apply,
        Polynomial.toLaurent_C_mul_X_pow, IsScalarTower.toAlgHom_apply,
        LaurentPolynomial.algebraMap_apply, mul_comm]
      rfl
    have key : pointsMap k H toL ((U a)⁻¹ * U a') = pointsMap k H ψ gO := by
      rw [map_mul, map_inv, hU, hU, map_mul, map_mul, map_inv, hlam, pointsMap_pointsMap, hcomp,
        ← pointsMap_pointsMap, show pointsMap k H ι₀ g₀ = _ from hg₀, map_mul, map_inv]
      group
    have e2 := congrArg (fun p => p.toAlgHom e) key
    simp only [Points.toAlgHom_pointsMap, AlgHom.comp_apply] at e2
    refine (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeff_lifts _).2 fun j => ?_)
    have e4 := congrArg (fun p : LaurentPolynomial (LaurentSeries k) => p.coeff (j : ℤ)) e2
    simp only [htoL, hψ, AlgHom.coe_restrictScalars', Polynomial.toLaurentAlg_apply,
      LaurentPolynomial.coeff_toLaurent, AddMonoidAlgebra.coeff_mapAlgHom] at e4
    rw [show (j : ℤ) = Nat.castEmbedding j from rfl, Finsupp.mapDomain_apply
      Nat.castEmbedding.injective] at e4
    exact ⟨_, e4.symm⟩
  suffices ∀ m : ℕ, ∀ i ∈ L, N i = m → a i = a' i from fun i hi => this _ i hi rfl
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
  intro i₀ hi₀ hm
  have hm0 : 0 < m := hm ▸ (hN i₀ hi₀).2
  set J : Ideal (Polynomial (LaurentSeries k)) := Ideal.span {Polynomial.X ^ (m + 1)}
  set J₀ : Ideal (Polynomial (PowerSeries k)) := Ideal.span {Polynomial.X ^ (m + 1)}
  set q : Polynomial (LaurentSeries k) →ₐ[k] Polynomial (LaurentSeries k) ⧸ J :=
    Ideal.Quotient.mkₐ k J
  set q₀ : Polynomial (PowerSeries k) →ₐ[k] Polynomial (PowerSeries k) ⧸ J₀ :=
    Ideal.Quotient.mkₐ k J₀
  have hJ : J₀ ≤ J.comap Φ := by
    rw [Ideal.span_le]
    rintro _ rfl
    have hX : Φ (Polynomial.X ^ (m + 1)) = Polynomial.X ^ (m + 1) := by simp [Φ]
    rw [SetLike.mem_coe, Ideal.mem_comap, hX]
    exact Ideal.subset_span rfl
  set Φq : Polynomial (PowerSeries k) ⧸ J₀ →ₐ[k] Polynomial (LaurentSeries k) ⧸ J :=
    Ideal.quotientMapₐ J Φ hJ
  -- modulo `s ^ (m + 1)` the parameters of weight `m` are central
  have hzero : ∀ e : ℕ, m < e → ∀ c : LaurentSeries k,
      q (Polynomial.C c * Polynomial.X ^ e) = 0 := fun e he c =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton.2
      (pow_dvd_pow _ he)))
  have hcomm : ∀ i j, i ∈ L → j ∈ L → ∀ c c' : (LaurentSeries k), ∀ e, 0 < e →
      Commute (D.x i (q (Polynomial.C c * Polynomial.X ^ m)))
        (D.x j (q (Polynomial.C c' * Polynomial.X ^ e))) := by
    intro i j hi hj c c' e he
    have hopp : j ≠ D.opp i := fun h => by
      let := D.P.indexNeg
      exact (RootPairing.Base.IsPos.neg_iff_not b i).1
        (by rw [RootPairing.indexNeg_neg]; have := hpos j hj; rwa [h] at this) (hpos i hi)
    simp only [map_mul, map_pow]
    exact D.commute_x_of_pow_eq_zero hopp (show (q Polynomial.X) ^ (m + 1) = 0 by
      rw [← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_singleton _))) _ _ he
  set d : ι → Polynomial (LaurentSeries k) ⧸ J :=
    fun i => if i ∈ L ∧ N i = m then q (Polynomial.C (a' i - a i) * Polynomial.X ^ m) else 0
  have hprod : pointsMap k H q ((U a)⁻¹ * U a') = D.cellPt 1 d := by
    rw [← D.list_prod_x_eq_cellPt hL (fun i hi => if_neg fun h => hi h.1) fun i j => ?_,
      map_mul, map_inv, inv_mul_eq_iff_eq_mul]
    · simp only [U, map_list_prod, List.map_map, Function.comp_def, map_x]
      rw [← D.list_prod_x_add _ d L fun i hi j hj => ?_]
      · refine congrArg List.prod (List.map_congr_left fun i hi => congrArg (D.x i) ?_)
        simp only [d]
        rcases lt_trichotomy (N i) m with hlt | heq | hgt
        · rw [if_neg fun h => hlt.ne h.2, ih _ hlt i hi rfl, add_zero]
        · rw [if_pos ⟨hi, heq⟩, heq, ← map_add, ← add_mul, ← map_add, add_sub_cancel]
        · rw [if_neg fun h => hgt.ne' h.2, hzero _ hgt, hzero _ hgt, add_zero]
      · simp only [d]
        split_ifs with h
        · exact hcomm i j hi hj _ _ _ (hN j hj).2
        · rw [x_zero]; exact Commute.one_left _
    · split_ifs with h h'
      · exact hcomm i j h.1 h'.1 _ _ m hm0
      all_goals simp [x_zero]
  -- the integral point lies in the cell
  obtain ⟨f, hf, hsurj⟩ := D.exists_cellFunction
  have hq : pointsMap k H Φq
      (pointsMap k H (S := Polynomial (PowerSeries k) ⧸ J₀) q₀ g) = D.cellPt 1 d := by
    rw [← hprod, ← hg, pointsMap_pointsMap, pointsMap_pointsMap]
    congr 1
  have hev : pointsMap k H ((Polynomial.aeval (0 : LaurentSeries k)).restrictScalars k)
      ((U a)⁻¹ * U a') = 1 := by
    have hU1 : ∀ c : ι → LaurentSeries k,
        pointsMap k H ((Polynomial.aeval (0 : LaurentSeries k)).restrictScalars k) (U c) = 1 :=
      fun c => by
      simp only [U, map_list_prod, List.map_map]
      refine List.prod_eq_one fun z hz => ?_
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hz
      simp [map_x, (hN i hi).2.ne', x_zero]
    rw [map_mul, map_inv, hU1, hU1, inv_one, one_mul]
  have hunit : IsUnit
      ((pointsMap k H (S := Polynomial (PowerSeries k) ⧸ J₀) q₀ g).toAlgHom f) := by
    rw [Points.toAlgHom_pointsMap, AlgHom.comp_apply]
    set P := g.toAlgHom f
    have h0 : P.coeff 0 = algebraMap k (PowerSeries k) (Coalgebra.counit (R := k) f) := by
      refine HahnSeries.ofPowerSeries_injective (Γ := ℤ) (?_ : ι₀ (P.coeff 0) = ι₀ _)
      rw [AlgHom.commutes]
      have h1 := congrArg (fun z => z.toAlgHom f) hev
      rw [← hg] at h1
      simp only [Points.toAlgHom_pointsMap, AlgHom.comp_apply,
        Points.toAlgHom_one_apply] at h1
      rw [← h1, AlgHom.restrictScalars_apply, Polynomial.aeval_def, Algebra.algebraMap_self,
        Polynomial.eval₂_at_zero]
      simp [Φ, P]
    refine isUnit_map_of_coeff_zero (R := Polynomial (PowerSeries k) ⧸ J₀) q₀.toRingHom
      ⟨m + 1, ?_⟩ P ?_
    · rw [← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_singleton _))
    · rw [h0]
      exact ((isUnit_iff_ne_zero.2 hf).map (algebraMap k (PowerSeries k)))
  obtain ⟨t, c, htc⟩ := hsurj _ hunit
  rw [← htc, map_cellPt] at hq
  have hd := congr_fun (D.cellPoint_inj hq).2 i₀
  simp only [d, if_pos (And.intro hi₀ hm)] at hd
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (c i₀)
  rw [← hp] at hd
  have hmem : Φ p - Polynomial.C (a' i₀ - a i₀) * Polynomial.X ^ m ∈ J :=
    Ideal.Quotient.eq.1 hd
  have hcoeff :=
    (Polynomial.X_pow_dvd_iff.1 (Ideal.mem_span_singleton.1 hmem)) m (Nat.lt_succ_self m)
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow, if_pos rfl, sub_eq_zero] at hcoeff
  have hint : a' i₀ - a i₀ ∈ degreeGE (k := k) 0 :=
    mem_degreeGE_zero_iff.2 ⟨p.coeff m, by rw [← hcoeff]; simp [Φ, ι₀]⟩
  refine (sub_eq_zero.1 (HahnSeries.ext (funext fun j => ?_))).symm
  rcases lt_or_ge j 0 with hj | hj
  · exact hint j hj
  · simp [ha i₀ hi₀ j hj, ha' i₀ hi₀ j hj]

end HopfAlgebra.CellDatum
