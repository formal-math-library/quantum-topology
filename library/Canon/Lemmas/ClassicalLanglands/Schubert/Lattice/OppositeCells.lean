/-
Cells of the negative unipotent orbits cut out by moves along a convex order.
-/
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.RootMoves
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.Schubert
import Canon.Lemmas.ClassicalLanglands.Convolution.Orbit.Translation
import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.Points
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Opposite cells

The classes `q t^y`, `q` a negative unipotent, fall into cells by the numbers `m` of coroots of
the moves along a convex order whose negative part is `q`.  A cell lies in the semi-infinite orbit
of `y + ∑ m_i α_i^∨`, its classes are the points of one family over a domain, so they form an
irreducible set, and a translation far enough in the antidominant chamber moves all of it into
one orbit of the arcs.

## Main definitions

* `HopfAlgebra.CellDatum.oppositeCell`: the cell.

## Main results

* `HopfAlgebra.CellDatum.exists_mem_oppositeCell`: the cells cover.
* `HopfAlgebra.CellDatum.oppositeCell_subset_semiOrbit`: the semi-infinite orbit of a cell.
* `HopfAlgebra.WeightRep.isIrreducible_image_oppositeCell`: irreducibility.
* `HopfAlgebra.WeightRep.exists_translate_oppositeCell`: translations into an orbit of the arcs.
-/

noncomputable section

open CategoryTheory
open Multiplicative (ofAdd)
open AlgebraicGeometry (LoopGroup ArcGroup loopQuotient loopQuotientPoint zariskiTopologyPoints
  isClosed_zariskiTopologyPoints_iff loopQuotientPoint_ground_eq_iff)
open LaurentSeries

universe u v w

namespace AlgebraicGeometry

attribute [local instance] zariskiTopologyPoints

/-- The points coming from one family over a domain with enough points form an irreducible
set. -/
theorem isIrreducible_range_map_of_isDomain {k : Type u} [Field k]
    {F : CommAlgCat.{u} k ⥤ Type w} {R : Type u} [CommRing R] [IsDomain R] [Algebra k R]
    [Nonempty (R →ₐ[k] k)] (hsep : ∀ a : R, (∀ φ : R →ₐ[k] k, φ a = 0) → a = 0)
    (x : F.obj (CommAlgCat.of k R)) :
    IsIrreducible (Set.range fun φ : R →ₐ[k] k => F.map (CommAlgCat.ofHom φ) x) := by
  refine ⟨Set.range_nonempty _,
    isPreirreducible_iff_isClosed_union_isClosed.2 fun z₁ z₂ h₁ h₂ h => ?_⟩
  obtain ⟨Z₁, hZ₁, rfl⟩ := isClosed_zariskiTopologyPoints_iff.1 h₁
  obtain ⟨Z₂, hZ₂, rfl⟩ := isClosed_zariskiTopologyPoints_iff.1 h₂
  obtain ⟨I₁, hI₁⟩ := hZ₁ (CommAlgCat.of k R) x
  obtain ⟨I₂, hI₂⟩ := hZ₂ (CommAlgCat.of k R) x
  have hzero : (∀ a ∈ I₁, a = 0) ∨ (∀ a ∈ I₂, a = 0) := by
    by_contra hne
    push Not at hne
    obtain ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩ := hne
    refine mul_ne_zero ha' hb' (hsep _ fun φ => ?_)
    rw [map_mul]
    rcases h ⟨φ, rfl⟩ with h' | h'
    · exact mul_eq_zero_of_left ((hI₁ _ (CommAlgCat.ofHom φ)).1 h' a ha) _
    · exact mul_eq_zero_of_right _ ((hI₂ _ (CommAlgCat.ofHom φ)).1 h' b hb)
  rcases hzero with hz | hz
  · exact Or.inl (Set.range_subset_iff.2 fun φ =>
      (hI₁ _ (CommAlgCat.ofHom φ)).2 fun a ha => by rw [hz a ha, map_zero])
  · exact Or.inr (Set.range_subset_iff.2 fun φ =>
      (hI₂ _ (CommAlgCat.ofHom φ)).2 fun a ha => by rw [hz a ha, map_zero])

end AlgebraicGeometry

namespace HopfAlgebra.CellDatum

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y) {R S : Type u} [CommRing R]
  [Algebra k R] [CommRing S] [Algebra k S] (b : D.P.Base)

/-- Generated root subgroups are natural. -/
theorem map_mem_rootSubgroup (f : R →ₐ[k] S) {T : Set ι} {g : Points k H R}
    (hg : g ∈ D.rootSubgroup T) : pointsMap k H f g ∈ D.rootSubgroup T := by
  refine (Subgroup.closure_le ((D.rootSubgroup T).comap (pointsMap k H f))).2 ?_ hg
  rintro _ ⟨i, hi, r, rfl⟩
  change pointsMap k H f (D.x i r) ∈ D.rootSubgroup T
  rw [map_x]
  exact D.x_mem_rootSubgroup hi _

/-- Products of moves are natural. -/
theorem map_moves (f : R →ₐ[k] S) (g h : ι → R) (L : List ι) :
    pointsMap k H f (D.moves g h L) = D.moves (fun i => f (g i)) (fun i => f (h i)) L := by
  simp only [moves, map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun i _ => by simp [map_x])

/-- The points of a negative unipotent family are contracted into the arcs by all translations
far in the antidominant chamber. -/
theorem exists_forall_conj_mem_range {q : LoopGroup k H R}
    (hq : q ∈ D.rootSubgroup {i | ¬ b.IsPos i}) :
    ∃ N : ℕ, ∀ (φ : R →ₐ[k] k) (z : Y), (∀ i, b.IsPos i → D.P.root' i z ≤ -(N : ℤ)) →
      D.tpow (ofAdd z) * pointsMap k H (mapCoeffAlgHom φ) q * (D.tpow (ofAdd z))⁻¹ ∈
        (ArcGroup.toLoopGroup k H k).range := by
  let := D.P.indexNeg
  induction hq using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨i, hi, r, rfl⟩ := hg
    refine ⟨(-r.order).toNat, fun φ z hz => ?_⟩
    rw [map_x]
    have hdeg : mapCoeffAlgHom φ r ∈ degreeGE (-((-r.order).toNat : ℤ)) := fun j hj => by
      rw [coeff_mapCoeffAlgHom, HahnSeries.coeff_eq_zero_of_lt_order (by omega), map_zero]
    refine D.loopRoot_le_range ?_ (D.tpow_loopRoot z (D.x_mem_loopRoot hdeg))
    have hz' := hz _ ((RootPairing.Base.IsPos.neg_iff_not b i).2 hi)
    rw [RootPairing.indexNeg_neg, show D.P.reflectionPerm i i = D.opp i from rfl,
      D.root'_opp_apply] at hz'
    omega
  | one => exact ⟨0, fun φ z _ => by simp⟩
  | mul g g' _ _ hg hg' =>
    obtain ⟨N, hN⟩ := hg
    obtain ⟨N', hN'⟩ := hg'
    refine ⟨max N N', fun φ z hz => ?_⟩
    convert mul_mem (hN φ z fun i hi => by have := hz i hi; omega)
      (hN' φ z fun i hi => by have := hz i hi; omega) using 1
    rw [map_mul]
    group
  | inv g _ hg =>
    obtain ⟨N, hN⟩ := hg
    refine ⟨N, fun φ z hz => ?_⟩
    convert inv_mem (hN φ z hz) using 1
    rw [map_inv]
    group

/-- The loops `q t^y` of the negative unipotents `q` with moves by `m` from `t^y`. -/
def oppositeCell (L : List ι) (y : Y) (m : ι → ℕ) : Set (LoopGroup k H k) :=
  {g | ∃ G h, D.IsMoves y m G h L ∧ ∃ n ∈ D.rootSubgroup {i | b.IsPos i},
    ∃ q ∈ D.rootSubgroup {i | ¬ b.IsPos i}, D.moves G h L = n * q ∧ g = q * D.tpow (ofAdd y)}

variable {L : List ι} {y : Y} {m : ι → ℕ}

/-- A cell only depends on the numbers of coroots at the roots of the order. -/
theorem oppositeCell_congr {m' : ι → ℕ} (h : ∀ i ∈ L, m i = m' i) :
    D.oppositeCell b L y m ⊆ D.oppositeCell b L y m' := by
  rintro g ⟨G, h', hmov, hg⟩
  refine ⟨G, h', fun L₁ i L₂ he => ?_, hg⟩
  have hshift : D.shift m' L₂ = D.shift m L₂ :=
    congrArg List.sum (List.map_congr_left fun j hj => by
    rw [h j (he ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hj))])
  rw [hshift, ← h i (he ▸ List.mem_append_right _ List.mem_cons_self)]
  exact hmov L₁ i L₂ he

/-- A cell lies in one semi-infinite orbit. -/
theorem oppositeCell_subset_semiOrbit :
    D.oppositeCell b L y m ⊆ D.semiOrbit b (y + D.shift m L) := by
  rintro _ ⟨G, h, hmov, n, hn, q, -, he, rfl⟩
  refine ⟨n⁻¹, inv_mem hn, _, D.moves_tpow hmov, ?_⟩
  rw [he]
  group

/-- The cells cover the negative unipotent orbit. -/
theorem exists_mem_oppositeCell [Infinite k] [D.P.IsReduced] (hL : b.IsConvexOrder L) (y : Y)
    {q : LoopGroup k H k} (hq : q ∈ D.rootSubgroup {i | ¬ b.IsPos i}) :
    ∃ m, q * D.tpow (ofAdd y) ∈ D.oppositeCell b L y m := by
  obtain ⟨m, G, h, hmov, n, hn, he⟩ := D.exists_moves b hL y hq
  exact ⟨m, G, h, hmov, n, hn, q, hq, he, rfl⟩

end HopfAlgebra.CellDatum

namespace HopfAlgebra.WeightRep

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι : Type u}
  {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CellDatum k H ι X Y} {n : ℕ}
  (V : WeightRep D.torus n) (b : D.P.Base) [Finite ι] [D.P.IsReduced] [NeZero (2 : k)]

/-- A loop that is both a positive and a negative unipotent has trivial matrix. -/
theorem mat_eq_one_of_mem_rootSubgroup {e : LoopGroup k H k}
    (hp : e ∈ D.rootSubgroup {i | b.IsPos i}) (hn : e ∈ D.rootSubgroup {i | ¬ b.IsPos i}) :
    V.mat e = 1 := by
  obtain ⟨r, hr⟩ := b.exists_forall_root'_pos
  obtain ⟨hA, hA1⟩ := (V.isUnitriangular_mat b hp).1
  obtain ⟨N, hN⟩ := D.exists_forall_conj_mem_range b hn
  refine Matrix.ext fun l p => ?_
  rcases eq_or_ne l p with rfl | hlp
  · rw [hA1, Matrix.one_apply_eq]
  rw [Matrix.one_apply_ne hlp]
  by_contra hne
  have hlt := ((hA l p hne).resolve_left hlp).2 r hr
  obtain ⟨j, hj⟩ : ∃ j, (V.mat e l p).coeff j ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hne (HahnSeries.ext (funext hc))
  set M : ℕ := N + j.natAbs + 1 with hM
  set z : Y := -(M : ℤ) • r with hz
  have hzroot : ∀ i, b.IsPos i → D.P.root' i z ≤ -(N : ℤ) := fun i hi => by
    rw [hz, map_zsmul, smul_eq_mul, neg_mul, neg_le_neg_iff]
    exact le_trans (by omega) (le_mul_of_one_le_right (by positivity) (hr i hi))
  obtain ⟨a, ha⟩ := hN (AlgHom.id k k) z hzroot
  rw [show pointsMap k H (mapCoeffAlgHom (AlgHom.id k k)) e = e from by ext; rfl] at ha
  have h1 := V.mat_toLoopGroup_mem a l p
  rw [ha, mat_mul, mat_mul, ← map_inv, ← ofAdd_neg, mat_tpow, mat_tpow, Matrix.mul_diagonal,
    Matrix.diagonal_mul] at h1
  have hneg : V.exps (-z) p = -V.exps z p := map_neg _ _
  have he : ∀ s, V.exps z s = -(M : ℤ) * V.exps r s := fun s => by simp [hz, exps]
  have hbound : j + (V.exps z l - V.exps z p) < 0 := by
    rw [he, he]
    have : (1 : ℤ) ≤ V.exps r l - V.exps r p := by omega
    have : (M : ℤ) ≤ M * (V.exps r l - V.exps r p) := le_mul_of_one_le_right (by positivity) this
    linarith [le_abs_self j, Int.natCast_natAbs j]
  have h2 := h1 (j + (V.exps z l - V.exps z p)) hbound
  rw [hneg, mul_right_comm, HahnSeries.single_mul_single, mul_one, HahnSeries.coeff_single_mul,
    one_mul] at h2
  exact hj (by convert h2 using 2; ring)

include V in
/-- The negative part of a product of a positive and a negative unipotent is unique up to
arcs. -/
theorem inv_mul_mem_range_of_mul_eq {p p' q q' : LoopGroup k H k}
    (hp : p ∈ D.rootSubgroup {i | b.IsPos i}) (hp' : p' ∈ D.rootSubgroup {i | b.IsPos i})
    (hq : q ∈ D.rootSubgroup {i | ¬ b.IsPos i}) (hq' : q' ∈ D.rootSubgroup {i | ¬ b.IsPos i})
    (he : p * q = p' * q') (g : LoopGroup k H k) :
    (q * g)⁻¹ * (q' * g) ∈ (ArcGroup.toLoopGroup k H k).range := by
  have he' : q' * q⁻¹ = p'⁻¹ * p := by
    rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← he, mul_inv_cancel_right]
  have hmat : V.mat (q' * q⁻¹) = 1 :=
    V.mat_eq_one_of_mem_rootSubgroup b (he' ▸ mul_mem (inv_mem hp') hp)
      (mul_mem hq' (inv_mem hq))
  have h1 : V.mat ((q * g)⁻¹ * (q' * g)) = 1 := by
    rw [show (q * g)⁻¹ * (q' * g) = (q * g)⁻¹ * ((q' * q⁻¹) * (q * g)) by group, mat_mul, mat_mul,
      hmat, one_mul, mat_inv_mul]
  have h2 := V.mat_mul_inv ((q * g)⁻¹ * (q' * g))
  rw [h1, one_mul] at h2
  have hone : ∀ i j : Fin n, (1 : Matrix (Fin n) (Fin n) (LaurentSeries k)) i j ∈ degreeGE 0 :=
    fun i j => by
      rcases eq_or_ne i j with rfl | hij
      · simpa using algebraMap_mem_degreeGE (1 : k)
      · simp [hij, zero_mem]
  exact V.mem_range_toLoopGroup (fun i j => h1 ▸ hone i j) fun i j => h2 ▸ hone i j

variable [IsAlgClosed k] {L : List ι} (hL : b.IsConvexOrder L) (y : Y) (m : ι → ℕ)
include V hL

/-- The classes of a cell are the points of one family over a domain. -/
theorem exists_oppositeCell_family :
    ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra k R),
      Nonempty (R →ₐ[k] k) ∧ (∀ a : R, (∀ φ : R →ₐ[k] k, φ a = 0) → a = 0) ∧
      ∃ q ∈ (D.rootSubgroup {i | ¬ b.IsPos i} : Subgroup (LoopGroup k H R)),
        loopQuotientPoint k H (CommAlgCat.of k k) '' D.oppositeCell b L y m =
          Set.range fun φ : R →ₐ[k] k => loopQuotientPoint k H (CommAlgCat.of k k)
            (pointsMap k H (mapCoeffAlgHom φ) q * D.tpow (ofAdd y)) := by
  classical
  let c : ι → ℤ := fun i => -D.P.root' i (y + D.shift m (L.drop (L.idxOf i + 1)))
  have hc : ∀ L₁ i L₂, L = L₁ ++ i :: L₂ → -D.P.root' i (y + D.shift m L₂) = c i := by
    intro L₁ i L₂ he
    have hi : i ∉ L₁ := fun h =>
      (List.nodup_append.1 (he ▸ hL.1)).2.2 i h i List.mem_cons_self rfl
    simp only [c, he, List.idxOf_append_of_notMem hi, List.idxOf_cons_self, add_zero]
    rw [show L₁ ++ i :: L₂ = (L₁ ++ [i]) ++ L₂ by simp, List.drop_left' (by simp)]
  let p : MvPolynomial (ι × ℕ) k :=
    ∏ i ∈ L.toFinset, if m i = 0 then 1 else MvPolynomial.X (i, 0)
  have hp : p ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => by
    split_ifs
    · exact one_ne_zero
    · exact MvPolynomial.X_ne_zero _
  let R := Localization.Away p
  have : IsDomain R :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hp)
  have hpoint : ∀ a : ι × ℕ → k, MvPolynomial.eval a p ≠ 0 → ∃ φ : R →ₐ[k] k,
      ∀ P, φ (algebraMap (MvPolynomial (ι × ℕ) k) R P) = MvPolynomial.eval a P := by
    intro a ha
    have hu : ∀ s : Submonoid.powers p,
        IsUnit (MvPolynomial.aeval a (s : MvPolynomial (ι × ℕ) k)) := by
        rintro ⟨_, l, rfl⟩
        simpa [map_pow] using (IsUnit.mk0 _ ha).pow l
    refine ⟨IsLocalization.liftAlgHom hu, fun P => ?_⟩
    rw [IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
    simp
  have hne : Nonempty (R →ₐ[k] k) := by
    obtain ⟨φ, -⟩ := hpoint (fun _ => 1) (by simp [p, map_prod, apply_ite])
    exact ⟨φ⟩
  refine ⟨R, inferInstance, inferInstance, inferInstance, hne, fun a ha => ?_, ?_⟩
  · obtain ⟨P, s, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers p) a
    have hzero : P * p = 0 := MvPolynomial.funext fun a => by
      rw [map_mul, map_zero]
      by_cases h : MvPolynomial.eval a p = 0
      · rw [h, mul_zero]
      · obtain ⟨φ, hφ⟩ := hpoint a h
        have h1 := congrArg φ (IsLocalization.mk'_spec R P s)
        rw [map_mul, ha φ, zero_mul, hφ] at h1
        rw [← h1, zero_mul]
    rw [(mul_eq_zero.1 hzero).resolve_right hp, IsLocalization.mk'_zero]
  -- the universal parameters
  let U : ι → PowerSeries R := fun i =>
    PowerSeries.mk fun j => algebraMap (MvPolynomial (ι × ℕ) k) R (MvPolynomial.X (i, j))
  let G : ι → LaurentSeries R := fun i =>
    HahnSeries.single (c i - m i) 1 * HahnSeries.ofPowerSeries ℤ R (U i)
  let h : ι → LaurentSeries R := fun i => if m i = 0 then 0 else
    HahnSeries.single ((m i : ℤ) - c i) 1 * HahnSeries.ofPowerSeries ℤ R (Ring.inverse (U i))
  have hU : ∀ i ∈ L, m i ≠ 0 → IsUnit (U i) := by
    intro i hi hm
    refine PowerSeries.isUnit_iff_constantCoeff.2 ?_
    refine isUnit_of_dvd_unit ?_ (IsLocalization.Away.algebraMap_isUnit (S := R) p)
    have hd := Finset.dvd_prod_of_mem (fun i => if m i = 0 then 1 else
      (MvPolynomial.X (i, 0) : MvPolynomial (ι × ℕ) k)) (List.mem_toFinset.2 hi)
    simp only [if_neg hm] at hd
    simpa [U, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, p] using
      map_dvd (algebraMap (MvPolynomial (ι × ℕ) k) R) hd
  have hlow : ∀ (W : PowerSeries R) (a j : ℤ), j < a →
      (HahnSeries.single a 1 * HahnSeries.ofPowerSeries ℤ R W).coeff j = 0 := fun W a j hj => by
    rw [HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe, if_pos (by omega)]
  have hmoves : ∀ φ : R →ₐ[k] k,
      D.IsMoves y m (fun i => mapCoeffAlgHom φ (G i)) (fun i => mapCoeffAlgHom φ (h i)) L := by
    intro φ L₁ i L₂ he
    rw [hc L₁ i L₂ he]
    refine ⟨fun j hj => by rw [coeff_mapCoeffAlgHom, hlow _ _ _ hj, map_zero], ?_⟩
    by_cases hm : m i = 0
    · simp [h, hm]
    · rw [if_neg hm]
      refine ⟨?_, fun j hj => by
        simp only [h, if_neg hm]
        rw [coeff_mapCoeffAlgHom, hlow _ _ _ hj, map_zero]⟩
      have hi : i ∈ L := he ▸ List.mem_append_right _ List.mem_cons_self
      simp only [← map_mul, h, if_neg hm, G]
      rw [mul_mul_mul_comm, HahnSeries.single_mul_single, ← map_mul,
        Ring.mul_inverse_cancel _ (hU i hi hm)]
      simp
  obtain ⟨N₀, hN₀, q, hq, hq'⟩ := D.exists_moves_eq b hL G h
  refine ⟨q, hq, subset_antisymm ?_ ?_⟩
  swap
  · rintro _ ⟨φ, rfl⟩
    refine ⟨_, ⟨_, _, hmoves φ, _, D.map_mem_rootSubgroup (mapCoeffAlgHom φ) hN₀, _,
      D.map_mem_rootSubgroup (mapCoeffAlgHom φ) hq, ?_, rfl⟩, rfl⟩
    rw [← map_mul, ← hq', D.map_moves]
  rintro _ ⟨_, ⟨G', h', hmov, n', hn', q', hq₂, he, rfl⟩, rfl⟩
  -- the point with the coefficients of `G'`
  let a : ι × ℕ → k := fun s => if s.1 ∈ L then (G' s.1).coeff (c s.1 - m s.1 + s.2) else 1
  have hmov' : ∀ i ∈ L, CellDatum.IsMove (c i) (m i) (G' i) (h' i) := fun i hi => by
    obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hi
    rw [← hc L₁ i L₂ rfl]
    exact hmov L₁ i L₂ rfl
  have ha : MvPolynomial.eval a p ≠ 0 := by
    simp only [p, map_prod, Finset.prod_ne_zero_iff]
    intro i hi
    rw [List.mem_toFinset] at hi
    split_ifs with hm
    · simp
    · obtain ⟨hg, hh⟩ := hmov' i hi
      rw [if_neg hm] at hh
      have e1 : HahnSeries.single ((m i : ℤ) - c i) 1 * G' i ∈ degreeGE (k := k) 0 :=
        degreeGE_anti (by omega) (mul_mem_degreeGE (single_mem_degreeGE _ _) hg)
      have e2 : HahnSeries.single (c i - m i) 1 * h' i ∈ degreeGE (k := k) 0 :=
        degreeGE_anti (by omega) (mul_mem_degreeGE (single_mem_degreeGE _ _) hh.2)
      have e3 := WeightRep.coeff_zero_mul e1 e2
      rw [mul_mul_mul_comm, HahnSeries.single_mul_single, hh.1, mul_one, one_mul,
        HahnSeries.coeff_single_mul, HahnSeries.coeff_single, if_pos (by ring), one_mul] at e3
      rw [MvPolynomial.eval_X]
      simp only [a, if_pos hi, Nat.cast_zero, add_zero]
      intro hz
      rw [zero_sub, neg_sub, hz, zero_mul] at e3
      exact one_ne_zero e3
  obtain ⟨φ, hφ⟩ := hpoint a ha
  have hG : ∀ i ∈ L, mapCoeffAlgHom φ (G i) = G' i := by
    intro i hi
    ext j
    rw [coeff_mapCoeffAlgHom]
    rcases lt_or_ge j (c i - m i) with hj | hj
    · rw [hlow _ _ _ hj, map_zero, (hmov' i hi).1 j hj]
    · simp only [G]
      rw [HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe, if_neg (by omega),
        PowerSeries.coeff_mk, hφ, MvPolynomial.eval_X]
      simp only [a, if_pos hi]
      congr 1
      omega
  have hh : ∀ i ∈ L, mapCoeffAlgHom φ (h i) = h' i := by
    intro i hi
    by_cases hm : m i = 0
    · have := (hmov' i hi).2
      rw [if_pos hm] at this
      simp [h, hm, this]
    · obtain ⟨L₁, L₂, he'⟩ := List.append_of_mem hi
      have h1 := (hmoves φ L₁ i L₂ he').2
      have h2 := (hmov' i hi).2
      rw [if_neg hm] at h1 h2
      have h3 : mapCoeffAlgHom φ (G i) * mapCoeffAlgHom φ (h i) = 1 := h1.1
      rw [hG i hi] at h3
      exact mul_left_cancel₀ (left_ne_zero_of_mul (h2.1 ▸ one_ne_zero)) (h3.trans h2.1.symm)
  refine ⟨φ, loopQuotientPoint_ground_eq_iff.2 (V.inv_mul_mem_range_of_mul_eq b
    (D.map_mem_rootSubgroup (mapCoeffAlgHom φ) hN₀) hn'
    (D.map_mem_rootSubgroup (mapCoeffAlgHom φ) hq) hq₂ ?_ _)⟩
  rw [← map_mul, ← hq', D.map_moves, ← he]
  exact congrArg List.prod (List.map_congr_left fun i hi => by
    simp only [hG i hi, hh i hi])

attribute [local instance] zariskiTopologyPoints

/-- The classes of a cell form an irreducible set. -/
theorem isIrreducible_image_oppositeCell :
    IsIrreducible (loopQuotientPoint k H (CommAlgCat.of k k) '' D.oppositeCell b L y m) := by
  obtain ⟨R, _, _, _, _, hsep, q, -, himg⟩ := V.exists_oppositeCell_family b hL y m
  rw [himg]
  convert AlgebraicGeometry.isIrreducible_range_map_of_isDomain (F := loopQuotient k H) hsep
    (loopQuotientPoint k H (CommAlgCat.of k R)
      (q * AlgebraicGeometry.constantLoop k H (CommAlgCat.of k R) (D.tpow (ofAdd y)))) using 3
  rename_i φ
  rw [AlgebraicGeometry.loopQuotientPoint_map]
  refine congrArg _ (Eq.symm ((map_mul _ _ _).trans (congrArg₂ (· * ·) rfl ?_)))
  exact (AlgebraicGeometry.map_constantLoop k H _ _).trans
    (AlgebraicGeometry.constantLoop_self k H _)

/-- Translations far in the antidominant chamber move a cell into one orbit of the arcs. -/
theorem exists_translate_oppositeCell :
    ∃ N : ℕ, ∀ z : Y, (∀ i, b.IsPos i → D.P.root' i z ≤ -(N : ℤ)) →
      ∀ g ∈ D.oppositeCell b L y m, D.tpow (ofAdd z) * g ∈ D.arcCell (z + y) := by
  obtain ⟨R, _, _, _, -, -, q, hq, himg⟩ := V.exists_oppositeCell_family b hL y m
  obtain ⟨N, hN⟩ := D.exists_forall_conj_mem_range b hq
  refine ⟨N, fun z hz g hg => ?_⟩
  obtain ⟨φ, hφ⟩ := himg.subset ⟨g, hg, rfl⟩
  refine ⟨_, hN φ z hz, _, loopQuotientPoint_ground_eq_iff.1 hφ, ?_⟩
  rw [ofAdd_add, map_mul]
  group

end HopfAlgebra.WeightRep
