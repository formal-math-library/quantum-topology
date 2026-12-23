/-
Coordinates on the big cell of a split reductive group and monomial points.
-/
import Canon.Lemmas.ClassicalLanglands.SquareRoot.RegularCentralizer
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.LinearAlgebra.RootSystem.Reduced

/-!
# Monomial points of the big cell

A split reductive group is unpacked as a torus, root homomorphisms and a big cell.  A polynomial
family of points through the unit that the torus rescales has coordinates on the big cell, as
formal series, whose monomials have the weight of their root.  This gives the commutator
relations and the conjugation of root subgroups by Weyl representatives.

## Main results

* `HopfAlgebra.CellDatum.cellPoint_inj`: coordinates on the big cell are unique.
* `HopfAlgebra.CellDatum.exists_coords`: the coordinates of an equivariant family.
-/

noncomputable section

open Coalgebra
open Multiplicative (ofAdd)

universe u

namespace HopfAlgebra

/-- A split torus, root homomorphisms and a big cell, as extracted from a split reductive
group. -/
structure CellDatum (k : Type*) [Field k] (H : Type u) [CommRing H] [HopfAlgebra k H]
    (ι X Y : Type*) [AddCommGroup X] [AddCommGroup Y] where
  /-- The root datum. -/
  P : RootPairing ι ℤ X Y
  /-- The torus, on functions. -/
  torus : H →ₐc[k] AddMonoidAlgebra k X
  /-- The root homomorphisms, on functions. -/
  root : ι → (H →ₐ[k] Polynomial k)
  /-- The order of the negative roots. -/
  lneg : List ι
  /-- The order of the positive roots. -/
  lpos : List ι
  isRootHom : ∀ i, IsRootHom (torus : H →ₐ[k] AddMonoidAlgebra k X) (P.root i) (root i)
  relation : ∀ i, (rootPoint (root i) (universalUnit k : LaurentPolynomial k) *
        rootPoint (root (P.reflectionPerm i i))
          (-(↑(universalUnit k)⁻¹ : LaurentPolynomial k)) *
        rootPoint (root i) (universalUnit k : LaurentPolynomial k)) *
      (rootPoint (root i) (1 : LaurentPolynomial k) *
        rootPoint (root (P.reflectionPerm i i)) (-1 : LaurentPolynomial k) *
        rootPoint (root i) (1 : LaurentPolynomial k))⁻¹ =
      torusPoint (torus : H →ₐ[k] AddMonoidAlgebra k X)
        (cocharacterPoint (P.coroot' i) (universalUnit k))
  lneg_nodup : lneg.Nodup
  lpos_nodup : lpos.Nodup
  mem_lneg_iff : ∀ i, i ∈ lneg ↔ ¬ i ∈ lpos
  cell : IsDenseBasicOpenImmersion
    (bigCellMap (torus : H →ₐ[k] AddMonoidAlgebra k X) root lneg lpos)

/-- A split reductive group gives a cell datum with its root datum. -/
theorem SplitReductiveGroup.exists_cellDatum {k : Type*} [Field k] {H : Type u} [CommRing H]
    [HopfAlgebra k H] {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y]
    [Module.Finite ℤ X] [Module.Finite ℤ Y] (G : SplitReductiveGroup k H ι X Y) :
    ∃ D : CellDatum k H ι X Y, D.P = G.rootDatum ∧ D.torus = G.torus := by
  obtain ⟨u, hu, hrel, b, lneg, lpos, hn, hp, hneg, hpos, hcell⟩ := G.exists_rootHom
  exact ⟨⟨G.rootDatum, G.torus, u, lneg, lpos, hu, hrel, hn, hp,
    fun i => by rw [hneg, hpos], hcell⟩, rfl, rfl⟩

namespace CellDatum

variable {k : Type*} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y)
  {R S : Type*} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

/-- The root point `x_i(r)`. -/
def x (i : ι) (r : R) : Points k H R := rootPoint (D.root i) r

/-- The torus point with character values `t`. -/
def tor (t : Multiplicative X →* R) : Points k H R :=
  torusPoint (D.torus : H →ₐ[k] AddMonoidAlgebra k X) t

/-- The point with coordinates `(t, a)` of the big cell. -/
def cellPt (t : Multiplicative X →* R) (a : ι → R) : Points k H R :=
  cellPoint D.torus D.root D.lneg D.lpos t a

/-- Root points are natural. -/
theorem map_x (φ : R →ₐ[k] S) (i : ι) (r : R) : pointsMap k H φ (D.x i r) = D.x i (φ r) :=
  pointsMap_rootPoint φ _ r

/-- Torus points are natural. -/
theorem map_tor (φ : R →ₐ[k] S) (t : Multiplicative X →* R) :
    pointsMap k H φ (D.tor t) = D.tor ((φ : R →* S).comp t) :=
  pointsMap_torusPoint φ _ t

/-- The cell is natural. -/
theorem map_cellPt (φ : R →ₐ[k] S) (t : Multiplicative X →* R) (a : ι → R) :
    pointsMap k H φ (D.cellPt t a) = D.cellPt ((φ : R →* S).comp t) (fun i => φ (a i)) := by
  simp only [cellPt, cellPoint, map_mul, map_list_prod, List.map_map, pointsMap_torusPoint]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ rfl) ?_ <;>
    exact congrArg List.prod (List.map_congr_left fun i _ => by simp [pointsMap_rootPoint])

/-- Conjugation by the torus acts on root points by the root. -/
theorem tor_x (t : Multiplicative X →* R) (i : ι) (r : R) :
    D.tor t * D.x i r * (D.tor t)⁻¹ = D.x i (t (ofAdd (D.P.root i)) * r) :=
  (D.isRootHom i).conj_rootPoint t r

/-- Torus points commute. -/
theorem tor_comm (t s : Multiplicative X →* R) : D.tor t * D.tor s = D.tor s * D.tor t := by
  rw [tor, tor, ← torusPoint_mul, ← torusPoint_mul, mul_comm]

/-- Torus conjugation of a cell point. -/
theorem tor_cellPt (s t : Multiplicative X →* R) (a : ι → R) :
    D.tor s * D.cellPt t a * (D.tor s)⁻¹ =
      D.cellPt t (fun i => s (ofAdd (D.P.root i)) * a i) := by
  simp only [cellPt, cellPoint, ← MulAut.conj_apply, map_mul, map_list_prod, List.map_map]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
  · exact congrArg List.prod (List.map_congr_left fun i _ => D.tor_x s i (a i))
  · show D.tor s * D.tor t * (D.tor s)⁻¹ = D.tor t
    rw [D.tor_comm, mul_inv_cancel_right]
  · exact congrArg List.prod (List.map_congr_left fun i _ => D.tor_x s i (a i))

/-- The unit has trivial coordinates. -/
theorem cellPt_one_zero : D.cellPt (1 : Multiplicative X →* R) 0 = 1 := by
  rw [cellPt, cellPoint_zero D.isRootHom, torusPoint_one]

/-- The coordinates of a point of the big cell are unique. -/
theorem cellPoint_inj {t t' : Multiplicative X →* R} {a a' : ι → R}
    (h : D.cellPt t a = D.cellPt t' a') : t = t' ∧ a = a' := by
  obtain ⟨-, f, hf, hsurj⟩ := D.cell
  set m := bigCellMap (D.torus : H →ₐ[k] AddMonoidAlgebra k X) D.root D.lneg D.lpos with hm
  have he : (cellEval (k := k) t a).comp m = (cellEval t' a').comp m := by
    rw [← toAlgHom_cellPoint, ← toAlgHom_cellPoint]
    exact congrArg Points.toAlgHom h
  have hφ : cellEval (k := k) t a = cellEval t' a' := by
    refine AlgHom.ext fun p => ?_
    obtain ⟨q, n, hq⟩ := hsurj p
    have h1 := congrArg (cellEval (k := k) t a) hq
    have h2 := congrArg (cellEval (k := k) t' a') hq
    have e1 : ∀ y, cellEval (k := k) t a (m y) = cellEval t' a' (m y) :=
      fun y => AlgHom.congr_fun he y
    rw [map_mul, map_pow, e1, e1] at h1
    rw [map_mul, map_pow] at h2
    exact ((hf.map (cellEval (k := k) t' a')).pow n).mul_right_cancel (h1.trans h2.symm)
  constructor
  · ext y
    simpa using AlgHom.congr_fun hφ (MvPolynomial.C (AddMonoidAlgebra.single y 1))
  · funext i
    simpa using AlgHom.congr_fun hφ (MvPolynomial.X i)

/-- The function cutting out the big cell does not vanish at the unit. -/
theorem exists_cellFunction :
    ∃ f : H, counit (R := k) f ≠ 0 ∧
      ∀ {R : Type u} [CommRing R] [Algebra k R] (g : Points k H R), IsUnit (g.toAlgHom f) →
        ∃ t a, D.cellPt t a = g := by
  obtain ⟨hinj, f, hf, hsurj⟩ := D.cell
  refine ⟨f, ?_, fun g hg => exists_cellPoint_eq hinj hf hsurj g hg⟩
  have h1 := hf.map (cellEval (k := k) (1 : Multiplicative X →* k) (0 : ι → k))
  rw [← AlgHom.comp_apply, ← toAlgHom_cellPoint] at h1
  have h2 := D.cellPt_one_zero (R := k)
  rw [cellPt] at h2
  rw [h2, Points.toAlgHom_one_apply] at h1
  simpa using h1.ne_zero

section Monomial

variable {σ : Type*} (γ : σ → X)

/-- The rescaling of the variables by a character of weights `γ`, on polynomials. -/
def rescalePoly (s : Multiplicative X →* k) : MvPolynomial σ k →ₐ[k] MvPolynomial σ k :=
  MvPolynomial.aeval fun j => MvPolynomial.C (s (ofAdd (γ j))) * MvPolynomial.X j

/-- A polynomial family through the unit that the torus rescales with weights `γ` has formal
coordinates whose monomials have the weight of their root; the torus coordinate has weight
`0`. -/
theorem exists_coords (hsep : ∀ x : X, x ≠ 0 → ∃ φ : X →+ ℤ, φ x ≠ 0) [Infinite k]
    (z : Points k H (MvPolynomial σ k))
    (h0 : pointsMap k H (MvPolynomial.aeval (0 : σ → k)) z = 1)
    (heq : ∀ s : Multiplicative X →* k,
      D.tor ((Algebra.ofId k (MvPolynomial σ k) : k →* MvPolynomial σ k).comp s) * z *
        (D.tor ((Algebra.ofId k (MvPolynomial σ k) : k →* MvPolynomial σ k).comp s))⁻¹ =
      pointsMap k H (rescalePoly γ s) z) :
    ∃ t a, pointsMap k H
        ((MvPolynomial.coeToMvPowerSeries.algHom k) : MvPolynomial σ k →ₐ[k] MvPowerSeries σ k) z =
        D.cellPt t a ∧
      (∀ i d, MvPowerSeries.coeff d (a i) ≠ 0 → D.P.root i = d.sum fun j n => n • γ j) ∧
      ∀ y d, MvPowerSeries.coeff d (t y) ≠ 0 → (d.sum fun j n => n • γ j) = 0 := by
  classical
  set ψ : MvPolynomial σ k →ₐ[k] MvPowerSeries σ k := MvPolynomial.coeToMvPowerSeries.algHom k
    with hψ
  obtain ⟨hinj, f, hf, hsurj⟩ := D.cell
  have hε : counit (R := k) f ≠ 0 := by
    have h1 := hf.map (cellEval (k := k) (1 : Multiplicative X →* k) (0 : ι → k))
    rw [← AlgHom.comp_apply, ← toAlgHom_cellPoint] at h1
    have h2 := D.cellPt_one_zero (R := k)
    rw [cellPt] at h2
    rw [h2, Points.toAlgHom_one_apply] at h1
    simpa using h1.ne_zero
  have hunit : IsUnit ((pointsMap k H ψ z).toAlgHom f) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, Points.toAlgHom_pointsMap, AlgHom.comp_apply]
    have h1 := congrArg (fun g => Points.toAlgHom g f) h0
    rw [Points.toAlgHom_pointsMap, AlgHom.comp_apply, Points.toAlgHom_one_apply] at h1
    have h2 : ∀ p : MvPolynomial σ k,
        MvPowerSeries.constantCoeff (ψ p) = MvPolynomial.aeval (0 : σ → k) p := fun p => by
      rw [hψ, MvPolynomial.coeToMvPowerSeries.algHom_apply, MvPolynomial.aeval_zero]
      simp [MvPolynomial.constantCoeff_eq, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
        MvPolynomial.coeff_coe]
    rw [h2, h1]
    simpa using hε
  obtain ⟨t, a, hta⟩ := exists_cellPoint_eq hinj hf hsurj (pointsMap k H ψ z) hunit
  refine ⟨t, a, hta.symm, ?_⟩
  have key : ∀ s : Multiplicative X →* k,
      (∀ i, MvPowerSeries.C (s (ofAdd (D.P.root i))) * a i =
        MvPowerSeries.rescale (fun j => s (ofAdd (γ j))) (a i)) ∧
      ∀ y, t y = MvPowerSeries.rescale (fun j => s (ofAdd (γ j))) (t y) := by
    intro s
    let R' : MvPowerSeries σ k →ₐ[k] MvPowerSeries σ k :=
      { MvPowerSeries.rescale (fun j => s (ofAdd (γ j))) with
        commutes' := fun r => by
          ext d
          simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
            MonoidHom.coe_coe, MvPowerSeries.coeff_rescale, MvPowerSeries.algebraMap_apply,
            Algebra.algebraMap_self, RingHom.id_apply, MvPowerSeries.coeff_C]
          split_ifs with h <;> simp [h] }
    have hR' : R'.comp ψ = ψ.comp (rescalePoly γ s) := by
      refine MvPolynomial.algHom_ext fun j => ?_
      ext d
      simp only [AlgHom.comp_apply, rescalePoly, MvPolynomial.aeval_X, map_mul, hψ,
        MvPolynomial.coeToMvPowerSeries.algHom_apply, R', AlgHom.coe_mk,
        MvPowerSeries.coeff_rescale]
      simp [MvPolynomial.coe_X, MvPolynomial.coe_C, MvPowerSeries.coeff_X,
        MvPowerSeries.coeff_C_mul]
      split_ifs with h <;> simp [h]
    have e1 := congrArg (pointsMap k H ψ) (heq s)
    rw [map_mul, map_mul, map_inv, map_tor] at e1
    have e2 : pointsMap k H ψ (pointsMap k H (rescalePoly γ s) z) =
        pointsMap k H R' (pointsMap k H ψ z) := by
      rw [pointsMap_pointsMap, pointsMap_pointsMap, hR']
    have e3 := (congrArg (fun g => D.tor ((ψ : MvPolynomial σ k →* MvPowerSeries σ k).comp
        ((Algebra.ofId k (MvPolynomial σ k) : k →* MvPolynomial σ k).comp s)) * g *
        (D.tor ((ψ : MvPolynomial σ k →* MvPowerSeries σ k).comp
          ((Algebra.ofId k (MvPolynomial σ k) : k →* MvPolynomial σ k).comp s)))⁻¹) hta)
    change _ = _ at e3
    rw [← cellPt] at hta e3
    simp only [tor_cellPt] at e3
    have e4 := (e3.trans e1).trans (e2.trans (by rw [← hta, map_cellPt]))
    obtain ⟨ht, ha⟩ := D.cellPoint_inj e4
    refine ⟨fun i => ?_, fun y => DFunLike.congr_fun ht y⟩
    have := congr_fun ha i
    simpa [hψ, MvPolynomial.coeToMvPowerSeries.algHom_apply, Algebra.ofId_apply,
      MvPowerSeries.algebraMap_apply, R'] using this
  have sep : ∀ p q : X, (∀ s : Multiplicative X →* k, s (ofAdd p) = s (ofAdd q)) → p = q := by
    intro p q h
    by_contra hne
    have := eq_zero_of_forall_lift (K := k) hsep
      (c := AddMonoidAlgebra.single p 1 - AddMonoidAlgebra.single q 1)
      (fun s => by simp [h s])
    rw [sub_eq_zero] at this
    exact hne (Finsupp.single_left_injective one_ne_zero
      (congrArg AddMonoidAlgebra.coeff this))
  have hprod : ∀ (s : Multiplicative X →* k) (d : σ →₀ ℕ),
      (d.prod fun j n => s (ofAdd (γ j)) ^ n) = s (ofAdd (d.sum fun j n => n • γ j)) := by
    intro s d
    simp [Finsupp.prod, Finsupp.sum, ofAdd_sum, map_prod, ofAdd_nsmul, map_pow]
  refine ⟨fun i d hd => sep _ _ fun s => ?_, fun y d hd => (sep _ _ fun s => ?_).symm⟩
  · have h1 := congrArg (MvPowerSeries.coeff d) ((key s).1 i)
    rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_rescale, hprod] at h1
    exact mul_right_cancel₀ hd h1
  · have h1 := congrArg (MvPowerSeries.coeff d) ((key s).2 y)
    rw [MvPowerSeries.coeff_rescale, hprod] at h1
    rw [ofAdd_zero, map_one]
    exact (mul_eq_right₀ hd).1 h1.symm |>.symm

end Monomial

end CellDatum

end HopfAlgebra
