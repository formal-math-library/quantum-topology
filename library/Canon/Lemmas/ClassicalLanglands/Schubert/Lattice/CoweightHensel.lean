/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.TangentMatrix
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.RingHom

/-!
# Hensel's lemma for the centraliser of a coweight

A tangent vector of a reductive group over `K⟦X⟧` whose value at zero is `s + N`, with `s` regular
on the roots that do not vanish at a coweight `l`, is conjugate to one that commutes with `l`.

## Main results

* `Matrix.apply_eq_zero_of_commute_diagonal_add`: what commutes with `s + N` commutes with `s`.
* `HopfAlgebra.WeightRep.exists_commutator_eq`: the commutator with `s + N` is onto the vectors that
  move `l`.
* `HopfAlgebra.exists_tangentAdjoint_commute`: Hensel's lemma.
-/

noncomputable section

open TrivSqZeroExt Matrix
open scoped PowerSeries

universe u

/-- **Jordan decomposition of commutators.** A matrix that commutes with the sum of a diagonal
matrix and a nilpotent one that commutes with it commutes with the diagonal matrix. -/
theorem Matrix.apply_eq_zero_of_commute_diagonal_add {K m : Type*} [Field K] [Fintype m]
    [DecidableEq m] {d : m → K} {N Z : Matrix m m K} (hN : IsNilpotent N)
    (hd : ∀ i j, d i ≠ d j → N i j = 0) (hZ : Z * (diagonal d + N) = (diagonal d + N) * Z) {i j : m}
    (hij : d i ≠ d j) : Z i j = 0 := by
  obtain ⟨r, hr⟩ : IsNilpotent (LinearMap.mulLeft K N - LinearMap.mulRight K N) :=
    (LinearMap.commute_mulLeft_right N N).isNilpotent_sub
      ((LinearMap.isNilpotent_mulLeft_iff K N).2 hN)
      ((LinearMap.isNilpotent_mulRight_iff K N).2 hN)
  have key (t : ℕ) : ((LinearMap.mulLeft K N - LinearMap.mulRight K N) ^ t) Z =
      Matrix.of fun i j ↦ (d j - d i) ^ t * Z i j := by
    induction t with
    | zero => ext; simp
    | succ t ih =>
      rw [pow_succ', Module.End.mul_apply, ih, LinearMap.sub_apply,
        LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
      ext i j
      have h := congrFun (congrFun hZ i) j
      rw [mul_add, add_mul, add_apply, add_apply, mul_diagonal, diagonal_mul] at h
      have h1 : (N * Matrix.of fun i j ↦ (d j - d i) ^ t * Z i j) i j =
          (d j - d i) ^ t * (N * Z) i j := by
        rw [mul_apply, mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        by_cases hp : d i = d p
        · rw [of_apply, hp]; ring
        · rw [hd i p hp]; ring
      have h2 : ((Matrix.of fun i j ↦ (d j - d i) ^ t * Z i j) * N) i j =
          (d j - d i) ^ t * (Z * N) i j := by
        rw [mul_apply, mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        by_cases hp : d p = d j
        · rw [of_apply, hp]; ring
        · rw [hd p j hp]; ring
      rw [sub_apply, h1, h2, of_apply, pow_succ]
      linear_combination -(d j - d i) ^ t * h
  have h := congrFun (congrFun (key r) i) j
  rw [hr] at h
  simpa [sub_eq_zero, hij.symm] using h

namespace HopfAlgebra

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {K : Type u} [Field K]
  [Algebra k K]

/-- The constant term of power series, over `k`. -/
def constantAlgHom (k K : Type*) [CommRing k] [CommRing K] [Algebra k K] : K⟦X⟧ →ₐ[k] K :=
  { PowerSeries.constantCoeff (R := K) with
    commutes' := fun c ↦ by simp [PowerSeries.algebraMap_apply] }

/-- Points over power series whose coefficients agree to order `m`. -/
theorem forall_X_pow_dvd_sub_iff {m : ℕ} {g g' : Points k H K⟦X⟧} :
    (∀ a, PowerSeries.X ^ m ∣ g.toAlgHom a - g'.toAlgHom a) ↔
      pointsMap k H (Ideal.Quotient.mkₐ k (Ideal.span {(PowerSeries.X : K⟦X⟧) ^ m})) g =
        pointsMap k H (Ideal.Quotient.mkₐ k _) g' := by
  refine ⟨fun h ↦ Points.toAlgHom_injective (AlgHom.ext fun a ↦ Ideal.Quotient.eq.2
    (Ideal.mem_span_singleton.2 (h a))), fun h a ↦ Ideal.mem_span_singleton.1
      (Ideal.Quotient.eq.1 (congrArg (fun p ↦ p.toAlgHom a) h))⟩

/-- A sequence of points over power series whose coefficients become constant has a limit. -/
theorem exists_forall_X_pow_dvd_sub (c : ℕ → Points k H K⟦X⟧)
    (hc : ∀ m a, PowerSeries.X ^ m ∣ (c (m + 1)).toAlgHom a - (c m).toAlgHom a) :
    ∃ c' : Points k H K⟦X⟧, ∀ m a, PowerSeries.X ^ m ∣ c'.toAlgHom a - (c m).toAlgHom a := by
  let I := Ideal.span {(PowerSeries.X : K⟦X⟧)}
  have hI {m : ℕ} {x y : K⟦X⟧} : Ideal.Quotient.mk (I ^ m) x = Ideal.Quotient.mk (I ^ m) y ↔
      PowerSeries.X ^ m ∣ x - y := by
    rw [Ideal.Quotient.eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  let f (m : ℕ) : H →ₐ[k] K⟦X⟧ ⧸ I ^ m := (Ideal.Quotient.mkₐ k (I ^ m)).comp (c m).toAlgHom
  have hf {m n : ℕ} (hle : m ≤ n) :
      (Ideal.Quotient.factorₐ k (Ideal.pow_le_pow_right hle)).comp (f n) = f m := by
    refine AlgHom.ext fun a ↦ hI.2 ?_
    induction n, hle using Nat.le_induction with
    | base => rw [sub_self]; exact dvd_zero _
    | succ n hle ih =>
      rw [← sub_add_sub_cancel _ ((c n).toAlgHom a)]
      exact dvd_add ((pow_dvd_pow _ hle).trans (hc n a)) ih
  refine ⟨Points.ofAlgHom k H (IsAdicComplete.liftAlgHom I f hf), fun m a ↦ hI.1 ?_⟩
  rw [Points.toAlgHom_ofAlgHom]
  exact IsAdicComplete.mk_liftAlgHom I f hf m a

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y)

/-- Combinations of root vectors have exponentials, to a given order. -/
theorem CellDatum.exists_forall_X_pow_dvd [Fintype ι] (a : ι → K) {m : ℕ} (hm : m ≠ 0) :
    ∃ g : Points k H K⟦X⟧, ∀ h, PowerSeries.X ^ (m + 1) ∣ g.toAlgHom h -
      (algebraMap k K⟦X⟧ (Coalgebra.counit h) + PowerSeries.C
        (((∑ i, a i • (D.isRootHom i).rootTangent K : tangentSpace k H K) : H →ₗ[k] K) h) *
          PowerSeries.X ^ m) := by
  let I := Ideal.span {(PowerSeries.X : K⟦X⟧) ^ (m + 1)}
  have hI {x y : K⟦X⟧} : Ideal.Quotient.mk I x = Ideal.Quotient.mk I y ↔
      PowerSeries.X ^ (m + 1) ∣ x - y := by
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  let e : DualNumber K →ₐ[k] K⟦X⟧ ⧸ I :=
    DualNumber.lift ⟨((Ideal.Quotient.mkₐ k I).comp (IsScalarTower.toAlgHom k K K⟦X⟧),
      Ideal.Quotient.mk I (PowerSeries.X ^ m)), by
        rw [← map_mul, ← pow_add, ← map_zero (Ideal.Quotient.mk I), hI, sub_zero]
        exact pow_dvd_pow _ (by omega), fun _ ↦ Commute.all _ _⟩
  have he (x : DualNumber K) : e x =
      Ideal.Quotient.mk I (PowerSeries.C x.fst + PowerSeries.C x.snd * PowerSeries.X ^ m) := by
    rw [map_add, map_mul]
    exact DualNumber.lift_apply_apply _ x
  obtain ⟨g, hg⟩ := Finset.sum_induction (fun i ↦ a i • (D.isRootHom i).rootTangent K)
    (fun u ↦ ∃ g : Points k H K⟦X⟧, pointsMap k H (Ideal.Quotient.mkₐ k I) g =
      pointsMap k H e (tangentPoint u))
    (by
      rintro u v ⟨g, hg⟩ ⟨g', hg'⟩
      exact ⟨g * g', by rw [map_mul, hg, hg', tangentPoint_add, map_mul]⟩)
    ⟨1, by rw [map_one, tangentPoint_zero, map_one]⟩ (s := Finset.univ) fun i _ ↦ by
      refine ⟨D.x i (PowerSeries.C (a i) * PowerSeries.X ^ m), ?_⟩
      rw [(D.isRootHom i).tangentPoint_smul_rootTangent, D.map_x, pointsMap_rootPoint, CellDatum.x,
        he, fst_inr, snd_inr, map_zero, zero_add]
      rfl
  refine ⟨g, fun h ↦ hI.1 ?_⟩
  have h1 := congrArg (fun p ↦ p.toAlgHom h) hg
  simp only [Points.toAlgHom_pointsMap, toAlgHom_tangentPoint] at h1
  refine h1.trans ((he (tangentAlgHom _ h)).trans ?_)
  rw [fst_tangentAlgHom, snd_tangentAlgHom, PowerSeries.algebraMap_apply]

section Commutator

variable {D : CellDatum k H ι X Y} {n : ℕ} (V : WeightRep D.torus n) [NeZero (2 : k)] [Finite ι]
  {s : X →+ K} {l : Y} (hl : ∀ i, D.P.root' i l ≠ 0 → s (D.P.root i) ≠ 0)

include hl

/-- Entries of tangent vectors between weights that `l` distinguishes and `s` does not vanish. -/
theorem WeightRep.tangentMat_apply_eq_zero (u : tangentSpace k H K) {p q : Fin n}
    (hpq : V.exps l p ≠ V.exps l q) (hs : s (V.χ p) = s (V.χ q)) : V.tangentMat u p q = 0 := by
  have := Fintype.ofFinite ι
  obtain ⟨a, ha, hm⟩ := V.exists_sum_rootTangent_eq l u
  have h := hm p q
  rw [if_neg hpq, map_sum, Matrix.sum_apply] at h
  rw [← h]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [map_smul, Matrix.smul_apply, smul_eq_mul]
  by_contra h0
  have h1 := V.sub_eq_root_of_tangentMat_ne_zero (right_ne_zero_of_mul h0)
  refine hl i (fun h2 ↦ left_ne_zero_of_mul h0 (ha i h2)) ?_
  rw [← h1, map_sub, hs, sub_self]

variable {v : tangentSpace k H K} {N : Matrix (Fin n) (Fin n) K}
  (hv : V.tangentMat v = diagonal (fun i ↦ s (V.χ i)) + N)
  (hsN : ∀ i j, s (V.χ i) ≠ s (V.χ j) → N i j = 0)

include hv hsN

/-- A tangent vector `s + N` commutes with `l`. -/
theorem WeightRep.tangentMat_apply_eq_zero_of_eq_add {p q : Fin n}
    (hpq : V.exps l p ≠ V.exps l q) : V.tangentMat v p q = 0 := by
  by_cases hs : s (V.χ p) = s (V.χ q)
  · exact V.tangentMat_apply_eq_zero hl v hpq hs
  · rw [hv, Matrix.add_apply, Matrix.diagonal_apply_ne _ (fun h ↦ hpq (by rw [h])), hsN p q hs,
      add_zero]

/-- The commutator with a vector `s + N`, with `s` not zero on the roots that do not vanish at `l`,
takes every value on the vectors that move `l`. -/
theorem WeightRep.exists_commutator_eq [Fintype ι] (hN : IsNilpotent N) (w : tangentSpace k H K) :
    ∃ a : ι → K, ∀ p q, V.exps l p ≠ V.exps l q →
      (V.tangentMat (∑ i, a i • (D.isRootHom i).rootTangent K) * V.tangentMat v -
        V.tangentMat v * V.tangentMat (∑ i, a i • (D.isRootHom i).rootTangent K)) p q =
          V.tangentMat w p q := by
  classical
  -- the vectors that move `l`
  let M : Submodule K (Matrix (Fin n) (Fin n) K) := LinearMap.range V.tangentMat ⊓
    { carrier := {A | ∀ p q, V.exps l p = V.exps l q → A p q = 0}
      zero_mem' := fun _ _ _ ↦ rfl
      add_mem' := fun {A B} hA hB p q h ↦ by
        rw [Matrix.add_apply, hA p q h, hB p q h, add_zero]
      smul_mem' := fun c A hA p q h ↦ by rw [Matrix.smul_apply, hA p q h, smul_zero] }
  have hM (u : tangentSpace k H K) : ∃ a : ι → K,
      V.tangentMat (∑ i, a i • (D.isRootHom i).rootTangent K) ∈ M ∧ ∀ p q,
        V.tangentMat (∑ i, a i • (D.isRootHom i).rootTangent K) p q =
          if V.exps l p = V.exps l q then 0 else V.tangentMat u p q := by
    obtain ⟨a, -, hm⟩ := V.exists_sum_rootTangent_eq l u
    exact ⟨a, ⟨⟨_, rfl⟩, fun p q h ↦ by rw [hm, if_pos h]⟩, hm⟩
  let ad : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
    LinearMap.mulRight K (V.tangentMat v) - LinearMap.mulLeft K (V.tangentMat v)
  have had : ∀ A ∈ M, ad A ∈ M := by
    rintro _ ⟨⟨u, rfl⟩, hu⟩
    refine ⟨V.exists_tangentMat_eq_commutator u v, fun p q hpq ↦ ?_⟩
    have h1 : (V.tangentMat u * V.tangentMat v) p q = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases hr : V.exps l r = V.exps l q
      · exact mul_eq_zero_of_left (hu p r (hpq.trans hr.symm)) _
      · exact mul_eq_zero_of_right _ (V.tangentMat_apply_eq_zero_of_eq_add hl hv hsN hr)
    have h2 : (V.tangentMat v * V.tangentMat u) p q = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases hr : V.exps l p = V.exps l r
      · exact mul_eq_zero_of_right _ (hu r q (hr.symm.trans hpq))
      · exact mul_eq_zero_of_left (V.tangentMat_apply_eq_zero_of_eq_add hl hv hsN hr) _
    exact (congrArg₂ (· - ·) h1 h2).trans (sub_zero 0)
  have hinj : Function.Injective (ad.restrict had) := by
    refine (injective_iff_map_eq_zero _).2 ?_
    rintro ⟨_, ⟨u, rfl⟩, hu⟩ h
    refine Subtype.ext (Matrix.ext fun p q ↦ ?_)
    by_cases hpq : V.exps l p = V.exps l q
    · exact hu p q hpq
    · by_cases hs : s (V.χ p) = s (V.χ q)
      · exact V.tangentMat_apply_eq_zero hl u hpq hs
      · refine apply_eq_zero_of_commute_diagonal_add hN hsN ?_ hs
        rw [← hv]
        exact sub_eq_zero.1 (congrArg Subtype.val h)
  obtain ⟨b, hb, hb'⟩ := hM w
  obtain ⟨⟨A, ⟨u, rfl⟩, hA⟩, hA'⟩ := LinearMap.injective_iff_surjective.1 hinj ⟨_, hb⟩
  obtain ⟨a, -, ha⟩ := hM u
  have hau : V.tangentMat (∑ i, a i • (D.isRootHom i).rootTangent K) = V.tangentMat u := by
    ext p q
    rw [ha]
    split_ifs with h
    · exact (hA p q h).symm
    · rfl
  refine ⟨a, fun p q hpq ↦ ?_⟩
  rw [hau]
  exact (congrFun (congrFun (congrArg Subtype.val hA') p) q).trans ((hb' p q).trans (if_neg hpq))

end Commutator

variable {D} {n : ℕ} (V : WeightRep D.torus n)

/-- **Hensel's lemma for the centraliser of a coweight `l`.** A tangent vector over `K⟦X⟧` whose
value at zero is `s + N`, with `s` regular on the roots that do not vanish at `l`, is conjugate to
one that commutes with `l`. -/
theorem exists_tangentAdjoint_commute [Finite ι] [NeZero (2 : k)] {v : tangentSpace k H K⟦X⟧}
    {s : X →+ K} {N : Matrix (Fin n) (Fin n) K}
    (hv : V.tangentMat (tangentBaseChange (constantAlgHom k K) v) =
      diagonal (fun i ↦ s (V.χ i)) + N) (hN : IsNilpotent N)
    (hsN : ∀ i j, s (V.χ i) ≠ s (V.χ j) → N i j = 0) {l : Y}
    (hl : ∀ i, D.P.root' i l ≠ 0 → s (D.P.root i) ≠ 0) :
    ∃ c : Points k H K⟦X⟧, pointsMap k H (constantAlgHom k K) c = 1 ∧
      ∀ i j, V.exps l i ≠ V.exps l j → V.tangentMat (tangentAdjoint c v) i j = 0 := by
  have := Fintype.ofFinite ι
  let P (m : ℕ) (c : Points k H K⟦X⟧) : Prop := pointsMap k H (constantAlgHom k K) c = 1 ∧
    ∀ i j, V.exps l i ≠ V.exps l j → PowerSeries.X ^ (m + 1) ∣ V.tangentMat (tangentAdjoint c v) i j
  have hconst {c : Points k H K⟦X⟧} (hc : pointsMap k H (constantAlgHom k K) c = 1) (i j : Fin n) :
      PowerSeries.constantCoeff (V.tangentMat (tangentAdjoint c v) i j) =
        V.tangentMat (tangentBaseChange (constantAlgHom k K) v) i j := by
    have h := tangentMap_tangentAdjoint (constantAlgHom k K) c v
    rw [hc, tangentAdjoint_one, LinearMap.id_apply] at h
    rw [← h]
    rfl
  have h0 : P 0 1 := by
    refine ⟨map_one _, fun i j hij ↦ ?_⟩
    rw [zero_add, pow_one, PowerSeries.X_dvd_iff, hconst (map_one _)]
    exact V.tangentMat_apply_eq_zero_of_eq_add hl hv hsN hij
  have hstep (m : ℕ) (c : Points k H K⟦X⟧) (hc : P m c) :
      ∃ c', P (m + 1) c' ∧ ∀ h, PowerSeries.X ^ m ∣ c'.toAlgHom h - c.toAlgHom h := by
    obtain ⟨hc1, hc2⟩ := hc
    let w : tangentSpace k H K := ⟨_, comp_mem_tangentSpace
      ((PowerSeries.coeff (R := K) (m + 1)).restrictScalars k) (tangentAdjoint c v)⟩
    obtain ⟨a, ha⟩ := V.exists_commutator_eq hl hv hsN hN (-w)
    obtain ⟨g, hg⟩ := D.exists_forall_X_pow_dvd a m.succ_ne_zero
    set A := V.tangentMat (∑ i, a i • (D.isRootHom i).rootTangent K) with hA
    have hg1 : pointsMap k H (constantAlgHom k K) g = 1 := by
      refine Points.toAlgHom_injective (AlgHom.ext fun h ↦ ?_)
      have h1 := PowerSeries.X_dvd_iff.1 ((dvd_pow_self _ (m + 1).succ_ne_zero).trans (hg h))
      rw [map_sub, map_add, map_mul, map_pow, PowerSeries.constantCoeff_X,
        zero_pow m.succ_ne_zero, mul_zero, add_zero, sub_eq_zero, PowerSeries.algebraMap_apply,
        PowerSeries.constantCoeff_C] at h1
      exact h1
    refine ⟨g * c, ⟨by rw [map_mul, hg1, hc1, one_mul], fun p q hpq ↦ ?_⟩, fun h ↦ ?_⟩
    · choose E hE using fun p q ↦ hg (V.c p q)
      have hG : V.mat g = 1 + (PowerSeries.X : K⟦X⟧) ^ (m + 1) • A.map PowerSeries.C +
          (PowerSeries.X : K⟦X⟧) ^ (m + 2) • Matrix.of E := by
        ext1 p q
        have h1 := sub_eq_iff_eq_add'.1 (hE p q)
        rw [V.isComatrix.2] at h1
        refine h1.trans ?_
        rw [Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
          Matrix.map_apply, smul_eq_mul, smul_eq_mul, Matrix.of_apply, Matrix.one_apply]
        congr 2
        · split_ifs <;> simp
        · exact mul_comm _ _
      have hU : V.tangentMat (tangentAdjoint (g * c) v) * V.mat g =
          V.mat g * V.tangentMat (tangentAdjoint c v) := by
        rw [tangentAdjoint_mul, LinearMap.comp_apply, V.tangentMat_tangentAdjoint,
          Matrix.mul_assoc, V.mat_inv_mul, Matrix.mul_one]
      have hmap {c : Points k H K⟦X⟧} (hc : pointsMap k H (constantAlgHom k K) c = 1) :
          (V.tangentMat (tangentAdjoint c v)).map PowerSeries.constantCoeff =
            V.tangentMat (tangentBaseChange (constantAlgHom k K) v) := Matrix.ext (hconst hc)
      have hAC : (A.map (PowerSeries.C (R := K))).map PowerSeries.constantCoeff = A :=
        Matrix.ext fun _ _ ↦ PowerSeries.constantCoeff_C _
      have h1 : PowerSeries.constantCoeff
          ((A.map PowerSeries.C * V.tangentMat (tangentAdjoint c v) -
            V.tangentMat (tangentAdjoint (g * c) v) * A.map PowerSeries.C) p q) =
            -PowerSeries.coeff (m + 1) (V.tangentMat (tangentAdjoint c v) p q) := by
        refine Eq.trans ?_ (ha p q hpq)
        rw [← Matrix.map_apply (f := PowerSeries.constantCoeff), Matrix.map_sub _ (map_sub _),
          Matrix.map_mul, Matrix.map_mul, hAC, hmap hc1, hmap (by rw [map_mul, hg1, hc1, one_mul])]
      obtain ⟨y, hy⟩ := hc2 p q hpq
      have h2 := congrFun (congrFun hU p) q
      rw [hG, mul_add, mul_add, add_mul, add_mul, mul_one, one_mul, Matrix.mul_smul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul] at h2
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h2
      rw [hy, PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
        PowerSeries.coeff_zero_eq_constantCoeff_apply] at h1
      obtain ⟨z, hz⟩ := PowerSeries.X_dvd_iff.2 (show PowerSeries.constantCoeff
        (y + (A.map PowerSeries.C * V.tangentMat (tangentAdjoint c v) -
          V.tangentMat (tangentAdjoint (g * c) v) * A.map PowerSeries.C) p q) = 0 by
            rw [map_add, h1, add_neg_cancel])
      rw [Matrix.sub_apply] at hz
      refine ⟨z + (Matrix.of E * V.tangentMat (tangentAdjoint c v)) p q -
        (V.tangentMat (tangentAdjoint (g * c) v) * Matrix.of E) p q, ?_⟩
      linear_combination h2 + hy + PowerSeries.X ^ (m + 1) * hz
    · refine forall_X_pow_dvd_sub_iff.2 ?_ h
      rw [map_mul, (forall_X_pow_dvd_sub_iff (g' := 1)).1 fun a ↦ ?_, map_one, one_mul]
      have h1 := (pow_dvd_pow _ (by omega : m ≤ m + 1 + 1)).trans (hg a)
      rw [← sub_sub] at h1
      exact (dvd_sub_left (dvd_mul_of_dvd_right (pow_dvd_pow _ m.le_succ) _)).1 h1
  choose! f hf hf' using hstep
  let c : ℕ → Points k H K⟦X⟧ := fun m ↦ Nat.rec 1 f m
  have hc (m : ℕ) : P m (c m) := by
    induction m with
    | zero => exact h0
    | succ m ih => exact hf m _ ih
  obtain ⟨c', hc'⟩ := exists_forall_X_pow_dvd_sub c fun m ↦ hf' m _ (hc m)
  refine ⟨c', ?_, fun i j hij ↦ ?_⟩
  · refine Points.toAlgHom_injective (AlgHom.ext fun a ↦ ?_)
    rw [← (hc 1).1]
    refine sub_eq_zero.1 ?_
    have h := PowerSeries.X_dvd_iff.1 ((pow_one PowerSeries.X).symm.dvd.trans (hc' 1 a))
    rwa [map_sub] at h
  · refine PowerSeries.ext fun m ↦ ?_
    have h1 := forall_X_pow_dvd_sub_iff.1 (hc' (m + 1))
    have h2 := tangentMap_tangentAdjoint
      (Ideal.Quotient.mkₐ k (Ideal.span {(PowerSeries.X : K⟦X⟧) ^ (m + 1)})) c' v
    rw [h1, ← tangentMap_tangentAdjoint] at h2
    have h3 := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1
      (congrArg (fun u ↦ V.tangentMat u i j) h2))
    have h4 := (pow_dvd_pow _ (m + 1).le_succ).trans ((hc (m + 1)).2 i j hij)
    exact PowerSeries.X_pow_dvd_iff.1 ((dvd_sub_left h4).1 h3) m m.lt_succ_self

end HopfAlgebra
