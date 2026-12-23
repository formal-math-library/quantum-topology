/-
Bounds on the minors in given columns as closed conditions on loops.
-/
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.LoopCondition
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.Triangular
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Bounds on minors in given columns

For a weight representation, a bound below on the degrees of the minors of `g⁻¹` in given columns
is a closed condition on loops, unchanged by arcs on the right.  For the columns of the weights in
an upper half space of a dominant coweight it reads, on `N(k((t))) t^ν G(k⟦t⟧)`, as an upper
bound on the sum of the values of those weights at `ν`.

## Main results

* `HopfAlgebra.WeightRep.isClosedLoopCondition_hasColumnBound`: such a bound is a closed condition.
* `HopfAlgebra.WeightRep.hasColumnBound_iff`: its loops in the semi-infinite orbits.
-/

noncomputable section

open CategoryTheory
open Multiplicative (ofAdd)
open AlgebraicGeometry (LoopGroup ArcGroup loopBaseChange IsClosedLoopCondition loopQuotientPoint
  loopQuotient IsClosedSubfunctor)
open scoped Matrix

universe u v w

/-- A minor of a product is a combination of minors of the second factor in the same columns. -/
theorem Matrix.det_submatrix_mul {A l p q m : Type*} [CommRing A] [Fintype m] [DecidableEq m]
    [Fintype p] [DecidableEq p] (M : Matrix l p A) (N : Matrix p q A) (J : m → l) (s : m → q) :
    ((M * N).submatrix J s).det =
      ∑ K : m → p, (∏ a, M (J a) (K a)) * (N.submatrix K s).det := by
  have h : (M * N).submatrix J s = fun a => ∑ i, M (J a) i • fun b => N i (s b) := by
    ext a b
    simp [Matrix.mul_apply]
  rw [h]
  change (Matrix.detRowAlternating (R := A) (n := m)).toMultilinearMap _ = _
  rw [MultilinearMap.map_sum]
  exact Finset.sum_congr rfl fun K _ => by rw [MultilinearMap.map_smul_univ, smul_eq_mul]; rfl

namespace HopfAlgebra.WeightRep

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {X : Type*}
  [AddCommGroup X] {T : H →ₐc[k] AddMonoidAlgebra k X} {n : ℕ} (V : WeightRep T n)
  {m : Type v} [Fintype m] [DecidableEq m]

/-- The minors of `g⁻¹` in the columns `s` have no coefficient below degree `e`. -/
def HasColumnBound (s : m → Fin n) (e : ℤ) (R : CommAlgCat.{u} k) (g : LoopGroup k H R) : Prop :=
  ∀ (J : m → Fin n) (d : ℤ), d < e → ((V.mat g⁻¹).submatrix J s).det.coeff d = 0

/-- A bound on column minors is a closed condition. -/
theorem isClosedLoopCondition_hasColumnBound (s : m → Fin n) (e : ℤ) :
    IsClosedLoopCondition (V.HasColumnBound s e) := by
  intro R g
  refine ⟨Ideal.span {a : R | ∃ J : m → Fin n, ∃ d < e,
    ((V.mat g⁻¹).submatrix J s).det.coeff d = a}, fun S φ => ?_⟩
  have key : ∀ (J : m → Fin n) (d : ℤ),
      ((V.mat (loopBaseChange φ g)⁻¹).submatrix J s).det.coeff d =
        φ.hom (((V.mat g⁻¹).submatrix J s).det.coeff d) := by
    intro J d
    rw [← map_inv, ← LaurentSeries.coeff_mapCoeffAlgHom, AlgHom.map_det]
    rfl
  simp only [HasColumnBound, key]
  constructor
  · intro h a ha
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨J, d, hd, rfl⟩ := ha
      exact h J d hd
    | zero => exact map_zero φ.hom
    | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | smul r a _ ha => rw [smul_eq_mul, map_mul, ha, mul_zero]
  · exact fun h J d hd => h _ (Ideal.subset_span ⟨J, d, hd, rfl⟩)

/-- A bound on column minors is unchanged by arcs on the right. -/
theorem hasColumnBound_mul_arc (s : m → Fin n) (e : ℤ) (R : CommAlgCat.{u} k)
    (g : LoopGroup k H R) (a : ArcGroup k H R) (hg : V.HasColumnBound s e R g) :
    V.HasColumnBound s e R (g * ArcGroup.toLoopGroup k H R a) := by
  intro J d hd
  rw [mul_inv_rev, ← map_inv, mat_mul, Matrix.det_submatrix_mul, HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun K _ => ?_
  have hf : ∏ i, V.mat (ArcGroup.toLoopGroup k H R a⁻¹) (J i) (K i) =
      LaurentSeries.ofPowerSeriesAlgHom k R (∏ i, V.mat a⁻¹ (J i) (K i)) := by
    rw [map_prod]
    rfl
  rw [hf, HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ij hij => ?_
  obtain ⟨h₁, -, hsum⟩ := Finset.mem_antidiagonal.1 hij
  rcases lt_or_ge ij.1 0 with h | h
  · refine absurd ?_ (HahnSeries.mem_support _ _ |>.1 h₁)
    exact (PowerSeries.coeff_coe _ ij.1).trans (if_pos h)
  · rw [hg K ij.2 (by omega), mul_zero]

section Orbit

variable {ι : Type v} {X : Type u} {Y : Type w} [AddCommGroup X] [AddCommGroup Y]
  {D : CellDatum k H ι X Y} (V : WeightRep D.torus n) (b : D.P.Base)
  [Finite ι] [D.P.IsReduced] [NeZero (2 : k)]

/-- The semi-infinite orbits on which the minors in the columns of the weights `≥ c` at a
dominant coweight are bounded. -/
theorem hasColumnBound_iff {y ν : Y} (hy : b.IsDominantCoweight y) (c e : ℤ)
    {u : LoopGroup k H k} (hu : u ∈ D.loopUnipotent b) (a : ArcGroup k H k) :
    V.HasColumnBound (fun l : {l // c ≤ V.exps y l} => l.1) e (CommAlgCat.of k k)
        (u * D.tpow (ofAdd ν) * ArcGroup.toLoopGroup k H k a) ↔
      ∑ l with c ≤ V.exps y l, V.exps ν l ≤ -e := by
  classical
  set s : {l // c ≤ V.exps y l} → Fin n := fun l => l.1
  have harc : ∀ g : LoopGroup k H k, V.HasColumnBound s e (CommAlgCat.of k k)
      (g * ArcGroup.toLoopGroup k H k a) ↔ V.HasColumnBound s e (CommAlgCat.of k k) g := fun g =>
    ⟨fun h => by simpa [mul_assoc, ← map_mul] using
        V.hasColumnBound_mul_arc s e (CommAlgCat.of k k) _ a⁻¹ h,
      V.hasColumnBound_mul_arc s e (CommAlgCat.of k k) g a⟩
  rw [harc]
  obtain ⟨r, hr⟩ := b.exists_forall_root'_pos
  set U := V.mat u⁻¹
  have hU := (V.isUnitriangular_mat b hu).2
  -- the square block of `U` has determinant one
  set M : Matrix {l // c ≤ V.exps y l} {l // c ≤ V.exps y l} (LaurentSeries k) :=
    U.submatrix s s with hM
  have htri : M.BlockTriangular fun l => -V.exps r l.1 := fun i j hij => by
    by_contra hne
    rcases hU.1 i.1 j.1 hne with h | h
    · rw [Subtype.ext h] at hij
      exact lt_irrefl _ hij
    · have := h.2 r hr
      simp only at hij
      omega
  have hdet : M.det = 1 := by
    rw [htri.det]
    refine Finset.prod_eq_one fun q _ => ?_
    rw [show M.toSquareBlock (fun l => -V.exps r l.1) q = 1 from ?_, Matrix.det_one]
    refine Matrix.ext fun i j => ?_
    rcases eq_or_ne i j with rfl | hij
    · simpa [Matrix.toSquareBlock_def, hM] using hU.2 _
    · rw [Matrix.one_apply_ne hij]
      by_contra hne
      rcases hU.1 i.1.1 j.1.1 hne with h | h
      · exact hij (Subtype.ext (Subtype.ext h))
      · have := h.2 r hr
        have hi : -V.exps r i.1.1 = q := i.2
        have hj : -V.exps r j.1.1 = q := j.2
        omega
  -- the minors of `t^(-ν) U`
  have hinv : V.mat (u * D.tpow (ofAdd ν))⁻¹ =
      Matrix.diagonal (fun l => HahnSeries.single (-V.exps ν l) (1 : k)) * U := by
    rw [mul_inv_rev, ← map_inv, ← ofAdd_neg, mat_mul, mat_tpow]
    exact congrArg (fun f => Matrix.diagonal (fun l => HahnSeries.single (f l) (1 : k)) * U)
      (funext fun l => show V.exps (-ν) l = -V.exps ν l from map_neg _ _)
  have hminor : ∀ J : {l // c ≤ V.exps y l} → Fin n,
      ((V.mat (u * D.tpow (ofAdd ν))⁻¹).submatrix J s).det =
        (∏ i, HahnSeries.single (-V.exps ν (J i)) (1 : k)) * (U.submatrix J s).det := fun J => by
    rw [hinv, ← Matrix.det_mul_column]
    exact congrArg Matrix.det (Matrix.ext fun i j => by simp [Matrix.diagonal_mul])
  have hsingle : ∏ i : {l // c ≤ V.exps y l}, HahnSeries.single (-V.exps ν (s i)) (1 : k) =
      HahnSeries.single (-∑ l with c ≤ V.exps y l, V.exps ν l) 1 := by
    have h : ∀ t : Finset (Fin n), ∏ l ∈ t, HahnSeries.single (-V.exps ν l) (1 : k) =
        HahnSeries.single (-∑ l ∈ t, V.exps ν l) 1 := fun t => by
      induction t using Finset.induction_on with
      | empty => simp
      | insert q t hq ih =>
        rw [Finset.prod_insert hq, ih, Finset.sum_insert hq, HahnSeries.single_mul_single, mul_one,
          neg_add]
    rw [← h]
    exact (Finset.prod_subtype (Finset.univ.filter fun l => c ≤ V.exps y l) (fun l => by simp)
      fun l => HahnSeries.single (-V.exps ν l) (1 : k)).symm
  constructor
  · intro hb
    by_contra hlt
    have h := hb s (-∑ l with c ≤ V.exps y l, V.exps ν l) (by omega)
    rw [hminor, hsingle, ← hM, hdet, mul_one, HahnSeries.coeff_single_same] at h
    exact one_ne_zero h
  · intro hle J d hd
    rw [hminor]
    by_cases hJ : ∀ i, c ≤ V.exps y (J i)
    · set J' : {l // c ≤ V.exps y l} → {l // c ≤ V.exps y l} := fun i => ⟨J i, hJ i⟩
      have hJ' : U.submatrix J s = M.submatrix J' id := rfl
      rw [hJ']
      by_cases hinj : Function.Injective J'
      · let σ : Equiv.Perm {l // c ≤ V.exps y l} :=
          Equiv.ofBijective J' (Finite.injective_iff_bijective.1 hinj)
        have h1 : ∏ i, HahnSeries.single (-V.exps ν (J i)) (1 : k) =
            HahnSeries.single (-∑ l with c ≤ V.exps y l, V.exps ν l) 1 := by
          rw [← hsingle]
          exact Equiv.prod_comp σ fun i => HahnSeries.single (-V.exps ν (s i)) (1 : k)
        rw [h1, show J' = σ from rfl, Matrix.det_permute, hdet, mul_one,
          HahnSeries.coeff_single_mul, one_mul]
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
        · simp only [h, Units.val_one, Int.cast_one, HahnSeries.coeff_one]
          exact if_neg (by omega)
        · simp only [h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
            HahnSeries.coeff_neg, HahnSeries.coeff_one, neg_eq_zero]
          exact if_neg (by omega)
      · obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.1 hinj
        rw [Matrix.det_zero_of_row_eq hne (funext fun q => by simp [hij]), mul_zero]
        rfl
    · obtain ⟨i, hi⟩ := not_forall.1 hJ
      rw [Matrix.det_eq_zero_of_row_eq_zero i fun q => ?_, mul_zero]
      · rfl
      by_contra hne
      rcases hU.1 (J i) (s q) hne with h | h
      · exact hi (h ▸ q.2)
      · have h1 := b.toLinearMap_nonneg hy h.1
        have h2 : c ≤ D.P.toLinearMap (V.χ (s q)) y := q.2
        simp only [map_sub, LinearMap.sub_apply] at h1
        exact hi (show c ≤ D.P.toLinearMap (V.χ (J i)) y by omega)

end Orbit

end HopfAlgebra.WeightRep
