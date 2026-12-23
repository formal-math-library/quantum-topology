/-
Forms in the Plücker coordinates of loops as closed conditions.
-/
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.ColumnBound
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Plücker forms as closed conditions on loops

The window of the lattice of a loop `g` in the band of radius `N` is cut out by the polar
coefficients of `g⁻¹` on window vectors, so its Plücker coordinates are, up to a factor, the
maximal minors of the choices of `d` of these rows.  A multilinear form vanishes on all tuples of
such minors after every change of the algebra exactly along a closed condition, and this condition
is unchanged by arcs on the right.

## Main definitions

* `HopfAlgebra.WeightRep.IsPolarBand`: a band and a degree over any algebra.
* `HopfAlgebra.WeightRep.polarMinors`: the minors of polar rows.
* `Grassmannian.formEval`: multilinear forms in a tuple of vectors.

## Main results

* `HopfAlgebra.WeightRep.isClosedLoopCondition_formZeros`: forms give closed conditions.
* `HopfAlgebra.WeightRep.formZeros_mul_arc`: they are unchanged by arcs on the right.
-/

noncomputable section

open CategoryTheory
open AlgebraicGeometry (LoopGroup ArcGroup loopBaseChange IsClosedLoopCondition)

universe u v w

namespace AlgebraicGeometry

variable {k H : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H]

/-- The vanishing of natural functions of loops is a closed condition. -/
theorem isClosedLoopCondition_forall_eq_zero {ι : Type w}
    (f : ι → ∀ R : CommAlgCat.{u} k, LoopGroup k H R → R)
    (hf : ∀ i (R S : CommAlgCat.{u} k) (φ : R ⟶ S) (g : LoopGroup k H R),
      f i S (loopBaseChange φ g) = φ.hom (f i R g)) :
    IsClosedLoopCondition fun R g => ∀ i, f i R g = 0 := by
  intro R g
  refine ⟨Ideal.span (Set.range fun i => f i R g), fun S φ => ⟨fun h a ha => ?_, fun h i => ?_⟩⟩
  · refine (Ideal.span_le (I := RingHom.ker φ.hom.toRingHom)).2 ?_ ha
    rintro _ ⟨i, rfl⟩
    exact (hf i R S φ g).symm.trans (h i)
  · exact (hf i R S φ g).trans (h _ (Ideal.subset_span ⟨i, rfl⟩))

end AlgebraicGeometry

namespace LaurentSeries

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]

/-- A product with a power series has no new coefficients lower down. -/
theorem coeff_ofPowerSeries_mul_eq_zero (f : PowerSeries R) {r : LaurentSeries R} {m : ℤ}
    (hr : ∀ d < m, r.coeff d = 0) {d : ℤ} (hd : d < m) :
    (ofPowerSeriesAlgHom k R f * r).coeff d = 0 := by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ij hij => ?_
  obtain ⟨h₁, -, hsum⟩ := Finset.mem_antidiagonal.1 hij
  rcases lt_or_ge ij.1 0 with h | h
  · refine absurd ?_ (HahnSeries.mem_support _ _ |>.1 h₁)
    exact (PowerSeries.coeff_coe _ ij.1).trans (if_pos h)
  · rw [hr ij.2 (by omega), mul_zero]

/-- The coefficient of a product with a power series, as a finite sum. -/
theorem coeff_ofPowerSeries_mul_eq_sum (f : PowerSeries R) {r : LaurentSeries R} {N : ℕ}
    (hr : ∀ d < -(N : ℤ), r.coeff d = 0) {d : ℤ} {M : ℕ} (hM : d + N < M) :
    (ofPowerSeriesAlgHom k R f * r).coeff d =
      ∑ u ∈ Finset.range M, PowerSeries.coeff u f * r.coeff (d - u) := by
  induction M generalizing f d with
  | zero => simpa using coeff_ofPowerSeries_mul_eq_zero f hr (by omega)
  | succ M ih =>
    conv_lhs => rw [PowerSeries.eq_X_mul_shift_add_const f]
    have hX : ofPowerSeriesAlgHom k R (PowerSeries.X : PowerSeries R) =
        HahnSeries.single (1 : ℤ) 1 := HahnSeries.ofPowerSeries_X
    have hC : ofPowerSeriesAlgHom k R (PowerSeries.C (PowerSeries.constantCoeff f)) =
        HahnSeries.C (PowerSeries.constantCoeff f) := HahnSeries.ofPowerSeries_C _
    rw [map_add, map_mul, hX, hC, add_mul, HahnSeries.coeff_add, mul_assoc,
      HahnSeries.coeff_single_mul, one_mul, ih _ (by omega), HahnSeries.C_mul_eq_smul,
      HahnSeries.coeff_smul, smul_eq_mul, Finset.sum_range_succ' _ M]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun u _ => ?_) (by simp)
    rw [PowerSeries.coeff_mk, show d - 1 - (u : ℤ) = d - ((u + 1 : ℕ) : ℤ) by push_cast; ring]

end LaurentSeries

namespace Grassmannian

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R] {σ : Type*} [Fintype σ] {e : ℕ}

/-- The multilinear form with coefficients `G` at a tuple of vectors. -/
def formEval (G : (Fin e → σ) → k) (v : Fin e → σ → R) : R :=
  ∑ L, algebraMap k R (G L) * ∏ a, v a (L a)

/-- A form is natural in the algebra. -/
theorem map_formEval {S : Type*} [CommRing S] [Algebra k S] (φ : R →ₐ[k] S)
    (G : (Fin e → σ) → k) (v : Fin e → σ → R) :
    φ (formEval G v) = formEval G fun a s => φ (v a s) := by
  simp [formEval, map_sum, map_prod]

/-- A form at combinations is the combination of its values. -/
theorem formEval_sum {p : Type*} [Fintype p] [DecidableEq p] (G : (Fin e → σ) → k)
    (c : Fin e → p → R) (v : p → σ → R) :
    formEval G (fun a s => ∑ K, c a K * v K s) =
      ∑ K : Fin e → p, (∏ a, c a (K a)) * formEval G fun a => v (K a) := by
  simp only [formEval, Fintype.prod_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun L _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

end Grassmannian

namespace HopfAlgebra.WeightRep

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {X : Type*}
  [AddCommGroup X] {T : H →ₐc[k] AddMonoidAlgebra k X} {n : ℕ} (V : WeightRep T n)

/-- The entries of a loop and of its inverse have poles of order at most `N`, and the determinant
has degree `e`. -/
def IsPolarBand (N : ℕ) (e : ℤ) (R : CommAlgCat.{u} k) (g : LoopGroup k H R) : Prop :=
  (∀ p : Fin n × Fin n × {m : ℤ // m < -(N : ℤ)}, (V.mat g p.1 p.2.1).coeff p.2.2 = 0) ∧
    (∀ p : Fin n × Fin n × {m : ℤ // m < -(N : ℤ)}, (V.mat g⁻¹ p.1 p.2.1).coeff p.2.2 = 0) ∧
    (∀ m : {m : ℤ // m < e}, (V.mat g).det.coeff m.1 = 0) ∧
    ∀ m : {m : ℤ // m < -e}, (V.mat g⁻¹).det.coeff m.1 = 0

/-- The coefficients of entries are natural. -/
theorem coeff_mat_baseChange {R S : CommAlgCat.{u} k} (φ : R ⟶ S) (g : LoopGroup k H R)
    (i j : Fin n) (m : ℤ) :
    (V.mat (loopBaseChange φ g) i j).coeff m = φ.hom ((V.mat g i j).coeff m) :=
  LaurentSeries.coeff_mapCoeffAlgHom φ.hom _ m

/-- The coefficients of the determinant are natural. -/
theorem coeff_det_baseChange {R S : CommAlgCat.{u} k} (φ : R ⟶ S) (g : LoopGroup k H R) (m : ℤ) :
    (V.mat (loopBaseChange φ g)).det.coeff m = φ.hom ((V.mat g).det.coeff m) := by
  rw [← LaurentSeries.coeff_mapCoeffAlgHom, AlgHom.map_det]
  rfl

/-- A band of given degree is a closed condition. -/
theorem isClosedLoopCondition_isPolarBand (N : ℕ) (e : ℤ) :
    IsClosedLoopCondition (V.IsPolarBand N e) := by
  refine IsClosedLoopCondition.and
    (AlgebraicGeometry.isClosedLoopCondition_forall_eq_zero _
      fun p R S φ g => V.coeff_mat_baseChange φ g _ _ _)
    (IsClosedLoopCondition.and
      (AlgebraicGeometry.isClosedLoopCondition_forall_eq_zero _ fun p R S φ g => ?_)
      (IsClosedLoopCondition.and
        (AlgebraicGeometry.isClosedLoopCondition_forall_eq_zero _
          fun m R S φ g => V.coeff_det_baseChange φ g _)
        (AlgebraicGeometry.isClosedLoopCondition_forall_eq_zero _ fun m R S φ g => ?_)))
  · rw [← map_inv]
    exact V.coeff_mat_baseChange φ g⁻¹ _ _ _
  · rw [← map_inv]
    exact V.coeff_det_baseChange φ g⁻¹ _

/-- The matrix of an arc is the one of its power series. -/
theorem mat_toLoopGroup_apply {R : CommAlgCat.{u} k} (a : ArcGroup k H R) (i j : Fin n) :
    V.mat (ArcGroup.toLoopGroup k H R a) i j =
      LaurentSeries.ofPowerSeriesAlgHom k R (V.mat a i j) :=
  rfl

/-- A band of given degree is unchanged by arcs on the right. -/
theorem isPolarBand_mul_arc {N : ℕ} {e : ℤ} {R : CommAlgCat.{u} k} {g : LoopGroup k H R}
    (a : ArcGroup k H R) (hg : V.IsPolarBand N e R g) :
    V.IsPolarBand N e R (g * ArcGroup.toLoopGroup k H R a) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hg
  have hdet : ∀ b : ArcGroup k H R, (V.mat (ArcGroup.toLoopGroup k H R b)).det =
      LaurentSeries.ofPowerSeriesAlgHom k R (V.mat b).det := fun b => by
    rw [AlgHom.map_det]
    rfl
  refine ⟨fun p => ?_, fun p => ?_, fun m => ?_, fun m => ?_⟩
  · rw [mat_mul, Matrix.mul_apply, HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [mul_comm, mat_toLoopGroup_apply]
    exact LaurentSeries.coeff_ofPowerSeries_mul_eq_zero _
      (fun d hd => h₁ (p.1, l, ⟨d, hd⟩)) p.2.2.2
  · rw [mul_inv_rev, ← map_inv, mat_mul, Matrix.mul_apply, HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [mat_toLoopGroup_apply]
    exact LaurentSeries.coeff_ofPowerSeries_mul_eq_zero _
      (fun d hd => h₂ (l, p.2.1, ⟨d, hd⟩)) p.2.2.2
  · rw [mat_mul, Matrix.det_mul, mul_comm, hdet]
    exact LaurentSeries.coeff_ofPowerSeries_mul_eq_zero _ (fun d hd => h₃ ⟨d, hd⟩) m.2
  · rw [mul_inv_rev, ← map_inv, mat_mul, Matrix.det_mul, hdet]
    exact LaurentSeries.coeff_ofPowerSeries_mul_eq_zero _ (fun d hd => h₄ ⟨d, hd⟩) m.2

/-- The coefficient of degree `-(l+1)` of the `i`-th entry of `g⁻¹` at a window vector. -/
def polarRow (N : ℕ) {R : CommAlgCat.{u} k} (g : LoopGroup k H R) (p : Fin n × ℕ)
    (q : Fin n × Fin (2 * N)) : R :=
  (V.mat g⁻¹ p.1 q.1).coeff (-((p.2 : ℤ) + 1) - ((q.2 : ℤ) - N))

/-- The minors of chosen polar rows. -/
def polarMinors (N : ℕ) {R : CommAlgCat.{u} k} (g : LoopGroup k H R) {d : ℕ}
    (P : Fin d → Fin n × ℕ) (J : Fin d → Fin n × Fin (2 * N)) : R :=
  (Matrix.of fun a b => V.polarRow N g (P a) (J b)).det

/-- The forms vanishing at all tuples of minors of polar rows, with the band and the degree. -/
def FormZeros (N : ℕ) (e : ℤ) (d : ℕ)
    (𝒢 : Set (Σ r : ℕ, (Fin r → Fin d → Fin n × Fin (2 * N)) → k))
    (R : CommAlgCat.{u} k) (g : LoopGroup k H R) : Prop :=
  V.IsPolarBand N e R g ∧
    ∀ p : Σ G : 𝒢, Fin G.1.1 → Fin d → Fin n × ℕ,
      Grassmannian.formEval p.1.1.2 (fun a => V.polarMinors N g (p.2 a)) = 0

/-- Forms give closed conditions. -/
theorem isClosedLoopCondition_formZeros (N : ℕ) (e : ℤ) (d : ℕ)
    (𝒢 : Set (Σ r : ℕ, (Fin r → Fin d → Fin n × Fin (2 * N)) → k)) :
    IsClosedLoopCondition (V.FormZeros N e d 𝒢) := by
  refine (V.isClosedLoopCondition_isPolarBand N e).and
    (AlgebraicGeometry.isClosedLoopCondition_forall_eq_zero _ fun p R S φ g => ?_)
  rw [Grassmannian.map_formEval]
  refine congrArg _ (funext fun a => funext fun J => ?_)
  rw [polarMinors, polarMinors, AlgHom.map_det]
  refine congrArg Matrix.det (Matrix.ext fun x y => ?_)
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, polarRow, ← map_inv,
    V.coeff_mat_baseChange]

/-- The conditions of forms are unchanged by arcs on the right. -/
theorem formZeros_mul_arc (N : ℕ) (e : ℤ) (d : ℕ)
    (𝒢 : Set (Σ r : ℕ, (Fin r → Fin d → Fin n × Fin (2 * N)) → k))
    (R : CommAlgCat.{u} k) (g : LoopGroup k H R) (a : ArcGroup k H R)
    (hg : V.FormZeros N e d 𝒢 R g) :
    V.FormZeros N e d 𝒢 R (g * ArcGroup.toLoopGroup k H R a) := by
  classical
  refine ⟨V.isPolarBand_mul_arc a hg.1, fun ⟨G, P⟩ => ?_⟩
  obtain ⟨M, hM⟩ : ∃ M, ∀ x y, (P x y).2 + 2 * N + 1 ≤ M :=
    ⟨(Finset.univ.sup fun xy : Fin G.1.1 × Fin d => (P xy.1 xy.2).2) + 2 * N + 1, fun x y => by
      have := Finset.le_sup (f := fun xy : Fin G.1.1 × Fin d => (P xy.1 xy.2).2)
        (Finset.mem_univ (x, y))
      simp only at this
      omega⟩
  let A : Matrix (Fin n × ℕ) (Fin n × Fin M) R := fun p q =>
    if p.2 ≤ q.2 then PowerSeries.coeff (q.2 - p.2) (V.mat a⁻¹ p.1 q.1) else 0
  let B : Matrix (Fin n × Fin M) (Fin n × Fin (2 * N)) R := fun p q => V.polarRow N g (p.1, p.2) q
  have hrow : ∀ x y q, V.polarRow N (g * ArcGroup.toLoopGroup k H R a) (P x y) q =
      (A * B) (P x y) q := fun x y q => by
    rw [polarRow, mul_inv_rev, ← map_inv, mat_mul, Matrix.mul_apply, HahnSeries.coeff_sum,
      Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := hM x y
    rw [mat_toLoopGroup_apply, LaurentSeries.coeff_ofPowerSeries_mul_eq_sum _
      (fun m hm => hg.1.2.1 (i, q.1, ⟨m, hm⟩)) (M := M - (P x y).2)
      (by have := q.2.2; omega),
      Finset.sum_fin_eq_sum_range]
    refine Finset.sum_bij_ne_zero (fun v _ _ => v + (P x y).2) ?_ ?_ ?_ ?_
    · intro v hv _
      rw [Finset.mem_range] at hv ⊢
      omega
    · intro v _ _ w _ _ h
      omega
    · intro v hv hne
      rw [Finset.mem_range] at hv
      simp only [hv, dite_true, A, ite_mul, zero_mul, ne_eq, ite_eq_right_iff, not_forall,
        B] at hne
      obtain ⟨hle, hne⟩ := hne
      refine ⟨v - (P x y).2, Finset.mem_range.2 (by omega), ?_, Nat.sub_add_cancel hle⟩
      convert hne using 3
      · rw [polarRow, Nat.cast_sub hle]
        congr 1
        ring
    · intro v hv _
      rw [Finset.mem_range] at hv
      rw [dif_pos (by omega : v + (P x y).2 < M)]
      simp only [A, B, le_add_iff_nonneg_left, zero_le, if_true, Nat.add_sub_cancel, polarRow]
      push_cast
      ring_nf
  have hmin : (fun x => V.polarMinors N (g * ArcGroup.toLoopGroup k H R a) (P x)) = fun x J =>
      ∑ K : Fin d → Fin n × Fin M,
        (∏ y, A (P x y) (K y)) * V.polarMinors N g (fun y => ((K y).1, ((K y).2 : ℕ))) J :=
    funext fun x => funext fun J => by
      rw [polarMinors, show (Matrix.of fun y b => V.polarRow N (g * ArcGroup.toLoopGroup k H R a)
        (P x y) (J b)) = (A * B).submatrix (P x) J from Matrix.ext fun y b => hrow x y (J b),
        Matrix.det_submatrix_mul]
      rfl
  simp only [hmin, Grassmannian.formEval_sum]
  exact Finset.sum_eq_zero fun K _ => mul_eq_zero_of_right _
    (hg.2 ⟨G, fun x y => ((K x y).1, ((K x y).2 : ℕ))⟩)

end HopfAlgebra.WeightRep
