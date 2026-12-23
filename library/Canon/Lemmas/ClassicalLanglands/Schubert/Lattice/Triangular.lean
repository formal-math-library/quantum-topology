/-
Triangular shapes of the Iwahori subgroup and of `N` in a weight basis.
-/
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.Monomial
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.Uniqueness
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.Datum

/-!
# Triangular shapes

In a weight basis the elements of `N(k((t)))` raise weights and are `1` on the diagonal, and the
reductions of the elements of the Iwahori subgroup are triangular.  Hence the translation in a
cell `I t^x K` is unique.

## Main results

* `HopfAlgebra.WeightRep.isUnitriangular_mat`: elements of `N` are unitriangular.
* `HopfAlgebra.WeightRep.isIwahoriShape_mat`: elements of `I` are triangular modulo `t`.
* `HopfAlgebra.CellDatum.cell_unique`: uniqueness of the translation of a cell.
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
  (b : D.P.Base)

/-- The weight `l` is strictly above the weight `m`. -/
def IsAbove (l m : Fin n) : Prop :=
  V.χ l - V.χ m ∈ b.rootCone ∧
    ∀ r : Y, (∀ i, b.IsPos i → 0 < D.P.root' i r) → V.exps r m < V.exps r l

/-- Being above is transitive. -/
theorem IsAbove.trans {l m p : Fin n} (h : V.IsAbove b l m) (h' : V.IsAbove b m p) :
    V.IsAbove b l p :=
  ⟨by simpa using add_mem h.1 h'.1, fun r hr => (h'.2 r hr).trans (h.2 r hr)⟩

/-- The matrices that are `1` on the diagonal and raise weights. -/
def IsUnitriangular (A : Matrix (Fin n) (Fin n) (LaurentSeries k)) : Prop :=
  (∀ l m, A l m ≠ 0 → l = m ∨ V.IsAbove b l m) ∧ ∀ l, A l l = 1

/-- The matrices without polar part whose reductions are triangular, with invertible diagonal,
for the grading of a coweight. -/
def IsIwahoriShape (r : Y) (A : Matrix (Fin n) (Fin n) (LaurentSeries k)) : Prop :=
  (∀ l m, A l m ∈ degreeGE 0) ∧
    (∀ l m, (A l m).coeff 0 ≠ 0 → l = m ∨ V.exps r m < V.exps r l) ∧ ∀ l, (A l l).coeff 0 ≠ 0

/-- Products of unitriangular matrices are unitriangular. -/
theorem IsUnitriangular.mul {A B : Matrix (Fin n) (Fin n) (LaurentSeries k)}
    (hA : V.IsUnitriangular b A) (hB : V.IsUnitriangular b B)
    (hr : ∃ r : Y, ∀ i, b.IsPos i → 0 < D.P.root' i r) : V.IsUnitriangular b (A * B) := by
  obtain ⟨r, hr⟩ := hr
  refine ⟨fun l m h => ?_, fun l => ?_⟩
  · rw [Matrix.mul_apply] at h
    obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rcases hA.1 l p (left_ne_zero_of_mul hp) with rfl | h1
    · exact hB.1 _ m (right_ne_zero_of_mul hp)
    · rcases hB.1 p m (right_ne_zero_of_mul hp) with rfl | h2
      · exact Or.inr h1
      · exact Or.inr (h1.trans V b h2)
  · rw [Matrix.mul_apply, Finset.sum_eq_single l (fun p _ hp => ?_)
      (fun h => absurd (Finset.mem_univ l) h), hA.2, hB.2, one_mul]
    by_contra hne
    rcases hA.1 l p (left_ne_zero_of_mul hne) with h1 | h1
    · exact hp h1.symm
    · rcases hB.1 p l (right_ne_zero_of_mul hne) with h2 | h2
      · exact hp h2
      · exact lt_irrefl _ ((h2.2 r hr).trans (h1.2 r hr))

/-- Constant terms of products of matrices without polar part. -/
theorem coeff_zero_mul {r s : LaurentSeries k} (hr : r ∈ degreeGE 0) (hs : s ∈ degreeGE 0) :
    (r * s).coeff 0 = r.coeff 0 * s.coeff 0 := by
  obtain ⟨f, rfl⟩ := mem_degreeGE_zero_iff.1 hr
  obtain ⟨g, rfl⟩ := mem_degreeGE_zero_iff.1 hs
  rw [← map_mul]
  have h : ∀ f : PowerSeries k, (ofPowerSeriesAlgHom k k f).coeff 0 = PowerSeries.constantCoeff f :=
    fun f => by
      change (HahnSeries.ofPowerSeries ℤ k f).coeff 0 = _
      rw [PowerSeries.coeff_coe, if_neg (lt_irrefl _)]
      simp
  rw [h, h, h, map_mul]

/-- Products keep the Iwahori shape. -/
theorem IsIwahoriShape.mul {r : Y} {A B : Matrix (Fin n) (Fin n) (LaurentSeries k)}
    (hA : V.IsIwahoriShape r A) (hB : V.IsIwahoriShape r B) : V.IsIwahoriShape r (A * B) := by
  have h0 : ∀ l m, ((A * B) l m).coeff 0 = ∑ p, (A l p).coeff 0 * (B p m).coeff 0 := fun l m => by
    rw [Matrix.mul_apply, HahnSeries.coeff_sum]
    exact Finset.sum_congr rfl fun p _ => coeff_zero_mul (hA.1 l p) (hB.1 p m)
  refine ⟨fun l m => ?_, fun l m h => ?_, fun l => ?_⟩
  · rw [Matrix.mul_apply]
    exact sum_mem fun p _ => by simpa using mul_mem_degreeGE (hA.1 l p) (hB.1 p m)
  · rw [h0] at h
    obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rcases hA.2.1 l p (left_ne_zero_of_mul hp) with rfl | h1
    · exact hB.2.1 _ m (right_ne_zero_of_mul hp)
    · rcases hB.2.1 p m (right_ne_zero_of_mul hp) with rfl | h2
      · exact Or.inr h1
      · exact Or.inr (h2.trans h1)
  · rw [h0, Finset.sum_eq_single l (fun p _ hp => ?_) (fun h => absurd (Finset.mem_univ l) h)]
    · exact mul_ne_zero (hA.2.2 l) (hB.2.2 l)
    · by_contra hne
      rcases hA.2.1 l p (left_ne_zero_of_mul hne) with h1 | h1
      · exact hp h1.symm
      · rcases hB.2.1 p l (right_ne_zero_of_mul hne) with h2 | h2
        · exact hp h2
        · exact lt_irrefl _ (h2.trans h1)

/-- The exponents of the root at the weights. -/
theorem exps_sub_eq {i : ι} {l m : Fin n} {p : ℕ} (h : V.χ l - V.χ m = (p : ℤ) • D.P.root i)
    (r : Y) : V.exps r l - V.exps r m = p * D.P.root' i r := by
  have h1 := LinearMap.congr_fun (congrArg D.P.toLinearMap h) r
  simpa [exps, RootPairing.root'] using h1

variable [Finite ι] [D.P.IsReduced] [NeZero (2 : k)]

/-- Positive root points are unitriangular. -/
theorem isUnitriangular_mat_x {i : ι} (hi : b.IsPos i) (s : LaurentSeries k) :
    V.IsUnitriangular b (V.mat (D.x i s)) := by
  refine ⟨fun l m h => ?_, fun l => ?_⟩
  · obtain ⟨P, hP, hsupp, h0⟩ := V.exists_mat_x i l m
    rw [hP, Polynomial.aeval_eq_sum_range] at h
    obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hp' : P.coeff p ≠ 0 := fun hz => hp (by rw [hz, Algebra.smul_def, map_zero, zero_mul])
    rcases Nat.eq_zero_or_pos p with rfl | hpos
    · rw [h0] at hp'
      exact Or.inl (by simpa using hp')
    · refine Or.inr ⟨?_, fun r hr => ?_⟩
      · rw [hsupp p hp', natCast_zsmul]
        exact nsmul_mem (b.root_mem_rootCone hi) p
      · have := V.exps_sub_eq (hsupp p hp') r
        have : (0 : ℤ) < p * D.P.root' i r := mul_pos (by exact_mod_cast hpos) (hr i hi)
        omega
  · obtain ⟨P, hP, hsupp, h0⟩ := V.exists_mat_x i l l
    have hC : P = Polynomial.C 1 := by
      ext p
      rw [Polynomial.coeff_C]
      rcases Nat.eq_zero_or_pos p with rfl | hpos
      · simpa using h0
      · rw [if_neg hpos.ne']
        by_contra hne
        obtain ⟨φ, hφ⟩ := D.exists_addMonoidHom_ne_zero _ (D.P.ne_zero i)
        have h1 := congrArg φ (hsupp p hne)
        rw [sub_self, map_zero, map_zsmul, smul_eq_mul] at h1
        exact hφ ((mul_eq_zero.1 h1.symm).resolve_left (by omega))
    rw [hP, hC, Polynomial.aeval_C, map_one]

/-- Elements of `N` are unitriangular. -/
theorem isUnitriangular_mat {u : LoopGroup k H k} (hu : u ∈ D.loopUnipotent b) :
    V.IsUnitriangular b (V.mat u) ∧ V.IsUnitriangular b (V.mat u⁻¹) := by
  have hr := b.exists_forall_root'_pos
  induction hu using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, hi, s, rfl⟩ := hx
    exact ⟨V.isUnitriangular_mat_x b hi s, by rw [D.x_inv]; exact V.isUnitriangular_mat_x b hi _⟩
  | one =>
    rw [inv_one, mat_one]
    exact (and_self _).symm ▸ ⟨fun l m h => Or.inl (by_contra fun hne => h
      (Matrix.one_apply_ne hne)), fun l => Matrix.one_apply_eq l⟩
  | mul x y _ _ hx hy =>
    rw [mat_mul, mul_inv_rev, mat_mul]
    exact ⟨hx.1.mul V b hy.1 hr, hy.2.mul V b hx.2 hr⟩
  | inv x _ hx => exact ⟨hx.2, by rw [inv_inv]; exact hx.1⟩

omit [Finite ι] [D.P.IsReduced] in
/-- Positive affine root points have the Iwahori shape. -/
theorem isIwahoriShape_mat_x {r : Y} (hr : ∀ i, b.IsPos i → 0 < D.P.root' i r) {i : ι} {a : ℤ}
    (ha : D.IsPosAffine b i a) {s : LaurentSeries k} (hs : s ∈ degreeGE a) :
    V.IsIwahoriShape r (V.mat (D.x i s)) := by
  have ha0 : 0 ≤ a := by rcases ha with h | ⟨rfl, -⟩ <;> omega
  have hs0 : s ∈ degreeGE 0 := degreeGE_anti ha0 hs
  have hpow : ∀ p : ℕ, s ^ p ∈ degreeGE 0 := fun p =>
    degreeGE_anti (by simp) (pow_mem_degreeGE hs0 p)
  have hterm : ∀ (P : Polynomial k), Polynomial.aeval s P =
      ∑ p ∈ Finset.range (P.natDegree + 1), algebraMap k (LaurentSeries k) (P.coeff p) * s ^ p :=
    fun P => by
      rw [Polynomial.aeval_eq_sum_range]
      exact Finset.sum_congr rfl fun p _ => Algebra.smul_def _ _
  have hmem : ∀ l m, V.mat (D.x i s) l m ∈ degreeGE 0 := fun l m => by
    obtain ⟨P, hP, -, -⟩ := V.exists_mat_x i l m
    rw [hP, hterm]
    exact sum_mem fun p _ => algebraMap_mul_mem_degreeGE _ (hpow p)
  have hcoeff : ∀ l m, (V.mat (D.x i s) l m).coeff 0 ≠ 0 → l = m ∨
      ∃ p : ℕ, 0 < p ∧ V.χ l - V.χ m = (p : ℤ) • D.P.root i ∧ s.coeff 0 ≠ 0 := by
    intro l m h
    obtain ⟨P, hP, hsupp, h0⟩ := V.exists_mat_x i l m
    rw [hP, hterm, HahnSeries.coeff_sum] at h
    obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [coeff_zero_mul (algebraMap_mem_degreeGE _) (hpow p)] at hp
    have hp' : P.coeff p ≠ 0 := fun hz => left_ne_zero_of_mul hp (by rw [hz, map_zero]; rfl)
    rcases Nat.eq_zero_or_pos p with rfl | hpos
    · rw [h0] at hp'
      exact Or.inl (by simpa using hp')
    · refine Or.inr ⟨p, hpos, hsupp p hp', fun hz => right_ne_zero_of_mul hp ?_⟩
      clear hp
      induction p, hpos using Nat.le_induction with
      | base => simpa using hz
      | succ q _ ih => rw [pow_succ, coeff_zero_mul (hpow q) hs0, hz, mul_zero]
  refine ⟨hmem, fun l m h => ?_, fun l => ?_⟩
  · rcases hcoeff l m h with rfl | ⟨p, hpos, hsub, hs'⟩
    · exact Or.inl rfl
    · have hi : b.IsPos i := by
        rcases ha with h' | ⟨-, hi⟩
        · exact absurd (hs 0 h') hs'
        · exact hi
      have := V.exps_sub_eq hsub r
      have : (0 : ℤ) < p * D.P.root' i r := mul_pos (by exact_mod_cast hpos) (hr i hi)
      exact Or.inr (by omega)
  · obtain ⟨P, hP, hsupp, h0⟩ := V.exists_mat_x i l l
    rw [hP, hterm, HahnSeries.coeff_sum, Finset.sum_eq_single 0]
    · rw [h0, if_pos rfl, map_one, one_mul, pow_zero, HahnSeries.coeff_one]
      simp
    · intro p _ hp
      by_contra hne
      rw [coeff_zero_mul (algebraMap_mem_degreeGE _) (hpow p)] at hne
      have hp' : P.coeff p ≠ 0 := fun hz => left_ne_zero_of_mul hne (by rw [hz, map_zero]; rfl)
      obtain ⟨φ, hφ⟩ := D.exists_addMonoidHom_ne_zero _ (D.P.ne_zero i)
      have h1 := congrArg φ (hsupp p hp')
      rw [sub_self, map_zero, map_zsmul, smul_eq_mul] at h1
      exact hφ ((mul_eq_zero.1 h1.symm).resolve_left (by omega))
    · simp

omit [Finite ι] [D.P.IsReduced] in
/-- Elements of the Iwahori subgroup have the Iwahori shape. -/
theorem isIwahoriShape_mat {r : Y} (hr : ∀ i, b.IsPos i → 0 < D.P.root' i r)
    {g : LoopGroup k H k} (hg : g ∈ D.iwahori b) :
    V.IsIwahoriShape r (V.mat g) ∧ V.IsIwahoriShape r (V.mat g⁻¹) := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨i, a, ha, s, hs, rfl⟩
    · have hdiag : ∀ x ∈ D.torusArcs, V.IsIwahoriShape r (V.mat x) := by
        rintro _ ⟨t, ht, rfl⟩
        rw [mat_tor]
        refine ⟨fun l m => ?_, fun l m h => Or.inl (by_contra fun hne => h ?_), fun l => ?_⟩
        · rcases eq_or_ne l m with rfl | hlm
          · simpa using ht _
          · simp [hlm, zero_mem]
        · simp [hne]
        · rw [Matrix.diagonal_apply_eq]
          intro hz
          have h1 : t (ofAdd (V.χ l)) * t (ofAdd (V.χ l))⁻¹ = 1 := by
            rw [← map_mul, mul_inv_cancel, map_one]
          have h2 := congrArg (fun f => f.coeff (0 : ℤ)) h1
          simp only [coeff_zero_mul (ht _) (ht _), hz, zero_mul, HahnSeries.coeff_one, if_pos] at h2
          exact zero_ne_one h2
      exact ⟨hdiag x hx, hdiag _ (inv_mem hx)⟩
    · exact ⟨V.isIwahoriShape_mat_x b hr ha hs, by
        rw [D.x_inv]; exact V.isIwahoriShape_mat_x b hr ha (neg_mem hs)⟩
  | one =>
    rw [inv_one, mat_one]
    refine (and_self _).symm ▸ ⟨fun l m => ?_, fun l m h => Or.inl ?_, fun l => by simp⟩
    · rcases eq_or_ne l m with rfl | hlm
      · simpa using algebraMap_mem_degreeGE (1 : k)
      · simp [hlm, zero_mem]
    · by_contra hne
      simp [hne] at h
  | mul x y _ _ hx hy =>
    rw [mat_mul, mul_inv_rev, mat_mul]
    exact ⟨hx.1.mul V hy.1, hy.2.mul V hx.2⟩
  | inv x _ hx => exact ⟨hx.2, by rw [inv_inv]; exact hx.1⟩

omit [Finite ι] [D.P.IsReduced] [NeZero (2 : k)] in
/-- An element with invertible diagonal constant terms that carries one translation to another
keeps the exponents. -/
theorem exps_eq_of_conj_mem {i : LoopGroup k H k} {r : Y} (hi : V.IsIwahoriShape r (V.mat i))
    (hi' : V.IsIwahoriShape r (V.mat i⁻¹)) {x y : Y}
    (h : (D.tpow (ofAdd y))⁻¹ * i * D.tpow (ofAdd x) ∈ (ArcGroup.toLoopGroup k H k).range) :
    V.exps x = V.exps y := by
  have key : ∀ {i : LoopGroup k H k} {x y : Y}, V.IsIwahoriShape r (V.mat i) →
      (D.tpow (ofAdd y))⁻¹ * i * D.tpow (ofAdd x) ∈ (ArcGroup.toLoopGroup k H k).range →
      ∀ l, V.exps y l ≤ V.exps x l := by
    intro i x y hi h l
    obtain ⟨a, ha⟩ := h
    have h1 := V.mat_toLoopGroup_mem a l l
    rw [ha, mat_mul, mat_mul, ← map_inv, ← ofAdd_neg, mat_tpow, mat_tpow, Matrix.mul_diagonal,
      Matrix.diagonal_mul] at h1
    by_contra hlt
    have hneg : V.exps (-y) l = -V.exps y l := map_neg _ _
    have h2 := h1 (-V.exps y l + V.exps x l) (by omega)
    rw [hneg, mul_right_comm, HahnSeries.single_mul_single, mul_one] at h2
    rw [HahnSeries.coeff_single_mul, sub_self, one_mul] at h2
    exact hi.2.2 l h2
  funext l
  refine le_antisymm ?_ (key hi h l)
  have h' := inv_mem h
  rw [mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc] at h'
  exact key hi' h' l

end HopfAlgebra.WeightRep

namespace HopfAlgebra.CellDatum

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] {D : CellDatum k H ι X Y} {n : ℕ}
  [Finite ι] [D.P.IsReduced] [Infinite k] [NeZero (2 : k)] [Module.Finite ℤ X]

/-- The translation of a cell is unique. -/
theorem cell_unique (V : WeightRep D.torus n) (b : D.P.Base)
    (hsurj : Function.Surjective D.torus) {g : LoopGroup k H k} {x y : Y}
    (hx : g ∈ (D.iwahoriDatum b).cell x) (hy : g ∈ (D.iwahoriDatum b).cell y) : x = y := by
  obtain ⟨i, hi, c, hc, rfl⟩ := DoubleCoset.mem_doubleCoset.1 hx
  obtain ⟨i', hi', c', hc', he⟩ := DoubleCoset.mem_doubleCoset.1 hy
  obtain ⟨r, hr⟩ := b.exists_forall_root'_pos
  have hmem : (D.tpow (ofAdd y))⁻¹ * (i'⁻¹ * i) * D.tpow (ofAdd x) ∈
      (ArcGroup.toLoopGroup k H k).range := by
    have h1 : (D.tpow (ofAdd y))⁻¹ * (i'⁻¹ * i) * D.tpow (ofAdd x) = c' * c⁻¹ := by
      have h0 := congrArg (fun z => (D.tpow (ofAdd y))⁻¹ * i'⁻¹ * z * c⁻¹)
        (show i * D.tpow (ofAdd x) * c = i' * D.tpow (ofAdd y) * c' from he)
      simpa only [mul_assoc, mul_inv_cancel, mul_one, inv_mul_cancel_left] using h0
    rw [h1]
    exact mul_mem hc' (inv_mem hc)
  have hii : i'⁻¹ * i ∈ D.iwahori b := mul_mem (inv_mem hi') hi
  have hshape := V.isIwahoriShape_mat b hr hii
  have hexp := V.exps_eq_of_conj_mem hshape.1 hshape.2 hmem
  exact V.exps_injective b hsurj hexp

end HopfAlgebra.CellDatum
