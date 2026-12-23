/-
The Weyl symmetry of the weights of a representation and the cone of coroots.
-/
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.Weights
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Weights of a representation and the cone of coroots

The weights of a representation, with multiplicities, are stable under reflections, since a Weyl
representative conjugates the torus to itself.  Hence the sums of the values at a coweight over
the weights in upper half spaces of dominant coweights decide whether a member of the lattice of
coroots is a sum of positive coroots.

## Main results

* `HopfAlgebra.WeightRep.sum_apply_reflection`: sums over the weights are symmetric.
* `HopfAlgebra.WeightRep.sum_exps_nonneg`: sums of positive coroots have non-negative partial sums.
* `HopfAlgebra.WeightRep.neg_mem_corootCone`: non-positive partial sums force the opposite cone.
-/

noncomputable section

open Multiplicative (ofAdd)
open AlgebraicGeometry (LoopGroup ArcGroup)
open scoped Matrix

universe u v w

/-- Abel summation: non-positive partial sums over upper sets and total sum zero. -/
theorem Finset.sum_mul_nonpos_of_forall {α : Type*} [Fintype α] (e h : α → ℤ)
    (hc : ∀ c : ℤ, ∑ l with c ≤ e l, h l ≤ 0) (h0 : ∑ l, h l = 0) : ∑ l, e l * h l ≤ 0 := by
  classical
  set M : ℤ := ∑ l, |e l| with hM
  have hle : ∀ l, |e l| ≤ M := fun l =>
    Finset.single_le_sum (fun p _ => abs_nonneg (e p)) (Finset.mem_univ l)
  calc ∑ l, e l * h l = ∑ l, (e l + M) * h l := by
        simp [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, h0]
    _ = ∑ l, ∑ c ∈ Finset.Ioc (-M) M, if c ≤ e l then h l else 0 := by
        refine Finset.sum_congr rfl fun l _ => ?_
        have h1 := abs_le.1 (hle l)
        have h2 : (Finset.Ioc (-M) M).filter (fun c => c ≤ e l) = Finset.Ioc (-M) (e l) := by
          ext c; simp only [Finset.mem_filter, Finset.mem_Ioc]; omega
        rw [← Finset.sum_filter, h2, Finset.sum_const, Int.card_Ioc, nsmul_eq_mul]
        congr 1
        omega
    _ = ∑ c ∈ Finset.Ioc (-M) M, ∑ l with c ≤ e l, h l := by
        rw [Finset.sum_comm]
        simp [Finset.sum_filter]
    _ ≤ 0 := Finset.sum_nonpos fun c _ => hc c

namespace HopfAlgebra.WeightRep

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι : Type v}
  {X : Type u} {Y : Type w}
  [AddCommGroup X] [AddCommGroup Y] {D : CellDatum k H ι X Y} {n : ℕ} (V : WeightRep D.torus n)

/-- Sums over the weights are stable under reflections. -/
theorem sum_apply_reflection (i : ι) (f : X → ℤ) :
    ∑ l, f (D.P.reflection i (V.χ l)) = ∑ l, f (V.χ l) := by
  obtain ⟨σ, hσ⟩ := V.exists_perm_reflection i
  conv_rhs => enter [2, l]; rw [hσ l]
  exact (Equiv.sum_comp σ fun l => f (D.P.reflection i (V.χ l))).symm

/-- The value at a coweight of a reflected weight. -/
theorem toLinearMap_reflection (i : ι) (x : X) (y : Y) :
    D.P.toLinearMap (D.P.reflection i x) y =
      D.P.toLinearMap x y - D.P.toLinearMap x (D.P.coroot i) * D.P.root' i y := by
  simp [RootPairing.reflection_apply, RootPairing.root', RootPairing.coroot']

/-- The weights sum to zero on a coroot. -/
theorem sum_exps_coroot (i : ι) : ∑ l, V.exps (D.P.coroot i) l = 0 := by
  have h := V.sum_apply_reflection i fun x => D.P.toLinearMap x (D.P.coroot i)
  simp only [toLinearMap_reflection, Finset.sum_sub_distrib, ← Finset.sum_mul] at h
  simp only [RootPairing.root_coroot_eq_pairing, RootPairing.pairing_same] at h
  simp only [exps]
  omega

/-- The trace form of a coweight and a coroot. -/
theorem two_mul_sum_exps_mul (i : ι) (y : Y) :
    2 * ∑ l, V.exps y l * V.exps (D.P.coroot i) l =
      D.P.root' i y * ∑ l, V.exps (D.P.coroot i) l * V.exps (D.P.coroot i) l := by
  have h := V.sum_apply_reflection i fun x =>
    D.P.toLinearMap x y * D.P.toLinearMap x (D.P.coroot i)
  simp only [toLinearMap_reflection, RootPairing.root_coroot_eq_pairing,
    RootPairing.pairing_same] at h
  simp only [exps] at h ⊢
  rw [Finset.mul_sum, Finset.mul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h
  rw [← neg_eq_zero, ← Finset.sum_neg_distrib] at h
  exact (Finset.sum_congr rfl fun l _ => by ring).trans h

variable (b : D.P.Base)

/-- Sums of positive coroots have non-negative partial sums over the weights in upper half
spaces of dominant coweights. -/
theorem sum_exps_nonneg {η y : Y} (hη : η ∈ b.corootCone) (hy : b.IsDominantCoweight y) (c : ℤ) :
    0 ≤ ∑ l with c ≤ V.exps y l, V.exps η l := by
  classical
  induction hη using AddSubmonoid.closure_induction with
  | mem a ha =>
    obtain ⟨i, hi, rfl⟩ := ha
    have hpos : 0 ≤ D.P.root' i y := hy i hi
    have h := V.sum_apply_reflection i fun x =>
      if c ≤ D.P.toLinearMap x y then D.P.toLinearMap x (D.P.coroot i) else 0
    simp only [toLinearMap_reflection, RootPairing.root_coroot_eq_pairing,
      RootPairing.pairing_same] at h
    refine le_of_le_of_eq ?_ (Finset.sum_filter _ _).symm
    show 0 ≤ ∑ l, if c ≤ D.P.toLinearMap (V.χ l) y then D.P.toLinearMap (V.χ l) (D.P.coroot i)
      else 0
    suffices 0 ≤ 2 * ∑ l, (if c ≤ D.P.toLinearMap (V.χ l) y then
        D.P.toLinearMap (V.χ l) (D.P.coroot i) else 0) by omega
    rw [two_mul]
    nth_rw 2 [← h]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun l _ => ?_
    rcases le_total 0 (D.P.toLinearMap (V.χ l) (D.P.coroot i)) with h' | h'
    · have := mul_nonneg h' hpos
      split_ifs <;> omega
    · have := mul_nonpos_of_nonpos_of_nonneg h' hpos
      split_ifs <;> omega
  | zero => simp [exps]
  | add a a' _ _ h h' =>
    rw [V.exps_add]
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    exact add_nonneg h h'

variable [Finite ι] [D.P.IsReduced]

/-- A member of the lattice of coroots with non-positive partial sums over the weights in upper
half spaces of dominant coweights is a negated sum of positive coroots. -/
theorem neg_mem_corootCone (hsurj : Function.Surjective D.torus) {η : Y}
    (hη : η ∈ Submodule.span ℤ (D.P.coroot '' b.support))
    (hle : ∀ y, b.IsDominantCoweight y → ∀ c : ℤ, ∑ l with c ≤ V.exps y l, V.exps η l ≤ 0) :
    -η ∈ b.corootCone := by
  classical
  rw [Fintype.mem_span_image_iff_exists_fun] at hη
  obtain ⟨a, rfl⟩ := hη
  have hexps : ∀ a : b.support → ℤ, ∀ l, V.exps (∑ j, a j • D.P.coroot j) l =
      ∑ j, a j * V.exps (D.P.coroot j) l := fun a l => by simp [exps]
  -- the Gram matrix of the simple coroots is non-degenerate
  set G : Matrix b.support b.support ℤ :=
    Matrix.of fun i j => ∑ l, V.exps (D.P.coroot i) l * V.exps (D.P.coroot j) l with hG
  have hGmul : ∀ (a : b.support → ℤ) (i : b.support), (G *ᵥ a) i =
      ∑ l, V.exps (∑ j, a j • D.P.coroot j) l * V.exps (D.P.coroot i) l := fun a i => by
    simp only [hexps, Finset.sum_mul, Matrix.mulVec, dotProduct, hG, Matrix.of_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
  have hdet : G.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have hq : ∑ l, V.exps (∑ j, v j • D.P.coroot j) l * V.exps (∑ j, v j • D.P.coroot j) l = 0 := by
      conv_lhs => enter [2, l, 2]; rw [hexps]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      have := congrFun hv0 j
      rw [hGmul] at this
      calc _ = v j * ∑ l, V.exps (∑ p, v p • D.P.coroot p) l * V.exps (D.P.coroot j) l := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
        _ = 0 := by rw [this]; simp
    have hz : V.exps (∑ j, v j • D.P.coroot j) = V.exps 0 := funext fun l => by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun p _ => mul_self_nonneg _)).1 hq l
        (Finset.mem_univ l)
      simpa [exps] using mul_self_eq_zero.1 this
    have := Fintype.linearIndependent_iff.1 b.linearIndepOn_coroot v (V.exps_injective b hsurj hz)
    exact hv (funext this)
  rw [b.mem_corootCone_iff]
  suffices ha : ∀ j, a j ≤ 0 by
    refine ⟨fun j => (-a j).toNat, ?_⟩
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← natCast_zsmul, Int.toNat_of_nonneg (by linarith [ha j]), neg_smul]
  intro j
  -- a dominant coweight dual to the simple coroot `j`
  set u : b.support → ℤ := G.det • (G.adjugate *ᵥ Pi.single j 1) with hu
  set y : Y := ∑ p, u p • D.P.coroot p with hy
  have hpair : ∀ i : b.support,
      ∑ l, V.exps y l * V.exps (D.P.coroot i) l = G.det ^ 2 * if i = j then 1 else 0 := fun i => by
    rw [hy, ← hGmul, hu, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
      Matrix.smul_mulVec, Matrix.one_mulVec]
    simp [Pi.single_apply, pow_two]
  have hpos : ∀ i : b.support, 0 < ∑ l, V.exps (D.P.coroot i) l * V.exps (D.P.coroot i) l := by
    intro i
    refine lt_of_le_of_ne (Finset.sum_nonneg fun l _ => mul_self_nonneg _) fun h0 => ?_
    have hz : V.exps (D.P.coroot i) = V.exps 0 := funext fun l => by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun p _ => mul_self_nonneg _)).1 h0.symm l
        (Finset.mem_univ l)
      simpa [exps] using mul_self_eq_zero.1 this
    exact D.P.flip.ne_zero i (V.exps_injective b hsurj hz)
  have hdom : b.IsDominantCoweight y := fun i hi => by
    have h := V.two_mul_sum_exps_mul i y
    rw [hpair ⟨i, hi⟩] at h
    refine nonneg_of_mul_nonneg_left ?_ (hpos ⟨i, hi⟩)
    rw [← h]
    split_ifs <;> positivity
  have h0 : ∑ l, V.exps (∑ p, a p • D.P.coroot p) l = 0 := by
    refine (Finset.sum_congr rfl fun l _ => hexps a l).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [← Finset.mul_sum, V.sum_exps_coroot, mul_zero]
  have hneg := Finset.sum_mul_nonpos_of_forall (V.exps y) _ (hle y hdom) h0
  have heval : ∑ l, V.exps y l * V.exps (∑ p, a p • D.P.coroot p) l = G.det ^ 2 * a j := by
    simp_rw [show ∀ l, V.exps (∑ p, a p • D.P.coroot p) l = _ from hexps a, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc _ = ∑ p, a p * ∑ l, V.exps y l * V.exps (D.P.coroot p) l :=
          Finset.sum_congr rfl fun p _ => by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
      _ = _ := by
        rw [Finset.sum_congr rfl fun p _ => congrArg (a p * ·) (hpair p)]
        simp [mul_comm]
  rw [heval] at hneg
  exact nonpos_of_mul_nonpos_right hneg (by positivity)

end HopfAlgebra.WeightRep
