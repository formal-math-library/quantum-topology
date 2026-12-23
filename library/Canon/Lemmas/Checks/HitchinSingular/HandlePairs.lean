/-
Pairs that keep a commutator and on which the quadratic form of a handle is not positive.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Relator.Handle

/-!
# Pairs of a handle outside a complex line

Let `p` and `q` be isometries of a Euclidean space that commute with a skew map `J`.  On the pairs
that keep the commutator of `p` and `q` to first order the quadratic form of the handle has trace
zero when `p` has no fixed vector.  So when the complex dimension is at least two, the pairs on
which the form is not positive do not lie in a complex line.

## Main results

* `HitchinSingular.handleForm_swap`: the form does not change when the two isometries are exchanged.
* `HitchinSingular.exists_pair_notMem`: a pair outside a given line.
-/

open Filter Module Topology FurtherTheory.Faithful.Relator
open scoped RealInnerProductSpace

noncomputable section

namespace HitchinSingular

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {J p q : W →ₗ[ℝ] W}

/-- A vector is orthogonal to its image under a skew map. -/
theorem inner_skew_self (hJ : ∀ x y, ⟪J x, y⟫ = -⟪x, J y⟫) (x : W) : ⟪x, J x⟫ = 0 := by
  have h := hJ x x
  rw [real_inner_comm] at h
  linarith

/-- The form of a pair that keeps the commutator does not change when the isometries are exchanged
and the sign of `J` is changed. -/
theorem handleForm_swap (hJ : ∀ x y, ⟪J x, y⟫ = -⟪x, J y⟫) {x y : W}
    (h : defect p q (x, y) = 0) : defect q p (y, x) = 0 ∧
      handleForm (-J) q p (y, x) = handleForm J p q (x, y) := by
  have hJ0 := inner_skew_self hJ
  have h1 : q x + y - x = p y := sub_eq_zero.1 h
  have h2 : p y + x - y = q x := by rw [← h1]; abel
  refine ⟨by rw [defect, h2, sub_self], ?_⟩
  have h3 : ⟪y, J x⟫ = -⟪x, J y⟫ := by rw [real_inner_comm, hJ]
  simp only [handleForm, LinearMap.neg_apply, h1, h2, inner_neg_left, inner_neg_right, neg_neg, hJ0,
    map_add, inner_add_right, h3]
  rw [← h1]
  simp only [map_add, map_sub, inner_add_right, inner_sub_right, hJ0, h3]
  ring

/-- The form of a handle on a line. -/
theorem handleForm_add_smul (u v : W × W) (s : ℝ) : handleForm J p q (u + s • v) =
    handleForm J p q u + s * (handleForm J p q (u + v) - handleForm J p q u - handleForm J p q v) +
      s ^ 2 * handleForm J p q v := by
  simp only [handleForm, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, map_add,
    map_smul, map_sub, inner_add_left, inner_add_right, inner_sub_right, inner_neg_left, neg_add_rev,
    inner_smul_left, inner_smul_right, conj_trivial]
  ring

/-- A combination of a vector and its image under `J` is not zero. -/
theorem eq_zero_of_smul_add_smul (hJ : ∀ x y, ⟪J x, y⟫ = -⟪x, J y⟫) (hJi : ∀ x, J x = 0 → x = 0)
    {s t : ℝ} {x : W} (h : s • x + t • J x = 0) : x = 0 ∨ s = 0 ∧ t = 0 := by
  have h1 := congrArg (⟪x, ·⟫) h
  have h2 := congrArg (⟪J x, ·⟫) h
  simp only [inner_add_right, inner_smul_right, inner_skew_self hJ, real_inner_comm x (J x),
    inner_zero_right, mul_zero, add_zero, zero_add, mul_eq_zero, inner_self_eq_zero] at h1 h2
  rcases h1 with h1 | h1
  · exact h2.symm.imp (hJi x) fun h2 => ⟨h1, h2⟩
  · exact .inl h1

variable [FiniteDimensional ℝ W]

/-- A pair outside a given space of dimension at most two on which the form of a handle is not
positive, when `p` has no fixed vector. -/
theorem exists_pair_notMem_of_forall (hJ : ∀ x y, ⟪J x, y⟫ = -⟪x, J y⟫) (hp : IsUnitary J p)
    (hq : IsUnitary J q) (h : ∀ x, p x = x → x = 0) {L : Submodule ℝ (W × W)}
    (hL : finrank ℝ L < finrank ℝ W) :
    ∃ u ∉ L, defect p q u = 0 ∧ handleForm J p q u ≤ 0 := by
  obtain ⟨R, hR, hRJ, hRs⟩ := exists_cayley hp h
  have hJ0 := inner_skew_self hJ
  let κ : W →ₗ[ℝ] W × W := LinearMap.id.prod ((2 : ℝ)⁻¹ • (R - 1) ∘ₗ (q - 1))
  have hκ2 : ∀ x, (κ x).2 = (2 : ℝ)⁻¹ • (R (q x - x) - (q x - x)) := fun x => rfl
  have hκp : ∀ x, p (κ x).2 = (2 : ℝ)⁻¹ • (R (q x - x) + (q x - x)) := fun x => by
    rw [hκ2, map_smul, hR]
  have hκd : ∀ x, defect p q (κ x) = 0 := fun x => by
    rw [defect, hκp, hκ2]
    show q x + _ - x - _ = 0
    module
  have hm : ∀ x y, ⟪R x, J y⟫ = ⟪R y, J x⟫ := fun x y => by
    rw [hRs, ← hRJ, ← neg_eq_iff_eq_neg.2 (hJ x (R y)), neg_neg, real_inner_comm]
  have hκf : ∀ x, handleForm J p q (κ x) = (⟪R (q x), J (q x)⟫ - ⟪R x, J x⟫) / 2 := fun x => by
    have h1 : q x + (κ x).2 - x = p (κ x).2 := sub_eq_zero.1 (hκd x)
    have h2 : ∀ y, ⟪y, J x⟫ = -⟪x, J y⟫ := fun y => by rw [real_inner_comm, hJ]
    have h3 : ⟪q x, J x⟫ = -⟪x, J (q x)⟫ := h2 _
    show ⟪(κ x).2, J (q x)⟫ + ⟪-x, J (q x + (κ x).2)⟫ + ⟪-p (κ x).2, J (q x + (κ x).2 - x)⟫ = _
    have h4 : ⟪x, J (κ x).2⟫ = -⟪(κ x).2, J x⟫ := by rw [h2, neg_neg]
    rw [h1, inner_neg_left, inner_neg_left, hJ0, map_add, inner_add_right, h4, hκ2]
    simp only [inner_smul_left, inner_sub_left, map_sub, conj_trivial, hJ0, h3, hm (q x) x]
    ring
  let e : W ≃ₗᵢ[ℝ] W := LinearIsometry.toLinearIsometryEquiv
    ⟨q, fun x => by rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, hq.inner]⟩ rfl
  let b := stdOrthonormalBasis ℝ W
  have hsum : ∑ i, handleForm J p q (κ (b i)) = 0 := by
    have h1 := LinearMap.trace_eq_sum_inner (R * J) b
    have h2 := LinearMap.trace_eq_sum_inner (R * J) (b.map e)
    have h3 : ∀ x, ⟪R x, J x⟫ = -⟪x, (R * J) x⟫ := fun x => hRs x _
    have h4 : ∀ i, (b.map e) i = q (b i) := fun i => by
      rw [OrthonormalBasis.map_apply]
      rfl
    simp only [hκf, h3, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← h1,
      ← h4, ← h2, sub_self, zero_div]
  by_contra! hcon
  have hpos : ∀ x, κ x ∉ L → 0 < handleForm J p q (κ x) := fun x hx => hcon _ hx (hκd x)
  obtain ⟨i, hi⟩ : ∃ i, κ (b i) ∉ L := by
    by_contra! h1
    have h2 : L.comap κ = ⊤ := top_le_iff.1 (b.toBasis.span_eq.ge.trans (Submodule.span_le.2 (by
      rintro _ ⟨i, rfl⟩
      rw [b.coe_toBasis]
      exact h1 i)))
    have h3 : ∀ x, κ x ∈ L := fun x => h2.ge (Submodule.mem_top (x := x))
    exact hL.not_ge (LinearMap.finrank_le_finrank_of_injective (f := κ.codRestrict L h3)
      fun x y hxy => congrArg (fun u : L => u.1.1) hxy)
  obtain ⟨j, -, hj⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ)
    (f := fun j => if j = i then 0 else handleForm J p q (κ (b j))) (g := fun _ => (0 : ℝ)) (by
      have h1 := Finset.add_sum_erase Finset.univ (fun j => handleForm J p q (κ (b j)))
        (Finset.mem_univ i)
      have h2 := Finset.add_sum_erase Finset.univ
        (fun j => if j = i then 0 else handleForm J p q (κ (b j))) (Finset.mem_univ i)
      rw [Finset.sum_congr rfl fun j hj => if_neg (Finset.ne_of_mem_erase hj)] at h2
      have h3 := hpos _ hi
      rw [if_pos rfl, zero_add] at h2
      rw [hsum] at h1
      rw [Finset.sum_const_zero]
      linarith)
  have hij : j ≠ i := fun h1 => by simp [h1] at hj
  rw [if_neg hij] at hj
  have hjL : κ (b j) ∈ L := by
    by_contra h1
    exact (hpos _ h1).not_gt hj
  have h1 : Tendsto (fun s : ℝ => handleForm J p q (κ (b j)) + s *
      (handleForm J p q (κ (b j) + κ (b i)) - handleForm J p q (κ (b j)) -
        handleForm J p q (κ (b i))) + s ^ 2 * handleForm J p q (κ (b i))) (𝓝[≠] 0)
      (𝓝 (handleForm J p q (κ (b j)))) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by ring)).mono_left nhdsWithin_le_nhds
  refine (ge_of_tendsto h1 (eventually_nhdsWithin_of_forall fun s hs => ?_)).not_gt hj
  rw [← handleForm_add_smul, ← map_smul, ← map_add]
  refine (hpos _ fun h2 => hi ?_).le
  rw [map_add, L.add_mem_iff_right hjL, map_smul] at h2
  exact (L.smul_mem_iff hs).1 h2

/-- **A pair outside a given complex line** that keeps the commutator to first order and on which
the form of the handle is not positive, when the complex dimension is at least two. -/
theorem exists_pair_notMem (hJ : ∀ x y, ⟪J x, y⟫ = -⟪x, J y⟫) (hJi : ∀ x, J x = 0 → x = 0)
    (hp : IsUnitary J p) (hq : IsUnitary J q) (hW : 2 < finrank ℝ W) (e : W × W) :
    ∃ u, (∀ s t : ℝ, u ≠ s • e + t • J.prodMap J e) ∧ defect p q u = 0 ∧
      handleForm J p q u ≤ 0 := by
  have hL : ∀ v w : W × W, finrank ℝ (Submodule.span ℝ {v, w}) < finrank ℝ W := fun v w => by
    classical
    have h := finrank_span_finset_le_card (R := ℝ) ({v, w} : Finset (W × W))
    rw [Finset.coe_pair] at h
    exact (h.trans Finset.card_le_two).trans_lt hW
  by_cases h1 : ∀ x, p x = x → x = 0
  · obtain ⟨u, hu, h2⟩ := exists_pair_notMem_of_forall hJ hp hq h1 (hL e (J.prodMap J e))
    exact ⟨u, fun s t h => hu (Submodule.mem_span_pair.2 ⟨s, t, h.symm⟩), h2⟩
  by_cases h2 : ∀ x, q x = x → x = 0
  · have hn : ∀ {r : W →ₗ[ℝ] W}, IsUnitary J r → IsUnitary (-J) r := fun hr =>
      ⟨hr.inner, fun x => by simp [hr.comm]⟩
    have hJ' : ∀ x y, ⟪(-J) x, y⟫ = -⟪x, (-J) y⟫ := fun x y => by simp [hJ]
    obtain ⟨⟨y, x⟩, hu, h3, h4⟩ := exists_pair_notMem_of_forall hJ' (hn hq) (hn hp) h2
      (hL e.swap (J.prodMap J e).swap)
    obtain ⟨h5, h6⟩ := handleForm_swap hJ' h3
    rw [neg_neg] at h6
    exact ⟨(x, y), fun s t h => hu (Submodule.mem_span_pair.2 ⟨s, t, (congrArg Prod.swap h).symm⟩),
      h5, h6.trans_le h4⟩
  push Not at h1 h2
  obtain ⟨y, hy, hy0⟩ := h1
  obtain ⟨x, hx, hx0⟩ := h2
  have hJ0 := inner_skew_self hJ
  by_cases h3 : ∃ s t : ℝ, ((x, 0) : W × W) = s • e + t • J.prodMap J e
  · obtain ⟨s, t, h3⟩ := h3
    refine ⟨(0, y), fun s' t' h4 => hy0 ?_, by simp [defect, hy], by simp [handleForm, hy, hJ0]⟩
    have h5 : e.2 = 0 := by
      refine (eq_zero_of_smul_add_smul hJ hJi (congrArg Prod.snd h3).symm).resolve_right ?_
      rintro ⟨rfl, rfl⟩
      exact hx0 (by simpa using congrArg Prod.fst h3)
    simpa [h5] using congrArg Prod.snd h4
  · push Not at h3
    exact ⟨(x, 0), h3, by simp [defect, hx], by simp [handleForm, hx, hJ0]⟩

end HitchinSingular

end
