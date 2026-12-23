/-
The traces of a factor, after T. Banica, Principles of operator algebras, Definition 10.7.
-/
import Canon.Lemmas.VonNeumann.DominatedTrace
import Canon.Lemmas.VonNeumann.ExtremalTrace
import Canon.Lemmas.VonNeumann.FiniteFactor.TailTrace
import Canon.Lemmas.VonNeumann.TypeIIOneTrace
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# The traces of a factor

A factor of type II₁ is, in the library, an infinite-dimensional factor with a faithful normal
trace. Here a trace is only a positive functional `τ` on the factor with `τ 1 = 1` and
`τ (a * b) = τ (b * a)`, and faithfulness and normality are proved. A projection on which `τ`
vanishes would fill the identity with its copies, up to a part of trace zero. By Zorn's lemma `τ` is
dominated by a vector functional on the projections under some nonzero projection `f`, so that
`τ (x * f)` is a matrix coefficient, and finitely many products with the elements of the factor lead
from `f` to the identity.

## Main results

* `Checks.FactorTrace.IsPositiveTrace.isTracialState`: a positive trace of a factor is faithful and
  continuous for the weak operator topology.
* `Checks.FactorTrace.isIIOneFactor_iff_exists_isPositiveTrace`: factors of type II₁ are the
  infinite-dimensional factors with a positive trace.
-/

open scoped InnerProductSpace ComplexOrder

open VonNeumannAlgebra

namespace Checks.FactorTrace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H}

/-! ### Strong sums -/

/-- Partial isometries of `M` with orthogonal initial and orthogonal final projections have a
strong sum in `M`. -/
theorem exists_strongSum {ι : Type*} (M : VonNeumannAlgebra H) (a : ι → H →L[ℂ] H)
    (haM : ∀ i, a i ∈ M) (hpi : ∀ i, a i * star (a i) * a i = a i)
    (hin : ∀ i j, i ≠ j → a i * star (a j) = 0) (hout : ∀ i j, i ≠ j → star (a i) * a j = 0) :
    ∃ S ∈ M, ∀ v, HasSum (fun i => a i v) (S v) := by
  classical
  have hle : ∀ (t : Finset ι) (v : H), ‖∑ i ∈ t, a i v‖ ≤ 1 * ‖v‖ := fun t v => by
    have hT : (∑ i ∈ t, a i) * star (∑ i ∈ t, a i) * ∑ i ∈ t, a i = ∑ i ∈ t, a i := by
      rw [star_sum, mul_assoc, Finset.sum_mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_congr rfl fun j hj => Finset.sum_eq_single_of_mem j hj fun k _ hk =>
        hout j k hk.symm, Finset.mul_sum, Finset.sum_eq_single_of_mem i hi fun j _ hj => by
        rw [← mul_assoc, hin i j hj.symm, zero_mul], ← mul_assoc, hpi]
    rw [← sum_apply]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_le_one_of_partialIsometry hT) (norm_nonneg v))
  have hsum : ∀ v : H, Summable fun i => a i v := fun v => by
    have hV := OrthogonalFamily.of_pairwise (𝕜 := ℂ) (V := fun i => ℂ ∙ a i v) fun i j hij =>
      Submodule.isOrtho_span.2 (by
        rintro _ rfl _ rfl
        rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
          ← mul_apply_eq_comp, hout i j hij, zero_apply, inner_zero_right])
    let f : ∀ i, (ℂ ∙ a i v : Submodule ℂ H) := fun i =>
      ⟨a i v, Submodule.mem_span_singleton_self _⟩
    refine (hV.summable_iff_norm_sq_summable f).2 (summable_of_sum_le (c := (1 * ‖v‖) ^ 2)
      (fun i => sq_nonneg _) fun t => ?_)
    rw [← hV.norm_sum f t]
    exact pow_le_pow_left₀ (norm_nonneg _) (hle t v) 2
  let S₀ : H →ₗ[ℂ] H :=
    { toFun := fun v => ∑' i, a i v
      map_add' := fun v w => by simp only [map_add]; exact (hsum v).tsum_add (hsum w)
      map_smul' := fun c v => by
        simp only [map_smul, RingHom.id_apply]; exact (hsum v).tsum_const_smul c }
  let S : H →L[ℂ] H := S₀.mkContinuous 1 fun v =>
    le_of_tendsto ((hsum v).hasSum.norm) (Filter.Eventually.of_forall fun t => hle t v)
  have hS : ∀ v, HasSum (fun i => a i v) (S v) := fun v => (hsum v).hasSum
  refine ⟨S, (mem_iff_forall_commutant M).2 fun g hg => ?_, hS⟩
  ext v
  rw [mul_apply_eq_comp, mul_apply_eq_comp]
  refine ((hS v).mapL g).unique ?_
  convert hS (g v) using 2 with i
  exact congrArg (fun T : H →L[ℂ] H => T v) ((mem_iff_forall_commutant M).1 (haM i) g hg)

/-- Orthogonal projections of `M` have a strong sum, which is a projection of `M`. -/
theorem exists_sumProjection {ι : Type*} {r : ι → H →L[ℂ] H} (hrM : ∀ i, r i ∈ M)
    (hr : ∀ i, IsStarProjection (r i)) (hrr : ∀ i j, i ≠ j → r i * r j = 0) :
    ∃ P ∈ M, IsStarProjection P ∧ (∀ i, P * r i = r i) ∧ ∀ v, HasSum (fun i => r i v) (P v) := by
  have hrs : ∀ i, star (r i) = r i := fun i => (hr i).isSelfAdjoint.star_eq
  have hri : ∀ i, r i * r i = r i := fun i => (hr i).isIdempotentElem.eq
  obtain ⟨P, hPM, hP⟩ := exists_strongSum M r hrM (fun i => by rw [hrs, hri, hri])
    (fun i j hij => by rw [hrs, hrr i j hij]) (fun i j hij => by rw [hrs, hrr i j hij])
  have hPr : ∀ k, P * r k = r k := fun k => ContinuousLinearMap.ext fun v => by
    refine (hP (r k v)).unique ?_
    convert hasSum_single k fun i hik => ?_ using 1
    · rw [← mul_apply_eq_comp, hri]
    · rw [← mul_apply_eq_comp, hrr i k hik, zero_apply]
  have hrP : ∀ k, star P * r k = r k := fun k => by
    have h : r k * P = r k := ContinuousLinearMap.ext fun v => by
      refine ((hP v).mapL (r k)).unique ?_
      convert hasSum_single k fun i hik => ?_ using 1
      · rw [← mul_apply_eq_comp, hri]
      · rw [← mul_apply_eq_comp, hrr k i hik.symm, zero_apply]
    simpa [hrs] using congrArg star h
  have hPP : star P * P = P := ContinuousLinearMap.ext fun v => by
    refine ((hP v).mapL (star P)).unique ?_
    convert hP v using 2 with i
    rw [← mul_apply_eq_comp, hrP]
  have hPs : IsSelfAdjoint P := hPP ▸ IsSelfAdjoint.star_mul_self P
  exact ⟨P, hPM, ⟨by rw [IsIdempotentElem]; nth_rewrite 1 [← hPs.star_eq]; exact hPP, hPs⟩, hPr, hP⟩

/-- The isometries `w i` from one projection to orthogonal ones, moved by an injection of their
names: `S` carries the range of `w i` to that of `w (σ i)`. -/
theorem exists_shift {ι : Type*} {w : ι → H →L[ℂ] H} {e P : H →L[ℂ] H} (hwM : ∀ i, w i ∈ M)
    (he : IsStarProjection e) (hw : ∀ i, star (w i) * w i = e)
    (hww : ∀ i j, i ≠ j → star (w i) * w j = 0) (hPw : ∀ i, P * w i = w i)
    (hP : ∀ v, HasSum (fun i => w i (star (w i) v)) (P v)) {σ : ι → ι} (hσ : σ.Injective) :
    ∃ S ∈ M, star S * S = P ∧ P * S = S ∧ (∀ k, k ∉ Set.range σ → star S * w k = 0) ∧
      ∀ v, HasSum (fun i => w (σ i) (star (w i) v)) (S v) := by
  have hwe : ∀ i, w i * e = w i := fun i => mul_eq_of_star_mul_self he (hw i)
  have hew : ∀ i, e * star (w i) = star (w i) := fun i => by
    simpa [he.isSelfAdjoint.star_eq] using congrArg star (hwe i)
  obtain ⟨S, hSM, hS⟩ := exists_strongSum M (fun i => w (σ i) * star (w i))
    (fun i => mul_mem (hwM _) (star_mem (hwM i)))
    (fun i => by
      calc w (σ i) * star (w i) * star (w (σ i) * star (w i)) * (w (σ i) * star (w i))
          = w (σ i) * (star (w i) * w i) * (star (w (σ i)) * w (σ i)) * star (w i) := by
            simp only [star_mul, star_star, mul_assoc]
        _ = w (σ i) * star (w i) := by rw [hw, hw, hwe, hwe])
    (fun i j hij => by
      rw [star_mul, star_star, mul_assoc, ← mul_assoc (star (w i)), hww i j hij, zero_mul,
        mul_zero])
    (fun i j hij => by
      rw [star_mul, star_star, mul_assoc, ← mul_assoc (star (w (σ i))),
        hww _ _ fun h => hij (hσ h), zero_mul, mul_zero])
  replace hS : ∀ v, HasSum (fun i => w (σ i) (star (w i) v)) (S v) := hS
  -- the values of `star S`
  have hSw : ∀ j, star S * w (σ j) = w j := fun j => by
    have h : star (w (σ j)) * S = star (w j) := ContinuousLinearMap.ext fun v => by
      refine ((hS v).mapL (star (w (σ j)))).unique ?_
      convert hasSum_single j fun i hij => ?_ using 1
      · rw [← mul_apply_eq_comp, hw, ← mul_apply_eq_comp, hew]
      · rw [← mul_apply_eq_comp, hww _ _ fun h => hij (hσ h).symm, zero_apply]
    simpa using congrArg star h
  have hS0 : ∀ k, k ∉ Set.range σ → star S * w k = 0 := fun k hk => by
    have h : star (w k) * S = 0 := ContinuousLinearMap.ext fun v => by
      rw [zero_apply]
      refine ((hS v).mapL (star (w k))).unique ?_
      convert hasSum_zero using 2 with i
      rw [← mul_apply_eq_comp, hww _ _ fun h => hk ⟨i, h.symm⟩, zero_apply]
    simpa using congrArg star h
  refine ⟨S, hSM, ContinuousLinearMap.ext fun v => ?_, ContinuousLinearMap.ext fun v => ?_, hS0, hS⟩
  · refine ((hS v).mapL (star S)).unique ?_
    convert hP v using 2 with i
    rw [← mul_apply_eq_comp, hSw]
  · refine ((hS v).mapL P).unique ?_
    convert hS v using 2 with i
    rw [← mul_apply_eq_comp, hPw]

/-! ### Positive traces -/

/-- A positive functional on `M` that is one at the identity and takes the same value at `a * b` and
`b * a`. Neither continuity nor faithfulness is asked. -/
structure IsPositiveTrace (τ : M.toStarSubalgebra →ₗ[ℂ] ℂ) : Prop where
  /-- The functional is normalised. -/
  map_one : τ 1 = 1
  /-- The two factors of a product may be exchanged. -/
  map_mul_comm : ∀ a b, τ (a * b) = τ (b * a)
  /-- The functional is positive. -/
  nonneg : ∀ a, 0 ≤ τ (star a * a)

open Classical in
/-- The real part of a functional on `M`, as a function of all operators: zero outside of `M`. -/
noncomputable def size (τ : M.toStarSubalgebra →ₗ[ℂ] ℂ) (x : H →L[ℂ] H) : ℝ :=
  if h : x ∈ M then (τ ⟨x, h⟩).re else 0

variable {τ : M.toStarSubalgebra →ₗ[ℂ] ℂ} {x y p : H →L[ℂ] H}

/-- On `M` the function `size τ` is the real part of `τ`. -/
theorem size_eq (hx : x ∈ M) : size τ x = (τ ⟨x, hx⟩).re :=
  dif_pos hx

/-- `size τ` is additive on `M`. -/
theorem size_add (hx : x ∈ M) (hy : y ∈ M) : size τ (x + y) = size τ x + size τ y := by
  rw [size_eq hx, size_eq hy, size_eq (add_mem hx hy), ← Complex.add_re, ← map_add]
  rfl

/-- `size τ` is homogeneous on `M` for real factors. -/
theorem size_smul (c : ℝ) (hx : x ∈ M) : size τ ((c : ℂ) • x) = c * size τ x := by
  rw [size_eq hx, size_eq (M.smul_mem c hx), ← Complex.re_ofReal_mul, ← smul_eq_mul, ← map_smul]
  rfl

/-- `size τ` respects differences in `M`. -/
theorem size_sub (hx : x ∈ M) (hy : y ∈ M) : size τ (x - y) = size τ x - size τ y := by
  rw [eq_sub_iff_add_eq, ← size_add (sub_mem hx hy) hy, sub_add_cancel]

/-- `size τ` respects finite sums in `M`. -/
theorem size_sum {ι : Type*} (s : Finset ι) {f : ι → H →L[ℂ] H} (hf : ∀ i ∈ s, f i ∈ M) :
    size τ (∑ i ∈ s, f i) = ∑ i ∈ s, size τ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, size_eq (zero_mem M)]
    exact congrArg Complex.re (map_zero τ)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, size_add (hf i (Finset.mem_insert_self i s))
      (sum_mem fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

/-- The two factors of a product in `M` may be exchanged under `size τ`. -/
theorem IsPositiveTrace.size_mul_comm (hτ : IsPositiveTrace τ) (hx : x ∈ M) (hy : y ∈ M) :
    size τ (x * y) = size τ (y * x) := by
  rw [size_eq (mul_mem hx hy), size_eq (mul_mem hy hx)]
  exact congrArg Complex.re (hτ.map_mul_comm ⟨x, hx⟩ ⟨y, hy⟩)

/-- `size τ` is one at the identity. -/
theorem IsPositiveTrace.size_one (hτ : IsPositiveTrace τ) : size τ 1 = 1 := by
  rw [size_eq (one_mem M)]
  exact congrArg Complex.re hτ.map_one

/-- `size τ` is nonnegative on the projections of `M`. -/
theorem IsPositiveTrace.size_nonneg (hτ : IsPositiveTrace τ) (hp : p ∈ M)
    (hpp : IsStarProjection p) : 0 ≤ size τ p := by
  have h := (Complex.le_def.1 (hτ.nonneg ⟨p, hp⟩)).1
  have h1 : star (⟨p, hp⟩ : M.toStarSubalgebra) * ⟨p, hp⟩ = ⟨p, hp⟩ := Subtype.ext (by
    change star p * p = p
    rw [hpp.isSelfAdjoint.star_eq, hpp.isIdempotentElem.eq])
  rw [size_eq hp, ← h1]
  exact h

/-- The trace grows with the projection. -/
theorem IsPositiveTrace.size_mono (hτ : IsPositiveTrace τ) {q : H →L[ℂ] H} (hp : p ∈ M)
    (hq : q ∈ M) (hpp : IsStarProjection p) (hqq : IsStarProjection q) (h : q * p = p) :
    size τ p ≤ size τ q := by
  have h1 := hτ.size_nonneg (sub_mem hq hp) (hpp.sub_of_mul_eq_right hqq h)
  rw [size_sub hq hp] at h1
  linarith

/-- A projection that is an infinite sum of equivalent ones has trace zero: it is equivalent to two
orthogonal parts of itself. -/
theorem IsPositiveTrace.size_eq_zero (hτ : IsPositiveTrace τ) {ι : Type*} [Infinite ι]
    {w : ι → H →L[ℂ] H} {e P : H →L[ℂ] H} (hwM : ∀ i, w i ∈ M) (he : IsStarProjection e)
    (hw : ∀ i, star (w i) * w i = e) (hww : ∀ i j, i ≠ j → star (w i) * w j = 0) (hPM : P ∈ M)
    (hPP : IsStarProjection P) (hPw : ∀ i, P * w i = w i)
    (hP : ∀ v, HasSum (fun i => w i (star (w i) v)) (P v)) :
    size τ P = 0 := by
  obtain ⟨σ⟩ : Nonempty (ι ⊕ ι ≃ ι) := Cardinal.eq.1 (by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.add_eq_self (Cardinal.aleph0_le_mk ι)])
  obtain ⟨S, hSM, hS, hPS, hS0, -⟩ := exists_shift hwM he hw hww hPw hP
    (σ.injective.comp Sum.inl_injective)
  obtain ⟨T, hTM, hT, hPT, -, hT'⟩ := exists_shift hwM he hw hww hPw hP
    (σ.injective.comp Sum.inr_injective)
  have hST : star S * T = 0 := ContinuousLinearMap.ext fun v => by
    rw [zero_apply]
    refine ((hT' v).mapL (star S)).unique ?_
    convert hasSum_zero using 2 with i
    rw [← mul_apply_eq_comp, hS0 _ (by rintro ⟨j, hj⟩; simpa using σ.injective hj), zero_apply]
  have hS1 := isStarProjection_mul_star hPP hS
  have hT1 := isStarProjection_mul_star hPP hT
  have h := hτ.size_mono (add_mem (mul_mem hSM (star_mem hSM)) (mul_mem hTM (star_mem hTM))) hPM
    (hS1.add hT1 (by rw [mul_assoc, ← mul_assoc (star S), hST, zero_mul, mul_zero])) hPP
    (by rw [mul_add, ← mul_assoc, hPS, ← mul_assoc, hPT])
  rw [size_add (mul_mem hSM (star_mem hSM)) (mul_mem hTM (star_mem hTM)),
    hτ.size_mul_comm hSM (star_mem hSM), hS, hτ.size_mul_comm hTM (star_mem hTM), hT] at h
  have h0 := hτ.size_nonneg hPM hPP
  linarith

/-- **On a factor a positive trace is faithful**: it is positive on every nonzero projection. -/
theorem IsPositiveTrace.size_pos (hτ : IsPositiveTrace τ) (hM : M.IsFactorB) {e : H →L[ℂ] H}
    (heM : e ∈ M) (he : IsStarProjection e) (hne : e ≠ 0) : 0 < size τ e := by
  by_contra hcon
  have he0 : size τ e = 0 := le_antisymm (not_lt.1 hcon) (hτ.size_nonneg heM he)
  -- a maximal set of isometries from `e` to orthogonal projections
  obtain ⟨W, hW⟩ := zorn_subset {W : Set (H →L[ℂ] H) | (∀ w ∈ W, w ∈ M ∧ star w * w = e) ∧
      ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → star w * w' = 0} (by
    intro c hc hch
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · rintro w ⟨s, hs, hws⟩
      exact (hc hs).1 w hws
    · rintro w ⟨s, hs, hws⟩ w' ⟨s', hs', hws'⟩ hne
      rcases hch.total hs hs' with h | h
      · exact (hc hs').2 w (h hws) w' hws' hne
      · exact (hc hs).2 w hws w' (h hws') hne)
  have hwM : ∀ w : W, (w : H →L[ℂ] H) ∈ M := fun w => (hW.prop.1 w w.2).1
  have hw : ∀ w : W, star (w : H →L[ℂ] H) * (w : H →L[ℂ] H) = e := fun w => (hW.prop.1 w w.2).2
  have hww : ∀ w w' : W, w ≠ w' → star (w : H →L[ℂ] H) * (w' : H →L[ℂ] H) = 0 := fun w w' h =>
    hW.prop.2 w w.2 w' w'.2 fun h' => h (Subtype.ext h')
  -- the sum of their ranges has trace zero
  obtain ⟨P, hPM, hPP, hPr, hP⟩ := exists_sumProjection (M := M)
    (r := fun w : W => (w : H →L[ℂ] H) * star (w : H →L[ℂ] H))
    (fun w => mul_mem (hwM w) (star_mem (hwM w))) (fun w => isStarProjection_mul_star he (hw w))
    (fun w w' h => by rw [mul_assoc, ← mul_assoc (star (w : H →L[ℂ] H)), hww w w' h, zero_mul,
      mul_zero])
  have hPw : ∀ w : W, P * (w : H →L[ℂ] H) = w := fun w => by
    have h1 := mul_star_mul_of_isStarProjection ((hw w).symm ▸ he)
    calc P * (w : H →L[ℂ] H) = P * ((w : H →L[ℂ] H) * star (w : H →L[ℂ] H)) * w := by
          rw [mul_assoc, h1]
      _ = w := by rw [hPr, h1]
  have hP0 : size τ P = 0 := by
    rcases finite_or_infinite W with hfin | hinf
    · have : Fintype W := Fintype.ofFinite W
      have h1 : P = ∑ w : W, (w : H →L[ℂ] H) * star (w : H →L[ℂ] H) :=
        ContinuousLinearMap.ext fun v => by
          rw [sum_apply]
          exact (hP v).unique (hasSum_fintype _)
      rw [h1, size_sum _ fun w _ => mul_mem (hwM w) (star_mem (hwM w))]
      refine Finset.sum_eq_zero fun w _ => ?_
      rw [hτ.size_mul_comm (hwM w) (star_mem (hwM w)), hw, he0]
    · exact hτ.size_eq_zero hwM he hw hww hPM hPP hPw hP
  -- and so has the rest, by maximality
  obtain ⟨v, hvM, hv, hve, hqv, h⟩ := exists_partialIsometry_comparison M hM heM
    (sub_mem (one_mem M) hPM) he hPP.one_sub
  rcases h with h | h
  · have hwv : ∀ w ∈ W, star w * v = 0 := fun w hwW => by
      have h1 := congrArg star (hPw ⟨w, hwW⟩)
      rw [star_mul, hPP.isSelfAdjoint.star_eq] at h1
      rw [← hqv, ← mul_assoc, mul_sub, mul_one, h1, sub_self, zero_mul]
    have hins : insert v W ⊆ W := hW.le_of_ge ⟨?_, ?_⟩ (Set.subset_insert v W)
    · have h1 : v = 0 := by
        rw [← hqv, sub_mul, one_mul, hPw ⟨v, hins (Set.mem_insert v W)⟩, sub_self]
      exact hne (by rw [← h, h1, mul_zero])
    · rintro w (rfl | hwW)
      exacts [⟨hvM, h⟩, hW.prop.1 w hwW]
    · rintro w (rfl | hwW) w' (rfl | hwW') hne'
      · exact absurd rfl hne'
      · simpa using congrArg star (hwv w' hwW')
      · exact hwv w hwW
      · exact hW.prop.2 w hwW w' hwW' hne'
  · have h1 := hτ.size_mono (mul_mem (star_mem hvM) hvM) heM
      (isStarProjection_star_mul_self_of_partialIsometry hv) he (by
        simpa [he.isSelfAdjoint.star_eq, mul_assoc] using congrArg (fun T => star T * v) hve)
    rw [hτ.size_mul_comm (star_mem hvM) hvM, h, size_sub (one_mem M) hPM, hP0, he0, hτ.size_one]
      at h1
    linarith

/-! ### Continuity -/

/-- On the projections under some nonzero projection `f` of `M` a positive trace is at most a
vector functional. -/
theorem IsPositiveTrace.exists_dominated (hτ : IsPositiveTrace τ) :
    ∃ f ∈ M, IsStarProjection f ∧ f ≠ 0 ∧ ∃ ξ : H, ∀ p ∈ M, IsStarProjection p → f * p = p →
      size τ p ≤ (⟪ξ, p ξ⟫_ℂ).re := by
  have : Nontrivial H := by
    by_contra hH
    rw [not_nontrivial_iff_subsingleton] at hH
    have h := hτ.size_one
    rw [Subsingleton.elim (1 : H →L[ℂ] H) 0, size_eq (zero_mem M)] at h
    exact zero_ne_one ((congrArg Complex.re (map_zero τ)).symm.trans h)
  obtain ⟨ξ, hξ⟩ := NormedSpace.exists_lt_norm ℂ H 1
  obtain ⟨W, hW⟩ := zorn_subset {W : Set (H →L[ℂ] H) |
      (∀ p ∈ W, p ∈ M ∧ IsStarProjection p ∧ (⟪ξ, p ξ⟫_ℂ).re < size τ p) ∧
      ∀ p ∈ W, ∀ q ∈ W, p ≠ q → p * q = 0} (by
    intro c hc hch
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · rintro w ⟨s, hs, hws⟩
      exact (hc hs).1 w hws
    · rintro w ⟨s, hs, hws⟩ w' ⟨s', hs', hws'⟩ hne
      rcases hch.total hs hs' with h | h
      · exact (hc hs').2 w (h hws) w' hws' hne
      · exact (hc hs).2 w hws w' (h hws') hne)
  obtain ⟨Q, hQM, hQQ, hQr, hQ⟩ := exists_sumProjection (M := M)
    (r := fun p : W => (p : H →L[ℂ] H)) (fun p => (hW.prop.1 p p.2).1)
    (fun p => (hW.prop.1 p p.2).2.1)
    (fun p q h => hW.prop.2 p p.2 q q.2 fun h' => h (Subtype.ext h'))
  have hle : (⟪ξ, Q ξ⟫_ℂ).re ≤ size τ Q := by
    have h1 : HasSum (fun p : W => (⟪ξ, (p : H →L[ℂ] H) ξ⟫_ℂ).re) (⟪ξ, Q ξ⟫_ℂ).re :=
      ((hQ ξ).mapL (innerSL ℂ ξ)).mapL Complex.reCLM
    refine hasSum_le_of_sum_le h1 fun t => ?_
    have htM : ∀ p ∈ t, (p : H →L[ℂ] H) ∈ M := fun p _ => (hW.prop.1 p p.2).1
    refine (Finset.sum_le_sum fun (p : W) _ => (hW.prop.1 p p.2).2.2.le).trans ?_
    rw [← size_sum t htM]
    refine hτ.size_mono (sum_mem htM) hQM ?_ hQQ (by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => hQr p)
    refine ⟨?_, isSelfAdjoint_sum t fun p _ => (hW.prop.1 p p.2).2.1.isSelfAdjoint⟩
    rw [IsIdempotentElem, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun p hp => (Finset.sum_eq_single_of_mem p hp fun q _ hqp =>
      hW.prop.2 p p.2 q q.2 fun h => hqp (Subtype.ext h.symm)).trans
        (hW.prop.1 p p.2).2.1.isIdempotentElem.eq
  have hf0 : 1 - Q ≠ 0 := fun h => by
    have h1 : (⟪ξ, ξ⟫_ℂ).re = ‖ξ‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) ξ
    rw [← sub_eq_zero.1 h, one_apply_eq_self, hτ.size_one, h1] at hle
    nlinarith
  refine ⟨1 - Q, sub_mem (one_mem M) hQM, hQQ.one_sub, hf0, ξ, fun p hpM hp hfp => ?_⟩
  by_contra hcon
  rw [not_le] at hcon
  have hrp : ∀ r ∈ W, r * p = 0 := fun r hr => by
    have h1 := congrArg star (hQr ⟨r, hr⟩)
    rw [star_mul, hQQ.isSelfAdjoint.star_eq, (hW.prop.1 r hr).2.1.isSelfAdjoint.star_eq] at h1
    rw [← hfp, ← mul_assoc, mul_sub, mul_one, h1, sub_self, zero_mul]
  have hins : insert p W ⊆ W := hW.le_of_ge ⟨?_, ?_⟩ (Set.subset_insert p W)
  · have h1 : p = 0 := by
      rw [← hfp, sub_mul, one_mul, hQr ⟨p, hins (Set.mem_insert p W)⟩, sub_self]
    rw [h1, size_eq (zero_mem M), zero_apply, inner_zero_right] at hcon
    exact hcon.ne (congrArg Complex.re (map_zero τ)).symm
  · rintro r (rfl | hr)
    exacts [⟨hpM, hp, hcon⟩, hW.prop.1 r hr]
  · rintro r (rfl | hr) r' (rfl | hr') hne
    · exact absurd rfl hne
    · have h1 := congrArg star (hrp r' hr')
      rwa [star_mul, hp.isSelfAdjoint.star_eq, (hW.prop.1 r' hr').2.1.isSelfAdjoint.star_eq,
        star_zero] at h1
    · exact hrp r hr
    · exact hW.prop.2 r hr r' hr' hne

/-- The Cauchy-Schwarz inequality of a positive trace, against the identity. -/
theorem IsPositiveTrace.norm_sq_le (hτ : IsPositiveTrace τ) (a : M.toStarSubalgebra) :
    ‖τ a‖ ^ 2 ≤ (τ (star a * a)).re := by
  have h := norm_sq_le_of_star_mul_self_nonneg τ (fun x => by
    have h1 := Complex.le_def.1 (hτ.nonneg x)
    exact ⟨(τ (star x * x)).re, h1.1, Complex.ext rfl h1.2.symm⟩) a
  rwa [hτ.map_one, Complex.one_re, one_mul] at h

/-- A positive trace has norm at most one. -/
theorem IsPositiveTrace.norm_le (hτ : IsPositiveTrace τ) (a : M.toStarSubalgebra) :
    ‖τ a‖ ≤ ‖(a : H →L[ℂ] H)‖ := by
  obtain ⟨b, hb, hba⟩ := exists_star_mul_self_of_le M
    (mul_mem (star_mem a.2) a.2) (star_mul_self_le_norm_sq (a : H →L[ℂ] H))
  refine le_of_sq_le_sq ((hτ.norm_sq_le a).trans ?_) (norm_nonneg _)
  have h1 := (Complex.le_def.1 (hτ.nonneg ⟨b, hb⟩)).1
  have h2 : star (⟨b, hb⟩ : M.toStarSubalgebra) * ⟨b, hb⟩ =
      ((‖(a : H →L[ℂ] H)‖ ^ 2 : ℝ) : ℂ) • 1 - star a * a := Subtype.ext hba
  rw [h2, map_sub, map_smul, hτ.map_one, smul_eq_mul, mul_one, Complex.sub_re, Complex.zero_re,
    Complex.ofReal_re] at h1
  linarith

/-- A positive trace that is dominated by a vector functional on the projections under `f` is
dominated by it on all positive operators under `f`: these are limits of averages of projections. -/
theorem IsPositiveTrace.size_le_inner (hτ : IsPositiveTrace τ) {f : H →L[ℂ] H} {ξ : H} (hfM : f ∈ M)
    (hf : IsStarProjection f)
    (hdom : ∀ p ∈ M, IsStarProjection p → f * p = p → size τ p ≤ (⟪ξ, p ξ⟫_ℂ).re) (hy : y ∈ M)
    (h0 : 0 ≤ y) (h1 : y ≤ 1) (hfy : f * y = y) : size τ y ≤ (⟪ξ, y ξ⟫_ℂ).re := by
  have hyf : y * f = y := by
    simpa [hf.isSelfAdjoint.star_eq, h0.isSelfAdjoint.star_eq] using congrArg star hfy
  have hN : ∀ {x}, x ∈ ofCommutant (M.commutant ∪ {f}) ↔ x ∈ M ∧ f * x = x * f := by
    intro x
    rw [mem_ofCommutant_of_star_mem, mem_iff_forall_commutant M]
    · simp only [Set.mem_union, SetLike.mem_coe, Set.mem_singleton_iff, or_imp, forall_and,
        forall_eq]
    · rintro g (hg | rfl)
      exacts [Or.inl (star_mem (S := VonNeumannAlgebra H) hg), Or.inr hf.isSelfAdjoint.star_eq]
  have hval : ∀ {x}, x ∈ M → size τ x ≤ ‖x‖ := fun {x} hx => by
    rw [size_eq hx]
    exact (Complex.re_le_norm _).trans (hτ.norm_le ⟨x, hx⟩)
  have key : ∀ n : ℕ, 0 < n → size τ y ≤ (⟪ξ, y ξ⟫_ℂ).re + (1 + ‖ξ‖ ^ 2) * (n : ℝ)⁻¹ := by
    intro n hn
    obtain ⟨P, hP, hPy⟩ := exists_projections_near _ (hN.2 ⟨hy, hfy.trans hyf.symm⟩) h0 h1 hn
    have hfP : ∀ k, f * P k ∈ M := fun k => mul_mem hfM (hN.1 (hP k).1).1
    have hle : ∀ k, size τ (f * P k) ≤ (⟪ξ, (f * P k) ξ⟫_ℂ).re := fun k => by
      have hc := (hN.1 (hP k).1).2
      exact hdom _ (hfP k) ⟨hf.isIdempotentElem.mul_of_commute hc (hP k).2.isIdempotentElem, by
        rw [isSelfAdjoint_iff, star_mul, hf.isSelfAdjoint.star_eq, (hP k).2.isSelfAdjoint.star_eq,
          hc]⟩ (by rw [← mul_assoc, hf.isIdempotentElem.eq])
    set z : H →L[ℂ] H := ((((n : ℝ)⁻¹ : ℝ) : ℂ)) • ∑ k, f * P k with hz
    have hzM : z ∈ M := M.smul_mem _ (sum_mem fun k _ => hfP k)
    have hyz : ‖y - z‖ ≤ (n : ℝ)⁻¹ := by
      have h2 : y - z = f * (y - (n : ℂ)⁻¹ • ∑ k, P k) := by
        rw [mul_sub, hfy, mul_smul_comm, Finset.mul_sum, hz]
        push_cast
        rfl
      rw [h2]
      exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hf.norm_le).trans hPy)
    have hz1 : size τ z ≤ (⟪ξ, z ξ⟫_ℂ).re := by
      rw [hz, size_smul _ (sum_mem fun k _ => hfP k), size_sum _ fun k _ => hfP k, smul_apply,
        inner_smul_right, sum_apply, inner_sum, Complex.re_ofReal_mul, Complex.re_sum]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hle k) (by positivity)
    have hz2 : (⟪ξ, z ξ⟫_ℂ).re ≤ (⟪ξ, y ξ⟫_ℂ).re + ‖ξ‖ ^ 2 * (n : ℝ)⁻¹ := by
      have h2 : (⟪ξ, (z - y) ξ⟫_ℂ).re ≤ ‖ξ‖ ^ 2 * (n : ℝ)⁻¹ := by
        rw [norm_sub_rev] at hyz
        calc (⟪ξ, (z - y) ξ⟫_ℂ).re ≤ ‖ξ‖ * ‖(z - y) ξ‖ :=
              (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
          _ ≤ ‖ξ‖ * ((n : ℝ)⁻¹ * ‖ξ‖) := by
              gcongr
              exact ((z - y).le_opNorm ξ).trans (by gcongr)
          _ = ‖ξ‖ ^ 2 * (n : ℝ)⁻¹ := by ring
      rw [sub_apply, inner_sub_right, Complex.sub_re] at h2
      linarith
    have hz3 := (hval (sub_mem hy hzM)).trans hyz
    rw [size_sub hy hzM] at hz3
    linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt ((1 + ‖ξ‖ ^ 2) / ε)
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  refine (key n (Nat.cast_pos.1 hn0)).trans (add_le_add_right ?_ _)
  rw [← div_eq_mul_inv, div_le_iff₀ hn0]
  exact ((div_lt_iff₀' hε).1 hn).le

/-- A positive trace that vanishes on `star b * b` vanishes on all multiples of `b`. -/
theorem IsPositiveTrace.map_mul_eq_zero (hτ : IsPositiveTrace τ) {b : M.toStarSubalgebra}
    (hb : τ (star b * b) = 0) (c : M.toStarSubalgebra) : τ (c * b) = 0 := by
  obtain ⟨d, hd, hdc⟩ := exists_star_mul_self_of_le M
    (mul_mem (star_mem c.2) c.2) (star_mul_self_le_norm_sq (c : H →L[ℂ] H))
  have h1 := (Complex.le_def.1 (hτ.nonneg (⟨d, hd⟩ * b))).1
  have h2 : star ((⟨d, hd⟩ : M.toStarSubalgebra) * b) * (⟨d, hd⟩ * b) =
      ((‖(c : H →L[ℂ] H)‖ ^ 2 : ℝ) : ℂ) • (star b * b) - star (c * b) * (c * b) := by
    have h3 : star (⟨d, hd⟩ : M.toStarSubalgebra) * ⟨d, hd⟩ =
        ((‖(c : H →L[ℂ] H)‖ ^ 2 : ℝ) : ℂ) • 1 - star c * c := Subtype.ext hdc
    calc _ = star b * (star (⟨d, hd⟩ : M.toStarSubalgebra) * ⟨d, hd⟩) * b := by
          simp only [star_mul, mul_assoc]
      _ = _ := by
          rw [h3, mul_sub, sub_mul, mul_smul_comm, mul_one, smul_mul_assoc]
          simp only [star_mul, mul_assoc]
  rw [h2, map_sub, map_smul, hb, smul_zero, zero_sub, Complex.neg_re, Complex.zero_re] at h1
  have h3 := (hτ.norm_sq_le (c * b)).trans (neg_nonneg.1 h1)
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h3 (sq_nonneg _)))

/-- On a factor a positive trace is positive on all nonzero positive operators. -/
theorem IsPositiveTrace.eq_zero_of_star_mul_self (hτ : IsPositiveTrace τ) (hM : M.IsFactorB)
    {b : M.toStarSubalgebra} (hb : τ (star b * b) = 0) : b = 0 := by
  by_contra hb0
  have hbM := b.2
  obtain ⟨e, k, heM, hkM, he, he0, -, -, hfix⟩ := exists_gap_projection M
    (mul_mem (star_mem hbM) hbM) (star_mul_self_nonneg (b : H →L[ℂ] H)) fun h =>
      hb0 (Subtype.ext ((CStarRing.star_mul_self_eq_zero_iff _).1 h))
  refine (hτ.size_pos hM heM he he0).ne' ?_
  rw [← hfix, mul_assoc, hτ.size_mul_comm (mul_mem hkM (mul_mem (star_mem hbM) hbM))
    (mul_mem hkM heM), ← mul_assoc, ← mul_assoc, size_eq (mul_mem (mul_mem (mul_mem
      (mul_mem hkM heM) hkM) (star_mem hbM)) hbM)]
  exact congrArg Complex.re (hτ.map_mul_eq_zero hb (⟨k, hkM⟩ * ⟨e, heM⟩ * ⟨k, hkM⟩ * star b))

/-- A positive trace is, on the multiples of some nonzero projection `f`, a matrix coefficient. -/
theorem IsPositiveTrace.exists_inner_eq (hτ : IsPositiveTrace τ) :
    ∃ f : M.toStarSubalgebra, f ≠ 0 ∧ ∃ η ζ : H, ∀ x : M.toStarSubalgebra,
      τ (x * f) = ⟪η, (x : H →L[ℂ] H) ζ⟫_ℂ := by
  obtain ⟨f, hfM, hf, hf0, ξ, hdom⟩ := hτ.exists_dominated
  -- the bound by the vector `ξ` on the unit ball
  have hunit : ∀ b : M.toStarSubalgebra, (b : H →L[ℂ] H) * f = b → ‖(b : H →L[ℂ] H)‖ = 1 →
      ‖τ b‖ ≤ ‖(b : H →L[ℂ] H) ξ‖ := fun b hbf hb => by
    have h1 := star_mul_self_le_norm_sq (b : H →L[ℂ] H)
    rw [hb, one_pow, Complex.ofReal_one, one_smul] at h1
    have h2 := hτ.size_le_inner hfM hf hdom (mul_mem (star_mem b.2) b.2)
      (star_mul_self_nonneg (b : H →L[ℂ] H)) h1 (by
        rw [← mul_assoc]
        exact congrArg (· * (b : H →L[ℂ] H))
          (by simpa [hf.isSelfAdjoint.star_eq] using congrArg star hbf))
    have h3 : (⟪ξ, (star (b : H →L[ℂ] H) * (b : H →L[ℂ] H)) ξ⟫_ℂ).re =
        ‖(b : H →L[ℂ] H) ξ‖ ^ 2 := by
      rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right]
      exact inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [size_eq (mul_mem (star_mem b.2) b.2), h3] at h2
    exact le_of_sq_le_sq ((hτ.norm_sq_le b).trans h2) (norm_nonneg _)
  have hle : ∀ x : M.toStarSubalgebra, ‖τ (x * ⟨f, hfM⟩)‖ ≤ 1 * ‖(x : H →L[ℂ] H) (f ξ)‖ := by
    intro x
    rw [one_mul]
    set a : M.toStarSubalgebra := x * ⟨f, hfM⟩ with ha
    have haf : (a : H →L[ℂ] H) * f = a := by
      change (x : H →L[ℂ] H) * f * f = x * f
      rw [mul_assoc, hf.isIdempotentElem.eq]
    rcases eq_or_ne a 0 with h0 | h0
    · rw [h0, map_zero, norm_zero]
      exact norm_nonneg _
    have hc : ‖(a : H →L[ℂ] H)‖ ≠ 0 := norm_ne_zero_iff.2 fun h => h0 (Subtype.ext h)
    have hs : (((‖(a : H →L[ℂ] H)‖⁻¹ : ℂ) • a : M.toStarSubalgebra) : H →L[ℂ] H) =
        (‖(a : H →L[ℂ] H)‖⁻¹ : ℂ) • (a : H →L[ℂ] H) := rfl
    have h1 := hunit ((‖(a : H →L[ℂ] H)‖⁻¹ : ℂ) • a) (by rw [hs, smul_mul_assoc, haf])
      (by rw [hs, norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hc])
    rw [map_smul, norm_smul, hs, smul_apply, norm_smul] at h1
    exact le_of_mul_le_mul_left h1 (by
      rw [norm_inv, Complex.norm_real, norm_norm]
      positivity)
  let e : M.toStarSubalgebra →ₗ[ℂ] H :=
    { toFun := fun x => (x : H →L[ℂ] H) (f ξ)
      map_add' := fun x y => rfl
      map_smul' := fun c x => rfl }
  obtain ⟨η, hη⟩ := exists_forall_inner_eq e (τ.comp (LinearMap.mulRight ℂ ⟨f, hfM⟩)) ⟨1, hle⟩
  exact ⟨⟨f, hfM⟩, fun h => hf0 (congrArg Subtype.val h), η, f ξ, fun x => (hη x).symm⟩

/-- **Every positive trace of a factor is a tracial state**: it is faithful and continuous for the
weak operator topology. -/
theorem IsPositiveTrace.isTracialState (hτ : IsPositiveTrace τ) (hM : M.IsFactorB) :
    M.IsTracialState τ := by
  obtain ⟨f, hf0, η, ζ, hf⟩ := hτ.exists_inner_eq
  -- the span of the matrix coefficients is stable under multiplication in the argument
  let ω : H × H → M.toStarSubalgebra →ₗ[ℂ] ℂ := fun p =>
    { toFun := fun x => ⟪p.1, (x : H →L[ℂ] H) p.2⟫_ℂ
      map_add' := fun x y => inner_add_right _ _ _
      map_smul' := fun c x => inner_smul_right _ _ _ }
  let V : Submodule ℂ (M.toStarSubalgebra →ₗ[ℂ] ℂ) := Submodule.span ℂ (Set.range ω)
  have hleft : ∀ m : M.toStarSubalgebra,
      V ≤ V.comap (LinearMap.lcomp ℂ ℂ (LinearMap.mulLeft ℂ m)) := fun m => Submodule.span_le.2 (by
    rintro _ ⟨p, rfl⟩
    refine Submodule.subset_span ⟨(star (m : H →L[ℂ] H) p.1, p.2), LinearMap.ext fun x => ?_⟩
    change ⟪star (m : H →L[ℂ] H) p.1, (x : H →L[ℂ] H) p.2⟫_ℂ = ⟪p.1, (m : H →L[ℂ] H) (x.1 p.2)⟫_ℂ
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left])
  have hright : ∀ m : M.toStarSubalgebra,
      V ≤ V.comap (LinearMap.lcomp ℂ ℂ (LinearMap.mulRight ℂ m)) := fun m => Submodule.span_le.2 (by
    rintro _ ⟨p, rfl⟩
    exact Submodule.subset_span ⟨(p.1, (m : H →L[ℂ] H) p.2), rfl⟩)
  -- so is the set of the operators `x` for which `τ (x ·)` lies in this span
  obtain ⟨h1, hV⟩ := one_mem_of_isFactor_of_trace M hM (size τ) (fun x hx y hy => size_add hx hy)
    (fun x hx => hτ.size_mul_comm (star_mem hx) hx) (fun e he hee h0 => hτ.size_pos hM he hee h0)
    {x | ∃ h : x ∈ M, τ.comp (LinearMap.mulLeft ℂ ⟨x, h⟩) ∈ V}
    (by
      rintro x ⟨hx, hxV⟩ y ⟨hy, hyV⟩
      refine ⟨add_mem hx hy, ?_⟩
      convert V.add_mem hxV hyV using 1
      exact LinearMap.ext fun z =>
        (congrArg τ (add_mul (⟨x, hx⟩ : M.toStarSubalgebra) ⟨y, hy⟩ z)).trans (map_add τ _ _))
    (by
      rintro m hm x ⟨hx, hxV⟩
      refine ⟨mul_mem hm hx, ?_⟩
      convert Submodule.mem_comap.1 (hright ⟨m, hm⟩ hxV) using 1
      exact LinearMap.ext fun z =>
        (congrArg τ (mul_assoc (⟨m, hm⟩ : M.toStarSubalgebra) ⟨x, hx⟩ z)).trans
          ((hτ.map_mul_comm _ _).trans (congrArg τ (mul_assoc _ _ _))))
    (by
      rintro m hm x ⟨hx, hxV⟩
      refine ⟨mul_mem hx hm, ?_⟩
      convert Submodule.mem_comap.1 (hleft ⟨m, hm⟩ hxV) using 1
      exact LinearMap.ext fun z => congrArg τ (mul_assoc (⟨x, hx⟩ : M.toStarSubalgebra) ⟨m, hm⟩ z))
    ⟨f, ⟨f.2, Submodule.subset_span ⟨(η, ζ), LinearMap.ext fun z =>
      ((hτ.map_mul_comm f z).trans (hf z)).symm⟩⟩, f.2, fun h => hf0 (Subtype.ext h)⟩
  replace hV : τ ∈ V := by
    convert hV using 1
    exact LinearMap.ext fun z => (congrArg τ (one_mul z)).symm
  let _ : TopologicalSpace M.toStarSubalgebra := TopologicalSpace.induced
    (fun x : M.toStarSubalgebra => ContinuousLinearMapWOT.ofCLM (x : H →L[ℂ] H)) inferInstance
  have hcont : ∀ φ ∈ V, Continuous φ := fun φ hφ => by
    refine Submodule.span_induction
      (p := fun (φ : M.toStarSubalgebra →ₗ[ℂ] ℂ) _ => Continuous φ) ?_ ?_ ?_ ?_ hφ
    · rintro _ ⟨p, rfl⟩
      exact continuous_inner_apply M p.2 p.1
    · exact continuous_const
    · exact fun φ ψ _ _ h h' => h.add h'
    · exact fun c φ _ h => h.const_smul c
  refine ⟨hcont τ hV, fun A hA => ?_, hτ.map_one, fun A B => ?_⟩
  · obtain ⟨b, hb, hb0, hAb⟩ := exists_eq_star_mul_self_of_pos M A.2 hA
    have hA' : A = star (⟨b, hb⟩ : M.toStarSubalgebra) * ⟨b, hb⟩ := Subtype.ext hAb
    rw [hA']
    exact (hτ.nonneg _).lt_of_ne fun h => hb0 (congrArg Subtype.val
      (hτ.eq_zero_of_star_mul_self hM h.symm))
  · rw [map_sub, hτ.map_mul_comm A B, sub_self]

/-- **Factors of type II₁ in Banica's form.** A von Neumann algebra is a factor of type II₁ exactly
when it is infinite-dimensional, has trivial centre and has a trace: a positive functional, one at
the identity, with `τ (a * b) = τ (b * a)`. The normality and the faithfulness that
`VonNeumannAlgebra.IsIIOneFactor` asks of the trace are no restriction. -/
theorem isIIOneFactor_iff_exists_isPositiveTrace :
    M.IsIIOneFactor ↔ ¬ FiniteDimensional ℂ M.toStarSubalgebra ∧ M.IsFactorB ∧
      ∃ τ : M.toStarSubalgebra →ₗ[ℂ] ℂ, IsPositiveTrace τ := by
  constructor
  · rintro ⟨hM, hdim, τ, hτ⟩
    obtain ⟨τ', hτ', -⟩ := hM.exists_isTracialState_of_isTrace hτ
    refine ⟨hdim, hM, τ', hτ'.map_one, hτ'.map_mul_comm, fun a => ?_⟩
    exact hτ'.nonneg (star_mul_self_nonneg (a : H →L[ℂ] H))
  · rintro ⟨hdim, hM, τ, hτ⟩
    obtain ⟨τ', hτ', -⟩ := (hτ.isTracialState hM).exists_isTrace
    exact ⟨hM, hdim, τ', hτ'⟩

end Checks.FactorTrace
