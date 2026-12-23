import Canon.CobordismGeneral.FramedFunctions.Proofs.Euclidean.FibreCalculus
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.SmoothFrames
import Canon.CobordismLow.DimensionTwo.Proofs.Generic.LieDeriv

/-!
# Small functions with a large second derivative on zeros of finite order

Let `h` be a family of functions on a vector space, smooth along fibres, and `v` a vector. Where
`h = 0` and `∂_v h ≠ 0` the ridge `δ c κ √(δ² + h²)`, with `κ` a cut-off, is small with all its
first derivatives, its second derivative along `v` is at most slightly negative anywhere, and is
about `c (∂_v h)²` on those points. So on a compact set of zeros of finite order of a family along
`v`, the zeros of the highest order being simple zeros of a derivative, a sum of ridges is small
in the first order and as convex as wished along `v`, while nowhere concave by more than a given
amount. No property of the zero set besides compactness and finite order enters.

## Main definitions

* `CobordismGeneral.FramedFunctions.ridge`: the ridge.

## Main results

* `CobordismGeneral.FramedFunctions.exists_ridge_bound`: the size of a ridge.
* `CobordismGeneral.FramedFunctions.exists_ridge`: one ridge.
* `CobordismGeneral.FramedFunctions.exists_convex_of_finiteOrder`: zeros of finite order.
-/

open Set Filter Canon.Bordism
open CobordismLow.DimensionTwo (lieIter)
open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral.FramedFunctions

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace P]

/-- A non-negative cut-off with compact support in an open set, one on a compact part of it. -/
theorem exists_nonneg_cutoff [FiniteDimensional ℝ E] [T2Space P] [CompactSpace P]
    {C U : Set (E × P)} (hC : IsCompact C) (hU : IsOpen U) (hCU : C ⊆ U) :
    ∃ κ : E × P → ℝ, IsSmoothAlongFibres κ univ ∧ IsCompact (tsupport κ) ∧ tsupport κ ⊆ U ∧
      (∀ q, 0 ≤ κ q) ∧ ∀ q ∈ C, κ q = 1 := by
  have := FiniteDimensional.proper ℝ E
  obtain ⟨L, hL, hCL, hLU⟩ := exists_compact_between hC hU hCU
  choose β V hβ hβ01 hβU hV hqV hβV using fun q : C ↦
    CobordismLow.DimensionTwo.Framed.exists_bump isOpen_interior (hCL q.2)
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover V hV fun q hq ↦ mem_iUnion.2 ⟨⟨q, hq⟩, hqV _⟩
  have hsum : IsSmoothAlongFibres (fun q ↦ ∑ i ∈ t, β i q) univ :=
    HigherBord.isSmoothAlongFibres_sum t fun i _ ↦ hβ i
  refine ⟨fun q ↦ Real.smoothTransition (∑ i ∈ t, β i q),
    IsSmoothAlongFibres.comp_contDiff Real.smoothTransition.contDiff hsum isOpen_univ, ?_⟩
  have hsupp : tsupport (fun q ↦ Real.smoothTransition (∑ i ∈ t, β i q)) ⊆ L :=
    closure_minimal (fun q hq ↦ by
      by_contra h
      refine hq (Real.smoothTransition.zero_of_nonpos (le_of_eq (Finset.sum_eq_zero ?_)))
      exact fun i _ ↦ image_eq_zero_of_notMem_tsupport fun h' ↦ h (interior_subset (hβU i h')))
      hL.isClosed
  refine ⟨hL.of_isClosed_subset (isClosed_tsupport _) hsupp, hsupp.trans hLU,
    fun _ ↦ Real.smoothTransition.nonneg _, fun q hq ↦ Real.smoothTransition.one_of_one_le ?_⟩
  obtain ⟨i, hi, hqi⟩ := mem_iUnion₂.1 (ht hq)
  exact (le_of_eq (hβV i hqi).symm).trans
    (Finset.single_le_sum (f := fun i ↦ β i q) (fun i _ ↦ (hβ01 i q).1) hi)

/-- The ridge along the zeros of `h`, cut off by `κ`, of width `δ` and height `c`. -/
def ridge (κ h : E × P → ℝ) (c δ : ℝ) (q : E × P) : ℝ :=
  c * δ * (κ q * √(δ ^ 2 + h q ^ 2))

variable {κ h : E × P → ℝ} {c δ : ℝ}

/-- A ridge of positive width is smooth along fibres. -/
theorem isSmoothAlongFibres_ridge (hκ : IsSmoothAlongFibres κ univ)
    (hh : IsSmoothAlongFibres h univ) (hδ : δ ≠ 0) :
    IsSmoothAlongFibres (ridge κ h c δ) univ := by
  refine IsSmoothAlongFibres.comp_contDiff (f := fun q ↦ (κ q, h q))
    (g := fun x : ℝ × ℝ ↦ c * δ * (x.1 * √(δ ^ 2 + x.2 ^ 2))) ?_ (hκ.prodMk hh) isOpen_univ
  exact contDiff_const.mul (contDiff_fst.mul
    ((contDiff_const.add (contDiff_snd.pow 2)).sqrt fun x ↦ by positivity))

/-- The derivative of a ridge along fibres. -/
theorem fibreDeriv_ridge (hκ : IsSmoothAlongFibres κ univ) (hh : IsSmoothAlongFibres h univ)
    (hδ : δ ≠ 0) (q : E × P) :
    fibreDeriv (ridge κ h c δ) q = (c * δ * √(δ ^ 2 + h q ^ 2)) • fibreDeriv κ q +
      (c * δ * κ q * (h q / √(δ ^ 2 + h q ^ 2))) • fibreDeriv h q := by
  have hs : √(δ ^ 2 + h q ^ 2) ≠ 0 := by positivity
  have h₁ := hκ.hasFDerivAt (mem_univ q)
  have h₂ := hh.hasFDerivAt (mem_univ q)
  have h₃ := (((h₂.pow 2).const_add (δ ^ 2)).sqrt (show δ ^ 2 + h q ^ 2 ≠ 0 by positivity))
  refine ((h₁.mul h₃).const_mul (c * δ)).fderiv.trans (ContinuousLinearMap.ext fun w ↦ ?_)
  simp only [add_apply, smul_apply, smul_eq_mul,
    Nat.cast_ofNat, nsmul_eq_mul]
  field_simp
  ring

/-- The second derivative of a ridge along a vector. -/
theorem lieIter_two_ridge (hκ : IsSmoothAlongFibres κ univ) (hh : IsSmoothAlongFibres h univ)
    (hδ : δ ≠ 0) (v : E) (q : E × P) :
    lieIter (fun _ ↦ v) (ridge κ h c δ) 2 q =
      c * δ * (√(δ ^ 2 + h q ^ 2) * lieIter (fun _ ↦ v) κ 2 q +
        h q / √(δ ^ 2 + h q ^ 2) *
          (2 * lieIter (fun _ ↦ v) κ 1 q * lieIter (fun _ ↦ v) h 1 q +
            κ q * lieIter (fun _ ↦ v) h 2 q) +
        κ q * δ ^ 2 * lieIter (fun _ ↦ v) h 1 q ^ 2 / √(δ ^ 2 + h q ^ 2) ^ 3) := by
  obtain ⟨e, p⟩ := q
  have hV : IsSmoothAlongFibres (fun _ : E × P ↦ v) univ := HigherBord.isSmoothAlongFibres_const v
  have hline : HasDerivAt (fun r : ℝ ↦ e + r • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add e
  have hd : ∀ (g : E × P → ℝ), IsSmoothAlongFibres g univ → ∀ i,
      HasDerivAt (fun r : ℝ ↦ lieIter (fun _ ↦ v) g i (e + r • v, p))
        (lieIter (fun _ ↦ v) g (i + 1) (e, p)) 0 := fun g hg i ↦ by
    have := CobordismLow.DimensionTwo.hasDerivAt_lieIter (V := fun _ : E × P ↦ v) (f := g)
      (i := i) (p := p) (γ := fun r : ℝ ↦ e + r • v) (s := 0)
      (((CobordismLow.DimensionTwo.isSmoothAlongFibres_lieIter hg hV isOpen_univ
        i).hasFDerivAt (mem_univ (e + (0 : ℝ) • v, p))).differentiableAt) hline
    simpa using this
  have hκ₀ : HasDerivAt (fun r : ℝ ↦ κ (e + r • v, p)) (lieIter (fun _ ↦ v) κ 1 (e, p)) 0 :=
    hd κ hκ 0
  have hh₀ : HasDerivAt (fun r : ℝ ↦ h (e + r • v, p)) (lieIter (fun _ ↦ v) h 1 (e, p)) 0 :=
    hd h hh 0
  have hS := ((hh₀.pow 2).const_add (δ ^ 2)).sqrt
    (show δ ^ 2 + h (e + (0 : ℝ) • v, p) ^ 2 ≠ 0 by positivity)
  have hsum := (((hS.mul (hd κ hκ 1)).add (((hκ₀.mul hh₀).div hS
    (show √(δ ^ 2 + h (e + (0 : ℝ) • v, p) ^ 2) ≠ 0 by positivity)).mul (hd h hh 1)))).const_mul
      (c * δ)
  have he : (fun r : ℝ ↦ lieIter (fun _ ↦ v) (ridge κ h c δ) 1 (e + r • v, p)) = fun r ↦
      c * δ * (√(δ ^ 2 + h (e + r • v, p) ^ 2) * lieIter (fun _ ↦ v) κ 1 (e + r • v, p) +
        κ (e + r • v, p) * h (e + r • v, p) / √(δ ^ 2 + h (e + r • v, p) ^ 2) *
          lieIter (fun _ ↦ v) h 1 (e + r • v, p)) := funext fun r ↦ by
    change fibreDeriv (ridge κ h c δ) (e + r • v, p) v = _
    rw [fibreDeriv_ridge hκ hh hδ]
    simp only [add_apply, smul_apply, smul_eq_mul]
    change _ = c * δ * (_ * fibreDeriv κ (e + r • v, p) v +
      _ * fibreDeriv h (e + r • v, p) v)
    ring
  refine ((hd _ (isSmoothAlongFibres_ridge hκ hh hδ) 1).unique (he ▸ hsum)).trans ?_
  have hs : √(δ ^ 2 + h (e, p) ^ 2) ≠ 0 := by positivity
  have hsq : √(δ ^ 2 + h (e, p) ^ 2) ^ 2 = δ ^ 2 + h (e, p) ^ 2 :=
    Real.sq_sqrt (by positivity)
  simp only [zero_smul, add_zero, Pi.mul_apply, Pi.pow_apply, Pi.div_apply, Nat.cast_ofNat,
    Nat.add_one_sub_one, pow_one]
  field_simp
  rw [hsq]
  ring

/-- Iterated derivatives along a vector vanish off the support. -/
theorem lieIter_eq_zero_off {f : E × P → ℝ} (v : E) (i : ℕ) {q : E × P} (hq : q ∉ tsupport f) :
    lieIter (fun _ ↦ v) f i q = 0 := by
  induction i generalizing q with
  | zero => exact image_eq_zero_of_notMem_tsupport hq
  | succ i ih =>
    change fibreDeriv (lieIter (fun _ ↦ v) f i) q v = 0
    simp [fibreDeriv_eq_zero_off (isClosed_tsupport f) (fun p hp ↦ ih hp) q hq]

/-- The width in the root bounds the quotient, and a width at most one the root. -/
theorem abs_div_sqrt_le (hδ : 0 < δ) (hδ1 : δ ≤ 1) (x : ℝ) :
    |x / √(δ ^ 2 + x ^ 2)| ≤ 1 ∧ √(δ ^ 2 + x ^ 2) ≤ 1 + |x| := by
  have hs0 : 0 < √(δ ^ 2 + x ^ 2) := by positivity
  refine ⟨?_, ?_⟩
  · rw [abs_div, abs_of_pos hs0, div_le_one hs0]
    exact Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg δ))
  · rw [Real.sqrt_le_left (by positivity)]
    nlinarith [sq_abs x, abs_nonneg x]

/-- A ridge and its derivatives are of the order of its width times its height, but for the
convexity along `v` where `h` vanishes. -/
theorem exists_ridge_bound (v : E) (hκ : IsSmoothAlongFibres κ univ)
    (hκc : IsCompact (tsupport κ)) (hκ0 : ∀ q, 0 ≤ κ q) (hh : IsSmoothAlongFibres h univ) :
    ∃ M, 0 ≤ M ∧ ∀ c δ : ℝ, 0 < c → 0 < δ → δ ≤ 1 → ∀ q,
      |ridge κ h c δ q| ≤ c * δ * M ∧ ‖fibreDeriv (ridge κ h c δ) q‖ ≤ c * δ * M ∧
      -(c * δ * M) ≤ lieIter (fun _ ↦ v) (ridge κ h c δ) 2 q ∧
      (h q = 0 → c * κ q * lieIter (fun _ ↦ v) h 1 q ^ 2 - c * δ * M ≤
        lieIter (fun _ ↦ v) (ridge κ h c δ) 2 q) := by
  set D : (E × P → ℝ) → ℕ → E × P → ℝ := lieIter fun _ ↦ v
  have hD : ∀ g, IsSmoothAlongFibres g univ → ∀ i, Continuous (D g i) := fun g hg i ↦
    continuousOn_univ.1 (CobordismLow.DimensionTwo.isSmoothAlongFibres_lieIter hg
      (HigherBord.isSmoothAlongFibres_const v) isOpen_univ i).continuousOn
  let Φ : E × P → ℝ := fun q ↦ (1 + |h q|) * (|κ q| + |D κ 2 q| + ‖fibreDeriv κ q‖) +
    (2 * (|D κ 1 q| * |D h 1 q|) + |κ q| * |D h 2 q|) + |κ q| * ‖fibreDeriv h q‖
  have hΦ : Continuous Φ := by
    have hκ' := continuousOn_univ.1 hκ.continuousOn
    have hh' := continuousOn_univ.1 hh.continuousOn
    have hdκ := continuousOn_univ.1 (hκ.fibreDeriv isOpen_univ).continuousOn
    have hdh := continuousOn_univ.1 (hh.fibreDeriv isOpen_univ).continuousOn
    have hκ₁ := hD κ hκ 1
    have hκ₂ := hD κ hκ 2
    have hh₁ := hD h hh 1
    have hh₂ := hD h hh 2
    fun_prop
  obtain ⟨M, hM, hΦM⟩ := exists_norm_le_of_support hΦ.continuousOn hκc fun q hq ↦ by
    have h := lieIter_eq_zero_off (f := κ) v
    simp [Φ, D, image_eq_zero_of_notMem_tsupport hq, h 1 hq, h 2 hq,
      fibreDeriv_eq_zero_off (isClosed_tsupport κ) (fun p ↦ image_eq_zero_of_notMem_tsupport) q hq]
  refine ⟨M, hM, fun c δ hc hδ hδ1 q ↦ ?_⟩
  have hcδ : 0 < c * δ := mul_pos hc hδ
  have hΦq : Φ q ≤ M := (le_abs_self _).trans (hΦM q)
  set s := √(δ ^ 2 + h q ^ 2) with hs
  have hs0 : 0 < s := by positivity
  obtain ⟨hgs, hsB⟩ := abs_div_sqrt_le hδ hδ1 (h q)
  rw [← hs] at hgs hsB
  have key : c * δ * (κ q * δ ^ 2 * D h 1 q ^ 2 / s ^ 3) - c * δ * M ≤
      D (ridge κ h c δ) 2 q := by
    have h₁ : |s * D κ 2 q + h q / s * (2 * D κ 1 q * D h 1 q + κ q * D h 2 q)| ≤ M := by
      calc _ ≤ s * |D κ 2 q| + 1 * (2 * (|D κ 1 q| * |D h 1 q|) + |κ q| * |D h 2 q|) := by
            refine (abs_add_le _ _).trans (add_le_add (by rw [abs_mul, abs_of_pos hs0]) ?_)
            rw [abs_mul]
            refine mul_le_mul hgs ((abs_add_le _ _).trans_eq ?_) (abs_nonneg _) zero_le_one
            rw [abs_mul, abs_mul, abs_mul, abs_two, mul_assoc]
        _ ≤ (1 + |h q|) * |D κ 2 q| +
            1 * (2 * (|D κ 1 q| * |D h 1 q|) + |κ q| * |D h 2 q|) := by gcongr
        _ ≤ Φ q := by
            simp only [Φ]
            nlinarith [abs_nonneg (h q), abs_nonneg (κ q), norm_nonneg (fibreDeriv κ q),
              norm_nonneg (fibreDeriv h q)]
        _ ≤ M := hΦq
    simp only [D, lieIter_two_ridge hκ hh hδ.ne', ← hs] at h₁ ⊢
    nlinarith [abs_le.1 h₁]
  refine ⟨?_, ?_, ?_, fun h0 ↦ ?_⟩
  · calc |ridge κ h c δ q| = c * δ * (s * |κ q|) := by
          rw [ridge, abs_mul, abs_mul, abs_mul, abs_of_pos hc, abs_of_pos hδ, abs_of_pos hs0]
          ring
      _ ≤ c * δ * M := by
          gcongr
          refine le_trans ?_ hΦq
          simp only [Φ]
          nlinarith [abs_nonneg (h q), abs_nonneg (κ q), abs_nonneg (D κ 2 q),
            norm_nonneg (fibreDeriv κ q), norm_nonneg (fibreDeriv h q), abs_nonneg (D κ 1 q),
            abs_nonneg (D h 1 q), abs_nonneg (D h 2 q)]
  · rw [fibreDeriv_ridge hκ hh hδ.ne']
    calc _ ≤ ‖(c * δ * s) • fibreDeriv κ q‖ + ‖(c * δ * κ q * (h q / s)) • fibreDeriv h q‖ :=
          norm_add_le _ _
      _ ≤ c * δ * (1 + |h q|) * ‖fibreDeriv κ q‖ + c * δ * |κ q| * 1 * ‖fibreDeriv h q‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos (by positivity : (0 : ℝ) < c * δ * s), abs_mul, abs_mul _ (κ q),
            abs_of_pos hcδ]
          gcongr
      _ = c * δ * ((1 + |h q|) * ‖fibreDeriv κ q‖ + |κ q| * ‖fibreDeriv h q‖) := by ring
      _ ≤ c * δ * M := by
          gcongr
          refine le_trans ?_ hΦq
          simp only [Φ]
          nlinarith [abs_nonneg (h q), abs_nonneg (κ q), abs_nonneg (D κ 2 q),
            abs_nonneg (D κ 1 q), abs_nonneg (D h 1 q), abs_nonneg (D h 2 q)]
  · refine le_trans ?_ key
    rw [neg_eq_zero_sub]
    gcongr
    exact mul_nonneg hcδ.le (div_nonneg
      (mul_nonneg (mul_nonneg (hκ0 q) (sq_nonneg δ)) (sq_nonneg _)) (by positivity))
  · refine le_of_eq_of_le ?_ key
    have : s = δ := by simp [hs, h0, Real.sqrt_sq hδ.le]
    rw [this]
    field_simp

/-- A function smooth near a compact set of its simple zeros along `v` is there a function smooth
everywhere with those simple zeros. -/
theorem exists_smooth_simpleZeros [FiniteDimensional ℝ E] [T2Space P] [CompactSpace P] (v : E)
    {U : Set (E × P)} (hU : IsOpen U) (hh : IsSmoothAlongFibres h U) {K : Set (E × P)}
    (hK : IsCompact K) (hKU : K ⊆ U)
    (hzero : ∀ q ∈ K, h q = 0 ∧ lieIter (fun _ ↦ v) h 1 q ≠ 0) :
    ∃ g : E × P → ℝ, IsSmoothAlongFibres g univ ∧
      ∀ q ∈ K, g q = 0 ∧ lieIter (fun _ ↦ v) g 1 q ≠ 0 := by
  obtain ⟨χ, hχ, hχc, hχU, -, hχ1⟩ := exists_nonneg_cutoff hK hU hKU
  refine ⟨fun q ↦ χ q * h q, IsSmoothAlongFibres.of_local fun q _ ↦ ?_, fun q hq ↦ ?_⟩
  · by_cases hq : q ∈ U
    · exact ⟨U, hU, hq, HigherBord.isSmoothAlongFibres_smul hU (hχ.mono (subset_univ _)) hh⟩
    · refine ⟨(tsupport χ)ᶜ, (isClosed_tsupport χ).isOpen_compl, fun h' ↦ hq (hχU h'),
        (HigherBord.isSmoothAlongFibres_const (0 : ℝ)).congr (isClosed_tsupport χ).isOpen_compl
          fun p hp ↦ ?_⟩
      simp [image_eq_zero_of_notMem_tsupport hp]
  · have h₀ := (hzero q hq).1
    refine ⟨by simp [h₀], ?_⟩
    have hd : HasFDerivAt (fun e ↦ χ (e, q.2) * h (e, q.2)) _ q.1 :=
      (hχ.hasFDerivAt (mem_univ q)).mul (hh.hasFDerivAt (hKU hq))
    change fderiv ℝ (fun e ↦ χ (e, q.2) * h (e, q.2)) q.1 v ≠ 0
    rw [hd.fderiv]
    simpa [h₀, hχ1 q hq, lieIter] using (hzero q hq).2

/-- **One ridge.** On a compact set of simple zeros of `h` along `v` some function supported
near it, small in first order and nearly nowhere concave along `v`, is as convex as wished. -/
theorem exists_ridge [FiniteDimensional ℝ E] [T2Space P] [CompactSpace P] (v : E)
    {U : Set (E × P)} (hU : IsOpen U) (hh : IsSmoothAlongFibres h U) {K : Set (E × P)}
    (hK : IsCompact K) (hKU : K ⊆ U)
    (hzero : ∀ q ∈ K, h q = 0 ∧ lieIter (fun _ ↦ v) h 1 q ≠ 0) (A : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ ψ : E × P → ℝ, IsSmoothAlongFibres ψ univ ∧ IsCompact (tsupport ψ) ∧ tsupport ψ ⊆ U ∧
      (∀ q, |ψ q| ≤ η ∧ ‖fibreDeriv ψ q‖ ≤ η ∧ -η ≤ lieIter (fun _ ↦ v) ψ 2 q) ∧
      ∀ q ∈ K, A < lieIter (fun _ ↦ v) ψ 2 q := by
  obtain ⟨κ, hκ, hκc, hκU, hκ0, hκ1⟩ := exists_nonneg_cutoff hK hU hKU
  obtain ⟨g, hg, hgK⟩ := exists_smooth_simpleZeros v hU hh hK hKU hzero
  obtain ⟨M, hM, hbd⟩ := exists_ridge_bound v hκ hκc hκ0 hg
  obtain ⟨μ, hμ, hμK⟩ : ∃ μ > 0, ∀ q ∈ K, μ ≤ lieIter (fun _ ↦ v) g 1 q ^ 2 :=
    hK.exists_forall_le' (((CobordismLow.DimensionTwo.isSmoothAlongFibres_lieIter hg
      (HigherBord.isSmoothAlongFibres_const v) isOpen_univ 1).continuousOn.mono
        (subset_univ _)).pow 2) fun q hq ↦ sq_pos_iff.2 (hgK q hq).2
  set c := (|A| + η + 1) / μ
  have hc : 0 < c := div_pos (by positivity) hμ
  set δ := min 1 (η / (c * M + 1))
  have hδ : 0 < δ := lt_min one_pos (div_pos hη (by positivity))
  have hδη : c * δ * M ≤ η :=
    calc c * δ * M = δ * (c * M) := by ring
      _ ≤ η / (c * M + 1) * (c * M + 1) := by
          gcongr
          exacts [min_le_right _ _, by linarith]
      _ = η := div_mul_cancel₀ _ (by positivity)
  have hsub : tsupport (ridge κ g c δ) ⊆ tsupport κ := closure_mono fun q hq ↦
    Function.mem_support.2 fun h' ↦ Function.mem_support.1 hq (by simp [ridge, h'])
  refine ⟨ridge κ g c δ, isSmoothAlongFibres_ridge hκ hg hδ.ne',
    hκc.of_isClosed_subset (isClosed_tsupport _) hsub, hsub.trans hκU, fun q ↦ ?_, fun q hq ↦ ?_⟩
  · obtain ⟨h₁, h₂, h₃, -⟩ := hbd c δ hc hδ (min_le_left _ _) q
    exact ⟨h₁.trans hδη, h₂.trans hδη, (neg_le_neg hδη).trans h₃⟩
  · have h₄ := (hbd c δ hc hδ (min_le_left _ _) q).2.2.2 (hgK q hq).1
    have h₂ : |A| + η + 1 ≤ c * lieIter (fun _ ↦ v) g 1 q ^ 2 :=
      calc |A| + η + 1 = c * μ := (div_mul_cancel₀ _ hμ.ne').symm
        _ ≤ _ := by gcongr; exact hμK q hq
    rw [hκ1 q hq, mul_one] at h₄
    linarith [le_abs_self A]

/-- **Zeros of finite order.** On a compact set of zeros of finite order along `v` some function
supported near it, small in first order and nearly nowhere concave along `v`, is as convex as
wished. -/
theorem exists_convex_of_finiteOrder [FiniteDimensional ℝ E] [T2Space P] [CompactSpace P]
    (v : E) {U : Set (E × P)} (hU : IsOpen U) {f : E × P → ℝ} (hf : IsSmoothAlongFibres f U)
    {Z : Set (E × P)} (hZ : IsCompact Z) (hZU : Z ⊆ U)
    (hfin : ∀ q ∈ Z, f q = 0 ∧ ∃ i, lieIter (fun _ ↦ v) f i q ≠ 0) (A : ℝ) {η : ℝ}
    (hη : 0 < η) :
    ∃ ψ : E × P → ℝ, IsSmoothAlongFibres ψ univ ∧ IsCompact (tsupport ψ) ∧ tsupport ψ ⊆ U ∧
      (∀ q, |ψ q| ≤ η ∧ ‖fibreDeriv ψ q‖ ≤ η ∧ -η ≤ lieIter (fun _ ↦ v) ψ 2 q) ∧
      ∀ q ∈ Z, A < lieIter (fun _ ↦ v) ψ 2 q := by
  have hV : ∀ O : Set (E × P), IsSmoothAlongFibres (fun _ : E × P ↦ v) O := fun _ ↦
    HigherBord.isSmoothAlongFibres_const v
  have hD := fun i ↦ CobordismLow.DimensionTwo.isSmoothAlongFibres_lieIter hf (hV U) hU i
  -- one bound for the orders
  obtain ⟨M, hM⟩ : ∃ M, ∀ q ∈ Z, ∃ i ≤ M, lieIter (fun _ ↦ v) f i q ≠ 0 := by
    obtain ⟨t, ht⟩ := hZ.elim_finite_subcover
      (fun i ↦ U ∩ lieIter (fun _ ↦ v) f i ⁻¹' {x | x ≠ 0})
      (fun i ↦ (hD i).continuousOn.isOpen_inter_preimage hU isOpen_ne) fun q hq ↦ by
        obtain ⟨i, hi⟩ := (hfin q hq).2
        exact mem_iUnion.2 ⟨i, hZU hq, hi⟩
    refine ⟨t.sup id, fun q hq ↦ ?_⟩
    obtain ⟨i, hi, -, hqi⟩ := mem_iUnion₂.1 (ht hq)
    exact ⟨i, Finset.le_sup (f := id) hi, hqi⟩
  replace hfin : ∀ q ∈ Z, f q = 0 := fun q hq ↦ (hfin q hq).1
  induction M generalizing Z A η with
  | zero =>
    refine ⟨fun _ ↦ 0, HigherBord.isSmoothAlongFibres_const 0, by simp [tsupport],
      by simp [tsupport],
      fun q ↦ ⟨by simpa using hη.le, by simpa [fibreDeriv] using hη.le, ?_⟩, fun q hq ↦ ?_⟩
    · simpa [lieIter, fibreDeriv] using hη.le
    · obtain ⟨i, hi, hne⟩ := hM q hq
      obtain rfl : i = 0 := Nat.le_zero.1 hi
      exact (hne (hfin q hq)).elim
  | succ M ih =>
    -- the zeros of the highest order
    set Z' := Z ∩ ⋂ i ∈ Finset.range (M + 1), lieIter (fun _ ↦ v) f i ⁻¹' {0}
    have hZ' : IsCompact Z' := by
      refine hZ.of_isClosed_subset ?_ inter_subset_left
      rw [show Z' = Z ∩ ⋂ i ∈ Finset.range (M + 1), (Z ∩ lieIter (fun _ ↦ v) f i ⁻¹' {0}) by
        ext q; simp +contextual [Z']]
      exact hZ.isClosed.inter (isClosed_biInter fun i _ ↦
        ((hD i).continuousOn.mono hZU).preimage_isClosed_of_isClosed hZ.isClosed
          isClosed_singleton)
    have hsimple : ∀ q ∈ Z', lieIter (fun _ ↦ v) f M q = 0 ∧
        lieIter (fun _ ↦ v) (lieIter (fun _ ↦ v) f M) 1 q ≠ 0 := fun q hq ↦ by
      simp only [Z', mem_inter_iff, mem_iInter, Finset.mem_range, mem_preimage,
        mem_singleton_iff] at hq
      refine ⟨hq.2 M M.lt_succ_self, ?_⟩
      obtain ⟨i, hi, hne⟩ := hM q hq.1
      rcases hi.eq_or_lt with rfl | hlt
      exacts [hne, (hne (hq.2 i hlt)).elim]
    obtain ⟨ψ, hψ, hψc, hψU, hψs, hψA⟩ := exists_ridge v hU (hD M) hZ'
      (inter_subset_left.trans hZU) hsimple (A + η / 2) (half_pos hη)
    set O := {q | A + η / 2 < lieIter (fun _ ↦ v) ψ 2 q}
    have hψ2 := CobordismLow.DimensionTwo.isSmoothAlongFibres_lieIter hψ (hV univ) isOpen_univ 2
    have hO : IsOpen O :=
      isOpen_lt continuous_const (continuousOn_univ.1 hψ2.continuousOn)
    obtain ⟨φ, hφ, hφc, hφU, hφs, hφA⟩ := ih (hZ.diff hO) (sdiff_subset.trans hZU) (A + η / 2)
      (half_pos hη) (fun q hq ↦ by
        obtain ⟨i, hi, hne⟩ := hM q hq.1
        rcases hi.eq_or_lt with rfl | hlt
        · by_contra! hall
          refine hq.2 (hψA q ⟨hq.1, ?_⟩)
          simp only [mem_iInter, Finset.mem_range, mem_preimage, mem_singleton_iff]
          exact fun j hj ↦ hall j (Nat.lt_succ_iff.1 hj)
        · exact ⟨i, Nat.lt_succ_iff.1 hlt, hne⟩) fun q hq ↦ hfin q hq.1
    have hsum : ∀ q, lieIter (fun _ ↦ v) (fun p ↦ ψ p + φ p) 2 q =
        lieIter (fun _ ↦ v) ψ 2 q + lieIter (fun _ ↦ v) φ 2 q := fun q ↦ by
      simpa using CobordismLow.DimensionTwo.lieIter_add_smul hψ hφ (hV univ) isOpen_univ 1 2 q
        (mem_univ q)
    refine ⟨fun p ↦ ψ p + φ p, hψ.add hφ, ?_, ?_, fun q ↦ ⟨?_, ?_, ?_⟩, fun q hq ↦ ?_⟩
    · exact (hψc.union hφc).of_isClosed_subset (isClosed_tsupport _) (tsupport_add ψ φ)
    · exact (tsupport_add ψ φ).trans (union_subset hψU hφU)
    · linarith [abs_add_le (ψ q) (φ q), (hψs q).1, (hφs q).1]
    · have hd : HasFDerivAt (fun e ↦ ψ (e, q.2) + φ (e, q.2)) _ q.1 :=
        (hψ.hasFDerivAt (mem_univ q)).add (hφ.hasFDerivAt (mem_univ q))
      rw [fibreDeriv, hd.fderiv]
      linarith [norm_add_le (fibreDeriv ψ q) (fibreDeriv φ q), (hψs q).2.1, (hφs q).2.1]
    · linarith [hsum q, (hψs q).2.2, (hφs q).2.2]
    · by_cases hqO : q ∈ O
      · linarith [hsum q, hqO.out, (hφs q).2.2]
      · linarith [hsum q, hφA q ⟨hq, hqO⟩, (hψs q).2.2]

end CobordismGeneral.FramedFunctions
