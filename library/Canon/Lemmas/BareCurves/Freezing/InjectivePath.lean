/-
Injective operators with a simple kernel at the end of their path.
-/
import Canon.Lemmas.BareCurves.Freezing.FiniteRank
import Mathlib.Algebra.Module.LinearMap.Index
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic

/-!
# A path of injective operators

Let `A + x • B` be Fredholm operators of index zero, and let the kernel of `A + B` be a line that
vanishes when the operator moves in the direction `C`.  Operators of finite rank make the whole path
injective, from `A` to `A + B + s • C` with a small `s` of one sign: at each time there are at most
two classes of injective operators up to operators of finite rank, and at the end both signs of `s`
give different classes.

## Main result

* `BareCurves.eventually_exists_joinedIn`
-/

open Filter Function Set Topology
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace BareCurves

variable {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {Q : Submodule ℝ (W →L[ℝ] ℝ)} {V₁ : Submodule ℝ V}

/-- An operator of rank one. -/
theorem smulRight_mem_finiteRank {q : W →L[ℝ] ℝ} (hq : q ∈ Q) {v : V} (hv : v ∈ V₁) :
    q.smulRight v ∈ finiteRank Q V₁ :=
  Submodule.subset_span (mem_image2_of_mem hq hv)

/-- Functionals that separate points take all values on a finite-dimensional subspace. -/
private theorem exists_mem_forall_apply_eq {N : Submodule ℝ W} [FiniteDimensional ℝ N]
    (hQ : ∀ w ∈ N, (∀ q ∈ Q, q w = 0) → w = 0) (f : N →ₗ[ℝ] ℝ) : ∃ q ∈ Q, ∀ n : N, q n = f n := by
  let ρ : Q →ₗ[ℝ] Module.Dual ℝ N :=
    (N.subtype.dualMap ∘ₗ ContinuousLinearMap.coeLM ℝ) ∘ₗ Q.subtype
  have h : (LinearMap.range ρ).dualCoannihilator = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun n hn => Subtype.ext (hQ n n.2 fun q hq => ?_)
    exact (Submodule.mem_dualCoannihilator n).1 hn (ρ ⟨q, hq⟩) ⟨_, rfl⟩
  have h1 : LinearMap.range ρ = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := LinearMap.range ρ), h,
      Submodule.dualAnnihilator_bot]
  obtain ⟨q, hq⟩ := LinearMap.range_eq_top.1 h1 f
  exact ⟨q, q.2, fun n => LinearMap.congr_fun hq n⟩

/-- A functional that is not zero on a subspace takes the value one there. -/
private theorem exists_mem_apply_eq_one {η : V →L[ℝ] ℝ} (hη : ¬∀ v ∈ V₁, η v = 0) :
    ∃ v ∈ V₁, η v = 1 := by
  push Not at hη
  obtain ⟨v, hv, h⟩ := hη
  exact ⟨(η v)⁻¹ • v, V₁.smul_mem _ hv, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ h]⟩

/-- Functionals that vanish on the values of an operator of finite rank. -/
private theorem comp_add_eq {T K : W →L[ℝ] V} (hK : K ∈ finiteRank Q V₁) {l : V →L[ℝ] ℝ}
    (hl : ∀ v ∈ V₁, l v = 0) : l.comp (T + K) = l.comp T := by
  have h : l.comp K = 0 := by
    induction hK using Submodule.span_induction with
    | mem K hK =>
      obtain ⟨q, -, v, hv, rfl⟩ := hK
      ext w
      simp [hl v hv]
    | zero => exact l.comp_zero
    | add K K' _ _ h h' => rw [ContinuousLinearMap.comp_add, h, h', add_zero]
    | smul c K _ h => rw [ContinuousLinearMap.comp_smul, h, smul_zero]
  rw [ContinuousLinearMap.comp_add, h, add_zero]

/-- Operators of rank one that leave an injective operator injective. -/
private theorem injective_sub_smulRight {T : W →L[ℝ] V} (hT : Injective T) {q : W →L[ℝ] ℝ}
    {e : W} {c : ℝ} (h : c * q e ≠ 1) : Injective (T - c • q.smulRight (T e)) := by
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  have h1 : w = (c * q w) • e := hT (by
    rw [map_smul, mul_smul]
    exact sub_eq_zero.1 hw)
  have h2 : q w = 0 := by
    have h3 := congrArg q h1
    rw [map_smul, smul_eq_mul] at h3
    by_contra h4
    exact h (mul_left_cancel₀ h4 (by linarith))
  rw [h1, h2, mul_zero, zero_smul]

/-- Continuous functionals separate points from the subspaces that contain the range of a Fredholm
operator. -/
private theorem exists_apply_eq_one_of_isFredholm {D : W →L[ℝ] V} (hD : IsFredholm D)
    {P : Submodule ℝ V} (hP : D.range ≤ P) {y : V} (hy : y ∉ P) :
    ∃ η : V →L[ℝ] ℝ, η y = 1 ∧ ∀ v ∈ P, η v = 0 := by
  obtain ⟨φ, hφ, hφP⟩ := P.exists_dual_map_eq_bot_of_notMem hy inferInstance
  replace hφP : P ≤ LinearMap.ker φ := LinearMap.le_ker_iff_map.2 hφP
  have hφD' : D.range ≤ LinearMap.ker φ := hP.trans hφP
  have := hD.finite_coker
  have := hD.isClosed_range
  have hc : Continuous (D.range.liftQ φ hφD') := LinearMap.continuous_of_finiteDimensional _
  let η : V →L[ℝ] ℝ := ⟨φ, hc.comp continuous_quot_mk⟩
  have hη (v) (hv : v ∈ P) : η v = 0 := hφP hv
  exact ⟨(η y)⁻¹ • η, inv_mul_cancel₀ hφ, fun v hv => by rw [smul_apply, hη v hv, smul_zero]⟩

/-- A Fredholm operator of index zero becomes bijective by a change of finite rank. -/
theorem exists_bijective_add {T : W →L[ℝ] V} (hT : IsFredholm T) (hi : T.toLinearMap.index = 0)
    (hQ : ∀ w, T w = 0 → (∀ q ∈ Q, q w = 0) → w = 0)
    (hV : ∀ l : V →L[ℝ] ℝ, (∀ v ∈ V₁, l v = 0) → l.comp T ∈ Q → l = 0) :
    ∃ K ∈ finiteRank Q V₁, Bijective (T + K) := by
  have := hT.finite_ker
  have hfin : FiniteDimensional ℝ (V ⧸ T.range) := hT.finite_coker
  have h1 : Module.finrank ℝ T.ker = Module.finrank ℝ (V ⧸ T.range) := by
    rw [LinearMap.index_eq_finrank_sub] at hi
    omega
  let φ : T.ker ≃ₗ[ℝ] V ⧸ T.range := LinearEquiv.ofFinrankEq _ _ h1
  let b := Module.finBasis ℝ T.ker
  have h2 (y : V ⧸ T.range) : ∃ v ∈ V₁, T.range.mkQ v = y := by
    have h3 : T.range ⊔ V₁ = ⊤ := by
      refine Submodule.eq_top_iff'.2 fun y => by_contra fun hy => ?_
      obtain ⟨η, hηy, hη⟩ := exists_apply_eq_one_of_isFredholm hT le_sup_left hy
      have h4 : η.comp T = 0 :=
        ContinuousLinearMap.ext fun w => hη _ (Submodule.mem_sup_left ⟨w, rfl⟩)
      rw [hV η (fun v hv => hη v (Submodule.mem_sup_right hv)) (h4 ▸ zero_mem _)] at hηy
      exact zero_ne_one hηy
    obtain ⟨x, rfl⟩ := T.range.mkQ_surjective y
    obtain ⟨t, ht, v, hv, rfl⟩ := Submodule.mem_sup.1 (h3 ▸ Submodule.mem_top : x ∈ T.range ⊔ V₁)
    exact ⟨v, hv, by simp [(Submodule.Quotient.mk_eq_zero _).2 ht]⟩
  choose q hq hqb using fun i => exists_mem_forall_apply_eq (N := T.ker) hQ (b.coord i)
  choose v hv hvb using fun i => h2 (φ (b i))
  let K : W →L[ℝ] V := ∑ i, (q i).smulRight (v i)
  have hK (w : W) : K w = ∑ i, q i w • v i := by simp [K]
  let ν (w : W) : T.ker := ∑ i, q i w • b i
  have h3 (w : W) : T.range.mkQ (K w) = φ (ν w) := by
    rw [hK, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, hvb]
  have h4 (n : T.ker) : ν n = n := by
    conv_rhs => rw [← b.sum_repr n]
    exact Finset.sum_congr rfl fun i _ => by rw [hqb, b.coord_apply]
  have h5 (w : W) : K (ν w) = K w := by
    rw [hK, hK]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hqb, map_sum]
    simp [Finsupp.single_apply]
  refine ⟨K, Submodule.sum_mem _ fun i _ => smulRight_mem_finiteRank (hq i) (hv i),
    (injective_iff_map_eq_zero _).2 fun w hw => ?_, fun y => ?_⟩
  · rw [add_apply, add_eq_zero_iff_eq_neg'] at hw
    have h6 : φ (ν w) = 0 := by
      rw [← h3, hw]
      exact (Submodule.Quotient.mk_eq_zero _).2 (neg_mem ⟨w, rfl⟩)
    rw [EmbeddingLike.map_eq_zero_iff] at h6
    have h7 : K w = 0 := by rw [← h5, h6, ZeroMemClass.coe_zero, map_zero]
    rw [h7, zero_eq_neg] at hw
    have h8 := h4 ⟨w, hw⟩
    exact congrArg Subtype.val (h8.symm.trans h6)
  · obtain ⟨a, ha⟩ : y - K (φ.symm (T.range.mkQ y)) ∈ T.range := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, h3, h4,
        LinearEquiv.apply_symm_apply, sub_self]
    refine ⟨a + (φ.symm (T.range.mkQ y) - ν a : T.ker), ?_⟩
    have h6 (n : T.ker) : T n = 0 := n.2
    rw [add_apply, map_add, map_add, h6, Submodule.coe_sub, map_sub, h5]
    have ha' : T a = _ := ha
    rw [ha']
    abel

variable {A B C : W →L[ℝ] V} {r : ℝ} {x y z : ℝ × ℝ × (W →L[ℝ] V)}

variable (Q V₁ A B C r) in
/-- Two triples are joined by injective operators. -/
private def Joins (x y : ℝ × ℝ × (W →L[ℝ] V)) : Prop :=
  ∃ 𝒦 ≤ finiteRank Q V₁, FiniteDimensional ℝ 𝒦 ∧
    JoinedIn {x : ℝ × ℝ × (W →L[ℝ] V) | x.1 ∈ Icc (0 : ℝ) 1 ∧ |x.2.1| ≤ r ∧ x.2.2 ∈ 𝒦 ∧
      Injective (A + x.1 • B + x.2.1 • C + x.2.2)} x y

private theorem Joins.trans (h : Joins Q V₁ A B C r x y) (h' : Joins Q V₁ A B C r y z) :
    Joins Q V₁ A B C r x z := by
  obtain ⟨𝒦, h1, h2, h3⟩ := h
  obtain ⟨𝒦', h1', h2', h3'⟩ := h'
  refine ⟨𝒦 ⊔ 𝒦', sup_le h1 h1', inferInstance, .trans (y := y) (h3.mono ?_) (h3'.mono ?_)⟩
  · exact fun x hx => ⟨hx.1, hx.2.1, Submodule.mem_sup_left hx.2.2.1, hx.2.2.2⟩
  · exact fun x hx => ⟨hx.1, hx.2.1, Submodule.mem_sup_right hx.2.2.1, hx.2.2.2⟩

/-- Triples with a segment of injective operators between them are joined. -/
private theorem joins_of_segment (hx : x.1 ∈ Icc (0 : ℝ) 1 ∧ |x.2.1| ≤ r ∧ x.2.2 ∈ finiteRank Q V₁)
    (hy : y.1 ∈ Icc (0 : ℝ) 1 ∧ |y.2.1| ≤ r ∧ y.2.2 ∈ finiteRank Q V₁)
    (h : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → Injective (A + (a * x.1 + b * y.1) • B +
      (a * x.2.1 + b * y.2.1) • C + (a • x.2.2 + b • y.2.2))) : Joins Q V₁ A B C r x y := by
  refine ⟨Submodule.span ℝ {x.2.2, y.2.2}, Submodule.span_le.2 (by
    rintro _ (rfl | rfl)
    exacts [hx.2.2, hy.2.2]), .span_of_finite ℝ (by simp), .of_segment_subset ?_⟩
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  refine ⟨convex_Icc 0 1 hx.1 hy.1 ha hb hab, ?_, add_mem (Submodule.smul_mem _ _
    (Submodule.subset_span (by simp))) (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))),
    h a b ha hb hab⟩
  have h1 := abs_le.1 hx.2.1
  have h2 := abs_le.1 hy.2.1
  exact abs_le.2 (convex_Icc (-r) r h1 h2 ha hb hab)

variable [CompleteSpace W] [CompleteSpace V]

/-- An operator with a simple kernel that moves across it becomes injective, after times that depend
only on the size of the velocity. -/
theorem exists_forall_injective_add_smul {D : W →L[ℝ] V} (hD : IsClosed (range D)) {κ : W}
    (hκ : ∀ w, D w = 0 ↔ ∃ c : ℝ, w = c • κ) {q : W →L[ℝ] ℝ} (hq : q κ = 1) {η : V →L[ℝ] ℝ}
    (hη : ∀ w, η (D w) = 0) (M : ℝ) : ∃ δ > 0, ∀ r : ℝ, r ≠ 0 → |r| ≤ δ → ∀ P : W →L[ℝ] V,
      ‖P‖ ≤ M → η (P κ) = 1 → Injective (D + r • P) := by
  have hDκ : D κ = 0 := (hκ κ).2 ⟨1, (one_smul _ _).symm⟩
  have h0 (w : W) : q (w - q w • κ) = 0 := by simp [hq]
  have h1 (w : W) : D (w - q w • κ) = D w := by simp [hDκ]
  obtain ⟨K, hK⟩ := (D.comp q.ker.subtypeL
    ).antilipschitz_of_injective_of_isClosed_range ((injective_iff_map_eq_zero _).2 fun w hw => by
      obtain ⟨c, hc⟩ := (hκ w).1 hw
      have h2 : q w = 0 := w.2
      rw [hc, map_smul, hq, smul_eq_mul, mul_one] at h2
      exact Subtype.ext (by rw [hc, h2, zero_smul]; rfl)) (by
      convert hD using 1
      refine subset_antisymm (range_subset_iff.2 fun w => mem_range_self _) ?_
      rintro _ ⟨w, rfl⟩
      exact ⟨⟨_, h0 w⟩, h1 w⟩)
  have h2 (w : W) (hw : q w = 0) : ‖w‖ ≤ K * ‖D w‖ := by
    have := hK.le_mul_dist ⟨w, hw⟩ 0
    simpa using this
  set X : ℝ := K * (max M 0 * (‖η‖ * max M 0 * ‖κ‖ + 1)) with hX
  have hX0 : 0 ≤ X := by positivity
  refine ⟨(X + 1)⁻¹, by positivity, fun r hr hrδ P hP hPκ => (injective_iff_map_eq_zero _).2
    fun w hw => ?_⟩
  set w' := w - q w • κ with hw'
  have hPM (w : W) : ‖P w‖ ≤ max M 0 * ‖w‖ := P.le_of_opNorm_le (hP.trans (le_max_left _ _)) w
  have h3 : D w = -(r • P w) := eq_neg_of_add_eq_zero_left hw
  have h4 : η (P w) = 0 := by
    have h5 := hη w
    rw [h3, map_neg, map_smul, neg_eq_zero, smul_eq_mul] at h5
    exact (mul_eq_zero.1 h5).resolve_left hr
  have h5 : w = q w • κ + w' := by rw [hw', add_sub_cancel]
  have h6 : |q w| ≤ ‖η‖ * (max M 0 * ‖w'‖) := by
    rw [h5, map_add, map_add, map_smul, map_smul, hPκ, smul_eq_mul, mul_one] at h4
    rw [eq_neg_of_add_eq_zero_left h4, abs_neg]
    exact (η.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hPM _) (norm_nonneg _))
  have h7 : ‖w'‖ ≤ |r| * X * ‖w'‖ := by
    have h8 : ‖w‖ ≤ (‖η‖ * max M 0 * ‖κ‖ + 1) * ‖w'‖ := by
      calc ‖w‖ ≤ |q w| * ‖κ‖ + ‖w'‖ := by
            rw [← Real.norm_eq_abs, ← norm_smul]
            exact (congrArg norm h5).trans_le (norm_add_le _ _)
        _ ≤ ‖η‖ * (max M 0 * ‖w'‖) * ‖κ‖ + ‖w'‖ := by gcongr
        _ = _ := by ring
    calc ‖w'‖ ≤ K * ‖D w'‖ := h2 _ (h0 w)
      _ = K * (|r| * ‖P w‖) := by rw [h1, h3, norm_neg, norm_smul, Real.norm_eq_abs]
      _ ≤ K * (|r| * (max M 0 * ((‖η‖ * max M 0 * ‖κ‖ + 1) * ‖w'‖))) := by
        gcongr
        exact (hPM w).trans (mul_le_mul_of_nonneg_left h8 (le_max_right _ _))
      _ = _ := by rw [hX]; ring
  have h8 : |r| * X < 1 := by
    have h8 : (X + 1)⁻¹ * (X + 1) = 1 := inv_mul_cancel₀ (by positivity)
    nlinarith [abs_pos.2 hr]
  have h9 : ‖w'‖ = 0 := by nlinarith [norm_nonneg w']
  rw [h9, mul_zero, mul_zero] at h6
  rw [h5, abs_nonpos_iff.1 h6, norm_eq_zero.1 h9, zero_smul, zero_add]

/-- At each time there are at most two classes of joined triples. -/
private theorem Joins.trans_or {a b : ℝ} {K K' : W →L[ℝ] V} (h : Joins Q V₁ A B C r x (a, b, K'))
    (hV : ∀ l : V →L[ℝ] ℝ, (∀ v ∈ V₁, l v = 0) → l.comp (A + a • B + b • C) ∈ Q → l = 0)
    (hK : K ∈ finiteRank Q V₁) (hT : Bijective (A + a • B + b • C + K)) {q : W →L[ℝ] ℝ}
    (hq : q ∈ Q) {e : W} (he : (A + a • B + b • C + K) e ∈ V₁) (hqe : q e = 1) :
    Joins Q V₁ A B C r x (a, b, K) ∨ Joins Q V₁ A B C r x
      (a, b, K - (2 : ℝ) • q.smulRight ((A + a • B + b • C + K) e)) := by
  obtain ⟨ha, hb, hK', h'⟩ : a ∈ Icc (0 : ℝ) 1 ∧ |b| ≤ r ∧ K' ∈ finiteRank Q V₁ ∧
      Injective (A + a • B + b • C + K') := by
    obtain ⟨𝒦, h1, -, h2⟩ := h
    exact h2.target_mem.imp_right fun h => h.imp_right fun h => h.imp_left fun h => h1 h
  set T := A + a • B + b • C + K
  obtain ⟨𝒦, h1, h2, h3⟩ := exists_joinedIn_or hT
    (fun l hl h => hV l hl (comp_add_eq hK hl ▸ h)) (sub_mem hK' hK) (by
      convert h' using 2
      simp only [T]
      abel) hq he hqe
  have h4 {L : W →L[ℝ] V} (h5 : JoinedIn {K' | K' ∈ 𝒦 ∧ Injective (T + K')} (K' - K) L) :
      Joins Q V₁ A B C r x (a, b, K + L) := by
    refine h.trans ⟨𝒦 ⊔ Submodule.span ℝ {K}, sup_le h1 (Submodule.span_le.2 (by simpa)),
      inferInstance, ?_⟩
    have h6 := h5.map (f := fun L => (a, b, K + L)) (by fun_prop)
    rw [add_sub_cancel] at h6
    refine h6.mono ?_
    rintro _ ⟨L, hL, rfl⟩
    refine ⟨ha, hb, add_mem (Submodule.mem_sup_right (Submodule.subset_span rfl))
      (Submodule.mem_sup_left hL.1), ?_⟩
    convert hL.2 using 2
    simp only [T]
    abel
  exact h3.imp (fun h => by simpa using h4 h) fun h => by simpa [sub_eq_add_neg] using h4 h

/-- Functionals that are not zero take the value one on the solutions for values in `V₁`. -/
private theorem exists_symm_apply_eq_one {T K : W →L[ℝ] V}
    (hV : ∀ l : V →L[ℝ] ℝ, (∀ v ∈ V₁, l v = 0) → l.comp T ∈ Q → l = 0)
    (hK : K ∈ finiteRank Q V₁) (hT : Bijective (T + K)) {q : W →L[ℝ] ℝ} (hq : q ∈ Q)
    (hq0 : q ≠ 0) : ∃ L : W ≃L[ℝ] V, L = T + K ∧ ∃ v ∈ V₁, q (L.symm v) = 1 := by
  let L : W ≃L[ℝ] V := .ofBijective (T + K) (LinearMap.ker_eq_bot.2 hT.1)
    (LinearMap.range_eq_top.2 hT.2)
  have hL : L = T + K := ContinuousLinearEquiv.coe_ofBijective _ _ _
  refine ⟨L, hL, exists_mem_apply_eq_one (η := q.comp (L.symm : V →L[ℝ] W)) fun h => hq0 ?_⟩
  have h1 : (q.comp (L.symm : V →L[ℝ] W)).comp (T + K) = q := by
    rw [← hL]
    exact ContinuousLinearMap.ext fun w => congrArg q (L.symm_apply_apply w)
  rw [← h1, hV _ h (comp_add_eq hK h ▸ h1.symm ▸ hq), ContinuousLinearMap.zero_comp]

/-- A triple is joined with one at the time one. -/
private theorem exists_joins_one (hr : 0 ≤ r)
    (hF : ∀ x : ℝ, IsFredholm (A + x • B + (0 : ℝ) • C) ∧
      (A + x • B + (0 : ℝ) • C).toLinearMap.index = 0)
    (hQ : ∀ (x : ℝ) (w), (A + x • B) w = 0 → (∀ q ∈ Q, q w = 0) → w = 0)
    (hV : ∀ (x : ℝ) (l : V →L[ℝ] ℝ), (∀ v ∈ V₁, l v = 0) →
      l.comp (A + x • B + (0 : ℝ) • C) ∈ Q → l = 0) {q : W →L[ℝ] ℝ} (hq : q ∈ Q) (hq0 : q ≠ 0)
    {K₀ : W →L[ℝ] V} (hK₀ : K₀ ∈ finiteRank Q V₁) (h0 : Injective (A + K₀)) :
    ∃ K ∈ finiteRank Q V₁, Joins Q V₁ A B C r (0, 0, K₀) (1, 0, K) := by
  have hr' : |(0 : ℝ)| ≤ r := by rwa [abs_zero]
  refine (isPreconnected_Icc.induction₂ (fun a b : ℝ =>
    (∃ K ∈ finiteRank Q V₁, Joins Q V₁ A B C r (0, 0, K₀) (a, 0, K)) ↔
      ∃ K ∈ finiteRank Q V₁, Joins Q V₁ A B C r (0, 0, K₀) (b, 0, K)) (fun a ha => ?_)
    (fun a b c _ _ _ => Iff.trans) (fun a b _ _ => Iff.symm) (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one)).1 ⟨K₀, hK₀, joins_of_segment ⟨by simp, hr', hK₀⟩
      ⟨by simp, hr', hK₀⟩ fun a b _ _ hab => by
        simpa [← add_smul, hab] using h0⟩
  let T (a : ℝ) : W →L[ℝ] V := A + a • B + (0 : ℝ) • C
  obtain ⟨K, hK, hKT⟩ := exists_bijective_add (hF a).1 (hF a).2 (fun w hw => hQ a w (by
    simpa using hw)) (hV a)
  obtain ⟨L, hL, v, hv, hqv⟩ := exists_symm_apply_eq_one (hV a) hK hKT hq hq0
  have hT : Continuous fun b => T b + K := by fun_prop
  have h2 : ∀ᶠ b in 𝓝 a, (T b + K).IsInvertible ∧ 1 / 2 < q ((T b + K).inverse v) := by
    have h3 : ContinuousAt (fun b => (T b + K).inverse) a :=
      ContinuousAt.comp (f := fun b => T b + K)
        (ContinuousLinearMap.IsInvertible.contDiffAt_map_inverse (n := 0) ⟨L, hL⟩).continuousAt
        hT.continuousAt
    have h4 : ContinuousAt (fun b => q ((T b + K).inverse v)) a :=
      q.continuous.continuousAt.comp (h3.clm_apply continuousAt_const)
    have h5 : range ((↑) : (W ≃L[ℝ] V) → W →L[ℝ] V) ∈ 𝓝 (T a + K) := hL ▸ L.nhds
    have h6 : 1 / 2 < q ((T a + K).inverse v) := by
      rw [← hL, ContinuousLinearMap.inverse_equiv]
      exact one_half_lt_one.trans_eq hqv.symm
    exact Filter.Eventually.and (hT.continuousAt.preimage_mem_nhds h5)
      (h4.eventually (lt_mem_nhds h6))
  obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff_ball.1 h2
  have h4 {b c : ℝ} (hb : b ∈ Metric.ball a δ) (hc : 1 < c * q ((T b + K).inverse v)) :
      Injective (T b + (K - c • q.smulRight v)) := by
    have h5 := (h3 b hb).1
    rw [← add_sub_assoc]
    have h6 := injective_sub_smulRight h5.injective hc.ne'
    rwa [h5.self_apply_inverse] at h6
  have key {b c : ℝ} (hb : b ∈ Metric.ball a δ ∩ Icc 0 1) (hc : c ∈ Metric.ball a δ ∩ Icc 0 1) :
      (∃ K ∈ finiteRank Q V₁, Joins Q V₁ A B C r (0, 0, K₀) (b, 0, K)) →
        ∃ K ∈ finiteRank Q V₁, Joins Q V₁ A B C r (0, 0, K₀) (c, 0, K) := by
    rintro ⟨K', hK', h5⟩
    have hqv := smulRight_mem_finiteRank hq hv
    obtain ⟨h6, h7⟩ := h3 b hb.1
    set e' := (T b + K).inverse v
    have h8 : 0 < q e' := by linarith
    have h9 : (T b + K) ((q e')⁻¹ • e') = (q e')⁻¹ • v := by
      rw [map_smul, h6.self_apply_inverse]
    obtain h10 | h10 := h5.trans_or (hV b) hK h6.bijective hq (e := (q e')⁻¹ • e')
      (h9 ▸ V₁.smul_mem _ hv) (by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ h8.ne'])
    · refine ⟨K, hK, h10.trans (joins_of_segment ⟨hb.2, hr', hK⟩ ⟨hc.2, hr', hK⟩
        fun s t hs ht hst => ?_)⟩
      have h11 := (h3 _ (convex_ball a δ hb.1 hc.1 hs ht hst)).1.injective
      simpa [T, ← add_smul, hst] using h11
    · have hK2 : K - (2 : ℝ) • q.smulRight v ∈ finiteRank Q V₁ :=
        sub_mem hK (Submodule.smul_mem _ _ hqv)
      have hK3 : K - (2 : ℝ) • q.smulRight ((T b + K) ((q e')⁻¹ • e')) ∈ finiteRank Q V₁ :=
        sub_mem hK (Submodule.smul_mem _ _ (smulRight_mem_finiteRank hq (h9 ▸ V₁.smul_mem _ hv)))
      refine ⟨_, hK2, h10.trans (.trans (y := (b, 0, K - (2 : ℝ) • q.smulRight v)) (joins_of_segment
        ⟨hb.2, hr', hK3⟩ ⟨hb.2, hr', hK2⟩ fun s t hs ht hst => ?_) (joins_of_segment
          ⟨hb.2, hr', hK2⟩ ⟨hc.2, hr', hK2⟩ fun s t hs ht hst => ?_))⟩
      · obtain rfl : s = 1 - t := by linarith
        have h11 := h4 hb.1 (c := 2 * ((1 - t) * (q e')⁻¹ + t)) (by
          have h12 : (1 - t) * (q e')⁻¹ * q e' = 1 - t := inv_mul_cancel_right₀ h8.ne' _
          change 1 < 2 * ((1 - t) * (q e')⁻¹ + t) * q e'
          rcases ht.eq_or_lt with rfl | ht
          · linarith
          · nlinarith [mul_pos ht (by linarith : 0 < 2 * q e' - 1)])
        have h12 : q.smulRight ((T b + K) ((q e')⁻¹ • e')) = (q e')⁻¹ • q.smulRight v := by
          rw [h9]
          exact ContinuousLinearMap.ext fun w => smul_comm _ _ _
        convert h11 using 2
        dsimp only [T] at h12 ⊢
        rw [h12]
        module
      · have h11 := h4 (convex_ball a δ hb.1 hc.1 hs ht hst) (c := 2) (by
          have := (h3 _ (convex_ball a δ hb.1 hc.1 hs ht hst)).2
          linarith)
        simpa [T, ← add_smul, hst] using h11
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds a hδ)]
    with b hb hb'
  exact ⟨key ⟨Metric.mem_ball_self hδ, ha⟩ ⟨hb', hb⟩, key ⟨hb', hb⟩ ⟨Metric.mem_ball_self hδ, ha⟩⟩

/-- **A path of injective operators.** Let the kernel of `A + B` be the line of `κ`, and let it
vanish when the operator moves in the direction `C`. Then an injective operator `A + K₀`, with `K₀`
of finite rank, is joined with `A + B + s • C` for small `s` of one sign, up to operators of finite
rank. The functionals of `Q` need only separate the kernels, and the values in `V₁` only those
functionals whose pullbacks lie in `Q`. -/
theorem eventually_exists_joinedIn {A B C : W →L[ℝ] V}
    (hF : ∀ x y : ℝ, IsFredholm (A + x • B + y • C) ∧ (A + x • B + y • C).toLinearMap.index = 0)
    {κ : W} (hκ0 : κ ≠ 0) (hκ : ∀ w, (A + B) w = 0 ↔ ∃ c : ℝ, w = c • κ)
    (hC : ∀ w, (A + B) w ≠ C κ)
    (hQ : ∀ (x : ℝ) (w), (A + x • B) w = 0 → (∀ q ∈ Q, q w = 0) → w = 0)
    (hV : ∀ (x : ℝ) (l : V →L[ℝ] ℝ), (∀ v ∈ V₁, l v = 0) → l.comp (A + x • B) ∈ Q → l = 0)
    {K₀ : W →L[ℝ] V} (hK₀ : K₀ ∈ finiteRank Q V₁)
    (h0 : Function.Injective (A + K₀)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ s ∈ ({r, -r} : Set ℝ), ∃ 𝒦 ≤ finiteRank Q V₁, FiniteDimensional ℝ 𝒦 ∧
      JoinedIn {x : ℝ × ℝ × (W →L[ℝ] V) | x.1 ∈ Icc (0 : ℝ) 1 ∧ |x.2.1| ≤ r ∧ x.2.2 ∈ 𝒦 ∧
        Function.Injective (A + x.1 • B + x.2.1 • C + x.2.2)} (0, 0, K₀) (1, s, 0) := by
  have hD := hF 1 0
  rw [one_smul, zero_smul, add_zero] at hD
  have hDκ : (A + B) κ = 0 := (hκ κ).2 ⟨1, (one_smul _ _).symm⟩
  obtain ⟨q, hq, hqκ⟩ : ∃ q ∈ Q, q κ = 1 := by
    by_contra! h
    refine hκ0 (hQ 1 κ (by rwa [one_smul]) fun q hq => by_contra fun h1 =>
      h ((q κ)⁻¹ • q) (Q.smul_mem _ hq) ?_)
    rw [smul_apply, smul_eq_mul, inv_mul_cancel₀ h1]
  obtain ⟨η, hηC, hη'⟩ := exists_apply_eq_one_of_isFredholm hD.1 le_rfl fun ⟨w, hw⟩ => hC w hw
  have hη (w : W) : η ((A + B) w) = 0 := hη' _ ⟨w, rfl⟩
  obtain ⟨ψ, hψ, hηψ⟩ : ∃ ψ ∈ V₁, η ψ = 1 := exists_mem_apply_eq_one fun h => by
    have h1 : η.comp (A + (1 : ℝ) • B) = 0 := by
      rw [one_smul]
      exact ContinuousLinearMap.ext hη
    rw [hV 1 η h (h1 ▸ zero_mem _)] at hηC
    exact zero_ne_one hηC
  have hV' (x : ℝ) (l : V →L[ℝ] ℝ) (hl : ∀ v ∈ V₁, l v = 0)
      (h : l.comp (A + x • B + (0 : ℝ) • C) ∈ Q) : l = 0 :=
    hV x l hl (by rwa [zero_smul, add_zero] at h)
  obtain ⟨δ, hδ, h1⟩ := exists_forall_injective_add_smul hD.1.isClosed_range hκ hqκ hη
    (‖C‖ + ‖q.smulRight ψ‖)
  have h2 (y : V) : ∃ (w : W) (c : ℝ), (A + B) w + c • ψ = y := by
    have := hD.1.finite_ker
    have := hD.1.finite_coker
    have h3 : (A + B).ker = ℝ ∙ κ := by
      ext w
      rw [Submodule.mem_span_singleton]
      exact (hκ w).trans (exists_congr fun c => eq_comm)
    have h4 := hD.2
    rw [LinearMap.index_eq_finrank_sub, h3, finrank_span_singleton hκ0] at h4
    have h5 : (A + B).range.mkQ ψ ≠ 0 := fun h5 => by
      obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero _).1 h5
      rw [← hw] at hηψ
      exact zero_ne_one ((hη w).symm.trans hηψ)
    have h6 : Module.finrank ℝ (V ⧸ (A + B).range) = 1 := by omega
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ h5).1 h6 ((A + B).range.mkQ y)
    rw [← map_smul, ← sub_eq_zero, ← map_sub] at hc
    obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero _).1 hc
    refine ⟨-w, c, ?_⟩
    rw [map_neg, neg_add_eq_sub]
    exact sub_eq_of_eq_add' (eq_add_of_sub_eq hw.symm)
  filter_upwards [Ioc_mem_nhdsGT hδ] with r hr
  have hqψ := smulRight_mem_finiteRank hq hψ
  have hP {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
      ‖a • q.smulRight ψ + b • C‖ ≤ ‖C‖ + ‖q.smulRight ψ‖ ∧
        η ((a • q.smulRight ψ + b • C) κ) = 1 := by
    refine ⟨(norm_add_le _ _).trans ?_, ?_⟩
    · rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      nlinarith [norm_nonneg C, norm_nonneg (q.smulRight ψ)]
    · simp [hqκ, hηψ, hηC, hab]
  have h3 : Bijective (A + (1 : ℝ) • B + (0 : ℝ) • C + r • q.smulRight ψ) := by
    have h5 := h1 r hr.1.ne' (by rw [abs_of_pos hr.1]; exact hr.2) _ (hP zero_le_one le_rfl
      (add_zero 1)).1 (hP zero_le_one le_rfl (add_zero 1)).2
    rw [one_smul, zero_smul, add_zero] at h5
    rw [one_smul, zero_smul, add_zero]
    refine ⟨h5, fun y => ?_⟩
    obtain ⟨w, c, rfl⟩ := h2 y
    refine ⟨w + (c / r - q w) • κ, ?_⟩
    have h6 := hr.1.ne'
    have h7 : (A + B + r • q.smulRight ψ) κ = r • ψ := by simpa [hqκ] using hDκ
    rw [map_add, map_smul, h7, add_apply (A + B), smul_apply, ContinuousLinearMap.smulRight_apply,
      add_assoc]
    congr 1
    rw [smul_smul, smul_smul, ← add_smul]
    congr 1
    field_simp
    ring
  obtain ⟨K, hK, h4⟩ := exists_joins_one hr.1.le (fun x => hF x 0) hQ hV' hq
    (fun h => by simp [h] at hqκ) hK₀ h0
  have h5 : (A + (1 : ℝ) • B + (0 : ℝ) • C + r • q.smulRight ψ) κ = r • ψ := by
    simpa [hqκ] using hDκ
  have h6 {s : ℝ} (hs : |s| = r) (h : Joins Q V₁ A B C r (0, 0, K₀) (1, 0, s • q.smulRight ψ)) :
      Joins Q V₁ A B C r (0, 0, K₀) (1, s, 0) := by
    refine h.trans (joins_of_segment ⟨by simp, by simpa using hr.1.le, Submodule.smul_mem _ _ hqψ⟩
      ⟨by simp, hs.le, zero_mem _⟩ fun a b ha hb hab => ?_)
    have h8 := h1 s (fun h => hr.1.ne (by rw [← hs, h, abs_zero])) (hs ▸ hr.2) _ (hP ha hb hab).1
      (hP ha hb hab).2
    convert h8 using 2
    simp only [mul_one, hab, mul_zero, zero_add, smul_zero, add_zero]
    module
  obtain h7 | h7 := h4.trans_or (hV' 1) (Submodule.smul_mem _ _ hqψ) h3 hq
    (h5 ▸ V₁.smul_mem _ hψ) hqκ
  · exact ⟨r, by simp, h6 (abs_of_pos hr.1) h7⟩
  · refine ⟨-r, by simp, h6 (by rw [abs_neg, abs_of_pos hr.1]) ?_⟩
    rw [h5] at h7
    convert h7 using 3
    ext w
    simp only [smul_apply, sub_apply, ContinuousLinearMap.smulRight_apply]
    module

/-- **A path to a bijective operator, up to a reflection.** Let `A + B` be bijective.  Then an
injective operator `A + K₀`, with `K₀` of finite rank, is joined with `A + B`, or with its product
with a reflection, up to operators of finite rank.  The direction `e` of the reflection is not in
the kernel of the given functional `q`. -/
theorem exists_joinedIn_one {A B : W →L[ℝ] V}
    (hF : ∀ x : ℝ, IsFredholm (A + x • B) ∧ (A + x • B).toLinearMap.index = 0)
    (hQ : ∀ (x : ℝ) (w), (A + x • B) w = 0 → (∀ q ∈ Q, q w = 0) → w = 0)
    (hV : ∀ (x : ℝ) (l : V →L[ℝ] ℝ), (∀ v ∈ V₁, l v = 0) → l.comp (A + x • B) ∈ Q → l = 0)
    {K₀ : W →L[ℝ] V} (hK₀ : K₀ ∈ finiteRank Q V₁) (h0 : Injective (A + K₀))
    (h1 : Bijective (A + B)) {q : W →L[ℝ] ℝ} (hq : q ∈ Q) (hq0 : q ≠ 0) :
    ∃ e, q e = 1 ∧ (A + B) e ∈ V₁ ∧ ∃ s ∈ ({0, 2} : Set ℝ), ∃ 𝒦 ≤ finiteRank Q V₁,
      FiniteDimensional ℝ 𝒦 ∧ JoinedIn {x : ℝ × (W →L[ℝ] V) | x.1 ∈ Icc (0 : ℝ) 1 ∧ x.2 ∈ 𝒦 ∧
        Injective (A + x.1 • B + x.2)} (0, K₀) (1, -(s • q.smulRight ((A + B) e))) := by
  have hC (x : ℝ) : A + x • B + (0 : ℝ) • (0 : W →L[ℝ] V) = A + x • B := by simp
  have hV' (x : ℝ) (l : V →L[ℝ] ℝ) (hl : ∀ v ∈ V₁, l v = 0)
      (h : l.comp (A + x • B + (0 : ℝ) • (0 : W →L[ℝ] V)) ∈ Q) : l = 0 := hV x l hl (hC x ▸ h)
  obtain ⟨L, hL⟩ : (A + B).IsInvertible := ⟨.ofBijective _ (LinearMap.ker_eq_bot.2 h1.1)
    (LinearMap.range_eq_top.2 h1.2), ContinuousLinearEquiv.coe_ofBijective _ _ _⟩
  obtain ⟨v, hv, hqv⟩ : ∃ v ∈ V₁, q.comp (L.symm : V →L[ℝ] W) v = 1 :=
    exists_mem_apply_eq_one fun h => by
      have h2 : (q.comp (L.symm : V →L[ℝ] W)).comp (A + B) = q := by
        rw [← hL]
        exact ContinuousLinearMap.ext fun w => congrArg q (L.symm_apply_apply w)
      have h3 := hV 1 _ h (by
        rw [one_smul, h2]
        exact hq)
      exact hq0 (by rw [← h2, h3, ContinuousLinearMap.zero_comp])
  have he : (A + B) (L.symm v) = v := by
    rw [← hL]
    exact L.apply_symm_apply v
  refine ⟨L.symm v, hqv, by rwa [he], ?_⟩
  obtain ⟨K, hK, h2⟩ := exists_joins_one (C := (0 : W →L[ℝ] V)) le_rfl
    (fun x => (hC x).symm ▸ hF x) hQ hV' hq hq0 hK₀ h0
  have hAB : A + (1 : ℝ) • B + (0 : ℝ) • (0 : W →L[ℝ] V) + 0 = A + B := by simp
  have h3 := h2.trans_or (hV' 1) (zero_mem _) (hAB ▸ h1) hq (e := L.symm v)
    (by rw [hAB, he]; exact hv) hqv
  rw [hAB, zero_sub] at h3
  have key {K : W →L[ℝ] V} (h : Joins Q V₁ A B 0 0 (0, 0, K₀) (1, 0, K)) :
      ∃ 𝒦 ≤ finiteRank Q V₁, FiniteDimensional ℝ 𝒦 ∧ JoinedIn {x : ℝ × (W →L[ℝ] V) |
        x.1 ∈ Icc (0 : ℝ) 1 ∧ x.2 ∈ 𝒦 ∧ Injective (A + x.1 • B + x.2)} (0, K₀) (1, K) := by
    obtain ⟨𝒦, h4, h5, h6⟩ := h
    refine ⟨𝒦, h4, h5, (h6.map (f := fun x => (x.1, x.2.2)) (by fun_prop)).mono ?_⟩
    rintro _ ⟨x, ⟨hx, -, hx', hxi⟩, rfl⟩
    exact ⟨hx, hx', by simpa using hxi⟩
  obtain h4 | h4 := h3
  · exact ⟨0, by simp, key (by simpa using h4)⟩
  · exact ⟨2, by simp, key h4⟩

end BareCurves
