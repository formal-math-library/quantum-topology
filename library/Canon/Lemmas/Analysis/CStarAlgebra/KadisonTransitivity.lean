/-
Kadison's transitivity theorem for self-adjoint elements.
-/
import Canon.Analysis.CStarAlgebra.Representation
import Canon.Lemmas.VonNeumann.NormalHom.Kaplansky
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Kadison's transitivity theorem

Let `ρ` be an irreducible representation of a C*-algebra.  Then a self-adjoint operator is copied
exactly, on any finite-dimensional subspace, by a self-adjoint element of the algebra.

The proof is the classical one: the self-adjoint elements are strongly dense in the self-adjoint
operators, the function `t ↦ 2 t / (1 + t ^ 2)` makes the approximants bounded, and a geometric
series removes the error.

## Main results

* `StarAlgHom.IsIrreducibleRep.exists_eq_smul_one`: Schur's lemma.
* `StarAlgHom.IsIrreducibleRep.exists_isSelfAdjoint_apply_eq`: transitivity.
-/

open scoped InnerProductSpace

namespace StarAlgHom.IsIrreducibleRep

variable {B : Type*} [CStarAlgebra B] {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] {ρ : B →⋆ₐ[ℂ] (K →L[ℂ] K)}

/-- A self-adjoint operator commuting with an irreducible representation is a scalar. -/
theorem exists_eq_smul_one_of_isSelfAdjoint (hρ : ρ.IsIrreducibleRep) {y : K →L[ℂ] K}
    (hy : IsSelfAdjoint y) (hc : ∀ b, Commute (ρ b) y) : ∃ c : ℂ, y = c • 1 := by
  have := hρ.1
  by_cases hs : ∀ s ∈ spectrum ℝ y, ∀ t ∈ spectrum ℝ y, s = t
  · obtain ⟨s, hs'⟩ : (spectrum ℝ y).Nonempty :=
      ContinuousFunctionalCalculus.spectrum_nonempty y hy
    have := CFC.eq_algebraMap_of_spectrum_subset_singleton (R := ℝ) y s
      (fun t ht => hs t ht s hs') hy
    refine ⟨(s : ℂ), ?_⟩
    conv_lhs => rw [this]
    rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul]
  · push Not at hs
    obtain ⟨s, hs, t, ht, hst⟩ := hs
    exfalso
    let δ := |s - t| / 2
    let f : ℝ → ℝ := fun r => max 0 (δ - |r - s|)
    let g : ℝ → ℝ := fun r => max 0 (δ - |r - t|)
    have hδ : 0 < δ := by
      have : 0 < |s - t| := abs_pos.2 (sub_ne_zero.2 hst)
      positivity
    have hfg : ∀ r, f r * g r = 0 := by
      intro r
      have hd : |s - t| ≤ |r - s| + |r - t| := by
        have := abs_sub_le s r t
        rw [abs_sub_comm s r] at this
        exact this
      rcases le_or_gt δ |r - s| with h | h
      · simp [f, max_eq_left (sub_nonpos.2 h)]
      · have : δ ≤ |r - t| := by simp only [δ] at h ⊢; linarith
        simp [g, max_eq_left (sub_nonpos.2 this)]
    have hne : ∀ (k : ℝ → ℝ) (r : ℝ), Continuous k → r ∈ spectrum ℝ y → k r ≠ 0 → cfc k y ≠ 0 := by
      intro k r hk hr hkr h0
      have hmem : k r ∈ spectrum ℝ (cfc k y) := by
        rw [cfc_map_spectrum k y hy hk.continuousOn]
        exact ⟨r, hr, rfl⟩
      rw [h0, spectrum.zero_eq] at hmem
      exact hkr hmem
    have hfc : Continuous f := by fun_prop
    have hgc : Continuous g := by fun_prop
    have hf0 := hne f s hfc hs (by simp [f, max_eq_right hδ.le, hδ.ne'])
    have hg0 := hne g t hgc ht (by simp [g, max_eq_right hδ.le, hδ.ne'])
    let S : Submodule ℂ K := (LinearMap.range (cfc f y : K →L[ℂ] K).toLinearMap).topologicalClosure
    have hinv : ∀ b, ∀ x ∈ S, ρ b x ∈ S := by
      intro b x hx
      refine map_mem_closure (ρ b).continuous hx ?_
      rintro _ ⟨w, rfl⟩
      refine ⟨ρ b w, ?_⟩
      have h := ((hc b).symm.cfc_real f).eq
      exact DFunLike.congr_fun h w
    rcases hρ.2 S (Submodule.isClosed_topologicalClosure _) hinv with h | h
    · refine hf0 (ContinuousLinearMap.ext fun w => ?_)
      have : cfc f y w ∈ S := Submodule.le_topologicalClosure _ ⟨w, rfl⟩
      rw [h] at this
      simpa using this
    · refine hg0 (ContinuousLinearMap.ext fun w => ?_)
      have hprod : cfc g y * cfc f y = 0 := by
        rw [← cfc_mul g f y hgc.continuousOn hfc.continuousOn]
        simp [mul_comm (g _) (f _), hfg]
      have hsub : S ≤ LinearMap.ker (cfc g y : K →L[ℂ] K).toLinearMap :=
        Submodule.topologicalClosure_minimal _
          (by rintro _ ⟨v, rfl⟩; exact DFunLike.congr_fun hprod v)
          (cfc g y : K →L[ℂ] K).isClosed_ker
      rw [h, top_le_iff, LinearMap.ker_eq_top] at hsub
      simpa using LinearMap.congr_fun hsub w

/-- **Schur's lemma**: an operator commuting with an irreducible representation is a scalar. -/
theorem exists_eq_smul_one (hρ : ρ.IsIrreducibleRep) {y : K →L[ℂ] K}
    (hc : ∀ b, Commute (ρ b) y) : ∃ c : ℂ, y = c • 1 := by
  have hc' : ∀ b, Commute (ρ b) (star y) := fun b => by
    have := (hc (star b)).star_star
    rwa [map_star, star_star] at this
  obtain ⟨p, hp⟩ := hρ.exists_eq_smul_one_of_isSelfAdjoint (y := y + star y)
    (IsSelfAdjoint.add_star_self y) fun b => (hc b).add_right (hc' b)
  obtain ⟨q, hq⟩ := hρ.exists_eq_smul_one_of_isSelfAdjoint (y := Complex.I • (y - star y))
    (by rw [IsSelfAdjoint, star_smul, star_sub, star_star, Complex.star_def, Complex.conj_I,
      neg_smul, ← smul_neg, neg_sub]) fun b => ((hc b).sub_right (hc' b)).smul_right _
  have hq' : y - star y = (-Complex.I * q) • (1 : K →L[ℂ] K) := by
    rw [mul_smul, ← hq, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  refine ⟨(2⁻¹ : ℂ) * (p + -Complex.I * q), ?_⟩
  rw [mul_smul, add_smul, ← hp, ← hq', add_add_sub_cancel, ← two_smul ℂ y, inv_smul_smul₀]
  norm_num

/-- Every operator lies in the double commutant of an irreducible representation. -/
theorem mem_centralizer_centralizer (hρ : ρ.IsIrreducibleRep) (x : K →L[ℂ] K) :
    x ∈ Set.centralizer (Set.centralizer (ρ.range : Set (K →L[ℂ] K))) := by
  intro y hy
  obtain ⟨c, rfl⟩ := hρ.exists_eq_smul_one fun b => hy (ρ b) ⟨b, rfl⟩
  simp

/-- The self-adjoint elements are strongly dense in the self-adjoint operators. -/
theorem exists_isSelfAdjoint_norm_apply_sub_lt (hρ : ρ.IsIrreducibleRep) {x : K →L[ℂ] K}
    (hx : IsSelfAdjoint x) {ι : Type*} [Fintype ι] (v : ι → K) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : B, IsSelfAdjoint b ∧ ∀ i, ‖ρ b (v i) - x (v i)‖ < ε :=
  ρ.exists_isSelfAdjoint_forall_norm_apply_sub_lt (hρ.mem_centralizer_centralizer x) hx v hε

/-- The approximants may be taken no longer than the operator: Kaplansky's density theorem. -/
theorem exists_isSelfAdjoint_norm_le_norm_apply_sub_lt (hρ : ρ.IsIrreducibleRep)
    {x : K →L[ℂ] K} (hx : IsSelfAdjoint x) (hx1 : ‖x‖ ≤ 1) {ι : Type*} [Fintype ι] (v : ι → K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ b : B, IsSelfAdjoint b ∧ ‖b‖ ≤ 1 ∧ ∀ i, ‖ρ b (v i) - x (v i)‖ < ε :=
  ρ.exists_isSelfAdjoint_norm_le_one_forall_norm_apply_sub_lt (hρ.mem_centralizer_centralizer x)
    hx hx1 v hε

/-- One step of the iteration: a self-adjoint element approximates a self-adjoint operator on a
finite-dimensional subspace, and the error there is that of an operator of half the norm. -/
theorem exists_isSelfAdjoint_halve (hρ : ρ.IsIrreducibleRep) (F : Submodule ℂ K)
    [FiniteDimensional ℂ F] {x : K →L[ℂ] K} (hx : IsSelfAdjoint x) :
    ∃ (b : B) (x' : K →L[ℂ] K), IsSelfAdjoint b ∧ IsSelfAdjoint x' ∧ ‖b‖ ≤ ‖x‖ ∧
      ‖x'‖ ≤ ‖x‖ / 2 ∧ ∀ v ∈ F, ρ b v + x' v = x v := by
  rcases eq_or_ne x 0 with rfl | hx0
  · exact ⟨0, 0, .zero _, .zero _, by simp, by simp, by simp⟩
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  let e := stdOrthonormalBasis ℂ F
  obtain ⟨b, hb, hb1, hbe⟩ := hρ.exists_isSelfAdjoint_norm_le_norm_apply_sub_lt
    (x := ‖x‖⁻¹ • x) ((IsSelfAdjoint.all _).smul hx)
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
    (fun i => (e i : K)) (show (0 : ℝ) < 1 / (6 * (Module.finrank ℂ F + 1)) by positivity)
  set P := F.starProjection with hP
  have hPs : IsSelfAdjoint P := isSelfAdjoint_starProjection F
  set b' := ‖x‖ • b with hb'
  set E := x - ρ b' with hE
  have hbs : IsSelfAdjoint b' := (IsSelfAdjoint.all _).smul hb
  have hEs : IsSelfAdjoint E := hx.sub (hbs.map ρ)
  have hρb : ∀ v : K, ρ b' v = (‖x‖ : ℂ) • ρ b v := fun v => by
    rw [hb', ← Complex.coe_smul, map_smul, smul_apply]
  have hEP : ‖E * P‖ ≤ ‖x‖ / 6 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    have hu : P u = ∑ i, ⟪(e i : K), u⟫_ℂ • (e i : K) := by
      rw [hP, e.starProjection_eq_sum_rankOne]
      simp
    rw [mul_apply_eq_comp, hu, map_sum]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
      (g := fun _ => ‖u‖ * (‖x‖ * (1 / (6 * (Module.finrank ℂ F + 1))))) fun i _ => ?_).trans ?_)
    · rw [map_smul, norm_smul]
      refine mul_le_mul ?_ ?_ (norm_nonneg _) (norm_nonneg _)
      · refine (norm_inner_le_norm _ _).trans_eq ?_
        rw [Submodule.norm_coe, e.orthonormal.1 i, one_mul]
      · have h := hbe i
        rw [← Complex.coe_smul, smul_apply] at h
        rw [hE, sub_apply, hρb, show x (e i : K) - (‖x‖ : ℂ) • ρ b (e i : K) =
          (‖x‖ : ℂ) • (((‖x‖⁻¹ : ℝ) : ℂ) • x (e i : K) - ρ b (e i : K)) by
            rw [smul_sub, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hn.ne',
              Complex.ofReal_one, one_smul], norm_smul, Complex.norm_real, norm_norm, norm_sub_rev]
        exact mul_le_mul_of_nonneg_left h.le (norm_nonneg _)
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      set d : ℝ := (Module.finrank ℂ F : ℝ)
      have hd : d / (d + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
      calc d * (‖u‖ * (‖x‖ * (1 / (6 * (d + 1)))))
          = (d / (d + 1)) * (‖x‖ / 6 * ‖u‖) := by field_simp
        _ ≤ _ := mul_le_of_le_one_left (by positivity) hd
  refine ⟨b', E * P + P * E - P * (E * P), hbs, ?_, ?_, ?_, ?_⟩
  · rw [IsSelfAdjoint]
    simp only [star_sub, star_add, star_mul, hEs.star_eq, hPs.star_eq]
    rw [mul_assoc, add_comm]
  · rw [hb', norm_smul, norm_norm]
    exact mul_le_of_le_one_right (norm_nonneg _) hb1
  · have hPE : ‖P * E‖ = ‖E * P‖ := by
      rw [← norm_star, star_mul, hEs.star_eq, hPs.star_eq]
    have hPEP : ‖P * (E * P)‖ ≤ ‖E * P‖ :=
      (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) F.starProjection_norm_le)
    refine ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) hPEP)).trans ?_
    rw [hPE]
    linarith
  · intro v hv
    have hv' : P v = v := Submodule.starProjection_eq_self_iff.2 hv
    simp only [sub_apply, add_apply, mul_apply_eq_comp, hv', add_sub_cancel_right]
    rw [hE, sub_apply, add_sub_cancel]

/-- **Kadison's transitivity theorem**: a self-adjoint element of the algebra acts on a given
finite-dimensional subspace as a given self-adjoint operator does. -/
theorem exists_isSelfAdjoint_apply_eq (hρ : ρ.IsIrreducibleRep) (F : Submodule ℂ K)
    [FiniteDimensional ℂ F] {x : K →L[ℂ] K} (hx : IsSelfAdjoint x) :
    ∃ h : B, IsSelfAdjoint h ∧ ∀ v ∈ F, ρ h v = x v := by
  choose b x' hb hx' hbn hx'n heq using
    fun y : {y : K →L[ℂ] K // IsSelfAdjoint y} => hρ.exists_isSelfAdjoint_halve F y.2
  let next : {y : K →L[ℂ] K // IsSelfAdjoint y} → {y : K →L[ℂ] K // IsSelfAdjoint y} :=
    fun y => ⟨x' y, hx' y⟩
  let s : ℕ → {y : K →L[ℂ] K // IsSelfAdjoint y} := fun m => next^[m] ⟨x, hx⟩
  have hs : ∀ m, (s (m + 1) : K →L[ℂ] K) = x' (s m) := fun m => by
    simp only [s, Function.iterate_succ_apply', next]
  have hsn : ∀ m, ‖(s m : K →L[ℂ] K)‖ ≤ (1 / 2 : ℝ) ^ m * ‖x‖ := by
    intro m
    induction m with
    | zero => simp [s]
    | succ m ih =>
      rw [hs, pow_succ']
      refine (hx'n _).trans ?_
      rw [mul_assoc]
      linarith
  have hsum : Summable fun m => b (s m) :=
    .of_norm_bounded ((summable_geometric_two).mul_right ‖x‖) fun m => (hbn _).trans (hsn m)
  refine ⟨∑' m, b (s m), ?_, fun v hv => ?_⟩
  · rw [IsSelfAdjoint, tsum_star]
    exact tsum_congr fun m => (hb _).star_eq
  have hpart : ∀ m, ∑ j ∈ Finset.range m, ρ (b (s j)) v = x v - (s m : K →L[ℂ] K) v := by
    intro m
    induction m with
    | zero => simp [s]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, hs, ← heq (s m) v hv]
      abel
  have hρc : Continuous fun a => ρ a v := by
    have : Continuous ρ := AddMonoidHomClass.continuous_of_bound ρ 1 fun a => by
      simpa using NonUnitalStarAlgHom.norm_apply_le ρ a
    exact (ContinuousLinearMap.apply ℂ K v).continuous.comp this
  have h1 := (hρc.tendsto _).comp hsum.hasSum.tendsto_sum_nat
  refine tendsto_nhds_unique (h1.congr fun m => ?_) (?_ : Filter.Tendsto
    (fun m => x v - (s m : K →L[ℂ] K) v) _ _)
  · simp only [Function.comp_apply, map_sum, FunLike.coe_sum, Finset.sum_apply]
    exact hpart m
  refine (tendsto_iff_norm_sub_tendsto_zero).2 ?_
  refine squeeze_zero (fun m => norm_nonneg _) (fun m => ?_)
    (by simpa only [zero_mul] using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).mul_const ‖x‖).mul_const ‖v‖)
  rw [sub_sub_cancel_left, norm_neg]
  exact ((s m : K →L[ℂ] K).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hsn m) (norm_nonneg _))

end StarAlgHom.IsIrreducibleRep
