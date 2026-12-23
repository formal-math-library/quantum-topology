/-
Zeros on spheres of odd compact perturbations of Fredholm maps of positive index.
-/
import Canon.Lemmas.Analysis.OddCompactField.Borsuk
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.Normed.Module.Complemented
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Odd compact fields

If a linear Fredholm map has kernel of larger dimension than its cokernel and `C` is continuous,
odd and maps bounded sets to relatively compact sets, then `L + C` has a zero on every sphere.
The equation splits into a finite dimensional part and a part of the form identity plus compact;
the latter is approximated by odd maps with finite dimensional range, to which the Borsuk–Ulam
theorem applies.
-/

open Set Metric Filter Module
open scoped Topology

noncomputable section

namespace OddCompactField

/-- An odd map with relatively compact image on a closed ball is approximated there by continuous
odd maps with values in a finite dimensional subspace. -/
theorem exists_odd_finiteRank {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {A : E → V} (hc : Continuous A)
    (hodd : ∀ x, A (-x) = -A x) {R : ℝ}
    (hcpt : IsCompact (closure (A '' closedBall (0 : E) R))) {ε : ℝ} (hε : 0 < ε) :
    ∃ (U : Submodule ℝ V) (g : E → V), FiniteDimensional ℝ U ∧
      ContinuousOn g (closedBall 0 R) ∧ (∀ x, g x ∈ U) ∧ (∀ x, g (-x) = -g x) ∧
      ∀ x ∈ closedBall (0 : E) R, ‖g x - A x‖ ≤ ε := by
  classical
  obtain ⟨t, -, htfin, htcov⟩ := hcpt.finite_cover_balls hε
  set s := htfin.toFinset
  set w : V → V → ℝ := fun c y => max 0 (ε - ‖y - c‖)
  set π : V → V := fun y => (∑ c ∈ s, w c y)⁻¹ • ∑ c ∈ s, w c y • c
  have hwc : ∀ c, Continuous (w c) := fun c => by fun_prop
  have hpos : ∀ y ∈ closure (A '' closedBall (0 : E) R), 0 < ∑ c ∈ s, w c y := by
    intro y hy
    obtain ⟨c, hc, hyc⟩ := Set.mem_iUnion₂.1 (htcov hy)
    refine Finset.sum_pos' (fun d _ => le_max_left _ _) ⟨c, htfin.mem_toFinset.2 hc, ?_⟩
    rw [mem_ball, dist_eq_norm] at hyc
    exact lt_max_of_lt_right (by linarith)
  have hπc : ContinuousOn π (closure (A '' closedBall (0 : E) R)) :=
    ((continuous_finsetSum _ fun c _ => hwc c).continuousOn.inv₀ fun y hy => (hpos y hy).ne').smul
      (continuous_finsetSum _ fun c _ => (hwc c).smul continuous_const).continuousOn
  have happrox : ∀ y ∈ closure (A '' closedBall (0 : E) R), ‖π y - y‖ ≤ ε := by
    intro y hy
    have hne := (hpos y hy).ne'
    have he : π y - y = (∑ c ∈ s, w c y)⁻¹ • ∑ c ∈ s, w c y • (c - y) := by
      simp only [π, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, inv_smul_smul₀ hne]
    rw [he, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hpos y hy).le),
      inv_mul_le_iff₀ (hpos y hy), Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    rw [norm_smul, Real.norm_of_nonneg (le_max_left _ _)]
    rcases le_or_gt (ε - ‖y - c‖) 0 with h | h
    · simp [w, max_eq_left h]
    · exact mul_le_mul_of_nonneg_left (by rw [norm_sub_rev]; linarith) (le_max_left _ _)
  have hπU : ∀ y, π y ∈ Submodule.span ℝ (s : Set V) := fun y =>
    Submodule.smul_mem _ _ (Submodule.sum_mem _ fun c hc =>
      Submodule.smul_mem _ _ (Submodule.subset_span hc))
  have hmaps : MapsTo A (closedBall (0 : E) R) (closure (A '' closedBall (0 : E) R)) :=
    fun x hx => subset_closure (mem_image_of_mem A hx)
  have hneg : ∀ x ∈ closedBall (0 : E) R, -x ∈ closedBall (0 : E) R := fun x hx => by simpa using hx
  refine ⟨Submodule.span ℝ (s : Set V), fun x => (2 : ℝ)⁻¹ • (π (A x) - π (A (-x))),
    FiniteDimensional.span_of_finite ℝ s.finite_toSet, ?_, ?_, ?_, fun x hx => ?_⟩
  · exact ((hπc.comp hc.continuousOn hmaps).sub (hπc.comp (hc.comp continuous_neg).continuousOn
      fun x hx => hmaps (hneg x hx))).const_smul _
  · exact fun x => Submodule.smul_mem _ _ (sub_mem (hπU _) (hπU _))
  · exact fun x => by beta_reduce; rw [neg_neg, ← smul_neg, neg_sub]
  · have h1 := happrox _ (hmaps hx)
    have h2 := happrox _ (hmaps (hneg x hx))
    have he : (2 : ℝ)⁻¹ • (π (A x) - π (A (-x))) - A x =
        (2 : ℝ)⁻¹ • ((π (A x) - A x) - (π (A (-x)) - A (-x))) := by
      rw [hodd]; module
    rw [he, norm_smul, norm_inv, Real.norm_two]
    calc (2 : ℝ)⁻¹ * ‖(π (A x) - A x) - (π (A (-x)) - A (-x))‖ ≤ (2 : ℝ)⁻¹ * (ε + ε) :=
          mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h1 h2)) (by norm_num)
      _ = ε := by ring

/-- The identity plus an odd compact map, with a finite rank odd part, has a zero on every sphere
of `K × V` when `K` has larger dimension than `W`. -/
theorem exists_zero_split {E K V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (hdim : finrank ℝ W < finrank ℝ K) (e : E ≃L[ℝ] K × V) {A : E → V} {T : E → W}
    (hA : Continuous A) (hT : Continuous T) (hAodd : ∀ x, A (-x) = -A x)
    (hTodd : ∀ x, T (-x) = -T x) {R : ℝ} (hR : 0 < R)
    (hcpt : IsCompact (closure (A '' closedBall (0 : E) R))) :
    ∃ x, ‖x‖ = R ∧ (e x).2 + A x = 0 ∧ T x = 0 := by
  classical
  have hstep : ∀ j : ℕ, ∃ x, ‖x‖ = R ∧ T x = 0 ∧ ‖(e x).2 + A x‖ ≤ 1 / ((j : ℝ) + 1) := by
    intro j
    obtain ⟨U, g, hU, hgc, hgU, hgodd, hg⟩ :=
      exists_odd_finiteRank hA hAodd hcpt (ε := 1 / ((j : ℝ) + 1)) (by positivity)
    have hUfd : FiniteDimensional ℝ U := hU
    set E' : Submodule ℝ E := ((⊤ : Submodule ℝ K).prod U).map (e.symm : (K × V) →ₗ[ℝ] E)
    let eU : (K × U) ≃ₗ[ℝ] E' := LinearEquiv.ofBijective
      (((e.symm : (K × V) →ₗ[ℝ] E).comp ((LinearMap.id).prodMap U.subtype)).codRestrict E'
        fun x => ⟨(x.1, (x.2 : V)), ⟨trivial, x.2.2⟩, rfl⟩)
      ⟨fun a b h => by
        have h' := congrArg (fun y : E' => e (y : E)) h
        simp at h'
        exact Prod.ext h'.1 h'.2,
       fun y => by
        obtain ⟨⟨k, v⟩, ⟨-, hv⟩, hy⟩ := y.2
        exact ⟨(k, ⟨v, hv⟩), Subtype.ext hy⟩⟩
    have : FiniteDimensional ℝ E' := eU.finiteDimensional
    have hdim' : finrank ℝ (U × W) < finrank ℝ E' := by
      rw [← eU.finrank_eq, Module.finrank_prod, Module.finrank_prod]
      omega
    have hmem : ∀ y : E', (e (y : E)).2 ∈ U := fun y => by
      obtain ⟨⟨k, v⟩, ⟨-, hv⟩, hy⟩ := y.2
      have : e (y : E) = (k, v) := by rw [← hy]; exact e.apply_symm_apply _
      rw [this]; exact hv
    obtain ⟨y, hy, hy0⟩ := exists_eq_zero_sphere hdim' hR
      (f := fun y : E' => ((⟨(e (y : E)).2 + g y, U.add_mem (hmem y) (hgU _)⟩ : U), T (y : E)))
      (by
        refine ContinuousOn.prodMk ?_ (hT.comp continuous_subtype_val).continuousOn
        rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
        refine ((continuous_snd.comp (e.continuous.comp continuous_subtype_val)).continuousOn).add ?_
        exact hgc.comp continuous_subtype_val.continuousOn fun y hy => by
          simpa using (mem_sphere_zero_iff_norm.1 hy).le)
      (fun y _ => by
        refine Prod.ext (Subtype.ext ?_) (by simp [hTodd])
        simp [hgodd]
        abel)
    simp only [Prod.mk_eq_zero, Submodule.mk_eq_zero] at hy0
    refine ⟨y, hy, hy0.2, ?_⟩
    have h1 : (e (y : E)).2 + A y = A y - g y := by
      rw [eq_neg_of_add_eq_zero_left hy0.1]; abel
    rw [h1, norm_sub_rev]
    exact hg _ (by simpa using le_of_eq hy)
  choose x hxR hxT hxA using hstep
  have hball : ∀ j, x j ∈ closedBall (0 : E) R := fun j => by simp [hxR j]
  obtain ⟨a, -, φ, hφ, hAlim⟩ :=
    hcpt.tendsto_subseq fun j => subset_closure (mem_image_of_mem A (hball j))
  have hk : ∀ j, (e (x j)).1 ∈ closedBall (0 : K) (‖(e : E →L[ℝ] K × V)‖ * R) := fun j => by
    rw [mem_closedBall_zero_iff, ← hxR j]
    exact (norm_fst_le _).trans ((e : E →L[ℝ] K × V).le_opNorm (x j))
  obtain ⟨k, -, ψ, hψ, hklim⟩ :=
    (isCompact_closedBall (0 : K) (‖(e : E →L[ℝ] K × V)‖ * R)).tendsto_subseq fun j => hk (φ j)
  have hidx : Tendsto (φ ∘ ψ) atTop atTop := (hφ.comp hψ).tendsto_atTop
  have hsmall : Tendsto (fun j => (e (x (φ (ψ j)))).2 + A (x (φ (ψ j)))) atTop (𝓝 0) :=
    squeeze_zero_norm (fun j => hxA _)
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hidx)
  have hv : Tendsto (fun j => (e (x (φ (ψ j)))).2) atTop (𝓝 (-a)) := by
    simpa using hsmall.sub (hAlim.comp hψ.tendsto_atTop)
  have hx : Tendsto (fun j => x (φ (ψ j))) atTop (𝓝 (e.symm (k, -a))) := by
    simpa [Function.comp_def] using (e.symm.continuous.tendsto (k, -a)).comp (hklim.prodMk_nhds hv)
  refine ⟨e.symm (k, -a), tendsto_nhds_unique hx.norm (by simp [hxR]), ?_,
    tendsto_nhds_unique ((hT.tendsto _).comp hx) (by simp [Function.comp_def, hxT])⟩
  exact tendsto_nhds_unique
    (((continuous_snd.comp e.continuous).tendsto _).comp hx |>.add ((hA.tendsto _).comp hx)) hsmall

/-- **Zeros of odd compact fields.**  If `L` has finite dimensional kernel, closed range and
finite dimensional cokernel of smaller dimension, and `C` is continuous, odd and sends bounded
sets to relatively compact ones, then `L + C` has a zero on every sphere. -/
theorem exists_norm_eq_and_add_eq_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) [FiniteDimensional ℝ L.ker]
    [FiniteDimensional ℝ (F ⧸ L.range)]
    (hclosed : IsClosed (L.range : Set F))
    (hidx : finrank ℝ (F ⧸ L.range) < finrank ℝ L.ker)
    {C : E → F} (hC : Continuous C) (hodd : ∀ x, C (-x) = -C x)
    (hcpt : ∀ s : Set E, Bornology.IsBounded s → IsCompact (closure (C '' s))) {R : ℝ}
    (hR : 0 < R) : ∃ x, ‖x‖ = R ∧ L x + C x = 0 := by
  obtain ⟨P, hP⟩ := Submodule.ClosedComplemented.of_finiteDimensional (𝕜 := ℝ) L.ker
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl L.range
  have hWfd : FiniteDimensional ℝ W :=
    (Submodule.quotientEquivOfIsCompl _ _ hW).finiteDimensional
  have hWdim : finrank ℝ W < finrank ℝ L.ker :=
    (Submodule.quotientEquivOfIsCompl _ _ hW).finrank_eq ▸ hidx
  have hWc : IsClosed (W : Set F) := W.closed_of_finiteDimensional
  have : CompleteSpace L.range := hclosed.completeSpace_coe
  have : CompleteSpace P.ker := P.isClosed_ker.completeSpace_coe
  -- the splitting of the source
  let e : E ≃L[ℝ] L.ker × P.ker :=
    ContinuousLinearEquiv.equivOfRightInverse P L.ker.subtypeL hP
  -- the restriction to the complement of the kernel is an isomorphism onto the range
  set L₀ : P.ker →L[ℝ] L.range := (L.comp P.ker.subtypeL).codRestrict L.range fun v => ⟨v, rfl⟩
  have hinj : L₀.ker = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    have hv' : (v : E) ∈ L.ker := congrArg Subtype.val hv
    have h0 : P (v : E) = 0 := v.2
    have := hP ⟨v, hv'⟩
    rw [h0] at this
    exact Subtype.ext (congrArg Subtype.val this).symm
  have hsurj : L₀.range = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨_, x, rfl⟩
    refine ⟨⟨x - P x, by simp [hP (P x)]⟩, Subtype.ext ?_⟩
    change L (x - P x) = L x
    have : L (P x : E) = 0 := (P x).2
    rw [map_sub, this, sub_zero]
  set S := ContinuousLinearEquiv.ofBijective L₀ hinj hsurj
  -- the two parts of the equation
  have hWt : Submodule.IsTopCompl L.range W := Submodule.IsCompl.isTopCompl_of_isClosed hW hclosed hWc
  set q : F →L[ℝ] L.range := L.range.projectionOntoL W hWt
  set p : F →L[ℝ] W := W.projectionOntoL L.range hWt.symm
  have hqL : ∀ x, q (L x) = ⟨L x, ⟨x, rfl⟩⟩ := fun x =>
    Submodule.projectionOntoL_apply_left hWt ⟨L x, ⟨x, rfl⟩⟩
  have hpL : ∀ x, p (L x) = 0 := fun x =>
    Submodule.projectionOntoL_apply_right hWt.symm ⟨L x, ⟨x, rfl⟩⟩
  set A : E → P.ker := fun x => S.symm (q (C x))
  have hAc : IsCompact (closure (A '' closedBall (0 : E) R)) := by
    have hcont : Continuous fun y : F => S.symm (q y) := S.symm.continuous.comp q.continuous
    have h1 : IsCompact ((fun y : F => S.symm (q y)) '' closure (C '' closedBall (0 : E) R)) :=
      (hcpt _ isBounded_closedBall).image hcont
    refine h1.of_isClosed_subset isClosed_closure (closure_minimal ?_ h1.isClosed)
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨C x, subset_closure (mem_image_of_mem C hx), rfl⟩
  obtain ⟨x, hxR, hxA, hxT⟩ := exists_zero_split hWdim e (A := A) (T := fun x => p (C x))
    (S.symm.continuous.comp (q.continuous.comp hC)) (p.continuous.comp hC)
    (fun x => by simp [A, hodd]) (fun x => by simp [hodd]) hR hAc
  refine ⟨x, hxR, ?_⟩
  have hLe : L (((e x).2 : P.ker) : E) = L x := by
    change L (x - (P x : E)) = L x
    have : L (P x : E) = 0 := (P x).2
    rw [map_sub, this, sub_zero]
  have h1 : q (L x + C x) = 0 := by
    have h := congrArg S hxA
    rw [map_add, map_zero] at h
    simp only [A, ContinuousLinearEquiv.apply_symm_apply] at h
    rw [map_add, hqL]
    rw [show S (e x).2 = (⟨L x, ⟨x, rfl⟩⟩ : L.range) from Subtype.ext hLe] at h
    exact h
  have h2 : p (L x + C x) = 0 := by rw [map_add, hpL, hxT, add_zero]
  have hmem : L x + C x ∈ W :=
    (Submodule.projectionOntoL_apply_eq_zero_iff hWt).1 h1
  have hmem' : L x + C x ∈ L.range :=
    (Submodule.projectionOntoL_apply_eq_zero_iff hWt.symm).1 h2
  exact (Submodule.disjoint_def.1 hW.disjoint) _ hmem' hmem

end OddCompactField
