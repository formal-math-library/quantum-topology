/-
Forms that are small compared with fields along a curve.
-/
import Canon.Lemmas.BareCurves.Linear.BundleRealisation
import Canon.Lemmas.BareCurves.Linear.SmallTerms
import Canon.Lemmas.BareCurves.Unique.Jets

/-!
# Solutions of the linearised equation up to small terms

Sections `ν t` of a bundle along a compact curve may solve the normal part of the linearised
equation up to terms that are small compared with `ν t` and its first derivatives. If the equation
has no solutions but zero, then `ν t` is zero at the end.

The small terms are the values at `ν t` of small operators of order one: the products of the form
with the inner products of the jets, divided by the square of the jet of `ν t`. A small constant is
added to the square, which tends to zero at the end.

## Main results

* `BareCurves.eventually_eq_zero_of_isSmallForm`: the sections are zero at the end.
-/

open Asymptotics Filter FloerAnalysis.Orientation Manifold Set SkeinCount Topology
open ContinuousLinearMap (IsFredholm)
open scoped ContDiff InnerProductSpace

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] {u : S → X}

section Small

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {j : (S → E) → S → V}
  {T : Type*} {l : Filter T} {ν : T → S → E} {f : T → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E}
  {c : T → ℝ} {w : S → E}

/-- Operators that carry the fields `ν t` nearly to the forms `f t`, and zero. -/
private def smallOperator (j : (S → E) → S → V) (ν : T → S → E)
    (f : T → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E) (c : T → ℝ) (τ : Option T) (w : S → E) (p : S) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] E :=
  τ.elim 0 fun t => (⟪j w p, j (ν t) p⟫_ℝ / (‖j (ν t) p‖ ^ 2 + c t)) • f t p

/-- Quotients of jets. -/
private theorem isBigO_inner_div (hj : IsJet u j) (hc : ∀ t, 0 < c t) (hw : IsSmoothAlong u w)
    (p₀ : S) : (fun q : T × S => (⟪j w q.2, j (ν q.1) q.2⟫_ℝ / (‖j (ν q.1) q.2‖ ^ 2 + c q.1)) *
      ‖j (ν q.1) q.2‖) =O[l ×ˢ 𝓝 p₀] fun _ => (1 : ℝ) := by
  refine IsBigO.trans (g := fun q : T × S => j w q.2) (.of_bound 1 (.of_forall fun q => ?_))
    (((hj.contMDiff w hw).continuous.continuousAt.tendsto.comp tendsto_snd).isBigO_one ℝ)
  have h1 := abs_real_inner_le_norm (j w q.2) (j (ν q.1) q.2)
  have h2 := hc q.1
  have h3 := sq_nonneg ‖j (ν q.1) q.2‖
  rw [one_mul, norm_mul, norm_div, norm_norm, Real.norm_of_nonneg (by positivity :
    0 ≤ ‖j (ν q.1) q.2‖ ^ 2 + c q.1), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc ‖⟪j w q.2, j (ν q.1) q.2⟫_ℝ‖ * ‖j (ν q.1) q.2‖
      ≤ ‖j w q.2‖ * ‖j (ν q.1) q.2‖ * ‖j (ν q.1) q.2‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = ‖j w q.2‖ * ‖j (ν q.1) q.2‖ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)

end Small

variable [BorderedRiemannSurface S] {J : EndoField E X} {N : S → E →L[ℝ] E}

/-- Products of functions and forms. -/
private theorem smul_mem_bundleForms {r : S → ℝ} (hr : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ r)
    {f : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E} (hf : f ∈ bundleForms J u N) :
    (fun p => r p • f p) ∈ bundleForms J u N := by
  refine ⟨contMDiff_field_iff.2 fun v => ⟨(contMDiff_field_iff.1 hf.1 v).1, ?_⟩, fun p v =>
    ⟨?_, ?_⟩⟩
  · refine ((hr.comp (Bundle.contMDiff_proj _)).contMDiffAt.smul
      (contMDiff_field_iff.1 hf.1 v).2).congr_of_eventuallyEq (.of_forall fun q => map_smul _ _ _)
  · rw [smul_apply, map_smul, (hf.2 p v).1]
  · rw [smul_apply, smul_apply, (hf.2 p v).2, smul_neg, map_smul]

section Terms

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {j : (S → E) → S → V}
  {T : Type} {l : Filter T} {ν : T → S → E} {f : T → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E}
  {c : T → ℝ} (hj : IsJet u j) (hν : ∀ t, IsSmoothAlong u (ν t)) (hf : IsSmallForm u l ν f)
  (hc : ∀ t, 0 < c t)
include hj hν hf hc

/-- **Small forms as values of small operators.** -/
private theorem tendsto_smallOperator (hu : Continuous u) {w : S → E} (hw : IsSmoothAlong u w)
    (v₀ : TangentBundle (𝓡∂ 2) S) :
    Tendsto (fun q : T × TangentBundle (𝓡∂ 2) S =>
      (⟨u q.2.1, smallOperator j ν f c (some q.1) w q.2.1 q.2.2⟩ : TangentBundle 𝓘(ℝ, E) X))
        (l ×ˢ 𝓝 v₀) (𝓝 ⟨u v₀.1, 0⟩) := by
  obtain ⟨p₀, v₀⟩ := v₀
  have h1 : Tendsto (fun q : T × TangentBundle (𝓡∂ 2) S => q.2.1) (l ×ˢ 𝓝 ⟨p₀, v₀⟩) (𝓝 p₀) :=
    (FiberBundle.continuous_proj _ _).continuousAt.tendsto.comp tendsto_snd
  have h2 : Tendsto (fun q : T × TangentBundle (𝓡∂ 2) S => (q.1, q.2.1)) (l ×ˢ 𝓝 ⟨p₀, v₀⟩)
    (l ×ˢ 𝓝 p₀) := tendsto_fst.prodMk h1
  let r (q : T × S) : ℝ := ⟪j w q.2, j (ν q.1) q.2⟫_ℝ / (‖j (ν q.1) q.2‖ ^ 2 + c q.1)
  obtain ⟨C, hC⟩ := hj.exists_le p₀
  have h3 : (fun q : T × S => jetSize u p₀ (ν q.1) q.2) =O[l ×ˢ 𝓝 p₀]
      fun q => ‖j (ν q.1) q.2‖ := .of_bound C (by
    filter_upwards [tendsto_snd.eventually hC] with q hq
    rw [norm_norm, Real.norm_of_nonneg (show 0 ≤ jetSize u p₀ (ν q.1) q.2 from
      add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact hq _ (hν q.1))
  have h4 := (isLittleO_one_iff ℝ).1 (((isBigO_refl r (l ×ˢ 𝓝 p₀)).smul_isLittleO
    ((hf p₀).trans_isBigO h3)).trans_isBigO (isBigO_inner_div hj hc hw p₀))
  have h5 := (isBoundedBilinearMap_apply.continuous.tendsto _).comp ((h4.comp h2).prodMk_nhds
    ((tendsto_field_iff.1 (tendsto_id (x := 𝓝 (⟨p₀, v₀⟩ : TangentBundle (𝓡∂ 2) S)))).2.comp
      tendsto_snd))
  refine tendsto_field_iff.2 ⟨hu.continuousAt.tendsto.comp h1, h5.congr' ?_⟩
  filter_upwards [h1.eventually (extChartAt_source_mem_nhds (I := 𝓡∂ 2) p₀)] with q hq
  have hq' := mem_extChartAt_source (I := 𝓡∂ 2) q.2.1
  have h6 : tangentCoordChange (𝓡∂ 2) p₀ q.2.1 q.2.1
      (tangentCoordChange (𝓡∂ 2) q.2.1 p₀ q.2.1 q.2.2) = q.2.2 :=
    (tangentCoordChange_comp ⟨⟨hq', hq⟩, hq'⟩).trans (tangentCoordChange_self hq')
  refine Eq.trans ?_ (map_smul (tangentCoordChange 𝓘(ℝ, E) (u q.2.1) (u p₀) (u q.2.1)) _ _).symm
  exact congrArg (fun x => r (q.1, q.2.1) • tangentCoordChange 𝓘(ℝ, E) (u q.2.1) (u p₀) (u q.2.1)
    (f q.1 q.2.1 x)) h6

/-- The operators are small terms. -/
private theorem isSmallTerm_smallOperator (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)
    (hfm : ∀ t, f t ∈ bundleForms J u N) :
    letI : TopologicalSpace (Option T) := nhdsAdjoint none (map some l)
    IsSmallTerm u none (smallOperator j ν f c) := by
  let : TopologicalSpace (Option T) := nhdsAdjoint none (map some l)
  refine ⟨fun τ w w' hw hw' => ?_, fun τ a w hw => ?_, fun τ w p hw h0 h1 => ?_, fun w hw => ?_,
    fun w hw => rfl⟩
  · cases τ with
    | none => exact (add_zero _).symm
    | some t =>
      funext p
      simp only [smallOperator, Option.elim_some, hj.add w w' hw hw', Pi.add_apply, inner_add_left,
        add_div, add_smul]
  · cases τ with
    | none => exact (smul_zero (A := S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E) a).symm
    | some t =>
      funext p
      simp only [smallOperator, Option.elim_some, hj.smul a w hw, Pi.smul_apply, inner_smul_left,
        smul_smul, conj_trivial, mul_div_assoc]
  · cases τ with
    | none => rfl
    | some t =>
      simp only [smallOperator, Option.elim_some, hj.eq_zero w p hw h0 h1, inner_zero_left,
        zero_div, zero_smul]
  · refine continuous_iff_continuousAt.2 fun ⟨τ, v⟩ => ?_
    rw [ContinuousAt, nhds_prod_eq]
    cases τ with
    | none =>
      rw [nhds_nhdsAdjoint_same, sup_prod, tendsto_sup]
      constructor
      · rw [pure_prod, tendsto_map'_iff]
        exact (contMDiff_field_zero (hu.comp (Bundle.contMDiff_proj _))).continuous.tendsto v
      · rw [← map_id (f := 𝓝 v), prod_map_map_eq, tendsto_map'_iff]
        exact tendsto_smallOperator hj hν hf hc hu.continuous hw v
    | some t =>
      rw [nhds_nhdsAdjoint_of_ne _ (by simp), pure_prod, tendsto_map'_iff]
      refine (smul_mem_bundleForms (J := J) (N := N) (r := fun p => ⟪j w p, j (ν t) p⟫_ℝ /
        (‖j (ν t) p‖ ^ 2 + c t)) ?_ (hfm t)).1.continuous.tendsto v
      have h1 := hj.contMDiff _ (hν t)
      exact ((contDiff_inner (𝕜 := ℝ)).contMDiff.comp ((hj.contMDiff w hw).prodMk_space h1)).div₀
        (((contDiff_norm_sq ℝ).contMDiff.comp h1).add contMDiff_const) fun p =>
          (add_pos_of_nonneg_of_pos (sq_nonneg _) (hc t)).ne'

/-- **Small forms have small norms**, up to a factor. -/
private theorem eventually_norm_tgt_le {U0 : Submodule ℝ (S → E)}
    {T0 : Submodule ℝ (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E)} {W Z : Type*} [NormedAddCommGroup W]
    [NormedAddCommGroup Z] {emb : U0 → W} {tgt : T0 → Z} (hG : ∀ {Θ : Type} [TopologicalSpace Θ]
      (τ₀ : Θ) (G : Θ → (S → E) → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E), IsSmallTerm u τ₀ G →
        ∀ ε > 0, ∀ᶠ τ in 𝓝 τ₀, ∀ (w : U0) (f : T0), f.1 = G τ w.1 → ‖tgt f‖ ≤ ε * ‖emb w‖)
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) (hfm : ∀ t, f t ∈ bundleForms J u N) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ t in l, ∀ (w : U0) (f' : T0), (∀ p, f'.1 p =
      (⟪j w.1 p, j (ν t) p⟫_ℝ / (‖j (ν t) p‖ ^ 2 + c t)) • f t p) → ‖tgt f'‖ ≤ ε * ‖emb w‖ := by
  let : TopologicalSpace (Option T) := nhdsAdjoint none (map some l)
  have h := hG none (smallOperator j ν f c) (isSmallTerm_smallOperator hj hν hf hc hu hfm) ε hε
  rw [nhds_nhdsAdjoint_same] at h
  exact (eventually_map.1 (h.filter_mono le_sup_right)).mono fun t ht w f' hf' =>
    ht w f' (funext hf')

end Terms

section Single

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {j : (S → E) → S → V} {w : S → E}
  {p : S}

/-- Where the jet is zero, the linearised equation is zero. -/
theorem IsJet.linearisedEquation_eq_zero (hj : IsJet u j) (hw : IsSmoothAlong u w)
    (h : j w p = 0) : linearisedEquation J u w p = 0 := by
  obtain ⟨C, hC⟩ := hj.exists_le p
  have h1 := hC.self_of_nhds w hw
  rw [h, norm_zero, mul_zero, jetSize] at h1
  have h2 := norm_nonneg (fieldInCharts u p w (extChartAt (𝓡∂ 2) p p))
  have h3 := norm_nonneg (fderivWithin ℝ (fieldInCharts u p w) (range (𝓡∂ 2))
    (extChartAt (𝓡∂ 2) p p))
  have h4 := norm_eq_zero.1 (le_antisymm (by linarith) h2)
  have h5 := norm_eq_zero.1 (le_antisymm (by linarith) h3)
  have h6 : w p = 0 := by
    rw [fieldInCharts, extChartAt_to_inv] at h4
    rwa [tangentCoordChange_self (mem_extChartAt_source (u p))] at h4
  have h7 : alongDeriv u w p = 0 := by
    have h8 := fderivWithin_comp_symm (mem_extChartAt_target p) (extChartAt_to_inv (I := 𝓡∂ 2) p)
      ((contMDiff_field_iff.1 hw p).2.mdifferentiableAt (by simp))
    have h9 := h8.symm.trans h5
    refine ContinuousLinearMap.ext fun v => ?_
    have h10 := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E => L v) h9
    exact (congrArg (alongDeriv u w p) (tangentCoordChange_self
      (mem_extChartAt_source p)).symm).trans h10
  simp [linearisedEquation, h6, h7]

/-- Small multiples of a form. -/
theorem continuous_smul_form {f : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E} (hf : f ∈ bundleForms J u N)
    {x : S → ℝ} (hx : Continuous x) (hx0 : ∀ p, 0 ≤ x p) (hxf : ∀ p, x p = 0 → f p = 0) :
    Continuous fun q : ℝ × TangentBundle (𝓡∂ 2) S => (⟨u q.2.1,
      (|q.1| / (x q.2.1 + |q.1|)) • f q.2.1 q.2.2⟩ : TangentBundle 𝓘(ℝ, E) X) := by
  refine continuous_iff_continuousAt.2 fun ⟨δ, v⟩ => ?_
  have h1 := tendsto_field_iff.1 ((hf.1.continuous.comp (continuous_snd (X := ℝ))).tendsto (δ, v))
  refine tendsto_field_iff.2 ⟨h1.1, ?_⟩
  simp only [map_smul]
  have h2 : Tendsto (fun q : ℝ × TangentBundle (𝓡∂ 2) S => x q.2.1) (𝓝 (δ, v)) (𝓝 (x v.1)) :=
    (hx.comp ((FiberBundle.continuous_proj _ _).comp continuous_snd)).tendsto (δ, v)
  have h3 : Tendsto (fun q : ℝ × TangentBundle (𝓡∂ 2) S => |q.1|) (𝓝 (δ, v)) (𝓝 |δ|) :=
    (continuous_abs.comp continuous_fst).tendsto (δ, v)
  by_cases h : x v.1 + |δ| = 0
  · have h4 : f v.1 v.2 = 0 :=
      congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E => L v.2)
        (hxf v.1 (by linarith [hx0 v.1, abs_nonneg δ]))
    replace h1 := h1.2
    simp only at h1
    rw [h4] at h1
    rw [h4, smul_zero]
    refine squeeze_zero_norm (fun q => ?_) (tendsto_zero_iff_norm_tendsto_zero.1 h1)
    have h5 := abs_nonneg q.1
    have h6 := hx0 q.2.1
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _) (div_le_one_of_le₀ (by linarith) (by linarith))
  · exact (h3.div (h2.add h3) h).smul h1.2

end Single

/-- Bounds for multiples of a form. -/
private theorem norm_tgt_le_of_eventually {x : S → ℝ} (hx : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ x)
    (hx0 : ∀ p, 0 ≤ x p) {T0 : Submodule ℝ (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E)}
    (hT0 : (T0 : Set _) = bundleForms J u N) {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {tgt : T0 →ₗ[ℝ] Z} (htgt : ∀ f : ℝ → T0, (Continuous fun q : ℝ × TangentBundle (𝓡∂ 2) S =>
      (⟨u q.2.1, (f q.1).1 q.2.1 q.2.2⟩ : TangentBundle 𝓘(ℝ, E) X)) → Continuous fun δ => tgt (f δ))
    (f : T0) (hxf : ∀ p, x p = 0 → f.1 p = 0) {K : ℝ}
    (h : ∀ᶠ s in atTop, ∀ f' : T0, (∀ p, f'.1 p = (x p / (x p + Real.exp (-s))) • f.1 p) →
      ‖tgt f'‖ ≤ K) : ‖tgt f‖ ≤ K := by
  have hm {f} : f ∈ T0 ↔ f ∈ bundleForms J u N := by rw [← SetLike.mem_coe, hT0]
  have hg (δ : ℝ) : (fun p => (|δ| / (x p + |δ|)) • f.1 p) ∈ T0 := by
    rcases eq_or_ne δ 0 with rfl | hδ
    · simp only [abs_zero, zero_div, zero_smul]
      exact T0.zero_mem
    · refine hm.2 (smul_mem_bundleForms (contMDiff_const.div₀ (hx.add contMDiff_const) fun p => ?_)
        (hm.1 f.2))
      exact (add_pos_of_nonneg_of_pos (hx0 p) (abs_pos.2 hδ)).ne'
  let g (δ : ℝ) : T0 := ⟨_, hg δ⟩
  have h1 : Continuous fun δ => tgt (g δ) :=
    htgt g (continuous_smul_form (hm.1 f.2) hx.continuous hx0 hxf)
  have h2 : tgt (g 0) = 0 := by
    rw [show g 0 = 0 from Subtype.ext (funext fun p => by simp [g]), map_zero]
  have h3 : Tendsto (fun s => K + ‖tgt (g (Real.exp (-s)))‖) atTop (𝓝 K) := by
    have h4 := ((h1.tendsto 0).comp (Real.tendsto_exp_neg_atTop_nhds_zero)).norm.const_add K
    rwa [h2, norm_zero, add_zero] at h4
  refine ge_of_tendsto h3 (h.mono fun s hs => ?_)
  have h4 := hs (f - g (Real.exp (-s))) fun p => by
    have h5 := add_pos_of_nonneg_of_pos (hx0 p) (Real.exp_pos (-s))
    have h6 : x p / (x p + Real.exp (-s)) = 1 - Real.exp (-s) / (x p + Real.exp (-s)) := by
      rw [eq_sub_iff_add_eq, ← add_div, div_self h5.ne']
    rw [h6, sub_smul, one_smul]
    change f.1 p - (|Real.exp (-s)| / (x p + |Real.exp (-s)|)) • f.1 p = _
    rw [abs_of_pos (Real.exp_pos _)]
  rw [map_sub] at h4
  linarith [norm_le_norm_add_norm_sub' (tgt f) (tgt (g (Real.exp (-s))))]

/-- A Fredholm operator that is injective on the good unknowns is bounded below. -/
private theorem exists_norm_le_mul {U Q : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup Q]
    [Module ℝ Q] {U0 : Submodule ℝ U} {T0 : Submodule ℝ Q} {Q0 : Set (U → ℝ)} {W V : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace W] [CompleteSpace V] {R : Realisation U0 T0 Q0 W V} {D : U → Q} {L : W →L[ℝ] V}
    (hR : R.Realises D L) (hL : IsFredholm L) (hD : ∀ w : U0, D w = 0 → w = 0) :
    ∃ C, ∀ w, ‖w‖ ≤ C * ‖L w‖ := by
  have hi : Function.Injective L := (injective_iff_map_eq_zero L).2 fun w hw => by
    obtain ⟨x, rfl⟩ := hR.regular w 0 (hw.trans (map_zero R.tgt).symm)
    rw [hR.comm, ← map_zero R.tgt] at hw
    rw [hD x (congrArg Subtype.val (R.tgt_injective hw)), map_zero]
  obtain ⟨K, hK⟩ := L.antilipschitz_of_injective_of_isClosed_range hi hL.isClosed_range
  exact ⟨K, fun w => L.bound_of_antilipschitz hK w⟩

variable [FiniteDimensional ℝ E] [T2Space X] [CompactSpace S] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X} {T : Type}
  {l : Filter T} {ν : T → S → E} (hu : IsBorderedCurve J i u) (hN : IsNormalProjection J u N)
  (hinj : ∀ w ∈ bundleSections i u N, (∀ p, (N p).comp (linearisedEquation J u w p) = 0) → w = 0)
include hu hN hinj

/-- Sections that solve the equation up to small terms are zero. -/
private theorem eventually_eq_zero_of_forall (hν : ∀ t, ν t ∈ bundleSections i u N)
    (hf : IsSmallForm u l ν fun t p => (N p).comp (linearisedEquation J u (ν t) p)) :
    ∀ᶠ t in l, ν t = 0 := by
  obtain ⟨m, j, hj⟩ := exists_isJet hu
  obtain ⟨U0, T0, W, V, _, _, _, _, _, _, R, L, hU0, hT0, hL, -, -, htgt, -, hG⟩ :=
    exists_bundleRealisation hu (hN.isSubbundle hu)
  have hT0' {f} : f ∈ T0 ↔ f ∈ bundleForms J u N := by rw [← SetLike.mem_coe, hT0]
  let A : bundlePotentials J u N := ⟨0, fun w _ => (formSpace hu N).zero_mem⟩
  have hA (w : S → E) : bundleOperator J u N A.1 w =
    fun p => (N p).comp (linearisedEquation J u w p) := funext fun p => add_zero _
  have hfm (t : T) :
      (fun p => (N p).comp (linearisedEquation J u (ν t) p)) ∈ bundleForms J u N := by
    rw [← hA]
    exact bundleOperator_mem hu (hN.isSubbundle hu) A.2 (hν t).1
  obtain ⟨C, hC⟩ := exists_norm_le_mul (hL A).1 (hL A).2 fun w hw => Subtype.ext (hinj w.1
    (hU0.subset w.2) fun p => congrFun ((hA w.1).symm.trans hw) p)
  have h1 := eventually_norm_tgt_le (l := l ×ˢ atTop) (ν := fun q : T × ℝ => ν q.1)
    (c := fun q => Real.exp (-q.2)) (emb := R.emb) (tgt := R.tgt) hj (fun q => (hν q.1).1)
    (fun p₀ => (hf p₀).comp_tendsto (k := fun q : (T × ℝ) × S => (q.1.1, q.2))
      ((tendsto_fst.comp tendsto_fst).prodMk tendsto_snd)) (fun q => Real.exp_pos _)
    (fun τ₀ G hG' => hG τ₀ G hG'.1 hG'.2 hG'.3 hG'.4 hG'.5) hu.contMDiff (fun q => hfm q.1)
    (ε := (2 * (|C| + 1))⁻¹) (by positivity)
  filter_upwards [h1.curry] with t ht
  let w : U0 := ⟨ν t, hU0.superset (hν t)⟩
  have h2 := norm_tgt_le_of_eventually (x := fun p => ‖j (ν t) p‖ ^ 2)
    ((contDiff_norm_sq ℝ).contMDiff.comp (hj.contMDiff _ (hν t).1)) (fun p => sq_nonneg _) hT0
    (tgt := R.tgt) (fun f hf => htgt f hf) ⟨_, hT0'.2 (hfm t)⟩ (fun p hp => by
      have h3 := hj.linearisedEquation_eq_zero (J := J) (p := p) (hν t).1
        (norm_eq_zero.1 (sq_eq_zero_iff.1 hp))
      simp only [h3, ContinuousLinearMap.comp_zero])
    (ht.mono fun s hs f' hf' => hs w f' fun p => by
      rw [hf', real_inner_self_eq_norm_sq])
  have h3 := (hL A).1.comm w
  rw [show (⟨bundleOperator J u N A.1 w.1, _⟩ : T0) = ⟨_, hT0'.2 (hfm t)⟩ from
    Subtype.ext (hA w.1)] at h3
  have h4 := hC (R.emb w)
  rw [h3] at h4
  have h5 : ‖R.emb w‖ ≤ (|C| + 1) * ((2 * (|C| + 1))⁻¹ * ‖R.emb w‖) :=
    h4.trans (mul_le_mul (by linarith [le_abs_self C]) h2 (norm_nonneg _) (by positivity))
  have h6 : (|C| + 1) * ((2 * (|C| + 1))⁻¹ * ‖R.emb w‖) = ‖R.emb w‖ / 2 := by
    field_simp
  have h7 : R.emb w = 0 := norm_eq_zero.1 (by linarith [norm_nonneg (R.emb w)])
  exact congrArg Subtype.val (R.emb_injective (h7.trans (map_zero R.emb).symm))

/-- **Sections that solve the equation up to small terms** are zero, if the equation has no
solutions but zero. -/
theorem eventually_eq_zero_of_isSmallForm (hν : ∀ᶠ t in l, ν t ∈ bundleSections i u N)
    (hf : IsSmallForm u l ν fun t p => (N p).comp (linearisedEquation J u (ν t) p)) :
    ∀ᶠ t in l, ν t = 0 := by
  classical
  let ν' (t : T) : S → E := if ν t ∈ bundleSections i u N then ν t else 0
  have h1 : ∀ᶠ t in l, ν t = ν' t := hν.mono fun t ht => (if_pos ht).symm
  have h2 := eventually_eq_zero_of_forall (l := l) (ν := ν') hu hN hinj (fun t => ?_)
    fun p₀ => (hf p₀).congr' ?_ ?_
  · filter_upwards [h1, h2] with t h3 h4 using h3.trans h4
  · simp only [ν']
    split_ifs with h
    · exact h
    · exact (sectionSpace hu N).zero_mem
  · filter_upwards [h1.prod_inl _] with q hq using by rw [hq]
  · filter_upwards [h1.prod_inl _] with q hq using by rw [hq]

end BareCurves
