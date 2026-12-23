/-
Connections of families of bordisms with constant intervals.
-/
import Canon.Lemmas.Bordism.Higher.CircleSlice

/-!
# Connections that keep the heights over the intervals

A family of bordisms whose intervals do not depend on the parameter has a connection that keeps the
heights over the intervals.  Its transport curves exist along every straight line of the extended
simplex.

## Main definitions

* `HigherBord.IsLevelConnection σ A B O L`: the connection `L` keeps the heights over the intervals.

## Main results

* `HigherBord.PBordSimplex.exists_isLevelConnection`: there is such a connection.
* `HigherBord.PBordSimplex.eq_zero_of_interval`: functions that vanish over the inner points of an
  interval vanish to first order over its end points.
-/

open Filter Set Topology
open scoped ContDiff

noncomputable section

namespace HigherBord

variable {r n d l : ℕ} {k : Fin d → ℕ}

/-- A function that is constant on an interval, clamped to it, does not change to first order. -/
theorem hasDerivAt_clamp {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ} {g' t : ℝ} (hg : HasDerivAt g g' t)
    (h : a ≤ g t → g t ≤ b → g' = 0) : HasDerivAt (fun s => max a (min b (g s))) 0 t := by
  by_cases h₁ : g t < a
  · refine (hasDerivAt_const t a).congr_of_eventuallyEq ?_
    filter_upwards [hg.continuousAt.eventually_lt continuousAt_const h₁] with s hs
    exact max_eq_left ((min_le_right _ _).trans hs.le)
  by_cases h₂ : b < g t
  · refine (hasDerivAt_const t b).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_const.eventually_lt hg.continuousAt h₂] with s hs
    exact (congrArg (max a) (min_eq_left hs.le)).trans (max_eq_right hab)
  obtain rfl := h (not_lt.1 h₁) (not_lt.1 h₂)
  rw [hasDerivAt_iff_isLittleO] at hg ⊢
  refine Asymptotics.IsBigO.trans_isLittleO (Asymptotics.IsBigO.of_bound 1
    (Eventually.of_forall fun s => ?_)) hg
  simp only [smul_zero, sub_zero, one_mul, Real.norm_eq_abs]
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
  exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) le_rfl)

/-- A function that vanishes on a family over the inner points of an interval vanishes to first
order over its end points as well. -/
theorem PBordSimplex.eq_zero_of_interval (σ : PBordSimplex r n d k l) {i : Fin d}
    {j : Fin (k i + 1)} {a b : ℝ} (ha : ∀ s, (σ.I i).a j s = a) (hb : ∀ s, (σ.I i).b j s = b)
    {x : Total r d l} (hx : x ∈ σ.M) (hxa : a ≤ x.2.1 i) (hxb : x.2.1 i ≤ b)
    {G : Ambient r d l → ℝ} (hG : DifferentiableAt ℝ G x.toAmbient)
    (h : ∀ y ∈ σ.M, a < y.2.1 i → y.2.1 i < b → G y.toAmbient = 0) :
    G x.toAmbient = 0 ∧
      ∀ w, IsTangent (Total.toAmbient '' σ.M) x.toAmbient w → fderiv ℝ G x.toAmbient w = 0 := by
  have hab : a < b := ha x.2.2 ▸ hb x.2.2 ▸ (σ.I i).lt j x.2.2
  obtain ⟨-, c, F, -, hF, -, hon⟩ :=
    σ.cut_submersive i j x hx ((ha _).le.trans hxa) (hxb.trans (hb _).ge)
  obtain ⟨u, hu, hpu⟩ := hon (Pi.single ⟨i, le_rfl⟩ 1, 0) ⟨trivial, Submodule.zero_mem _⟩
  have hui : u.2.1 i = 1 := by
    have := congrFun (congrArg Prod.fst hpu) ⟨i, le_rfl⟩
    simpa [cutProj] using this
  -- the direction into the interval
  obtain ⟨ε, hε, hin⟩ : ∃ ε : ℝ, ε * ε = 1 ∧
      ∀ᶠ y in 𝓝 (x.2.1 i), 0 < ε * (y - x.2.1 i) → y ∈ Ioo a b := by
    rcases hxb.lt_or_eq with h | h
    · refine ⟨1, one_mul 1, ?_⟩
      filter_upwards [gt_mem_nhds h] with y hy hy'
      exact ⟨by linarith, hy⟩
    · refine ⟨-1, by norm_num, ?_⟩
      filter_upwards [lt_mem_nhds (h ▸ hab)] with y hy hy'
      exact ⟨hy, by linarith⟩
  -- vectors that point into the interval
  have key : ∀ w, fderiv ℝ F x.toAmbient w = 0 → 0 < ε * w.2.1 i →
      G x.toAmbient = 0 ∧ fderiv ℝ G x.toAmbient w = 0 := by
    intro w hw hwi
    obtain ⟨γ, hγ, hγ0, hγM⟩ := hF.exists_curve ⟨x, hx, rfl⟩ hw
    have hγi : HasDerivAt (fun t => (γ t).2.1 i) (w.2.1 i) 0 :=
      ((ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.fst ℝ _ _).comp
        (ContinuousLinearMap.snd ℝ (Fin r → ℝ) ((Fin d → ℝ) × (Fin (l + 1) → ℝ))))
        ).hasFDerivAt.comp_hasDerivAt 0 hγ
    have hi0 : (γ 0).2.1 i = x.2.1 i := congrArg (fun e : Ambient r d l => e.2.1 i) hγ0
    have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < ε * ((γ t).2.1 i - x.2.1 i) := by
      have h := (hasDerivAt_iff_tendsto_slope_zero.1 (hγi.const_mul ε)).eventually (lt_mem_nhds hwi)
      filter_upwards [h.filter_mono (nhdsWithin_mono _ fun t (ht : 0 < t) => ht.ne'),
        self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
      rw [zero_add, smul_eq_mul, hi0, ← mul_sub] at ht
      exact (pos_iff_pos_of_mul_pos ht).1 (inv_pos.2 ht0)
    have hzero : ∀ᶠ t in 𝓝[>] (0 : ℝ), G (γ t) = 0 := by
      filter_upwards [hpos, hγM.filter_mono nhdsWithin_le_nhds,
        (hi0 ▸ hγi.continuousAt.eventually (hi0.symm ▸ hin)).filter_mono nhdsWithin_le_nhds]
        with t h₁ ⟨y, hy, hyt⟩ h₂
      have h₃ := h₂ h₁
      rw [← hyt] at h₃ ⊢
      exact h y hy h₃.1 h₃.2
    have hGγ : HasDerivAt (fun t => G (γ t)) (fderiv ℝ G x.toAmbient w) 0 :=
      hG.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ hγ0.symm
    have hG0 : G (γ 0) = 0 := by
      have h₁ : Tendsto (fun t => G (γ t)) (𝓝[>] 0) (𝓝 (G (γ 0))) :=
        hGγ.continuousAt.continuousWithinAt
      exact tendsto_nhds_unique (h₁.congr' hzero) tendsto_const_nhds
    refine ⟨hγ0 ▸ hG0, ?_⟩
    have h₁ : HasDerivWithinAt (fun t => G (γ t)) 0 (Ioi 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Ioi 0) (0 : ℝ)).congr_of_eventuallyEq hzero hG0
    exact (uniqueDiffWithinAt_Ioi 0).eq_deriv _ hGγ.hasDerivWithinAt h₁
  have huF := key (ε • u) (by rw [map_smul, hu, smul_zero]) (by simp [hui, hε])
  refine ⟨huF.1, fun w hw => ?_⟩
  have hwF : fderiv ℝ F x.toAmbient w = 0 := hw c F hF
  let C : ℝ := |w.2.1 i| + 1
  have h₁ := (key (w + C • ε • u) (by rw [map_add, map_smul, map_smul, hu, hwF]; simp) ?_).2
  · rwa [map_add, map_smul, huF.2, smul_zero, add_zero] at h₁
  · have h₂ : ε * (w + C • ε • u).2.1 i = ε * w.2.1 i + C := by
      simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, hui]
      linear_combination C * hε
    have h₃ : |ε| = 1 := by
      have := abs_mul_abs_self ε
      nlinarith [abs_nonneg ε]
    have h₄ : -|w.2.1 i| ≤ ε * w.2.1 i := by
      have := neg_abs_le (ε * w.2.1 i)
      rwa [abs_mul, h₃, one_mul] at this
    rw [h₂]
    simp only [C]
    linarith

/-- The connection `L` of a family of bordisms whose intervals `[A i j, B i j]` do not depend on the
parameter keeps the heights in the directions `b ≥ i` over the intervals of the direction `i` and is
horizontal where the family does not depend on the parameter to first order.  Its transport curves
exist along every straight line of the extended simplex and stay on the same sides of the
intervals. -/
structure IsLevelConnection (σ : PBordSimplex r n d k l) (A B : ∀ i, Fin (k i + 1) → ℝ)
    (O : Set (Ambient r d l)) (L : Ambient r d l → (Fin (l + 1) → ℝ) →L[ℝ] Ambient r d l) :
    Prop where
  isOpen : IsOpen O
  contDiffOn : ContDiffOn ℝ ∞ L O
  subset : Total.toAmbient '' σ.M ⊆ O
  a_eq (i j s) : (σ.I i).a j s = A i j
  b_eq (i j s) : (σ.I i).b j s = B i j
  height (i j) : ∀ e ∈ Total.toAmbient '' σ.M, A i j ≤ e.2.1 i → e.2.1 i ≤ B i j →
    ∀ v ∈ simplexDirection l, ∀ b, i ≤ b → (L e v).2.1 b = 0
  horizontal : ∀ e ∈ Total.toAmbient '' σ.M, ∀ v ∈ simplexDirection l,
    IsTangent (Total.toAmbient '' σ.M) e (0, 0, v) → L e v = (0, 0, v)
  exists_curve : ∀ x ∈ σ.M, ∀ v ∈ simplexDirection l,
    ∃ γ, γ 0 = x.toAmbient ∧ LineTransport.IsCurve O L v γ ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, γ τ ∈ Total.toAmbient '' σ.M ∧ (γ τ).2.2 = x.2.2.1 + τ • v ∧
        ∀ i j, max (A i j) (min (B i j) ((γ τ).2.1 i)) = max (A i j) (min (B i j) (x.2.1 i))

/-- A family of bordisms whose intervals do not depend on the parameter has a connection that keeps
the heights over the intervals. -/
theorem PBordSimplex.exists_isLevelConnection (σ : PBordSimplex r n d k l)
    {A B : ∀ i, Fin (k i + 1) → ℝ} (hA : ∀ i j s, (σ.I i).a j s = A i j)
    (hB : ∀ i j s, (σ.I i).b j s = B i j) : ∃ O L, IsLevelConnection σ A B O L := by
  let O : Set (Ambient r d l) := {e | ∀ i, A i 0 < e.2.1 i ∧ e.2.1 i < B i (Fin.last _)}
  have hc : ∀ i, Continuous fun e : Ambient r d l => e.2.1 i := fun i => by fun_prop
  have hO : IsOpen O := by
    simp only [O, ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦
      (isOpen_lt continuous_const (hc i)).inter (isOpen_lt (hc i) continuous_const)
  set M' : Set (Ambient r d l) := Total.toAmbient '' σ.M
  have hMO : M' ⊆ O := by
    rintro _ ⟨x, hx, rfl⟩ i
    obtain ⟨h₁, h₂⟩ := σ.subset_box x hx i
    exact ⟨(hA i 0 _).symm.trans_lt h₁, h₂.trans_eq (hB i _ _)⟩
  have hAB : ∀ i j, A i j < B i j := fun i j =>
    hA i j (ExtSimplex.vertex 0) ▸ hB i j (ExtSimplex.vertex 0) ▸ (σ.I i).lt j _
  let Z : Fin d → Set (Ambient r d l) := fun i => {e | ∃ j, A i j ≤ e.2.1 i ∧ e.2.1 i ≤ B i j}
  obtain ⟨L, hL, hLM⟩ := σ.exists_lift_of_rate hO (Z := Z) (R := fun _ => 0)
    (fun e he hc => by
      have hsum : ∑ i, e.2.2 i = 1 := by
        have hs : IsClosed {y : Ambient r d l | ∑ i, y.2.2 i = 1} :=
          isClosed_eq (by fun_prop) continuous_const
        exact closure_minimal (by rintro _ ⟨x, -, rfl⟩; exact x.2.2.2) hs hc
      refine mem_toAmbient_image.2 ⟨hsum, σ.isClosed _ ?_ fun i ↦ ?_⟩
      · rw [Total.isInducing_toAmbient.closure_eq_preimage_closure_image]
        exact hc
      · rw [hA, hB]
        exact he i)
    (fun i => by
      simp only [Z, ofPred_exists]
      exact isClosed_iUnion_of_finite fun j =>
        (isClosed_le continuous_const (hc i)).inter (isClosed_le (hc i) continuous_const))
    (fun i x _ ⟨j, h₁, h₂⟩ => ⟨j, (hA i j _).le.trans h₁, h₂.trans (hB i j _).ge⟩)
    contDiffOn_const
  refine ⟨O, L, hO, hL, hMO, hA, hB, fun i j e he h₁ h₂ v hv b hb =>
    (hLM e (hMO he) he v hv).2.2.1 i ⟨j, h₁, h₂⟩ b hb, fun e he v hv =>
    (hLM e (hMO he) he v hv).2.2.2 rfl, fun x hx v hv => ?_⟩
  -- the quantities that do not change along the curves
  let S : Type := (∀ i, Fin (k i + 1) → ℝ) × (Fin (l + 1) → ℝ)
  let P : Ambient r d l → S := fun e => (fun i j => max (A i j) (min (B i j) (e.2.1 i)), e.2.2)
  have hPc : Continuous P := by fun_prop
  let L' : Ambient r d l → S →L[ℝ] Ambient r d l := fun e =>
    (L e).comp (ContinuousLinearMap.snd ℝ _ _)
  have hP : ∀ (τ : ℝ) i j, (P x.toAmbient + τ • ((0, v) : S)).1 i j =
      max (A i j) (min (B i j) (x.2.1 i)) := fun τ i j => by
    change max (A i j) (min (B i j) (x.2.1 i)) + τ * 0 = _
    rw [mul_zero, add_zero]
  let line : ℝ → ExtSimplex l := fun τ ↦ ⟨x.2.2.1 + τ • v, by
    simp [Finset.sum_add_distrib, ← Finset.mul_sum, (mem_simplexDirection _).1 hv, x.2.2.2]⟩
  have hline : Continuous line := Continuous.subtype_mk (by fun_prop) _
  -- the part of the family where they agree with those of the point
  let Q : Set ((Fin d → ℝ) × ExtSimplex l) := (univ.pi fun i => Icc
    (max (A i 0) (min (B i 0) (x.2.1 i)))
    (max (A i (Fin.last _)) (min (B i (Fin.last _)) (x.2.1 i)))) ×ˢ (line '' Icc 0 1)
  have hQ : IsCompact Q :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_Icc.image hline)
  have hx' := fun i => hMO ⟨x, hx, rfl⟩ i
  have hQbox : Q ⊆ boxFamily σ.I := by
    rintro q ⟨hq, -⟩ i
    obtain ⟨h₁, h₂⟩ := hq i (mem_univ i)
    rw [hA, hB]
    exact ⟨lt_of_lt_of_le (lt_max_of_lt_right (lt_min (hAB i 0) (hx' i).1)) h₁,
      lt_of_le_of_lt h₂ (max_lt (hAB i _) (min_lt_of_right_lt (hx' i).2))⟩
  have hC : IsCompact {e ∈ M' | ∃ τ ∈ Icc (0 : ℝ) 1, P e = P x.toAmbient + τ • ((0, v) : S)} := by
    have hK := (σ.proper Q hQbox hQ).image Total.continuous_toAmbient
    have hcl : IsClosed (P ⁻¹' ((fun τ : ℝ => P x.toAmbient + τ • ((0, v) : S)) '' Icc 0 1)) :=
      (isCompact_Icc.image (by fun_prop)).isClosed.preimage hPc
    convert hK.inter_right hcl using 1
    ext e
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, τ, hτ, he⟩
      refine ⟨⟨y, ⟨hy, fun i _ => ?_, τ, hτ, Subtype.ext ?_⟩, rfl⟩, τ, hτ, he.symm⟩
      · have he' := fun j => (congrFun (congrFun (congrArg Prod.fst he) i) j).trans (hP τ i j)
        have hy' := hMO ⟨y, hy, rfl⟩ i
        exact ⟨(he' 0).symm.trans_le (max_le hy'.1.le (min_le_right _ _)),
          (le_max_of_le_right (le_min hy'.2.le le_rfl)).trans_eq (he' (Fin.last _))⟩
      · exact (congrArg Prod.snd he).symm
    · rintro ⟨⟨y, ⟨hy, -⟩, rfl⟩, τ, hτ, he⟩
      exact ⟨⟨y, hy, rfl⟩, τ, hτ, he.symm⟩
  obtain ⟨γ, hγ0, hγ, hγM⟩ := exists_isCurve_of_isCompact (L := L') (P := P) (v := ((0, v) : S)) hO
    (hL.clm_comp contDiffOn_const) (fun e he => by
      obtain ⟨y, hy, rfl⟩ := he
      obtain ⟨-, c, F, -, hF, -, -⟩ := σ.submersion y hy
      exact ⟨c, F, hF⟩)
    (fun e he => (hLM e (hMO he) he v hv).1) hPc.continuousOn
    (fun γ t hγt hγ => by
      obtain ⟨-, h₂, h₃, -⟩ := hLM _ (hMO hγt) hγt v hv
      refine HasDerivAt.prodMk (hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => ?_) ?_
      · refine hasDerivAt_clamp (hAB i j).le (g' := (L (γ t) v).2.1 i) ?_
          fun h₄ h₅ => h₃ i ⟨j, h₄, h₅⟩ i le_rfl
        exact ((ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.fst ℝ _ _).comp
          (ContinuousLinearMap.snd ℝ (Fin r → ℝ) ((Fin d → ℝ) × (Fin (l + 1) → ℝ))))
          ).hasFDerivAt.comp_hasDerivAt t hγ
      · refine (((ContinuousLinearMap.snd ℝ _ _).comp
          (ContinuousLinearMap.snd ℝ (Fin r → ℝ) ((Fin d → ℝ) × (Fin (l + 1) → ℝ)))
          ).hasFDerivAt.comp_hasDerivAt t hγ).congr_deriv h₂)
    (mem_image_of_mem _ hx) hMO hC
  exact ⟨γ, hγ0, hγ, fun τ hτ => ⟨(hγM τ hτ).1, congrArg Prod.snd (hγM τ hτ).2, fun i j =>
    (congrFun (congrFun (congrArg Prod.fst (hγM τ hτ).2) i) j).trans (hP τ i j)⟩⟩

end HigherBord
