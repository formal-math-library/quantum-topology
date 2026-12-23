import Canon.Lemmas.Bordism.Higher.FamilyIsotopy
import Canon.Lemmas.Bordism.Higher.Trivialisation

/-!
# Isotopies that carry a family of slabs along

A family `T` of submanifolds of a vector space, one at each time, is cut by the levels `0` and `1`
of a linear form `ℓ`. If the part between the levels is compact at the times between `0` and `1`
and near each of its points there are tangent vectors that run forward in time and, on the two
levels, along the level, then an isotopy of the vector space carries the slab at time `0` to those
at the other times, and the levels to themselves.

## Main results

* `HigherBord.exists_slab_isotopy`: the isotopy.
-/

open Set Filter Topology
open scoped ContDiff NNReal Manifold

namespace HigherBord

/-- A smooth function on the line whose speed is bounded by a multiple of its size does not leave
zero. -/
theorem eq_zero_of_abs_deriv_le {η η' : ℝ → ℝ} (hη : ∀ t, HasDerivAt η (η' t) t) {K : ℝ}
    (hK : ∀ t, |η' t| ≤ K * |η t|) {t₀ : ℝ} (h0 : η t₀ = 0) (t : ℝ) : η t = 0 := by
  have key : ∀ (ζ ζ' : ℝ → ℝ), (∀ t, HasDerivAt ζ (ζ' t) t) → (∀ t, |ζ' t| ≤ K * |ζ t|) →
      ∀ a, ζ a = 0 → ∀ b, a ≤ b → ζ b = 0 := fun ζ ζ' hζ hK a ha b hab => by
    have h := norm_le_gronwallBound_of_norm_deriv_right_le (f := ζ) (f' := ζ') (δ := 0) (K := K)
      (ε := 0) (a := a) (b := b)
      (continuous_iff_continuousAt.2 fun t => (hζ t).continuousAt).continuousOn
      (fun t _ => (hζ t).hasDerivWithinAt) (by simp [ha])
      (fun t _ => by simpa using hK t) b (right_mem_Icc.2 hab)
    simpa [gronwallBound_ε0] using h
  rcases le_total t₀ t with h | h
  · exact key η η' hη hK t₀ h0 t h
  · have := key (fun s => η (-s)) (fun s => -η' (-s))
      (fun s => by simpa [Function.comp_def] using (hη (-s)).scomp s (hasDerivAt_neg s))
      (fun s => by simpa using hK (-s)) (-t₀) (by simpa using h0) (-t) (neg_le_neg h)
    simpa using this

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Local smooth fields tangent to a family near a compact part of it patch to a smooth field with
compact support. -/
theorem exists_slab_field {T C : Set (E × ℝ)} {ℓ : E →L[ℝ] ℝ} (hC : IsCompact C)
    (hl : ∀ y ∈ C, ∃ (L : E × ℝ → E × ℝ) (U : Set (E × ℝ)), IsOpen U ∧ y ∈ U ∧
      ContDiffOn ℝ ∞ L U ∧ ∀ z ∈ U, (z ∈ T → IsTangent T z (L z) ∧ (L z).2 = 1) ∧
        (ℓ y.1 ∉ Ioo (0 : ℝ) 1 → ℓ (L z).1 = 0)) :
    ∃ W : E × ℝ → E, ContDiff ℝ ∞ W ∧ HasCompactSupport W ∧
      (∀ y, ℓ y.1 ∉ Ioo (0 : ℝ) 1 → ℓ (W y) = 0) ∧
      ∀ y ∈ C, ∀ᶠ z in 𝓝 y, z ∈ T → IsTangent T z (W z, 1) := by
  have hℓc : Continuous fun y : E × ℝ => ℓ y.1 := ℓ.continuous.comp continuous_fst
  choose! L U hU hyU hL hLT using hl
  let V : E × ℝ → Set (E × ℝ) := fun y => U y ∩ {z | ℓ y.1 ∈ Ioo (0 : ℝ) 1 → ℓ z.1 ∈ Ioo (0 : ℝ) 1}
  have hV : ∀ y ∈ C, IsOpen (V y) := fun y hy => by
    refine (hU y hy).inter ?_
    by_cases h : ℓ y.1 ∈ Ioo (0 : ℝ) 1
    · rw [show {z : E × ℝ | ℓ y.1 ∈ Ioo (0 : ℝ) 1 → ℓ z.1 ∈ Ioo (0 : ℝ) 1} =
        (fun z : E × ℝ => ℓ z.1) ⁻¹' Ioo 0 1 from Set.ext fun z => ⟨fun hz => hz h, fun hz _ => hz⟩]
      exact isOpen_Ioo.preimage hℓc
    · rw [show {z : E × ℝ | ℓ y.1 ∈ Ioo (0 : ℝ) 1 → ℓ z.1 ∈ Ioo (0 : ℝ) 1} = univ from
        eq_univ_of_forall fun z h' => absurd h' h]
      exact isOpen_univ
  have hOo : IsOpen (⋃ y ∈ C, V y) := isOpen_biUnion hV
  have hCO : C ⊆ ⋃ y ∈ C, V y := fun y hy => mem_biUnion hy ⟨hyU y hy, fun h => h⟩
  generalize hO : (⋃ y ∈ C, V y) = O at hOo hCO
  have ht : ∀ z, Convex ℝ {w : E × ℝ | (z ∈ T → IsTangent T z w ∧ w.2 = 1) ∧
      (ℓ z.1 ∉ Ioo (0 : ℝ) 1 → ℓ w.1 = 0)} := fun z w₁ h₁ w₂ h₂ a b _ _ hab =>
    ⟨fun hz => ⟨fun c F hF' => by
        rw [map_add, map_smul, map_smul, (h₁.1 hz).1 c F hF', (h₂.1 hz).1 c F hF', smul_zero,
          smul_zero, add_zero], by
        simp [(h₁.1 hz).2, (h₂.1 hz).2, hab]⟩,
      fun hz => by simp [h₁.2 hz, h₂.2 hz]⟩
  obtain ⟨M, hM, hMt⟩ := exists_contDiffOn_forall_mem_convex hOo ht fun z hz => by
    rw [← hO] at hz
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 hz
    exact ⟨L y, V y, hV y hy, hzy, (hL y hy).mono inter_subset_left, fun x hx _ =>
      ⟨(hLT y hy x hx.1).1, fun h => (hLT y hy x hx.1).2 fun h' => h (hx.2 h')⟩⟩
  -- cut off far away
  obtain ⟨K₁, hK₁, hCK₁, hK₁O⟩ := exists_compact_between hC hOo hCO
  obtain ⟨K₂, hK₂, hK₁₂, hK₂O⟩ := exists_compact_between hK₁ hOo hK₁O
  obtain ⟨χ, hχs, -, hχsupp, hχone⟩ :=
    exists_contMDiff_support_eq_eq_one_iff 𝓘(ℝ, E × ℝ) (n := ⊤) isOpen_interior
      hK₁.isClosed hK₁₂
  have hχout : ∀ y, y ∉ K₂ → χ y = 0 := fun y hy => by
    by_contra h
    exact hy (interior_subset (hχsupp ▸ (h : y ∈ Function.support χ)))
  refine ⟨fun y => χ y • (M y).1, contDiff_iff_contDiffAt.2 fun y => ?_,
    HasCompactSupport.of_support_subset_isCompact hK₂ fun y hy => ?_, fun y hy => ?_,
    fun y hy => ?_⟩
  · by_cases hy : y ∈ K₂
    · exact hχs.contDiff.contDiffAt.smul ((hM.contDiffAt (hOo.mem_nhds (hK₂O hy))).fst)
    · refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
      filter_upwards [hK₂.isClosed.isOpen_compl.mem_nhds hy] with w hw
      simp [hχout w hw]
  · by_contra h
    exact hy (by simp [hχout y h])
  · by_cases h : y ∈ K₂
    · simp [(hMt y (hK₂O h)).2 hy]
    · simp [hχout y h]
  · filter_upwards [mem_interior_iff_mem_nhds.1 (hCK₁ hy), hOo.mem_nhds (hCO hy)]
      with z hz hzO hzT
    have h := (hMt z hzO).1 hzT
    have : ((χ z • (M z).1, 1) : E × ℝ) = M z := Prod.ext (by simp [(hχone z).1 hz]) h.2.symm
    rw [this]
    exact h.1

/-- **Slabs are carried along.** -/
theorem exists_slab_isotopy {T : Set (E × ℝ)} {ℓ : E →L[ℝ] ℝ}
    (hK : IsCompact {y ∈ T | ℓ y.1 ∈ Icc (0 : ℝ) 1 ∧ y.2 ∈ Icc (0 : ℝ) 1})
    (hF : ∀ y ∈ {y ∈ T | ℓ y.1 ∈ Icc (0 : ℝ) 1 ∧ y.2 ∈ Icc (0 : ℝ) 1},
      ∃ (c : ℕ) (F : E × ℝ → Fin c → ℝ), IsLocalEquation T y F)
    (hl : ∀ y ∈ {y ∈ T | ℓ y.1 ∈ Icc (0 : ℝ) 1 ∧ y.2 ∈ Icc (0 : ℝ) 1},
      ∃ (L : E × ℝ → E × ℝ) (U : Set (E × ℝ)), IsOpen U ∧ y ∈ U ∧ ContDiffOn ℝ ∞ L U ∧
        ∀ z ∈ U, (z ∈ T → IsTangent T z (L z) ∧ (L z).2 = 1) ∧
          (ℓ y.1 ∉ Ioo (0 : ℝ) 1 → ℓ (L z).1 = 0)) :
    ∃ Θ Ξ : ℝ → E → E, ContDiff ℝ ∞ (fun p : ℝ × E => Θ p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × E => Ξ p.1 p.2) ∧ (∀ x, Θ 0 x = x) ∧ (∀ u x, Ξ u (Θ u x) = x) ∧
      (∀ u x, Θ u (Ξ u x) = x) ∧
      (∀ u x, (ℓ (Θ u x) = 0 ↔ ℓ x = 0) ∧ (ℓ (Θ u x) = 1 ↔ ℓ x = 1) ∧
        (ℓ (Θ u x) ∈ Icc (0 : ℝ) 1 ↔ ℓ x ∈ Icc (0 : ℝ) 1)) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ x, ℓ x ∈ Icc (0 : ℝ) 1 → ((Θ u x, u) ∈ T ↔ (x, 0) ∈ T) := by
  obtain ⟨W, hWs, hWc, hWℓ, hWT⟩ := exists_slab_field hK hl
  obtain ⟨K, hKl⟩ := (hWs.of_le (by simp)).lipschitzWith_of_hasCompactSupport hWc one_ne_zero
  obtain ⟨B, hB⟩ := hWc.exists_bound_of_continuous hWs.continuous
  let V : E × ℝ → E × ℝ := fun y => (W y, 1)
  have hV : ContDiff ℝ ∞ V := hWs.prodMk contDiff_const
  have hKV : LipschitzWith (max K 0) V := hKl.prodMk (LipschitzWith.const 1)
  obtain ⟨Φ, hΦ, h0, hd, hadd⟩ := SmoothFlow.exists_contDiff_flow_of_bounded hV hKV
    (C := ⟨max B 1, zero_le_one.trans (le_max_right _ _)⟩) fun y => by
      simp only [V, Prod.norm_mk]
      exact max_le_max (hB y) (by simp)
  -- the time passes uniformly
  have htime : ∀ t y, (Φ t y).2 = y.2 + t := fun t y => by
    have h1 : ∀ s, HasDerivAt (fun s => (Φ s y).2 - s) 0 s := fun s => by
      simpa [V, Function.comp_def] using
        (hasFDerivAt_snd.comp_hasDerivAt s (hd s y)).fun_sub (hasDerivAt_id' s)
    have h2 := is_const_of_deriv_eq_zero (fun s => (h1 s).differentiableAt)
      (fun s => (h1 s).deriv) t 0
    simp only [h0, sub_zero] at h2
    linarith
  have hpair : ∀ u x, Φ u (x, 0) = ((Φ u (x, 0)).1, u) := fun u x =>
    Prod.ext rfl ((htime _ _).trans (zero_add u))
  have hpair' : ∀ u x, Φ (-u) (x, u) = ((Φ (-u) (x, u)).1, 0) := fun u x =>
    Prod.ext rfl ((htime _ _).trans (add_neg_cancel u))
  have hinv : ∀ u y, Φ (-u) (Φ u y) = y := fun u y => by rw [← hadd, neg_add_cancel, h0]
  -- the levels are kept
  have hlev : ∀ (c : ℝ), c ∉ Ioo (0 : ℝ) 1 → ∀ y, ℓ y.1 = c → ∀ t, ℓ (Φ t y).1 = c := by
    intro c hc y hy t
    by_cases he : ∃ e, ℓ e = 1
    · obtain ⟨e, he⟩ := he
      have h1 : ∀ s, HasDerivAt (fun s => ℓ (Φ s y).1 - c) (ℓ (W (Φ s y))) s := fun s => by
        simpa [V, Function.comp_def] using (ℓ.hasFDerivAt.comp_hasDerivAt s
          (hasFDerivAt_fst.comp_hasDerivAt s (hd s y))).sub_const c
      refine sub_eq_zero.1 (eq_zero_of_abs_deriv_le h1 (K := ‖ℓ‖ * (K * ‖e‖)) (fun s => ?_)
        (t₀ := 0) (by simp [h0, hy]) t)
      set z := Φ s y
      have h2 : ℓ (W (z.1 - (ℓ z.1 - c) • e, z.2)) = 0 := hWℓ _ (by simpa [he] using hc)
      have h3 : dist (W z) (W (z.1 - (ℓ z.1 - c) • e, z.2)) ≤ K * (|ℓ z.1 - c| * ‖e‖) := by
        refine (hKl.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ K.2)
        have h4 : 0 ≤ |ℓ z.1 - c| * ‖e‖ := by positivity
        simpa [Prod.dist_eq, norm_smul] using h4
      calc |ℓ (W z)| = ‖ℓ (W z - W (z.1 - (ℓ z.1 - c) • e, z.2))‖ := by simp [h2]
        _ ≤ ‖ℓ‖ * ‖W z - W (z.1 - (ℓ z.1 - c) • e, z.2)‖ := ℓ.le_opNorm _
        _ ≤ ‖ℓ‖ * (K * (|ℓ z.1 - c| * ‖e‖)) :=
          mul_le_mul_of_nonneg_left (dist_eq_norm (W z) _ ▸ h3) (norm_nonneg _)
        _ = ‖ℓ‖ * (K * ‖e‖) * |ℓ z.1 - c| := by ring
    · have h0 : ∀ v, ℓ v = 0 := fun v => by
        by_contra hv
        exact he ⟨(ℓ v)⁻¹ • v, by simp [hv]⟩
      rw [h0, ← hy, h0]
  have hlev' : ∀ (c : ℝ), c ∉ Ioo (0 : ℝ) 1 → ∀ y t, ℓ (Φ t y).1 = c ↔ ℓ y.1 = c :=
    fun c hc y t => ⟨fun h => by simpa [hinv] using hlev c hc _ h (-t), fun h => hlev c hc y h t⟩
  have hslab : ∀ y t, ℓ (Φ t y).1 ∈ Icc (0 : ℝ) 1 ↔ ℓ y.1 ∈ Icc (0 : ℝ) 1 := fun y t => by
    constructor
    · refine fun h => by_contra fun h' => h' ?_
      rwa [(hlev' _ (fun h'' => h' (Ioo_subset_Icc_self h'')) y t).2 rfl] at h
    · refine fun h => by_contra fun h' => h' ?_
      rwa [(hlev' _ (fun h'' => h' (Ioo_subset_Icc_self h'')) y t).1 rfl] at h
  -- orbits stay in the family
  have hkeep : ∀ y ∈ {y ∈ T | ℓ y.1 ∈ Icc (0 : ℝ) 1 ∧ y.2 ∈ Icc (0 : ℝ) 1}, ∀ c,
      y.2 + c ∈ Icc (0 : ℝ) 1 → Φ c y ∈ T := by
    intro y hy c hyc
    let γ : ℝ → E × ℝ := fun t => Φ (t * c) y
    have hγ : ∀ t, HasDerivAt γ (c • V (γ t)) t := fun t => by
      simpa [γ, Function.comp_def] using
        HasDerivAt.scomp t (hd (t * c) y) ((hasDerivAt_id t).mul_const c)
    have hγc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt
    have hγ2 : ∀ t ∈ Icc (0 : ℝ) 1, (γ t).2 ∈ Icc (0 : ℝ) 1 := fun t ht => by
      simp only [γ, htime]
      constructor <;> nlinarith [hy.2.2.1, hy.2.2.2, hyc.1, hyc.2, ht.1, ht.2]
    have key : Icc (0 : ℝ) 1 ⊆ γ ⁻¹' {y ∈ T | ℓ y.1 ∈ Icc (0 : ℝ) 1 ∧ y.2 ∈ Icc (0 : ℝ) 1} := by
      refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin
        ((hK.isClosed.preimage hγc).inter isClosed_Icc)
        (by simpa [γ, h0] using hy) fun t ht => ?_
      obtain ⟨n, F, hF'⟩ := hF _ ht.1
      have h1 := hF'.eventually_mem_of_hasDerivAt ht.1.1 (X := fun y => c • V y)
        ((hV.const_smul c).of_le (by simp)).contDiffAt
        ((hWT _ ht.1).mono fun z hz hzT n' G hG => by rw [map_smul, hz hzT n' G hG, smul_zero])
        (.of_forall hγ)
      filter_upwards [nhdsWithin_mono _ Ioi_subset_Ici_self h1, Ioo_mem_nhdsGT ht.2.2] with s hs hs'
      exact ⟨hs, (hslab y _).2 hy.2.1, hγ2 s ⟨ht.2.1.trans hs'.1.le, hs'.2.le⟩⟩
    simpa [γ] using (key (right_mem_Icc.2 zero_le_one)).1
  refine ⟨fun u x => (Φ u (x, 0)).1, fun u x => (Φ (-u) (x, u)).1,
    (hΦ.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))).fst,
    (hΦ.comp (contDiff_fst.neg.prodMk (contDiff_snd.prodMk contDiff_fst))).fst,
    fun x => by simp [h0], fun u x => ?_, fun u x => ?_,
    fun u x => ⟨hlev' 0 (by simp) _ _, hlev' 1 (by simp) _ _, hslab _ _⟩,
    fun u hu x hx => ⟨fun h => ?_, fun h => ?_⟩⟩
  · simp only
    rw [← hpair, hinv]
  · simp only
    rw [← hpair', ← hadd, add_neg_cancel, h0]
  · have h1 := hkeep _ ⟨h, (hslab (x, 0) u).2 hx, hu⟩ (-u) (by simp)
    rwa [← hpair, hinv] at h1
  · have h1 := hkeep (x, 0) ⟨h, hx, by simp⟩ u (by simpa using hu)
    rwa [hpair] at h1

end HigherBord
