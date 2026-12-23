/-
Making a regular height straight near the boundary.
-/
import Canon.Bridge.Proofs.Sutured.NotTaut.Splice
import Canon.Lemmas.Manifold.RegularLevelTube.Tube

/-!
# Straightening a regular height

A regular height composed with a twist of the collar that crushes a short piece of it onto the
boundary is straight.  If the piece is short enough it stays regular, and its zero level is the
old one with a short product attached, so the Euler characteristics of the clopen parts stay.

## Main results

* `Sutured.NotTaut.IsCollar.exists_slice_regular`: regularity along the slices near the boundary.
* `Sutured.NotTaut.IsCollar.exists_straighten`: the straightened height.
-/

open Set Filter Function Manifold HandleCalculus
open scoped Manifold ContDiff Topology

noncomputable section

namespace Sutured.NotTaut

attribute [local instance] boundaryCharts isManifold_boundaryCharts

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
  {c : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → M} {G : M → ℝ}

omit [CompactSpace M] [T2Space M] in
/-- The derivative of a height along the slice of a collar through a point. -/
theorem IsCollar.mfderiv_slice (hc : IsCollar c) (hG : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ G)
    (p : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M) (w : EuclideanSpace ℝ (Fin 2)) :
    mfderiv ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ) (G ∘ c) p
        ((0, w) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) =
      mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun y => G (c (p.1, y))) p.2 w := by
  have h := mfderiv_comp_apply p.2 (g := G ∘ c)
    ((hG.comp hc.isLocalDiffeomorph.contMDiff (p.1, p.2)).mdifferentiableAt (by simp))
    ((mdifferentiableAt_const (c := p.1)).prodMk (mdifferentiableAt_id (I := 𝓡 2) (x := p.2))) w
  rw [mfderiv_prod_right] at h
  exact h.symm

/-- Near the boundary a regular height is regular along the slices of a collar at its zeros. -/
theorem IsCollar.exists_slice_regular (hc : IsCollar c) (hG : IsRegularHeight G) :
    ∃ ρ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ z y, halfLineCoord z ≤ ρ → G (c (z, y)) = 0 →
      mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun y' => G (c (z, y'))) y ≠ 0 := by
  have := compactSpace_boundary (M := M)
  let P := EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M
  have hGc : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ (G ∘ c) :=
    hG.contMDiff.comp hc.isLocalDiffeomorph.contMDiff
  let f : Fin 2 → P → ℝ := ![fun p => halfLineCoord p.1, G ∘ c]
  have hf : ∀ l, ContMDiff ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ (f l) := Fin.forall_fin_two.2
    ⟨contMDiff_halfLineCoord.comp contMDiff_fst, hGc⟩
  let O : Set P := {p | G (c p) ≠ 0} ∪ {p | ∀ w : Fin 2 → ℝ,
    ∃ v : TangentSpace ((𝓡∂ 1).prod (𝓡 2)) p,
      ∀ l, mfderiv ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ) (f l) p v = w l}
  have hO : IsOpen O := (isOpen_ne_fun hGc.continuous continuous_const).union
    (Manifold.isOpen_setOf_surjective_mfderiv hf)
  -- the coordinate
  have hcoord : ∀ (p : P) (v : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)),
      mfderiv ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ) (fun q : P => halfLineCoord q.1) p v = v.1 0 := by
    intro p v
    have hfst : HasMFDerivAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 1) (Prod.fst : P → EuclideanHalfSpace 1) p
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 2))) :=
      hasMFDerivAt_fst p
    rw [show (fun q : P => halfLineCoord q.1) = halfLineCoord ∘ Prod.fst from rfl,
      ((Manifold.hasMFDerivAt_halfLineCoord p.1).comp p hfst).mfderiv]
    rfl
  have h0 : ∀ y, ((halfLineMk 0, y) : P) ∈ O := fun y => by
    by_cases hy : G (c (halfLineMk 0, y)) = 0
    · refine Or.inr fun w => ?_
      rw [hc.apply_zero] at hy
      obtain ⟨v, hv⟩ : ∃ v, mfderiv (𝓡 2) 𝓘(ℝ, ℝ)
          (fun z : (𝓡∂ 3).boundary M => G z) y v ≠ (0 : ℝ) := by
        by_contra! hall
        exact hG.mfderiv_boundary_ne_zero hy (ContinuousLinearMap.ext hall)
      let D : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
        mfderiv ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ) (G ∘ c) (halfLineMk 0, y)
      have hD : D (0, v) ≠ 0 := by
        refine ne_of_eq_of_ne ((hc.mfderiv_slice hG.contMDiff (halfLineMk 0, y) v).trans ?_) hv
        rw [show (fun z => G (c (halfLineMk 0, z))) = fun z : (𝓡∂ 3).boundary M => G z from
          funext fun z => congrArg G (hc.apply_zero z)]
        rfl
      refine ⟨((w 0 • halfLineInward, ((w 1 - w 0 * D (halfLineInward, 0)) / D (0, v)) • v) :
        EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)), Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
      · refine (hcoord _ _).trans ?_
        show (w 0 • halfLineInward : EuclideanSpace ℝ (Fin 1)) 0 = w 0
        simp [Manifold.halfLineInward_apply]
      · show D (w 0 • halfLineInward, ((w 1 - w 0 * D (halfLineInward, 0)) / D (0, v)) • v) = w 1
        rw [show ((w 0 • halfLineInward, ((w 1 - w 0 * D (halfLineInward, 0)) / D (0, v)) • v) :
            EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) = w 0 • (halfLineInward, 0) +
              ((w 1 - w 0 * D (halfLineInward, 0)) / D (0, v)) • ((0, v) :
                EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) from
                  Prod.ext (by simp) (by simp; rfl),
          map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, div_mul_cancel₀ _ hD]
        ring
    · exact Or.inl hy
  -- a short collar in it
  obtain ⟨ρ, hρ, hρO⟩ : ∃ ρ, 0 < ρ ∧ ∀ p : P, halfLineCoord p.1 ≤ ρ → p ∈ O := by
    have hK : IsCompact ({p : P | halfLineCoord p.1 ≤ 1} ∩ Oᶜ) :=
      (((isCompact_halfLineCoord_le 1).prod isCompact_univ).of_isClosed_subset
        (isClosed_le (continuous_halfLineCoord.comp continuous_fst) continuous_const)
        fun p hp => ⟨hp, mem_univ _⟩).inter_right hO.isClosed_compl
    rcases eq_empty_or_nonempty ({p : P | halfLineCoord p.1 ≤ 1} ∩ Oᶜ) with he | hne
    · exact ⟨1, one_pos, fun p hp => not_not.1 fun h => he.subset ⟨hp, h⟩⟩
    obtain ⟨q, hq, hmin⟩ :=
      hK.exists_isMinOn hne (continuous_halfLineCoord.comp continuous_fst).continuousOn
    have hpos : 0 < halfLineCoord q.1 := (halfLineCoord_nonneg _).lt_of_ne fun h => hq.2 (by
      rw [show q = (halfLineMk 0, q.2) from Prod.ext (by rw [h, halfLineMk_coord]) rfl]
      exact h0 q.2)
    refine ⟨halfLineCoord q.1 / 2, half_pos hpos, fun p hp => not_not.1 fun h => ?_⟩
    have hp1 : halfLineCoord p.1 ≤ 1 := by linarith [show halfLineCoord q.1 ≤ 1 from hq.1]
    linarith [show halfLineCoord q.1 ≤ halfLineCoord p.1 from hmin ⟨hp1, h⟩]
  refine ⟨min ρ 1, lt_min hρ one_pos, min_le_right _ _, fun z y hz hy h => ?_⟩
  obtain hne | hsurj := hρO (z, y) (hz.trans (min_le_left _ _))
  · exact hne hy
  obtain ⟨v, hv⟩ := hsurj ![0, 1]
  obtain ⟨a, w⟩ := (v : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2))
  have ha : a = 0 := by
    have := (hcoord (z, y) (a, w)).symm.trans (hv 0)
    ext k
    fin_cases k
    exact this
  subst ha
  have h1 := (hc.mfderiv_slice hG.contMDiff (z, y) w).symm.trans (hv 1)
  rw [h] at h1
  exact zero_ne_one (α := ℝ) h1

/-- **Straightening.**  A regular height has a straight regular one with the same boundary values
and with the same Euler characteristics of clopen parts, boundary points included. -/
theorem IsCollar.exists_straighten (hc : IsCollar c) (hG : IsRegularHeight G) :
    ∃ H : M → ℝ, IsRegularHeight H ∧ IsStraight c H (fun y => G y) ∧
      ∀ U ⊆ H ⁻¹' {0}, IsClopen (Subtype.val ⁻¹' U : Set ↥(H ⁻¹' {0})) →
        ∃ U', U' ⊆ G ⁻¹' {0} ∧ IsClopen (Subtype.val ⁻¹' U' : Set ↥(G ⁻¹' {0})) ∧
          (∀ y : (𝓡∂ 3).boundary M, (y : M) ∈ U' ↔ (y : M) ∈ U) ∧
          ∀ χ, Canon.HasEulerChar U' χ → Canon.HasEulerChar U χ := by
  have := compactSpace_boundary (M := M)
  obtain ⟨ρ, hρ, hρ1, hslice⟩ := hc.exists_slice_regular hG
  have hinj := hc.isOpenEmbedding.injective
  set a := ρ / 3
  have ha : 0 < a := by positivity
  have haρ : a < ρ := by show ρ / 3 < ρ; linarith
  let φ : ℝ → ℝ := fun r => r * (1 - cutoff a ρ r)
  have hφ0 : ∀ r, r ≤ a → φ r = 0 := fun r hr => by simp [φ, cutoff_of_le haρ hr]
  have hφρ : ∀ r, ρ ≤ r → φ r = r := fun r hr => by simp [φ, cutoff_of_ge haρ hr]
  have hφnn : ∀ r, 0 ≤ r → 0 ≤ φ r := fun r hr =>
    mul_nonneg hr (sub_nonneg.2 (cutoff_mem r).2)
  have hφle : ∀ r, 0 ≤ r → φ r ≤ r := fun r hr =>
    mul_le_of_le_one_right hr (sub_le_self _ (cutoff_mem r).1)
  have hφc : ContDiff ℝ ∞ φ := contDiff_id.mul (contDiff_const.sub contDiff_cutoff)
  have hφmono : StrictMonoOn φ (Ici a) := fun r hr s _ hrs => by
    have hr0 : 0 ≤ r := ha.le.trans hr
    have hanti : cutoff a ρ s ≤ cutoff a ρ r := antitone_cutoff haρ hrs.le
    have hpos : 0 < 1 - cutoff a ρ s := by
      rcases le_or_gt ρ s with h | h
      · rw [cutoff_of_ge haρ h]; norm_num
      · have hlt : cutoff a ρ s < cutoff a ρ a :=
          (strictAntiOn_of_deriv_neg (convex_Icc a ρ) contDiff_cutoff.continuous.continuousOn
            fun x hx => deriv_cutoff_neg (by rwa [interior_Icc] at hx))
            ⟨le_rfl, haρ.le⟩ ⟨(show a ≤ r from hr).trans hrs.le, h.le⟩ (hr.trans_lt hrs)
        rw [cutoff_of_le haρ le_rfl] at hlt
        linarith
    calc φ r ≤ r * (1 - cutoff a ρ s) := mul_le_mul_of_nonneg_left (by linarith) hr0
      _ < s * (1 - cutoff a ρ s) := mul_lt_mul_of_pos_right hrs hpos
  let Φ : M → M := collarTwist c φ
  have hΦ : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ Φ :=
    contMDiff_collarTwist hc.isLocalDiffeomorph hinj hφc hφnn hφρ
  let H : M → ℝ := G ∘ Φ
  have hH : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ H := hG.contMDiff.comp hΦ
  have hHc : ∀ q, H (c q) = G (c (halfLineMap φ q.1, q.2)) := fun q =>
    congrArg G (collarTwist_apply hinj φ q)
  have hdep : ∀ q, halfLineCoord q.1 ≤ 1 → depth c (c q) = halfLineCoord q.1 := fun q hq =>
    hc.depth_apply hq
  have hout : ∀ x, ρ ≤ depth c x → Φ x = x := fun x hx => by
    by_cases h : x ∈ range c
    · obtain ⟨q, rfl⟩ := h
      refine collarTwist_apply_of_eq hinj (hφρ _ ?_)
      rcases le_or_gt (halfLineCoord q.1) 1 with h1 | h1
      · rwa [hdep q h1] at hx
      · exact hρ1.trans h1.le
    · exact collarTwist_of_notMem_range h _
  have hreg : IsRegularHeight H := by
    refine ⟨hH, fun x hx => ?_⟩
    rcases lt_or_ge ρ (depth c x) with hdeep | hsh
    · have hev : H =ᶠ[𝓝 x] G := by
        filter_upwards [(isOpen_lt continuous_const hc.contMDiff_depth.continuous).mem_nhds hdeep]
          with z hz
        exact congrArg G (hout z (le_of_lt hz))
      obtain ⟨v, hv, hd⟩ := hG.regular x (hev.eq_of_nhds ▸ hx)
      exact ⟨v, hv, by rwa [hev.mfderiv_eq]⟩
    obtain ⟨⟨z, y⟩, rfl, hz⟩ := hc.exists_eq_of_depth_le (hsh.trans hρ1)
    have hzρ : halfLineCoord (halfLineMap φ z) ≤ ρ := by
      rw [halfLineCoord_map (hφnn _ (halfLineCoord_nonneg z))]
      exact (hφle _ (halfLineCoord_nonneg z)).trans (hz.le.trans hsh)
    obtain ⟨w, hw⟩ : ∃ w, mfderiv (𝓡 2) 𝓘(ℝ, ℝ)
        (fun y' => G (c (halfLineMap φ z, y'))) y w ≠ (0 : ℝ) := by
      by_contra! hall
      exact hslice _ y hzρ ((hHc (z, y)).symm.trans hx) (ContinuousLinearMap.ext hall)
    refine hc.exists_regular hH (0, w) (fun _ => rfl) ?_
    rw [hc.mfderiv_slice hH (z, y) w]
    rw [show (fun y' => H (c (z, y'))) = fun y' => G (c (halfLineMap φ z, y')) from
      funext fun y' => hHc (z, y')]
    exact hw
  have hstr : IsStraight c H (fun y => G y) := ⟨a, ha, fun q hq => by
    rw [hHc q, show halfLineMap φ q.1 = halfLineMk 0 from halfLine_ext (by
      rw [halfLineCoord_map (hφnn _ (halfLineCoord_nonneg _)), hφ0 _ hq.le]; simp),
      hc.apply_zero]⟩
  refine ⟨H, hreg, hstr, fun U hU hUc => ?_⟩
  -- the deep part is a copy
  let S : Set M := {x | a ≤ depth c x}
  have hS : IsClosed S := isClosed_le continuous_const hc.contMDiff_depth.continuous
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS.isCompact
  have hmemS : ∀ q, a ≤ halfLineCoord q.1 → c q ∈ S := fun q hq => by
    show a ≤ depth c (c q)
    rcases le_or_gt (halfLineCoord q.1) 1 with h | h
    · rwa [hdep q h]
    · by_contra! hlt
      obtain ⟨q', hq', hd⟩ := hc.exists_eq_of_depth_le (x := c q) (by linarith)
      rw [hinj hq'] at hd
      linarith
  have hcoordS : ∀ q, c q ∈ S → a ≤ halfLineCoord q.1 := fun q hq => by
    rcases le_or_gt (halfLineCoord q.1) 1 with h | h
    · rwa [mem_ofPred_eq, hdep q h] at hq
    · linarith
  have hbij : Bijective fun x : S => Φ x := by
    refine ⟨fun x x' h => ?_, fun z => ?_⟩
    · refine Subtype.ext ?_
      by_cases h1 : (x : M) ∈ range c <;> by_cases h2 : (x' : M) ∈ range c
      · obtain ⟨q, hq⟩ := h1
        obtain ⟨q', hq'⟩ := h2
        simp only [Φ, ← hq, ← hq', collarTwist_apply hinj] at h
        obtain ⟨h3, h4⟩ := Prod.mk.inj (hinj h)
        rw [← hq, ← hq', show q = q' from Prod.ext (halfLine_ext (hφmono.injOn
          (hcoordS q (hq ▸ x.2)) (hcoordS q' (hq' ▸ x'.2)) (by
            rw [← halfLineCoord_map (hφnn _ (halfLineCoord_nonneg q.1)), h3,
              halfLineCoord_map (hφnn _ (halfLineCoord_nonneg q'.1))]))) h4]
      · obtain ⟨q, hq⟩ := h1
        simp only [Φ, ← hq, collarTwist_apply hinj, collarTwist_of_notMem_range h2] at h
        exact absurd ⟨_, h⟩ h2
      · obtain ⟨q', hq'⟩ := h2
        simp only [Φ, ← hq', collarTwist_apply hinj, collarTwist_of_notMem_range h1] at h
        exact absurd ⟨_, h.symm⟩ h1
      · simpa only [Φ, collarTwist_of_notMem_range h1, collarTwist_of_notMem_range h2] using h
    · by_cases hz : z ∈ range c
      · obtain ⟨q, rfl⟩ := hz
        obtain ⟨t, ht, htq⟩ : ∃ t, a ≤ t ∧ φ t = halfLineCoord q.1 := by
          rcases le_or_gt ρ (halfLineCoord q.1) with h | h
          · exact ⟨_, haρ.le.trans h, hφρ _ h⟩
          · obtain ⟨t, ht, htq⟩ := intermediate_value_Icc haρ.le hφc.continuous.continuousOn
              (show halfLineCoord q.1 ∈ Icc (φ a) (φ ρ) by
                rw [hφ0 a le_rfl, hφρ ρ le_rfl]; exact ⟨halfLineCoord_nonneg _, h.le⟩)
            exact ⟨t, ht.1, htq⟩
        have ht0 : 0 ≤ t := ha.le.trans ht
        refine ⟨⟨c (halfLineMk t, q.2), hmemS _ (by rwa [halfLineCoord_mk_of_nonneg ht0])⟩, ?_⟩
        show collarTwist c φ (c (halfLineMk t, q.2)) = c q
        rw [collarTwist_apply hinj]
        refine congrArg c (Prod.ext (halfLine_ext ?_) rfl)
        rw [halfLineCoord_map (by rw [halfLineCoord_mk_of_nonneg ht0]; exact hφnn _ ht0),
          halfLineCoord_mk_of_nonneg ht0, htq]
      · refine ⟨⟨z, show a ≤ depth c z from ?_⟩, collarTwist_of_notMem_range hz φ⟩
        by_contra! hlt
        obtain ⟨q, hq, -⟩ := hc.exists_eq_of_depth_le (x := z) (by linarith)
        exact hz ⟨q, hq⟩
  let E : S ≃ₜ M := (hΦ.continuous.comp continuous_subtype_val).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ hbij)
  have hE : ∀ z, Φ (E.symm z) = z := fun z => E.apply_symm_apply z
  let U' : Set M := {z | G z = 0 ∧ (E.symm z : M) ∈ U}
  have hU'c : IsClopen (Subtype.val ⁻¹' U' : Set ↥(G ⁻¹' {0})) := by
    have hf : Continuous fun z : ↥(G ⁻¹' {0}) => (⟨E.symm z,
        show G (Φ (E.symm z)) ∈ ({0} : Set ℝ) by rw [hE]; exact z.2⟩ : ↥(H ⁻¹' {0})) :=
      ((continuous_subtype_val.comp E.symm.continuous).comp continuous_subtype_val).subtype_mk _
    convert hUc.preimage hf using 1
    exact Set.ext fun z => and_iff_right z.2
  have hseg : ∀ q, c q ∈ H ⁻¹' {0} → ∀ t ∈ Icc (halfLineCoord q.1) a,
      c (halfLineMk t, q.2) ∈ H ⁻¹' {0} := fun q hq t ht => by
    have h1 : ∀ z : EuclideanHalfSpace 1, halfLineCoord z ≤ a → halfLineMap φ z = halfLineMk 0 :=
      fun z hz => halfLine_ext (by
        rw [halfLineCoord_map (hφnn _ (halfLineCoord_nonneg _)), hφ0 _ hz]; simp)
    rw [mem_preimage, hHc, h1 _ (ht.1.trans ht.2)] at hq
    rw [mem_preimage, hHc, h1 _ (by
      rw [halfLineCoord_mk_of_nonneg ((halfLineCoord_nonneg _).trans ht.1)]; exact ht.2)]
    exact hq
  refine ⟨U', fun z hz => hz.1, hU'c, fun y => ?_, fun χ hχ => ?_⟩
  · have hy : (E.symm (y : M) : M) = c (halfLineMk a, y) := by
      have hmem : c (halfLineMk a, y) ∈ S :=
        hmemS _ (by rw [halfLineCoord_mk_of_nonneg ha.le])
      refine congrArg Subtype.val (E.symm_apply_eq.2 (?_ : (y : M) = E ⟨_, hmem⟩))
      show (y : M) = collarTwist c φ (c (halfLineMk a, y))
      rw [collarTwist_apply hinj, show halfLineMap φ (halfLineMk a) = halfLineMk 0 from
        halfLine_ext (by
          rw [halfLineCoord_map (by rw [halfLineCoord_mk_of_nonneg ha.le]; exact hφnn _ ha.le),
            halfLineCoord_mk_of_nonneg ha.le, hφ0 a le_rfl]; simp), hc.apply_zero]
    show (G y = 0 ∧ (E.symm (y : M) : M) ∈ U) ↔ (y : M) ∈ U
    rw [hy]
    have hHy : H y = G y := hstr.apply_boundary hc y
    -- the short line of zeros from the boundary
    have hline : G y = 0 → ((c (halfLineMk a, y) ∈ U) ↔ (y : M) ∈ U) := fun hG0 => by
      have hz : ∀ t : Icc (0 : ℝ) a, c (halfLineMk t, y) ∈ H ⁻¹' {0} := fun t =>
        hseg (halfLineMk 0, y) (by rw [mem_preimage, hc.apply_zero]; exact hHy.trans hG0) t
          ⟨by simpa using t.2.1, t.2.2⟩
      have hpre : IsPreconnected (range fun t : Icc (0 : ℝ) a =>
          (⟨c (halfLineMk t, y), hz t⟩ : ↥(H ⁻¹' {0}))) := by
        have := isPreconnected_iff_preconnectedSpace.1 (isPreconnected_Icc (a := (0 : ℝ)) (b := a))
        exact isPreconnected_range ((hc.isOpenEmbedding.continuous.comp
          ((continuous_halfLineMk.comp continuous_subtype_val).prodMk
            continuous_const)).subtype_mk _)
      rw [← hc.apply_zero y]
      exact ⟨fun h => hpre.subset_isClopen hUc
        ⟨_, mem_range_self (⟨a, ha.le, le_rfl⟩ : Icc (0 : ℝ) a), h⟩
          (mem_range_self (⟨0, le_rfl, ha.le⟩ : Icc (0 : ℝ) a)),
        fun h => hpre.subset_isClopen hUc
        ⟨_, mem_range_self (⟨0, le_rfl, ha.le⟩ : Icc (0 : ℝ) a), h⟩
          (mem_range_self (⟨a, ha.le, le_rfl⟩ : Icc (0 : ℝ) a))⟩
    exact ⟨fun h => (hline h.1).1 h.2, fun h =>
      have h0 : G y = 0 := hHy.symm.trans (hU h)
      ⟨h0, (hline h0).2 h⟩⟩
  · rw [hasEulerChar_iff_of_deformsTo
      (deformsTo_inter (hc.deformsTo_deep ha.le (haρ.le.trans hρ1) hseg) hU hUc)]
    refine hχ.of_homeomorph ?_
    exact
      { toFun := fun z => ⟨(E.symm z : M), z.2.2, hU z.2.2, (E.symm z).2⟩
        invFun := fun x => ⟨Φ x, hU x.2.1, by
          rw [show E.symm (Φ x) = ⟨x.1, x.2.2.2⟩ from E.symm_apply_apply ⟨x.1, x.2.2.2⟩]
          exact x.2.1⟩
        left_inv := fun z => Subtype.ext (hE z)
        right_inv := fun x => Subtype.ext
          (congrArg Subtype.val (E.symm_apply_apply ⟨x.1, x.2.2.2⟩) :)
        continuous_toFun := ((continuous_subtype_val.comp E.symm.continuous).comp
          continuous_subtype_val).subtype_mk _
        continuous_invFun := (hΦ.continuous.comp continuous_subtype_val).subtype_mk _ }

end Sutured.NotTaut
