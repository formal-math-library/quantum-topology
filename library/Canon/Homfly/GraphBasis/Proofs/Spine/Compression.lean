/-
A manifold is compressed into any neighbourhood of its spine.
-/
import Canon.Homfly.GraphBasis.Proofs.Spine.SmoothProduct
import Canon.Lemmas.Analysis.FamilyInverse
import Canon.Lemmas.Analysis.SmoothReparam
import Canon.Lemmas.Manifold.OpensExtend
import Canon.Lemmas.Manifold.Orientation.CollarSupport
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Compression into a neighbourhood of a spine

In the coordinates `(0, 1) × (B ∖ P)` of the interior off the spine the heights are pushed towards
the spine over a compact part of `B ∖ P`.  The resulting diffeomorphism is the identity near the
boundary and near the spine, and carries into a given neighbourhood of the spine every set which
near the boundary lies in the spine.

## Main results

* `SkeinStructure.GraphBasis.exists_push`: pushes of the height.
* `SkeinStructure.GraphBasis.exists_compression_of_diffeomorph`: compression.
-/

open Set Function Manifold Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace SkeinStructure.GraphBasis

/-- **Pushes of the height.**  There is a smooth family of increasing bijections of the line,
equal to the identity at parameter zero and outside a given interval, which at parameter one
carries the heights above a given level beyond a second one and never lowers a height. -/
theorem exists_push {η a b b' : ℝ} (hηa : η < a) (hbb : b < b') :
    ∃ G H : ℝ × ℝ → ℝ, ContDiff ℝ ∞ G ∧ ContDiff ℝ ∞ H ∧
      (∀ r u, H (r, G (r, u)) = u) ∧ (∀ r u, G (r, H (r, u)) = u) ∧
      (∀ r u, u ≤ η → G (r, u) = u) ∧ (∀ r u, b' ≤ u → G (r, u) = u) ∧
      (∀ u, G (0, u) = u) ∧ (∀ r u, u ≤ G (r, u)) ∧ ∀ u, a ≤ u → b < G (1, u) := by
  set g : ℝ → ℝ := fun t => SmoothReparam.step η a t * (1 - SmoothReparam.step b b' t) with hgdef
  have hg : ContDiff ℝ ∞ g :=
    (SmoothReparam.contDiff_step η a).mul (contDiff_const.sub (SmoothReparam.contDiff_step b b'))
  have hg0 : ∀ t, 0 ≤ g t := fun t => mul_nonneg (SmoothReparam.step_nonneg _ _ _)
    (sub_nonneg.2 (SmoothReparam.step_le_one _ _ _))
  have hgl : ∀ t, t ≤ η → g t = 0 := fun t ht => by
    rw [hgdef]; simp [SmoothReparam.step_of_le hηa ht]
  have hgr : ∀ t, b' ≤ t → g t = 0 := fun t ht => by
    rw [hgdef]; simp [SmoothReparam.step_of_ge hbb ht]
  have hg1 : ∀ t, a ≤ t → t ≤ b → g t = 1 := fun t ht ht' => by
    rw [hgdef]; simp [SmoothReparam.step_of_ge hηa ht, SmoothReparam.step_of_le hbb ht']
  have hgsupp : HasCompactSupport g := HasCompactSupport.intro (K := Icc η b') isCompact_Icc
    fun t ht => by
      rcases not_and_or.1 ht with h | h
      · exact hgl t (le_of_not_ge h)
      · exact hgr t (le_of_not_ge h)
  obtain ⟨C, hC⟩ := (hg.continuous_deriv (by simp)).bounded_above_of_compact_support hgsupp.deriv
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  -- one step, small enough to be increasing
  set δ := 1 / (C + 1)
  have hδ : 0 < δ := by positivity
  set f : ℝ → ℝ := fun t => t + δ * g t with hfdef
  have hf : ContDiff ℝ ∞ f := contDiff_id.add (contDiff_const.mul hg)
  have hfd : ∀ t, 0 < deriv f t := fun t => by
    have hd : HasDerivAt f (1 + δ * deriv g t) t :=
      (hasDerivAt_id t).add (((hg.differentiable (by simp)) t).hasDerivAt.const_mul δ)
    rw [hd.deriv]
    have h1 : δ * -deriv g t ≤ δ * C :=
      mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (hC t)) hδ.le
    have h2 : δ * (C + 1) = 1 := one_div_mul_cancel (by positivity)
    nlinarith
  -- enough steps
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / δ)
  set σ := f^[n]
  have hfid : ∀ t, t ≤ η ∨ b' ≤ t → f t = t := fun t ht => by
    rcases ht with h | h
    · simp [hfdef, hgl t h]
    · simp [hfdef, hgr t h]
  have hfle : ∀ t, t ≤ f t := fun t => le_add_of_nonneg_right (mul_nonneg hδ.le (hg0 t))
  have hσ : ContDiff ℝ ∞ σ ∧ (∀ t, 0 < deriv σ t) ∧ (∀ t, t ≤ η ∨ b' ≤ t → σ t = t) ∧
      (∀ t, t ≤ σ t) ∧ ∀ t, a ≤ t → b < σ t ∨ t + n * δ ≤ σ t := by
    clear hn
    induction n with
    | zero => exact ⟨contDiff_id, fun t => by simp [σ], fun t _ => rfl, fun t => le_rfl,
        fun t _ => Or.inr (by simp [σ])⟩
    | succ n ih =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih
      simp only [σ, iterate_succ']
      refine ⟨hf.comp h1, fun t => ?_, fun t ht => by simp [h3 t ht, hfid t ht],
        fun t => (h4 t).trans (hfle _), fun t ht => ?_⟩
      · rw [deriv_comp t ((hf.differentiable (by simp)) _) ((h1.differentiable (by simp)) t)]
        exact mul_pos (hfd _) (h2 t)
      · rcases h5 t ht with h | h
        · exact Or.inl (h.trans_le (hfle _))
        · rcases lt_or_ge b (f^[n] t) with hb | hb
          · exact Or.inl (hb.trans_le (hfle _))
          · refine Or.inr ?_
            have hgt : g (f^[n] t) = 1 := hg1 _ (ht.trans (h4 t)) hb
            show t + ((n + 1 : ℕ) : ℝ) * δ ≤ f^[n] t + δ * g (f^[n] t)
            rw [hgt]
            push_cast
            linarith
  obtain ⟨hσs, hσd, hσid, hσle, hσup⟩ := hσ
  have hσup' : ∀ t, a ≤ t → b < σ t := fun t ht => (hσup t ht).elim id fun h => by
    rw [div_lt_iff₀ hδ] at hn
    linarith
  -- the family
  set ρ : ℝ → ℝ := Real.smoothTransition
  set G : ℝ × ℝ → ℝ := fun q => q.2 + ρ q.1 * (σ q.2 - q.2)
  have hG : ContDiff ℝ ∞ G := contDiff_snd.add
    ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      ((hσs.comp contDiff_snd).sub contDiff_snd))
  have hGd : ∀ r u, 0 < deriv (fun u => G (r, u)) u := fun r u => by
    have hd : HasDerivAt (fun u => G (r, u)) (1 + ρ r * (deriv σ u - 1)) u :=
      (hasDerivAt_id u).add (((hσs.differentiable (by simp) u).hasDerivAt.sub
        (hasDerivAt_id u)).const_mul (ρ r))
    rw [hd.deriv]
    have h0 : (0 : ℝ) ≤ ρ r := Real.smoothTransition.nonneg r
    have h1 : ρ r ≤ 1 := Real.smoothTransition.le_one r
    nlinarith [mul_nonneg h0 (hσd u).le, hσd u]
  have hid : ∀ r u, u ≤ η ∨ b' ≤ u → G (r, u) = u := fun r u hu => by simp [G, hσid u hu]
  have hbij : ∀ r, Bijective fun u => G (r, u) := fun r =>
    ⟨(strictMono_of_deriv_pos (hGd r)).injective, fun y => by
      obtain ⟨u, -, hu⟩ := intermediate_value_Icc (a := min y η) (b := max y b')
        ((min_le_left _ _).trans (le_max_left _ _))
        (hG.continuous.comp (Continuous.prodMk_right r)).continuousOn
        (show y ∈ Icc _ _ from ⟨by
          rw [comp_apply, hid r _ (Or.inl (min_le_right _ _))]; exact min_le_left _ _, by
          rw [comp_apply, hid r _ (Or.inr (le_max_right _ _))]; exact le_max_left _ _⟩)
      exact ⟨u, hu⟩⟩
  obtain ⟨H, hH, hHG, hGH⟩ := hG.exists_family_inverse hbij fun r u => by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h1 : fderiv ℝ (fun u => G (r, u)) u v = v * deriv (fun u => G (r, u)) u := by
      rw [← fderiv_apply_one_eq_deriv]
      conv_lhs => rw [← mul_one v, ← smul_eq_mul, map_smul, smul_eq_mul]
    rw [h1] at hv
    exact (mul_eq_zero.1 hv).resolve_right (hGd r u).ne'
  refine ⟨G, H, hG, hH, hHG, hGH, fun r u hu => hid r u (Or.inl hu),
    fun r u hu => hid r u (Or.inr hu), fun u => by simp [G, ρ],
    fun r u => le_add_of_nonneg_right (mul_nonneg (Real.smoothTransition.nonneg r)
      (sub_nonneg.2 (hσle u))), fun u hu => ?_⟩
  simpa [G, ρ] using hσup' u hu

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
  [IsManifold (𝓡∂ 3) ∞ X] [T2Space X] [CompactSpace X]
  {B : Type} [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) B]
  [IsManifold (𝓡 2) ∞ B] [CompactSpace B] [T2Space B]
  {c : EuclideanHalfSpace 1 × B → X} {G : Set X} {P : Set B}

/-- A map into an open submanifold is smooth if it is continuous and its composite with the
inclusion is smooth. -/
theorem contMDiff_of_subtype_val_comp {E H E' H' M N : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace M]
    [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N] {V : Opens N}
    {f : M → V} (hf : Continuous f) (h : ContMDiff I J ∞ fun x => (f x).1) :
    ContMDiff I J ∞ f := by
  intro x
  have hd := isLocalDiffeomorph_subtype_val (I := J) (n := ∞) V (f x)
  refine (hd.localInverse_contMDiffAt.comp x (h x)).congr_of_eventuallyEq ?_
  filter_upwards [hf.continuousAt.preimage_mem_nhds
    (hd.localInverse.open_target.mem_nhds hd.localInverse_mem_target)] with z hz
  exact (hd.localInverse_left_inv hz).symm

/-- **Compression into a neighbourhood of the spine.**  In the situation of
`exists_diffeomorph_product`, every closed set that near the boundary lies in `G` is carried into
every neighbourhood of `G` by an orientation preserving diffeomorphism which moves only a compact
part of the interior off `G`. -/
theorem exists_compression_of_diffeomorph (o : Manifold.Orientation (𝓡∂ 3) X)
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ c) (hinj : Injective c)
    (hbd : (𝓡∂ 3).boundary X = c '' {q | halfLineCoord q.1 = 0}) (hGc : IsClosed G)
    (hP : IsClosed P) {s : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hGband : ∀ q, halfLineCoord q.1 ≤ s → (c q ∈ G ↔ q.2 ∈ P))
    (Φ : openCompl hGc ≃ₘ⟮𝓡∂ 3, 𝓘(ℝ).prod (𝓡 2)⟯ openProduct hP)
    (hΦ : ∀ (y : openProduct hP) (x : openCompl hGc), y.1.1 ≤ s →
      x.1 = c (halfLineMk y.1.1, y.1.2) → Φ x = y)
    {U : Set X} (hU : IsOpen U) (hGU : G ⊆ U) {L : Set X} {ε : ℝ} (hε : 0 < ε)
    (hL : ∀ q, halfLineCoord q.1 < ε → c q ∈ L → q.2 ∈ P) :
    ∃ (ψ : X ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ X) (K : Set X), IsCompact K ∧
      K ⊆ (𝓡∂ 3).interior X \ G ∧ (∀ x ∉ K, ψ x = x) ∧ o.Preserves o ψ ∧ ψ '' L ⊆ U := by
  classical
  -- the height and the foot of a point off the boundary and off the spine
  have hfoot : ∀ q, halfLineCoord q.1 ≤ s → ∀ hx : c q ∈ openCompl hGc,
      (Φ ⟨c q, hx⟩).1 = (halfLineCoord q.1, q.2) := by
    intro q hq hx
    have hp : q.2 ∉ P := fun hp => hx.2 ((hGband q hq).2 hp)
    have h0 : 0 < halfLineCoord q.1 := (halfLineCoord_nonneg q.1).lt_of_ne fun h => by
      have hx1 : c q ∈ (𝓡∂ 3).interior X := hx.1
      rw [← ModelWithCorners.compl_boundary, hbd] at hx1
      exact hx1 ⟨q, h.symm, rfl⟩
    exact congrArg Subtype.val (hΦ ⟨(halfLineCoord q.1, q.2), ⟨h0, hq.trans_lt hs1⟩, hp⟩
      ⟨c q, hx⟩ hq (congrArg c (Prod.ext (halfLineMk_coord q.1).symm rfl)))
  set a := min s ε / 2
  have ha : 0 < a ∧ a < s ∧ a < ε := by
    have := lt_min hs hε
    refine ⟨by positivity, ?_, ?_⟩ <;>
      simp only [a] <;> linarith [min_le_left s ε, min_le_right s ε]
  obtain ⟨ha0, has, haε⟩ := ha
  -- the part outside the neighbourhood and the band
  set C := (U ∪ c '' {q | halfLineCoord q.1 < a})ᶜ with hCdef
  have hband_open : IsOpen (c '' {q | halfLineCoord q.1 < a}) := hc.isOpenMap _
    (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const)
  have hCc : IsCompact C := (hU.union hband_open).isClosed_compl.isCompact
  have hCO : C ⊆ openCompl hGc := fun x hx => ⟨by
    rw [← ModelWithCorners.compl_boundary, hbd]
    rintro ⟨q, hq, rfl⟩
    exact hx (Or.inr ⟨q, lt_of_eq_of_lt hq ha0, rfl⟩), fun h => hx (Or.inl (hGU h))⟩
  have hC' : IsCompact ((fun x : openCompl hGc => (Φ x).1) '' (Subtype.val ⁻¹' C)) :=
    (IsInducing.subtypeVal.isCompact_preimage' hCc (by simpa using hCO)).image
      (continuous_subtype_val.comp Φ.continuous)
  set Ct := (fun x : openCompl hGc => (Φ x).1) '' (Subtype.val ⁻¹' C)
  have hCt : Ct ⊆ Ioo 0 1 ×ˢ Pᶜ := by
    rintro _ ⟨x, -, rfl⟩
    exact (Φ x).2
  obtain ⟨b, hab, hb1, hCb⟩ : ∃ b, a ≤ b ∧ b < 1 ∧ ∀ z ∈ Ct, z.1 ≤ b := by
    obtain ⟨b, hb1, hb⟩ : ∃ b < 1, ∀ z ∈ Ct, z.1 ≤ b := by
      rcases Ct.eq_empty_or_nonempty with h | h
      · exact ⟨0, one_pos, by simp [h]⟩
      · obtain ⟨z, hz, hmax⟩ := hC'.exists_isMaxOn h continuous_fst.continuousOn
        exact ⟨z.1, (hCt hz).1.2, fun w hw => hmax hw⟩
    exact ⟨max a b, le_max_left _ _, max_lt (has.trans hs1) hb1,
      fun z hz => (hb z hz).trans (le_max_right _ _)⟩
  set Kp := Prod.snd '' Ct
  have hKp : IsCompact Kp := hC'.image continuous_snd
  have hKpP : Disjoint Kp P := disjoint_left.2 fun p ⟨z, hz, hzp⟩ hp => (hCt hz).2 (hzp ▸ hp)
  -- the weight on the surface
  obtain ⟨V, hV, hPV, hKV⟩ : ∃ V : Set B, IsOpen V ∧ P ⊆ V ∧ Disjoint Kp (closure V) := by
    obtain ⟨V, V', hV, hV', hPV, hKV', hd⟩ :=
      normal_separation hP hKp.isClosed hKpP.symm
    exact ⟨V, hV, hPV, disjoint_left.2 fun p hp hp' =>
      disjoint_left.1 (hd.closure_left hV') hp' (hKV' hp)⟩
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 2) (n := ⊤)
    isClosed_closure hKp.isClosed hKV.symm
  set b' := (b + 1) / 2
  set η := a / 2
  obtain ⟨Gf, Hf, hGf, hHf, hHG, hGH, hlo, hhi, hzero, hle, hup⟩ :=
    exists_push (η := η) (a := a) (b := b) (b' := b') (by simp only [η]; linarith)
      (by simp only [b']; linarith)
  have hη : 0 < η := by positivity
  have hb' : b' < 1 := by simp only [b']; linarith
  -- a family moves each height inside the unit interval
  have hmaps : ∀ F : ℝ × ℝ → ℝ, ∀ Fi : ℝ × ℝ → ℝ, (∀ r u, Fi (r, F (r, u)) = u) →
      (∀ r u, u ≤ η → Fi (r, u) = u) → (∀ r u, b' ≤ u → Fi (r, u) = u) →
      ∀ r u, u ∈ Ioo (0 : ℝ) 1 → F (r, u) ∈ Ioo (0 : ℝ) 1 := by
    intro F Fi hi hl hh r u hu
    constructor <;> by_contra h
    · have := hi r u
      rw [hl r _ ((not_lt.1 h).trans hη.le)] at this
      linarith [not_lt.1 h, hu.1]
    · have := hi r u
      rw [hh r _ (hb'.le.trans (not_lt.1 h))] at this
      linarith [not_lt.1 h, hu.2]
  have hHlo : ∀ r u, u ≤ η → Hf (r, u) = u := fun r u hu => by
    conv_lhs => rw [← hlo r u hu, hHG]
  have hHhi : ∀ r u, b' ≤ u → Hf (r, u) = u := fun r u hu => by
    conv_lhs => rw [← hhi r u hu, hHG]
  let push : (F : ℝ × ℝ → ℝ) → (∀ r u, u ∈ Ioo (0 : ℝ) 1 → F (r, u) ∈ Ioo (0 : ℝ) 1) →
      openProduct hP → openProduct hP := fun F hF y =>
    ⟨(F (χ y.1.2, y.1.1), y.1.2), hF _ _ y.2.1, y.2.2⟩
  have hpush : ∀ F hF, ContDiff ℝ ∞ F →
      ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓘(ℝ).prod (𝓡 2)) ∞ (push F hF) := by
    intro F hF hFs
    have h2 : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓘(ℝ).prod (𝓡 2)) ∞
        fun y : openProduct hP => (F (χ y.1.2, y.1.1), y.1.2) := by
      refine ContMDiff.prodMk ?_ (contMDiff_snd.comp contMDiff_subtype_val)
      exact hFs.contMDiff.comp ((((χ.contMDiff.comp contMDiff_snd).comp
        contMDiff_subtype_val).prodMk_space (contMDiff_fst.comp contMDiff_subtype_val)))
    exact contMDiff_of_subtype_val_comp (h2.continuous.subtype_mk _) h2
  have hGm := hmaps Gf Hf hHG hHlo hHhi
  have hHm := hmaps Hf Gf hGH hlo hhi
  let σ : openProduct hP ≃ₘ⟮𝓘(ℝ).prod (𝓡 2), 𝓘(ℝ).prod (𝓡 2)⟯ openProduct hP :=
    { toFun := push Gf hGm
      invFun := push Hf hHm
      left_inv := fun y => Subtype.ext (Prod.ext (hHG _ _) rfl)
      right_inv := fun y => Subtype.ext (Prod.ext (hGH _ _) rfl)
      contMDiff_toFun := hpush Gf hGm hGf
      contMDiff_invFun := hpush Hf hHm hHf }
  let ξ := (Φ.trans σ).trans Φ.symm
  -- it moves only a compact part
  set Kt : Set (ℝ × B) := Icc η b' ×ˢ Vᶜ
  have hKt : IsCompact Kt := isCompact_Icc.prod hV.isClosed_compl.isCompact
  have hKt' : Kt ⊆ Ioo 0 1 ×ˢ Pᶜ :=
    fun z hz => ⟨⟨hη.trans_le hz.1.1, hz.1.2.trans_lt hb'⟩, fun h => hz.2 (hPV h)⟩
  set K₀ : Set (openCompl hGc) := Φ.symm '' (Subtype.val ⁻¹' Kt)
  have hK₀ : IsCompact K₀ :=
    (IsInducing.subtypeVal.isCompact_preimage' hKt (by
      rw [Subtype.range_coe]; exact hKt')).image Φ.symm.continuous
  have hfix : ∀ x, x ∉ K₀ → ξ x = x := by
    intro x hx
    have hz : (Φ x).1 ∉ Kt := fun h => hx ⟨Φ x, h, Φ.symm_apply_apply x⟩
    have he : σ (Φ x) = Φ x := by
      refine Subtype.ext (Prod.ext ?_ rfl)
      show Gf (χ (Φ x).1.2, (Φ x).1.1) = (Φ x).1.1
      rcases not_and_or.1 hz with h | h
      · rcases not_and_or.1 h with h | h
        · exact hlo _ _ (le_of_not_ge h)
        · exact hhi _ _ (le_of_not_ge h)
      · rw [show χ (Φ x).1.2 = 0 from hχ0 (subset_closure (not_not.1 h)), hzero]
    show Φ.symm (σ (Φ x)) = x
    rw [he, Φ.symm_apply_apply]
  obtain ⟨ψ, hψ, hψid⟩ := exists_diffeomorph_extend_opens ξ hK₀ hfix
  have hKc : IsCompact (Subtype.val '' K₀ : Set X) := hK₀.image continuous_subtype_val
  have hKO : (Subtype.val '' K₀ : Set X) ⊆ openCompl hGc := by
    rintro _ ⟨x, -, rfl⟩; exact x.2
  refine ⟨ψ, _, hKc, hKO, hψid, ?_, ?_⟩
  · -- orientation: each point is joined to one near which nothing moves
    have hfixat : ∀ x ∉ (Subtype.val '' K₀ : Set X), o.PreservesAt o ψ x := fun x hx =>
      (o.preservesAt_id x).congr_of_eventuallyEq (Filter.eventually_of_mem
        (hKc.isClosed.isOpen_compl.mem_nhds hx) fun y hy => (hψid y hy).symm)
    have hopen : IsOpen {x | o.PreservesAt o ψ x} := isOpen_iff_eventually.2 fun x hx =>
      hx.eventually ((ψ.contMDiff x).of_le (by simp))
    have hclosed : IsClosed {x | o.PreservesAt o ψ x} := isClosed_of_closure_subset fun x hx =>
      Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt (n := ∞) (by simp)
        (ψ.isLocalDiffeomorph x) hx
    intro x
    by_cases hx : x ∈ openCompl hGc
    swap
    · exact hfixat x fun h => hx (hKO h)
    set u := (Φ ⟨x, hx⟩).1.1
    set p := (Φ ⟨x, hx⟩).1.2
    have hu : u ∈ Ioo (0 : ℝ) 1 := (Φ ⟨x, hx⟩).2.1
    have hp : p ∉ P := (Φ ⟨x, hx⟩).2.2
    set u₀ := min u (η / 2)
    have hseg : ∀ t ∈ Icc u₀ u, (t, p) ∈ openProduct hP := fun t ht =>
      ⟨⟨(lt_min hu.1 (half_pos hη)).trans_le ht.1, ht.2.trans_lt hu.2⟩, hp⟩
    let γ : Icc u₀ u → X := fun t => (Φ.symm ⟨(t.1, p), hseg t t.2⟩).1
    have hγ : Continuous γ := continuous_subtype_val.comp (Φ.symm.continuous.comp
      ((continuous_subtype_val.prodMk continuous_const).subtype_mk _))
    have : PreconnectedSpace (Icc u₀ u) := Subtype.preconnectedSpace isPreconnected_Icc
    have hend : γ ⟨u, min_le_left _ _, le_rfl⟩ = x := by
      show (Φ.symm (Φ ⟨x, hx⟩)).1 = x
      rw [Φ.symm_apply_apply]
    have hstart : γ ⟨u₀, le_rfl, min_le_left _ _⟩ ∉ (Subtype.val '' K₀ : Set X) := by
      rintro ⟨z, ⟨y, hy, rfl⟩, e⟩
      have hyz : y = ⟨(u₀, p), hseg u₀ ⟨le_rfl, min_le_left _ _⟩⟩ :=
        Φ.symm.injective (Subtype.ext e)
      subst hyz
      have h1 : η ≤ u₀ := hy.1.1
      linarith [min_le_right u (η / 2)]
    exact IsClopen.connectedComponent_subset ⟨hclosed, hopen⟩ (hfixat _ hstart)
      ((isPreconnected_range hγ).subset_connectedComponent ⟨_, rfl⟩ ⟨_, hend⟩)
  · rintro _ ⟨x, hx, rfl⟩
    by_contra hUx
    by_cases hxO : x ∈ openCompl hGc
    · set y := Φ ⟨x, hxO⟩ with hy
      have hpx : (Φ (ξ ⟨x, hxO⟩)).1 = (Gf (χ y.1.2, y.1.1), y.1.2) := by
        show (Φ (Φ.symm (σ (Φ ⟨x, hxO⟩)))).1 = _
        rw [Φ.apply_symm_apply]
        rfl
      -- a moved point is not in the band
      have hhigh : a ≤ y.1.1 := by
        by_contra hlt
        have hxq : x = c (halfLineMk y.1.1, y.1.2) := by
          have hy0 : 0 < y.1.1 := y.2.1.1
          have hq : c (halfLineMk y.1.1, y.1.2) ∈ openCompl hGc := by
            refine ⟨collar_mem_interior hbd hinj ?_, fun h => y.2.2 ((hGband _ ?_).1 h)⟩
            · rw [halfLineCoord_mk_of_nonneg hy0.le]; exact hy0.ne'
            · rw [halfLineCoord_mk_of_nonneg hy0.le]; linarith [not_le.1 hlt]
          exact (congrArg Subtype.val (Φ.injective (a₂ := ⟨x, hxO⟩)
            (hΦ y ⟨_, hq⟩ (by linarith [not_le.1 hlt]) rfl))).symm
        exact y.2.2 (hL _ (by
          rw [halfLineCoord_mk_of_nonneg y.2.1.1.le]; linarith [not_le.1 hlt]) (hxq ▸ hx))
      have hmem : ψ x ∈ C := by
        rw [show ψ x = (ξ ⟨x, hxO⟩).1 from hψ ⟨x, hxO⟩]
        rintro (h | ⟨q, hq, e⟩)
        · exact hUx (by rw [show ψ x = (ξ ⟨x, hxO⟩).1 from hψ ⟨x, hxO⟩]; exact h)
        · have h1 := hfoot q (le_trans (le_of_lt hq) has.le) (e ▸ (ξ ⟨x, hxO⟩).2)
          rw [show (⟨c q, _⟩ : openCompl hGc) = ξ ⟨x, hxO⟩ from Subtype.ext e, hpx] at h1
          have h2 : Gf (χ y.1.2, y.1.1) = halfLineCoord q.1 := congrArg Prod.fst h1
          have := hle (χ y.1.2) y.1.1
          linarith [show halfLineCoord q.1 < a from hq]
      have hCtm : (Gf (χ y.1.2, y.1.1), y.1.2) ∈ Ct := ⟨ξ ⟨x, hxO⟩, by
        show (ξ ⟨x, hxO⟩).1 ∈ C
        rw [← show ψ x = (ξ ⟨x, hxO⟩).1 from hψ ⟨x, hxO⟩]; exact hmem, hpx⟩
      have h1 := hCb _ hCtm
      rw [show χ y.1.2 = 1 from hχ1 ⟨_, hCtm, rfl⟩] at h1
      exact (hup _ hhigh).not_ge h1
    · have hψx : ψ x = x := hψid x fun h => hxO (hKO h)
      rw [hψx] at hUx
      by_cases hbx : x ∈ (𝓡∂ 3).interior X
      · exact hUx (hGU (not_not.1 fun h => hxO ⟨hbx, h⟩))
      · rw [← ModelWithCorners.compl_boundary, mem_compl_iff, not_not, hbd] at hbx
        obtain ⟨q, hq, rfl⟩ := hbx
        exact hUx (hGU ((hGband q (hq.trans_le hs.le)).2
          (hL q (hq.trans_lt hε) hx)))

end SkeinStructure.GraphBasis

end
