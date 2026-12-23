/-
Lemmas only: surfaces with tails have complex tangent planes.
-/
import Canon.Lemmas.BareCurves.NearMaps
import Canon.Lemmas.BareCurves.Node.ShearedPlanes
import Canon.Lemmas.FurtherProofs.SkeinCount.SignComp

/-!
# Tangent planes of surfaces with tails

Near a holomorphic curve with sheets the surfaces with tails are the surfaces whose tangent planes
are complex for the sheared structures.

## Main results

* `BareCurves.exists_tailStructures`: the surfaces with tails.
* `BareCurves.HasSheets.eq_of_comp_eq`, `BareCurves.HasSheets.eventually_exists_of_eq`: two
  parametrisations of a surface with tails agree over the disc.
-/

open Filter Function Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

section Near

variable [IsManifold 𝓘(ℝ, E) ∞ X] [IsManifold (𝓡∂ 2) ∞ S] {u : S → X}

/-- Near surfaces have near values. -/
theorem tendsto_apply_nearTangent (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) (p : S) :
    Tendsto (fun q : (S → X) × S => q.1 q.2) (nearTangent E u ×ˢ 𝓝 p) (𝓝 (u p)) :=
  have : IsManifold 𝓘(ℝ, E) 1 X := .of_le (n := ∞) (by simp)
  have : IsManifold (𝓡∂ 2) 1 S := .of_le (n := ∞) (by simp)
  ((tendsto_nearTangent_iff hu).1 tendsto_id).tendsto (mem_univ p)

variable [CompactSpace S]

/-- The graphs of near surfaces are near. -/
theorem eventually_forall_mk_mem (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) {Γ : Set (S × X)}
    (hΓ : IsOpen Γ) (huΓ : ∀ p, (p, u p) ∈ Γ) : ∀ᶠ f in nearTangent E u, ∀ p, (p, f p) ∈ Γ := by
  have h1 := isCompact_univ.mem_prod_nhdsSet_of_forall fun p (_ : p ∈ (univ : Set S)) =>
    (tendsto_snd.prodMk_nhds (tendsto_apply_nearTangent hu p)).eventually (hΓ.mem_nhds (huΓ p))
  rwa [nhdsSet_univ, mem_prod_top] at h1

/-- Two near surfaces have common points near the double points only. -/
theorem eventually_mem_of_eq [T2Space X] (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) {p : S}
    (hp : ∀ x, u x = u p → x = p) {N : Set S} (hN : N ∈ 𝓝 p) :
    ∀ᶠ q in nearTangent E u ×ˢ nearTangent E u, ∀ x, q.1 x = q.2 p → x ∈ N := by
  have h1 := (isOpen_interior (s := N)).isClosed_compl.isCompact.mem_prod_nhdsSet_of_forall
    fun x (hx : x ∈ (interior N)ᶜ) => show {r : ((S → X) × (S → X)) × S | r.1.1 r.2 ≠ r.1.2 p} ∈
      (nearTangent E u ×ˢ nearTangent E u) ×ˢ 𝓝 x from
        (((tendsto_apply_nearTangent hu x).comp ((tendsto_fst.comp tendsto_fst).prodMk
          tendsto_snd)).prodMk_nhds ((tendsto_apply_nearTangent hu p).comp
            ((tendsto_snd.comp tendsto_fst).prodMk tendsto_const_nhds))).eventually
              (isClosed_diagonal.isOpen_compl.mem_nhds fun h =>
                hx (hp x h ▸ mem_interior_iff_mem_nhds.2 hN))
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 h1
  filter_upwards [hA] with q hq x hx
  by_contra hx'
  exact hAB (mk_mem_prod hq (subset_of_mem_nhdsSet hB fun h => hx' (interior_subset h))) hx

end Near

section Plane

variable {J J' : EndoField E X} {w : S → X} {p : S}

theorem HasComplexPlaneAt.congr (h : HasComplexPlaneAt J w p) (hJ : J (w p) = J' (w p)) :
    HasComplexPlaneAt J' w p := by
  rwa [HasComplexPlaneAt, structureAt, ← hJ]

theorem HasComplexPlaneAt.mem_range (h : HasComplexPlaneAt J w p) (v : EuclideanSpace ℝ (Fin 2)) :
    structureAt J (w p) (curveDeriv (E := E) w p v) ∈ range (curveDeriv (E := E) w p) := by
  by_cases hv : v = 0
  · exact ⟨0, by rw [hv, map_zero, map_zero]⟩
  · obtain ⟨v', h', -⟩ := h.2 v hv
    exact ⟨v', h'.symm⟩

/-- Tangent planes are complex also after a change of the parametrisation. -/
theorem HasComplexPlaneAt.mem_range_comp {θ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S}
    (h : HasComplexPlaneAt J w (θ p)) (v : EuclideanSpace ℝ (Fin 2)) :
    structureAt J ((w ∘ θ) p) (curveDeriv (E := E) (w ∘ θ) p v) ∈
      range (curveDeriv (E := E) (w ∘ θ) p) := by
  rw [range_curveDeriv_comp, curveDeriv_comp]
  exact h.mem_range _

end Plane

namespace HasSheets

variable {M : Type} {J' : ℝ → EndoField E X} {i : M → X} {t₀ : ℝ} {u : S → X}
  {φ : ℝ → X → Fin 3 → ℂ} {U : Set (ℝ × X)} {n : ℕ} {Ω : Set ℂ} {κ : Fin n → ℂ → S} {a : ℂ}

/-- **Maps follow the sheets**: if over a sheet the first coordinate of `w` is the point of the
disc, then a change `θ` of the parametrisation maps the sheet to itself by the first coordinate of
`w ∘ θ`, if it does so for one point. -/
theorem eq_of_comp_eq [T2Space S] (h : HasSheets J' i t₀ u φ U Ω κ) {k : Fin n} {t : ℝ}
    {w f : S → X} {θ : S → S} (hθ : Continuous θ)
    (hw : ∀ b ∈ Ω, ‖b‖ < 15 / 8 → φ t (w (κ k b)) 0 = b) (hf : ∀ p, w (θ p) = f p)
    {R r : ℝ} (hR : 1 < R) (hr : r < 15 / 8) (hfr : ∀ a ∈ Ω, ‖a‖ < R → ‖φ t (f (κ k a)) 0‖ ≤ r)
    (h1 : ∃ b ∈ Ω, ‖b‖ < 15 / 8 ∧ θ (κ k 1) = κ k b) (ha : a ∈ Ω) (ha' : ‖a‖ < R) :
    φ t (f (κ k a)) 0 ∈ Ω ∧ θ (κ k a) = κ k (φ t (f (κ k a)) 0) := by
  have key {a b : ℂ} (hb : b ∈ Ω) (hb' : ‖b‖ < 15 / 8) (hab : θ (κ k a) = κ k b) :
      φ t (f (κ k a)) 0 = b := by
    rw [← hf, hab, hw b hb hb']
  obtain ⟨r', hr', hr''⟩ := exists_between hr
  have hs : IsPreconnected ((fun a => θ (κ k a)) '' (Ω ∩ ball 0 R)) :=
    (h.convex.inter (convex_ball 0 R)).isPreconnected.image _ (hθ.comp_continuousOn
      ((h.contMDiffOn k).continuousOn.mono inter_subset_left))
  have h2 : IsOpen (κ k '' (Ω ∩ ball 0 r')) := by
    have h3 := (h.isOpenEmbedding k).isOpenMap _ ((isOpen_ball (x := 0) (ε := r')).preimage
      (continuous_subtype_val (p := (· ∈ Ω))))
    rwa [← image_image (κ k) Subtype.val, Subtype.image_preimage_coe] at h3
  have h3 : closure (κ k '' (Ω ∩ ball 0 r')) ⊆ κ k '' {a ∈ Ω | ‖a‖ ≤ r'} :=
    closure_minimal (image_mono fun a ha => ⟨ha.1, (mem_ball_zero_iff.1 ha.2).le⟩)
      ((h.isCompact (hr''.trans (by norm_num))).image_of_continuousOn
        ((h.contMDiffOn k).continuousOn.mono (sep_subset _ _))).isClosed
  have hk {a b : ℂ} (ha : a ∈ Ω) (ha' : ‖a‖ < R) (hb : b ∈ Ω) (hb' : ‖b‖ < 15 / 8)
      (hab : θ (κ k a) = κ k b) : b ∈ Ω ∩ ball 0 r' := by
    have h4 := hfr a ha ha'
    rw [key hb hb' hab] at h4
    exact ⟨hb, mem_ball_zero_iff.2 (h4.trans_lt hr')⟩
  have h4 := hs.subset_of_closure_inter_subset h2 ?_ ?_
    (mem_image_of_mem _ ⟨ha, mem_ball_zero_iff.2 ha'⟩)
  · obtain ⟨b, hb, hab⟩ := h4
    rw [key hb.1 ((mem_ball_zero_iff.1 hb.2).trans hr'') hab.symm]
    exact ⟨hb.1, hab.symm⟩
  · obtain ⟨b, hb, hb', hab⟩ := h1
    have h5 : (1 : ℂ) ∈ Ω := by
      rcases h.domain with rfl | rfl <;> simp [halfDisc]
    have h6 : ‖(1 : ℂ)‖ < R := by simpa
    exact ⟨_, ⟨1, ⟨h5, mem_ball_zero_iff.2 h6⟩, rfl⟩, b, hk h5 h6 hb hb' hab, hab.symm⟩
  · rintro _ ⟨h5, a, ha, rfl⟩
    obtain ⟨b, hb, hab⟩ := h3 h5
    exact ⟨b, hk ha.1 (mem_ball_zero_iff.1 ha.2) hb.1 (hb.2.trans_lt hr'') hab.symm, hab⟩

/-- Two near surfaces have common points on a sheet near the same points only. -/
theorem eventually_exists_of_eq [T2Space X] [IsManifold 𝓘(ℝ, E) ∞ X] [IsManifold (𝓡∂ 2) ∞ S]
    [CompactSpace S] (h : HasSheets J' i t₀ u φ U Ω κ) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) :
    ∀ᶠ q in nearTangent E u ×ˢ nearTangent E u, ∀ k, ∀ x, q.1 x = q.2 (κ k 1) →
      ∃ b ∈ Ω, ‖b‖ < 15 / 8 ∧ x = κ k b := by
  refine eventually_all.2 fun k => ?_
  have h1 : (1 : ℂ) ∈ Ω := by
    rcases h.domain with rfl | rfl <;> simp [halfDisc]
  have h2 : κ k '' (Ω ∩ ball 0 (15 / 8)) ∈ 𝓝 (κ k 1) := by
    rw [← h.map_nhdsWithin k h1]
    exact image_mem_map (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (by norm_num))))
  filter_upwards [eventually_mem_of_eq hu (h.eq_of_eq k 1 h1 one_ne_zero) h2] with q hq x hx
  obtain ⟨b, hb, rfl⟩ := hq x hx
  exact ⟨b, hb.1, mem_ball_zero_iff.1 hb.2, rfl⟩

end HasSheets

section Structures

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ChartedSpace E X]
  [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} {i : M → X} {u : BareMap (range i)} {J' : ℝ → EndoField E X}
  {t₀ : ℝ} {φ : ℝ → X → Fin 3 → ℂ} {U : Set (ℝ × X)} {n : ℕ} {Ω : Set ℂ}
  {κ : Fin n → ℂ → u.carrier}

/-- **Surfaces with tails** are the surfaces whose tangent planes are complex for certain
structures, with the points of the disc as the first coordinates of the sheets. -/
theorem exists_tailStructures (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun)
    (hu' : ∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p))
    (hJ : IsSmoothFamily J' t₀) (huJ : ∀ p v, curveDeriv (E := E) u.toFun p (turn v) =
      structureAt (J' t₀) (u.toFun p) (curveDeriv u.toFun p v))
    (h : HasSheets J' i t₀ u.toFun φ U Ω κ) (ε : Fin n → ℂ) :
    ∃ J'' : ℝ × Series × Series → EndoField E X, IsSmoothFamily J'' (t₀, 0, 0) ∧
      J'' (t₀, 0, 0) = J' t₀ ∧ ∀ᶠ q in 𝓝 (t₀, 0, 0) ×ˢ nearTangent E u.toFun,
        ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ q.2 →
          (∀ p, (∀ k, ∀ a ∈ Ω, ‖a‖ ≤ 7 / 4 → p ≠ κ k a) → J'' q.1 (q.2 p) = J' q.1.1 (q.2 p)) ∧
          (∀ k, ∀ a ∈ Ω, ‖a‖ ≤ 39 / 20 → (q.1.1, q.2 (κ k a)) ∈ U ∧
            ‖φ q.1.1 (q.2 (κ k a)) 0 - a‖ ≤ 1 / 100 ∧ ∀ v : E,
              let d : E →L[ℝ] Fin 3 → ℂ :=
                mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (φ q.1.1) (q.2 (κ k a))
              d (structureAt (J'' q.1) (q.2 (κ k a)) v) 0 = Complex.I * d v 0) ∧
          (IsTailed J' i φ U Ω κ ε q.1 q.2 ↔ (∀ p, HasComplexPlaneAt (J'' q.1) q.2 p) ∧
            MapsTo q.2 ((𝓡∂ 2).boundary u.carrier) (range i) ∧
              ∀ k, ∀ a ∈ Ω, ‖a‖ < 15 / 8 → φ q.1.1 (q.2 (κ k a)) 0 = a) := by
  obtain ⟨J'', hJ'', hJ''₀, Γ, hΓ, huΓ, hΓe⟩ := exists_shearedStructures hJ h ε
  have h0 : J'' (t₀, 0, 0) = J' t₀ := hJ''₀.self_of_nhds
  refine ⟨J'', hJ'', h0, ?_⟩
  have hU : ∀ᶠ q in 𝓝 (t₀, (0 : Series), (0 : Series)) ×ˢ nearTangent E u.toFun,
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ q.2 → ∀ k, ∀ a ∈ Ω, ‖a‖ ≤ 39 / 20 → (q.1.1, q.2 (κ k a)) ∈ U ∧
        ‖φ q.1.1 (q.2 (κ k a)) 0 - a‖ ≤ 1 / 100 := by
    filter_upwards [((continuous_fst.tendsto (t₀, (0 : Series), (0 : Series))).prodMap
      tendsto_id).eventually (h.eventually_norm_sub_le hu (s := 39 / 20) (ε := 1 / 100)
        (by norm_num) (by norm_num))] with q hq hq' k a ha ha'
    refine ⟨(hq hq' k a ha ha').1, ?_⟩
    have h1 := (norm_le_pi_norm _ 0).trans (hq hq' k a ha ha').2.1
    rwa [Pi.sub_apply, h.apply_zero k a ha] at h1
  filter_upwards [eventually_hasComplexPlaneAt hJ'' hu hu' (h0 ▸ huJ), hU,
    tendsto_snd.eventually (eventually_forall_mk_mem hu hΓ huΓ), tendsto_fst.eventually hΓe]
    with ⟨e, f⟩ h1 h2 h3 h4 hf
  simp only at h1 h2 h3 h4 hf ⊢
  replace h2 := h2 hf
  have h5 (p) (hp : ∀ k, ∀ a ∈ Ω, ‖a‖ ≤ 7 / 4 → p ≠ κ k a) : J'' e (f p) = J' e.1 (f p) :=
    (h4 _ (h3 p)).1 fun k a ha _ ha' => hp k a ha ha'
  refine ⟨h5, fun k a ha ha' => ⟨(h2 k a ha ha').1, (h2 k a ha ha').2, fun v => ?_⟩,
    fun hT => ⟨h1 fun p v => ?_, hT.mapsTo, hT.apply_zero⟩, fun ⟨hr, hb, h0'⟩ => ?_⟩
  · by_cases ha2 : 1 ≤ ‖a‖ ∧ ‖a‖ ≤ 7 / 4
    · have h6 : 1 / 2 < ‖φ e.1 (f (κ k a)) 0‖ := by
        have h7 := norm_sub_norm_le a (φ e.1 (f (κ k a)) 0)
        rw [norm_sub_rev] at h7
        linarith [(h2 k a ha ha').2]
      have h7 := congrFun (((h4 _ (h3 (κ k a))).2 k a ha ha2.1 ha2.2 rfl).2 v) 0
      refine h7.trans ?_
      simp [fderiv_cutTail_apply_zero (ε k) e.2 h6]
    · have h6 := (h4 _ (h3 (κ k a))).1 fun l b hb hb1 hb2 hab => ha2 (by
        obtain ⟨-, rfl⟩ := h.eq_and_eq ha hb hab
        exact ⟨hb1, hb2⟩)
      rw [structureAt, h6]
      exact congrFun (h.isFlatChart.mfderiv_structure _ (h2 k a ha ha').1 v) 0
  · by_cases hp : ∀ k, ∀ a ∈ Ω, ‖a‖ ≤ 7 / 4 → p ≠ κ k a
    · exact ((hT.hasComplexPlaneAt p hp).congr (h5 p hp).symm).mem_range v
    · push Not at hp
      obtain ⟨k, a, ha, ha', rfl⟩ := hp
      have hG : ContDiffOn ℝ ∞ (fun a => φ e.1 (f (κ k a))) (Ω ∩ ball 0 (15 / 8)) :=
        (h.contDiffOn_sheet (O := {e}) (w := fun _ => f)
          (hT.contMDiff.comp contMDiff_snd).contMDiffOn (fun e' he' => he' ▸ hT) k).comp
            (contDiff_const.prodMk contDiff_id).contDiffOn fun a ha => ⟨rfl, ha⟩
      have h7 : ‖a‖ < 15 / 8 := ha'.trans_lt (by norm_num)
      have h8 := h.forall_mem_range_iff_sheared hu ha h7 (hf.mdifferentiableAt (by simp))
        (hT.mem k a ha h7) (hT.apply_zero k) (h4 _ (h3 (κ k a)))
      by_cases ha2 : ‖a‖ ^ 2 < 2
      · refine (h8.2 ha2).2 (h.differentiableWithinAt (isOpen_lt (by fun_prop) continuous_const)
          ((hG.of_le (by simp)).mono fun b hb => ⟨hb.1, mem_ball_zero_iff.2 ?_⟩)
            (hT.differentiableOn_inner k) ⟨ha, ha2⟩) v
        nlinarith [hb.2.out, norm_nonneg b]
      · have h9 : 1 / 2 < ‖a‖ := by nlinarith [norm_nonneg a]
        refine (h8.1 h9).2 (h.differentiableWithinAt ((isOpen_lt continuous_const
          continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
            (((hG.of_le (by simp)).mono fun b hb => ⟨hb.1, mem_ball_zero_iff.2 hb.2.2⟩).add
              fun b hb => ?_) (hT.differentiableOn_outer k) ⟨ha, h9, h7⟩) v
        exact (((contDiffAt_cutTail (ε k) e.2 hb.2.1).comp b
          (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp)).contDiffWithinAt
  · have h6 {k a} (ha : a ∈ Ω) (ha' : ‖a‖ < 15 / 8) := h.forall_mem_range_iff_sheared hu ha ha'
      (hf.mdifferentiableAt (by simp)) (h2 k a ha (ha'.le.trans (by norm_num))).1 (h0' k)
        (h4 _ (h3 (κ k a)))
    refine ⟨hf, hb, fun p hp => (hr p).congr (h5 p hp), fun k a ha ha' =>
      (h2 k a ha (ha'.le.trans (by norm_num))).1, h0', fun k a ha => ?_, fun k a ha => ?_⟩
    · exact (((h6 (interior_subset ha.1) (by nlinarith [ha.2.out, norm_nonneg a])).2 ha.2).1
        (hr (κ k a)).mem_range).mono (inter_subset_left.trans interior_subset)
    · exact (((h6 (interior_subset ha.1) ha.2.2).1 ha.2.1).1
        (hr (κ k a)).mem_range).mono (inter_subset_left.trans interior_subset)

end Structures

end BareCurves
