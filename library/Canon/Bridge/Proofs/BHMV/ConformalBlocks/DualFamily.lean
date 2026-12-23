/-
Meridian discs nearly dual to a spine from topological discs dual to it.
-/
import Canon.Bridge.Proofs.BHMV.ConformalBlocks.NearbyDisc
import Canon.Bridge.Proofs.BHMV.ConformalBlocks.NearlyDual
import Canon.Bridge.Proofs.BHMV.ConformalBlocks.RetractSections
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Smooth discs nearly dual to a spine

A topological disc below a level of a collar, bounded by a curve of the level, and the annulus
over the curve above the level form a closed plane.  Over a neighbourhood of the plane coverings
have sections, and a meridian disc in this neighbourhood that avoids the edges away from a window
of time is nearly dual to the spine.

## Main results

* `Canon.IsBoundaryCollar.exists_plane`: the plane;
* `Canon.IsBoundaryCollar.exists_nearlyDual_discs`: the meridian discs.
-/

noncomputable section

open Set Function Metric Topology
open scoped Manifold ContDiff unitInterval

namespace Canon.IsBoundaryCollar

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]
  {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
  {oP : ManifoldOrientation ((𝓡 2).prod 𝓘(ℝ)) (F × openUnitInterval)}
  {oU : ManifoldOrientation (𝓡 3) U} {c : F × openUnitInterval → U}

/-- A disc below a level of a collar with its boundary in the level, continued by the annulus
above its boundary, is a closed plane. -/
theorem exists_plane (hc : IsBoundaryCollar oP oU c) (a : openUnitInterval) {C : Set F}
    (Δ : C(closedBall (0 : ℂ) 1, U)) (hΔ : Injective Δ)
    (hlow : ∀ z, Δ z ∉ c '' (univ ×ˢ Ioi a))
    (hrim : Δ '' {z | ‖(z : ℂ)‖ = 1} = c '' (C ×ˢ {a})) :
    ∃ P : C(ℂ, U), IsClosedEmbedding P ∧ (∀ z : closedBall (0 : ℂ) 1, P z = Δ z) ∧
      (∀ w, P w ∈ range Δ ∨ P w ∈ c '' (univ ×ˢ Ioi a)) ∧
      ∀ p ∈ C, ∀ r : openUnitInterval, a ≤ r → c (p, r) ∈ range P := by
  classical
  let S := {z : ℂ // ‖z‖ = 1}
  have hmem : ∀ s : S, s.1 ∈ closedBall (0 : ℂ) 1 := fun s => by simp [s.2]
  have hq : ∀ s : S, ∃ p ∈ C, Δ ⟨s.1, hmem s⟩ = c (p, a) := fun s => by
    obtain ⟨⟨p, r⟩, ⟨hp, rfl : r = a⟩, hpr⟩ :=
      hrim.subset (mem_image_of_mem Δ (show ‖((⟨s.1, hmem s⟩ : closedBall (0 : ℂ) 1) : ℂ)‖ = 1
        from s.2))
    exact ⟨p, hp, hpr.symm⟩
  choose q hqC hq using hq
  have hqc : Continuous q := by
    have h : Continuous fun s => (q s, a) := by
      refine hc.isOpenEmbedding.isEmbedding.continuous_iff.2 ?_
      rw [show (c ∘ fun s => (q s, a)) = fun s => Δ ⟨s.1, hmem s⟩ from funext fun s => (hq s).symm]
      fun_prop
    exact continuous_fst.comp h
  let clamp : ℂ → closedBall (0 : ℂ) 1 := fun z => ⟨(max 1 ‖z‖)⁻¹ • z, by
    rw [mem_closedBall, dist_zero_right, norm_smul, norm_inv, Real.norm_eq_abs,
      abs_of_pos (lt_max_of_lt_left one_pos), inv_mul_le_iff₀ (lt_max_of_lt_left one_pos), mul_one]
    exact le_max_right _ _⟩
  have hclamp : ∀ z : ℂ, ‖z‖ ≤ 1 → (clamp z : ℂ) = z := fun z hz => by simp [clamp, max_eq_left hz]
  have hclc : Continuous clamp := Continuous.subtype_mk
    (((continuous_const.max continuous_norm).inv₀ fun z =>
      (lt_max_of_lt_left one_pos).ne').smul continuous_id) _
  let lev : ℂ → openUnitInterval := fun z => ⟨1 - (1 - a) / max 1 ‖z‖, by
    have h1 := le_max_left 1 ‖z‖
    have ha := a.2.1
    constructor
    · rw [sub_pos, div_lt_one (zero_lt_one.trans_le h1)]
      linarith
    · rw [sub_lt_self_iff]
      exact div_pos (sub_pos.2 a.2.2) (zero_lt_one.trans_le h1)⟩
  have hlevc : Continuous lev := Continuous.subtype_mk
    (continuous_const.sub (continuous_const.div (continuous_const.max continuous_norm) fun z =>
      (lt_max_of_lt_left one_pos).ne')) _
  have hlev1 : ∀ z : ℂ, ‖z‖ ≤ 1 → lev z = a := fun z hz =>
    Subtype.ext (by simp [lev, max_eq_left hz])
  have hlev : ∀ z : ℂ, 1 < ‖z‖ → a < lev z := fun z hz => by
    show (a : ℝ) < 1 - (1 - a) / max 1 ‖z‖
    rw [max_eq_right hz.le, lt_sub_comm, div_lt_iff₀ (zero_lt_one.trans hz)]
    nlinarith [a.2.2]
  have hnorm : ∀ {z : ℂ}, 1 ≤ ‖z‖ → ‖(clamp z : ℂ)‖ = 1 := fun {z} hz => by
    simp [clamp, max_eq_right hz, inv_mul_cancel₀ (one_pos.trans_le hz).ne']
  let P : ℂ → U := fun z =>
    if h : 1 < ‖z‖ then c (q ⟨clamp z, hnorm h.le⟩, lev z) else Δ (clamp z)
  have hPin : ∀ z : ℂ, ‖z‖ ≤ 1 → P z = Δ (clamp z) := fun z hz => dif_neg hz.not_gt
  have hPout : ∀ (z : ℂ) (h : 1 ≤ ‖z‖), P z = c (q ⟨clamp z, hnorm h⟩, lev z) := fun z h => by
    rcases h.lt_or_eq with h' | h'
    · exact dif_pos h'
    · rw [hPin z h'.ge, hlev1 z h'.ge]
      exact hq ⟨_, hnorm h⟩
  have hPc : Continuous P := by
    have h2 : ContinuousOn P {z : ℂ | 1 ≤ ‖z‖} := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : Continuous fun z : {z : ℂ | 1 ≤ ‖z‖} =>
          c (q ⟨clamp z.1, hnorm z.2⟩, lev z.1) := hc.contMDiff.continuous.comp
        ((hqc.comp (Continuous.subtype_mk (by fun_prop) _)).prodMk
            (hlevc.comp continuous_subtype_val))
      exact this.congr fun z => (hPout z.1 z.2).symm
    have h1 : ContinuousOn P {z : ℂ | ‖z‖ ≤ 1} :=
      (Δ.continuous.comp hclc).continuousOn.congr hPin
    rw [← continuousOn_univ, show (univ : Set ℂ) = {z | ‖z‖ ≤ 1} ∪ {z | 1 ≤ ‖z‖} from
      (eq_univ_of_forall fun z : ℂ => (le_total ‖z‖ 1).imp id id).symm]
    exact h1.union_of_isClosed h2 (isClosed_le continuous_norm continuous_const)
      (isClosed_le continuous_const continuous_norm)
  have hPlow : ∀ z, P z ∈ range Δ ∨ P z ∈ c '' (univ ×ˢ Ioi a) := fun z => by
    rcases le_or_gt ‖z‖ 1 with h | h
    · exact .inl ⟨_, (hPin z h).symm⟩
    · exact .inr ⟨(q ⟨clamp z, hnorm h.le⟩, lev z), ⟨mem_univ _, hlev z h⟩, (hPout z h.le).symm⟩
  have hPi : Injective P := by
    intro z w e
    rcases le_or_gt ‖z‖ 1 with hz | hz <;> rcases le_or_gt ‖w‖ 1 with hw | hw
    · rw [hPin z hz, hPin w hw] at e
      rw [← hclamp z hz, ← hclamp w hw, hΔ e]
    · rw [hPin z hz, hPout w hw.le] at e
      exact absurd ⟨(q ⟨clamp w, hnorm hw.le⟩, lev w), ⟨mem_univ _, hlev w hw⟩, e.symm⟩ (hlow _)
    · rw [hPin w hw, hPout z hz.le] at e
      exact absurd ⟨(q ⟨clamp z, hnorm hz.le⟩, lev z), ⟨mem_univ _, hlev z hz⟩, e⟩ (hlow _)
    · rw [hPout z hz.le, hPout w hw.le] at e
      obtain ⟨eq₁, eq₂⟩ := Prod.mk.inj (hc.injective e)
      have hd := hΔ (show Δ ⟨_, hmem ⟨clamp z, hnorm hz.le⟩⟩ = Δ ⟨_, hmem ⟨clamp w, hnorm hw.le⟩⟩ by
        rw [hq, hq, eq₁])
      have hd' : ‖z‖⁻¹ • z = ‖w‖⁻¹ • w := by
        simpa [clamp, max_eq_right hz.le, max_eq_right hw.le] using congrArg Subtype.val hd
      have hn : ‖z‖ = ‖w‖ := by
        have h : (1 - (a : ℝ)) / ‖z‖ = (1 - a) / ‖w‖ := by
          simpa [lev, max_eq_right hz.le, max_eq_right hw.le] using congrArg Subtype.val eq₂
        exact inv_injective (mul_left_cancel₀ (sub_pos.2 a.2.2).ne'
            (by simpa [div_eq_mul_inv] using h))
      rw [← hn] at hd'
      exact smul_right_injective _ (inv_ne_zero (one_pos.trans hz).ne') hd'
  have hproper : IsProperMap P := by
    refine isProperMap_iff_isCompact_preimage.2 ⟨hPc, fun K hK => ?_⟩
    obtain ⟨t, ht⟩ := hc.exists_disjoint K hK
    refine Metric.isCompact_of_isClosed_isBounded (hK.isClosed.preimage hPc)
      ((isBounded_iff_forall_norm_le).2 ⟨max 1 ((1 - a) / (1 - t)), fun z hz => ?_⟩)
    by_contra hlt
    rw [not_le, max_lt_iff] at hlt
    refine Set.disjoint_left.1 ht hz ⟨_, ⟨mem_univ _, ?_⟩, (hPout z hlt.1.le).symm⟩
    show (t : ℝ) < 1 - (1 - a) / max 1 ‖z‖
    have h := hlt.2
    rw [div_lt_iff₀ (sub_pos.2 t.2.2)] at h
    rw [max_eq_right hlt.1.le, lt_sub_comm, div_lt_iff₀ (one_pos.trans hlt.1)]
    linarith
  refine ⟨⟨P, hPc⟩, .of_continuous_injective_isClosedMap hPc hPi hproper.isClosedMap,
    fun z => ?_, hPlow, fun p hp r hr => ?_⟩
  · show P z = _
    have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
    rw [hPin z hz]
    exact congrArg Δ (Subtype.ext (hclamp _ hz))
  obtain ⟨s, hs, he⟩ := hrim.ge (mem_image_of_mem c (mk_mem_prod hp (mem_singleton a)))
  have hs1 : ‖(s : ℂ)‖ = 1 := hs
  set k := (1 - (a : ℝ)) / (1 - r) with hk
  have har : (a : ℝ) ≤ r := hr
  have hk1 : 1 ≤ k := by
    rw [hk, le_div_iff₀ (sub_pos.2 r.2.2)]
    linarith
  have hkn : ‖k • (s : ℂ)‖ = k := by
    rw [norm_smul, hs1, mul_one, Real.norm_eq_abs, abs_of_pos (one_pos.trans_le hk1)]
  refine ⟨k • (s : ℂ), ?_⟩
  show P _ = _
  rw [hPout _ (hkn.symm ▸ hk1)]
  congr 1
  refine Prod.ext ?_ (Subtype.ext ?_)
  · have e : (⟨clamp (k • (s : ℂ)), hnorm (hkn.symm ▸ hk1)⟩ : S) = ⟨s, hs1⟩ := Subtype.ext (by
      show (max 1 ‖k • (s : ℂ)‖)⁻¹ • k • (s : ℂ) = s
      rw [hkn, max_eq_right hk1, smul_smul, inv_mul_cancel₀ (one_pos.trans_le hk1).ne', one_smul])
    show q _ = p
    rw [e]
    have hp' : c (q ⟨s, hs1⟩, a) = c (p, a) :=
      (hq ⟨s, hs1⟩).symm.trans ((congrArg Δ (Subtype.ext rfl)).trans he)
    exact (Prod.mk.inj (hc.injective hp')).1
  · show 1 - (1 - (a : ℝ)) / max 1 ‖k • (s : ℂ)‖ = r
    rw [hkn, max_eq_right hk1, hk, div_div_cancel₀ (sub_pos.2 a.2.2).ne']
    ring

variable [T2Space F] [CompactSpace F]

/-- **Meridian discs nearly dual to a spine.**  Topological discs below a level of a collar that
are dual to a spine below that level give meridian discs nearly dual to it. -/
theorem exists_nearlyDual_discs (hc : IsBoundaryCollar oP oU c) (o : ManifoldOrientation (𝓡 2) F)
    (a : openUnitInterval) {n : ℕ} (γ : Fin n → SimpleClosedCurve (𝓡 2) F)
    (Δ : Fin n → C(closedBall (0 : ℂ) 1, U)) (hΔ : ∀ i, Injective (Δ i))
    (hlow : ∀ i z, Δ i z ∉ c '' (univ ×ˢ Ioi a))
    (hrim : ∀ i, Δ i '' {z | ‖(z : ℂ)‖ = 1} = c '' ((γ i).range ×ˢ {a}))
    (Γ : EmbeddedTrivalentGraph U) (φ : Fin n ≃ Fin Γ.numEdges)
    (hedge : ∀ e t, Γ.edge e t ∉ c '' (univ ×ˢ Ioi a))
    (hmiss : ∀ i k, i ≠ k → Disjoint (range (Γ.edge (φ i))) (range (Δ k)))
    (hone : ∀ i, ∃ t₀ : I, ∀ t, Γ.edge (φ i) t ∈ range (Δ i) ↔ t = t₀) :
    ∃ d : Fin n → openUnitDisc → U, (∀ i, IsMeridianDisc hc (γ i) (d i)) ∧
      Γ.IsNearlyDual d φ := by
  classical
  choose t₀ ht₀ using hone
  choose P hP hPΔ hPlow hPγ using fun i => hc.exists_plane a (Δ i) (hΔ i) (hlow i) (hrim i)
  choose W hWo hPW hWp hsec using fun i => RetractSections.exists_nhds_sections (hP i)
  have hwin : ∀ i, ∃ J : Set I, IsOpen J ∧ t₀ i ∈ J ∧ IsPreconnected J ∧
      ∀ t ∈ J, Γ.edge (φ i) t ∈ W i := fun i => by
    have hmem : Γ.edge (φ i) (t₀ i) ∈ W i := by
      obtain ⟨z, hz⟩ := (ht₀ i (t₀ i)).2 rfl
      exact hz ▸ hPW i ⟨z, hPΔ i z⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1
      ((hWo i).preimage (Γ.edge (φ i)).continuous) (t₀ i) hmem
    refine ⟨ball (t₀ i) δ, isOpen_ball, mem_ball_self hδ, ?_, fun t ht => hball ht⟩
    rw [← IsInducing.subtypeVal.isPreconnected_image,
      show Subtype.val '' ball (t₀ i) δ = Icc (0 : ℝ) 1 ∩ ball (t₀ i : ℝ) δ from ?_]
    · exact ((convex_Icc _ _).inter (convex_ball _ _)).isPreconnected
    ext x
    refine ⟨?_, fun hx => ⟨⟨x, hx.1⟩, hx.2, rfl⟩⟩
    rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, hy⟩
  choose J hJo hJt hJp hJW using hwin
  -- the neighbourhood of each plane away from the rest of the spine
  let B : Fin n → Set U := fun i =>
    (⋃ k ∈ {k | k ≠ i}, range (Γ.edge (φ k))) ∪ Γ.edge (φ i) '' (J i)ᶜ
  have hB : ∀ i, IsClosed (B i) := fun i =>
    ((toFinite _).isClosed_biUnion fun k _ =>
      (isCompact_range (Γ.edge (φ k)).continuous).isClosed).union
      (((hJo i).isClosed_compl.isCompact).image (Γ.edge (φ i)).continuous).isClosed
  have hPN : ∀ i, range (P i) ⊆ W i \ B i := fun i => by
    rintro _ ⟨w, rfl⟩
    refine ⟨hPW i ⟨w, rfl⟩, ?_⟩
    rintro (hb | ⟨t, ht, e⟩)
    · simp only [mem_iUnion] at hb
      obtain ⟨k, hk, t, e⟩ := hb
      rcases hPlow i w with hw | hw
      · exact Set.disjoint_left.1 (hmiss k i hk) ⟨t, e⟩ hw
      · exact hedge _ t (e ▸ hw)
    · rcases hPlow i w with hw | hw
      · exact ht (((ht₀ i t).1 (e ▸ hw)) ▸ hJt i)
      · exact hedge _ t (e ▸ hw)
  have hdisc : ∀ i, ∃ d : openUnitDisc → U, IsMeridianDisc hc (γ i) d ∧ range d ⊆ W i \ B i :=
    fun i => by
      refine exists_meridianDisc_subset hc o (γ i) a ((hWo i).sdiff (hB i))
        (fun p hp r hr => hPN i (hPγ i p hp r hr)) (P i).continuous.continuousOn
        (hP i).injective.injOn (fun z _ => hPN i ⟨z, rfl⟩) (fun z hz => ?_) ?_
      · rw [show P i z = Δ i ⟨z, hz⟩ from hPΔ i ⟨z, hz⟩]
        exact hlow i _
      · rw [← hrim i]
        rintro _ ⟨z, hz, rfl⟩
        exact ⟨z, mem_sphere_zero_iff_norm.2 hz, hPΔ i z⟩
  choose d hd hdN using hdisc
  refine ⟨d, hd, fun i k hik => ?_, fun i => ?_⟩
  · rw [Set.disjoint_left]
    intro y hy hyd
    exact (hdN k hyd).2 (.inl (mem_biUnion hik hy))
  · refine ⟨W i, hWp i, fun y hy => (hdN i hy).1, hsec i, t₀ i, J i, hJt i, hJp i, hJW i,
      fun t ht => ?_⟩
    by_contra h
    exact (hdN i ht).2 (.inr ⟨t, h, rfl⟩)

end Canon.IsBoundaryCollar

end
