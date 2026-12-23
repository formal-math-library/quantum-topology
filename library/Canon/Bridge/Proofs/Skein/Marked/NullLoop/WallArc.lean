/-
A simple polygon in the lifted wall, homotopic to a given arc away from a closed periodic set.
-/
import Canon.Bridge.Proofs.Skein.Marked.NullLoop.Polygon
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Polygons homotopic to an arc in the universal cover of a cylinder

An arc `γ : [0, 3] → ℝ × ℝ` which is injective modulo the translations by `ℤ × {0}` and straight
near its ends has, in the complement of a closed periodic set `Y` that it avoids, a simple polygon
with the same ends that leaves them in the same directions.  Between two points near the ends the
polygon is homotopic to the arc in the complement of `Y` and of all translates of the ends: a
retraction of the plane onto the arc moves nearby points along short segments.

## Main results

* `Skein.MarkedBridge.NullLoop.exists_wallPolygon`.
-/

noncomputable section

open Set Filter Metric Real AffineMap
open scoped Topology Pointwise

namespace Skein.MarkedBridge.NullLoop

/-- The translation of the lifted wall by an integer. -/
def deck (n : ℤ) : ℝ × ℝ := ((n : ℝ), 0)

@[simp] theorem deck_zero : deck 0 = 0 := by simp [deck]

theorem deck_neg (n : ℤ) : deck (-n) = -deck n := by simp [deck]

/-- A compact set disjoint from its translates has an open neighbourhood with the same
property. -/
theorem exists_isOpen_disjoint_deck {C : Set (ℝ × ℝ)} (hC : IsCompact C)
    (h : ∀ x ∈ C, ∀ y ∈ C, ∀ n : ℤ, x = y + deck n → n = 0) :
    ∃ V, IsOpen V ∧ C ⊆ V ∧ ∀ x ∈ V, ∀ y ∈ V, ∀ n : ℤ, x = y + deck n → n = 0 := by
  have hD : IsClosed (deck '' {n : ℤ | n ≠ 0}) := by
    have h0 : Topology.IsClosedEmbedding fun t : ℝ => (t, (0 : ℝ)) :=
      Function.LeftInverse.isClosedEmbedding (f := Prod.fst) (fun _ => rfl) continuous_fst
        (by fun_prop)
    exact (h0.comp Int.isClosedEmbedding_coe_real).isClosedMap _ (isClosed_discrete _)
  have hZ := hD.add_left_of_isCompact hC
  have hdis : Disjoint C (C + deck '' {n : ℤ | n ≠ 0}) := disjoint_left.2 fun x hx hxz => by
    obtain ⟨y, hy, _, ⟨n, hn, rfl⟩, rfl⟩ := hxz
    exact hn (h _ hx y hy n rfl)
  obtain ⟨δ, hδ, hd⟩ := hdis.exists_thickenings hC hZ
  refine ⟨thickening δ C, isOpen_thickening, self_subset_thickening hδ C,
    fun x hx y hy n he => by_contra fun hn => disjoint_left.1 hd hx ?_⟩
  obtain ⟨z, hz, hzd⟩ := mem_thickening_iff.1 hy
  exact mem_thickening_iff.2 ⟨z + deck n, add_mem_add hz (mem_image_of_mem _ hn),
    by rw [he, dist_add_right]; exact hzd⟩

/-- The first edge of a polygon that starts where a set is a straight segment runs along it. -/
theorem exists_smul_of_firstEdge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : Set E}
    {a b d : E} (hab : segment ℝ a b ⊆ A) (hne : a ≠ b)
    (hev : ∀ᶠ x in 𝓝 a, x ∈ A → ∃ s : ℝ, 0 ≤ s ∧ x = a + s • d) :
    ∃ c > (0 : ℝ), b - a = c • d := by
  have ht : Tendsto (fun t : ℝ => lineMap a b t) (𝓝[>] 0) (𝓝 a) :=
    (by simpa using (lineMap_continuous (p := a) (q := b)).tendsto (0 : ℝ) :
      Tendsto (fun t : ℝ => lineMap a b t) (𝓝 0) (𝓝 a)).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ⟨ht0, ht1⟩, hs⟩ := (Filter.Eventually.and
    (Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))) (ht.eventually hev)).exists
  obtain ⟨s, hs0, he⟩ := hs (hab (segment_eq_image_lineMap ℝ a b ▸
    mem_image_of_mem _ ⟨ht0.le, ht1.le⟩))
  rw [lineMap_apply_module', add_comm, add_right_inj] at he
  refine ⟨s / t, div_pos (hs0.lt_of_ne fun h => ?_) ht0, ?_⟩
  · rw [← h, zero_smul, smul_eq_zero, sub_eq_zero] at he
    exact he.elim ht0.ne' (fun h => hne h.symm)
  · rw [div_eq_inv_mul, mul_smul, ← he, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]

/-- The arc `γ` and the polygon `v` have the same ends and are homotopic between the times `uA`
and `uB` of the polygon, off `Y` and off the translates of the ends; next to the ends the polygon
runs along the straight pieces of the arc. -/
structure IsWallPolygon (Y : Set (ℝ × ℝ)) (γ : ℝ → ℝ × ℝ) (v : ℕ → ℝ × ℝ) (n : ℕ) where
  pos : 0 < n
  first : v 0 = γ 0
  last : v n = γ 3
  injective : ∀ u ∈ Icc (0 : ℝ) n, ∀ u' ∈ Icc (0 : ℝ) n, ∀ k : ℤ,
    polyCurve v n u = polyCurve v n u' + deck k → u = u'
  avoid : ∀ u, polyCurve v n u ∉ Y
  cA : ℝ
  cA_pos : 0 < cA
  dirA : v 1 - v 0 = cA • (γ 1 - γ 0)
  cB : ℝ
  cB_pos : 0 < cB
  dirB : v (n - 1) - v n = cB • (γ 2 - γ 3)
  uA : ℝ
  uA_mem : uA ∈ Ioo (0 : ℝ) (1 / 2)
  uB : ℝ
  uB_mem : uB ∈ Ioo ((n : ℝ) - 1 / 2) n
  small_A : cA * smoothTransition uA ≤ 1
  small_B : cB * (1 - smoothTransition (uB - (n - 1))) ≤ 1
  homotopy : ℝ × ℝ → ℝ × ℝ
  continuous_homotopy : Continuous homotopy
  homotopy_zero : ∀ u, homotopy (0, u) = polyCurve v n u
  fix_A : ∀ l, homotopy (l, uA) = polyCurve v n uA
  fix_B : ∀ l, homotopy (l, uB) = polyCurve v n uB
  homotopy_avoid : ∀ l ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc uA uB,
    homotopy (l, u) ∉ Y ∧ ∀ k, homotopy (l, u) ≠ γ 0 + deck k ∧ homotopy (l, u) ≠ γ 3 + deck k
  time : ℝ → ℝ
  continuous_time : Continuous time
  time_mem : ∀ u ∈ Icc uA uB, time u ∈ Ioo (0 : ℝ) 3
  homotopy_one : ∀ u, homotopy (1, u) = γ (time u)
  time_A : time uA = cA * smoothTransition uA
  time_B : time uB = 3 - cB * (1 - smoothTransition (uB - (n - 1)))

/-- An injective arc has a continuous time on the whole plane. -/
theorem exists_time {γ : ℝ → ℝ × ℝ} (hγ : ContinuousOn γ (Icc 0 3))
    (hinj : InjOn γ (Icc 0 3)) :
    ∃ ψ : ℝ × ℝ → ℝ, Continuous ψ ∧ (∀ x, ψ x ∈ Icc (0 : ℝ) 3) ∧
      ∀ t ∈ Icc (0 : ℝ) 3, ψ (γ t) = t := by
  set C := γ '' Icc (0 : ℝ) 3
  have : CompactSpace (Icc (0 : ℝ) 3) := isCompact_iff_compactSpace.1 isCompact_Icc
  let e : Icc (0 : ℝ) 3 ≃ C := Equiv.Set.imageOfInjOn γ _ hinj
  let eh : Icc (0 : ℝ) 3 ≃ₜ C := Continuous.homeoOfEquivCompactToT2 (f := e)
    ((continuousOn_iff_continuous_domRestrict.1 hγ).subtype_mk _)
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq
    (isCompact_Icc.image_of_continuousOn hγ).isClosed
    (⟨fun x => (eh.symm x : ℝ), continuous_subtype_val.comp eh.symm.continuous⟩ : C(C, ℝ))
  have h03 : (0 : ℝ) ≤ 3 := by norm_num
  refine ⟨fun x => (projIcc (0 : ℝ) 3 h03 (g x) : ℝ),
    (continuous_subtype_val.comp continuous_projIcc).comp g.continuous,
    fun x => (projIcc (0 : ℝ) 3 h03 (g x)).2, fun t ht => ?_⟩
  have h1 : g (γ t) = eh.symm ⟨γ t, mem_image_of_mem γ ht⟩ :=
    DFunLike.congr_fun hg ⟨γ t, mem_image_of_mem γ ht⟩
  have h2 : eh.symm ⟨γ t, mem_image_of_mem γ ht⟩ = ⟨t, ht⟩ :=
    eh.symm_apply_eq.2 (Subtype.ext rfl)
  simp [h1, h2, projIcc_of_mem _ ht]

/-- A short time next to each end of the edge interval. -/
theorem exists_short_times {cA cB : ℝ} :
    ∃ uA ∈ Ioo (0 : ℝ) (1 / 2), ∃ uB ∈ Ioo (1 / 2 : ℝ) 1,
      cA * smoothTransition uA < 1 / 2 ∧ cB * (1 - smoothTransition uB) < 1 / 2 := by
  have hτ : Continuous smoothTransition := smoothTransition.continuous
  have hA : ∀ᶠ u in 𝓝 (0 : ℝ), cA * smoothTransition u < 1 / 2 :=
    ((continuous_const.mul hτ).tendsto' (0 : ℝ) 0 (by simp)).eventually (gt_mem_nhds (by norm_num))
  have hB : ∀ᶠ u in 𝓝 (1 : ℝ), cB * (1 - smoothTransition u) < 1 / 2 :=
    ((continuous_const.mul (continuous_const.sub hτ)).tendsto' (1 : ℝ) 0 (by simp)).eventually
      (gt_mem_nhds (by norm_num))
  obtain ⟨uA, hA1, hA2⟩ := (Eventually.and
    (hA.filter_mono (nhdsWithin_le_nhds (s := Ioi 0)))
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).exists
  obtain ⟨uB, hB1, hB2⟩ := (Eventually.and
    (hB.filter_mono (nhdsWithin_le_nhds (s := Iio 1)))
    (Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num))).exists
  exact ⟨uA, hA2, uB, hB2, hA1, hB1⟩

variable {Y : Set (ℝ × ℝ)} {γ : ℝ → ℝ × ℝ}

/-- The points whose segment to their image avoids a closed set form an open set. -/
theorem isOpen_setOf_lineMap {r : ℝ × ℝ → ℝ × ℝ} (hr : Continuous r) {bad : Set (ℝ × ℝ)}
    (hbad : IsClosed bad) :
    IsOpen {x : ℝ × ℝ | ∀ l ∈ Icc (0 : ℝ) 1, lineMap x (r x) l ∉ bad} :=
  isOpen_iff_mem_nhds.2 fun x hx => by
    have hc : Continuous fun z : (ℝ × ℝ) × ℝ => z.2 • (r z.1 - z.1) + z.1 :=
      (continuous_snd.smul ((hr.comp continuous_fst).sub continuous_fst)).add continuous_fst
    have h := isCompact_Icc.eventually_forall_of_forall_eventually (x₀ := x)
      (P := fun y l => l • (r y - y) + y ∉ bad) fun l hl =>
        hc.continuousAt.preimage_mem_nhds (hbad.isOpen_compl.mem_nhds (by
          simpa [lineMap_apply_module'] using hx l hl))
    filter_upwards [h] with y hy l hl
    rw [lineMap_apply_module']
    exact hy l hl

/-- An initial piece of a straight curve contains the segment between its ends. -/
theorem segment_subset_image {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    {d : E} {σ : ℝ} (hf : ∀ t ∈ Icc (0 : ℝ) 1, f t = f 0 + t • d) (hσ : σ ∈ Icc (0 : ℝ) 1) :
    segment ℝ (f 0) (f σ) ⊆ f '' Icc 0 σ := by
  rw [segment_eq_image_lineMap]
  rintro _ ⟨l, hl, rfl⟩
  refine ⟨l * σ, ⟨mul_nonneg hl.1 hσ.1, mul_le_of_le_one_left hσ.1 hl.2⟩, ?_⟩
  rw [lineMap_apply_module', hf σ hσ, hf (l * σ) ⟨mul_nonneg hl.1 hσ.1,
    (mul_le_of_le_one_left hσ.1 hl.2).trans hσ.2⟩, add_sub_cancel_left, smul_smul, add_comm]

/-- The room for a polygon beside the arc `γ`: a set around the arc inside `V`, off `Y`, equal to
the arc next to its ends, whose points are joined to their retraction onto the arc off `Y` and off
the ends. -/
theorem exists_room {V : Set (ℝ × ℝ)} {ψ : ℝ × ℝ → ℝ} (hY : IsClosed Y)
    (hγ : ContinuousOn γ (Icc 0 3)) (hinj0 : InjOn γ (Icc 0 3))
    (hoff : ∀ t ∈ Icc (0 : ℝ) 3, γ t ∉ Y)
    (hlA : ∀ t ∈ Icc (0 : ℝ) 1, γ t = γ 0 + t • (γ 1 - γ 0))
    (hlB : ∀ t ∈ Icc (2 : ℝ) 3, γ t = γ 3 + (3 - t) • (γ 2 - γ 3))
    (hVo : IsOpen V) (hCV : γ '' Icc 0 3 ⊆ V) (hψc : Continuous ψ)
    (hψm : ∀ x, ψ x ∈ Icc (0 : ℝ) 3) (hψγ : ∀ t ∈ Icc (0 : ℝ) 3, ψ (γ t) = t) :
    ∃ A : Set (ℝ × ℝ), IsJoined A (γ 0) (γ 3) ∧ A ⊆ V ∧ Disjoint A Y ∧
      (∀ᶠ x in 𝓝 (γ 0), x ∈ A → ∃ s : ℝ, 0 ≤ s ∧ x = γ 0 + s • (γ 1 - γ 0)) ∧
      (∀ᶠ x in 𝓝 (γ 3), x ∈ A → ∃ s : ℝ, 0 ≤ s ∧ x = γ 3 + s • (γ 2 - γ 3)) ∧
      ∀ x ∈ A, x ≠ γ 0 → x ≠ γ 3 → ∀ l ∈ Icc (0 : ℝ) 1,
        lineMap x (γ (ψ x)) l ∈ V ∧ lineMap x (γ (ψ x)) l ∉ Y ∧
          lineMap x (γ (ψ x)) l ≠ γ 0 ∧ lineMap x (γ (ψ x)) l ≠ γ 3 := by
  classical
  set r : ℝ × ℝ → ℝ × ℝ := fun x => γ (ψ x)
  have hrc : Continuous r := hγ.comp_continuous hψc hψm
  have hrγ : ∀ t ∈ Icc (0 : ℝ) 3, r (γ t) = γ t := fun t ht => by simp [r, hψγ t ht]
  -- the room for the polygon
  set small := γ '' (Icc 0 (1 / 4) ∪ Icc (11 / 4) 3)
  have hsub : Icc (0 : ℝ) (1 / 4) ∪ Icc (11 / 4) 3 ⊆ Icc 0 3 :=
    union_subset (Icc_subset_Icc_right (by norm_num)) (Icc_subset_Icc_left (by norm_num))
  have hsmall : IsClosed small :=
    ((isCompact_Icc.union isCompact_Icc).image_of_continuousOn (hγ.mono hsub)).isClosed
  set bad := Y ∪ Vᶜ ∪ small
  have hbad : IsClosed bad := (hY.union hVo.isClosed_compl).union hsmall
  set U := {x : ℝ × ℝ | ∀ l ∈ Icc (0 : ℝ) 1, lineMap x (r x) l ∉ bad}
  have hUo : IsOpen U := isOpen_setOf_lineMap hrc hbad
  have hγU : ∀ t ∈ Icc (1 / 2 : ℝ) (5 / 2), γ t ∈ U := by
    intro t ht l _ hb
    have ht' : t ∈ Icc (0 : ℝ) 3 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [hrγ t ht', lineMap_same_apply] at hb
    rcases hb with (h | h) | ⟨s, hs, h⟩
    · exact hoff t ht' h
    · exact h (hCV (mem_image_of_mem γ ht'))
    · obtain rfl := hinj0 (hsub hs) ht' h
      rcases hs with hs | hs <;> linarith [hs.1, hs.2, ht.1, ht.2]
  set U' := connectedComponentIn U (γ (1 / 2))
  have hU'o : IsOpen U' := hUo.connectedComponentIn
  have hγU' : γ '' Icc (1 / 2 : ℝ) (5 / 2) ⊆ U' :=
    (isPreconnected_Icc.image γ (hγ.mono (Icc_subset_Icc (by norm_num) (by norm_num)))
      ).subset_connectedComponentIn (mem_image_of_mem γ ⟨le_rfl, by norm_num⟩)
      (image_subset_iff.2 hγU)
  set A := γ '' Icc 0 (1 / 2) ∪ U' ∪ γ '' Icc (5 / 2) 3
  have hAV : A ⊆ V := union_subset (union_subset
    ((image_mono (Icc_subset_Icc_right (by norm_num))).trans hCV) fun x hx => by
      by_contra h
      exact connectedComponentIn_subset U _ hx 0 ⟨le_rfl, zero_le_one⟩
        (Or.inl (Or.inr (by simpa using h))))
    ((image_mono (Icc_subset_Icc_left (by norm_num))).trans hCV)
  have hAY : ∀ x ∈ A, x ∉ Y := by
    rintro x ((⟨t, ht, rfl⟩ | hx) | ⟨t, ht, rfl⟩) h
    · exact hoff t ⟨ht.1, ht.2.trans (by norm_num)⟩ h
    · exact connectedComponentIn_subset U _ hx 0 ⟨le_rfl, zero_le_one⟩
        (Or.inl (Or.inl (by simpa using h)))
    · exact hoff t ⟨le_trans (by norm_num) ht.1, ht.2⟩ h
  -- the straight pieces are segments
  have hsegA : segment ℝ (γ 0) (γ (1 / 2)) ⊆ γ '' Icc 0 (1 / 2) :=
    segment_subset_image hlA ⟨by norm_num, by norm_num⟩
  have hsegB : segment ℝ (γ (5 / 2)) (γ 3) ⊆ γ '' Icc (5 / 2) 3 := by
    have h := segment_subset_image (f := fun t => γ (3 - t)) (d := γ 2 - γ 3) (σ := 1 / 2)
      (fun t ht => by
        simpa using hlB (3 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      ⟨by norm_num, by norm_num⟩
    norm_num at h
    rw [segment_symm]
    exact h.trans (image_subset_iff.2 fun t ht =>
      ⟨3 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩)
  refine ⟨A, ((((IsJoined.of_segment hsegA).mono
    (subset_union_left.trans subset_union_left)).trans
      ((exists_isChain_of_isOpen hU'o isPreconnected_connectedComponentIn
        (hγU' (mem_image_of_mem γ ⟨le_rfl, by norm_num⟩))
        (hγU' (mem_image_of_mem γ ⟨by norm_num, le_rfl⟩))).mono
          (subset_union_right.trans subset_union_left))).trans
    ((IsJoined.of_segment hsegB).mono subset_union_right)), hAV, disjoint_left.2 hAY, ?_, ?_, ?_⟩
  · have h1 : ∀ᶠ x in 𝓝 (γ 0), ψ x < 1 / 4 := by
      have := hψc.tendsto (γ 0)
      rw [hψγ 0 (left_mem_Icc.2 (by norm_num))] at this
      exact this.eventually (gt_mem_nhds (by norm_num))
    have h2 : ∀ᶠ x in 𝓝 (γ 0), x ∉ γ '' Icc (5 / 2) 3 := by
      refine (isCompact_Icc.image_of_continuousOn (hγ.mono (Icc_subset_Icc_left
        (by norm_num)))).isClosed.isOpen_compl.mem_nhds ?_
      rintro ⟨t, ht, he⟩
      have := hinj0 ⟨le_trans (by norm_num) ht.1, ht.2⟩ (left_mem_Icc.2 (by norm_num)) he
      linarith [ht.1]
    filter_upwards [h1, h2] with x hx hx' hxA
    rcases hxA with (⟨s, hs, rfl⟩ | hxU) | h
    · exact ⟨s, hs.1, hlA s ⟨hs.1, by linarith [hs.2]⟩⟩
    · refine absurd ?_ (connectedComponentIn_subset U _ hxU 1 ⟨zero_le_one, le_rfl⟩)
      rw [lineMap_apply_one]
      exact Or.inr (mem_image_of_mem γ (Or.inl ⟨(hψm x).1, hx.le⟩))
    · exact absurd h hx'
  · have h1 : ∀ᶠ x in 𝓝 (γ 3), 11 / 4 < ψ x := by
      have := hψc.tendsto (γ 3)
      rw [hψγ 3 (right_mem_Icc.2 (by norm_num))] at this
      exact this.eventually (lt_mem_nhds (by norm_num))
    have h2 : ∀ᶠ x in 𝓝 (γ 3), x ∉ γ '' Icc 0 (1 / 2) := by
      refine (isCompact_Icc.image_of_continuousOn (hγ.mono (Icc_subset_Icc_right
        (by norm_num)))).isClosed.isOpen_compl.mem_nhds ?_
      rintro ⟨t, ht, he⟩
      have := hinj0 ⟨ht.1, le_trans ht.2 (by norm_num)⟩ (right_mem_Icc.2 (by norm_num)) he
      linarith [ht.2]
    filter_upwards [h1, h2] with x hx hx' hxA
    rcases hxA with (h | hxU) | ⟨s, hs, rfl⟩
    · exact absurd h hx'
    · refine absurd ?_ (connectedComponentIn_subset U _ hxU 1 ⟨zero_le_one, le_rfl⟩)
      rw [lineMap_apply_one]
      exact Or.inr (mem_image_of_mem γ (Or.inr ⟨hx.le, (hψm x).2⟩))
    · exact ⟨3 - s, by linarith [hs.2], hlB s ⟨by linarith [hs.1], hs.2⟩⟩
  · intro x hxA h0 h3 l hl
    have hfix : ∀ t ∈ Icc (0 : ℝ) 3, lineMap (γ t) (r (γ t)) l = γ t := fun t ht => by
      rw [hrγ t ht, lineMap_same_apply]
    rcases hxA with (⟨t, ht, rfl⟩ | hU) | ⟨t, ht, rfl⟩
    · rw [hfix t ⟨ht.1, ht.2.trans (by norm_num)⟩]
      exact ⟨hAV (Or.inl (Or.inl ⟨t, ht, rfl⟩)), hAY _ (Or.inl (Or.inl ⟨t, ht, rfl⟩)), h0, h3⟩
    · have hb := connectedComponentIn_subset U _ hU l hl
      exact ⟨by_contra fun h => hb (Or.inl (Or.inr h)), fun h => hb (Or.inl (Or.inl h)),
        fun h => hb (Or.inr ⟨0, Or.inl ⟨le_rfl, by norm_num⟩, h.symm⟩),
        fun h => hb (Or.inr ⟨3, Or.inr ⟨by norm_num, le_rfl⟩, h.symm⟩)⟩
    · rw [hfix t ⟨le_trans (by norm_num) ht.1, ht.2⟩]
      exact ⟨hAV (Or.inr ⟨t, ht, rfl⟩), hAY _ (Or.inr ⟨t, ht, rfl⟩), h0, h3⟩

/-- **A simple polygon beside an arc in the lifted wall.** -/
theorem exists_wallPolygon (hY : IsClosed Y) (hγ : ContinuousOn γ (Icc 0 3))
    (hinj : ∀ t ∈ Icc (0 : ℝ) 3, ∀ t' ∈ Icc (0 : ℝ) 3, ∀ k : ℤ, γ t = γ t' + deck k → t = t')
    (hoff : ∀ t ∈ Icc (0 : ℝ) 3, γ t ∉ Y)
    (hlA : ∀ t ∈ Icc (0 : ℝ) 1, γ t = γ 0 + t • (γ 1 - γ 0))
    (hlB : ∀ t ∈ Icc (2 : ℝ) 3, γ t = γ 3 + (3 - t) • (γ 2 - γ 3)) :
    ∃ v n, Nonempty (IsWallPolygon Y γ v n) := by
  classical
  have hinj0 : InjOn γ (Icc 0 3) := fun t ht t' ht' h => hinj t ht t' ht' 0 (by simpa using h)
  have hCc : IsCompact (γ '' Icc 0 3) := isCompact_Icc.image_of_continuousOn hγ
  obtain ⟨V, hVo, hCV, hVd⟩ := exists_isOpen_disjoint_deck hCc (by
    rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩ k he
    obtain rfl := hinj t ht t' ht' k he
    simpa [deck] using he)
  obtain ⟨ψ, hψc, hψm, hψγ⟩ := exists_time hγ hinj0
  set r : ℝ × ℝ → ℝ × ℝ := fun x => γ (ψ x)
  have hrc : Continuous r := hγ.comp_continuous hψc hψm
  have hrγ : ∀ t ∈ Icc (0 : ℝ) 3, r (γ t) = γ t := fun t ht => by simp [r, hψγ t ht]
  obtain ⟨A, hjoin, hAV, hAY', hendA, hendB, hseg⟩ :=
    exists_room hY hγ hinj0 hoff hlA hlB hVo hCV hψc hψm hψγ
  obtain ⟨v, n, hv0, hvn, hv⟩ := hjoin.exists_isSimpleChain
  have hAY : ∀ x ∈ A, x ∉ Y := fun x hx => disjoint_left.1 hAY' hx
  have hn : 0 < n := by
    rcases n.eq_zero_or_pos with rfl | h
    · have := hinj0 (left_mem_Icc.2 (by norm_num)) (right_mem_Icc.2 (by norm_num))
        (hv0.symm.trans hvn)
      norm_num at this
    · exact h
  obtain ⟨cA, hcA, hdA⟩ := exists_smul_of_firstEdge (hv.chain 0 hn) (hv.ne 0 hn)
    (by rw [hv0]; exact hendA)
  have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
  obtain ⟨cB, hcB, hdB⟩ := exists_smul_of_firstEdge
    (segment_symm ℝ (v (n - 1)) _ ▸ hv.chain (n - 1) (by omega)) (hv.ne (n - 1) (by omega)).symm
    (by rw [hn1, hvn]; exact hendB)
  rw [hn1] at hdB
  rw [zero_add] at hdA
  -- short first and last pieces
  obtain ⟨uA, ⟨hA0', hA2⟩, uB', ⟨hB2, hB0'⟩, hA1, hB1⟩ := exists_short_times (cA := cA) (cB := cB)
  set uB := (n : ℝ) - 1 + uB'
  have hncast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set sA := cA * smoothTransition uA
  set sB := 3 - cB * (1 - smoothTransition uB')
  have hsA0 : 0 ≤ sA := mul_nonneg hcA.le (smoothTransition.nonneg _)
  have hsB0 : sB ≤ 3 := by
    have := mul_nonneg hcB.le (sub_nonneg.2 (smoothTransition.le_one uB'))
    simp only [sB]; linarith
  have hPA : polyCurve v n uA = γ sA := by
    rw [polyCurve_eq_lineMap hn ⟨by simpa using hA0'.le, by simp; linarith⟩,
      lineMap_apply_module', zero_add, hdA, smul_smul, hlA sA ⟨hsA0, by linarith⟩, hv0]
    simp [sA, mul_comm, add_comm]
  have hPB : polyCurve v n uB = γ sB := by
    rw [polyCurve_eq_lineMap (j := n - 1) (by omega) ⟨by rw [hncast]; simp only [uB]; linarith,
      by rw [hncast]; simp only [uB]; linarith⟩, hn1, hlB sB ⟨by simp only [sB]; linarith, hsB0⟩,
      lineMap_apply_module', hncast]
    simp only [uB, sB, add_sub_cancel_left, sub_sub_cancel]
    rw [mul_comm, mul_smul, ← hdB, hvn]
    module
  have hmem : ∀ u, polyCurve v n u ∈ A := hv.chain.polyCurve_mem hn
  set Hm : ℝ × ℝ → ℝ × ℝ := fun p => lineMap (polyCurve v n p.2) (r (polyCurve v n p.2)) p.1
  have hPc : Continuous (polyCurve v n) := (contDiff_polyCurve v n).continuous
  have hHc : Continuous Hm := by
    simp only [Hm, lineMap_apply_module']
    fun_prop
  have hfix : ∀ t ∈ Icc (0 : ℝ) 3, ∀ u l, polyCurve v n u = γ t → Hm (l, u) = γ t :=
    fun t ht u l h => by simp [Hm, h, hrγ t ht]
  have hγ0 : γ 0 ∈ V := hCV (mem_image_of_mem γ (left_mem_Icc.2 (by norm_num)))
  have hγ3 : γ 3 ∈ V := hCV (mem_image_of_mem γ (right_mem_Icc.2 (by norm_num)))
  have hinjP := hv.injOn_polyCurve
  have havoid : ∀ l ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc uA uB, Hm (l, u) ∈ V ∧ Hm (l, u) ∉ Y ∧
      Hm (l, u) ≠ γ 0 ∧ Hm (l, u) ≠ γ 3 := by
    intro l hl u hu
    have hu' : u ∈ Icc (0 : ℝ) n :=
      ⟨by linarith [hu.1], by simp only [uB] at hu; linarith [hu.2]⟩
    have hne0 : polyCurve v n u ≠ γ 0 := fun h => by
      have := hinjP hu' (left_mem_Icc.2 (by positivity))
        (h.trans (hv0.symm.trans (polyCurve_of_nonpos le_rfl).symm))
      linarith [hu.1]
    have hne3 : polyCurve v n u ≠ γ 3 := fun h => by
      have := hinjP hu' (right_mem_Icc.2 (by positivity))
        (h.trans (hvn.symm.trans (polyCurve_of_le le_rfl).symm))
      simp only [uB] at hu
      linarith [hu.2]
    exact hseg _ (hmem u) hne0 hne3 l hl
  refine ⟨v, n, ⟨{
    pos := hn, first := hv0, last := hvn
    injective := fun u hu u' hu' k h => hinjP hu hu' (by
      obtain rfl := hVd _ (hAV (hmem u)) _ (hAV (hmem u')) k h
      simpa using h)
    avoid := fun u => hAY _ (hmem u)
    cA := cA, cA_pos := hcA, dirA := hdA, cB := cB, cB_pos := hcB, dirB := hdB
    uA := uA, uA_mem := ⟨hA0', hA2⟩
    uB := uB, uB_mem := ⟨by simp only [uB]; linarith, by simp only [uB]; linarith⟩
    small_A := by linarith
    small_B := by simp only [uB, add_sub_cancel_left]; linarith
    homotopy := Hm, continuous_homotopy := hHc
    homotopy_zero := fun u => by simp [Hm]
    fix_A := fun l => by rw [hfix sA ⟨hsA0, by linarith⟩ uA l hPA, hPA]
    fix_B := fun l => by rw [hfix sB ⟨by simp only [sB]; linarith, hsB0⟩ uB l hPB, hPB]
    homotopy_avoid := fun l hl u hu => by
      obtain ⟨hV, hY', h0, h3⟩ := havoid l hl u hu
      refine ⟨hY', fun k => ⟨fun h => h0 ?_, fun h => h3 ?_⟩⟩
      · rw [h, hVd _ hV _ hγ0 k h, deck_zero, add_zero]
      · rw [h, hVd _ hV _ hγ3 k h, deck_zero, add_zero]
    time := fun u => ψ (polyCurve v n u), continuous_time := hψc.comp hPc
    time_mem := fun u hu => by
      obtain ⟨-, -, h0, h3⟩ := havoid 1 (right_mem_Icc.2 zero_le_one) u hu
      have h1 : Hm (1, u) = γ (ψ (polyCurve v n u)) := by simp [Hm, r]
      exact ⟨(hψm _).1.lt_of_ne fun h => h0 (by rw [h1, ← h]),
        (hψm _).2.lt_of_ne fun h => h3 (by rw [h1, h])⟩
    homotopy_one := fun u => by simp [Hm, r]
    time_A := by rw [hPA, hψγ sA ⟨hsA0, by linarith⟩]
    time_B := by
      rw [hPB, hψγ sB ⟨by simp only [sB]; linarith, hsB0⟩]
      simp only [uB, sB, add_sub_cancel_left] }⟩⟩

end Skein.MarkedBridge.NullLoop
