import Canon.Lemmas.DiscEmbedding.Endgame.DesignComparison
import Canon.Lemmas.DiscEmbedding.Endgame.DesignFilling

/-!
# The flat handle

Seen from the eye in the attaching collar, a filling of the design of the handle and the handle
itself are two closed balls with one design. The design comparison gives a homeomorphism between
them fixed over the rim, hence an embedding of the inner handle into what the filling puts inside
it, equal to the given map on the rim and open on the interior: the flat disc with its normal
bundle.
-/

open Set Metric Function Topology

namespace DiscEmbedding

open BingWhitehead (SolidTorus torusInterior)

open scoped Classical in
/-- The sight of a point from the eye. -/
noncomputable def sight (x : ℂ × ℂ) : Sight :=
  if h : 1 / 4 ≤ ‖x - eye‖ then ⟨inwards eye (1 / 4) x, inwards_mem_closedBall (by norm_num) h⟩
  else ⟨0, mem_closedBall_self zero_le_one⟩

theorem coe_sight {x : ℂ × ℂ} (h : 1 / 4 ≤ ‖x - eye‖) :
    (sight x : ℂ × ℂ) = inwards eye (1 / 4) x := by
  rw [sight, dif_pos h]

theorem ne_eye_of_le {x : ℂ × ℂ} (h : 1 / 4 ≤ ‖x - eye‖) : x ≠ eye := fun he => by
  rw [he, sub_self, norm_zero] at h
  linarith

theorem sight_ne_zero {x : ℂ × ℂ} (h : 1 / 4 ≤ ‖x - eye‖) : (sight x : ℂ × ℂ) ≠ 0 := by
  rw [coe_sight h]
  exact inwards_ne_zero (by norm_num) (ne_eye_of_le h)

theorem outwards_sight {x : ℂ × ℂ} (h : 1 / 4 ≤ ‖x - eye‖) :
    outwards eye (1 / 4) (sight x) = x := by
  rw [coe_sight h, outwards_inwards (by norm_num) (ne_eye_of_le h)]

theorem sight_outwards {y : Sight} (hy : (y : ℂ × ℂ) ≠ 0) :
    sight (outwards eye (1 / 4) y) = y :=
  Subtype.ext (by
    rw [coe_sight (le_norm_outwards_sub (by norm_num) y.2 hy), inwards_outwards (by norm_num) hy])

theorem sight_mem_boundary_iff {x : ℂ × ℂ} (h : 1 / 4 ≤ ‖x - eye‖) :
    sight x ∈ DecompositionSpace.BallToBall.boundary (ℂ × ℂ) ↔ ‖x - eye‖ = 1 / 4 := by
  show ‖(sight x : ℂ × ℂ)‖ = 1 ↔ _
  rw [coe_sight h, norm_inwards (by norm_num), div_eq_one_iff_eq (by linarith), eq_comm]

theorem continuousOn_sight : ContinuousOn sight {x | 1 / 4 ≤ ‖x - eye‖} :=
  Topology.IsInducing.subtypeVal.continuousOn_iff.2
    ((continuousOn_inwards.mono fun _ hx => ne_eye_of_le hx).congr fun _ hx => coe_sight hx)

theorem injOn_sight : InjOn sight {x | 1 / 4 ≤ ‖x - eye‖} := fun x hx y hy h => by
  rw [← outwards_sight hx, h, outwards_sight hy]

namespace DesignFilling

variable {T : LevelTori ℂ (SolidTorus ℂ)} (F : DesignFilling T)

/-- A gap with the edge of its hole in the ball. -/
def discGap : HoleIndex T → Set Sight
  | none => outsideImage eye (1 / 4) (F.filled none)
  | some k => sighted (F.filled (some k))

variable (hroot : ∀ j, range (T.chart [] j) ⊆ torusInterior ℂ)
include hroot

theorem eye_notMem_filled (k : HoleIndex T) : eye ∉ F.filled k := fun h =>
  ne_eye_of_le (F.lt_norm_sub_eye_filled hroot h).le rfl

theorem mem_discGap_iff {k : HoleIndex T} {y : Sight} (hy : (y : ℂ × ℂ) ≠ 0) :
    y ∈ F.discGap k ↔ outwards eye (1 / 4) y ∈ F.filled k := by
  rcases k with _ | k
  · exact ⟨fun h => h.resolve_left hy, Or.inr⟩
  · exact ⟨fun h => (outwards_of_mem_sighted (F.eye_notMem_filled hroot _) h).2,
      mem_sighted_of_outwards hy⟩

theorem isClosed_discGap : ∀ k, IsClosed (F.discGap k)
  | none => isClosed_outsideImage (F.isClosed_filled hroot none)
  | some k => isClosed_sighted (F.isCompact_filled hroot k) (F.eye_notMem_filled hroot _)

theorem eq_of_mem_filled {k l : HoleIndex T} {x : ℂ × ℂ} (hk : x ∈ F.filled k)
    (hl : x ∈ F.filled l) : k = l := by
  by_contra hkl
  rcases hk with hk | ⟨z, ⟨hzk, hz⟩, rfl⟩
  · rcases hl with hl | ⟨z, ⟨-, hz⟩, rfl⟩
    · exact disjoint_left.1 (F.pairwise_disjoint_gap hkl) hk hl
    · exact F.notMem_gap hz hk
  · rcases hl with hl | ⟨z', ⟨hzl, hz'⟩, he⟩
    · exact F.notMem_gap hz hl
    · rw [F.injOn hz' hz he] at hzl
      exact disjoint_left.1 (pairwise_disjoint_worldHole hroot hkl) hzk hzl

omit hroot in
theorem apply_mem_filled_iff {k : HoleIndex T} {z : ℂ × ℂ} (hz : z ∈ handleDesign T) :
    F.toFun z ∈ F.filled k ↔ z ∈ worldHole T k := by
  refine ⟨?_, fun h => Or.inr ⟨z, ⟨h, hz⟩, rfl⟩⟩
  rintro (h | ⟨z', ⟨hk, hz'⟩, he⟩)
  · exact absurd h (F.notMem_gap hz)
  · rwa [F.injOn hz' hz he] at hk

theorem le_norm_apply_sub_eye {z : ℂ × ℂ} (hz : z ∈ handleDesign T) (h : 1 / 4 ≤ ‖z - eye‖) :
    1 / 4 ≤ ‖F.toFun z - eye‖ := by
  by_contra hc
  push Not at hc
  rw [F.eq_of_near hroot hz hc.le] at hc
  linarith

/-- The handle and the filling, seen in the ball, are homeomorphic, the same over the rim. -/
theorem exists_sight_homeomorph :
    ∃ h : Sight ≃ₜ Sight, ∀ z ∈ rim, z ∈ handleDesign T → h (sight (F.toFun z)) = sight z := by
  classical
  set D : Set (ℂ × ℂ) := handleDesign T ∩ {x | 1 / 4 ≤ ‖x - eye‖} with hD
  have hDc : IsCompact D := (isCompact_handleDesign hroot).inter_right
    (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  have : CompactSpace D := isCompact_iff_compactSpace.1 hDc
  have hfar : ∀ z : D, 1 / 4 ≤ ‖F.toFun z - eye‖ := fun z =>
    F.le_norm_apply_sub_eye hroot z.2.1 z.2.2
  let ψ : D → Sight := fun z => sight (F.toFun z)
  let φ₀ : D → Sight := fun z => sight z
  have hψc : Continuous ψ := continuousOn_sight.comp_continuous
    ((F.continuousOn.mono inter_subset_left).domRestrict) hfar
  have hψi : Injective ψ := fun z z' h =>
    Subtype.ext (F.injOn z.2.1 z'.2.1 (injOn_sight (hfar z) (hfar z') h))
  have hemb := (hψc.isClosedEmbedding hψi).isEmbedding
  let e : D ≃ₜ range ψ := hemb.toHomeomorph
  have he : ∀ z, (e z : Sight) = ψ z := fun z => rfl
  set φ : range ψ → Sight := φ₀ ∘ e.symm with hφ
  have hφ₀c : Continuous φ₀ := continuousOn_sight.comp_continuous continuous_subtype_val
    fun z => z.2.2
  have hφ₀i : Injective φ₀ := fun z z' h => Subtype.ext (injOn_sight z.2.2 z'.2.2 h)
  have hsphere : ∀ z : D, ψ z ∈ DecompositionSpace.BallToBall.boundary (ℂ × ℂ) ↔
      φ₀ z ∈ DecompositionSpace.BallToBall.boundary (ℂ × ℂ) := by
    intro z
    show sight _ ∈ _ ↔ sight _ ∈ _
    rw [sight_mem_boundary_iff (hfar z), sight_mem_boundary_iff z.2.2]
    constructor <;> intro h
    · rwa [F.eq_of_near hroot z.2.1 h.le] at h
    · rwa [F.eqOn_collar (mem_collar_of_near h.le)]
  have hcov : ∀ y : Sight, y ∉ range ψ → ∃ k, y ∈ F.discGap k := by
    intro y hy
    by_cases hy0 : (y : ℂ × ℂ) = 0
    · exact ⟨none, Or.inl hy0⟩
    have hout := le_norm_outwards_sub (c := eye) (by norm_num : (0 : ℝ) < 1 / 4) y.2 hy0
    by_cases hx : outwards eye (1 / 4) y ∈ F.toFun '' handleDesign T
    · obtain ⟨z, hz, hzy⟩ := hx
      refine absurd ⟨⟨z, hz, ?_⟩, ?_⟩ hy
      · by_contra hc
        simp only [mem_ofPred_eq, not_le] at hc
        rw [← hzy, F.eqOn_collar (mem_collar_of_near hc.le)] at hout
        exact absurd hout (not_le.2 hc)
      · show sight (F.toFun z) = y
        rw [hzy, sight_outwards hy0]
    · obtain ⟨k, hk⟩ := mem_iUnion.1 (F.compl_image.subset hx)
      exact ⟨k, (F.mem_discGap_iff hroot hy0).2 (Or.inl hk)⟩
  have hcov' : ∀ y : Sight, y ∉ range φ → ∃ k, y ∈ discHole T k := by
    intro y hy
    by_cases hy0 : (y : ℂ × ℂ) = 0
    · exact ⟨none, Or.inl hy0⟩
    by_cases hx : outwards eye (1 / 4) y ∈ handleDesign T
    · refine absurd ⟨e ⟨_, hx, le_norm_outwards_sub (by norm_num) y.2 hy0⟩, ?_⟩ hy
      show sight _ = y
      rw [e.symm_apply_apply, sight_outwards hy0]
    · obtain ⟨k, hk⟩ := exists_worldHole hx
      exact ⟨k, (DiscEmbedding.mem_discHole_iff hroot hy0).2 hk⟩
  have hmatch : ∀ k (z : D), ψ z ∈ F.discGap k ↔ φ₀ z ∈ discHole T k := by
    intro k z
    rw [F.mem_discGap_iff hroot (sight_ne_zero (hfar z)),
      DiscEmbedding.mem_discHole_iff hroot (sight_ne_zero z.2.2)]
    show outwards eye _ (sight _) ∈ _ ↔ outwards eye _ (sight _) ∈ _
    rw [outwards_sight (hfar z), outwards_sight z.2.2]
    exact F.apply_mem_filled_iff z.2.1
  set K : Set Sight := DecompositionSpace.BallToBall.boundary (ℂ × ℂ) ∪ sighted rim with hK
  have hrim : ∀ x ∈ rim, 1 / 4 < ‖x - eye‖ := fun x hx =>
    quarter_lt_norm_sub_eye (by linarith [(mem_innerHandle hx.1).1])
  have hKh : ∀ k, Disjoint K (discHole T k) := by
    intro k
    rw [disjoint_left]
    intro y hy hyk
    by_cases hy0 : (y : ℂ × ℂ) = 0
    · rcases hy with hy | hy
      · have : ‖(y : ℂ × ℂ)‖ = 1 := hy
        rw [hy0, norm_zero] at this
        exact zero_ne_one this
      · exact (outwards_of_mem_sighted (fun h => ne_eye_of_le (hrim _ h).le rfl) hy).1 hy0
    have hx := (DiscEmbedding.mem_discHole_iff hroot hy0).1 hyk
    rcases hy with hy | hy
    · exact (DiscEmbedding.lt_norm_sub_eye hroot hx).ne'
        ((norm_outwards_sub_eq_iff (by norm_num) hy0).2 hy)
    obtain ⟨hi, hr⟩ :=
      (outwards_of_mem_sighted (fun h => ne_eye_of_le (hrim _ h).le rfl) hy).2
    generalize outwards eye (1 / 4) (y : ℂ × ℂ) = x at hx hi hr
    obtain ⟨ha, hb⟩ := mem_innerHandle hi
    rcases k with _ | _ | k
    · exact hx ⟨mem_ball_zero_iff.2 (by linarith), mem_ball_zero_iff.2 (by linarith)⟩
    · rcases hr with h | h | h <;>
        linarith [mem_closedBall_zero_iff.1 hx.1, mem_closedBall_zero_iff.1 hx.2]
    · obtain ⟨p, hp, rfl⟩ := hx
      have h' : ‖(polar p).1‖ < 1 ∧ 1 / 4 < ‖(polar p).2‖ ∧ ‖(polar p).2‖ < 3 / 4 :=
        polarPartial.map_source (levelHole_subset_source hroot k hp)
      rcases hr with h | h | h
      · linarith [h'.1]
      · exact norm_polar_snd_ne hp h
      · linarith [h'.2.1, h.2]
  have hKclosed : IsClosed K := DecompositionSpace.BallToBall.isClosed_boundary.union
    (isClosed_sighted isCompact_rim fun h => ne_eye_of_le (hrim _ h).le rfl)
  have hnullgap : ∀ δ > (0 : ℝ), {k | δ ≤ diam (F.discGap k)}.Finite := fun δ hδ => by
    refine (((finite_big_sighted (fun k => (F.isCompact_filled hroot k).isBounded)
      (fun k x hx => (F.lt_norm_sub_eye_filled hroot hx).le)
      (fun _ h => F.finite_big_filled hroot h) hδ).image some).union (finite_singleton none)).subset
      ?_
    rintro (_ | k) hk
    · exact Or.inr rfl
    · exact Or.inl ⟨k, hk, rfl⟩
  have hgapd : Pairwise fun k l => Disjoint (F.discGap k) (F.discGap l) := by
    intro k l hkl
    refine disjoint_left.2 fun y hk hl => ?_
    by_cases hy : (y : ℂ × ℂ) = 0
    · have hnone : ∀ m, y ∈ F.discGap m → m = none := by
        rintro (_ | m) hm
        · rfl
        · exact absurd hy (outwards_of_mem_sighted (F.eye_notMem_filled hroot _) hm).1
      exact hkl ((hnone k hk).trans (hnone l hl).symm)
    · exact hkl (F.eq_of_mem_filled hroot ((F.mem_discGap_iff hroot hy).1 hk)
        ((F.mem_discGap_iff hroot hy).1 hl))
  have hbdS : DecompositionSpace.BallToBall.boundary (ℂ × ℂ) ⊆ range ψ := by
    intro y hy
    have hy0 : (y : ℂ × ℂ) ≠ 0 := fun h => by
      have : ‖(y : ℂ × ℂ)‖ = 1 := hy
      rw [h, norm_zero] at this
      exact zero_ne_one this
    have hx := (norm_outwards_sub_eq_iff (c := eye) (by norm_num : (0 : ℝ) < 1 / 4) hy0).2 hy
    refine ⟨⟨_, collar_subset hroot (mem_collar_of_near hx.le), hx.ge⟩, ?_⟩
    show sight (F.toFun _) = y
    rw [F.eqOn_collar (mem_collar_of_near hx.le)]
    exact sight_outwards hy0
  have hmeet : ∀ k, (F.discGap k ∩ range ψ).Nonempty := by
    intro k
    obtain ⟨x, hxk, hfx, hxc⟩ := edge_worldHole hroot k
    have hxD : x ∈ handleDesign T := by
      refine (closure_minimal (fun w hw => by_contra fun hn => ?_)
        (isClosed_handleDesign hroot)) hxc
      obtain ⟨l, hl⟩ := exists_worldHole hn
      exact hw (subset_closure (mem_iUnion.2 ⟨l, hl⟩))
    refine ⟨ψ ⟨x, hxD, hfx.le⟩, (hmatch k _).2 ?_, mem_range_self _⟩
    refine (DiscEmbedding.mem_discHole_iff hroot (sight_ne_zero hfx.le)).2 ?_
    show outwards eye _ (sight x) ∈ _
    rwa [outwards_sight hfx.le]
  obtain ⟨h, hh⟩ := exists_homeomorph_of_design (Homeomorph.refl Sight) (Homeomorph.refl Sight)
    (DS := range ψ) (isCompact_range hψc).isClosed (φ := φ) (hφ₀c.comp e.symm.continuous)
    (hφ₀i.comp e.symm.injective) hbdS
    (fun y => by
      obtain ⟨z, rfl⟩ := e.surjective y
      simpa [hφ, he] using hsphere z)
    (F.isClosed_discGap hroot) (isCompact_discHole hroot) hgapd
    (pairwise_disjoint_discHole hroot) hnullgap (fun _ hδ => finite_big_discHole hroot hδ)
    hcov hcov'
    (fun k y => by
      obtain ⟨z, rfl⟩ := e.surjective y
      simpa [hφ, he] using hmatch k z)
    hmeet (shrinksInNullFamilies_discHole hroot) (edge_discHole hroot) hKclosed
    subset_union_left hKh
  refine ⟨h, fun z hz hzD => ?_⟩
  have h' := hh (e ⟨z, hzD, (hrim z hz).le⟩) (by
    rw [hφ, comp_apply, e.symm_apply_apply]
    exact Or.inr ⟨z, hz, (coe_sight (hrim z hz).le).symm⟩)
  rwa [hφ, comp_apply, e.symm_apply_apply, he] at h'

/-- **The flat handle.** A filling of the design gives an embedding of the inner handle into what
it puts inside, equal to it on the rim and open on the interior. -/
theorem exists_flatHandle : ∃ g : ℂ × ℂ → ℂ × ℂ, ContinuousOn g innerHandle ∧
    InjOn g innerHandle ∧ EqOn g F.toFun rim ∧ MapsTo g innerHandle F.inside ∧
      ∀ U ⊆ innerInterior, IsOpen U → IsOpen (g '' U) := by
  obtain ⟨h, hh⟩ := F.exists_sight_homeomorph hroot
  have hfar : ∀ x ∈ innerHandle, 1 / 4 < ‖x - eye‖ := fun x hx =>
    quarter_lt_norm_sub_eye (by linarith [(mem_innerHandle hx).1])
  have hrimD : rim ⊆ handleDesign T := fun x hx => by
    obtain ⟨ha, hb⟩ := mem_innerHandle hx.1
    rcases hx.2 with h | h | h
    · exact mem_handleDesign hroot (by linarith) (by linarith) (Or.inl h.ge)
    · exact mem_handleDesign_of_side ha h
    · exact mem_handleDesign hroot (by linarith) (by linarith)
        (Or.inr (Or.inr ⟨by linarith [h.1], by linarith [h.2]⟩))
  set P : ℂ × ℂ → Sight := fun x => h.symm (sight x) with hP
  have hPc : ContinuousOn P innerHandle :=
    h.symm.continuous.comp_continuousOn (continuousOn_sight.mono fun x hx => (hfar x hx).le)
  have hPi : InjOn P innerHandle := fun x hx y hy hxy =>
    injOn_sight (hfar x hx).le (hfar y hy).le (h.symm.injective hxy)
  have hPrim : ∀ z ∈ rim, P z = sight (F.toFun z) := fun z hz => by
    rw [hP]
    show h.symm (sight z) = _
    rw [← hh z hz (hrimD hz), h.symm_apply_apply]
  have hrimfar : ∀ z ∈ rim, 1 / 4 ≤ ‖F.toFun z - eye‖ := fun z hz =>
    F.le_norm_apply_sub_eye hroot (hrimD hz) (hfar z hz.1).le
  set Jin : Set Sight := sighted F.inside with hJin
  set Jout : Set Sight := outsideImage eye (1 / 4) F.outside with hJout
  have heye : eye ∉ F.inside := fun h => ne_eye_of_le (F.lt_norm_sub_eye_inside hroot h).le rfl
  have hJcov : ∀ y : Sight, y ∈ Jin ∨ y ∈ Jout := by
    intro y
    by_cases hy : (y : ℂ × ℂ) = 0
    · exact Or.inr (Or.inl hy)
    by_cases hx : outwards eye (1 / 4) y ∈ F.toFun '' handleDesign T
    · obtain ⟨z, hz, hzy⟩ := hx
      by_cases hzi : z ∈ innerInterior
      · exact Or.inl (mem_sighted_of_outwards hy
          (hzy ▸ Or.inl ⟨z, ⟨hz, innerInterior_subset hzi⟩, rfl⟩))
      · exact Or.inr (Or.inr (hzy ▸ Or.inl (Or.inl ⟨z, ⟨hz, hzi⟩, rfl⟩)))
    · obtain ⟨_ | k, hk⟩ := mem_iUnion.1 (F.compl_image.subset hx)
      · exact Or.inr (Or.inr (Or.inr hk))
      by_cases hki : worldHole T (some k) ⊆ innerInterior
      · exact Or.inl (mem_sighted_of_outwards hy (Or.inr (mem_iUnion.2 ⟨⟨k, hki⟩, hk⟩)))
      · exact Or.inr (Or.inr (Or.inl (Or.inr (mem_iUnion.2 ⟨⟨k, hki⟩, hk⟩))))
  have hJmeet : ∀ y ∈ Jin, y ∈ Jout → ∃ z ∈ innerHandle, z ∉ innerInterior ∧ P z = y := by
    intro y hy hy'
    obtain ⟨hy0, hin⟩ := outwards_of_mem_sighted heye hy
    have hout := hy'.resolve_left hy0
    rcases hin with ⟨z, ⟨hz, hzi⟩, hze⟩ | hin
    · rcases hout with (⟨z', ⟨hz', hz'i⟩, hze'⟩ | hout) | hout
      · rw [F.injOn hz' hz (hze'.trans hze.symm)] at hz'i
        refine ⟨z, hzi, hz'i, ?_⟩
        rw [hPrim z (mem_rim_of_notMem_innerInterior hzi hz'i), hze, sight_outwards hy0]
      · obtain ⟨l, hl⟩ := mem_iUnion.1 hout
        exact absurd (hze ▸ hl) (F.notMem_gap hz)
      · exact absurd (hze ▸ hout) (F.notMem_gap hz)
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hin
      rcases hout with (⟨z', ⟨hz', -⟩, hze'⟩ | hout) | hout
      · exact absurd (hze' ▸ hk) (F.notMem_gap hz')
      · obtain ⟨l, hl⟩ := mem_iUnion.1 hout
        refine absurd hl (disjoint_left.1 (F.pairwise_disjoint_gap ?_) hk)
        exact fun h => l.2 (Option.some_injective _ h ▸ k.2)
      · exact absurd hout (disjoint_left.1 (F.pairwise_disjoint_gap (Option.some_ne_none _)) hk)
  have hmem : ∀ x ∈ innerHandle, P x ∈ Jin := by
    intro x hx
    by_cases hxi : x ∈ innerInterior
    · by_contra hxJ
      obtain ⟨_, ⟨w, hw, rfl⟩, h1, h2⟩ := isPreconnected_closed_iff.1
        ((((convex_ball (0 : ℂ) 1).prod (convex_ball (0 : ℂ) (3 / 8))).isPreconnected).image P
          (hPc.mono innerInterior_subset))
        Jin Jout (isClosed_sighted (F.isCompact_inside hroot) heye)
        (isClosed_outsideImage (F.isClosed_outside hroot))
        (fun y _ => hJcov y)
        (by
          have hw : (((7 / 8 : ℝ) : ℂ), (0 : ℂ)) ∈ innerInterior :=
            ⟨mem_ball_zero_iff.2 (by rw [Complex.norm_real]; norm_num),
              mem_ball_zero_iff.2 (by norm_num)⟩
          have hwr : (((7 / 8 : ℝ) : ℂ), (0 : ℂ)) ∈ rim :=
            ⟨innerInterior_subset hw, Or.inr (Or.inr
              ⟨by rw [Complex.norm_real]; norm_num, by norm_num⟩)⟩
          refine ⟨_, mem_image_of_mem P hw, ?_⟩
          rw [hPrim _ hwr]
          refine mem_sighted_of_outwards (sight_ne_zero (hrimfar _ hwr)) ?_
          rw [outwards_sight (hrimfar _ hwr)]
          exact Or.inl ⟨_, ⟨hrimD hwr, hwr.1⟩, rfl⟩)
        ⟨P x, mem_image_of_mem P hxi, (hJcov _).resolve_left hxJ⟩
      obtain ⟨z, hz, hzi, hze⟩ := hJmeet _ h1 h2
      exact hzi (hPi hz (innerInterior_subset hw) hze ▸ hw)
    · have hxr := mem_rim_of_notMem_innerInterior hx hxi
      rw [hPrim x hxr]
      refine mem_sighted_of_outwards (sight_ne_zero (hrimfar x hxr)) ?_
      rw [outwards_sight (hrimfar x hxr)]
      exact Or.inl ⟨x, ⟨hrimD hxr, hx⟩, rfl⟩
  have hsrc : ∀ y ∈ Jin, y ∈ (outwardsPartial (c := eye) (by norm_num : (0 : ℝ) < 1 / 4)).source :=
    fun y hy => by
      obtain ⟨hy0, hin⟩ := outwards_of_mem_sighted heye hy
      refine ⟨mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 y.2) fun h1 => ?_),
        hy0⟩
      exact (F.lt_norm_sub_eye_inside hroot hin).ne'
        ((norm_outwards_sub_eq_iff (by norm_num) hy0).2 h1)
  set e := outwardsPartial (c := eye) (by norm_num : (0 : ℝ) < 1 / 4) with he
  refine ⟨fun x => e (P x), e.continuousOn.comp hPc fun x hx => hsrc _ (hmem x hx),
    e.injOn.comp hPi fun x hx => hsrc _ (hmem x hx), fun z hz => ?_,
    fun x hx => (outwards_of_mem_sighted heye (hmem x hx)).2, fun U hU hUo => ?_⟩
  · show outwards eye (1 / 4) (P z) = F.toFun z
    rw [hPrim z hz, outwards_sight (hrimfar z hz)]
  · have hUt : U ⊆ e.target := fun x hx => hfar x (innerInterior_subset (hU hx))
    have hopen : IsOpen (h.symm '' (e.symm '' U)) :=
      h.symm.isOpenMap _ (e.isOpen_image_symm_of_subset_target hUo hUt)
    have himage : (fun x => e (P x)) '' U = e '' (h.symm '' (e.symm '' U)) := by
      simp only [image_image]
      refine image_congr fun x hx => congrArg e (congrArg h.symm (Subtype.ext ?_))
      have hx' : 1 / 4 < ‖x - eye‖ := hUt hx
      show (sight x : ℂ × ℂ) = inwards eye (1 / 4) _
      rw [coe_sight hx'.le, if_pos hx'.le]
    rw [himage]
    refine e.isOpen_image_of_subset_source hopen ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hx' : 1 / 4 < ‖x - eye‖ := hUt hx
    have hsx : e.symm x = sight x := Subtype.ext (by
      show inwards eye (1 / 4) _ = (sight x : ℂ × ℂ)
      rw [coe_sight hx'.le, if_pos hx'.le])
    rw [hsx]
    exact hsrc _ (hmem x (innerInterior_subset (hU hx)))

end DesignFilling

end DiscEmbedding
