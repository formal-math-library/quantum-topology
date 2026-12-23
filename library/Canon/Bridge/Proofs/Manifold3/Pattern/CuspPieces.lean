/-
The pieces of a lifted rim in a lifted cusp component.
-/
import Canon.Bridge.Proofs.Manifold3.Lifted.ClosedRim
import Canon.Bridge.Proofs.Manifold3.Lifted.CuspRim
import Canon.Bridge.Proofs.Manifold3.Pattern.CuspPlane
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.Cusps
import Mathlib.Analysis.Convex.Contractible
import Canon.Lemmas.Manifold3.Pattern.LevelLines

/-!
# Lifted rim pieces in a lifted cusp component

When a cut meets the cusp part as the cuts of a tower do, a lifted rim in a lifted cusp component
is not compact, as the component is contractible and the rim is essential.  So a lifted surface that
meets the component off the sides does so in a periodic curve, and both of its sides are seen next
to each point of the curve.  When a lifted piece beside it and the component are kept by a
nontrivial element no lifted surface meets a side: an arc across a strip would separate the far
ends of the piece, whose edges it crosses.

## Main definitions

* `Manifold3.Pattern.MeetsCusp`: the surface meets the cusp part as a cut of a tower does.

## Main results

* `Manifold3.Pattern.MeetsCusp.not_isCompact_rim`: no lifted rim is compact.
* `Manifold3.Pattern.MeetsCusp.exists_period`: a periodic curve.
* `Manifold3.Pattern.MeetsCusp.mem_closure_pull_side`: both sides beside it.
* `Manifold3.Pattern.MeetsCusp.forall_not_mem_side`: no arcs.
-/

noncomputable section

open Set Filter Function Topology TopManifold Canon
open scoped Pointwise

namespace Manifold3.Pattern

variable {X W : Type} [TopologicalSpace X] [TopologicalSpace W] {p : W → X}

/-- The surface of the cut meets the lifts of the part `K` of the boundary, with sides `D`, as the
cut of a tower does. -/
structure MeetsCusp (C : TwoSidedCut X) (p : W → X) (K D : Set X) : Prop where
  /-- The space is a manifold. -/
  isManifold : IsTopologicalManifold 3 X
  /-- The surface is a surface. -/
  surface : IsTopologicalManifold 2 C.surface
  /-- The cusp part is closed. -/
  isClosed_cusp : IsClosed K
  /-- It lies in the boundary. -/
  cusp_subset : K ⊆ boundary 3 X
  /-- It holds the sides. -/
  side_subset : D ⊆ K
  /-- It is locally connected. -/
  locallyConnected_cusp : LocallyConnectedSpace K
  /-- So is what the surface has of it, by paths. -/
  locallyPathConnected : LocallyPathConnectedSpace ↥(C.surface ∩ K)
  /-- The surface leaves it only at sides. -/
  rim_frontier : C.surface ∩ K ∩ closure (boundary 3 X \ K) ⊆ D
  /-- A lifted surface meets a lifted component in a connected set. -/
  once : ∀ u v : W, IsPreconnected
    (connectedComponentIn (p ⁻¹' C.surface) u ∩ connectedComponentIn (p ⁻¹' K) v)
  /-- That misses the sides or runs between two of them. -/
  span : ∀ z ∈ p ⁻¹' (C.surface ∩ K),
    Disjoint (connectedComponentIn (p ⁻¹' (C.surface ∩ K)) z) (p ⁻¹' D) ∨
      ∃ a b, connectedComponentIn (p ⁻¹' (C.surface ∩ K)) z ∩ p ⁻¹' D = {a, b} ∧
        connectedComponentIn (p ⁻¹' D) a ≠ connectedComponentIn (p ⁻¹' D) b
  /-- The rim is essential. -/
  rim_essential : ∀ e : C(Circle, ↥(boundary 3 X)), IsEmbedding e →
    (∀ u, (e u : X) ∈ C.surface) → ¬ e.Nullhomotopic

/-- Whole multiples of a nonzero number go beyond every bound on both sides. -/
theorem exists_int_mul_lt_and_lt {m : ℝ} (hm : m ≠ 0) (N : ℝ) :
    (∃ n : ℤ, n * m < -N) ∧ ∃ n : ℤ, N < n * m := by
  obtain ⟨k, hk⟩ := exists_nat_gt (|N| / |m|)
  rw [div_lt_iff₀ (abs_pos.2 hm)] at hk
  have := le_abs_self N
  have := neg_abs_le N
  rcases lt_or_gt_of_ne hm with h | h
  · rw [abs_of_neg h] at hk
    exact ⟨⟨k, by push_cast; linarith⟩, ⟨-k, by push_cast; linarith⟩⟩
  · rw [abs_of_pos h] at hk
    exact ⟨⟨-k, by push_cast; linarith⟩, ⟨k, by push_cast; linarith⟩⟩

namespace MeetsCusp

variable {C : TwoSidedCut X} {K D : Set X} (h : MeetsCusp C p K D) (hp : IsUniversalCover p)
  (w₀ : W) [LocallyPathConnectedSpace W] {w : W}
  (χ : CuspPlane p (connectedComponentIn (p ⁻¹' K) w) D (closure (boundary 3 X \ K)))

omit [LocallyPathConnectedSpace W] in
include h hp in
/-- A lifted component is open in the lifted cusp part. -/
theorem exists_nhds_component {y : W} (hy : y ∈ connectedComponentIn (p ⁻¹' K) w) :
    ∃ O ∈ 𝓝 y, O ∩ p ⁻¹' K ⊆ connectedComponentIn (p ⁻¹' K) w := by
  have := h.locallyConnected_cusp
  have : LocallyConnectedSpace ↥(p ⁻¹' K) :=
    (hp.isCoveringMap.restrictPreimage K).isLocalHomeomorph.locallyConnectedSpace
  have hyK : y ∈ p ⁻¹' K := connectedComponentIn_subset _ _ hy
  obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.1
    (isOpen_connectedComponent (x := (⟨y, hyK⟩ : ↥(p ⁻¹' K))))
  refine ⟨O, hO.mem_nhds ((Set.ext_iff.1 hOeq ⟨y, hyK⟩).2 mem_connectedComponent), fun z hz => ?_⟩
  rw [connectedComponentIn_eq hy, connectedComponentIn_eq_image hyK]
  exact ⟨⟨z, hz.2⟩, (Set.ext_iff.1 hOeq ⟨z, hz.2⟩).1 hz.1, rfl⟩

omit [LocallyPathConnectedSpace W] in
include h hp in
/-- Inside the strip the boundary of the cover is near in the component. -/
theorem exists_nhds_boundary {x : ↥((univ : Set ℝ) ×ˢ χ.levels)}
    (hx : x.1.2 ∈ interior χ.levels) :
    ∃ O ∈ 𝓝 (χ.chart x : W), O ∩ p ⁻¹' boundary 3 X ⊆ connectedComponentIn (p ⁻¹' K) w := by
  obtain ⟨O, hO, hOQ⟩ := h.exists_nhds_component hp (χ.chart x).2
  have hout : p (χ.chart x) ∉ closure (boundary 3 X \ K) :=
    fun hc => ((χ.mem_outer x).1 hc).2 hx
  refine ⟨O ∩ p ⁻¹' (closure (boundary 3 X \ K))ᶜ, inter_mem hO
    ((isClosed_closure.isOpen_compl.preimage hp.isCoveringMap.continuous).mem_nhds hout),
    fun z hz => hOQ ⟨hz.1.1, by_contra fun hzK => hz.1.2 (subset_closure ⟨hz.2, hzK⟩)⟩⟩

omit [LocallyPathConnectedSpace W] in
/-- An element that moves a point of a component into it keeps it. -/
theorem smul_component_eq {c : deckTransformations p} {y : W}
    (hy : y ∈ connectedComponentIn (p ⁻¹' K) w)
    (hc : c • y ∈ connectedComponentIn (p ⁻¹' K) w) :
    c • connectedComponentIn (p ⁻¹' K) w = connectedComponentIn (p ⁻¹' K) w := by
  rw [connectedComponentIn_eq hy,
    deckTransformations.smul_connectedComponentIn (A := K) c (connectedComponentIn_subset (p ⁻¹' K) _ hy),
    ← connectedComponentIn_eq hc, ← connectedComponentIn_eq hy]

omit [LocallyPathConnectedSpace W] in
/-- A curve in the component that an element moves forward, in coordinates. -/
theorem exists_planar_curve {θW : ℝ → W} (hθ : Continuous θW)
    (hQ : ∀ s, θW s ∈ connectedComponentIn (p ⁻¹' K) w) {c : deckTransformations p}
    (hmove : ∀ s, θW (s + 1) = c • θW s) :
    ∃ (θ : ℝ → ℝ × ℝ) (c' : MulAction.stabilizer (deckTransformations p)
        (connectedComponentIn (p ⁻¹' K) w)), c'.1 = c ∧ Continuous θ ∧
      range θ = χ.pull (range θW) ∧ (∀ s, θ (s + 1) = θ s + χ.shift c') ∧
      ∀ s, ∃ hd : θ s ∈ (univ : Set ℝ) ×ˢ χ.levels, (χ.chart ⟨θ s, hd⟩ : W) = θW s := by
  let c' : MulAction.stabilizer (deckTransformations p) (connectedComponentIn (p ⁻¹' K) w) :=
    ⟨c, smul_component_eq (hQ 0) (hmove 0 ▸ hQ _)⟩
  let θ : ℝ → ℝ × ℝ := fun s => (χ.chart.symm ⟨θW s, hQ s⟩).1
  have hθ' : ∀ s, ∃ hd : θ s ∈ (univ : Set ℝ) ×ˢ χ.levels, (χ.chart ⟨θ s, hd⟩ : W) = θW s :=
    fun s => ⟨(χ.chart.symm _).2, congrArg Subtype.val (χ.chart.apply_symm_apply ⟨θW s, hQ s⟩)⟩
  refine ⟨θ, c', rfl, continuous_subtype_val.comp (χ.chart.symm.continuous.comp
    (hθ.subtype_mk _)), Subset.antisymm ?_ ?_, fun s => ?_, hθ'⟩
  · rintro _ ⟨s, rfl⟩
    obtain ⟨hd, he⟩ := hθ' s
    exact ⟨hd, s, he.symm⟩
  · rintro x ⟨hd, s, hs⟩
    refine ⟨s, ?_⟩
    show (χ.chart.symm ⟨θW s, hQ s⟩).1 = x
    rw [show (⟨θW s, hQ s⟩ : ↥(connectedComponentIn (p ⁻¹' K) w)) = χ.chart ⟨x, hd⟩ from
      Subtype.ext hs, χ.chart.symm_apply_apply]
  · obtain ⟨hd, he⟩ := hθ' s
    obtain ⟨hd', he'⟩ := hθ' (s + 1)
    have h1 := χ.smul_chart c' ⟨θ s, hd⟩ ⟨_, χ.add_shift_mem hd c'⟩ rfl
    rw [he] at h1
    exact congrArg Subtype.val (χ.chart.injective (Subtype.ext
      (he'.trans ((hmove s).trans h1.symm))) : (⟨θ (s + 1), hd'⟩ :
        ↥((univ : Set ℝ) ×ˢ χ.levels)) = ⟨θ s + χ.shift c', χ.add_shift_mem hd c'⟩)

include h χ in
/-- **No lifted rim in the component is compact.** -/
theorem not_isCompact_rim [T2Space X] (hp : IsUniversalCover p) {z : W}
    (hz : p z ∈ C.surface ∩ boundary 3 X)
    (hzQ : connectedComponentIn (p ⁻¹' (C.surface ∩ boundary 3 X)) z ⊆
      connectedComponentIn (p ⁻¹' K) w) :
    ¬ IsCompact (connectedComponentIn (p ⁻¹' (C.surface ∩ boundary 3 X)) z) := by
  set Q := connectedComponentIn (p ⁻¹' K) w
  set R := connectedComponentIn (p ⁻¹' (C.surface ∩ boundary 3 X)) z
  refine TwoSidedCut.not_isCompact_component_rim hp h.surface h.rim_essential hz
    (fun c hc hfin => ?_) fun L hL => ?_
  · have hzR : z ∈ R := mem_connectedComponentIn hz
    let c' : MulAction.stabilizer (deckTransformations p) Q :=
      ⟨c, smul_component_eq (hzQ hzR) (hzQ (hc.le (smul_mem_smul_set hzR)))⟩
    obtain ⟨n, hn, hcn⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
    have h0 : χ.shift (1 : MulAction.stabilizer (deckTransformations p) Q) = 0 := by
      have := χ.shift_mul 1 1
      rwa [one_mul, left_eq_add] at this
    have hn' : (n : ℤ) • χ.shift c' = 0 := by
      rw [← χ.shift_zpow, zpow_natCast, show c' ^ n = 1 from Subtype.ext hcn, h0]
    have hshift : χ.shift c' = 0 := (smul_eq_zero.1 hn').resolve_left (by exact_mod_cast hn.ne')
    exact congrArg Subtype.val (χ.shift_injective (hshift.trans h0.symm))
  · -- its loops are null in the contractible component
    let G : C(Circle, Q) := ⟨fun u => ⟨L u, hzQ (hL u)⟩, L.continuous.subtype_mk _⟩
    let i : C(Q, ↥(boundary 3 X)) := ⟨fun y => ⟨p y,
        h.cusp_subset (connectedComponentIn_subset (p ⁻¹' K) w y.2)⟩,
      (hp.isCoveringMap.continuous.comp continuous_subtype_val).subtype_mk _⟩
    have : ContractibleSpace Q := by
      have hI : Convex ℝ χ.levels ∧ χ.levels.Nonempty := by
        rcases χ.levels_cases with hl | hl <;> rw [hl]
        exacts [⟨convex_univ, univ_nonempty⟩, ⟨convex_Icc _ _, nonempty_Icc.2 (by norm_num)⟩]
      have := ((convex_univ (𝕜 := ℝ) (E := ℝ)).prod hI.1).contractibleSpace
        (univ_nonempty.prod hI.2)
      exact χ.chart.symm.contractibleSpace
    exact ((id_nullhomotopic Q).comp_left G).comp_right i

include h hp χ in
/-- **A periodic curve**: a lifted surface in the component off the sides. -/
theorem exists_period [T2Space X] {e : Piece (p w₀) C.surface} {z : W}
    (hzQ : z ∈ connectedComponentIn (p ⁻¹' K) w) (hze : z ∈ hp.pieceSet w₀ e)
    (hmiss : ∀ y ∈ connectedComponentIn (p ⁻¹' K) w ∩ hp.pieceSet w₀ e, p y ∉ D) :
    ∃ (θ : ℝ → ℝ × ℝ) (c : MulAction.stabilizer (deckTransformations p)
        (connectedComponentIn (p ⁻¹' K) w)), Continuous θ ∧
      range θ = χ.pull (hp.pieceSet w₀ e) ∧ (∀ s, θ (s + 1) = θ s + χ.shift c) ∧
      χ.shift c ≠ 0 ∧ (∀ s, (θ s).2 ∈ interior χ.levels) ∧
      ∀ s s' d, θ s = θ s' + χ.shift d → ∃ n : ℤ, s - s' = n := by
  have hJ := TwoSidedCut.inter_pieceSet_eq hp w₀ h.once hzQ hze
  set J := connectedComponentIn (p ⁻¹' (C.surface ∩ K)) z
  have hz : p z ∈ C.surface ∩ K := ⟨hze.1, connectedComponentIn_subset (p ⁻¹' K) w hzQ⟩
  have hrim : connectedComponentIn (p ⁻¹' (C.surface ∩ boundary 3 X)) z = J := by
    refine TwoSidedCut.component_rim_eq hp h.surface h.isClosed_cusp h.cusp_subset hz fun y hy hcl => ?_
    have hy' := hJ.ge hy
    refine hmiss y hy' (h.rim_frontier ⟨⟨hy'.2.1, connectedComponentIn_subset (p ⁻¹' K) w hy'.1⟩,
      map_mem_closure hp.isCoveringMap.continuous hcl fun u hu => ⟨hu.1.2, hu.2⟩⟩)
  have hzb : p z ∈ C.surface ∩ boundary 3 X := ⟨hz.1, h.cusp_subset hz.2⟩
  have hJQ : J ⊆ connectedComponentIn (p ⁻¹' K) w := fun y hy => (hJ.ge hy).1
  obtain ⟨θW, c, hθW, hθ0, hrange, hmove, hinj, hne⟩ := TwoSidedCut.exists_periodic_rim hp h.surface hzb
  rw [hrim] at hrange hne
  have hc : c ≠ 1 := hne (hrim ▸ h.not_isCompact_rim χ hp hzb (hrim ▸ hJQ))
  obtain ⟨θ, c', hc', hθ, hθr, hper, hchart⟩ :=
    exists_planar_curve χ hθW (fun s => hJQ (hrange.le ⟨s, rfl⟩)) hmove
  refine ⟨θ, c', hθ, ?_, hper, χ.shift_ne_zero fun e1 => hc ?_, fun s => ?_, fun s s' d hd => ?_⟩
  · rw [hθr, hrange, ← hJ, χ.pull_inter, χ.pull_self, inter_eq_right.2 (χ.pull_subset _)]
  · rw [← hc', e1]
    rfl
  · obtain ⟨hd, he⟩ := hchart s
    by_contra hint
    refine hmiss (θW s) (hJ.ge (hrange.le ⟨s, rfl⟩)) (he ▸ (χ.mem_side ⟨θ s, hd⟩).2 ?_)
    exact ⟨subset_closure hd.2, hint⟩
  · obtain ⟨h1, he⟩ := hchart s
    obtain ⟨h1', he'⟩ := hchart s'
    have h2 := χ.smul_chart d ⟨θ s', h1'⟩ ⟨θ s, h1⟩ hd
    rw [he, he'] at h2
    exact hinj s s' ((congrArg p h2).trans (d.1.2 _))

include h hp χ in
/-- **Both sides are beside it.** -/
theorem mem_closure_pull_side {e : Piece (p w₀) C.surface}
    {x : ↥((univ : Set ℝ) ×ˢ χ.levels)} (hx : x.1.2 ∈ interior χ.levels)
    (he : (χ.chart x : W) ∈ hp.pieceSet w₀ e) {a : Piece (p w₀) C.surfaceᶜ}
    (ha : C.minus e = a ∨ C.plus e = a) :
    (x : ℝ × ℝ) ∈ closure (χ.pull (hp.pieceSet w₀ a)) := by
  obtain ⟨O, hO, hOQ⟩ := h.exists_nhds_boundary hp χ hx
  refine χ.mem_closure_pull (mem_closure_iff_nhds.2 fun N hN => ?_)
  obtain ⟨y, ⟨hyN, hyO⟩, hya, hyb⟩ := mem_closure_iff_nhds.1 (TwoSidedCut.mem_closure_boundary_side
    h.surface (h.cusp_subset (connectedComponentIn_subset (p ⁻¹' K) w (χ.chart x).2)) he ha)
    (N ∩ O) (inter_mem hN hO)
  exact ⟨y, hyN, hOQ ⟨hyO, hyb⟩, hya⟩

end MeetsCusp

end Manifold3.Pattern

end
