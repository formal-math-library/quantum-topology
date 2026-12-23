/-
The half-space behind a boundary disc of a 3-manifold exhausted by balls.
-/
import Canon.Lemmas.Topology.HalfSpaceCellUnion
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.Double
import Canon.Other.Proofs.Lemmas.Topology.BallExhaustion.Basic
import Canon.Other.Proofs.Lemmas.Topology.BallExhaustion.FlatDisc
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Topology.Compactness.SigmaCompact

/-!
# The half-space behind a boundary disc

In a 3-manifold with boundary exhausted by closed balls, as is the universal cover of a Haken
manifold, the interior together with an open disc of the boundary is a half-space: every compact
part of it lies in a ball, which is a cylinder whose bottom is the disc.

## Main results

* `Manifold3.exists_homeomorph_halfSpace_of_isBallExhausted`.
-/

noncomputable section

open Set Metric Function Topology TopManifold
open Canon (planeDisc)
open scoped unitInterval

namespace Manifold3

/-- The closed unit ball of space. -/
private abbrev Ball3 : Set (EuclideanSpace ℝ (Fin 3)) := closedBall 0 1

variable {Y : Type*} [TopologicalSpace Y]

/-- A point inside an embedded ball is not on the boundary. -/
private theorem notMem_boundary_of_ball {b : Ball3 → Y} (hb : IsEmbedding b) {v : Ball3}
    (hv : ‖v.1‖ < 1) : b v ∉ boundary 3 Y := by
  classical
  rintro ⟨Φ, hΦ, h0⟩
  let β : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun u => if h : u ∈ Ball3 then (Φ (b ⟨u, h⟩)).1 else 0
  let b₀ : EuclideanSpace ℝ (Fin 3) → Y := fun u => if h : u ∈ Ball3 then b ⟨u, h⟩ else b v
  have hb₀ : ContinuousOn b₀ Ball3 := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hb.continuous.congr fun u => by simp only [Set.domRestrict_apply, b₀, u.2, dite_true]
  set O := ball (0 : EuclideanSpace ℝ (Fin 3)) 1 ∩ b₀ ⁻¹' Φ.source
  have hO : IsOpen O :=
    (hb₀.mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball Φ.open_source
  have hO₁ : O ⊆ Ball3 := inter_subset_left.trans ball_subset_closedBall
  have hβ : ∀ u ∈ O, β u = (Φ (b₀ u)).1 := fun u hu => by
    rw [show β u = _ from dif_pos (hO₁ hu), show b₀ u = _ from dif_pos (hO₁ hu)]
  have himg := Canon.isOpen_image_of_continuousOn_injOn hO
    ((continuous_subtype_val.comp_continuousOn
      (Φ.continuousOn.comp (hb₀.mono hO₁) fun u hu => hu.2)).congr hβ)
    fun u hu w hw h => by
      rw [hβ u hu, hβ w hw] at h
      have := Φ.injOn hu.2 hw.2 (Subtype.ext h)
      simp only [b₀, hO₁ hu, hO₁ hw, dite_true] at this
      exact congrArg Subtype.val (hb.injective this)
  have hv' : v.1 ∈ O := ⟨mem_ball_zero_iff.2 hv, by simpa [b₀, v.2] using hΦ⟩
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 himg _ (mem_image_of_mem β hv')
  have hq : β v.1 - EuclideanSpace.single (0 : Fin 3) (r / 2) ∈ β '' O := hsub (by
    rw [mem_ball_iff_norm, sub_sub_cancel_left, norm_neg, PiLp.norm_single, Real.norm_eq_abs,
      abs_of_pos (half_pos hr)]
    linarith)
  obtain ⟨u, hu, hu'⟩ := hq
  have h := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 0) hu'
  have hnn : 0 ≤ (Φ (b₀ u)).1 0 := (Φ (b₀ u)).2
  rw [hβ u hu, hβ _ hv'] at h
  simp [b₀, h0] at h hnn
  linarith

/-- A point of an embedded ball in the interior of its image and off the boundary is inside. -/
private theorem norm_lt_one_of_mem_interior (hY : IsTopologicalManifold 3 Y) {b : Ball3 → Y}
    (hb : IsEmbedding b) {v : Ball3} (hv : b v ∈ interior (range b))
    (hbd : b v ∉ boundary 3 Y) : ‖v.1‖ < 1 := by
  obtain ⟨e, he⟩ := (hY.exists_chart (b v)).resolve_right hbd
  set W := e.target ∩ e.symm ⁻¹' interior (range b)
  have hW : IsOpen W := e.isOpen_inter_preimage_symm isOpen_interior
  let inv : Y → EuclideanSpace ℝ (Fin 3) := Function.extend b Subtype.val 0
  have hinv : ∀ u, inv (b u) = u.1 := hb.injective.extend_apply _ _
  have hinvc : ContinuousOn inv (range b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp hb.toHomeomorph.symm.continuous).congr fun w => ?_
    obtain ⟨w, u, rfl⟩ := w
    exact ((congrArg Subtype.val (hb.toHomeomorph.symm_apply_eq.2 rfl)).trans (hinv u).symm)
  have hopen := Canon.isOpen_image_of_continuousOn_injOn hW
    (hinvc.comp (e.continuousOn_symm.mono inter_subset_left) fun z hz => interior_subset hz.2)
    fun z hz w hw h => by
      obtain ⟨u, hu⟩ := interior_subset hz.2
      obtain ⟨u', hu'⟩ := interior_subset hw.2
      simp only [comp_apply, ← hu, ← hu', hinv] at h
      exact e.symm.injOn hz.1 hw.1 (by rw [← hu, ← hu', Subtype.ext h])
  have hmem : (v : EuclideanSpace ℝ (Fin 3)) ∈ (inv ∘ e.symm) '' W :=
    ⟨e (b v), ⟨e.map_source he, by rwa [mem_preimage, e.left_inv he]⟩,
      by rw [comp_apply, e.left_inv he, hinv]⟩
  rw [← mem_ball_zero_iff, ← interior_closedBall (0 : EuclideanSpace ℝ (Fin 3)) one_ne_zero]
  refine interior_mono ?_ (hopen.interior_eq.symm ▸ hmem)
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨u, hu⟩ := interior_subset hz.2
  rw [comp_apply, ← hu, hinv]
  exact u.2

/-- Every point has a neighbourhood embedded in space. -/
private theorem exists_localEmbedding (hY : IsTopologicalManifold 3 Y) (y : Y) :
    ∃ (O : Set Y) (ψ : Y → EuclideanSpace ℝ (Fin 3)),
      IsOpen O ∧ y ∈ O ∧ ContinuousOn ψ O ∧ InjOn ψ O := by
  rcases hY.exists_chart y with ⟨e, he⟩ | ⟨e, he, -⟩
  · exact ⟨e.source, e, e.open_source, he, e.continuousOn, e.injOn⟩
  · exact ⟨e.source, fun z => (e z).1, e.open_source, he,
      continuous_subtype_val.comp_continuousOn e.continuousOn,
      fun a ha b hb h => e.injOn ha hb (Subtype.ext h)⟩

/-- The model half-space as the part of a cylinder off the rim and the top. -/
private theorem exists_cylinder_model :
    ∃ m : {x : EuclideanSpace ℝ (Fin 2) × ℝ //
        0 ≤ ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ x} → planeDisc × I,
      IsEmbedding m ∧ range m = {q | ‖q.1.1‖ < 1 ∧ q.2 ≠ 1} ∧
        ∀ x, (m x).2 = 0 ↔ x.1.2 = 0 := by
  have hpos : ∀ x : {x : EuclideanSpace ℝ (Fin 2) × ℝ //
      0 ≤ ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ x}, 0 < 1 + x.1.2 :=
    fun x => by linarith [show 0 ≤ x.1.2 from x.2]
  have hlt : ∀ q : {q : planeDisc × I | ‖q.1.1‖ < 1 ∧ q.2 ≠ 1}, 0 < 1 - (q.1.2 : ℝ) := fun q =>
    sub_pos.2 ((q.1.2.2.2).lt_of_ne fun h => q.2.2 (Subtype.ext h))
  let m : {x : EuclideanSpace ℝ (Fin 2) × ℝ //
      0 ≤ ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ x} ≃ₜ
      {q : planeDisc × I | ‖q.1.1‖ < 1 ∧ q.2 ≠ 1} :=
    { toFun := fun x => ⟨(inclusion ball_subset_closedBall (Homeomorph.unitBall x.1.1),
          ⟨x.1.2 / (1 + x.1.2), div_nonneg x.2 (hpos x).le,
            (div_le_one (hpos x)).2 (by linarith)⟩),
          mem_ball_zero_iff.1 (Homeomorph.unitBall x.1.1).2, fun h => by
            have h' : x.1.2 / (1 + x.1.2) = 1 := congrArg Subtype.val h
            rw [div_eq_one_iff_eq (hpos x).ne'] at h'
            linarith⟩
      invFun := fun q => ⟨(Homeomorph.unitBall.symm ⟨q.1.1.1, mem_ball_zero_iff.2 q.2.1⟩,
          (q.1.2 : ℝ) / (1 - q.1.2)), div_nonneg q.1.2.2.1 (hlt q).le⟩
      left_inv := fun x => Subtype.ext (Prod.ext (Homeomorph.unitBall.symm_apply_apply _) (by
          show x.1.2 / (1 + x.1.2) / (1 - x.1.2 / (1 + x.1.2)) = x.1.2
          rw [one_sub_div (hpos x).ne', div_div_div_cancel_right₀ (hpos x).ne',
            add_sub_cancel_right, div_one]))
      right_inv := fun q => Subtype.ext (Prod.ext (Subtype.ext (by
            show ((Homeomorph.unitBall (Homeomorph.unitBall.symm
              ⟨q.1.1.1, mem_ball_zero_iff.2 q.2.1⟩) : ball _ _) : EuclideanSpace ℝ (Fin 2)) = _
            rw [Homeomorph.apply_symm_apply]))
          (Subtype.ext (by
            show (q.1.2 : ℝ) / (1 - q.1.2) / (1 + (q.1.2 : ℝ) / (1 - q.1.2)) = q.1.2
            rw [one_add_div (hlt q).ne', div_div_div_cancel_right₀ (hlt q).ne', sub_add_cancel,
              div_one])))
      continuous_toFun := by
        refine Continuous.subtype_mk (((continuous_inclusion ball_subset_closedBall).comp
          (Homeomorph.unitBall.continuous.comp (continuous_fst.comp continuous_subtype_val))).prodMk
            (Continuous.subtype_mk ?_ _)) _
        exact (continuous_snd.comp continuous_subtype_val).div
          (continuous_const.add (continuous_snd.comp continuous_subtype_val))
          fun x => (hpos x).ne'
      continuous_invFun := by
        refine ((Homeomorph.unitBall.symm.continuous.comp (Continuous.subtype_mk ?_ _)).prodMk
          ?_).subtype_mk _
        · exact continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
        · exact (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).div
            (continuous_const.sub
              (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))
            fun q => (hlt q).ne' }
  refine ⟨Subtype.val ∘ m, IsEmbedding.subtypeVal.comp m.isEmbedding,
    by rw [m.surjective.range_comp, Subtype.range_coe_subtype]; rfl,
    fun x => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact (div_eq_zero_iff.1 (congrArg Subtype.val h)).resolve_right (hpos x).ne'
  · exact Subtype.ext (show x.1.2 / (1 + x.1.2) = 0 by rw [h, zero_div])

/-- **The half-space behind a boundary disc.**  In a 3-manifold exhausted by balls the interior
with an open boundary disc is the product of that disc and a half-line. -/
theorem exists_homeomorph_halfSpace_of_isBallExhausted (hY : IsTopologicalManifold 3 Y)
    (hex : Canon.IsBallExhausted 3 (univ : Set Y)) {d : planeDisc → Y} (hd : IsEmbedding d)
    (hdY : range d ⊆ boundary 3 Y) :
    ∃ v : {x : planeDisc // ‖x.1‖ < 1} × Ici (0 : ℝ) ≃ₜ
        ↥((boundary 3 Y)ᶜ ∪ d '' {x | ‖x.1‖ < 1}),
      ∀ x, (v (x, ⟨0, self_mem_Ici⟩) : Y) = d x.1 := by
  classical
  set V := (boundary 3 Y)ᶜ ∪ d '' {x | ‖x.1‖ < 1} with hV
  have := hY.secondCountableTopology
  have hbd : IsClosed (boundary 3 Y) :=
    isClosed_boundary_of_forall_exists_chart fun x => hY.exists_halfSpace_chart x
  let : ChartedSpace (EuclideanHalfSpace 3) Y :=
    { atlas := range fun x => (hY.exists_halfSpace_chart x).choose
      chartAt := fun x => (hY.exists_halfSpace_chart x).choose
      mem_chart_source := fun x => (hY.exists_halfSpace_chart x).choose_spec
      chart_mem_atlas := fun x => mem_range_self x }
  have := (modelWithCornersEuclideanHalfSpace 3).locallyCompactSpace
  have := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace 3) Y
  have := hY.t2Space
  have : SigmaCompactSpace V := by
    refine isSigmaCompact_iff_sigmaCompactSpace.1 ?_
    rw [hV, union_eq_iUnion]
    refine isSigmaCompact_iUnion _ (Bool.forall_bool.2 ⟨?_, ?_⟩)
    rotate_left
    · have := hbd.isOpen_compl.locallyCompactSpace
      show IsSigmaCompact (boundary 3 Y)ᶜ
      exact isSigmaCompact_iff_sigmaCompactSpace.2 inferInstance
    · refine IsSigmaCompact.image hd.continuous ?_
      have ho : IsOpen {x : planeDisc | ‖x.1‖ < 1} :=
        isOpen_lt continuous_subtype_val.norm continuous_const
      have := ho.locallyCompactSpace
      exact isSigmaCompact_iff_sigmaCompactSpace.2 inferInstance
  set B : Set V := {z | z.1 ∈ boundary 3 Y} with hB
  obtain ⟨m, hm, hmr, hm0⟩ := exists_cylinder_model
  let φ := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ
  -- compact sets lie in cells
  have hcell : ∀ C : Set V, IsCompact C → ∃ g : {x // 0 ≤ φ x} → V,
      IsOpenEmbedding g ∧ (∀ x, g x ∈ B ↔ φ x.1 = 0) ∧ C ⊆ range g := by
    intro C hC
    obtain ⟨C', hC', hsub⟩ := exists_compact_superset
      ((hC.image continuous_subtype_val).union (isCompact_range hd.continuous))
    obtain ⟨b, hb, -, hC'b⟩ := hex C' (subset_univ _) hC'
    have hint : Subtype.val '' C ∪ range d ⊆ interior (range b) :=
      hsub.trans (interior_mono hC'b)
    have hdb : range d ⊆ b '' {u | ‖u.1‖ = 1} := fun y hy => by
      obtain ⟨u, rfl⟩ := interior_subset (hint (Or.inr hy))
      exact ⟨u, (mem_closedBall_zero_iff.1 u.2).antisymm
        (not_lt.1 fun h => notMem_boundary_of_ball hb h (hdY hy)), rfl⟩
    obtain ⟨Hc, hHc, hHr, hH0⟩ := Canon.exists_cylinder_of_disc_in_frontier b d hb hd hdb
    obtain ⟨Θ, hΘ⟩ := Canon.exists_homeomorph_cylinder_closedBall
    set b' := Hc ∘ Θ.symm with hb'def
    have hb' : IsEmbedding b' := hHc.comp Θ.symm.isEmbedding
    have hb'r : range b' = range b := by rw [hb'def, Θ.symm.surjective.range_comp, hHr]
    have hb'q : ∀ q, b' (Θ q) = Hc q := fun q => congrArg Hc (Θ.symm_apply_apply q)
    -- off the rim and the top the cylinder is the part of `V` inside the image
    have hmem : ∀ q : planeDisc × I, (‖q.1.1‖ < 1 ∧ q.2 ≠ 1) ↔
        Hc q ∈ V ∧ Hc q ∈ interior (range b) := by
      intro q
      constructor
      · rintro ⟨h₁, h₂⟩
        by_cases h₀ : q.2 = 0
        · have hq : Hc q = d q.1 := by
            rw [show q = (q.1, 0) from Prod.ext rfl h₀, hH0]
          exact ⟨Or.inr ⟨q.1, h₁, hq.symm⟩, hq ▸ hint (Or.inr (mem_range_self _))⟩
        · have hlt : ‖(Θ q).1‖ < 1 := (mem_closedBall_zero_iff.1 (Θ q).2).lt_of_ne fun h => by
            rcases (hΘ q).1 h with h' | h' | h'
            exacts [h₁.ne h', h₀ h', h₂ h']
          rw [← hb'q, ← hb'r]
          exact ⟨Or.inl (notMem_boundary_of_ball hb' hlt),
            mem_interior_iff_mem_nhds.2 (Canon.mem_nhds_of_ball_image (exists_localEmbedding hY)
              hb' Subset.rfl _ hlt)⟩
      · rintro ⟨hqV, hqi⟩
        rcases hqV with hq | ⟨x, hx, hxq⟩
        · have hlt := norm_lt_one_of_mem_interior hY hb' (v := Θ q)
            (by rwa [hb'r, hb'q]) (by rwa [hb'q])
          refine ⟨(mem_closedBall_zero_iff.1 q.1.2).lt_of_ne fun h => hlt.ne ((hΘ q).2 (Or.inl h)),
            fun h => hlt.ne ((hΘ q).2 (Or.inr (Or.inr h)))⟩
        · have : q = (x, 0) := hHc.injective (hxq.symm.trans (hH0 x).symm)
          exact ⟨by rw [this]; exact hx, by rw [this]; exact zero_ne_one⟩
    have hg : ∀ x, Hc (m x) ∈ V := fun x =>
      ((hmem (m x)).1 (hmr.subset (mem_range_self x))).1
    refine ⟨fun x => ⟨Hc (m x), hg x⟩, ⟨(hHc.comp hm).codRestrict _ _, ?_⟩, fun x => ?_, ?_⟩
    · rw [show range (fun x => (⟨Hc (m x), hg x⟩ : V)) = Subtype.val ⁻¹' interior (range b) from ?_]
      · exact isOpen_interior.preimage continuous_subtype_val
      · ext z
        constructor
        · rintro ⟨x, rfl⟩
          exact ((hmem (m x)).1 (hmr.subset (mem_range_self x))).2
        · intro hz
          obtain ⟨q, hq⟩ := hHr.ge (interior_subset hz)
          obtain ⟨x, hx⟩ := hmr.ge ((hmem q).2 ⟨hq ▸ z.2, hq ▸ hz⟩)
          exact ⟨x, Subtype.ext (by rw [← hq, ← hx])⟩
    · show Hc (m x) ∈ boundary 3 Y ↔ x.1.2 = 0
      rw [← hm0]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · by_contra h₀
        have hx := hmr.subset (mem_range_self x)
        have hlt : ‖(Θ (m x)).1‖ < 1 :=
          (mem_closedBall_zero_iff.1 (Θ (m x)).2).lt_of_ne fun h' => by
            rcases (hΘ _).1 h' with h' | h' | h'
            exacts [hx.1.ne h', h₀ h', hx.2 h']
        exact notMem_boundary_of_ball hb' hlt (by rwa [hb'q])
      · rw [show m x = ((m x).1, 0) from Prod.ext rfl h, hH0]
        exact hdY (mem_range_self _)
    · intro z hz
      have hzi := hint (Or.inl (mem_image_of_mem _ hz))
      obtain ⟨q, hq⟩ := hHr.ge (interior_subset hzi)
      obtain ⟨x, hx⟩ := hmr.ge ((hmem q).2 ⟨hq ▸ z.2, hq ▸ hzi⟩)
      exact ⟨x, Subtype.ext (by rw [← hq, ← hx])⟩
  obtain ⟨e, he⟩ := Canon.exists_homeomorph_halfSpace_of_compact_subset_cell (B := B) hcell
  -- the plane of the half-space is the disc
  have hplane : ∀ u, (e ⟨(u, 0), le_rfl⟩ : Y) ∈ d '' {x | ‖x.1‖ < 1} := fun u =>
    ((e ⟨(u, 0), le_rfl⟩).2).resolve_left fun h =>
      h ((he ⟨(u, 0), le_rfl⟩).2 rfl)
  have hdV : ∀ x : {x : planeDisc // ‖x.1‖ < 1}, d x.1 ∈ V := fun x =>
    Or.inr (mem_image_of_mem d x.2)
  have hback : ∀ x : {x : planeDisc // ‖x.1‖ < 1},
      (⟨((e.symm ⟨d x.1, hdV x⟩).1.1, 0), le_rfl⟩ : {z // 0 ≤ φ z}) = e.symm ⟨d x.1, hdV x⟩ :=
    fun x => Subtype.ext (Prod.ext rfl ((he _).1 (by
      rw [e.apply_symm_apply]; exact hdY (mem_range_self _))).symm)
  let p : EuclideanSpace ℝ (Fin 2) → {x : planeDisc // ‖x.1‖ < 1} := fun u =>
    ⟨hd.toHomeomorph.symm ⟨(e ⟨(u, 0), le_rfl⟩).1, image_subset_range _ _ (hplane u)⟩, by
      obtain ⟨x, hx, hxu⟩ := hplane u
      have : (hd.toHomeomorph.symm ⟨(e ⟨(u, 0), le_rfl⟩).1, image_subset_range _ _ (hplane u)⟩)
          = x := hd.toHomeomorph.symm_apply_eq.2 (Subtype.ext hxu.symm)
      rw [this]
      exact hx⟩
  have hp : ∀ u, d (p u).1 = (e ⟨(u, 0), le_rfl⟩).1 := fun u =>
    congrArg Subtype.val (hd.toHomeomorph.apply_symm_apply _)
  let h : {x : planeDisc // ‖x.1‖ < 1} ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => (e.symm ⟨d x.1, hdV x⟩).1.1
      invFun := p
      left_inv := fun x => Subtype.ext (hd.injective (by
        rw [hp, hback, e.apply_symm_apply]))
      right_inv := fun u => by
        have : (⟨d (p u).1, hdV (p u)⟩ : V) = e ⟨(u, 0), le_rfl⟩ := Subtype.ext (hp u)
        simp only [this, e.symm_apply_apply]
      continuous_toFun := continuous_fst.comp (continuous_subtype_val.comp
        (e.symm.continuous.comp ((hd.continuous.comp continuous_subtype_val).subtype_mk _)))
      continuous_invFun := (hd.toHomeomorph.symm.continuous.comp
        ((continuous_subtype_val.comp (e.continuous.comp
          ((continuous_id.prodMk continuous_const).subtype_mk _))).subtype_mk _)).subtype_mk _ }
  let w : {x : planeDisc // ‖x.1‖ < 1} × Ici (0 : ℝ) ≃ₜ {x // 0 ≤ φ x} :=
    { toFun := fun q => ⟨(h q.1, q.2.1), q.2.2⟩
      invFun := fun z => (h.symm z.1.1, ⟨z.1.2, z.2⟩)
      left_inv := fun q => Prod.ext (h.symm_apply_apply _) rfl
      right_inv := fun z => Subtype.ext (Prod.ext (h.apply_symm_apply _) rfl)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨w.trans e, fun x => ?_⟩
  show (e ⟨((e.symm ⟨d x.1, hdV x⟩).1.1, 0), _⟩).1 = d x.1
  rw [hback, e.apply_symm_apply]

end Manifold3

end
