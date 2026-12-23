/-
What the band about a disc leaves of a manifold.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.PushOff
import Canon.Manifold3.Hierarchy.Proofs.First.CutPieces
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.StageCut
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.PieceGroups
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The band about a disc

A collared surface in a 3-manifold leaves, outside its open band, a space whose boundary is the
old one there and the two sides of the band.  When the surface is a disc with its rim in the
boundary, a side with a short collar of the rim is an open plane in the new boundary, so the sides
have push neighbourhoods, and so do old sets off the closed band.  Discs retreat into what is
left, and it is irreducible if the manifold is.

## Main definitions

* `LowDimensionalTopology.Tower.cutOff`: what the open band leaves.
* `LowDimensionalTopology.Tower.bandSide`: one side of the band.

## Main results

* `LowDimensionalTopology.Tower.mem_manifoldBoundary_cutOff`: its boundary.
* `LowDimensionalTopology.Tower.hasPushNhds_bandSide`, `LowDimensionalTopology.Tower.hasPushNhds_cutOff`.
* `LowDimensionalTopology.Tower.discsRetreat_cutOff`, `LowDimensionalTopology.Tower.isIrreducible_cutOff`.
-/

open Set Metric Topology Function
open Canon Canon.Chartwise

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The closed unit disc of the plane has push neighbourhoods. -/
theorem hasPushNhds_closedBall : HasPushNhds (closedBall (0 : ℂ) 1) := by
  intro O hO hsub
  obtain ⟨δ, hδ, hδO⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hO hsub
  rw [thickening_closedBall hδ zero_le_one] at hδO
  have hne : (ball (0 : ℂ) (δ + 1)).Nonempty := nonempty_ball.2 (by linarith)
  have := (convex_ball (0 : ℂ) (δ + 1)).contractibleSpace hne
  refine ⟨ball 0 (δ + 1), isOpen_ball, closedBall_subset_ball (by linarith), hδO,
    (inferInstance : SimplyConnectedSpace (ball (0 : ℂ) (δ + 1))), ?_⟩
  have himg : ball (0 : ℂ) (δ + 1) \ closedBall 0 1 =
      (fun q : ℝ × ℂ => q.1 • q.2) '' (Ioo 1 (δ + 1) ×ˢ sphere (0 : ℂ) 1) := by
    ext z
    simp only [Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le, mem_image,
      mem_prod, mem_Ioo, mem_sphere_zero_iff_norm, Prod.exists]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨‖z‖, ‖z‖⁻¹ • z, ⟨⟨h2, h1⟩, norm_smul_inv_norm (norm_pos_iff.1 (by linarith))⟩,
        smul_inv_smul₀ (by linarith : ‖z‖ ≠ 0) z⟩
    · rintro ⟨a, u, ⟨⟨h1, h2⟩, hu⟩, rfl⟩
      rw [norm_smul, hu, mul_one, Real.norm_of_nonneg (by linarith)]
      exact ⟨h2, h1⟩
  rw [himg]
  exact (((convex_Ioo _ _).isPathConnected (nonempty_Ioo.2 (by linarith))).prod
    (isPathConnected_sphere (by simp [Complex.rank_real_complex]) _ zero_le_one)).image
    continuous_smul

variable {M : Type} [TopologicalSpace M] (C : TwoSidedCut M)

/-- What the open band leaves. -/
def cutOff : Set M := (C.collar '' (univ ×ˢ Ioo (-1) 1))ᶜ

/-- The side of the band at the height `σ`. -/
def bandSide (σ : ℝ) : Set M := C.collar '' (univ ×ˢ {σ})

/-- The closed band. -/
def closedBand : Set M := C.collar '' (univ ×ˢ Icc (-1) 1)

theorem isCompact_closedBand : IsCompact (closedBand C) :=
  have := isCompact_iff_compactSpace.1 C.isCompact
  (isCompact_univ.prod isCompact_Icc).image C.isOpenEmbedding.continuous

theorem isClosed_closedBand [T2Space M] : IsClosed (closedBand C) :=
  (isCompact_closedBand C).isClosed

theorem collar_mem_cutOff_iff {s : C.surface} {t : ℝ} :
    C.collar (s, t) ∈ cutOff C ↔ 1 ≤ |t| := by
  rw [cutOff, mem_compl_iff, C.isOpenEmbedding.injective.mem_set_image]
  simp [le_abs', imp_iff_not_or]

theorem compl_closedBand_subset : (closedBand C)ᶜ ⊆ cutOff C :=
  compl_subset_compl.2 (image_mono (prod_mono subset_rfl Ioo_subset_Icc_self))

/-- The closed band meets what is left in the sides. -/
theorem closedBand_inter_cutOff :
    closedBand C ∩ cutOff C = bandSide C 1 ∪ bandSide C (-1) := by
  ext z
  constructor
  · rintro ⟨⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩, hz⟩
    rw [collar_mem_cutOff_iff, le_abs'] at hz
    rcases hz with h | h
    · exact Or.inr ⟨(s, t), ⟨trivial, le_antisymm h ht.1⟩, rfl⟩
    · exact Or.inl ⟨(s, t), ⟨trivial, le_antisymm ht.2 h⟩, rfl⟩
  · rintro (⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩ | ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩) <;>
      rw [mem_singleton_iff] at ht <;> subst ht <;>
      exact ⟨⟨(s, _), ⟨trivial, by norm_num⟩, rfl⟩, (collar_mem_cutOff_iff C).2 (by norm_num)⟩

/-- The lines of the collar keep to the boundary or to the interior. -/
theorem collar_mem_boundary_iff {s : C.surface} {t : ℝ} :
    C.collar (s, t) ∈ manifoldBoundary 3 M ↔ (s : M) ∈ manifoldBoundary 3 M := by
  have key : ∀ u, C.collar (s, u) ∈ manifoldBoundary 3 M ↔
      (s, (0 : ℝ)) ∈ manifoldBoundary 3 (C.surface × ℝ) := fun u => by
    let e : C.surface × ℝ ≃ₜ C.surface × ℝ :=
      (Homeomorph.refl _).prodCongr (Homeomorph.addRight u)
    rw [mem_manifoldBoundary_iff_of_isOpenEmbedding C.isOpenEmbedding]
    conv_lhs => rw [show (s, u) = e (s, 0) by simp [e]]
    exact mem_manifoldBoundary_iff_of_isOpenEmbedding e.isOpenEmbedding _
  exact (key t).trans ((key 0).symm.trans (iff_of_eq (by rw [C.collar_zero])))

variable (hM : IsTopologicalManifoldWithBoundary 3 M)
include hM

/-- The boundary of what is left: the sides and the old boundary. -/
theorem mem_manifoldBoundary_cutOff {y : cutOff C} :
    y ∈ manifoldBoundary 3 (cutOff C) ↔
      (y : M) ∈ bandSide C 1 ∪ bandSide C (-1) ∨ (y : M) ∈ manifoldBoundary 3 M := by
  have := hM.t2Space
  constructor
  · intro hy
    by_contra hcon
    rw [not_or] at hcon
    have hyb : (y : M) ∉ closedBand C := fun h =>
      hcon.1 ((closedBand_inter_cutOff C).subset ⟨h, y.2⟩)
    have hU := (isClosed_closedBand C).isOpen_compl
    let i : ↥(closedBand C)ᶜ → cutOff C := inclusion (compl_closedBand_subset C)
    have hi : IsOpenEmbedding i := by
      refine ⟨IsEmbedding.inclusion _, ?_⟩
      rw [range_inclusion]
      exact hU.preimage continuous_subtype_val
    refine hcon.2 ((mem_manifoldBoundary_iff_of_isOpenEmbedding hU.isOpenEmbedding_subtypeVal
      ⟨y, hyb⟩).2 ?_)
    exact (mem_manifoldBoundary_iff_of_isOpenEmbedding hi ⟨y, hyb⟩).1 hy
  · intro h hyi
    have hint := NormalSurfaces.Haken.Hierarchy.mem_interior_of_mem_manifoldInterior hM hyi
    rcases h with h | h
    · obtain ⟨⟨s, t⟩, ht, hst⟩ : ∃ q : C.surface × ℝ, (q.2 = 1 ∨ q.2 = -1) ∧
          C.collar q = y := by
        rcases h with ⟨q, ⟨-, hq⟩, e⟩ | ⟨q, ⟨-, hq⟩, e⟩
        exacts [⟨q, Or.inl hq, e⟩, ⟨q, Or.inr hq, e⟩]
      have hcont : Continuous fun r : ℝ => C.collar (s, r) :=
        C.isOpenEmbedding.continuous.comp (by fun_prop)
      have hn : (fun r => C.collar (s, r)) ⁻¹' interior (cutOff C) ∈ 𝓝 t :=
        (isOpen_interior.preimage hcont).mem_nhds (show C.collar (s, t) ∈ _ from hst.symm ▸ hint)
      have hcl : t ∈ closure (Ioo (-1 : ℝ) 1) := by
        rw [closure_Ioo (by norm_num)]
        rcases ht with rfl | rfl <;> norm_num
      obtain ⟨r, hr, hr'⟩ := mem_closure_iff_nhds.1 hcl _ hn
      exact interior_subset hr ⟨(s, r), ⟨trivial, hr'⟩, rfl⟩
    · obtain ⟨e, he⟩ := hyi
      exact h ((Canon.isOpen_image_and_subset_manifoldInterior hM e.open_target
        (f := fun v => (e.symm v : M))
        (continuous_subtype_val.comp_continuousOn e.continuousOn_symm)
        (Subtype.val_injective.comp_injOn e.symm.injOn)).2
          ⟨e y, e.map_source he, congrArg Subtype.val (e.left_inv he)⟩)

/-- **The sides have push neighbourhoods** in the boundary of what is left, for a disc with its
rim in the boundary. -/
theorem hasPushNhds_bandSide (j : closedBall (0 : ℂ) 1 ≃ₜ C.surface)
    (hj : ∀ z, (j z : M) ∈ manifoldBoundary 3 M ↔ ‖(z : ℂ)‖ = 1) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    HasPushNhds {p : manifoldBoundary 3 (cutOff C) | ((p.1 : cutOff C) : M) ∈ bandSide C σ} := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let θ : ℂ → C.surface × ℝ := fun z =>
    (j ⟨discRetraction z, discRetraction_mem z⟩, σ * max 1 ‖z‖)
  let η : C.surface × ℝ → ℂ := fun q => (σ * q.2) • (j.symm q.1 : ℂ)
  have hηθ : ∀ z, η (θ z) = z := fun z => by
    have hpos : (0 : ℝ) < max 1 ‖z‖ := lt_max_of_lt_left one_pos
    simp only [η, θ, Homeomorph.symm_apply_apply, discRetraction]
    rw [← mul_assoc, hσ2, one_mul, smul_inv_smul₀ hpos.ne']
  have hθc : Continuous θ :=
    (j.continuous.comp (continuous_discRetraction.subtype_mk _)).prodMk (by fun_prop)
  have hηc : Continuous η := by fun_prop
  have hθ : IsEmbedding θ := IsEmbedding.of_comp hθc hηc (by
    rw [show η ∘ θ = id from funext hηθ]
    exact IsEmbedding.id)
  have habs : ∀ z : ℂ, 1 ≤ |σ * max 1 ‖z‖| := fun z => by
    rcases hσ with rfl | rfl <;> simp [abs_of_pos (lt_max_of_lt_left one_pos : (0:ℝ) < max 1 ‖z‖)]
  have hrim : ∀ z : ℂ, 1 < ‖z‖ → ((θ z).1 : M) ∈ manifoldBoundary 3 M := fun z hz => by
    refine (hj _).2 ?_
    show ‖discRetraction z‖ = 1
    rw [discRetraction, max_eq_right hz.le, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀]
    exact (by linarith : ‖z‖ ≠ 0)
  let ψ : ℂ → cutOff C := fun z => ⟨C.collar (θ z), (collar_mem_cutOff_iff C).2 (habs z)⟩
  have hψ : ∀ z : ℂ, ψ z ∈ manifoldBoundary 3 (cutOff C) := fun z => by
    refine (mem_manifoldBoundary_cutOff C hM).2 ?_
    rcases le_or_gt ‖z‖ 1 with hz | hz
    · have e : θ z = ((θ z).1, σ) := Prod.ext rfl (by simp [θ, max_eq_left hz])
      rcases hσ with rfl | rfl
      · exact Or.inl (Or.inl ⟨θ z, ⟨trivial, congrArg Prod.snd e⟩, rfl⟩)
      · exact Or.inl (Or.inr ⟨θ z, ⟨trivial, congrArg Prod.snd e⟩, rfl⟩)
    · exact Or.inr ((collar_mem_boundary_iff C).2 (hrim z hz))
  let Ψ : ℂ → manifoldBoundary 3 (cutOff C) := fun z => ⟨ψ z, hψ z⟩
  have hψc : Continuous ψ := (C.isOpenEmbedding.continuous.comp hθc).subtype_mk _
  have hΨc : Continuous Ψ := hψc.subtype_mk _
  have hΨe : IsEmbedding Ψ := IsEmbedding.of_comp
    (g := fun p : manifoldBoundary 3 (cutOff C) => ((p.1 : cutOff C) : M)) hΨc
    (continuous_subtype_val.comp continuous_subtype_val)
    (C.isOpenEmbedding.isEmbedding.comp hθ)
  have hrange : range Ψ = {p | ((p.1 : cutOff C) : M) ∈ C.collar '' {q | 0 < σ * q.2}} := by
    ext p
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨θ z, show 0 < σ * (σ * max 1 ‖z‖) by
        rw [← mul_assoc, hσ2, one_mul]; exact lt_max_of_lt_left one_pos, rfl⟩
    · rintro ⟨⟨s, t⟩, ht, hst⟩
      have h1 : 1 ≤ |t| := (collar_mem_cutOff_iff C).1 (hst.symm ▸ (p.1 : cutOff C).2 : _)
      have hσt : σ * t = |t| := by
        rcases hσ with rfl | rfl
        · rw [one_mul, abs_of_pos (by simpa using ht)]
        · have : t < 0 := by simpa using ht
          rw [abs_of_neg this]
          ring
      have hnorm : |t| = 1 ∨ ‖(j.symm s : ℂ)‖ = 1 := by
        rcases (mem_manifoldBoundary_cutOff C hM).1 p.2 with h | h
        · left
          rcases h with ⟨q, ⟨-, hq⟩, e⟩ | ⟨q, ⟨-, hq⟩, e⟩ <;>
            rw [C.isOpenEmbedding.injective (e.trans hst.symm)] at hq <;>
            simp only [mem_singleton_iff] at hq <;> simp [hq]
        · right
          rw [← hj, j.apply_symm_apply, ← collar_mem_boundary_iff C (t := t), hst]
          exact h
      refine ⟨η (s, t), Subtype.ext (Subtype.ext ?_)⟩
      show C.collar (θ (η (s, t))) = _
      rw [← hst]
      congr 1
      have hle : ‖(j.symm s : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 (j.symm s).2
      have hn : ‖η (s, t)‖ = |t| * ‖(j.symm s : ℂ)‖ := by
        simp only [η, norm_smul, hσt, Real.norm_eq_abs, abs_abs]
      have hmax : max 1 ‖η (s, t)‖ = |t| := by
        rcases hnorm with h | h
        · rw [hn, h, one_mul, max_eq_left hle]
        · rw [hn, h, mul_one, max_eq_right h1]
      have hret : discRetraction (η (s, t)) = j.symm s := by
        rw [discRetraction, hmax]
        show |t|⁻¹ • ((σ * t) • (j.symm s : ℂ)) = _
        rw [hσt, inv_smul_smul₀ (by linarith : |t| ≠ 0)]
      refine Prod.ext ?_ ?_
      · show j ⟨discRetraction (η (s, t)), _⟩ = s
        simp only [hret, Subtype.coe_eta, j.apply_symm_apply]
      · show σ * max 1 ‖η (s, t)‖ = t
        rw [hmax, ← hσt, ← mul_assoc, hσ2, one_mul]
  have hΨ : IsOpenEmbedding Ψ := ⟨hΨe, hrange ▸ (C.isOpenEmbedding.isOpenMap _
    (isOpen_lt continuous_const (continuous_const.mul continuous_snd))).preimage
      (continuous_subtype_val.comp continuous_subtype_val)⟩
  convert hasPushNhds_closedBall.image hΨ using 1
  ext p
  constructor
  · rintro ⟨⟨s, t⟩, ⟨-, rfl⟩, hst⟩
    have hz : discRetraction (j.symm s : ℂ) = j.symm s := discRetraction_of_mem (j.symm s).2
    refine ⟨j.symm s, (j.symm s).2, Subtype.ext (Subtype.ext ?_)⟩
    show C.collar (θ _) = _
    rw [← hst]
    congr 1
    refine Prod.ext ?_ ?_
    · show j ⟨discRetraction (j.symm s : ℂ), _⟩ = s
      simp only [hz, Subtype.coe_eta, j.apply_symm_apply]
    · simp [θ, max_eq_left (mem_closedBall_zero_iff.1 (j.symm s).2)]
  · rintro ⟨z, hz, rfl⟩
    exact ⟨θ z, ⟨trivial, by simp [θ, max_eq_left (mem_closedBall_zero_iff.1 hz)]⟩, rfl⟩

/-- An old set with push neighbourhoods off the closed band keeps them. -/
theorem hasPushNhds_cutOff {E : Set (manifoldBoundary 3 M)} (hE : HasPushNhds E)
    (hdisj : ∀ p ∈ E, (p : M) ∉ closedBand C) :
    HasPushNhds {p : manifoldBoundary 3 (cutOff C) |
      ((p.1 : cutOff C) : M) ∈ Subtype.val '' E} := by
  have := hM.t2Space
  let U : Set (manifoldBoundary 3 M) := Subtype.val ⁻¹' (closedBand C)ᶜ
  have hU : IsOpen U := (isClosed_closedBand C).isOpen_compl.preimage continuous_subtype_val
  let f : U → manifoldBoundary 3 (cutOff C) := fun p =>
    ⟨⟨p.1.1, compl_closedBand_subset C p.2⟩,
      (mem_manifoldBoundary_cutOff C hM).2 (Or.inr p.1.2)⟩
  have hfc : Continuous f :=
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  have hf : IsOpenEmbedding f := by
    refine ⟨IsEmbedding.of_comp (g := fun p : manifoldBoundary 3 (cutOff C) =>
      ((p.1 : cutOff C) : M)) hfc (continuous_subtype_val.comp continuous_subtype_val)
      (show IsEmbedding (Subtype.val ∘ Subtype.val : U → M) from
        IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal), ?_⟩
    have : range f = {p | ((p.1 : cutOff C) : M) ∉ closedBand C} := by
      ext p
      refine ⟨?_, fun hp => ?_⟩
      · rintro ⟨q, rfl⟩
        exact q.2
      · have hb := ((mem_manifoldBoundary_cutOff C hM).1 p.2).resolve_left fun h =>
          hp ((closedBand_inter_cutOff C).superset h).1
        exact ⟨⟨⟨_, hb⟩, hp⟩, rfl⟩
    exact this ▸ (isClosed_closedBand C).isOpen_compl.preimage
      (continuous_subtype_val.comp continuous_subtype_val)
  convert (hE.preimage hU.isOpenEmbedding_subtypeVal fun p hp =>
    ⟨⟨p, hdisj p hp⟩, rfl⟩).image hf using 1
  ext p
  constructor
  · rintro ⟨q, hq, hqp⟩
    exact ⟨⟨q, hdisj q hq⟩, hq, Subtype.ext (Subtype.ext hqp)⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q.1, hq, rfl⟩

/-- **Discs retreat into what is left** of a simply connected surface. -/
theorem discsRetreat_cutOff [SimplyConnectedSpace C.surface] :
    DiscsRetreat univ (cutOff C) := by
  have := hM.t2Space
  have hinj : IsPi1Injective C.surface := fun x a b _ => Subsingleton.elim a b
  refine DiscsRetreat.trans ?_ ?_ (T := C.surfaceᶜ) ?_
  · refine DiscsRetreat.of_injective ⟨fun x => ⟨x.1, mem_univ _⟩, by fun_prop⟩ (fun _ => rfl)
      fun x => fundamentalGroup_map_injective_of_comp
        (g := (⟨Subtype.val, continuous_subtype_val⟩ : C((univ : Set M), M))) ?_
    exact C.isPi1Injective_compl hM hinj x
  · classical
    -- the collar is pushed out to the sides
    let A : Set ↥(C.surfaceᶜ) := Subtype.val ⁻¹' closedBand C
    let r : ↥(C.surfaceᶜ) → M := fun z =>
      if h : (z : M) ∈ range C.collar then
        if (z : M) ∈ closedBand C then
          C.collar ((C.coord ⟨z, h⟩).1, (C.coord ⟨z, h⟩).2 / |(C.coord ⟨z, h⟩).2|)
        else z
      else z
    have hrA : ∀ z ∈ A, ∀ h : (z : M) ∈ range C.collar,
        r z = C.collar ((C.coord ⟨z, h⟩).1, (C.coord ⟨z, h⟩).2 / |(C.coord ⟨z, h⟩).2|) :=
      fun z hz h => by simp only [r, dif_pos h]; exact if_pos hz
    have hrc : ∀ z : ↥(C.surfaceᶜ), (z : M) ∈ cutOff C → r z = z := fun z hz => by
      by_cases hA : (z : M) ∈ closedBand C
      · obtain ⟨⟨s, t⟩, ⟨-, ht⟩, hst⟩ := hA
        have h : (z : M) ∈ range C.collar := ⟨_, hst⟩
        rw [hrA z ⟨(s, t), ⟨trivial, ht⟩, hst⟩ h]
        have hco : C.coord ⟨z, h⟩ = (s, t) :=
          C.isOpenEmbedding.injective ((C.collar_coord _).trans hst.symm)
        have h1 : |t| = 1 := le_antisymm (abs_le.2 ht)
          ((collar_mem_cutOff_iff C).1 (hst.symm ▸ hz : _))
        rw [hco]
        simp only [h1, div_one]
        exact hst
      · simp only [r]
        split_ifs <;> rfl
    have hne : ∀ (z : ↥(C.surfaceᶜ)) (h : (z : M) ∈ range C.collar),
        (C.coord ⟨z, h⟩).2 ≠ 0 := fun z h h0 => z.2 (by
      rw [← C.collar_coord ⟨z, h⟩, ← Prod.mk.eta (p := C.coord ⟨z, h⟩), h0]
      exact C.collar_mem_surface_iff.2 rfl)
    have hmem : ∀ z, r z ∈ cutOff C := fun z => by
      by_cases hA : (z : M) ∈ closedBand C
      · have h : (z : M) ∈ range C.collar := image_subset_range _ _ hA
        rw [hrA z hA h, collar_mem_cutOff_iff, abs_div, abs_abs,
          div_self (abs_ne_zero.2 (hne z h))]
      · have hz := compl_closedBand_subset C hA
        exact (hrc z hz).symm ▸ hz
    have hcont : Continuous r := by
      refine continuousOn_univ.1 ((?_ : ContinuousOn r (A ∪ Subtype.val ⁻¹' cutOff C)).mono ?_)
      · refine ContinuousOn.union_of_isClosed ?_ ?_
          ((isClosed_closedBand C).preimage continuous_subtype_val)
          (((C.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)).isClosed_compl).preimage
            continuous_subtype_val)
        · rw [continuousOn_iff_continuous_domRestrict]
          let k : A → range C.collar := fun z => ⟨z.1.1, image_subset_range _ _ z.2⟩
          have hk : Continuous k :=
            (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
          have hco := C.continuous_coord.comp hk
          have e : A.domRestrict r =
              fun z => C.collar ((C.coord (k z)).1, (C.coord (k z)).2 / |(C.coord (k z)).2|) :=
            funext fun z => hrA z.1 z.2 _
          rw [e]
          exact C.isOpenEmbedding.continuous.comp ((continuous_fst.comp hco).prodMk
            ((continuous_snd.comp hco).div (continuous_snd.comp hco).abs
              fun z => abs_ne_zero.2 (hne _ (k z).2)))
        · exact continuous_subtype_val.continuousOn.congr fun z hz => hrc z hz
      · intro z _
        by_cases hA : (z : M) ∈ closedBand C
        exacts [Or.inl hA, Or.inr (compl_closedBand_subset C hA)]
    exact DiscsRetreat.of_retraction ⟨fun z => ⟨r z, hmem z⟩, hcont.subtype_mk hmem⟩
      fun a ha => hrc a ha
  · intro z hz hzs
    refine hz ⟨(⟨z, hzs⟩, 0), ⟨trivial, by norm_num⟩, C.collar_zero ⟨z, hzs⟩⟩

/-- **What is left is irreducible** if the manifold is and the surface is connected and meets the
boundary. -/
theorem isIrreducible_cutOff (hirr : Manifold3.IsIrreducible M)
    (hconn : IsPreconnected C.surface) (hb : (C.surface ∩ manifoldBoundary 3 M).Nonempty) :
    Manifold3.IsIrreducible (cutOff C) := by
  have he : cutOff C = (C.collar '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ := by
    rw [cutOff, univ_prod]
    rfl
  rw [he]
  refine (NormalSurfaces.Haken.Hierarchy.isIrreducible_compl_band_or_subset_ball hM hirr hconn
    C.isOpenEmbedding).resolve_right ?_
  rintro ⟨f, hf, -, hsub⟩
  obtain ⟨s, hs, hsb⟩ := hb
  obtain ⟨z, hz, hzs⟩ := hsub ⟨(⟨s, hs⟩, 0), by norm_num, C.collar_zero ⟨s, hs⟩⟩
  classical
  let g : EuclideanSpace ℝ (Fin 3) → M := fun v =>
    if h : v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 then f ⟨v, h⟩ else s
  have hg : ∀ v (h : v ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1),
      g v = f ⟨v, ball_subset_closedBall h⟩ := fun v h => dif_pos (ball_subset_closedBall h)
  refine hsb ((Canon.isOpen_image_and_subset_manifoldInterior hM
    (isOpen_ball : IsOpen (ball (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (f := g) ?_ fun a ha b hb hab => ?_).2 ⟨z, mem_ball_zero_iff.2 hz, ?_⟩)
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (hf.continuous.comp (continuous_inclusion ball_subset_closedBall)).congr
      fun v => (hg v v.2).symm
  · rw [hg a ha, hg b hb] at hab
    exact congrArg Subtype.val (hf.injective hab)
  · rw [hg _ (mem_ball_zero_iff.2 hz)]
    exact hzs

end LowDimensionalTopology.Tower
