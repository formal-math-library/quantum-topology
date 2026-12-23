import Canon.Bridge.Proofs.ShadowStateSum.RowSurgery.Components
import Canon.Bridge.Proofs.ShadowStateSum.RowSurgery.Turn
import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.Path

/-!
# The turns of the used components

Each label has a used arc, low in its block. The change of the framing of the component is a turn
of the tube along the middle half of that arc, by an angle that is known in the parameter of the
arc.

## Main definitions

* `Canon.ShadowRow.RowData.turningArc`: a used arc of a label.

## Main results

* `Canon.ShadowRow.RowData.exists_turning`: the turn and its angle along the arc.
-/

open Function Set
open scoped Real ContDiff

noncomputable section

namespace Canon.ShadowRow.RowData

open CraneYetter Link Link.IsOpenTubeFamily ChainMail
open Geometry.SimplicialComplex.ShadowPicture (BlockPattern)

attribute [local instance high] instBEqOfDecidableEq

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {ν σ τ : Type} [Fintype ν] [DecidableEq ν] [Fintype σ] [DecidableEq σ]
  (R : RowData ν σ τ)

omit [Fintype ν] [DecidableEq ν] [Fintype σ] [DecidableEq σ] in
theorem exists_labelArc (Δ : τ) :
    ∃ p : ν × Fin 10, p.2 ∈ R.usedArcs p.1 ∧ R.arcLabel p.1 p.2 = Δ := by
  obtain ⟨⟨c, m⟩, hm, rfl⟩ := R.exists_label Δ
  obtain ⟨⟨ξ, k⟩, ⟨hk, hs⟩, -⟩ := R.existsUnique_side (c, true)
  obtain ⟨⟨j, e⟩, hj⟩ := (R.pattern ξ).bijective_endAt.2 (k, m)
  have hu : j ∈ R.usedArcs ξ := (R.mem_usedArcs_iff ξ j e).2 (by
    simp only at hj hs
    simp [IsUsedAt, hj, hk, hs, pairSlot, hm])
  refine ⟨(ξ, j), hu, ?_⟩
  simp only at hj hs
  rw [← R.label_endAt hu e, hj]
  simp [hs, pairSlot]

/-- A used arc with the label, the place of its turn. -/
def turningArc (Δ : τ) : ν × Fin 10 := (R.exists_labelArc Δ).choose

omit [Fintype ν] [DecidableEq ν] [Fintype σ] [DecidableEq σ] in
theorem turningArc_spec (Δ : τ) :
    (R.turningArc Δ).2 ∈ R.usedArcs (R.turningArc Δ).1 ∧
      R.arcLabel (R.turningArc Δ).1 (R.turningArc Δ).2 = Δ :=
  (R.exists_labelArc Δ).choose_spec

omit [DecidableEq ν] [DecidableEq σ] in
theorem arc_fullPattern {ξ : ν} {j : Fin 10} (h : j ∈ R.usedArcs ξ) :
    (R.fullPattern (ξ, false)).arcs.arc j = (R.pattern ξ).arcs.arc j := by
  rw [BlockPattern.arcs_arc, BlockPattern.arcs_arc, R.staple_fullPattern h]

variable {K : Link} {tube : Fin K.numComponents → ℝ × ℂ → E}
  {ring : R.FullPair → Fin K.numComponents}
  {comp : (R.FullPair × Bool) × Fin 4 → Fin K.numComponents}
  (T : IsPicturedTubes R.fullBlocks R.fullCaps R.fullDir (fun ξ => fullPlaces.idxOf ξ)
    (fun ξ => (R.fullPattern ξ).arcs) R.fullSide K tube ring comp)

include T

/-- A used arc of the full row lies on the component of its label. -/
theorem comp_fullPattern {ξ : ν} {j : Fin 10} (h : j ∈ R.usedArcs ξ) :
    comp (R.fullSide (ξ, false) ((R.fullPattern (ξ, false)).arcs.endAt j false).1,
      ((R.fullPattern (ξ, false)).arcs.endAt j false).2) = R.keptComp comp (R.arcLabel ξ j) := by
  simp only [BlockPattern.arcs_endAt, R.endAt_fullPattern_of_kept h]
  exact R.comp_arc T h false

/-- The tube of a label runs along each of its used arcs. -/
theorem block_tube_kept {ξ : ν} {j : Fin 10} (h : j ∈ R.usedArcs ξ) {s : ℝ}
    (hs : s ∈ Ioo (-1 : ℝ) 2) {e : ℂ} (he : ‖e‖ ≤ 1) :
    ∃ b : Circle, onSolidTorus (tube (R.keptComp comp (R.arcLabel ξ j))) (b, e) =
      blockShift (fullPlaces.idxOf (ξ, false)) +
        ribbonTube ((R.pattern ξ).arcs.arc j) (s, e) := by
  have := T.block_tube (ξ, false) j s hs e he
  rw [R.comp_fullPattern T h, R.arc_fullPattern h] at this
  exact this

variable (hK : R.isBlockRow_full.rowArcs.IsRowLink K)
include hK

/-- **The turn of a label.** An angle along the component of a label winds as often as the framing
changes, in the middle half of the turning arc, where it is a known function of the parameter of
the arc. -/
theorem exists_turning (Δ : τ) :
    ∃ (g : Circle → Circle) (φ θ : ℝ → ℝ), ContDiff ℝ ∞ φ ∧
      (∀ u, φ (u + 1) = φ u + R.framing Δ) ∧
      (∀ u, g (Circle.exp (2 * π * u)) = Circle.exp (2 * π * φ u)) ∧
      Continuous θ ∧ (∀ s ≤ 1 / 4, θ s = 0) ∧ (∀ s, 3 / 4 ≤ s → θ s = R.framing Δ) ∧
      (∀ s ∈ Icc (1 / 4 : ℝ) (3 / 4), ∀ e : ℂ, ‖e‖ ≤ 1 → ∃ b : Circle,
        g b = Circle.exp (2 * π * θ s) ∧
        sphereTube tube (R.keptComp comp Δ) (b, e) = toSphereThree
          (blockShift (fullPlaces.idxOf ((R.turningArc Δ).1, false)) +
            ribbonTube ((R.pattern (R.turningArc Δ).1).arcs.arc (R.turningArc Δ).2) (s, e))) ∧
      ∀ b, g b ≠ 1 → ∃ s ∈ Ioo (1 / 4 : ℝ) (3 / 4), ∀ e : ℂ, ‖e‖ ≤ 1 →
        sphereTube tube (R.keptComp comp Δ) (b, e) = toSphereThree
          (blockShift (fullPlaces.idxOf ((R.turningArc Δ).1, false)) +
            ribbonTube ((R.pattern (R.turningArc Δ).1).arcs.arc (R.turningArc Δ).2) (s, e)) := by
  obtain ⟨hused, hlab⟩ := R.turningArc_spec Δ
  set ξ := (R.turningArc Δ).1
  set j := (R.turningArc Δ).2
  set k := R.keptComp comp Δ
  set Bj := (R.fullPattern (ξ, false)).arcs.arc j
  have hBj : Bj = (R.pattern ξ).arcs.arc j := R.arc_fullPattern hused
  set γ := R.isBlockRow_full.rowArcs.arc ((ξ, false), j)
  have hγ : ∀ s, γ s = blockShift (fullPlaces.idxOf (ξ, false)) + ribbonTube Bj (s, 0) := fun s => by
    rw [ribbonTube_zero]
    rfl
  have hγd : Differentiable ℝ γ :=
    (R.isBlockRow_full.rowArcs.contDiff ((ξ, false), j)).differentiable (by simp)
  have hsub : ∀ s ∈ Icc (1 / 4 : ℝ) (3 / 4), s ∈ Ioo (-1 : ℝ) 2 := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hon : ∀ s ∈ Ioo (-1 : ℝ) 2, ∃ u, K.curve k u = γ s := fun s hs => by
    obtain ⟨b, hb⟩ := R.block_tube_kept T hused hs (e := 0) (by simp)
    rw [hlab, onSolidTorus, T.isOpenTubeFamily.core] at hb
    exact ⟨_, hb.trans (by rw [hγ, hBj])⟩
  obtain ⟨u₀, hu₀⟩ := hon (1 / 4) (hsub _ ⟨le_rfl, by norm_num⟩)
  obtain ⟨ψ, hψc, hψ₀, hψ⟩ := K.exists_lift (a := 1 / 4) (b := 3 / 4) ⟨le_rfl, by norm_num⟩
    hγd.continuous.continuousOn
    (fun t ht => by
      obtain ⟨u, hu⟩ := hon t (hsub t ht)
      exact mem_iUnion.2 ⟨k, u, hu⟩) hu₀
  have hmono : StrictMonoOn ψ (Icc (1 / 4) (3 / 4)) := strictMonoOn_lift hψc hψ fun t ht => by
    obtain ⟨r, hr, hv⟩ := hK.runsAlong_arc ((ξ, false), j) k (ψ t) t
      (hsub t (Ioo_subset_Icc_self ht)) (hψ t (Ioo_subset_Icc_self ht))
    replace hr : 0 < r := by simpa [IsBlockRow.rowArcs] using hr
    refine ⟨r⁻¹, inv_pos.2 hr, ?_⟩
    rw [hv, inv_smul_smul₀ hr.ne']
    exact (hγd t).hasDerivAt
  set a := ψ (1 / 4)
  set c := ψ (3 / 4)
  have hac : a < c := hmono ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
  have hca : c ≤ a + 1 := le_of_not_gt fun h => by
    obtain ⟨t, ht, e⟩ := intermediate_value_Ioo (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4) hψc
      (show a + 1 ∈ Ioo (ψ (1 / 4)) (ψ (3 / 4)) from ⟨by linarith, h⟩)
    have e' : γ t = γ (1 / 4) := by
      rw [← hψ t (Ioo_subset_Icc_self ht), e, K.periodic, hψ _ ⟨le_rfl, by norm_num⟩]
    have := (R.isBlockRow_full.rowArcs.middle_inj _ _ t ⟨by linarith [ht.1], by linarith [ht.2]⟩
      (1 / 4) ⟨by norm_num, by norm_num⟩ e').2
    linarith [ht.1]
  obtain ⟨g, φ, hφ, hφp, hg, hφ0, hg1⟩ := exists_turn hac hca (R.framing Δ)
  have hq : (1 / 4 : ℝ) ≤ 3 / 4 := by norm_num
  have at_param : ∀ s ∈ Icc (1 / 4 : ℝ) (3 / 4), ∀ e : ℂ, ‖e‖ ≤ 1 →
      sphereTube tube k (Circle.exp (2 * π * ψ s), e) = toSphereThree
        (blockShift (fullPlaces.idxOf (ξ, false)) +
          ribbonTube ((R.pattern ξ).arcs.arc j) (s, e)) := fun s hs e he => by
    refine congrArg toSphereThree ?_
    rw [← hBj]
    exact (onSolidTorus_tubeCover (T.isOpenTubeFamily.periodic k) (ψ s, e)).trans
      (T.block_rigid (ξ, false) j s (hsub s hs) k (ψ s) ((hψ s hs).trans (hγ s)) e he)
  refine ⟨g, φ, fun s => φ (ψ (projIcc (1 / 4) (3 / 4) hq s)), hφ, hφp, hg, ?_, fun s hs => ?_,
    fun s hs => ?_, fun s hs e he => ⟨_, ?_, at_param s hs e he⟩, fun b hb => ?_⟩
  · exact hφ.continuous.comp
      (hψc.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun s => Subtype.prop _)
  · show φ (ψ (projIcc (1 / 4) (3 / 4) hq s)) = _
    rw [projIcc_of_le_left hq hs]
    exact hφ0 a ⟨by linarith, le_rfl⟩
  · show φ (ψ (projIcc (1 / 4) (3 / 4) hq s)) = _
    rw [projIcc_of_right_le hq hs]
    show φ c = _
    rw [show c = c - 1 + 1 by ring, hφp, hφ0 (c - 1) ⟨le_rfl, by linarith⟩, zero_add]
  · show _ = Circle.exp (2 * π * φ (ψ (projIcc (1 / 4) (3 / 4) hq s)))
    rw [hg, projIcc_of_mem hq hs]
  · obtain ⟨u, hu, rfl⟩ := not_not.1 fun h => hb (hg1 b h)
    obtain ⟨s, hs, rfl⟩ := intermediate_value_Ioo hq hψc hu
    exact ⟨s, hs, at_param s (Ioo_subset_Icc_self hs)⟩

end Canon.ShadowRow.RowData

end
