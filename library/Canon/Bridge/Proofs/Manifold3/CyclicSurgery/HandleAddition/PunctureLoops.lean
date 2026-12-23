/-
Loops round the punctures of a space without finitely many points.
-/
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Tree
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Loops round punctures

The elements that fix a piece of a punctured disc about a puncture form a cyclic group, and each of
them is, up to a path, a loop as near to the puncture as one likes.  So such an element fixes a
vertex of the tree of every compact collared set, and one with an image other than one gives loops
near the puncture that the map does not kill.

## Main results

* `CyclicSurgery.exists_zpowers_eq_stabilizer`;
* `CyclicSurgery.exists_loop_near_puncture`.
-/

noncomputable section

open Set Metric Function Topology Canon MulAction
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk

namespace CyclicSurgery

variable {S : Type*} [TopologicalSpace S] {P : Set S} {x₀ : (Pᶜ : Set S)} {d : ℂ → S}

/-- A loop of a punctured disc is the image of a loop of the punctured plane. -/
theorem exists_planeLoop (hd : IsOpenEmbedding d) (hd0 : d 0 ∈ P) {x : (Pᶜ : Set S)}
    (η : Path x x) (hη : ∀ t, (η t : S) ∈ range d) :
    ∃ (z : {z : ℂ // z ≠ 0}) (ζ : Path z z), d z = x ∧ ∀ t, d (ζ t) = η t := by
  let e := hd.isEmbedding.toHomeomorph
  let f : unitInterval → ℂ := fun t => e.symm ⟨η t, hη t⟩
  have hf : ∀ t, d (f t) = η t := fun t => congrArg Subtype.val (e.apply_symm_apply ⟨η t, hη t⟩)
  have hfc : Continuous f := e.symm.continuous.comp
    ((continuous_subtype_val.comp η.continuous).subtype_mk _)
  have hne : ∀ t, f t ≠ 0 := fun t h => (η t).2 (by rw [← hf t, h]; exact hd0)
  have h01 : f 1 = f 0 := hd.injective (by rw [hf, hf, η.source, η.target])
  exact ⟨⟨f 0, hne 0⟩, ⟨⟨fun t => ⟨f t, hne t⟩, hfc.subtype_mk _⟩, rfl, Subtype.ext h01⟩,
    (hf 0).trans (congrArg Subtype.val η.source), hf⟩

/-- The punctured plane as a part of the space without the punctures. -/
def planeMap (hd : IsOpenEmbedding d) (hdP : range d ∩ P ⊆ {d 0}) :
    C({z : ℂ // z ≠ 0}, (Pᶜ : Set S)) :=
  ⟨fun z => ⟨d z, fun h => z.2 (hd.injective (hdP ⟨mem_range_self _, h⟩))⟩,
    (hd.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- What fixes a piece of a punctured disc is a cyclic group. -/
theorem exists_zpowers_eq_stabilizer (hd : IsOpenEmbedding d) (hd0 : d 0 ∈ P)
    (hdP : range d ∩ P ⊆ {d 0})
    (v : Piece x₀ (Subtype.val ⁻¹' range d : Set (Pᶜ : Set S))) :
    ∃ j : FundamentalGroup (Pᶜ : Set S) x₀,
      Subgroup.zpowers j = stabilizer (FundamentalGroup (Pᶜ : Set S) x₀) v := by
  obtain ⟨x, hx, q, rfl⟩ := v.exists_of
  obtain ⟨w, hw⟩ := id hx
  induction q using Path.Homotopic.Quotient.ind with | mk r => ?_
  have hw0 : w ≠ 0 := fun h => x.2 (by rw [← hw, h]; exact hd0)
  let k := planeMap hd hdP
  have hkx : k ⟨w, hw0⟩ = x := Subtype.ext hw
  have : IsCyclic (FundamentalGroup {z : ℂ // z ≠ 0} ⟨w, hw0⟩) := by
    have h := Complex.isAddQuotientCoveringMap_exp
    obtain ⟨u, hu⟩ := h.surjective (⟨w, hw0⟩ : {z : ℂ // z ≠ 0})
    exact (MulEquiv.isCyclic (h.fundamentalGroupEquiv ⟨u, hu⟩)).2
      ((MulEquiv.isCyclic (MulEquiv.inv' _)).1 inferInstance)
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_generator (α := FundamentalGroup {z : ℂ // z ≠ 0} ⟨w, hw0⟩)
  subst hkx
  let Ψ := (FundamentalGroup.fundamentalGroupMulEquivOfPath r.symm).toMonoidHom.comp
    (FundamentalGroup.map k ⟨w, hw0⟩)
  have hΨ : ∀ a : FundamentalGroup {z : ℂ // z ≠ 0} ⟨w, hw0⟩,
      Ψ a = FundamentalGroup.fromPath ((qmk r).trans ((a.toPath.map k).trans (qmk r).symm)) := by
    intro a
    show (qmk r.symm).symm.trans ((a.toPath.map k).trans (qmk r.symm)) = _
    rw [← Path.Homotopic.Quotient.mk_symm, Path.symm_symm, Path.Homotopic.Quotient.mk_symm]
  refine ⟨Ψ γ, Subgroup.ext fun g => ⟨?_, fun hg => ?_⟩⟩
  · rintro ⟨n, rfl⟩
    refine Subgroup.zpow_mem _ ?_ n
    rw [← inv_mem_iff, mem_stabilizer_iff, Piece.smul_of, inv_inv]
    generalize γ = a
    induction a using Path.Homotopic.Quotient.ind with | mk ζ => ?_
    symm
    rw [Piece.of_eq_of_iff]
    refine ⟨ζ.map k.continuous, fun t => mem_range_self _, ?_⟩
    rw [hΨ, Path.Homotopic.Quotient.mk_map]
    show (((qmk r).trans (((qmk ζ).map k).trans (qmk r).symm))).trans (qmk r) = _
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
  · rw [mem_stabilizer_iff, Piece.smul_of, Piece.of_eq_of_iff] at hg
    obtain ⟨η, hη, hq⟩ := hg
    obtain ⟨z, ζ, hz, hζ⟩ := exists_planeLoop hd hd0 η.symm fun t => hη _
    obtain rfl : z = ⟨w, hw0⟩ := Subtype.ext (hd.injective hz)
    have hζη : ζ.map k.continuous = η.symm := Path.ext (funext fun t => Subtype.ext (hζ t))
    rw [← inv_mem_iff]
    obtain ⟨n, hn⟩ := hγ (qmk ζ)
    refine ⟨n, ?_⟩
    show Ψ γ ^ n = g⁻¹
    rw [← map_zpow]
    rw [show γ ^ n = qmk ζ from hn, hΨ]
    show (qmk r).trans (((qmk ζ).map k).trans (qmk r).symm) = g⁻¹.toPath
    rw [← Path.Homotopic.Quotient.mk_map, hζη, Path.Homotopic.Quotient.mk_symm]
    have h := congrArg (fun p => p.trans ((qmk η).symm.trans (qmk r).symm)) hq
    simp only [← Path.Homotopic.Quotient.trans_assoc] at h
    simp only [Path.Homotopic.Quotient.trans_assoc] at h ⊢
    rw [h]
    simp [← Path.Homotopic.Quotient.trans_assoc (qmk η)]

/-- An element that fixes a piece of a punctured disc is, up to a path, a loop as near to the
puncture as one likes. -/
theorem exists_loop_near_puncture (hd : IsOpenEmbedding d) (hd0 : d 0 ∈ P)
    (hdP : range d ∩ P ⊆ {d 0}) {v : Piece x₀ (Subtype.val ⁻¹' range d : Set (Pᶜ : Set S))}
    {g : FundamentalGroup (Pᶜ : Set S) x₀} (hg : g • v = v) {W : Set S} (hW : W ∈ 𝓝 (d 0)) :
    ∃ (x : (Pᶜ : Set S)) (q : Quotient x₀ x) (l : Path x x),
      (∀ t, (l t : S) ∈ W) ∧ g⁻¹.toPath.trans q = q.trans (qmk l) := by
  obtain ⟨x, hx, q₀, rfl⟩ := v.exists_of
  rw [Piece.smul_of] at hg
  obtain ⟨η, hη, hq⟩ := Piece.of_eq_of_iff.1 hg.symm
  obtain ⟨z, ζ, hz, hζ⟩ := exists_planeLoop hd hd0 η hη
  let k := planeMap hd hdP
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hd.continuous.continuousAt.preimage_mem_nhds hW)
  obtain ⟨M, hM⟩ := (isCompact_range
    (continuous_subtype_val.comp ζ.continuous)).exists_bound_of_continuousOn (f := fun z : ℂ => z)
    continuousOn_id
  have hM0 : 0 ≤ M := (norm_nonneg (z : ℂ)).trans (hM _ ⟨0, by simp⟩)
  let ε : ℝ := δ / (M + δ + 1)
  have hε : 0 < ε := by positivity
  have hεδ : ∀ t, ε * ‖(ζ t : ℂ)‖ < δ := fun t => by
    refine (mul_le_mul_of_nonneg_left (hM _ ⟨t, rfl⟩) hε.le).trans_lt ?_
    rw [show ε * M = δ * (M / (M + δ + 1)) by ring]
    exact mul_lt_of_lt_one_right hδ ((div_lt_one (by positivity)).2 (by linarith))
  let c : ℝ → ℝ := fun s => max ε (1 - s * (1 - ε))
  have hc : ∀ s, 0 < c s := fun s => hε.trans_le (le_max_left _ _)
  let G : C(ℝ × ℝ, (Pᶜ : Set S)) := k.comp
    ⟨fun a => ⟨c a.1 * (ζ.extend a.2 : ℂ), mul_ne_zero (by exact_mod_cast (hc a.1).ne')
      (ζ.extend a.2).2⟩, by fun_prop⟩
  have hc1 : c 1 = ε := by simp [c]
  have hG : ∀ s t, (G (s, t) : S) = d (c s * (ζ.extend t : ℂ)) := fun s t => rfl
  have hGη : ∀ t : unitInterval, G (0, t) = η t := fun t => Subtype.ext <| by
    have h0 : c 0 = 1 := by
      show max ε (1 - 0 * (1 - ε)) = 1
      rw [zero_mul, sub_zero, max_eq_right ((div_le_one (by positivity)).2 (by linarith))]
    rw [hG, ← hζ, h0, ζ.extend_apply t.2]
    simp
  have hG01 : G (0, 0) = x := (hGη 0).trans η.source
  have hper : ∀ s, G (s, 1) = G (s, 0) := fun s => Subtype.ext (by simp [hG])
  let low := Path.segment ((0 : ℝ), (0 : ℝ)) (0, 1)
  let high := Path.segment ((1 : ℝ), (0 : ℝ)) (1, 1)
  let r₀ := Path.segment ((0 : ℝ), (0 : ℝ)) (1, 0)
  let r₁ := Path.segment ((0 : ℝ), (1 : ℝ)) (1, 1)
  let r : Path x (G (1, 0)) := (r₀.map G.continuous).cast hG01.symm rfl
  let l : Path (G (1, 0)) (G (1, 0)) := (high.map G.continuous).cast rfl (hper 1).symm
  refine ⟨_, q₀.trans (qmk r), l, fun t => ?_, ?_⟩
  · refine hball ?_
    have ht : high t = (1, (t : ℝ)) := by
      simp [high, Path.segment_apply, AffineMap.lineMap_apply_module]
    rw [mem_ball_zero_iff]
    show ‖(c (high t).1 : ℂ) * (ζ.extend (high t).2 : ℂ)‖ < δ
    rw [ht, hc1, ζ.extend_apply t.2, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
    exact hεδ t
  · have hhom := ((SimplyConnectedSpace.paths_homotopic (r₀.symm.trans (low.trans r₁)) high).map
      G).pathCast (show G (1, 0) = G (1, 0) from rfl) (hper 1).symm
    have hrl : (qmk η).trans (qmk r) = (qmk r).trans (qmk l) := by
      have hl : qmk l = (qmk r).symm.trans ((qmk η).trans (qmk r)) := by
        rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
          ← Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq]
        refine Path.Homotopic.symm ?_
        convert hhom using 1
        ext t
        simp only [r, r₀, r₁, low, Path.trans_apply, Path.symm_apply, Path.cast_coe, Path.map_coe,
          comp_apply]
        split_ifs <;>
          simp [Path.segment_apply, AffineMap.lineMap_apply_module, ← hGη, hper]
      rw [hl, ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
        Path.Homotopic.Quotient.refl_trans]
    rw [← Path.Homotopic.Quotient.trans_assoc, hq, Path.Homotopic.Quotient.trans_assoc, hrl,
      ← Path.Homotopic.Quotient.trans_assoc]

end CyclicSurgery

end
