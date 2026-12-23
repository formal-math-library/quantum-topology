import Canon.Kontsevich.LoopExpansion.Proofs.NullType.BallImage
import Canon.Kontsevich.LoopExpansion.Proofs.NullType.OffCoreValue
import Canon.Kontsevich.LoopExpansion.Proofs.NullType.SplitLink
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.SurgeredKnot.Lift

/-!
# A knot of the surgered sphere in a small ball

A surgery of the 3-sphere along framed solid tori with result the 3-sphere carries some knot in a
small ball off the cores to a knot of the type of any given knot, and keeps the type of that knot.

## Main results

* `SkeinStructure.NullType.exists_knot_mem_ball`.
* `SkeinStructure.NullType.IsCoreLink.eq_of_coreLinking_eq_zero`.
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff

namespace SkeinStructure.NullType

variable {ι : Type*} {κ ν : ι → ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- **A knot in a small ball.**  If a knot misses the cores, every knot `K₁` of the surgered
sphere is isotopic to the image of a knot in a small ball off the cores, and to that knot. -/
theorem exists_knot_mem_ball
    (hs : Clasper.IsFramedSurgery (Manifold.sphereOrientation 3) κ
      (Manifold.sphereOrientation 3) g ν)
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (hK : IsOffCores κ K)
    (K₁ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ (K₀ k₀ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (r : ℝ), 0 < r ∧ r ≤ 1 ∧ IsOffCores κ K₀ ∧
      (∀ t, dist (K₀ 0 t) p < r) ∧ (∀ x t, r < dist (κ x (t, 0)) p) ∧
      (∀ t, k₀ 0 t = g (K₀ 0 t)) ∧ K₁.IsotopicB k₀ ∧ k₀.IsotopicB K₀ := by
  set V := (Clasper.GraphClasper.tubeCores κ)ᶜ
  have hV : IsOpen V := hs.1.isCompact_tubeCores.isClosed.isOpen_compl
  obtain ⟨c, hc⟩ : ∃ c, Knot.stereoInv c ∈ V := by
    obtain ⟨t, ht⟩ : ∃ t, K 0 t ≠ Knot.spherePole := by
      by_contra h
      simp only [not_exists, not_not] at h
      exact K.mfderiv_ne_zero 0 0 (by
        rw [show K 0 = fun _ => Knot.spherePole from funext h, mfderiv_const])
    exact ⟨_, by rw [Knot.stereoInv_stereoProj_of_ne_spherePole ht]; exact hK t⟩
  obtain ⟨hg, hinj, hor, -⟩ := hs.2
  obtain ⟨W, hW, ⟨p, hp⟩, hWV, himg⟩ := exists_isotopicB_image hV hc hg hinj hor
  obtain ⟨R, hR, hRW⟩ := Metric.isOpen_iff.1 hW p hp
  set r := min (R / 2) 1
  have hr : 0 < r := lt_min (half_pos hR) one_pos
  have hrR : r < R := (min_le_left _ _).trans_lt (half_lt_self hR)
  have hrW : ball p r ⊆ W := (ball_subset_ball hrR.le).trans hRW
  obtain ⟨K₀, k₀, hmem, hk₀, hiso⟩ := exists_image_isotopicB_mem hs isOpen_ball
    ⟨p, mem_ball_self hr⟩ (fun q hq => hWV (hrW hq)) K₁
  refine ⟨K₀, k₀, p, r, hr, min_le_right _ _, fun t => hWV (hrW (hmem t)), hmem, fun x t => ?_,
    hk₀, hiso, himg K₀ k₀ (fun t => hrW (hmem t)) hk₀⟩
  refine hrR.trans_le (not_lt.1 fun h => hWV (hRW (mem_ball.2 h)) ?_)
  exact mem_iUnion.2 ⟨x, t, rfl⟩

variable {m : ℕ} {e : Fin m ≃ ι} {f : Fin m → ℤ}
  {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {L L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)}

/-- A knot that links none of the cores forms only one balanced framed link with them. -/
theorem IsCoreLink.eq_of_coreLinking_eq_zero (h : IsCoreLink κ e f K L)
    (h' : IsCoreLink κ e f K L') (hb : IsBalanced L) (hb' : IsBalanced L')
    (h0 : coreLinking L.toLink = 0) : L = L' := by
  have hl : L.toLink = L'.toLink := by
    refine Knot.Link.ext fun c t => ?_
    cases c using Fin.cases with
    | zero => rw [h.knot, h'.knot]
    | succ a => rw [h.core, h'.core]
  have hf : L.framing = L'.framing := by
    funext c
    cases c using Fin.cases with
    | zero =>
      rw [hb.framing_eq (y := 0) (by rw [Matrix.zero_vecMul, h0]),
        hb'.framing_eq (y := 0) (by rw [Matrix.zero_vecMul, ← hl, h0]), zero_dotProduct,
        zero_dotProduct]
    | succ a => rw [h.framing, h'.framing]
  obtain ⟨l, φ⟩ := L
  obtain ⟨l', φ'⟩ := L'
  subst hl hf
  rfl

end SkeinStructure.NullType

end
