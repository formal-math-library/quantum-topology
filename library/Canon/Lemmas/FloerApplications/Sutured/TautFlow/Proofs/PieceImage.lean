/-
Pieces under open embeddings of neighbourhoods of the side.
-/
import Canon.Lemmas.Manifold.EmbeddedPushforward
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Pieces in a larger manifold

An open embedding of a neighbourhood of the side that is a local diffeomorphism carries a piece to
one with nothing to fill and the same functions near the side.

## Main results

* `FarFloer.Sutured.TautFlow.exists_piece_image`
-/

noncomputable section

open Set Filter Function Topology TopologicalSpace Canon.Sutured
open scoped Manifold ContDiff

namespace FarFloer.Sutured.TautFlow

variable {N₀ N : Type} [TopologicalSpace N₀] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N₀]
  [IsManifold (𝓡 3) ∞ N₀] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N₀}

/-- An open embedding of a neighbourhood of the side that is a local diffeomorphism carries a
piece to one with nothing to fill whose functions are the same near the side. -/
theorem exists_piece_image [T2Space N] [T2Space N₀] [SigmaCompactSpace N₀] (U : Opens N₀)
    (hPU : P.side ⊆ U) {κ : U → N} (hd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ κ)
    (he : IsOpenEmbedding κ) :
    ∃ Q : Piece N, Q.filled = ∅ ∧ Q.side = κ '' {x : U | (x : N₀) ∈ P.side} ∧
      ∀ x : U, (x : N₀) ∈ P.side →
        ∀ᶠ z in 𝓝 x, Q.height (κ z) = P.height z ∧ Q.sign (κ z) = P.sign z := by
  have : LocallyCompactSpace N₀ := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N₀
  obtain ⟨K, hK, hPK, hKU⟩ := exists_compact_between P.isCompact_side U.isOpen hPU
  obtain ⟨χ, hχ1, hχ0, hχI⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := (⊤ : ℕ∞))
    (𝓡 3) P.isCompact_side.isClosed hPK
  have hval : ContMDiff (𝓡 3) (𝓡 3) ∞ (Subtype.val : U → N₀) := contMDiff_subtype_val
  have hK' : IsCompact (Subtype.val ⁻¹' K : Set U) :=
    IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hK (by simpa using hKU)
  set a : U → ℝ := fun x => χ x * (P.height x + 1)
  set b : U → ℝ := fun x => χ x * P.sign x
  have ha : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (extend κ a 0) := Manifold.contMDiff_extend_zero hd
    he.injective ((χ.contMDiff.mul (P.isCompactSide.contMDiff.add contMDiff_const)).comp hval) hK'
    fun x hx => by simp [a, hχ0 _ hx]
  have hb : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (extend κ b 0) := Manifold.contMDiff_extend_zero hd
    he.injective ((χ.contMDiff.mul P.contMDiff_sign).comp hval) hK'
    fun x hx => by simp [b, hχ0 _ hx]
  set h : N → ℝ := fun y => extend κ a 0 y - 1
  have hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h := ha.sub contMDiff_const
  have hhκ : ∀ x, h (κ x) = a x - 1 := fun x => by simp [h, he.injective.extend_apply]
  have hnear : ∀ x : U, (x : N₀) ∈ P.side →
      ∀ᶠ z in 𝓝 x, h (κ z) = P.height z ∧ extend κ b 0 (κ z) = P.sign z := fun x hx => by
    filter_upwards [continuous_subtype_val.continuousAt.eventually
      (nhds_le_nhdsSet hx hχ1)] with z hz
    simp [hhκ, a, b, he.injective.extend_apply, hz]
  have hside : {y | 0 ≤ h y} = κ '' {x : U | (x : N₀) ∈ P.side} := by
    ext y
    refine ⟨fun hy => ?_, fun ⟨x, hx, hxy⟩ => ?_⟩
    · obtain ⟨x, rfl⟩ : y ∈ range κ := by
        by_contra hy'
        rw [mem_ofPred_eq, show h y = extend κ a 0 y - 1 from rfl, extend_apply' _ _ _ hy',
          Pi.zero_apply] at hy
        linarith
      refine ⟨x, le_of_not_gt (fun hlt : P.height x < 0 => ?_), rfl⟩
      rw [mem_ofPred_eq, hhκ] at hy
      simp only [a] at hy
      nlinarith [mul_le_mul_of_nonneg_left (hlt.le : P.height x ≤ 0) (hχI x).1, (hχI x).2,
        mul_lt_mul_of_pos_left hlt (show (0 : ℝ) < 1 from one_pos)]
    · rw [← hxy, mem_ofPred_eq, (hnear x hx).self_of_nhds.1]
      exact hx
  have hzero : ∀ y, h y = 0 → ∃ x : U, (x : N₀) ∈ P.side ∧ κ x = y ∧ P.height x = 0 :=
    fun y hy => by
    obtain ⟨x, hx, rfl⟩ := hside.le hy.ge
    exact ⟨x, hx, rfl, (hnear x hx).self_of_nhds.1 ▸ hy⟩
  have hsurj : ∀ x : U, Surjective (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → N₀) x) := fun x =>
    ((Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡 3) (n := ∞) U).mfderivToContinuousLinearEquiv
      (by simp) x).surjective
  refine ⟨{
    height := h
    sign := extend κ b 0
    filled := ∅
    isCompactSide :=
      { contMDiff := hh
        regular := fun y hy hz => by
          obtain ⟨x, hx, rfl, hx0⟩ := hzero y hy
          refine P.isCompactSide.regular x hx0 (ContinuousLinearMap.ext fun v => ?_)
          obtain ⟨w, rfl⟩ := hsurj x v
          have hev : h ∘ κ =ᶠ[𝓝 x] P.height ∘ Subtype.val := (hnear x hx).mono fun z hz => hz.1
          have h0 := hev.mfderiv_eq (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ))
          rw [mfderiv_comp x ((hh _).mdifferentiableAt (by simp))
            (hd.mdifferentiable (by simp) x), hz,
            mfderiv_comp x ((P.isCompactSide.contMDiff _).mdifferentiableAt (by simp))
              ((hval x).mdifferentiableAt (by simp))] at h0
          exact (DFunLike.congr_fun h0 w).symm
        isCompact := hside ▸ (IsEmbedding.subtypeVal.isInducing.isCompact_preimage'
          P.isCompact_side (by simpa using hPU)).image he.continuous }
    contMDiff_sign := hb
    transverse := fun y hy hs => by
      obtain ⟨x, hx, rfl, hx0⟩ := hzero y hy
      have hev : (fun z => (h z, extend κ b 0 z)) ∘ κ =ᶠ[𝓝 x]
          (fun z => (P.height z, P.sign z)) ∘ Subtype.val :=
        (hnear x hx).mono fun z hz => Prod.ext hz.1 hz.2
      have h0 := hev.mfderiv_eq (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ × ℝ))
      rw [mfderiv_comp x (((hh.prodMk_space hb) _).mdifferentiableAt (by simp))
          (hd.mdifferentiable (by simp) x),
        mfderiv_comp x
          (((P.isCompactSide.contMDiff.prodMk_space P.contMDiff_sign) _).mdifferentiableAt
            (by simp))
          ((hval x).mdifferentiableAt (by simp))] at h0
      intro v
      obtain ⟨u, hu⟩ := P.transverse x hx0 ((hnear x hx).self_of_nhds.2 ▸ hs) v
      obtain ⟨w, rfl⟩ := hsurj x u
      exact ⟨_, (DFunLike.congr_fun h0 w).trans hu⟩
    isConnected := hside ▸ (by
      refine ⟨?_, ?_⟩
      · obtain ⟨y, hy⟩ := P.isConnected.nonempty
        exact ⟨⟨y, hPU hy⟩, hy⟩
      · exact IsEmbedding.subtypeVal.isInducing.isPreconnected_image.1 (by
          rw [show (Subtype.val : U → N₀) '' {x : U | (x : N₀) ∈ P.side} = P.side from
            image_preimage_eq_of_subset (by simpa using hPU)]
          exact P.isConnected.isPreconnected) : IsConnected {x : U | (x : N₀) ∈ P.side}).image _
        he.continuous.continuousOn
    filled_subset := empty_subset _
    filled_components := fun _ hx => hx.elim }, rfl, hside, hnear⟩

end FarFloer.Sutured.TautFlow

end
