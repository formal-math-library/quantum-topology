/-
Moves with compact support extend to isotopies.
-/
import Canon.Bridge.Proofs.Sutured.Moves.Basic
import Canon.Lemmas.Manifold.SupportedExtension

/-!
# Isotopies of moves with compact support

The flow of a field with compact support in the interior extends to the manifold by the identity.

## Main results

* `Sutured.Moves.IsCompactlyMovable.exists_isotopy`: the isotopy.
-/

open Set Filter Function Manifold
open scoped Manifold ContDiff Topology

namespace Sutured.Moves

open EndFlow Canon

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] {P : Type u} [TopologicalSpace P] [T2Space P]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P] {ι : P → M} {U V : Set P}

/-- Moves with compact support extend to an isotopy of the manifold that is the identity near the
boundary. -/
theorem IsCompactlyMovable.exists_isotopy (hι : IsInteriorModel (n := 3) ι) (h : IsCompactlyMovable U V) :
    ∃ H : ℝ → M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ (fun a : ℝ × M => H a.1 a.2) ∧
      (∀ q, H 0 q = q) ∧ (∀ τ, ∀ q ∈ (𝓡∂ 3).boundary M, ∀ᶠ x in 𝓝 q, H τ x = x) ∧
      H 1 '' (ι '' U) = ι '' V := by
  induction h with
  | refl => exact ⟨fun _ => Diffeomorph.refl _ M ∞, contMDiff_snd, fun _ => rfl,
      fun _ _ _ => Eventually.of_forall fun _ => rfl, image_id _⟩
  | @tail A B _ hstep ih =>
    obtain ⟨H, hH, h0, hb, himg⟩ := ih
    obtain ⟨ψ, Y, K, hY, hψ, hK, hYK, rfl⟩ := hstep
    rcases isEmpty_or_nonempty P with hP | hP
    · exact ⟨H, hH, h0, hb, himg.trans (congrArg _ (Subsingleton.elim _ _))⟩
    have hsm : ∀ s : ℝ, ContMDiff (𝓡 3) (𝓡 3) ∞ (ψ s) := fun s =>
      hψ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
    have hl : ∀ s, LeftInverse (ψ (-s)) (ψ s) := fun s y => by
      rw [← hψ.map_add, neg_add_cancel, hψ.map_zero]
    let e : ℝ → P ≃ₘ⟮𝓡 3, 𝓡 3⟯ P := fun s =>
      { toFun := ψ s
        invFun := ψ (-s)
        left_inv := hl s
        right_inv := fun y => by rw [← hψ.map_add, add_neg_cancel, hψ.map_zero]
        contMDiff_toFun := hsm s
        contMDiff_invFun := hsm (-s) }
    obtain ⟨Φ, hΦ, hΦι, hΦid, hΦout⟩ := exists_diffeomorph_family_extend
      (I := 𝓡 3) (J := 𝓡∂ 3) hι.isOpenEmbedding hι.contMDiff
      (fun y => (hι.derivEquiv y).bijective) (g := ψ) hψ.contMDiff
      (fun s => (e s).bijective)
      (fun s y => ((e s).mfderivToContinuousLinearEquiv (by simp) y).bijective) hK
      (fun s y hy => hψ.eq_self_of_field_eq_zero hY (hYK y hy) s)
    refine ⟨fun t => (H t).trans (Φ t), hΦ.comp (contMDiff_fst.prodMk hH), fun q => ?_,
      fun τ q hq => ?_, ?_⟩
    · simp [h0, hΦid 0 (funext hψ.map_zero)]
    · have hout : q ∉ ι '' K := fun ⟨y, _, hy⟩ =>
        ((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint q).1 hq (hy ▸ hι.mem_interior y)
      filter_upwards [hb τ q hq,
        (hK.image hι.contMDiff.continuous).isClosed.isOpen_compl.mem_nhds hout] with x hx hx'
      simp [hx, hΦout τ x hx']
    · rw [Diffeomorph.coe_trans, image_comp, himg, image_image, image_image]
      exact image_congr fun y _ => hΦι 1 y

end Sutured.Moves
