/-
Moving one collar of a face onto another near it, keeping a closed set.
-/
import Canon.Lemmas.Bordism.CollarUnique
import Canon.Lemmas.Manifold.CollarUniqueCorners
import Canon.Lemmas.Manifold.ShrunkCollar

/-!
# Adjusting collars

Two collars of the same face which agree on the face, and near it over a set `B`, differ by a
diffeomorphism of the manifold.  It can be taken to be the identity near a given closed set off
the face and on the second collar over the interior of `B`.

## Main results

* `FieldTheoryResults.DGGPR.exists_diffeomorph_adjusting_collar`.
-/

open scoped Manifold ContDiff
open Set Function Manifold

noncomputable section

namespace FieldTheoryResults.DGGPR

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [CompactSpace N]
  [T2Space N]
  {X : Type} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X] [T2Space X]
  {c c' : EuclideanHalfSpace 1 × N → X}

/-- **Adjusting a collar**: `c` is carried to `c'` near the face by a diffeomorphism which
preserves the orientations and moves nothing near `K` or in `c'` over the interior of `B`. -/
theorem exists_diffeomorph_adjusting_collar
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c) (hcinj : Injective c)
    (hc' : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c') (hc'inj : Injective c')
    (h0 : ∀ x, c (halfLineMk 0, x) = c' (halfLineMk 0, x)) {B : Set N} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hB : ∀ p : EuclideanHalfSpace 1 × N, p.2 ∈ B → halfLineCoord p.1 < ε₀ → c p = c' p)
    {oX : Orientation I X} {oP : Orientation ((𝓡∂ 1).prod J) (EuclideanHalfSpace 1 × N)}
    (hco : oP.Preserves oX c') {K : Set X} (hK : IsClosed K)
    (hK0 : ∀ x, c' (halfLineMk 0, x) ∉ K) :
    ∃ Φ : X ≃ₘ^∞⟮I, I⟯ X, oX.Preserves oX Φ ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N,
        halfLineCoord p.1 < ε → Φ (c p) = c' p) ∧
      ∀ w ∈ K ∪ c' '' (univ ×ˢ interior B), (Φ : X → X) =ᶠ[nhds w] id := by
  have hcont : Continuous c' := hc'.contMDiff.continuous
  obtain ⟨δ, hδ, hδK⟩ := exists_forall_halfLineCoord_lt_mem
    (hK.isOpen_compl.preimage hcont) hK0
  have hδ' : 0 < δ / 2 := half_pos hδ
  let A : Set X := c' '' ({p | halfLineCoord p ≤ δ / 2} ×ˢ univ)
  have hA : IsClosed A :=
    (((isCompact_halfLineCoord_le _).prod isCompact_univ).image hcont).isClosed
  have hAK : ∀ w ∈ A, w ∉ K := by
    rintro _ ⟨p, ⟨hp, -⟩, rfl⟩
    exact hδK p (lt_of_le_of_lt hp (by linarith))
  set c₀ := shrunkCollar c' (δ / 2)
  have hi : Injective c₀ := injective_shrunkCollar hc'inj hδ'
  have hd : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c₀ := isLocalDiffeomorph_shrunkCollar hc' hδ'
  have h0' : ∀ x, c (halfLineMk 0, x) = c₀ (halfLineMk 0, x) := fun x => by
    refine (h0 x).trans (shrunkCollar_of_lt (p := (halfLineMk 0, x)) hδ' ?_).symm
    show halfLineCoord (halfLineMk 0) < δ / 2 / 4
    rw [halfLineCoord_mk_of_nonneg le_rfl]
    linarith
  obtain ⟨Γ, ε, R, hε, hnear, hfar, hfix⟩ := exists_collar_transition hc hcinj hd hi h0'
    (B := B) (ε₀ := min ε₀ (δ / 2 / 4)) (lt_min hε₀ (by linarith)) fun p hp hs =>
      (hB p hp (hs.trans_le (min_le_left _ _))).trans
        (shrunkCollar_of_lt hδ' (hs.trans_le (min_le_right _ _))).symm
  refine ⟨(collarMapDiffeomorph hd hi Γ hfar).symm,
    (Orientation.preserves_collarMapDiffeomorph hd hi
      (Manifold.Orientation.Preserves.shrunkCollar hc' hco hδ') Γ hfar).diffeomorph_symm,
    ⟨min ε (δ / 2 / 4), lt_min hε (by linarith), fun p hp => ?_⟩, fun w hw => ?_⟩
  · refine (collarMapDiffeomorph hd hi Γ hfar).toEquiv.symm_apply_eq.2 ?_
    change c p = collarMap c₀ Γ (c' p)
    rw [← shrunkCollar_of_lt (c := c') hδ' (hp.trans_le (min_le_right _ _)), collarMap_apply hi]
    exact (hnear p (hp.trans_le (min_le_left _ _))).symm
  have hO : IsOpen (Aᶜ ∪ c' '' (univ ×ˢ interior B)) :=
    hA.isOpen_compl.union (hc'.isOpenMap _ (isOpen_univ.prod isOpen_interior))
  have hwO : w ∈ Aᶜ ∪ c' '' (univ ×ˢ interior B) := hw.imp (fun h hA' => hAK _ hA' h) id
  filter_upwards [hO.mem_nhds hwO] with z hz
  refine (collarMapDiffeomorph hd hi Γ hfar).toEquiv.symm_apply_eq.2 ?_
  change z = collarMap c₀ Γ z
  by_cases hr : z ∈ range c₀
  · obtain ⟨q, rfl⟩ := hr
    rcases hz with hz | ⟨p, ⟨-, hp⟩, hpq⟩
    · exact absurd ⟨(halfLineMap (SmoothReparam.shrink (δ / 2)) q.1, q.2),
        ⟨(halfLineCoord_halfLineMap_shrink_lt hδ' q.1).le, mem_univ _⟩, rfl⟩ hz
    · obtain rfl : p = (halfLineMap (SmoothReparam.shrink (δ / 2)) q.1, q.2) := hc'inj hpq
      rw [collarMap_apply hi, hfix q (interior_subset hp :)]
  · exact (collarMap_of_notMem_range hr Γ).symm

end FieldTheoryResults.DGGPR

end
