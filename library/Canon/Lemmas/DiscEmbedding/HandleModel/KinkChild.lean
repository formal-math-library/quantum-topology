/-
The child handles of a cap with self-plumbings.
-/
import Canon.Lemmas.DiscEmbedding.HandleModel.KinkPieces
import Canon.Lemmas.DiscEmbedding.Endgame.BlockHandles

/-!
# The child handles of a cap

The twisted child and its parallel copies, shrunk to half their subdiscs, are handle maps; handle
maps are injective with open images of open sets.

## Main results

* `DiscEmbedding.isHandleMap_kinkCore`, `DiscEmbedding.isHandleMap_parallelHandle`: the children.
-/

open Set Metric Topology

namespace DiscEmbedding

open BingWhitehead (SolidTorus torusInterior StageKind parallel)

noncomputable section

/-- The map on the back is injective. -/
theorem IsHandleMap.injective {F : ℂ × ℂ → ℂ × ℂ} {g : C(SolidTorus ℂ, SolidTorus ℂ)}
    (hF : IsHandleMap F g) : Function.Injective g := fun p q h => by
  have hm : ∀ p : SolidTorus ℂ, atRadius 1 p ∈ closedBall (0 : ℂ × ℂ) 1 := fun p =>
    mem_handle (mem_closedBall_zero_iff.1 p.1.2) (norm_atRadius_snd zero_le_one p).le
  refine atRadius_inj one_ne_zero (hF.injOn (hm p) (hm q) ?_)
  rw [hF.back, hF.back, h]

/-- The map on the back takes the open solid torus to an open set. -/
theorem IsHandleMap.isOpen_image {F : ℂ × ℂ → ℂ × ℂ} {g : C(SolidTorus ℂ, SolidTorus ℂ)}
    (hF : IsHandleMap F g) : IsOpen (g '' torusInterior ℂ) := by
  obtain ⟨O, hO, hOe⟩ := hF.exists_isOpen
  have hL : Continuous (atRadius 1) := (continuous_subtype_val.comp continuous_fst).prodMk
    ((continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp continuous_snd)).const_smul
      (1 : ℝ))
  have hm : ∀ p : SolidTorus ℂ, atRadius 1 p ∈ closedBall (0 : ℂ × ℂ) 1 := fun p =>
    mem_handle (mem_closedBall_zero_iff.1 p.1.2) (norm_atRadius_snd zero_le_one p).le
  refine (congrArg IsOpen (?_ : g '' torusInterior ℂ = atRadius 1 ⁻¹' O)).mpr (hO.preimage hL)
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine (hOe.symm.subset ?_).1
    rw [← hF.back]
    exact mem_image_of_mem F ⟨hm p, hp⟩
  · intro hq
    obtain ⟨z, ⟨hz, hz1⟩, he⟩ := hOe.subset ⟨hq, hm q⟩
    have h2 : ‖z.2‖ = 1 :=
      (hF.norm_snd_eq_one_iff z hz).1 (by rw [he, norm_atRadius_snd zero_le_one])
    refine ⟨(intoDisc z.1, angleOf z.2), ?_, atRadius_inj one_ne_zero ?_⟩
    · show ‖(intoDisc z.1 : ℂ)‖ < 1
      rw [intoDisc, dif_pos (le_of_lt hz1)]
      exact hz1
    · rw [← hF.back, ← he]
      congr 1
      conv_rhs => rw [← atRadius_intoDisc (handle_bound hz).1
        (norm_ne_zero_iff.1 (by rw [h2]; norm_num)), h2]

namespace StageHandle

open SaddleBlock

/-- **The twisted child is a handle map.** -/
theorem isHandleMap_kinkCore {n : ℤ} (hn : n = 1 ∨ n = -1) :
    IsHandleMap (kinkCore n) (kinkPattern n) := by
  have hd : closedBall (0 : ℂ × ℂ) 1 = closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 :=
    (closedBall_prod_same (0 : ℂ) (0 : ℂ) 1).symm
  refine
    { continuousOn := hd ▸ continuousOn_kinkCore n
      injOn := hd ▸ injOn_kinkCore hn
      mapsTo := hd ▸ mapsTo_kinkCore n
      norm_fst_lt := fun z hz h => norm_kinkCore_fst_lt n h (handle_bound hz).2
      norm_snd_eq_one_iff := fun z hz =>
        norm_kinkCore_snd_eq_one_iff n (handle_bound hz).1 (handle_bound hz).2
      back := fun p => ?_
      exists_isOpen := ?_ }
  · have hn1 : ‖(atRadius 1 p).2‖ = 1 := norm_atRadius_snd zero_le_one p
    have hm := mapsTo_kinkCore n
      (mk_mem_prod p.1.2 (mem_closedBall_zero_iff.2 hn1.le) : atRadius 1 p ∈ _ ×ˢ _)
    have h2 := (norm_kinkCore_snd_eq_one_iff n (z := atRadius 1 p)
      (mem_closedBall_zero_iff.1 p.1.2) hn1.le).2 hn1
    rw [← atRadius_intoDisc (z := kinkCore n (atRadius 1 p)) (handle_bound hm).1
      (norm_ne_zero_iff.1 (by rw [h2]; norm_num)), h2]
    simp only [atRadius, one_smul]
    rfl
  · obtain ⟨O, hO, hOe⟩ := exists_isOpen_kinkCore n
    refine ⟨O, hO, hOe.trans (congrArg (kinkCore n '' ·) ?_)⟩
    ext z
    rw [mem_prod, mem_ball_zero_iff, mem_closedBall_zero_iff]
    exact ⟨fun h => ⟨mem_handle h.1.le h.2, h.1⟩, fun h => ⟨h.2, (handle_bound h.1).2⟩⟩

/-- A parallel copy of the handle is a handle map. -/
theorem isHandleMap_parallelHandle {N : ℕ} (j : Fin N) :
    IsHandleMap (parallelHandle N j) (parallel N j) where
  continuousOn := (continuous_parallelHandle j).continuousOn
  injOn := (parallelHandle_injective j).injOn
  mapsTo _ hz := mem_handle (norm_parallelDisc_lt j (handle_bound hz).1).le (handle_bound hz).2
  norm_fst_lt _ hz _ := norm_parallelDisc_lt j (handle_bound hz).1
  norm_snd_eq_one_iff _ _ := Iff.rfl
  back _ := rfl
  exists_isOpen := by
    have hn : ((2 * N : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2
      (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 j.pos.ne'))
    have hopen : IsOpen (parallelDisc N j '' ball 0 1) :=
      ((Homeomorph.mulRight₀ ((2 * N : ℝ) : ℂ)⁻¹ (inv_ne_zero hn)).trans
        (Homeomorph.addLeft (((2 * (j : ℝ) + 1) / N - 1 : ℝ) : ℂ))).isOpenMap _ isOpen_ball
    refine ⟨Prod.fst ⁻¹' (parallelDisc N j '' ball 0 1), hopen.preimage continuous_fst, ?_⟩
    ext w
    constructor
    · rintro ⟨⟨a, ha, hae⟩, hw⟩
      exact ⟨(a, w.2), ⟨mem_handle (mem_ball_zero_iff.1 ha).le (handle_bound hw).2,
        mem_ball_zero_iff.1 ha⟩, Prod.ext hae rfl⟩
    · rintro ⟨z, ⟨hz, hz1⟩, rfl⟩
      exact ⟨⟨z.1, mem_ball_zero_iff.2 hz1, rfl⟩,
        mem_handle (norm_parallelDisc_lt j (handle_bound hz).1).le (handle_bound hz).2⟩

variable {N : ℕ} (σ : Fin N → Bool)

end StageHandle

end

end DiscEmbedding
