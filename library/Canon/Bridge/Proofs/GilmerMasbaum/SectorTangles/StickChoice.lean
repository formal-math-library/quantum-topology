/-
The flat picture of each matching of a cable with itself.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.PictureTracks
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.StickColumns
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.TrackPictures
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CapCup
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.WindowTangle

/-!
# The pictures of the sticks

The straight matching of a cable with itself has the straight picture.  Any other begins with a
cap between two neighbours: it has a tangle with that cap alone in the share of the two lines and
a picture along its track which keeps their column apart, so that it turns back there.

## Main definitions

* `GilmerMasbaum.IsStick`

## Main results

* `GilmerMasbaum.exists_stickPicture`
-/

noncomputable section

open Set Function
open Canon.BHMVPlanar
open Canon (PlanarMatching)
open Canon.PlanarMatching (capAt)
open Canon.Skein (IsPlanarTangle IsArcSystem graphPiece)

namespace GilmerMasbaum

/-- A flat picture of a stick is straight, or turns back between two neighbours at the lower
edge. -/
def IsStick (c : ℕ) (v : PlanarMatching c c) (W : Set (ℝ × ℝ)) {N M : ℕ}
    (b : Fin N → ℝ × ℝ → ℝ × ℝ) (a : Fin M → ℝ × ℝ → ℝ × ℝ) : Prop :=
  IsFlatPicture c c (stickSet c W) b a ∧
    (v = PlanarMatching.id c →
      Skein.bandSet b ∪ Skein.arcSet a = strandBands c (Icc (-24) 24)) ∧
    (v ≠ PlanarMatching.id c →
      ∃ k k' : Fin c, (k : ℕ) + 1 = k' ∧ IsConnected (stickSet c W ∩ columnShare c k k' (17 / 8)) ∧
        Skein.bandSet b ∪ Skein.arcSet a ⊆ columnGuard c k k' (17 / 8) ∪
          strandBands c (Icc (-24) (-22)) ∪ strandBands c (Icc 22 24))

/-- **The picture of a matching of a cable with itself**: straight for the straight matching, and
else one which turns back. -/
theorem exists_stickPicture (c : ℕ) (v : PlanarMatching c c) :
    ∃ (W : Set (ℝ × ℝ)) (N M : ℕ) (b : Fin N → ℝ × ℝ → ℝ × ℝ) (a : Fin M → ℝ × ℝ → ℝ × ℝ),
      IsPlanarTangle (stripRow (WRT.cableRow (3 / 2) c)) (stripRow (WRT.cableRow (3 / 2) c)) (-1) 1
          W v 0 ∧
        (∀ w ∈ W, |w.1| < 1 ∧ w.2 ∈ Icc (-1 : ℝ) 1) ∧ (Even c → IsStick c v W b a) := by
  have hlam : (3 / 2 : ℝ) ∈ Ioc (0 : ℝ) (3 / 2) := ⟨by norm_num, le_rfl⟩
  by_cases hv : v = PlanarMatching.id c
  · obtain ⟨N, M, b, a, hp, hset⟩ := exists_straightPicture c
    have hinj : Injective (stripRow (WRT.cableRow (3 / 2) c)) := fun r r' h =>
      (WRT.cableRow_spec hlam c).2 (by simp only [stripRow] at h; linarith)
    have hT := Canon.Skein.BoxAlgebra.isPlanarTangle_segments hinj (a := -1) (b := 1) (by norm_num)
    refine ⟨_, N, M, b, a, hv ▸ hT, fun w hw => ⟨?_, hT.level_mem hw⟩,
      fun _ => ⟨(stickSet_straight c).symm ▸ hp, fun _ => hset, fun h => absurd hv h⟩⟩
    obtain ⟨r, hr⟩ := mem_iUnion.1 hw
    have h := (WRT.cableRow_spec hlam c).1 r
    rw [(Canon.Skein.mem_graphPiece.1 hr).2, stripRow, abs_div, abs_two]
    linarith
  obtain ⟨i, i', hi, hvi⟩ := PlanarMatching.exists_adjacent_of_ne_id v hv
  obtain ⟨n, rfl⟩ : ∃ n, c = n + 2 := ⟨c - 2, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k : Fin (n + 1), k.castSucc = i := ⟨⟨i, by omega⟩, rfl⟩
  obtain rfl : i' = k.succ := Fin.ext (by simpa using hi)
  obtain ⟨D, rfl⟩ := PlanarMatching.exists_eq_insertCap v k hvi
  rw [← (PlanarMatching.capAt_comp k D).1] at hv ⊢
  obtain ⟨K, γ, w₀, w, hK, hγ, hT, hW1, hconn, hcol, hshare⟩ := exists_stickArcs hlam k D
  set W : Set (ℝ × ℝ) := ((⋃ z, K z '' Icc 0 1) ∪ ⋃ j, graphPiece (fun _ =>
      stripRow (WRT.cableRow (3 / 2) (n + 2)) (PlanarMatching.skipEquiv k (.inr j))) (-1)
        (-(1 / 4))) ∪ ⋃ z, γ z '' Icc 0 1
  refine ⟨W, ?_⟩
  have hlev : ∀ u ∈ W, |u.1| < 1 ∧ u.2 ∈ Icc (-1 : ℝ) 1 := fun u hu =>
    ⟨hW1 u hu, hT.level_mem hu⟩
  by_cases hc : Even (n + 2)
  swap
  · exact ⟨0, 0, Fin.elim0, Fin.elim0, hT, hlev, fun h => absurd h hc⟩
  obtain ⟨hweb, hwin⟩ := hasWeb_stickArcs hK hγ hcol
  obtain ⟨ι, _, succ, δ, hδ⟩ := exists_stickTrack hc hweb hwin
  have hend : ∀ r, r = k.castSucc ∨ r = k.succ →
      (stripRow (WRT.cableRow (3 / 2) (n + 2)) r, -1) ∈ ⋃ z, K z '' Icc 0 1 := fun r hr => by
    obtain ⟨s, rfl⟩ : ∃ s, PlanarMatching.skipEquiv k (.inl s) = r :=
      hr.elim (fun h => ⟨0, h ▸ Fin.ext (by simp)⟩) fun h => ⟨1, h ▸ Fin.ext (by simp)⟩
    exact mem_iUnion.2 ⟨.inl s, 0, left_mem_Icc.2 zero_le_one, hK.apply_zero _⟩
  obtain ⟨hconn', hguard⟩ := stickSet_turnback k hconn
    (subset_union_left.trans subset_union_left : _ ⊆ W) hcol hshare hend
  obtain ⟨N, M, b, a, hp, hsub⟩ := hδ.exists_isFlatPicture (isOpen_columnGuard _ _ _ _) hguard
  exact ⟨N, M, b, a, hT, hlev,
    fun _ => ⟨hp, fun h => absurd h hv, fun _ => ⟨k.castSucc, k.succ, by simp, hconn', hsub⟩⟩⟩

end GilmerMasbaum

end
