/-
The bottom of a picture with legs cut just below the holes.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.PointNets.Nets

/-!
# The bottom below the holes

Above the level `-21 / 20` the bottom of a picture with legs consists of upright segments over all
places of its row.  Cut at `-51 / 50`, below the holes, and read in coordinates which are affine
near the cut, it is still a tangle of its matching, in the strip from `-1` to `1`.

## Main definitions

* `Canon.BHMVPlanar.bottomChart g p`: the coordinates.
* `Canon.BHMVPlanar.cutBottom a c D`: the cut bottom.

## Main results

* `Canon.BHMVPlanar.isPlanarTangle_cutBottom`
-/

noncomputable section

open Set Function Real
open Canon.PlanarMatching (petalSize bundleSize rowMap)
open Canon.Skein (IsPlanarTangle)
open Canon.Skein.Encircling (capCurve capSet capDepth capHeight)

namespace Canon.BHMVPlanar

variable {g n : ℕ} {a : Fin g → ℕ} {c : Fin n → ℕ}
  {D : PlanarMatching 0 (petalSize a + bundleSize c)}

/-- A point of the bottom above `-21 / 20` lies over a place of the row. -/
theorem exists_row_of_mem_pictureBottom {q : ℝ × ℝ} (hq : q ∈ pictureBottom a c D)
    (h : -(21 / 20) < q.2) : ∃ r, q.1 = legRowOf a c r := by
  obtain ⟨i, H, e, hH, -, -, hend⟩ := mem_capsBelow hq
  rcases hend with h1 | h1 | h1
  · exact ⟨i, h1⟩
  · exact ⟨_, h1⟩
  · have h5 := five_le_capDepth (i := i) (k := rowMap D i) (PlanarMatching.rowMap_ne D i).symm
    have := (deepLevel_bounds (petalSize a) (show -H ≤ -1 by linarith [hH.1])).2 (by linarith)
    linarith

/-- The bottom lies below the cut and above `-3 / 2`. -/
theorem snd_mem_of_mem_pictureBottom {q : ℝ × ℝ} (hq : q ∈ pictureBottom a c D) :
    q.2 ∈ Ioc (-(3 / 2) : ℝ) (-(4 / 5)) := by
  obtain ⟨i, H, e, hH, -⟩ := mem_capsBelow hq
  exact e ▸ (deepLevel_bounds (petalSize a) (show -H ≤ -1 by linarith [hH.1])).1

/-- Over every place of the row the bottom has the segment above `-21 / 20`. -/
theorem row_mem_pictureBottom (r : Fin (petalSize a + bundleSize c)) {y : ℝ}
    (hy : y ∈ Icc (-(21 / 20) : ℝ) (-(4 / 5))) : (legRowOf a c r, y) ∈ pictureBottom a c D := by
  set d := capDepth r (rowMap D r)
  have h5 : 5 ≤ d := five_le_capDepth (PlanarMatching.rowMap_ne D r).symm
  have hcont : ContinuousOn (fun t => deepLevel (petalSize a) (-capHeight d t)) (Icc (1 / 6) (4 / 9)) :=
    ((contDiff_deepLevel (petalSize a)).continuous.comp
      (by unfold capHeight Skein.Encircling.capRound Skein.Encircling.capShare; fun_prop :
        Continuous fun t => -capHeight d t)).continuousOn
  have h6 : deepLevel (petalSize a) (-capHeight d (1 / 6)) = -(4 / 5) := by
    rw [Skein.Encircling.capHeight_of_le_third d (by norm_num),
      deepLevel_of_le (petalSize a) (by norm_num), show -((6 : ℝ) * (1 / 6)) = -1 by norm_num]
    exact (petalProfile_spec (petalSize a)).2.2.2.2.1
  have h4 : deepLevel (petalSize a) (-capHeight d (4 / 9)) ≤ -(21 / 20) := by
    have := (Skein.Encircling.capHeight_mem_band d le_rfl (show (4 / 9 : ℝ) ≤ 5 / 9 by norm_num)).1
    exact (deepLevel_bounds (petalSize a) (by linarith)).2 (by linarith)
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc' (by norm_num) hcont
    (show y ∈ Icc _ _ from ⟨h4.trans hy.1, hy.2.trans h6.ge⟩)
  refine ⟨capCurve (legRowOf a c) (-1) r (rowMap D r) t,
    mem_iUnion.2 ⟨r, t, ⟨ht.1, by linarith [ht.2]⟩, rfl⟩, ?_⟩
  simp only [capCurve, (Skein.Encircling.capTurn_spec t).2.1 ht.2, neg_one_mul, mul_zero, add_zero]
  exact Prod.ext rfl e

/-- The levels which bring the cut of the row down below the holes and keep what is deeper. -/
def lowerCut (y : ℝ) : ℝ := min y (-(209 / 200) + 5 / 49 * (y + 209 / 200))

theorem continuous_lowerCut : Continuous lowerCut := continuous_id.min (by fun_prop)

theorem strictMono_lowerCut : StrictMono lowerCut :=
  fun s t h => lt_min (min_lt_of_left_lt h) (min_lt_of_right_lt (by linarith))

/-- The coordinates of the box below the holes: a coordinate across and the height. -/
def bottomChart (f : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (f p.1, 2 * p.2 + 76 / 25)

theorem bottomChart_injective {f : ℝ → ℝ} (hf : Injective f) : Injective (bottomChart f) :=
  fun p q h => Prod.ext (hf (congrArg Prod.fst h))
    (by simpa [bottomChart] using congrArg Prod.snd h)

/-- The bottom below the holes in the coordinates of the box. -/
def cutBottom (f : ℝ → ℝ) (a : Fin g → ℕ) (c : Fin n → ℕ)
    (D : PlanarMatching 0 (petalSize a + bundleSize c)) : Set (ℝ × ℝ) :=
  bottomChart f '' (pictureBottom a c D ∩ {p | p.2 ≤ -(51 / 50)})

/-- **The cut bottom is a tangle of the matching** in the strip. -/
theorem isPlanarTangle_cutBottom {f : ℝ → ℝ} (hfc : Continuous f) (hfi : Injective f) :
    IsPlanarTangle Fin.elim0 (f ∘ legRowOf a c) (-1) 1 (cutBottom f a c D) D 0 := by
  have hT := isPlanarTangle_pictureBottom D
  set F : ℝ × ℝ → ℝ × ℝ := fun p => bottomChart f (p.1, lowerCut p.2) with hf
  have hbend : ∀ y : ℝ, y ≤ -(209 / 200) → lowerCut y = y := fun y hy =>
    min_eq_left (by linarith)
  have hcut : lowerCut (-(4 / 5)) = -(51 / 50) := by
    rw [lowerCut, min_eq_right] <;> norm_num
  have himg : F '' pictureBottom a c D = cutBottom f a c D := by
    rw [cutBottom, hf, ← image_image (bottomChart f) fun p : ℝ × ℝ => (p.1, lowerCut p.2)]
    refine congrArg _ (Subset.antisymm ?_ ?_)
    · rintro _ ⟨q, hq, rfl⟩
      have hle : lowerCut q.2 ≤ -(51 / 50) :=
        hcut ▸ strictMono_lowerCut.monotone (snd_mem_of_mem_pictureBottom hq).2
      refine ⟨?_, hle⟩
      show (q.1, lowerCut q.2) ∈ pictureBottom a c D
      rcases le_or_gt q.2 (-(209 / 200)) with h | h
      · rwa [hbend _ h]
      · obtain ⟨r, hr⟩ := exists_row_of_mem_pictureBottom hq (by linarith)
        have := strictMono_lowerCut h
        rw [hbend _ le_rfl] at this
        exact hr ▸ row_mem_pictureBottom r ⟨by linarith, by linarith⟩
    · rintro q ⟨hq, hle⟩
      rcases le_or_gt q.2 (-(209 / 200)) with h | h
      · exact ⟨q, hq, Prod.ext rfl (hbend _ h)⟩
      · obtain ⟨r, hr⟩ := exists_row_of_mem_pictureBottom hq (by linarith)
        have hle' : q.2 ≤ -(51 / 50) := hle
        obtain ⟨y, hy, e⟩ := intermediate_value_Icc (show (-(209 / 200) : ℝ) ≤ -(4 / 5) by norm_num)
          continuous_lowerCut.continuousOn
          (show q.2 ∈ Icc _ _ from ⟨(hbend _ le_rfl).le.trans h.le, hcut ▸ hle'⟩)
        exact ⟨(q.1, y), hr ▸ row_mem_pictureBottom r ⟨by linarith [hy.1], hy.2⟩,
          Prod.ext rfl e⟩
  rw [← himg]
  refine hT.imageOn ?_ ?_ (fun i => i.elim0) (fun r => ?_) fun p hp => ?_
  · exact ((hfc.comp continuous_fst).prodMk
      (((continuous_lowerCut.comp continuous_snd).const_mul 2).add continuous_const)).continuousOn
  · intro p _ q _ e
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (bottomChart_injective hfi e)
    exact Prod.ext e1 (strictMono_lowerCut.injective e2)
  · exact Prod.ext rfl (by simp [hf, bottomChart, hcut]; norm_num)
  · obtain ⟨h0, h1⟩ := snd_mem_of_mem_pictureBottom hp
    have hlo : -(3 / 2) < lowerCut p.2 := by
      rw [← hbend (-(3 / 2)) (by norm_num)]
      exact strictMono_lowerCut h0
    have hhi : lowerCut p.2 ≤ -(51 / 50) := hcut ▸ strictMono_lowerCut.monotone h1
    simp only [hf, bottomChart, mem_Icc]
    refine ⟨⟨by linarith, by linarith⟩, fun h => by linarith, fun h => ?_⟩
    exact strictMono_lowerCut.injective (hcut.symm ▸ by linarith)

/-- The cut bottom lies in the strip, if the places of the row do. -/
theorem abs_fst_lt_of_mem_cutBottom {f : ℝ → ℝ} (hf : Monotone f)
    (hrow : ∀ r, |f (legRowOf a c r)| < 1) {w : ℝ × ℝ} (hw : w ∈ cutBottom f a c D) :
    |w.1| < 1 := by
  obtain ⟨q, ⟨hq, -⟩, rfl⟩ := hw
  obtain ⟨i, H, -, -, ⟨hX₁, hX₂⟩, -, -⟩ := mem_capsBelow hq
  obtain ⟨h1, h2⟩ := abs_lt.1 (hrow i)
  obtain ⟨h3, h4⟩ := abs_lt.1 (hrow (rowMap D i))
  exact abs_lt.2 ⟨(lt_min h1 h3).trans_le ((hf.map_min).ge.trans (hf hX₁)),
    ((hf hX₂).trans hf.map_max.le).trans_lt (max_lt h2 h4)⟩

end Canon.BHMVPlanar

end
