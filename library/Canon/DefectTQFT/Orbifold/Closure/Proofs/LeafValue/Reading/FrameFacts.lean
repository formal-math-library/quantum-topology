/-
The frame of a leaf at the points of its lens.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.FrameExcess
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.UprightCollarLeaf

/-!
# The frame at the points of a lens

The page places of the lens are in the domain of the fan, the fan box is smooth there, and the
lower part of space has its excess above the level of one half and its time near the middle.

## Main results

* `FurtherProofs.Orbifold.pagePlace_mem_of_lens`: the page places are in the domain.
* `FurtherProofs.Orbifold.lowerPart_excess`: the excess and the time in the lower part.
-/

open Set Filter Function Topology DefectTQFT RibbonGraphB FieldTheoryResults.Orbifold
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (straightPoint centroid)
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (openHexagon)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (restPath rowTable slots)
open SkeinStructure.GraphBasis (Model.openSolid)
open Canon.HandlebodyProfile (edge)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.Orbifold

variable {g n : ℕ} {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)} {h : 1 + g ≤ g + 2}
  {K : ℝ × ℝ × ℝ → ℂ}

/-- The straight point of a point of the lens is its chart. -/
theorem straightPoint_lens (t m : ℝ) (p : ℝ × ℝ × ℝ) :
    straightPoint (lensPlace K t m p) = K p :=
  Complex.ext rfl rfl

/-- **The page places of the points of a lens are in the domain of the fan.** -/
theorem pagePlace_mem_of_lens (hδ : IsRegionPattern g δ) (hK : IsRegionChart h δ K) {t m : ℝ}
    {p : ℝ × ℝ × ℝ} (hp : p ∈ lensPlace K t m '' openRounded g ∨ ∃ x : RegionIndex g,
      straightPoint p = centroid (slots (g + 2)) (rowTable (g + 2) (regionTri h x)) ∧
        p.2.2 ∈ ({t, m} : Set ℝ)) :
    pagePlace (g + 2) (straightPoint p) ∈ fanDomain := by
  obtain ⟨q, hq, e⟩ : ∃ q ∈ openRounded g, K q = straightPoint p := by
    rcases hp with ⟨q, hq, rfl⟩ | ⟨x, hx, -⟩
    · exact ⟨q, hq, (straightPoint_lens t m q).symm⟩
    · obtain ⟨q, hq, e⟩ := hK.middle_zeroHeight hδ x
      exact ⟨q, hq, (congrArg Prod.fst e).trans hx.symm⟩
  rw [← e]
  obtain ⟨x, b, eb, hlt⟩ := hK.image_inside.subset (mem_image_of_mem _ hq)
  have hi := (hK.profile_pos_iff x b).1 ((sq_nonneg _).trans_lt hlt)
  rw [eb] at hi
  exact pagePlace_mem_fanDomain hi.2.1

/-- The page place is smooth in the straight point. -/
theorem contDiff_pagePlace_straightPoint (n : ℕ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => pagePlace n (straightPoint p) := by
  have hp : ContDiff ℝ ∞ (pagePlace n) :=
    (contDiff_const.sub (contDiff_const.mul Complex.imCLM.contDiff)).prodMk
      ((contDiff_const.mul (contDiff_const.mul
        (Complex.reCLM.contDiff.sub contDiff_const))).add contDiff_const)
  exact hp.comp (Complex.equivRealProdCLM.symm.contDiff.comp
    (contDiff_fst.prodMk contDiff_snd.fst))

/-- The fan box is smooth over the domain of the fan. -/
theorem contDiffAt_fanBox_of_mem {Pf : ℝ → ℝ × ℝ → ℝ × ℝ} (hPf : IsPlanePath fanDomain Pf)
    (t m : ℝ) {p : ℝ × ℝ × ℝ} (hp : pagePlace n (straightPoint p) ∈ fanDomain) :
    ContDiffAt ℝ ∞ (fanBox n Pf t m) p := by
  have hq := (hPf.contDiffAt 1 hp).comp p (contDiff_pagePlace_straightPoint n).contDiffAt
  exact hq.fst.prodMk (hq.snd.prodMk
    ((contDiffAt_const.sub contDiffAt_snd.snd).div_const _))

/-- **In the lower part the excess is above the level of one half and the time near the
middle.** -/
theorem lowerPart_excess {μ : ℝ} {cl : ℝ → ℝ} (hc : IsBandLevel g μ cl) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ lowerPart hc) :
    cl (1 / 2) < planeProfile g (p.1, p.2.1) - p.2.2 ^ 2 ∧
      |p.2.2 / (2 * √edge)| < √(edge - cl (1 / 2)) / (2 * √edge) := by
  have hIcc : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hex : cl (1 / 2) < planeProfile g (p.1, p.2.1) - p.2.2 ^ 2 := by
    by_cases hs : p ∈ Model.openSolid g
    · have hs' : Canon.StandardCollar.level g / 2 <
          Canon.HandlebodyProfile.rounded g (Skein.ofCoords3 p) := hs
      have e : planeProfile g (p.1, p.2.1) =
          Canon.HandlebodyProfile.profile g (Skein.ofCoords3 p) :=
        Canon.HandlebodyProfile.profile_congr (by simp [Skein.ofCoords3])
          (by simp [Skein.ofCoords3])
      have hc0 : cl (1 / 2) < cl 0 :=
        hc.strictAntiOn (left_mem_Icc.2 zero_le_one) hIcc (by norm_num)
      rw [hc.zero] at hc0
      rw [e]
      simp only [Canon.HandlebodyProfile.rounded, Skein.ofCoords3] at hs'
      simp [Skein.ofCoords3] at hs' ⊢
      linarith
    · have hcl : p ∈ closedRounded g := (mem_closedRounded_iff p).2 (by
        have h1 : p.2.2 ^ 2 < planeProfile g (p.1, p.2.1) := hp.1
        have e : planeProfile g (p.1, p.2.1) =
            Canon.HandlebodyProfile.profile g (Skein.ofCoords3 p) :=
          Canon.HandlebodyProfile.profile_congr (by simp [Skein.ofCoords3])
            (by simp [Skein.ofCoords3])
        rw [e] at h1
        simp [Canon.HandlebodyProfile.rounded, Skein.ofCoords3] at h1 ⊢
        linarith)
      obtain ⟨z, hz⟩ := (range_bandMap hc).symm.subset
        (show (⟨p, hcl⟩ : closedRounded g) ∈ _ from hs)
      obtain rfl : (bandMap hc z).1 = p := congrArg Subtype.val hz
      have hlt := (bandMap_mem_lowerPart_iff hc z).1 hp
      rw [planeProfile_bandMap hc z]
      exact hc.strictAntiOn (BordismB.cylinderDiffeomorph (atomSurface g).surface z).1.2 hIcc hlt
  refine ⟨hex, ?_⟩
  have he : (0 : ℝ) < 2 * √edge := by positivity [Canon.HandlebodyProfile.edge_pos]
  rw [abs_div, abs_of_pos he]
  refine div_lt_div_of_pos_right ?_ he
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg _)
    (by linarith [planeProfile_le_edge (g := g) (p.1, p.2.1)])

end FurtherProofs.Orbifold

end
