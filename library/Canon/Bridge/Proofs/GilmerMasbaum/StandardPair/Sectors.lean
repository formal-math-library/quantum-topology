/-
The legs across the slice of a standard pair, and the tangles they give.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.StandardPair.Rim
import Canon.Lemmas.Skein.Relative.Reparam
import Canon.Lemmas.WRT.PointStateSpace.Relabel

/-!
# The sectors across the slice

The legs of the pictures of banded points lie, round the crossing height, in sectors: the points
`(s y, y, 1/2)` for the slopes `s` of the strands of the cables.  When the surface is collared so
that the intervals run along the rim with the slopes of their slots, the slice at a depth near
the rim meets every sector in one arc, over the strand of the same slope.  So a set which near the
slice consists of the sectors alone gives, cut there, tangles of the two pieces.

## Main definitions

* `GilmerMasbaum.sectorPoint`, `GilmerMasbaum.sectorSet`: the sectors.
* `GilmerMasbaum.sectorHeight`: the height at which a depth crosses a sector.

## Main results

* `GilmerMasbaum.exists_standardPosition`: the collar and the depth.
* `GilmerMasbaum.sectorPoint_mem_collarCore_iff`, `GilmerMasbaum.sectorPoint_mem_frontier_iff`.
* `GilmerMasbaum.isTangle_innerPiece_sectors`, `GilmerMasbaum.isTangle_outerPiece_sectors`.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace GilmerMasbaum

open Canon (standardHandlebodyUnion openUnitInterval IsBoundaryCollar standardHandlebodyOrientation)
open Canon.HandlebodyProfile (Surface profile)
open Canon.BHMVPlanar (crossHeight crossWindow slopeBase slopeSpan strandSlope rimSlope IsThin
  rimPoint)
open BordismB (ExtendedSurface)

variable {g n : ℕ} {c : Fin n → ℕ} {ε : ℝ}

/-- The point at height `y` of the plane one half on the ray of slope `x / y = s`. -/
def sectorPoint (s y : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[s * y, y, 1 / 2]

/-- The height at which the depth `w` crosses the ray of slope `s`. -/
def sectorHeight (g : ℕ) (w s : ℝ) : ℝ := rimRadius g w / √(1 + s ^ 2)

/-- The sectors of the strands of the cables of half width `ε` round the crossing height. -/
def sectorSet (g : ℕ) (c : Fin n → ℕ) (ε : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {v | ∃ i, ∃ k : Fin (c i), ∃ t ∈ Icc (-1 : ℝ) 1, ∃ y, |y - crossHeight g| ≤ crossWindow g ∧
    sectorPoint (strandSlope g c i k - ε * t) y = v}

/-- A point of a sector on its ray. -/
theorem sectorPoint_eq_rayPoint (s y : ℝ) :
    sectorPoint s y = rayPoint s (y * √(1 + s ^ 2)) := by
  have := (sqrt_one_add_sq_pos s).ne'
  simp [sectorPoint, rayPoint, mul_div_assoc, this]

/-- The crossing of a depth is the point at its radius. -/
theorem sectorPoint_sectorHeight (g : ℕ) (w s : ℝ) :
    sectorPoint s (sectorHeight g w s) = rayPoint s (rimRadius g w) := by
  rw [sectorPoint_eq_rayPoint, sectorHeight, div_mul_cancel₀ _ (sqrt_one_add_sq_pos s).ne']

/-- The crossing height is smooth in the slope. -/
theorem contDiff_sectorHeight (g : ℕ) (w : ℝ) : ContDiff ℝ ∞ (sectorHeight g w) :=
  contDiff_const.div ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun s => by
    show (1 : ℝ) + s ^ 2 ≠ 0
    positivity) fun s => (sqrt_one_add_sq_pos s).ne'

/-- The slopes of the strands lie in the interval of the slopes. -/
theorem strandSlope_sub_mem (hε : IsThin g c ε) (i : Fin n) (k : Fin (c i)) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) :
    strandSlope g c i k - ε * t ∈ Icc (slopeBase g) (slopeBase g + slopeSpan g) := by
  rw [← Canon.BHMVPlanar.rimSlope_cableStrand ε i k ht]
  obtain ⟨h1, h2⟩ :=
    Canon.BHMVPlanar.rimSlope_mem hε i (Skein.cableStrand_mem_Icc k ht)
  obtain ⟨h3, h4, -⟩ := Canon.BHMVPlanar.slotStart_mem (g := g) i
  exact ⟨by linarith, by linarith⟩

/-- A depth near the rim crosses the slopes inside the window. -/
theorem abs_sectorHeight_sub_lt {w s : ℝ} (hs : s ∈ Icc (slopeBase g) (slopeBase g + slopeSpan g))
    (hw : (3 * (g : ℝ) + 2) ^ 2 - crossWindow g < rimRadius g w ^ 2) :
    |sectorHeight g w s - crossHeight g| < crossWindow g := by
  obtain ⟨hρ, hρR, -, -⟩ := rimRadius_spec g w
  have hW := Canon.BHMVPlanar.crossWindow_mem g
  have hH := Canon.BHMVPlanar.crossHeight_mem g
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + s ^ 2 by positivity)
  have hY : sectorHeight g w s ^ 2 * (1 + s ^ 2) = rimRadius g w ^ 2 := by
    rw [sectorHeight, div_pow, hsq, div_mul_cancel₀ _ (by positivity)]
  have hY0 : 0 ≤ sectorHeight g w s := (div_pos hρ (sqrt_one_add_sq_pos s)).le
  have hlo := Canon.BHMVPlanar.sq_leg_lt hs (y := crossHeight g - crossWindow g)
    (by linarith [hH.1, hW.2]) le_rfl
  have hhi := Canon.BHMVPlanar.lt_sq_leg hs.1 (y := crossHeight g + crossWindow g) le_rfl
  rw [Canon.BHMVPlanar.legLevel_of_abs_le (by simp [abs_of_pos hW.1])] at hlo
  rw [Canon.BHMVPlanar.legLevel_of_abs_le (by simp [abs_of_pos hW.1])] at hhi
  have hR2 := pow_lt_pow_left₀ hρR hρ.le two_ne_zero
  rw [abs_lt]
  constructor <;> by_contra! h
  · have := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hY0 (show sectorHeight g w s ≤ crossHeight g - crossWindow g by linarith) 2)
      (show (0 : ℝ) ≤ 1 + s ^ 2 by positivity)
    linarith
  · have := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (show (0 : ℝ) ≤ crossHeight g + crossWindow g by linarith [hH.1, hW.1])
        (show crossHeight g + crossWindow g ≤ sectorHeight g w s by linarith) 2)
      (show (0 : ℝ) ≤ 1 + s ^ 2 by positivity)
    linarith [hW.1]

/-- In the window only the rim bends the profile along a sector. -/
theorem profile_sectorPoint {y s : ℝ} (hy : |y - crossHeight g| ≤ crossWindow g) :
    profile g (rayPoint s (y * √(1 + s ^ 2))) = rayLevel g (y * √(1 + s ^ 2)) := by
  refine profile_rayPoint_of_high ?_
  rw [← sectorPoint_eq_rayPoint]
  show 3 / 2 ≤ y ^ 2
  nlinarith [(abs_le.1 hy).1, (Canon.BHMVPlanar.crossHeight_mem g).1,
    (Canon.BHMVPlanar.crossWindow_mem g).2]

section Collar

variable {S : BordismB.ClosedOrientedManifold 2}
  {e : S.toOther.reverse.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Surface g}
  (he : Canon.IsOrientationPreserving S.toOther.reverse.orientation
    (Canon.StandardCollar.orientation g) e)
  {w s y : ℝ} (hy : |y - crossHeight g| ≤ crossWindow g)

include hy in
/-- The radius of a point of a sector in the window is not negative. -/
theorem sectorRadius_nonneg : 0 ≤ y * √(1 + s ^ 2) := by
  refine mul_nonneg ?_ (Real.sqrt_nonneg _)
  linarith [(abs_le.1 hy).1, (Canon.BHMVPlanar.crossHeight_mem g).1,
    (Canon.BHMVPlanar.crossWindow_mem g).2]

variable (e) in
include hy in
/-- **The core along a sector**: below the crossing height. -/
theorem sectorPoint_mem_collarCore_iff :
    sectorPoint s y ∈ collarCore (rimCollar e) w ↔ y ≤ sectorHeight g w s := by
  rw [sectorPoint_eq_rayPoint, rayPoint_mem_collarCore_iff e w (sectorRadius_nonneg hy)
    (profile_sectorPoint hy), sectorHeight, le_div_iff₀ (sqrt_one_add_sq_pos s)]

include he hy in
/-- **The open core along a sector**: strictly below the crossing height. -/
theorem sectorPoint_mem_openCore_iff :
    sectorPoint s y ∈ openCore (rimCollar e) w ↔ y < sectorHeight g w s := by
  rw [sectorPoint_eq_rayPoint, rayPoint_mem_openCore_iff e he w (sectorRadius_nonneg hy)
    (profile_sectorPoint hy), sectorHeight, lt_div_iff₀ (sqrt_one_add_sq_pos s)]

include he hy in
/-- **The frontier of the core along a sector**: the crossing height. -/
theorem sectorPoint_mem_frontier_iff :
    sectorPoint s y ∈ frontier (collarCore (rimCollar e) w) ↔ y = sectorHeight g w s := by
  have hc := isBoundaryCollar_rimCollar e he
  rw [(isCompact_collarCore hc w).isClosed.frontier_eq, interior_collarCore hc, mem_sdiff,
    sectorPoint_mem_collarCore_iff e hy, sectorPoint_mem_openCore_iff he hy, not_lt]
  exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

end Collar

variable {S : ExtendedSurface}

/-- **The standard position.**  The intervals of banded points run along the rim with the slopes
of their slots, and a depth is past a given compact part of the handlebody, with room, and crosses
every sector in the window. -/
theorem exists_standardPosition (P : WRT.BandedPoints S)
    (e₀ : S.surface.toOther.reverse.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Surface g)
    (he₀ : Canon.IsOrientationPreserving S.surface.toOther.reverse.orientation
      (Canon.StandardCollar.orientation g) e₀)
    (hε : IsThin g P.colour ε) {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K)
    (hKg : K ⊆ (standardHandlebodyUnion [g] : Set (EuclideanSpace ℝ (Fin 3)))) :
    ∃ e : S.surface.toOther.reverse.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Surface g,
      Canon.IsOrientationPreserving S.surface.toOther.reverse.orientation
        (Canon.StandardCollar.orientation g) e ∧
      (∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
        e (P.interval i t) = rimPoint g (rimSlope g P.colour ε i t)) ∧
      ∃ w : ℝ, K ⊆ openCore (rimCollar e) (w + 1) ∧
        ∀ b ≤ w + 1, (3 * (g : ℝ) + 2) ^ 2 - crossWindow g < rimRadius g b ^ 2 := by
  obtain ⟨e, he, hpos⟩ := exists_diffeomorph_rimSlopes P e₀ he₀
    (σ := fun i => rimSlope g P.colour ε i) (fun i => Canon.BHMVPlanar.contDiff_rimSlope _ ε i)
    (fun i t _ => (Canon.BHMVPlanar.deriv_rimSlope_neg hε i t).ne)
    fun i j t ht u hu h => Canon.BHMVPlanar.rimSlope_inj hε ht hu h
  have hW := Canon.BHMVPlanar.crossWindow_mem g
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hpos' : 0 ≤ (3 * (g : ℝ) + 2) ^ 2 - crossWindow g := by nlinarith [hW.2]
  obtain ⟨a, ha⟩ := exists_depth e he hK hKg (r₀ := √((3 * (g : ℝ) + 2) ^ 2 - crossWindow g)) (by
    rw [Real.sqrt_lt' (by positivity)]
    linarith [hW.1])
  refine ⟨e, he, hpos, a - 1, by rw [sub_add_cancel]; exact (ha a le_rfl).1, fun b hb => ?_⟩
  rw [← Real.sq_sqrt hpos']
  exact pow_lt_pow_left₀ (ha b (by linarith)).2 (Real.sqrt_nonneg _) two_ne_zero

variable {P : WRT.BandedPoints S}
  {e : S.surface.toOther.reverse.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Surface g}
  (he : Canon.IsOrientationPreserving S.surface.toOther.reverse.orientation
    (Canon.StandardCollar.orientation g) e)
  (hpos : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
    e (P.interval i t) = rimPoint g (rimSlope g P.colour ε i t))

include hpos in
/-- The strands of the cables at a depth are the crossings of their sectors. -/
theorem lineCollar_cable (w : ℝ) (j : Fin P.strandCount) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    lineCollar (rimCollar e) (w, P.cable j t) =
      sectorPoint
        (strandSlope g P.colour (finSigmaFinEquiv.symm j).1 (finSigmaFinEquiv.symm j).2 - ε * t)
        (sectorHeight g w (strandSlope g P.colour (finSigmaFinEquiv.symm j).1
          (finSigmaFinEquiv.symm j).2 - ε * t)) := by
  rw [sectorPoint_sectorHeight, ← Canon.BHMVPlanar.rimSlope_cableStrand ε _ _ ht]
  exact lineCollar_rimCollar e (hpos _ _ (Skein.cableStrand_mem_Icc _ ht)) w

include hpos in
/-- **Near the slice a set is the cables** if it is the sectors there. -/
theorem lineCollar_mem_sectorSet_union_iff (hε : IsThin g P.colour ε)
    {A : Set (EuclideanSpace ℝ (Fin 3))} {b : ℝ}
    (hb : (3 * (g : ℝ) + 2) ^ 2 - crossWindow g < rimRadius g b ^ 2) {x : S.surface.carrier}
    (hA : lineCollar (rimCollar e) (b, x) ∉ A) :
    lineCollar (rimCollar e) (b, x) ∈ sectorSet g P.colour ε ∪ A ↔ x ∈ P.cableSet := by
  constructor
  · rintro (⟨i, k, t, ht, y, hy, hv⟩ | h)
    · rw [sectorPoint_eq_rayPoint] at hv
      obtain ⟨-, hx⟩ := (lineCollar_eq_rayPoint_iff e (sectorRadius_nonneg hy)
        (profile_sectorPoint hy) b x).1 hv.symm
      have key : ∀ z : Σ i, Fin (P.colour i), z = ⟨i, k⟩ →
          P.interval z.1 (Skein.cableStrand _ z.2 t) =
            P.interval i (Skein.cableStrand _ k t) := by
        rintro _ rfl
        rfl
      refine ⟨finSigmaFinEquiv ⟨i, k⟩, t, ht, EquivLike.injective e ?_⟩
      rw [hx, show P.cable (finSigmaFinEquiv ⟨i, k⟩) t = _ from
          key _ (finSigmaFinEquiv.symm_apply_apply _),
        hpos _ _ (Skein.cableStrand_mem_Icc k ht),
        Canon.BHMVPlanar.rimSlope_cableStrand ε i k ht]
    · exact absurd h hA
  · rintro ⟨j, t, ht, rfl⟩
    refine Or.inl ⟨_, _, t, ht, _, ?_, (lineCollar_cable hpos b j ht).symm⟩
    exact (abs_sectorHeight_sub_lt (strandSlope_sub_mem hε _ _ ht) hb).le

variable {p₀ : standardHandlebodyUnion [g]} {w : ℝ} (hε : IsThin g P.colour ε)
  (hw : ∀ b ≤ w + 1, (3 * (g : ℝ) + 2) ^ 2 - crossWindow g < rimRadius g b ^ 2)
  {A : Set (EuclideanSpace ℝ (Fin 3))}
  (hA : ∀ v ∈ A, v ∈ openCore (rimCollar e) (w + 1) ∨ v ∉ standardHandlebodyUnion [g])

include he hA in
/-- A set away from the slice misses the collar up to one unit deeper. -/
theorem lineCollar_notMem_of_away {b : ℝ} (hb : b ≤ w + 1) (x : S.surface.carrier) :
    lineCollar (rimCollar e) (b, x) ∉ A := fun h => by
  rcases hA _ h with h' | h'
  · rw [lineCollar_mem_openCore_iff (isBoundaryCollar_rimCollar e he)] at h'
    exact absurd h' (not_lt.2 hb)
  · exact h' (rimCollar e (x, Canon.StandardPair.height b)).2

variable [Nonempty S.surface.carrier]

include hpos hε hw hA in
/-- **The inner tangle.**  The part in the core of a set which is the sectors near the slice, if a
relative link ending at the crossings, is a tangle of the inner piece. -/
theorem isTangle_innerPiece_sectors
    (hK : Skein.Directed.IsRelLink (𝓡 3) (collarCore (rimCollar e) w)
      (fun j t => lineCollar (rimCollar e) (w, P.cable j t))
      ((sectorSet g P.colour ε ∪ A) ∩ collarCore (rimCollar e) w)) :
    P.IsTangle (innerPiece (isBoundaryCollar_rimCollar e he) p₀ w).toBordismB.inCollar
      (innerMap (isBoundaryCollar_rimCollar e he) w ⁻¹'
        ((sectorSet g P.colour ε ∪ A) ∩ collarCore (rimCollar e) w)) := by
  refine isTangle_innerPiece (isBoundaryCollar_rimCollar e he) w P hK
    ⟨1, one_pos, fun u x hu hu' => ?_⟩
  have hb : w + u ≤ w + 1 := by linarith
  rw [mem_inter_iff, lineCollar_mem_collarCore_iff (isBoundaryCollar_rimCollar e he),
    lineCollar_mem_sectorSet_union_iff hpos hε (hw _ hb)
      (lineCollar_notMem_of_away he hA hb x)]
  exact and_iff_left (le_add_of_nonneg_right hu)

include hpos hε hw hA in
/-- **The outer tangle.**  The part outside the core of a set which is the sectors near the slice,
if a relative link ending at the crossings, the framed points directed against the cables as a cut
gives them, is a tangle of the outer piece. -/
theorem isTangle_outerPiece_sectors (hp₀ : p₀ ∉ range (rimCollar e))
    (hL : Skein.Directed.IsRelLink (𝓡 3) (closure (collarCore (rimCollar e) w)ᶜ)
      (fun j t => lineCollar (rimCollar e) (w, P.cable j (-t)))
      ((sectorSet g P.colour ε ∪ A) ∩ closure (collarCore (rimCollar e) w)ᶜ)) :
    P.IsTangle (outerPiece (isBoundaryCollar_rimCollar e he) hp₀ w).toBordismB.outCollar
      (outerMap (isBoundaryCollar_rimCollar e he) hp₀ w ⁻¹'
        ((sectorSet g P.colour ε ∪ A) ∩ (openCore (rimCollar e) w)ᶜ)) := by
  rw [closure_compl, interior_collarCore (isBoundaryCollar_rimCollar e he)] at hL
  have hL' := hL.comp_neg
  simp only [neg_neg] at hL'
  refine isTangle_outerPiece (isBoundaryCollar_rimCollar e he) hp₀ w P hL'
    ⟨1, one_pos, fun u x hu hu' => ?_⟩
  have hb : w - u ≤ w + 1 := by linarith
  rw [mem_inter_iff, mem_compl_iff,
    lineCollar_mem_openCore_iff (isBoundaryCollar_rimCollar e he),
    lineCollar_mem_sectorSet_union_iff hpos hε (hw _ hb)
      (lineCollar_notMem_of_away he hA hb x)]
  exact and_iff_left (not_lt.2 (sub_le_self w hu))

end GilmerMasbaum

end
