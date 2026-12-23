/-
The collar of a smoothed gluing near the rim, seen from one side.
-/
import Canon.Lemmas.BordismPresentation.Signature.PieceGluing.CreaseChart
import Canon.Lemmas.BordismPresentation.Signature.PieceGluing.RimPatch
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.ProdMap

/-!
# One side of a rim

On the angle `s ≤ 0` the collar of the glued manifold near the rim is the collar of the side
after the right angle is opened and the patch is applied.

## Main definitions

* `BordismPresentation.Signature.flipRim`: `(t, (s, z)) ↦ (t, (-s, z))`.
* `BordismPresentation.Signature.sideMap c Ξ`: the collar of the side near the rim.
* `BordismPresentation.Signature.sideDomain D`: the points of the angle where it is defined.

## Main results

* `isOpen_image_sideMap`, `sideMap_mem_range_iff`.
* `eventually_sideMap_free`, `eventually_sideMap_inner`: its two germs.
* `preservesAt_sideMap`: off the seam it is an oriented local diffeomorphism.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace BordismPresentation.Signature

open _root_.Manifold
open _root_.BordismB (halfLine)

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {F : Type} [TopologicalSpace F] [ChartedSpace H' F]
  {PA : Type} [TopologicalSpace PA] [ChartedSpace H' PA]
  {P : Type}
  {EY : Type} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
  {HY : Type} [TopologicalSpace HY] {K : ModelWithCorners ℝ EY HY}
  {Z : Type} [TopologicalSpace Z] [ChartedSpace HY Z]
  {A : Type}

/-- The mirror of the coordinates around the rim. -/
def flipRim (r : EuclideanHalfSpace 1 × (ℝ × Z)) : EuclideanHalfSpace 1 × (ℝ × Z) :=
  (r.1, (-r.2.1, r.2.2))

omit [TopologicalSpace Z] in
/-- The mirror is an involution. -/
@[simp] theorem flipRim_flipRim (r : EuclideanHalfSpace 1 × (ℝ × Z)) : flipRim (flipRim r) = r := by
  simp [flipRim]

omit [ChartedSpace HY Z] in
/-- The mirror is continuous. -/
theorem continuous_flipRim : Continuous (flipRim (Z := Z)) :=
  continuous_fst.prodMk ((continuous_fst.comp continuous_snd).neg.prodMk continuous_snd.snd)

/-- The collar of a side near the rim. -/
def sideMap (c : EuclideanHalfSpace 1 × PA → A)
    (Ξ : EuclideanHalfSpace 1 × (ℝ × Z) → EuclideanHalfSpace 1 × PA)
    (r : EuclideanHalfSpace 1 × (ℝ × Z)) : A :=
  c (Ξ (unfoldChart r))

/-- The points of the angle whose unfolding lies in `D`. -/
def sideDomain (D : Set (EuclideanHalfSpace 1 × (ℝ × Z))) :
    Set (EuclideanHalfSpace 1 × (ℝ × Z)) :=
  {r | r.2.1 ≤ 0 ∧ unfoldChart r ∈ D}

variable {D : Set (EuclideanHalfSpace 1 × (ℝ × Z))} {ι : F → PA} {β : PA → P} {χ : ℝ × Z → P}
  {Ξ : EuclideanHalfSpace 1 × (ℝ × Z) → EuclideanHalfSpace 1 × PA} {q : ℝ × Z → F}
  {c : EuclideanHalfSpace 1 × PA → A}
  (hΞ : IsRimSide (J := J) K D ι β χ Ξ q)
include hΞ

section Topology

variable [TopologicalSpace A] [ChartedSpace (ModelProd (EuclideanHalfSpace 1) H') A]
  (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ c) (hi : Injective c)
include hc

/-- The collar of a side near the rim is continuous. -/
theorem continuousOn_sideMap : ContinuousOn (sideMap c Ξ) (sideDomain D) :=
  hc.isLocalHomeomorph.continuous.comp_continuousOn
    (hΞ.continuousOn.comp (continuousOn_unfoldChart.mono fun _ hr => hr.1) fun _ hr => hr.2)

/-- The collar of a side near the rim maps relatively open sets of the angle to open sets. -/
theorem isOpen_image_sideMap {O : Set (EuclideanHalfSpace 1 × (ℝ × Z))} (hO : IsOpen O) :
    IsOpen (sideMap c Ξ '' (O ∩ sideDomain D)) := by
  have h : sideMap c Ξ '' (O ∩ sideDomain D) = c '' (Ξ '' (D ∩ foldChart ⁻¹' O)) := by
    ext a
    constructor
    · rintro ⟨r, ⟨hr, hr0, hrD⟩, rfl⟩
      exact ⟨_, ⟨_, ⟨hrD, show foldChart (unfoldChart r) ∈ O by
        rwa [foldChart_unfoldChart hr0]⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨u, ⟨huD, huO⟩, rfl⟩, rfl⟩
      exact ⟨foldChart u, ⟨huO, foldChart_nonpos u, by rwa [unfoldChart_foldChart]⟩, by
        rw [sideMap, unfoldChart_foldChart]⟩
  rw [h]
  exact hc.isLocalHomeomorph.isOpenMap _
    (hΞ.isOpen_image _ inter_subset_left (hΞ.isOpen.inter (hO.preimage continuous_foldChart)))

omit [TopologicalSpace A] [ChartedSpace (ModelProd (EuclideanHalfSpace 1) H') A] hc in
/-- On the seam the collar of a side is the piece. -/
theorem sideMap_seam {r : EuclideanHalfSpace 1 × (ℝ × Z)} (hr : r ∈ sideDomain D)
    (h0 : r.2.1 = 0) :
    sideMap c Ξ r = c (halfLineMk 0, ι (q (halfLineCoord r.1, r.2.2))) := by
  have he : unfoldChart r = (halfLineMk 0, (halfLineCoord r.1, r.2.2)) := by
    rw [unfoldChart_of_le' (by rw [h0]; simpa using halfLineCoord_nonneg r.1), h0, neg_zero]
  have hm : (halfLineMk 0, (halfLineCoord r.1, r.2.2)) ∈ D := he ▸ hr.2
  have h1 := (hΞ.height_eq_zero_iff _ hm).2 (halfLineCoord_mk_of_nonneg le_rfl)
  have h2 := hΞ.piece _ hm (halfLineCoord_mk_of_nonneg le_rfl) (halfLineCoord_nonneg _)
  rw [sideMap, he, ← h2]
  congr 1
  refine Prod.ext ?_ rfl
  rw [← halfLineMk_coord (Ξ _).1, h1]

omit [TopologicalSpace A] [ChartedSpace (ModelProd (EuclideanHalfSpace 1) H') A] hc in
include hi in
/-- The collar of a side meets the piece exactly on the seam. -/
theorem sideMap_mem_range_iff {r : EuclideanHalfSpace 1 × (ℝ × Z)} (hr : r ∈ sideDomain D) :
    sideMap c Ξ r ∈ range (pieceEnd fun p : EuclideanHalfSpace 1 × F => c (p.1, ι p.2)) ↔
      r.2.1 = 0 := by
  refine ⟨fun ⟨y, hy⟩ => ?_, fun h => ⟨_, (sideMap_seam hΞ hr h).symm⟩⟩
  have he : (halfLineMk 0, ι y) = Ξ (unfoldChart r) := hi hy
  have h0 : halfLineCoord (unfoldChart r).1 = 0 := by
    rw [← hΞ.height_eq_zero_iff _ hr.2, ← he]
    exact halfLineCoord_mk_of_nonneg le_rfl
  have hw : 0 ≤ (unfoldChart r).2.1 := (hΞ.mem_range_iff _ hr.2 h0).1 ⟨y, congrArg Prod.snd he⟩
  rcases unfoldChart_eq_zero hr.1 h0 with ⟨-, h⟩ | ⟨h, -⟩
  · exact le_antisymm hr.1 (h ▸ hw)
  · exact h

end Topology

/-- Near a point of the bottom off the seam the collar of a side is a product. -/
theorem eventually_sideMap_free {s : ℝ} (hs : s < 0) {z : Z}
    (hD : (halfLineMk 0, (s, z)) ∈ D) :
    ∀ᶠ r in 𝓝 ((halfLineMk 0 : EuclideanHalfSpace 1), (s, z)),
      sideMap c Ξ r = c (r.1, (Ξ (halfLineMk 0, r.2)).2) ∧
        β (Ξ (halfLineMk 0, r.2)).2 = χ r.2 ∧
          (Ξ (halfLineMk 0, r.2)).2 ∉ range ι := by
  have h1 : ∀ᶠ r : EuclideanHalfSpace 1 × (ℝ × Z) in 𝓝 (halfLineMk 0, (s, z)),
      4 * halfLineCoord r.1 < -r.2.1 :=
    (isOpen_lt ((continuous_halfLineCoord.comp continuous_fst).const_mul 4)
      (continuous_fst.comp continuous_snd).neg).eventually_mem
      (show 4 * halfLineCoord (halfLineMk 0) < -s by simp [hs])
  have h2 : ∀ᶠ r : EuclideanHalfSpace 1 × (ℝ × Z) in 𝓝 (halfLineMk 0, (s, z)),
      ((halfLineMk 0, r.2) : EuclideanHalfSpace 1 × (ℝ × Z)) ∈ D :=
    (hΞ.isOpen.preimage (continuous_const.prodMk continuous_snd)).eventually_mem
      (show ((halfLineMk 0, (s, z)) : EuclideanHalfSpace 1 × (ℝ × Z)) ∈ D from hD)
  filter_upwards [h1, h2, (hΞ.free _ hD (halfLineCoord_mk_of_nonneg le_rfl) hs).2]
    with r hr hrD hgerm
  have hneg : r.2.1 < 0 := by
    linarith [halfLineCoord_nonneg r.1, show 4 * halfLineCoord r.1 < -r.2.1 from hr]
  refine ⟨?_, (hΞ.free _ hrD (halfLineCoord_mk_of_nonneg le_rfl) hneg).1, fun h =>
    hneg.not_ge ((hΞ.mem_range_iff _ hrD (halfLineCoord_mk_of_nonneg le_rfl)).1 h)⟩
  rw [sideMap, unfoldChart_of_le (le_of_lt hr), hgerm]

/-- Near a point of the seam at positive height the collar of a side is the collar of the piece. -/
theorem eventually_sideMap_inner {T : EuclideanHalfSpace 1} (hT : 0 < halfLineCoord T) {z : Z}
    (hr : (T, ((0 : ℝ), z)) ∈ sideDomain D) :
    q (halfLineCoord T, z) ∉ J.boundary F ∧
      IsLocalDiffeomorphAt (𝓘(ℝ).prod K) J ∞ q (halfLineCoord T, z) ∧
      ∀ᶠ r in 𝓝 (T, ((0 : ℝ), z)), r.2.1 ≤ 0 →
        sideMap c Ξ r = c (halfLineMk (-r.2.1), ι (q (halfLineCoord r.1, r.2.2))) := by
  have he : unfoldChart (T, ((0 : ℝ), z)) = (halfLineMk 0, (halfLineCoord T, z)) := by
    rw [unfoldChart_of_le' (by simpa using halfLineCoord_nonneg T), neg_zero]
  have hm : (halfLineMk 0, (halfLineCoord T, z)) ∈ D := he ▸ hr.2
  obtain ⟨h1, h2, h3⟩ := hΞ.inner _ hm (halfLineCoord_mk_of_nonneg le_rfl) hT
  refine ⟨h1, h2, ?_⟩
  have hcone : ∀ᶠ r : EuclideanHalfSpace 1 × (ℝ × Z) in 𝓝 (T, ((0 : ℝ), z)),
      4 * |r.2.1| < halfLineCoord r.1 :=
    (isOpen_lt ((continuous_fst.comp continuous_snd).abs.const_mul 4)
      (continuous_halfLineCoord.comp continuous_fst)).eventually_mem
      (show 4 * |(0 : ℝ)| < halfLineCoord T by simpa using hT)
  have hmap : Tendsto
      (fun r : EuclideanHalfSpace 1 × (ℝ × Z) =>
        ((halfLineMk (-r.2.1), (halfLineCoord r.1, r.2.2)) : EuclideanHalfSpace 1 × (ℝ × Z)))
      (𝓝 (T, ((0 : ℝ), z))) (𝓝 (halfLineMk 0, (halfLineCoord T, z))) := by
    have hcont : Continuous fun r : EuclideanHalfSpace 1 × (ℝ × Z) =>
        ((halfLineMk (-r.2.1), (halfLineCoord r.1, r.2.2)) : EuclideanHalfSpace 1 × (ℝ × Z)) :=
      (continuous_halfLineMk.comp (continuous_fst.comp continuous_snd).neg).prodMk
        ((continuous_halfLineCoord.comp continuous_fst).prodMk continuous_snd.snd)
    simpa using hcont.tendsto (T, ((0 : ℝ), z))
  filter_upwards [hcone, hmap.eventually h3] with r hr1 hr2 hr3
  rw [sideMap, unfoldChart_of_le' (le_of_lt hr1), hr2]

/-- Off the seam the collar of a side, read in `P` through a local inverse `w` of the patch, is a
local diffeomorphism off the piece which preserves orientation, the collar of the glued manifold
reversing it. -/
theorem preservesAt_sideMap [FiniteDimensional ℝ E'] [IsManifold J ∞ PA] [TopologicalSpace P]
    [ChartedSpace H' P] [IsManifold J ∞ P] [TopologicalSpace A]
    [ChartedSpace (ModelProd (EuclideanHalfSpace 1) H') A]
    [IsManifold ((𝓡∂ 1).prod J) ∞ A] [BoundarylessManifold J P] {oPA : Manifold.Orientation J PA}
    {oP : Manifold.Orientation J P}
    (hfree : ∀ d, d ∉ range ι → IsLocalDiffeomorphAt J J ∞ β d ∧ oPA.PreservesAt oP β d)
    {oA : Manifold.Orientation ((𝓡∂ 1).prod J) A}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ c)
    (ho : (halfLine.prod oPA).Reverses oA c) {w : P → ℝ × Z} {v : P}
    (hw : IsLocalDiffeomorphAt J (𝓘(ℝ).prod K) ∞ w v) (hχ : ∀ᶠ v' in 𝓝 v, χ (w v') = v')
    (hneg : (w v).1 < 0) {T : EuclideanHalfSpace 1}
    (hseg : ∀ τ ∈ Icc 0 (halfLineCoord T), unfoldChart (halfLineMk τ, w v) ∈ D) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞
        (fun x => sideMap c Ξ (x.1, w x.2)) (T, v) ∧
      (-(halfLine.prod oP)).PreservesAt oA (fun x => sideMap c Ξ (x.1, w x.2)) (T, v) := by
  set g : EuclideanHalfSpace 1 × P → A := fun x => sideMap c Ξ (x.1, w x.2) with hg
  have hld : ∀ τ ∈ Icc 0 (halfLineCoord T),
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ g (halfLineMk τ, v) := by
    intro τ hτ
    set r : EuclideanHalfSpace 1 × (ℝ × Z) := (halfLineMk τ, w v)
    have hu : 0 < halfLineCoord (unfoldChart r).1 ∨ (unfoldChart r).2.1 < 0 := by
      by_cases h0 : halfLineCoord (unfoldChart r).1 = 0
      · rcases unfoldChart_eq_zero (q := r) hneg.le h0 with ⟨-, h⟩ | ⟨h, -⟩
        · exact Or.inr (h ▸ hneg)
        · exact absurd h hneg.ne
      · exact Or.inl (lt_of_le_of_ne (halfLineCoord_nonneg _) (Ne.symm h0))
    exact ((((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph
      (halfLineMk τ)).prodMap hw).comp _ _
      (isLocalDiffeomorphAt_unfoldChart (K := K) (q := r) hneg)).comp _ _
        (hΞ.isLocalDiffeomorphAt _ (hseg τ hτ) hu) |>.comp _ _ (hc _)
  have hT : T = halfLineMk (halfLineCoord T) := (halfLineMk_coord T).symm
  refine ⟨by rw [hT]; exact hld _ (right_mem_Icc.2 (halfLineCoord_nonneg T)), ?_⟩
  refine Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt
    (U := (fun τ : ℝ => ((halfLineMk τ, v) : EuclideanHalfSpace 1 × P)) ''
      Icc 0 (halfLineCoord T))
    (n := ∞) (WithTop.coe_le_coe.2 le_top)
    (isPreconnected_Icc.image _ (continuous_halfLineMk.prodMk continuous_const).continuousOn)
    (fun x ⟨τ, hτ, hx⟩ => hx ▸ hld τ hτ) (x₀ := (halfLineMk 0, v))
    ⟨0, left_mem_Icc.2 (halfLineCoord_nonneg T), rfl⟩ ?_
    ⟨_, right_mem_Icc.2 (halfLineCoord_nonneg T), congrArg (·, v) hT.symm⟩
  have h0D : ((halfLineMk 0, w v) : EuclideanHalfSpace 1 × (ℝ × Z)) ∈ D := by
    have h := hseg 0 (left_mem_Icc.2 (halfLineCoord_nonneg T))
    rwa [unfoldChart_of_eq_zero (q := (halfLineMk 0, w v)) hneg.le
      (halfLineCoord_mk_of_nonneg le_rfl)] at h
  set dd : P → PA := fun v' => (Ξ (halfLineMk 0, w v')).2 with hdd
  have hwc : ContinuousAt w v := hw.contMDiffAt.continuousAt
  have hpair : Tendsto (fun x : EuclideanHalfSpace 1 × P => (x.1, w x.2)) (𝓝 (halfLineMk 0, v))
      (𝓝 (halfLineMk 0, w v)) :=
    continuousAt_fst.prodMk (hwc.comp continuousAt_snd)
  have hgerm := hpair.eventually (eventually_sideMap_free (c := c) hΞ hneg h0D)
  have hddc : ContinuousAt dd v :=
    continuousAt_snd.comp ((hΞ.continuousOn.continuousAt (hΞ.isOpen.mem_nhds h0D)).comp
      (f := fun v' => ((halfLineMk 0, w v') : EuclideanHalfSpace 1 × (ℝ × Z)))
      (continuousAt_const.prodMk hwc))
  have hnr : dd v ∉ range ι := hgerm.self_of_nhds.2.2
  obtain ⟨hβ, hβo⟩ := hfree _ hnr
  have hinv : ∀ᶠ v' in 𝓝 v, β (dd v') = v' := by
    have hslice : Tendsto (fun v' : P => ((halfLineMk 0, v') : EuclideanHalfSpace 1 × P)) (𝓝 v)
        (𝓝 (halfLineMk 0, v)) := (continuous_const.prodMk continuous_id).tendsto v
    filter_upwards [hslice.eventually hgerm, hχ] with v' h1 h2
    exact h1.2.1.trans h2
  have hbv : β (dd v) = v := hinv.self_of_nhds
  have hddi : dd =ᶠ[𝓝 v] hβ.localInverse := by
    filter_upwards [hinv, hddc.eventually hβ.localInverse_eventuallyEq_left] with v' h1 h2
    exact h2.symm.trans (congrArg _ h1)
  have hdl : IsLocalDiffeomorphAt J J ∞ hβ.localInverse v := by
    have h := hβ.localInverse_isLocalDiffeomorphAt
    rwa [hbv] at h
  have hdo : oP.PreservesAt oPA dd v := by
    have h := preservesAt_localInverse hβ hβo
    rw [hbv] at h
    exact h.congr_of_eventuallyEq hddi.symm
  have hddd : MDifferentiableAt J J dd v :=
    (hdl.contMDiffAt.congr_of_eventuallyEq hddi).mdifferentiableAt (by simp)
  have hprod : (halfLine.prod oP).PreservesAt (halfLine.prod oPA) (Prod.map id dd)
      (halfLineMk 0, v) :=
    Orientation.PreservesAt.prodMap (p := ((halfLineMk 0, v) : EuclideanHalfSpace 1 × P))
      (Orientation.preservesAt_id _ _) hdo mdifferentiableAt_id hddd
  have hcd : (halfLine.prod oP).PreservesAt (-oA) (c ∘ Prod.map id dd) (halfLineMk 0, v) :=
    Orientation.PreservesAt.comp (f := Prod.map id dd) (g := c) (ho (halfLineMk 0, dd v)) hprod
      ((hc _).mdifferentiableAt (by simp))
      (mdifferentiableAt_id.prodMap' hddd)
  exact hcd.of_neg_right.congr_of_eventuallyEq (hgerm.mono fun x hx => hx.1.symm)

end BordismPresentation.Signature

end
