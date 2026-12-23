/-
Maps of the handle that respect its back, and their long radial extensions.
-/
import Canon.Lemmas.DiscEmbedding.Endgame.Handle
import Canon.Lemmas.DecompositionSpace.BingWhitehead.Isotopy

/-!
# Long handles

A handle map sends the handle `D × D` into itself, the back `D × ∂D` alone to the back, by a
given map `g` of the solid torus, and the part over the open disc to an open part of the handle.
For a positive radius `R` it extends to the long handle `D × ℂ`: shrunk to `‖b‖ ≤ R`, and beyond
the product of `g` with the radii. Long maps compose, so nested child handles give cells which at
every level beyond their radius are the tori.

## Main definitions

* `DiscEmbedding.IsHandleMap`, `DiscEmbedding.IsLong`: the two kinds of maps.
* `DiscEmbedding.longMap`: the extension.

## Main results

* `DiscEmbedding.isHandleMap_isotopyHandle`: a supported isotopy gives a handle map.
* `DiscEmbedding.IsHandleMap.isLong`, `DiscEmbedding.IsLong.comp`: long maps.
* `DiscEmbedding.IsLong.atRadius_mem_image_iff`: their levels.
-/

open Set Metric Function Topology

namespace DiscEmbedding

open BingWhitehead (SolidTorus torusInterior)
open DecompositionSpace (SupportedIsotopy)

noncomputable section

/-- The point of `ℂ × ℂ` of a point of the solid torus at a radius. -/
def atRadius (r : ℝ) (p : SolidTorus ℂ) : ℂ × ℂ :=
  ((p.1 : ℂ), r • (AddCircle.toCircle p.2 : ℂ))

theorem polar_eq_atRadius (x : SolidTorus ℂ × unitInterval) :
    polar x = atRadius (1 / 4 + (x.2 : ℝ) / 2) x.1 := rfl

theorem norm_atRadius_snd {r : ℝ} (hr : 0 ≤ r) (p : SolidTorus ℂ) : ‖(atRadius r p).2‖ = r := by
  rw [atRadius, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hr]

theorem atRadius_inj {r : ℝ} (hr : r ≠ 0) {p q : SolidTorus ℂ}
    (h : atRadius r p = atRadius r q) : p = q := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  exact Prod.ext (Subtype.ext h1)
    (AddCircle.injective_toCircle one_ne_zero (Subtype.ext (smul_right_injective ℂ hr h2)))

theorem atRadius_intoDisc {z : ℂ × ℂ} (h1 : ‖z.1‖ ≤ 1) (h2 : z.2 ≠ 0) :
    atRadius ‖z.2‖ (intoDisc z.1, angleOf z.2) = z := by
  refine Prod.ext ?_ ?_
  · show (intoDisc z.1 : ℂ) = z.1
    rw [intoDisc, dif_pos h1]
  · show ‖z.2‖ • (AddCircle.toCircle (angleOf z.2) : ℂ) = z.2
    rw [toCircle_angleOf h2, smul_inv_smul₀ (norm_ne_zero_iff.2 h2)]

theorem handle_bound {z : ℂ × ℂ} (hz : z ∈ closedBall (0 : ℂ × ℂ) 1) : ‖z.1‖ ≤ 1 ∧ ‖z.2‖ ≤ 1 :=
  ⟨(norm_fst_le z).trans (mem_closedBall_zero_iff.1 hz),
    (norm_snd_le z).trans (mem_closedBall_zero_iff.1 hz)⟩

theorem mem_handle {z : ℂ × ℂ} (h1 : ‖z.1‖ ≤ 1) (h2 : ‖z.2‖ ≤ 1) :
    z ∈ closedBall (0 : ℂ × ℂ) 1 :=
  mem_closedBall_zero_iff.2 (max_le h1 h2)

/-- A map of the handle into itself which takes the back alone to the back, by `g`, and the part
over the open disc to an open part. -/
structure IsHandleMap (F : ℂ × ℂ → ℂ × ℂ) (g : C(SolidTorus ℂ, SolidTorus ℂ)) : Prop where
  continuousOn : ContinuousOn F (closedBall 0 1)
  injOn : InjOn F (closedBall 0 1)
  mapsTo : MapsTo F (closedBall 0 1) (closedBall 0 1)
  norm_fst_lt : ∀ z ∈ closedBall (0 : ℂ × ℂ) 1, ‖z.1‖ < 1 → ‖(F z).1‖ < 1
  norm_snd_eq_one_iff : ∀ z ∈ closedBall (0 : ℂ × ℂ) 1, ‖(F z).2‖ = 1 ↔ ‖z.2‖ = 1
  back : ∀ p, F (atRadius 1 p) = atRadius 1 (g p)
  exists_isOpen : ∃ O : Set (ℂ × ℂ), IsOpen O ∧
    O ∩ closedBall 0 1 = F '' (closedBall 0 1 ∩ {z | ‖z.1‖ < 1})

namespace IsHandleMap

variable {F F' : ℂ × ℂ → ℂ × ℂ} {g g' : C(SolidTorus ℂ, SolidTorus ℂ)}

/-- Handle maps compose. -/
theorem comp (hF : IsHandleMap F g) (hF' : IsHandleMap F' g') :
    IsHandleMap (F ∘ F') (g.comp g') where
  continuousOn := hF.continuousOn.comp hF'.continuousOn hF'.mapsTo
  injOn := hF.injOn.comp hF'.injOn hF'.mapsTo
  mapsTo := hF.mapsTo.comp hF'.mapsTo
  norm_fst_lt z hz h := hF.norm_fst_lt _ (hF'.mapsTo hz) (hF'.norm_fst_lt z hz h)
  norm_snd_eq_one_iff z hz :=
    (hF.norm_snd_eq_one_iff _ (hF'.mapsTo hz)).trans (hF'.norm_snd_eq_one_iff z hz)
  back p := by simp only [comp_apply, hF'.back, hF.back]; rfl
  exists_isOpen := by
    obtain ⟨O, hO, hOF⟩ := hF.exists_isOpen
    obtain ⟨O', hO', hOF'⟩ := hF'.exists_isOpen
    set K : Set (ℂ × ℂ) := F '' (closedBall 0 1 \ O') with hK
    have hKc : IsClosed K := (((isCompact_closedBall 0 1).diff hO').image_of_continuousOn
      (hF.continuousOn.mono sdiff_subset)).isClosed
    refine ⟨O \ K, hO.sdiff hKc, ?_⟩
    rw [image_comp, ← hOF']
    ext y
    constructor
    · rintro ⟨⟨hyO, hyK⟩, hy⟩
      obtain ⟨z, ⟨hz, -⟩, rfl⟩ := hOF.subset ⟨hyO, hy⟩
      exact ⟨z, ⟨by_contra fun h => hyK ⟨z, ⟨hz, h⟩, rfl⟩, hz⟩, rfl⟩
    · rintro ⟨z, ⟨hzO, hz⟩, rfl⟩
      obtain ⟨v, ⟨hv, hv1⟩, hvz⟩ := hOF'.subset ⟨hzO, hz⟩
      obtain ⟨h1, h2⟩ := hOF.symm.subset
        (mem_image_of_mem F ⟨hz, hvz ▸ hF'.norm_fst_lt v hv hv1⟩)
      refine ⟨⟨h1, ?_⟩, h2⟩
      rintro ⟨u, ⟨hu, huO⟩, hu'⟩
      exact huO (hF.injOn hu hz hu' ▸ hzO)

end IsHandleMap

/-! ### Isotopies -/

variable (G : SupportedIsotopy (SolidTorus ℂ) (torusInterior ℂ))

/-- The time of the isotopy at a fibre coordinate. -/
def isotopyTime (b : ℂ) : unitInterval := projIcc 0 1 zero_le_one (2 * ‖b‖ - 1)

open scoped Classical in
/-- An isotopy of the solid torus made a map of the handle, level by level. -/
def isotopyHandle (z : ℂ × ℂ) : ℂ × ℂ :=
  if 1 / 2 ≤ ‖z.2‖ then atRadius ‖z.2‖ (G.slice (isotopyTime z.2) (intoDisc z.1, angleOf z.2))
  else z

theorem isotopyTime_of_le {b : ℂ} (h : ‖b‖ ≤ 1 / 2) : isotopyTime b = 0 :=
  projIcc_of_le_left _ (by linarith)

theorem isotopyTime_of_norm_eq_one {b : ℂ} (h : ‖b‖ = 1) : isotopyTime b = 1 :=
  projIcc_of_right_le _ (by linarith)

theorem isotopyHandle_of_le {z : ℂ × ℂ} (h1 : ‖z.1‖ ≤ 1) (h2 : ‖z.2‖ ≤ 1 / 2) :
    isotopyHandle G z = z := by
  by_cases h : 1 / 2 ≤ ‖z.2‖
  · have hne : z.2 ≠ 0 := fun e => by rw [e, norm_zero] at h; norm_num at h
    rw [isotopyHandle, if_pos h, isotopyTime_of_le h2, G.slice_zero, atRadius_intoDisc h1 hne]
  · rw [isotopyHandle, if_neg h]

theorem norm_isotopyHandle_snd (z : ℂ × ℂ) : ‖(isotopyHandle G z).2‖ = ‖z.2‖ := by
  rw [isotopyHandle]
  split_ifs with h
  · exact norm_atRadius_snd (norm_nonneg _) _
  · rfl

/-- The slices keep the open solid torus. -/
theorem slice_mem_interior_iff (τ : unitInterval) (p : SolidTorus ℂ) :
    G.slice τ p ∈ torusInterior ℂ ↔ p ∈ torusInterior ℂ := by
  constructor <;> intro h <;> by_contra hn
  · rw [G.slice_of_notMem τ hn] at h
    exact hn h
  · have h2 := G.slice_of_notMem τ hn
    rw [(G.slice τ).injective h2] at hn
    exact hn h

theorem norm_isotopyHandle_fst_lt_iff {z : ℂ × ℂ} (h1 : ‖z.1‖ ≤ 1) :
    ‖(isotopyHandle G z).1‖ < 1 ↔ ‖z.1‖ < 1 := by
  rw [isotopyHandle]
  split_ifs with h
  · refine (slice_mem_interior_iff G _ _).trans ?_
    show ‖(intoDisc z.1 : ℂ)‖ < 1 ↔ _
    rw [intoDisc, dif_pos h1]
  · rfl

theorem isotopyHandle_of_norm_fst_eq_one {z : ℂ × ℂ} (h : ‖z.1‖ = 1) :
    isotopyHandle G z = z := by
  by_cases h2 : 1 / 2 ≤ ‖z.2‖
  · have hn : (intoDisc z.1, angleOf z.2) ∉ torusInterior ℂ := fun hm => by
      have h3 : ‖(intoDisc z.1 : ℂ)‖ < 1 := hm
      rw [intoDisc, dif_pos h.le] at h3
      exact h3.ne h
    rw [isotopyHandle, if_pos h2, G.slice_of_notMem _ hn,
      atRadius_intoDisc h.le fun e => by rw [e, norm_zero] at h2; linarith]
  · rw [isotopyHandle, if_neg h2]

/-- The handle is filled by its image. -/
theorem exists_isotopyHandle_eq {y : ℂ × ℂ} (hy : y ∈ closedBall (0 : ℂ × ℂ) 1) :
    ∃ z ∈ closedBall (0 : ℂ × ℂ) 1, isotopyHandle G z = y := by
  by_cases h : 1 / 2 ≤ ‖y.2‖
  · have hne : y.2 ≠ 0 := fun e => by rw [e, norm_zero] at h; norm_num at h
    set q := (G.slice (isotopyTime y.2)).symm (intoDisc y.1, angleOf y.2) with hq
    set z := atRadius ‖y.2‖ q
    have hz2 : ‖z.2‖ = ‖y.2‖ := norm_atRadius_snd (norm_nonneg _) q
    have hz : z ∈ closedBall (0 : ℂ × ℂ) 1 :=
      mem_handle (BingWhitehead.norm_fst_le q) (hz2.trans_le (handle_bound hy).2)
    have hzq : (intoDisc z.1, angleOf z.2) = q := by
      refine atRadius_inj (norm_ne_zero_iff.2 hne) ?_
      rw [← hz2]
      refine (atRadius_intoDisc (handle_bound hz).1 ?_).trans (by rw [hz2])
      exact norm_ne_zero_iff.1 (hz2.symm ▸ norm_ne_zero_iff.2 hne)
    refine ⟨z, hz, ?_⟩
    rw [isotopyHandle, if_pos (hz2.symm ▸ h), hzq, hz2,
      show isotopyTime z.2 = isotopyTime y.2 by rw [isotopyTime, isotopyTime, hz2], hq,
      Homeomorph.apply_symm_apply, atRadius_intoDisc (handle_bound hy).1 hne]
  · exact ⟨y, hy, isotopyHandle_of_le G (handle_bound hy).1 (not_le.1 h).le⟩

theorem isHandleMap_isotopyHandle :
    IsHandleMap (isotopyHandle G) (G.slice 1 : C(SolidTorus ℂ, SolidTorus ℂ)) where
  continuousOn := by
    set A := closedBall (0 : ℂ × ℂ) 1 ∩ {z | ‖z.2‖ ≤ 1 / 2}
    set B := closedBall (0 : ℂ × ℂ) 1 ∩ {z | 1 / 2 ≤ ‖z.2‖}
    have hAB : closedBall (0 : ℂ × ℂ) 1 ⊆ A ∪ B := fun z hz =>
      (le_total ‖z.2‖ (1 / 2)).imp (fun h => ⟨hz, h⟩) fun h => ⟨hz, h⟩
    refine ((continuousOn_id.congr fun z hz => isotopyHandle_of_le G (handle_bound hz.1).1
      hz.2).union_of_isClosed ?_ ?_ ?_).mono hAB
    · have hne : ∀ z ∈ B, z.2 ∈ ({0}ᶜ : Set ℂ) := fun z hz e => by
        have := hz.2
        rw [mem_ofPred_eq, mem_singleton_iff.1 e, norm_zero] at this
        linarith
      have hint : ContinuousOn (fun z : ℂ × ℂ => intoDisc z.1) B :=
        Topology.IsInducing.subtypeVal.continuousOn_iff.2 (continuousOn_fst.congr fun z hz => by
          simp [intoDisc, dif_pos (handle_bound hz.1).1])
      have hp : ContinuousOn (fun z : ℂ × ℂ => (intoDisc z.1, angleOf z.2)) B :=
        hint.prodMk (continuousOn_angleOf.comp continuousOn_snd hne)
      have hs : ContinuousOn
          (fun z : ℂ × ℂ => G.slice (isotopyTime z.2) (intoDisc z.1, angleOf z.2)) B :=
        (continuous_snd.comp G.track.continuous).comp_continuousOn
          (((continuous_projIcc.comp (by fun_prop)).continuousOn (s := B)).prodMk hp)
      refine (((continuous_subtype_val.comp continuous_fst).comp_continuousOn hs).prodMk
        ((continuous_snd.norm.continuousOn).smul ((continuous_subtype_val.comp
          (AddCircle.continuous_toCircle.comp continuous_snd)).comp_continuousOn hs))).congr ?_
      intro z hz
      show isotopyHandle G z = _
      rw [isotopyHandle, if_pos (show 1 / 2 ≤ ‖z.2‖ from hz.2)]
      rfl
    · exact isClosed_closedBall.inter (isClosed_le continuous_snd.norm continuous_const)
    · exact isClosed_closedBall.inter (isClosed_le continuous_const continuous_snd.norm)
  injOn := by
    intro z hz w hw he
    have hr : ‖z.2‖ = ‖w.2‖ := by
      rw [← norm_isotopyHandle_snd G z, he, norm_isotopyHandle_snd]
    rcases le_or_gt ‖z.2‖ (1 / 2) with h | h
    · rwa [isotopyHandle_of_le G (handle_bound hz).1 h,
        isotopyHandle_of_le G (handle_bound hw).1 (hr ▸ h)] at he
    · have hτ : isotopyTime z.2 = isotopyTime w.2 := by rw [isotopyTime, isotopyTime, hr]
      rw [isotopyHandle, if_pos h.le, isotopyHandle, if_pos (hr ▸ h.le), hr, hτ] at he
      have := (G.slice _).injective (atRadius_inj (by linarith) he)
      have hne : ∀ v : ℂ × ℂ, 1 / 2 < ‖v.2‖ → v.2 ≠ 0 := fun v hv e => by
        rw [e, norm_zero] at hv; norm_num at hv
      rw [← atRadius_intoDisc (handle_bound hz).1 (hne z h),
        ← atRadius_intoDisc (handle_bound hw).1 (hne w (hr ▸ h)), this, hr]
  mapsTo z hz := by
    refine mem_handle ?_ ((norm_isotopyHandle_snd G z).trans_le (handle_bound hz).2)
    rw [isotopyHandle]
    split_ifs with h
    · exact BingWhitehead.norm_fst_le _
    · exact (handle_bound hz).1
  norm_fst_lt z hz := (norm_isotopyHandle_fst_lt_iff G (handle_bound hz).1).2
  norm_snd_eq_one_iff z _ := by rw [norm_isotopyHandle_snd]
  back p := by
    have hn := norm_atRadius_snd zero_le_one p
    have hne : (atRadius 1 p).2 ≠ 0 := norm_ne_zero_iff.1 (by rw [hn]; norm_num)
    rw [isotopyHandle, if_pos (by rw [hn]; norm_num), isotopyTime_of_norm_eq_one hn]
    have hp : (intoDisc (atRadius 1 p).1, angleOf (atRadius 1 p).2) = p := by
      refine atRadius_inj one_ne_zero ?_
      have := atRadius_intoDisc (z := atRadius 1 p) (BingWhitehead.norm_fst_le p) hne
      rwa [hn] at this
    rw [hp, hn]
    rfl
  exists_isOpen := by
    refine ⟨{z | ‖z.1‖ < 1}, isOpen_lt continuous_fst.norm continuous_const, ?_⟩
    ext y
    constructor
    · rintro ⟨hy1, hy⟩
      obtain ⟨z, hz, rfl⟩ := exists_isotopyHandle_eq G hy
      exact ⟨z, ⟨hz, (norm_isotopyHandle_fst_lt_iff G (handle_bound hz).1).1 hy1⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hz1⟩, rfl⟩
      refine ⟨(norm_isotopyHandle_fst_lt_iff G (handle_bound hz).1).2 hz1, mem_handle ?_ ?_⟩
      · rw [isotopyHandle]
        split_ifs with h
        · exact BingWhitehead.norm_fst_le _
        · exact (handle_bound hz).1
      · exact (norm_isotopyHandle_snd G z).trans_le (handle_bound hz).2

/-! ### Long maps -/

/-- A map of the long handle `D × ℂ` into itself which beyond the radius `R` is the product of
`g` with the radii and keeps the rest inside the radius. -/
structure IsLong (R : ℝ) (Φ : ℂ × ℂ → ℂ × ℂ) (g : C(SolidTorus ℂ, SolidTorus ℂ)) : Prop where
  pos : 0 < R
  continuousOn : ContinuousOn Φ {z | ‖z.1‖ ≤ 1}
  injOn : InjOn Φ {z | ‖z.1‖ ≤ 1}
  mapsTo : MapsTo Φ {z | ‖z.1‖ ≤ 1} {z | ‖z.1‖ ≤ 1}
  mapsTo_open : MapsTo Φ {z | ‖z.1‖ < 1} {z | ‖z.1‖ < 1}
  norm_lt : ∀ z : ℂ × ℂ, ‖z.1‖ ≤ 1 → ‖z.2‖ < R → ‖(Φ z).2‖ < R
  radial : ∀ r, R ≤ r → ∀ p, Φ (atRadius r p) = atRadius r (g p)
  isOpen : IsOpen (Φ '' {z | ‖z.1‖ < 1})

namespace IsLong

variable {R R' : ℝ} {Φ Ψ : ℂ × ℂ → ℂ × ℂ} {g g' : C(SolidTorus ℂ, SolidTorus ℂ)}
variable (h : IsLong R Φ g)
include h

theorem norm_eq {z : ℂ × ℂ} (h1 : ‖z.1‖ ≤ 1) (h2 : R ≤ ‖z.2‖) : ‖(Φ z).2‖ = ‖z.2‖ := by
  conv_lhs => rw [← atRadius_intoDisc h1 (fun e => by rw [e, norm_zero] at h2; linarith [h.pos]),
    h.radial _ h2]
  exact norm_atRadius_snd (norm_nonneg _) _

theorem norm_le_max {z : ℂ × ℂ} (h1 : ‖z.1‖ ≤ 1) : ‖z.2‖ ≤ max R ‖(Φ z).2‖ := by
  rcases lt_or_ge ‖z.2‖ R with h2 | h2
  · exact le_max_of_le_left h2.le
  · exact le_max_of_le_right (h.norm_eq h1 h2).ge

theorem isClosed_image {C : Set (ℂ × ℂ)} (hC : IsClosed C) (hCL : C ⊆ {z | ‖z.1‖ ≤ 1}) :
    IsClosed (Φ '' C) := by
  refine isClosed_of_closure_subset fun y hy => ?_
  set r := max R (‖y.2‖ + 1)
  have hK : IsCompact (Φ '' (C ∩ closedBall 0 1 ×ˢ closedBall 0 r)) :=
    (((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) r)).inter_left
      hC).image_of_continuousOn (h.continuousOn.mono (inter_subset_left.trans hCL))
  have hy' : y ∈ closure (Φ '' C ∩ {w | ‖w.2‖ < ‖y.2‖ + 1}) :=
    (isOpen_lt continuous_snd.norm continuous_const).closure_inter
      ⟨hy, show ‖y.2‖ < ‖y.2‖ + 1 by linarith⟩
  have hsub : Φ '' C ∩ {w | ‖w.2‖ < ‖y.2‖ + 1} ⊆
      Φ '' (C ∩ closedBall 0 1 ×ˢ closedBall 0 r) := by
    rintro _ ⟨⟨z, hz, rfl⟩, hlt⟩
    exact ⟨z, ⟨hz, mem_closedBall_zero_iff.2 (hCL hz), mem_closedBall_zero_iff.2
      ((h.norm_le_max (hCL hz)).trans (max_le_max le_rfl (le_of_lt hlt)))⟩, rfl⟩
  exact image_mono inter_subset_left (hK.isClosed.closure_subset_iff.2 hsub hy')

theorem isOpen_image {U : Set (ℂ × ℂ)} (hU : IsOpen U) (hUL : U ⊆ {z | ‖z.1‖ < 1}) :
    IsOpen (Φ '' U) := by
  have he : Φ '' U = Φ '' {z | ‖z.1‖ < 1} \ Φ '' ({z | ‖z.1‖ ≤ 1} \ U) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨mem_image_of_mem Φ (hUL hz), ?_⟩
      rintro ⟨w, ⟨hw, hwU⟩, he⟩
      exact hwU (h.injOn hw (show ‖z.1‖ ≤ 1 from le_of_lt (hUL hz)) he ▸ hz)
    · rintro ⟨⟨z, hz, rfl⟩, hn⟩
      exact ⟨z, by_contra fun hzU => hn ⟨z, ⟨show ‖z.1‖ ≤ 1 from le_of_lt hz, hzU⟩, rfl⟩, rfl⟩
  rw [he]
  exact h.isOpen.sdiff (h.isClosed_image
    ((isClosed_le continuous_fst.norm continuous_const).sdiff hU) sdiff_subset)

/-- At a radius beyond `R` the long handle is the torus. -/
theorem atRadius_mem_image_iff {r : ℝ} (hr : R ≤ r) {x : SolidTorus ℂ} :
    (atRadius r x ∈ Φ '' {z | ‖z.1‖ ≤ 1} ↔ x ∈ range g) ∧
      (atRadius r x ∈ Φ '' {z | ‖z.1‖ < 1} ↔ x ∈ g '' torusInterior ℂ) := by
  have hr0 := h.pos.trans_le hr
  have key : ∀ z : ℂ × ℂ, ‖z.1‖ ≤ 1 → Φ z = atRadius r x →
      ∃ p, g p = x ∧ atRadius r p = z := fun z hz he => by
    have hn : ‖(Φ z).2‖ = r := by rw [he, norm_atRadius_snd hr0.le]
    have h2 : R ≤ ‖z.2‖ := not_lt.1 fun h2 => by linarith [h.norm_lt z hz h2]
    have hzr : ‖z.2‖ = r := (h.norm_eq hz h2).symm.trans hn
    have hne : z.2 ≠ 0 := norm_ne_zero_iff.1 (by linarith)
    refine ⟨(intoDisc z.1, angleOf z.2), atRadius_inj hr0.ne' ?_, ?_⟩
    · rw [← h.radial r hr, ← he]
      congr 1
      rw [← hzr, atRadius_intoDisc hz hne]
    · rw [← hzr, atRadius_intoDisc hz hne]
  constructor
  · refine ⟨fun ⟨z, hz, he⟩ => ?_, fun ⟨p, hp⟩ => ⟨atRadius r p, BingWhitehead.norm_fst_le p, ?_⟩⟩
    · obtain ⟨p, hp, -⟩ := key z hz he
      exact ⟨p, hp⟩
    · rw [h.radial r hr, hp]
  · refine ⟨fun ⟨z, hz, he⟩ => ?_, fun ⟨p, hp1, hp⟩ => ⟨atRadius r p, hp1, ?_⟩⟩
    · obtain ⟨p, hp, hpz⟩ := key z (le_of_lt hz) he
      refine ⟨p, ?_, hp⟩
      show ‖(p.1 : ℂ)‖ < 1
      rw [show (p.1 : ℂ) = z.1 from congrArg Prod.fst hpz]
      exact hz
    · rw [h.radial r hr, hp]

/-- Long maps compose. -/
theorem comp (h' : IsLong R' Ψ g') (hRR' : R ≤ R') : IsLong R' (Φ ∘ Ψ) (g.comp g') where
  pos := h'.pos
  continuousOn := h.continuousOn.comp h'.continuousOn h'.mapsTo
  injOn := h.injOn.comp h'.injOn h'.mapsTo
  mapsTo := h.mapsTo.comp h'.mapsTo
  mapsTo_open := h.mapsTo_open.comp h'.mapsTo_open
  norm_lt z hz hzR := by
    have h1 := h'.mapsTo (x := z) hz
    have h2 := h'.norm_lt z hz hzR
    rcases lt_or_ge ‖(Ψ z).2‖ R with h3 | h3
    · exact (h.norm_lt _ h1 h3).trans_le hRR'
    · exact (h.norm_eq h1 h3).trans_lt h2
  radial r hr p := by
    simp only [comp_apply, h'.radial r hr, h.radial r (hRR'.trans hr)]
    rfl
  isOpen := by
    rw [image_comp]
    exact h.isOpen_image h'.isOpen (image_subset_iff.2 h'.mapsTo_open)

end IsLong

/-- A point brought into the handle: divided in the fibre by the larger of `R` and its radius. -/
def intoHandle (R : ℝ) (z : ℂ × ℂ) : ℂ × ℂ := (z.1, (max R ‖z.2‖)⁻¹ • z.2)

/-- The long extension of a map of the handle. -/
def longMap (R : ℝ) (F : ℂ × ℂ → ℂ × ℂ) (z : ℂ × ℂ) : ℂ × ℂ :=
  ((F (intoHandle R z)).1, max R ‖z.2‖ • (F (intoHandle R z)).2)

variable {R : ℝ} {F F' : ℂ × ℂ → ℂ × ℂ} {g g' : C(SolidTorus ℂ, SolidTorus ℂ)}

theorem norm_intoHandle_snd (hR : 0 < R) (z : ℂ × ℂ) :
    ‖(intoHandle R z).2‖ = ‖z.2‖ / max R ‖z.2‖ := by
  rw [intoHandle, norm_smul, norm_inv, Real.norm_of_nonneg (le_max_of_le_left hR.le),
    inv_mul_eq_div]

theorem intoHandle_mem (hR : 0 < R) {z : ℂ × ℂ} (h1 : ‖z.1‖ ≤ 1) :
    intoHandle R z ∈ closedBall (0 : ℂ × ℂ) 1 := by
  refine mem_handle h1 ?_
  rw [norm_intoHandle_snd hR, div_le_one (lt_max_of_lt_left hR)]
  exact le_max_right _ _

namespace IsHandleMap

variable (hF : IsHandleMap F g) (hR : 0 < R)
include hF hR

theorem max_longMap {z : ℂ × ℂ} (h1 : ‖z.1‖ ≤ 1) :
    max R ‖(longMap R F z).2‖ = max R ‖z.2‖ ∧ (‖z.2‖ < R → ‖(longMap R F z).2‖ < R) := by
  have hm : 0 < max R ‖z.2‖ := lt_max_of_lt_left hR
  have hmem := intoHandle_mem hR h1
  have hn : ‖(longMap R F z).2‖ = max R ‖z.2‖ * ‖(F (intoHandle R z)).2‖ := by
    rw [longMap, norm_smul, Real.norm_of_nonneg hm.le]
  have hF1 := (handle_bound (hF.mapsTo hmem)).2
  rcases lt_or_ge ‖z.2‖ R with h | h
  · have hlt : ‖(F (intoHandle R z)).2‖ < 1 := by
      refine lt_of_le_of_ne hF1 fun e => ?_
      rw [hF.norm_snd_eq_one_iff _ hmem, norm_intoHandle_snd hR, max_eq_left h.le,
        div_eq_one_iff_eq hR.ne'] at e
      linarith
    have hlt' : ‖(longMap R F z).2‖ < R := by
      rw [hn, max_eq_left h.le]
      exact mul_lt_of_lt_one_right hR hlt
    exact ⟨by rw [max_eq_left hlt'.le, max_eq_left h.le], fun _ => hlt'⟩
  · have heq : ‖(F (intoHandle R z)).2‖ = 1 := by
      rw [hF.norm_snd_eq_one_iff _ hmem, norm_intoHandle_snd hR, max_eq_right h,
        div_self (by linarith)]
    refine ⟨?_, fun h' => absurd h' (not_lt.2 h)⟩
    rw [hn, heq, mul_one, max_eq_right h, max_eq_right h]

/-- Brought into the handle, the long map is the map of the handle. -/
theorem intoHandle_longMap {z : ℂ × ℂ} (h1 : ‖z.1‖ ≤ 1) :
    intoHandle R (longMap R F z) = F (intoHandle R z) := by
  refine Prod.ext rfl ?_
  show (max R ‖(longMap R F z).2‖)⁻¹ • (max R ‖z.2‖ • (F (intoHandle R z)).2) = _
  rw [(hF.max_longMap hR h1).1, inv_smul_smul₀ (lt_max_of_lt_left hR).ne']

/-- A point whose point in the handle is an image is the image of a point of the long handle. -/
theorem exists_longMap_eq {y v : ℂ × ℂ} (hv : v ∈ closedBall (0 : ℂ × ℂ) 1)
    (he : F v = intoHandle R y) : ∃ z : ℂ × ℂ, z.1 = v.1 ∧ longMap R F z = y := by
  set m := max R ‖y.2‖ with hm
  have hm0 : 0 < m := lt_max_of_lt_left hR
  have hz : max R ‖m • v.2‖ = m := by
    rw [norm_smul, Real.norm_of_nonneg hm0.le]
    have h1 := hF.norm_snd_eq_one_iff v hv
    rw [he, norm_intoHandle_snd hR, ← hm, div_eq_one_iff_eq hm0.ne'] at h1
    rcases lt_or_ge ‖y.2‖ R with h | h
    · rw [show m = R from max_eq_left h.le]
      exact max_eq_left (mul_le_of_le_one_right hR.le (handle_bound hv).2)
    · rw [h1.1 (max_eq_right h).symm, mul_one]
      exact max_eq_right (le_max_left _ _)
  have hinto : intoHandle R (v.1, m • v.2) = v := by
    show (v.1, (max R ‖m • v.2‖)⁻¹ • m • v.2) = v
    rw [hz, inv_smul_smul₀ hm0.ne']
  refine ⟨(v.1, m • v.2), rfl, ?_⟩
  show ((F (intoHandle R (v.1, m • v.2))).1,
    max R ‖m • v.2‖ • (F (intoHandle R (v.1, m • v.2))).2) = y
  rw [hinto, hz, he]
  exact Prod.ext rfl (smul_inv_smul₀ hm0.ne' _)

/-- A map of the handle extends to a long map. -/
theorem isLong : IsLong R (longMap R F) g where
  pos := hR
  continuousOn := by
    have hm : Continuous fun z : ℂ × ℂ => max R ‖z.2‖ :=
      continuous_const.max continuous_snd.norm
    have hi : Continuous (intoHandle R) :=
      continuous_fst.prodMk ((hm.inv₀ fun z => (lt_max_of_lt_left hR).ne').smul continuous_snd)
    have hc : ContinuousOn (fun z => F (intoHandle R z)) {z | ‖z.1‖ ≤ 1} :=
      hF.continuousOn.comp hi.continuousOn fun z hz => intoHandle_mem hR hz
    exact (continuous_fst.comp_continuousOn hc).prodMk
      (hm.continuousOn.smul (continuous_snd.comp_continuousOn hc))
  injOn z hz w hw he := by
    have h1 : intoHandle R z = intoHandle R w := hF.injOn (intoHandle_mem hR hz)
      (intoHandle_mem hR hw)
      (by rw [← hF.intoHandle_longMap hR hz, he, hF.intoHandle_longMap hR hw])
    have h2 : max R ‖z.2‖ = max R ‖w.2‖ := by
      rw [← (hF.max_longMap hR hz).1, he, (hF.max_longMap hR hw).1]
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h1
    refine Prod.ext h3 ?_
    have h5 : (max R ‖w.2‖)⁻¹ • z.2 = (max R ‖w.2‖)⁻¹ • w.2 := by
      simpa only [intoHandle, h2] using h4
    exact smul_right_injective ℂ (inv_ne_zero (lt_max_of_lt_left hR).ne') h5
  mapsTo z hz := (handle_bound (hF.mapsTo (intoHandle_mem hR hz))).1
  mapsTo_open z hz := hF.norm_fst_lt _ (intoHandle_mem hR (le_of_lt hz)) hz
  norm_lt z hz := (hF.max_longMap hR hz).2
  radial r hr p := by
    have hr0 := hR.trans_le hr
    have hi : intoHandle R (atRadius r p) = atRadius 1 p := by
      rw [intoHandle, norm_atRadius_snd hr0.le, max_eq_right hr]
      simp only [atRadius, one_smul, inv_smul_smul₀ hr0.ne']
    rw [longMap, hi, hF.back, norm_atRadius_snd hr0.le, max_eq_right hr]
    simp [atRadius]
  isOpen := by
    obtain ⟨O, hO, hOF⟩ := hF.exists_isOpen
    have hi : Continuous (intoHandle R) := continuous_fst.prodMk
      (((continuous_const.max continuous_snd.norm).inv₀
        fun z => (lt_max_of_lt_left hR).ne').smul continuous_snd)
    have he : longMap R F '' {z | ‖z.1‖ < 1} =
        {y | ‖y.1‖ < 1} ∩ intoHandle R ⁻¹' O := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        have hmem := intoHandle_mem hR (z := z) (le_of_lt hz)
        refine ⟨hF.norm_fst_lt _ hmem hz, ?_⟩
        rw [mem_preimage, hF.intoHandle_longMap hR (le_of_lt hz)]
        exact (hOF.symm.subset ⟨_, ⟨hmem, hz⟩, rfl⟩).1
      · rintro ⟨hy, hyO⟩
        obtain ⟨v, ⟨hv, hv1⟩, hvy⟩ := hOF.subset ⟨hyO, intoHandle_mem hR (le_of_lt hy)⟩
        obtain ⟨z, hz, hzy⟩ := hF.exists_longMap_eq hR hv hvy
        exact ⟨z, show ‖z.1‖ < 1 from hz ▸ hv1, hzy⟩
    rw [he]
    exact (isOpen_lt continuous_fst.norm continuous_const).inter (hO.preimage hi)

/-- The long map of a composite. -/
theorem longMap_comp (G : ℂ × ℂ → ℂ × ℂ) {z : ℂ × ℂ} (h1 : ‖z.1‖ ≤ 1) :
    longMap R (G ∘ F) z = longMap R G (longMap R F z) := by
  have hi := hF.intoHandle_longMap hR h1
  show ((G (F (intoHandle R z))).1, max R ‖z.2‖ • (G (F (intoHandle R z))).2) =
    ((G (intoHandle R (longMap R F z))).1,
      max R ‖(longMap R F z).2‖ • (G (intoHandle R (longMap R F z))).2)
  rw [hi, (hF.max_longMap hR h1).1]

/-- Handle maps with disjoint images have disjoint long maps. -/
theorem disjoint_longMap (hF' : IsHandleMap F' g')
    (hd : Disjoint (F '' closedBall 0 1) (F' '' closedBall 0 1)) :
    Disjoint (longMap R F '' {z | ‖z.1‖ ≤ 1}) (longMap R F' '' {z | ‖z.1‖ ≤ 1}) := by
  rw [disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, he⟩
  refine disjoint_left.1 hd ⟨_, intoHandle_mem hR hz, hF.intoHandle_longMap hR hz |>.symm⟩
    ⟨_, intoHandle_mem hR hw, ?_⟩
  rw [← hF'.intoHandle_longMap hR hw, he]

end IsHandleMap

end

end DiscEmbedding
