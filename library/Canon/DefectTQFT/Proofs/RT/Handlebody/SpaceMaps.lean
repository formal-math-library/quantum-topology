/-
Maps of space carrying the handlebody onto itself, as diffeomorphisms of the handlebody.
-/
import Canon.DGGPR.Proofs.StateSpace.Model.HandlebodyDomain
import Canon.DefectTQFT.Proofs.RT.Handlebody.Turned
import Canon.Lemmas.Bordism.EndsEmbedding
import Canon.Lemmas.Manifold.Orientation.CollarTwist

/-!
# Diffeomorphisms of the handlebody from maps of space

A map of space that carries the handlebody onto itself, its inside onto the inside, and is smooth
on the handlebody together with its inverse there, is a diffeomorphism of the handlebody.  If it
is the identity near one inner point it preserves the orientation.

## Main results

* `DefectTQFT.HandlebodyModel.contMDiffWithinAt_ofSpace`: reading back from space is smooth on
  the whole solid.
* `DefectTQFT.HandlebodyModel.exists_diffeo_of_spaceMaps`: the diffeomorphism.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter BordismB
open DGGPR.StateSpace.Handlebody (toSpace ofSpace solid openSolid)
open Canon.HandlebodyProfile (rounded)
open Canon.DoubleModel (spaceCollar)

noncomputable section

namespace DefectTQFT.HandlebodyModel

variable {g : ℕ}

/-- The foot and the height of a point of space in the collar of the handlebody. -/
def collarCoord (g : ℕ) (p : ℝ × ℝ × ℝ) : Canon.HandlebodyProfile.Surface (g + 1) × ℝ :=
  invFun (spaceCollar (g + 1)) (Skein.ofCoords3 p)

theorem spaceCollar_collarCoord {p : ℝ × ℝ × ℝ} (h0 : 0 < rounded (g + 1) (Skein.ofCoords3 p))
    (h : rounded (g + 1) (Skein.ofCoords3 p) < Canon.StandardCollar.level (g + 1)) :
    spaceCollar (g + 1) (collarCoord g p) = Skein.ofCoords3 p :=
  invFun_eq (Canon.DoubleModel.exists_spaceCollar_eq _ h0 h)

theorem contMDiffAt_collarCoord {p : ℝ × ℝ × ℝ}
    (h0 : 0 < rounded (g + 1) (Skein.ofCoords3 p))
    (h : rounded (g + 1) (Skein.ofCoords3 p) < Canon.StandardCollar.level (g + 1)) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ)) ∞ (collarCoord g) p := by
  have e := spaceCollar_collarCoord h0 h
  have hd := Canon.DoubleModel.isLocalDiffeomorph_spaceCollar (g + 1) (collarCoord g p)
  have hσ := hd.localInverse_isLocalDiffeomorphAt.contMDiffAt
  have hs := hd.localInverse_mem_source
  rw [e] at hσ hs
  refine (hσ.comp p Skein.ofCoords3.contDiff.contMDiff.contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [(hd.localInverse.open_source.preimage Skein.ofCoords3.continuous).mem_nhds hs]
    with q hq
  show invFun (spaceCollar (g + 1)) (Skein.ofCoords3 q) = _
  conv_lhs => rw [← hd.localInverse_right_inv hq]
  exact leftInverse_invFun (Canon.DoubleModel.injective_spaceCollar _) _

/-- Reading back from space is smooth on the whole solid. -/
theorem contMDiffWithinAt_ofSpace {p : ℝ × ℝ × ℝ} (hp : p ∈ solid g) :
    ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (ofSpace g) (solid g) p := by
  by_cases ho : p ∈ openSolid g
  · exact ((DGGPR.StateSpace.Handlebody.contMDiffOn_ofSpace g).contMDiffAt
      ((DGGPR.StateSpace.Handlebody.isOpen_openSolid g).mem_nhds ho)).contMDiffWithinAt
  have hL := (Canon.StandardCollar.level_spec (g + 1)).1
  have hp' : Canon.StandardCollar.level (g + 1) / 2 ≤ rounded (g + 1) (Skein.ofCoords3 p) := hp
  have ho' : rounded (g + 1) (Skein.ofCoords3 p) ≤ Canon.StandardCollar.level (g + 1) / 2 :=
    not_lt.1 ho
  have hc : Continuous fun q : ℝ × ℝ × ℝ => rounded (g + 1) (Skein.ofCoords3 q) :=
    (Canon.HandlebodyProfile.contDiff_rounded (g + 1)).continuous.comp Skein.ofCoords3.continuous
  have hcc := contMDiffAt_collarCoord (g := g) (p := p) (by linarith) (by linarith)
  have key : ∀ q ∈ solid g, rounded (g + 1) (Skein.ofCoords3 q) <
      Canon.StandardCollar.level (g + 1) →
      ofSpace g q = (DGGPR.StateSpace.Handlebody.bordism g).outCollar
        (Manifold.halfLineMk (collarCoord g q).2, (collarCoord g q).1) := by
    intro q hq hq'
    have hq0 : Canon.StandardCollar.level (g + 1) / 2 ≤
      rounded (g + 1) (Skein.ofCoords3 q) := hq
    have e := spaceCollar_collarCoord (g := g) (p := q) (by linarith) hq'
    have hs : 0 ≤ (collarCoord g q).2 := by
      rw [← e, Canon.DoubleModel.rounded_spaceCollar, ← Canon.DoubleModel.collarLevel_zero] at hq0
      exact (Canon.DoubleModel.strictMono_collarLevel (g + 1)).le_iff_le.1 hq0
    apply DGGPR.StateSpace.Handlebody.injective_toSpace g
    rw [DGGPR.StateSpace.Handlebody.toSpace_ofSpace g hq,
      DGGPR.StateSpace.Handlebody.toSpace_outCollar]
    have e2 : (Manifold.halfLineMk (collarCoord g q).2).1 0 = (collarCoord g q).2 :=
      Manifold.halfLineCoord_mk_of_nonneg hs
    rw [e2, e, Skein.coords3_ofCoords3]
  have hev : ∀ᶠ q in 𝓝[solid g] p,
      rounded (g + 1) (Skein.ofCoords3 q) < Canon.StandardCollar.level (g + 1) :=
    nhdsWithin_le_nhds ((isOpen_lt hc continuous_const).mem_nhds
      (show _ < Canon.StandardCollar.level (g + 1) by linarith))
  have hh : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 1) ∞
      (fun q => Manifold.halfLineMk (collarCoord g q).2) (solid g) p := by
    rw [Manifold.contMDiffWithinAt_iff_halfLineCoord_comp]
    refine (contMDiffAt_snd.comp p hcc).contMDiffWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hev, self_mem_nhdsWithin] with q hq hqs
      have hq0 : Canon.StandardCollar.level (g + 1) / 2 ≤
        rounded (g + 1) (Skein.ofCoords3 q) := hqs
      have e := spaceCollar_collarCoord (g := g) (p := q) (by linarith) hq
      refine Manifold.halfLineCoord_mk_of_nonneg ?_
      rw [← e, Canon.DoubleModel.rounded_spaceCollar, ← Canon.DoubleModel.collarLevel_zero] at hq0
      exact (Canon.DoubleModel.strictMono_collarLevel (g + 1)).le_iff_le.1 hq0
    · have e := spaceCollar_collarCoord (g := g) (p := p) (by linarith) (by linarith)
      refine Manifold.halfLineCoord_mk_of_nonneg ?_
      rw [← e, Canon.DoubleModel.rounded_spaceCollar, ← Canon.DoubleModel.collarLevel_zero] at hp'
      exact (Canon.DoubleModel.strictMono_collarLevel (g + 1)).le_iff_le.1 hp'
  refine (((DGGPR.StateSpace.Handlebody.bordism g).isLocalDiffeomorph_outCollar.contMDiff
    |>.contMDiffAt).comp_contMDiffWithinAt p
      (hh.prodMk (contMDiffAt_fst.comp p hcc).contMDiffWithinAt)).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hev, self_mem_nhdsWithin] with q hq hqs
    exact key q hqs hq
  · exact key p hp (by linarith)

/-- A point of the middle level is read back from its foot on the surface. -/
theorem toSpace_outEnd_collarCoord {p : ℝ × ℝ × ℝ}
    (hp : rounded (g + 1) (Skein.ofCoords3 p) = Canon.StandardCollar.level (g + 1) / 2) :
    (collarCoord g p).2 = 0 ∧
      toSpace g ((DGGPR.StateSpace.Handlebody.bordism g).outEnd (collarCoord g p).1) = p := by
  have hL := (Canon.StandardCollar.level_spec (g + 1)).1
  have e1 := spaceCollar_collarCoord (g := g) (p := p) (by rw [hp]; linarith) (by rw [hp]; linarith)
  have e2 : (collarCoord g p).2 = 0 := by
    rw [← e1, Canon.DoubleModel.rounded_spaceCollar, ← Canon.DoubleModel.collarLevel_zero] at hp
    exact (Canon.DoubleModel.strictMono_collarLevel (g + 1)).injective hp
  refine ⟨e2, ?_⟩
  show toSpace g ((DGGPR.StateSpace.Handlebody.bordism g).outCollar
    (Manifold.halfLineMk 0, _)) = _
  rw [DGGPR.StateSpace.Handlebody.toSpace_outCollar]
  have e3 : (Manifold.halfLineMk (0 : ℝ)).1 0 = 0 := Manifold.halfLineCoord_mk_of_nonneg le_rfl
  rw [e3, ← e2, Prod.mk.eta, e1, Skein.coords3_ofCoords3]

/-- **A map of space carrying the handlebody onto itself is a diffeomorphism of it**, and so is
its restriction to the surface. -/
theorem exists_diffeo_of_spaceMaps {G G' : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hG : MapsTo G (solid g) (solid g)) (hG' : MapsTo G' (solid g) (solid g))
    (hl : ∀ p ∈ solid g, G' (G p) = p) (hr : ∀ p ∈ solid g, G (G' p) = p)
    (hb : ∀ p ∈ solid g, G p ∈ openSolid g ↔ p ∈ openSolid g)
    (hs : ∀ p ∈ solid g, ContDiffWithinAt ℝ ∞ G (solid g) p)
    (hs' : ∀ p ∈ solid g, ContDiffWithinAt ℝ ∞ G' (solid g) p)
    {p₀ : ℝ × ℝ × ℝ} (hp₀ : p₀ ∈ openSolid g) (hid : G =ᶠ[𝓝 p₀] id) :
    ∃ (Φ : HandlebodyDiffeo g) (f : (DGGPR.StateSpace.Handlebody.surface g).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
        (DGGPR.StateSpace.Handlebody.surface g).carrier),
      (DGGPR.StateSpace.Handlebody.bordism g).orientation.Preserves
        (DGGPR.StateSpace.Handlebody.bordism g).orientation Φ ∧
      (∀ w, toSpace g (Φ w) = G (toSpace g w)) ∧
      ∀ y, Φ ((DGGPR.StateSpace.Handlebody.bordism g).outEnd y) =
        (DGGPR.StateSpace.Handlebody.bordism g).outEnd (f y) := by
  let B := DGGPR.StateSpace.Handlebody.bordism g
  have hmem : ∀ w, toSpace g w ∈ solid g := fun w =>
    DGGPR.StateSpace.Handlebody.range_toSpace g ▸ mem_range_self w
  have hts := fun p => DGGPR.StateSpace.Handlebody.toSpace_ofSpace g (p := p)
  have hcm : ∀ H : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, MapsTo H (solid g) (solid g) →
      (∀ p ∈ solid g, ContDiffWithinAt ℝ ∞ H (solid g) p) →
      ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ fun w => ofSpace g (H (toSpace g w)) := by
    intro H hH hHs w
    have h1 : ContMDiffAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (fun w => H (toSpace g w)) w :=
      ((hHs _ (hmem w)).contMDiffWithinAt.comp w
        (DGGPR.StateSpace.Handlebody.contMDiff_toSpace g).contMDiffAt.contMDiffWithinAt
        fun v (_ : v ∈ univ) => hmem v).contMDiffAt univ_mem
    exact ((contMDiffWithinAt_ofSpace (hH (hmem w))).comp w h1.contMDiffWithinAt
      (fun v _ => hH (hmem v))).contMDiffAt univ_mem
  let Φ : HandlebodyDiffeo g :=
    { toFun := fun w => ofSpace g (G (toSpace g w))
      invFun := fun w => ofSpace g (G' (toSpace g w))
      left_inv := fun w => by
        simp only [hts _ (hG (hmem w)), hl _ (hmem w),
          DGGPR.StateSpace.Handlebody.ofSpace_toSpace]
      right_inv := fun w => by
        simp only [hts _ (hG' (hmem w)), hr _ (hmem w),
          DGGPR.StateSpace.Handlebody.ofSpace_toSpace]
      contMDiff_toFun := hcm G hG hs
      contMDiff_invFun := hcm G' hG' hs' }
  have hb' : ∀ p ∈ solid g, G' p ∈ openSolid g ↔ p ∈ openSolid g := fun p hp => by
    rw [← hb _ (hG' hp), hr p hp]
  have hL := (Canon.StandardCollar.level_spec (g + 1)).1
  have hend : ∀ y, rounded (g + 1) (Skein.ofCoords3 (toSpace g (B.outEnd y))) =
      Canon.StandardCollar.level (g + 1) / 2 := by
    intro y
    show rounded (g + 1) (Skein.ofCoords3 (toSpace g (B.outCollar (Manifold.halfLineMk 0, y)))) = _
    rw [DGGPR.StateSpace.Handlebody.toSpace_outCollar, Skein.ofCoords3_coords3,
      Canon.DoubleModel.rounded_spaceCollar]
    show Canon.DoubleModel.collarLevel (g + 1) (Manifold.halfLineCoord (Manifold.halfLineMk 0)) = _
    rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl, Canon.DoubleModel.collarLevel_zero]
  have hlev : ∀ H : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, MapsTo H (solid g) (solid g) →
      (∀ p ∈ solid g, H p ∈ openSolid g ↔ p ∈ openSolid g) → ∀ y,
      rounded (g + 1) (Skein.ofCoords3 (H (toSpace g (B.outEnd y)))) =
        Canon.StandardCollar.level (g + 1) / 2 := fun H hH hHb y =>
    le_antisymm (not_lt.1 fun h => (hend y).not_gt ((hHb _ (hmem _)).1 h)) (hH (hmem _))
  have hfoot : ∀ H : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, MapsTo H (solid g) (solid g) →
      (∀ p ∈ solid g, H p ∈ openSolid g ↔ p ∈ openSolid g) → ∀ y,
      B.outEnd (collarCoord g (H (toSpace g (B.outEnd y)))).1 =
        ofSpace g (H (toSpace g (B.outEnd y))) := by
    intro H hH hHb y
    have e := hlev H hH hHb y
    have e1 := spaceCollar_collarCoord (g := g) (p := H (toSpace g (B.outEnd y)))
      (by rw [e]; linarith) (by rw [e]; linarith)
    have e2 : (collarCoord g (H (toSpace g (B.outEnd y)))).2 = 0 := by
      rw [← e1, Canon.DoubleModel.rounded_spaceCollar, ← Canon.DoubleModel.collarLevel_zero] at e
      exact (Canon.DoubleModel.strictMono_collarLevel (g + 1)).injective e
    apply DGGPR.StateSpace.Handlebody.injective_toSpace g
    rw [hts _ (hH (hmem _))]
    show toSpace g (B.outCollar (Manifold.halfLineMk 0, _)) = _
    rw [DGGPR.StateSpace.Handlebody.toSpace_outCollar]
    have e3 : (Manifold.halfLineMk (0 : ℝ)).1 0 = 0 := Manifold.halfLineCoord_mk_of_nonneg le_rfl
    rw [e3, ← e2, Prod.mk.eta, e1, Skein.coords3_ofCoords3]
  have hfs : ∀ H : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, MapsTo H (solid g) (solid g) →
      (∀ p ∈ solid g, H p ∈ openSolid g ↔ p ∈ openSolid g) →
      (∀ p ∈ solid g, ContDiffWithinAt ℝ ∞ H (solid g) p) →
      ContMDiff (𝓡 2) (𝓡 2) ∞ fun y : (DGGPR.StateSpace.Handlebody.surface g).carrier =>
        (collarCoord g (H (toSpace g (B.outEnd y)))).1 := by
    intro H hH hHb hHs y
    have e := hlev H hH hHb y
    have h1 : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (fun y => H (toSpace g (B.outEnd y))) y :=
      ((hHs _ (hmem _)).contMDiffWithinAt.comp y
        ((DGGPR.StateSpace.Handlebody.contMDiff_toSpace g).comp
          B.contMDiff_outEnd).contMDiffAt.contMDiffWithinAt
        fun v (_ : v ∈ univ) => hmem _).contMDiffAt univ_mem
    exact (contMDiffAt_fst.comp _ (contMDiffAt_collarCoord
      (by rw [e]; linarith) (by rw [e]; linarith))).comp y h1
  have hinj : Injective B.outEnd := fun a b h => by
    have := congrArg (toSpace g) h
    exact congrArg Prod.snd (B.isOpenEmbedding_outCollar.injective h :
      ((Manifold.halfLineMk 0, a) : EuclideanHalfSpace 1 × _) = (Manifold.halfLineMk 0, b))
  let f : (DGGPR.StateSpace.Handlebody.surface g).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (DGGPR.StateSpace.Handlebody.surface g).carrier :=
    { toFun := fun y => (collarCoord g (G (toSpace g (B.outEnd y)))).1
      invFun := fun y => (collarCoord g (G' (toSpace g (B.outEnd y)))).1
      left_inv := fun y => hinj (by
        rw [hfoot G' hG' hb', hfoot G hG hb, hts _ (hG (hmem _)), hl _ (hmem _),
          DGGPR.StateSpace.Handlebody.ofSpace_toSpace])
      right_inv := fun y => hinj (by
        rw [hfoot G hG hb, hfoot G' hG' hb', hts _ (hG' (hmem _)), hr _ (hmem _),
          DGGPR.StateSpace.Handlebody.ofSpace_toSpace])
      contMDiff_toFun := hfs G hG hb hs
      contMDiff_invFun := hfs G' hG' hb' hs' }
  refine ⟨Φ, f, ?_, fun w => hts _ (hG (hmem w)), fun y => (hfoot G hG hb y).symm⟩
  have := DGGPR.StateSpace.Handlebody.connectedSpace g
  intro w
  have hp₀' := DGGPR.StateSpace.Handlebody.openSolid_subset_solid g hp₀
  have h₀ : B.orientation.PreservesAt B.orientation Φ (ofSpace g p₀) := by
    refine (Manifold.Orientation.preservesAt_id _ _).congr_of_eventuallyEq ?_
    have ht : Tendsto (toSpace g) (𝓝 (ofSpace g p₀)) (𝓝 p₀) := by
      have := (DGGPR.StateSpace.Handlebody.contMDiff_toSpace g).continuous.tendsto (ofSpace g p₀)
      rwa [hts _ hp₀'] at this
    filter_upwards [ht.eventually hid] with v hv
    show v = ofSpace g (G (toSpace g v))
    rw [hv]
    exact (DGGPR.StateSpace.Handlebody.ofSpace_toSpace g v).symm
  exact h₀.of_isPreconnected_of_isLocalDiffeomorphAt (by simp) isPreconnected_univ
    (fun v _ => Φ.isLocalDiffeomorph v) (mem_univ _) (mem_univ w)

end DefectTQFT.HandlebodyModel

end
