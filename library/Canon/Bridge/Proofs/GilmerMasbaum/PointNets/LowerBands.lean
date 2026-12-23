/-
The bands of the inner tangle of a picture with legs.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.PointNets.CrossingDepths
import Canon.Bridge.Proofs.GilmerMasbaum.PointNets.CutPicture
import Canon.Bridge.Proofs.GilmerMasbaum.PointNets.LegPlane
import Canon.Bridge.Proofs.GilmerMasbaum.StandardPair.Pieces
import Canon.Bridge.Proofs.GilmerMasbaum.TurnbackBox
import Canon.Lemmas.Skein.Relative.Fibrewise

/-!
# The bands of a lower tangle

The lower part of the thin ribbons of a picture with legs, cut at a depth next to the rim, is swept
out in the inner piece by bands whose rectangles are the products of the cables with the depth up
to one third of a unit beyond the cut, and whose middle lines are the lines of the picture in the
middle plane inside the core.

## Main definitions

* `Canon.BHMVPlanar.lowerLines`: the lines of the lower part.
* `Canon.BHMVPlanar.IsLowerBands`: what is asked of the bands.

## Main results

* `Canon.BHMVPlanar.eventually_exists_isLowerBands`
-/

noncomputable section

open Set Function Filter Topology
open Canon.PlanarMatching (petalSize bundleSize)
open Canon.Skein.LineKink (Space)
open GilmerMasbaum (sectorSet rimRadius rimCollar collarCore openCore innerPiece innerMap
  lineCollar)
open _root_.Skein (endGerm productEnd)
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

variable {g n : ℕ} {a : Fin g → ℕ}

/-- The lines of the lower part of a picture with legs: the tracks of the pieces at the lower row
other than legs, and the legs between the rows. -/
def lowerLines {c : Fin n → ℕ} (D : PlanarMatching 0 (petalSize a + bundleSize c)) :
    Set (ℝ × ℝ) :=
  (⋃ i, ⋃ (_ : tilt (.inl i : Place a a c) = 0), track D D (.inl i) '' Icc 0 1) ∪
    {p | ∃ q, p.2 ∈ Icc 0 (netHeight g) ∧ p.1 = legSlope g c q * legLevel g p.2}

variable {S : BordismB.ExtendedSurface} {P : WRT.BandedPoints S}

/-- The bands and rectangles sweep out the inner tangle of the lower part of the picture, are
products of the cables with the depth next to the cut, and have its lines as middle lines. -/
structure IsLowerBands
    {e : S.surface.toOther.reverse.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Canon.HandlebodyProfile.Surface g}
    (he : Canon.IsOrientationPreserving S.surface.toOther.reverse.orientation
      (Canon.StandardCollar.orientation g) e)
    (p₀ : standardHandlebodyUnion [g]) (w : ℝ)
    (D : PlanarMatching 0 (petalSize a + bundleSize P.colour)) (ε : ℝ) {nb nm : ℕ}
    (b : Fin nb → ℝ × ℝ →
      (innerPiece (GilmerMasbaum.isBoundaryCollar_rimCollar e he) p₀ w).toBordismB.carrier)
    (r : Fin nm → ℝ × ℝ →
      (innerPiece (GilmerMasbaum.isBoundaryCollar_rimCollar e he) p₀ w).toBordismB.carrier) :
    Prop where
  /-- They parametrise a relative link at the cables. -/
  param : _root_.Skein.IsRelLinkParam (𝓡∂ (2 + 1)) univ
    (fun l t => (innerPiece (GilmerMasbaum.isBoundaryCollar_rimCollar e he) p₀ w).toBordismB.inCollar
      (_root_.Manifold.halfLineMk 0, P.cable l (-t))) b r
  /-- They sweep out the lower part in the core. -/
  set_eq : innerMap (GilmerMasbaum.isBoundaryCollar_rimCollar e he) w ⁻¹'
      (lowerPart D ε ∩ collarCore (rimCollar e) w) =
    _root_.Skein.bandSet b ∪ _root_.Skein.arcSet r
  /-- They end in products. -/
  product : ∀ j i l,
    (∀ t ∈ Icc (-1 : ℝ) 1, endGerm (r j) i (0, t) =
        (innerPiece (GilmerMasbaum.isBoundaryCollar_rimCollar e he) p₀ w).toBordismB.inCollar
          (_root_.Manifold.halfLineMk 0, P.cable l (-t))) →
      ∀ s ∈ Icc (0 : ℝ) (1 / 3), ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (r j) i (s, t) =
        productEnd (innerPiece (GilmerMasbaum.isBoundaryCollar_rimCollar e he) p₀
          w).toBordismB.inCollar (fun t => P.cable l (-t)) 1 (s, t)
  /-- Their middle lines are those of the picture. -/
  lines : innerMap (GilmerMasbaum.isBoundaryCollar_rimCollar e he) w ''
      _root_.Skein.coreLines b r =
    planePoint '' lowerLines D ∩ collarCore (rimCollar e) w

/-- The middle lines of the pieces inside the core are the lines of the lower part. -/
theorem iUnion_proj_framedPiece_inter
    (D : PlanarMatching 0 (petalSize a + bundleSize P.colour)) {ε : ℝ} {N : Set Space}
    (hN : N ⊆ (standardHandlebodyUnion [g] : Set Space))
    (hup : ∀ v ∈ upperRibbons D ε, v ∉ standardHandlebodyUnion [g]) :
    (⋃ p, (fun u => (framedPiece D D p (0, u)).proj) '' Icc 0 1) ∩ N =
      planePoint '' lowerLines D ∩ N := by
  have hproj : ∀ (p : Place a a P.colour) (u : ℝ),
      ((framedPiece D D p (0, u)).proj : Space) = planePoint (track D D p u) := fun p u =>
    proj_framedPiece D D p (0, u)
  obtain ⟨e0, e1⟩ := legRise_zero_one g (petalSize a) (petalSize a)
  have hm := strictMono_legRise g (petalSize a) (petalSize a)
  refine Subset.antisymm ?_ ?_
  · rintro v ⟨hv, hvN⟩
    obtain ⟨p, u, hu, rfl⟩ := mem_iUnion.1 hv
    refine ⟨⟨track D D p u, ?_, (hproj p u).symm⟩, hvN⟩
    rcases tilt_cases p with h | ⟨q, rfl⟩
    · rcases p with i | i
      · exact .inl (mem_iUnion₂.2 ⟨i, h, mem_image_of_mem _ hu⟩)
      · refine absurd (hN hvN) (hup _ (mem_iUnion₂.2 ⟨i, h, ?_⟩))
        exact ⟨u, hu, 0, by norm_num, ribbonPoint_zero ε _⟩
    · refine .inr ⟨q, ?_, ?_⟩ <;> rw [track_legStart, legTrack]
      have ht : legTime P.colour q u ∈ Icc (0 : ℝ) 1 := by
        unfold legTime
        split_ifs
        exacts [⟨by linarith [hu.2], by linarith [hu.1]⟩, hu]
      exact ⟨e0 ▸ hm.monotone ht.1, e1 ▸ hm.monotone ht.2⟩
  · rintro v ⟨⟨x, hx, rfl⟩, hvN⟩
    refine ⟨?_, hvN⟩
    rcases hx with hx | ⟨q, hy, hx⟩
    · obtain ⟨i, -, u, hu, rfl⟩ := mem_iUnion₂.1 hx
      exact mem_iUnion.2 ⟨_, u, hu, hproj _ u⟩
    · obtain ⟨s, hs, hrise⟩ := intermediate_value_Icc zero_le_one
        (contDiff_legRise g (petalSize a) (petalSize a)).continuous.continuousOn
        (show x.2 ∈ Icc (legRise g (petalSize a) (petalSize a) 0)
          (legRise g (petalSize a) (petalSize a) 1) by rwa [e0, e1])
      refine mem_iUnion.2 ⟨legStart a a P.colour q, legTime P.colour q s, ?_,
        (hproj _ _).trans (congrArg planePoint ?_)⟩
      · unfold legTime
        split_ifs
        exacts [⟨by linarith [hs.2], by linarith [hs.1]⟩, hs]
      · have ht : legTime P.colour q (legTime P.colour q s) = s := by
          unfold legTime
          split_ifs <;> ring
        rw [track_legStart, ht, legTrack, hrise]
        exact Prod.ext hx.symm rfl

/-- **The change of parameter of a gap**: between an entering and a leaving crossing of legs the
time runs through the crossings at growing depth near both ends. -/
theorem exists_crossChange {c : Fin n → ℕ} {qx qy : Fin (bundleSize c)} {ε w K K' J J' L : ℝ}
    (hε : IsThin g c ε)
    (hw : ∀ d ≤ w + 1, (3 * (g : ℝ) + 2) ^ 2 - crossWindow g < rimRadius g d ^ 2)
    (hK : 0 < K) (hKK : K' = K) (hx : legSign c qx = 1) (hy : legSign c qy = -1)
    (h0 : ∀ t ∈ Icc (-1 : ℝ) 1,
      (J + crossTime a a c qx w ε t) / K < (J' + crossTime a a c qy w ε t) / K' + L)
    (hne : ∀ t ∈ Icc (-1 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1,
      (J + crossTime a a c qx (w + u) ε t) / K ≠
        (J' + crossTime a a c qy (w + (1 - u')) ε t) / K' + L) :
    ∃ ψ : ℝ × ℝ → ℝ, _root_.Skein.IsFibreChange ψ ∧ ∀ t ∈ Icc (-1 : ℝ) 1,
      (∀ s ∈ Icc (0 : ℝ) (1 / 3),
        (J + crossTime a a c qx w ε t) / K + ψ (s, t) *
            ((J' + crossTime a a c qy w ε t) / K' + L - (J + crossTime a a c qx w ε t) / K) =
          (J + crossTime a a c qx (w + s) ε t) / K) ∧
      ∀ s ∈ Icc (2 / 3 : ℝ) 1,
        (J + crossTime a a c qx w ε t) / K + ψ (s, t) *
            ((J' + crossTime a a c qy w ε t) / K' + L - (J + crossTime a a c qx w ε t) / K) =
          (J' + crossTime a a c qy (w + (1 - s)) ε t) / K' + L := by
  subst hKK
  have hs₀ : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => (J + crossTime a a c qx (w + z.1) ε z.2) / K')
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    (contDiffOn_const.add ((contDiffOn_crossTime hε hw).comp
      ((contDiffOn_const.add contDiffOn_fst).prodMk contDiffOn_snd)
      fun z hz => ⟨mem_Iic.2 (by linarith [hz.1.2]), hz.2⟩)).div_const _
  have hs₁ : ContDiffOn ℝ ∞
      (fun z : ℝ × ℝ => (J' + crossTime a a c qy (w + (1 - z.1)) ε z.2) / K' + L)
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    ((contDiffOn_const.add ((contDiffOn_crossTime hε hw).comp
      ((contDiffOn_const.add (contDiffOn_const.sub contDiffOn_fst)).prodMk contDiffOn_snd)
      fun z hz => ⟨mem_Iic.2 (by linarith [hz.1.1]), hz.2⟩)).div_const _).add contDiffOn_const
  refine (_root_.Skein.exists_isFibreChange_eq hs₀ hs₁ ?_ ?_ ?_).imp fun ψ h =>
    ⟨h.1, fun t ht => by simpa using h.2 t ht⟩
  · intro s hs t ht
    obtain ⟨v, hv, hd⟩ := exists_hasDerivAt_crossTime (a := a) (b := a) (q := qx) hε hw
      (d := w + s) (by linarith [hs.2]) ht
    rw [hx, one_mul] at hv
    exact ⟨v / K', div_pos hv hK,
      (((hd.comp_const_add w s).const_add J).div_const _).hasDerivWithinAt⟩
  · intro s hs t ht
    obtain ⟨v, hv, hd⟩ := exists_hasDerivAt_crossTime (a := a) (b := a) (q := qy) hε hw
      (d := w + (1 - s)) (by linarith [hs.1]) ht
    rw [hy] at hv
    have h := (hd.comp s (((hasDerivAt_id s).const_sub 1).const_add w)).const_add J'
    exact ⟨v * -1 / K', div_pos (by linarith) hK,
      ((h.div_const _).add_const L).hasDerivWithinAt⟩
  · -- the crossings at different depths do not meet
    intro s hs s' hs' t ht
    set F : ℝ × ℝ → ℝ := fun z => (J' + crossTime a a c qy (w + (1 - z.2)) ε t) / K' + L -
      (J + crossTime a a c qx (w + z.1) ε t) / K' with hF
    have hc₁ : ContinuousOn (fun z : ℝ × ℝ => (z.2, t)) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
      (continuous_snd.prodMk continuous_const).continuousOn
    have hc₀ : ContinuousOn (fun z : ℝ × ℝ => (z.1, t)) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
      (continuous_fst.prodMk continuous_const).continuousOn
    have hF₁ := hs₁.continuousOn.comp hc₁ fun z hz => ⟨hz.2, ht⟩
    have hF₀ := hs₀.continuousOn.comp hc₀ fun z hz => ⟨hz.1, ht⟩
    have hFc : ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := hF₁.sub hF₀
    have h01 : ((0 : ℝ), (1 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by simp
    have h0' : 0 < F (0, 1) := by
      simp only [hF, sub_self, add_zero]
      exact sub_pos.2 (h0 t ht)
    by_contra hle
    obtain ⟨z, hz, hz0⟩ := (isPreconnected_Icc.prod isPreconnected_Icc).intermediate_value
      (show (s, s') ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 from ⟨hs, hs'⟩) h01 hFc
      (show (0 : ℝ) ∈ Icc (F (s, s')) (F (0, 1)) from
        ⟨sub_nonpos.2 (not_lt.1 hle), h0'.le⟩)
    exact hne t ht z.1 hz.1 z.2 hz.2 (sub_eq_zero.1 hz0).symm

/-- **The bands of a lower tangle.**  For a small width, whenever the lower ribbons are deep and
the legs are in the sectors next to a depth, there are bands and rectangles as asked. -/
theorem eventually_exists_isLowerBands
    (D : PlanarMatching 0 (petalSize a + bundleSize P.colour)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ (e : S.surface.toOther.reverse.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
          Canon.HandlebodyProfile.Surface g)
        (he : Canon.IsOrientationPreserving S.surface.toOther.reverse.orientation
          (Canon.StandardCollar.orientation g) e)
        (p₀ : standardHandlebodyUnion [g]) (w : ℝ) [Nonempty S.surface.carrier],
      IsThin g P.colour ε →
      (∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
        e (P.interval i t) = rimPoint g (rimSlope g P.colour ε i t)) →
      (∀ d ≤ w + 1, (3 * (g : ℝ) + 2) ^ 2 - crossWindow g < rimRadius g d ^ 2) →
      (∀ v ∈ lowerRibbons D ε, v ∈ openCore (rimCollar e) w) →
      (∀ v ∈ legRibbons g P.colour ε, v ∉ sectorSet g P.colour ε →
        v ∈ openCore (rimCollar e) w ∨ v ∉ standardHandlebodyUnion [g]) →
      ∃ (nb nm : ℕ) (b : Fin nb → ℝ × ℝ →
          (innerPiece (GilmerMasbaum.isBoundaryCollar_rimCollar e he) p₀ w).toBordismB.carrier)
        (r : Fin nm → ℝ × ℝ →
          (innerPiece (GilmerMasbaum.isBoundaryCollar_rimCollar e he) p₀ w).toBordismB.carrier),
        IsLowerBands he p₀ w D ε b r := by
  obtain ⟨ε₀, hε₀, hfam⟩ := (isPieceFamily_framedPiece D D).exists_pos_forall_isFamilyCrossing 0
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds hε₀),
    eventually_nhdsWithin_of_eventually_nhds (eventually_upperRibbons D),
    eventually_nhdsWithin_of_eventually_nhds (eventually_legRibbons g P.colour)]
    with ε hε0 hεle hup hlegs
  intro e he p₀ w _ hε hint hw hlow hleg
  obtain ⟨n₀, β, hβ, hβset, hline, hcover, hcr⟩ := hfam ε hε0 hεle
  have hcol := GilmerMasbaum.isBoundaryCollar_rimCollar e he
  set N : Set Space := collarCore (rimCollar e) w with hN
  set q : Fin P.strandCount → Fin (bundleSize P.colour) := strandPlace P.colour with hq
  set σ : Fin P.strandCount → ℝ := fun x => -legSign P.colour (q x) with hσ
  have hwb : (3 * (g : ℝ) + 2) ^ 2 - crossWindow g < rimRadius g w ^ 2 := hw w (by linarith)
  have hσ1 : ∀ x, σ x = 1 ∨ σ x = -1 := fun x => by
    simp only [hσ, legSign]
    split_ifs <;> simp
  obtain ⟨comp, j, K, hK, hcross, hrib⟩ := hcr N
    (GilmerMasbaum.isCompact_collarCore hcol w).isClosed P.strandCount
    (fun x => legStart a a P.colour (q x)) (fun x => crossTime a a P.colour (q x) w ε) σ
    ((injective_legStart _ _ _).comp (injective_strandPlace P.colour)) hσ1
    (fun x => crossTime_mem hε hwb)
    (fun p u hu t ht => ribbonPoint_mem_frontier_iff D D he hleg hε hwb hlow hup p hu ht)
    (fun x => legStart_side D D hleg hlegs (q x))
  -- the ribbons at a depth next to the cut are the cables
  set T : Fin P.strandCount → ℝ × ℝ → ℝ := fun x p =>
    (j x + crossTime a a P.colour (q x) p.1 ε p.2) / K (comp x) with hT
  have hpt : ∀ x, ∀ d ≤ w + 1, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ m : ℤ,
      β (comp x) (T x (d, σ x * t) + m, σ x * t) = lineCollar (rimCollar e) (d, P.cable x t) := by
    intro x d hd t ht m
    rw [← ribbonPoint_crossTime D D hint hε (hw d hd) x ht]
    exact hrib x _ (Ioo_subset_Ico_self ((crossTime_mem hε (hw d hd)).2
      (neg_legSign_mul_mem _ _ ht))) m _
  have hσt : ∀ x, ∀ t ∈ Icc (-1 : ℝ) 1, σ x * t ∈ Icc (-1 : ℝ) 1 := fun x t ht =>
    neg_legSign_mul_mem _ _ ht
  have hσσ : ∀ x t, σ x * (σ x * t) = t := fun x t => by
    rcases hσ1 x with h | h <;> rw [h] <;> ring
  set ξ : Fin P.strandCount → ℝ → Space := fun x t =>
    lineCollar (rimCollar e) (w, P.cable x t) with hξdef
  obtain ⟨n', m', b', r', hparam, hset', hb', hr'⟩ := hcross.exists_isRelLinkParam_inter hβ
    (ξ := ξ) fun x t ht => by
      have h := (hpt x w (by linarith) t ht 0).symm
      rwa [Int.cast_zero, add_zero] at h
  choose x y l hx hnext hgap using hr'
  have hcomp : ∀ p, comp (y p) = comp (x p) := fun p => (hnext p).1
  have hy : ∀ p, σ (y p) = 1 := fun p => by
    rw [(hcross.sign_eq_neg_and_side_of_isNext hβ (hnext p)).1, hx p]
    norm_num
  have hTsm : ∀ x, ContDiffOn ℝ ∞ (T x) (Iic (w + 1) ×ˢ Icc (-1 : ℝ) 1) := fun x =>
    (contDiffOn_const.add (contDiffOn_crossTime hε hw)).div_const _
  -- the changes of parameter
  have hψ : ∀ p, ∃ ψ : ℝ × ℝ → ℝ, _root_.Skein.IsFibreChange ψ ∧ ∀ t ∈ Icc (-1 : ℝ) 1,
      (∀ s ∈ Icc (0 : ℝ) (1 / 3),
        T (x p) (w, t) + ψ (s, t) * (T (y p) (w, t) + l p - T (x p) (w, t)) =
          T (x p) (w + s, t)) ∧
      ∀ s ∈ Icc (2 / 3 : ℝ) 1,
        T (x p) (w, t) + ψ (s, t) * (T (y p) (w, t) + l p - T (x p) (w, t)) =
          T (y p) (w + (1 - s), t) + l p := by
    intro p
    refine exists_crossChange hε hw (hK _) (hcomp p ▸ rfl) ?_ ?_ ?_ ?_
    · have := hx p
      simp only [hσ] at this
      linarith
    · have := hy p
      simp only [hσ] at this
      linarith
    · intro t ht
      exact hcross.lt_of_lt_zero (hnext p).1.symm (hnext p).2.1 ht
    · intro t ht u hu u' hu' he'
      have h1 := hpt (x p) (w + u) (by linarith [hu.2]) (σ (x p) * t) (hσt _ t ht) 0
      have h2 := hpt (y p) (w + (1 - u')) (by linarith [hu'.1]) (σ (y p) * t) (hσt _ t ht) (l p)
      rw [hσσ, Int.cast_zero, add_zero] at h1
      rw [hσσ] at h2
      simp only [hT] at h1 h2 he'
      rw [hcomp] at h2 he'
      rw [he'] at h1
      rw [h1] at h2
      obtain ⟨hxy, -⟩ := WRT.BandedPoints.cable_eq_cable (hσt _ t ht) (hσt _ t ht)
        (Prod.ext_iff.1 (GilmerMasbaum.injective_lineCollar hcol h2)).2
      have := hy p
      rw [← hxy, hx p] at this
      norm_num at this
  choose ψ hψ hψeq using hψ
  set r₁ : Fin m' → ℝ × ℝ → Space := fun p z => r' p (ψ p z, z.2) with hr₁
  have hparam₁ : _root_.Skein.IsRelLinkParam (𝓡 3) N ξ b' r₁ := hparam.comp_fibrewise hψ
  have hval : ∀ p s t, r₁ p (s, t) = β (comp (x p))
      (T (x p) (w, t) + ψ p (s, t) * (T (y p) (w, t) + l p - T (x p) (w, t)), t) := fun p s t => by
    simp only [hr₁, hgap p]
    rfl
  have hend : ∀ p i, ∃ z, ∀ s ∈ Icc (0 : ℝ) (1 / 3), ∀ t ∈ Icc (-1 : ℝ) 1,
      endGerm (r₁ p) i (s, t) = lineCollar (rimCollar e) (w + s, P.cable z t) := by
    intro p i
    cases i
    · refine ⟨x p, fun s hs t ht => ?_⟩
      have ht' : -t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      rw [_root_.Skein.endGerm_false, hval, (hψeq p _ ht').1 s hs]
      have h := hpt (x p) (w + s) (by linarith [hs.2]) t ht 0
      rwa [hx p, neg_one_mul, Int.cast_zero, add_zero] at h
    · refine ⟨y p, fun s hs t ht => ?_⟩
      rw [_root_.Skein.endGerm_true, hval,
        (hψeq p t ht).2 (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩, sub_sub_cancel]
      have h := hpt (y p) (w + s) (by linarith [hs.2]) t ht (l p)
      rwa [hy p, one_mul, hcomp] at h
  -- into the inner piece
  obtain ⟨R, hR, hRj⟩ := GilmerMasbaum.exists_innerRetraction (p₀ := p₀) hcol w
  obtain ⟨b₂, hparam₂, hb₂⟩ := hparam₁.exists_image_retraction hR hRj
    (fun v _ => (GilmerMasbaum.contMDiff_innerMap hcol w).mdifferentiableAt (by simp))
    fun v hv => by
      rw [GilmerMasbaum.mem_boundary_innerPiece_iff, hRj v hv,
        GilmerMasbaum.frontier_collarCore hcol]
  have hRξ : ∀ l d, 0 ≤ d → ∀ t, R (lineCollar (rimCollar e) (w + d, P.cable l t)) =
      (innerPiece hcol p₀ w).toBordismB.inCollar (_root_.Manifold.halfLineMk d, P.cable l t) := by
    intro l d hd t
    refine GilmerMasbaum.injective_innerMap hcol w ?_
    rw [GilmerMasbaum.innerMap_inCollar, hRj _ ((GilmerMasbaum.lineCollar_mem_collarCore_iff
      hcol).2 (le_add_of_nonneg_right hd)), _root_.Manifold.halfLineCoord_mk_of_nonneg hd]
  have hinter : ∀ v, v ∈ lowerPart D ε ∩ N ↔ v ∈ _root_.Skein.bandSet β ∩ N := by
    intro v
    have hu : _root_.Skein.bandSet β = lowerRibbons D ε ∪ upperRibbons D ε ∪
        legRibbons g P.colour ε := by
      rw [hβset, image2_iUnion_left, ← iUnion_pieceRibbon D D ε]
      exact iUnion_congr fun p => by rw [image2_image_left]; rfl
    rw [hu, lowerPart]
    constructor
    · rintro ⟨h | h, hv⟩
      exacts [⟨.inl (.inl h), hv⟩, ⟨.inr h, hv⟩]
    · rintro ⟨(h | h) | h, hv⟩
      exacts [⟨.inl h, hv⟩, absurd (GilmerMasbaum.collarCore_subset w hv) (hup v h), ⟨.inr h, hv⟩]
  refine ⟨n', m', b₂, fun p z => R (r₁ p (1 - z.1, z.2)), ⟨?_, ?_, ?_, ?_⟩⟩
  · -- a relative link at the cables, run the other way
    have h := hparam₂.comp_neg
    convert h using 1
    funext l t
    have := hRξ l 0 le_rfl (-t)
    rwa [add_zero, eq_comm] at this
  · have harc : _root_.Skein.arcSet (fun p z => R (r₁ p (1 - z.1, z.2))) =
        R '' _root_.Skein.arcSet r' := by
      rw [← _root_.Skein.arcSet_comp_fibrewise r' hψ]
      ext v
      constructor
      · rintro ⟨p, s, t, h0, h1, ht, rfl⟩
        exact ⟨_, ⟨p, 1 - s, t, by linarith, by linarith, ht, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨p, s, t, h0, h1, ht, rfl⟩, rfl⟩
        exact ⟨p, 1 - s, t, by linarith, by linarith, ht, by simp [hr₁]⟩
    rw [harc]
    ext z
    rw [mem_preimage, hinter, hset']
    have hz : R (innerMap hcol w z) = z := GilmerMasbaum.injective_innerMap hcol w
      (hRj _ ((GilmerMasbaum.range_innerMap hcol w).le (mem_range_self z)))
    constructor
    · rintro (⟨i, s, t, ht, hv⟩ | hv)
      · exact .inl ⟨i, s, t, ht, by rw [hb₂ i s t ht, hv, hz]⟩
      · exact .inr ⟨_, hv, hz⟩
    · rintro (⟨i, s, t, ht, rfl⟩ | ⟨v, hv, rfl⟩)
      · rw [hb₂ i s t ht, hRj _ (interior_subset (hparam.2.1 i s t ht))]
        exact .inl ⟨i, s, t, ht, rfl⟩
      · rw [hRj _ (hset'.ge (.inr hv)).2]
        exact .inr hv
  · intro p i k hk s hs t ht
    have hflip : ∀ s t, endGerm (fun z => R (r₁ p (1 - z.1, z.2))) i (s, t) =
        R (endGerm (r₁ p) (!i) (s, -t)) := fun s t => by
      cases i <;> simp [endGerm]
    obtain ⟨z, hz⟩ := hend p (!i)
    have hneg : ∀ {t : ℝ}, t ∈ Icc (-1 : ℝ) 1 → -t ∈ Icc (-1 : ℝ) 1 := fun ht =>
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
    obtain rfl : z = k := by
      have h := hk 0 h0
      rw [hflip, hz 0 ⟨le_rfl, by norm_num⟩ _ (hneg h0), hRξ z 0 le_rfl] at h
      exact (WRT.BandedPoints.cable_eq_cable (hneg h0) (hneg h0)
        (Prod.ext_iff.1 ((innerPiece hcol p₀ w).toBordismB.injective_inCollar h)).2).1
    rw [hflip, hz s hs _ (hneg ht), hRξ z s hs.1, productEnd, one_mul]
  · -- the middle lines
    rw [← iUnion_proj_framedPiece_inter D (GilmerMasbaum.collarCore_subset w) hup]
    have h0 : |(0 : ℝ)| ≤ 1 := by norm_num
    have h0' : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
    ext v
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hz
      obtain ⟨i₀, a₀, hN', he'⟩ : ∃ i₀ a₀, β i₀ (a₀, 0) ∈ N ∧
          innerMap hcol w (Sum.elim b₂ (fun p z => R (r₁ p (1 - z.1, z.2))) i (s, 0)) =
            β i₀ (a₀, 0) := by
        rcases i with i | p
        · obtain ⟨i₀, hi₀⟩ := hb' i
          have hm := interior_subset (hparam.2.1 i s 0 h0)
          simp only [Sum.elim_inl, hb₂ i s 0 h0, hRj _ hm]
          exact ⟨i₀, s, hi₀ ▸ hm, by rw [hi₀]⟩
        · have hs' : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
          have hm := (hparam₁.2.2.2.2.2.2.1 p (1 - s, 0) ⟨hs', h0'⟩).1
          simp only [Sum.elim_inr, hRj _ hm]
          exact ⟨comp (x p), _, hval p (1 - s) 0 ▸ hm, hval p (1 - s) 0⟩
      obtain ⟨p, u, hu, hp⟩ := hline i₀ a₀
      refine ⟨mem_iUnion.2 ⟨p, u, Ico_subset_Icc_self hu, ?_⟩, ?_⟩
      · simp only [he', hp, ribbonPoint_zero]
      · simp only [he']
        exact hN'
    · rintro ⟨hv, hvN⟩
      obtain ⟨p, u, hu, rfl⟩ := mem_iUnion.1 hv
      obtain ⟨i₀, a₀, hi₀⟩ := hcover p u hu
      have e0 : β i₀ (a₀, 0) = (framedPiece D D p (0, u)).proj :=
        (hi₀ 0).trans (ribbonPoint_zero ε _)
      obtain ⟨i', s', t', ht', hv'⟩ | ⟨p', s', t', hs0, hs1, ht', hv'⟩ :
          (framedPiece D D p (0, u)).proj ∈
            _root_.Skein.bandSet b' ∪ _root_.Skein.arcSet r' :=
        hset'.le ⟨⟨i₀, a₀, 0, h0, e0⟩, hvN⟩
      · obtain ⟨i₁, hi₁⟩ := hb' i'
        obtain ⟨-, rfl, -⟩ := hβ.2.2.2.1 _ _ _ _ _ _ ht' h0
          ((hi₁ ▸ hv').trans e0.symm)
        exact ⟨_, mem_iUnion.2 ⟨.inl i', mem_image_of_mem _ (mem_univ s')⟩,
          by rw [Sum.elim_inl, hb₂ i' s' 0 h0, hRj _ (interior_subset (hparam.2.1 i' s' 0 h0))]
             exact hv'⟩
      · rw [hgap p'] at hv'
        obtain ⟨-, ht0, -⟩ := hβ.2.2.2.1 (comp (x p')) i₀ _ t' a₀ 0 ht' h0
          (hv'.trans e0.symm)
        subst ht0
        obtain ⟨s, hs, e1⟩ := ((hψ p').bijOn h0').surjOn (⟨hs0, hs1⟩ : s' ∈ Icc (0 : ℝ) 1)
        refine ⟨_, mem_iUnion.2 ⟨.inr p', mem_image_of_mem _
          (show 1 - s ∈ Icc (0 : ℝ) 1 from ⟨by linarith [hs.2], by linarith [hs.1]⟩)⟩, ?_⟩
        have hm := (hparam₁.2.2.2.2.2.2.1 p' (s, 0) ⟨hs, h0'⟩).1
        simp only [Sum.elim_inr, sub_sub_cancel, hRj _ hm]
        simp only [hr₁, hgap p', e1]
        exact hv'

end Canon.BHMVPlanar

end
