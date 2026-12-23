/-
The tangles of the two standard pieces given by pictures with legs and meridians.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.PointNets.Evaluation
import Canon.Bridge.Proofs.GilmerMasbaum.PointNets.LowerBands
import Canon.Bridge.Proofs.GilmerMasbaum.PointNets.CutPicture
import Canon.Bridge.Proofs.GilmerMasbaum.StandardPair.Sphere

/-!
# The standard tangles

For pictures with legs over rows up to a given size and finitely many choices of meridians, one
width and one standard position make the lower half of every picture a tangle of the inner piece
and the upper half, with meridians, one of the outer piece, so that the value of the first on the
second is the bracket of the whole picture, up to one scalar for all of them.

## Main definitions

* `Canon.BHMVPlanar.meridianRibbons`, `Canon.BHMVPlanar.upperPart`: the sets that are cut to the
  outer tangle.

## Main results

* `Canon.BHMVPlanar.exists_standardTangles`
-/

noncomputable section

open Set Function Real Filter Topology Bundle
open Canon.PlanarMatching (petalSize bundleSize)
open Canon.Skein.LineKink (Space)
open GilmerMasbaum (sectorSet sectorHeight rimRadius rimCollar collarCore openCore innerPiece
  outerPiece innerMap)
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

variable {g n : ℕ} {a b : Fin g → ℕ} {c : Fin n → ℕ}

/-- The ribbons of the meridians. -/
def meridianRibbons (G : Fin g → ℝ × ℝ → ℝ × ℝ) (τ : Fin g → Finset ℝ) (ε : ℝ) : Set Space :=
  image2 (ribbonPoint ε) (meridianSet G τ) (Icc (-1) 1)

/-- The part of the ribbons of a picture and of meridians that is cut to its outer tangle. -/
def upperPart (E : PlanarMatching 0 (petalSize b + bundleSize c)) (G : Fin g → ℝ × ℝ → ℝ × ℝ)
    (τ : Fin g → Finset ℝ) (ε : ℝ) : Set Space :=
  upperRibbons E ε ∪ legRibbons g c ε ∪ meridianRibbons G τ ε

/-- The ribbon of a piece is compact. -/
theorem isCompact_pieceRibbon (D : PlanarMatching 0 (petalSize a + bundleSize c))
    (E : PlanarMatching 0 (petalSize b + bundleSize c)) (p : Place a b c) (ε : ℝ) :
    IsCompact (pieceRibbon D E p ε) := by
  have h1 := (contDiff_track D E p).continuous.fst
  have h2 := (contDiff_track D E p).continuous.snd
  have h3 := (contDiff_sideVector D E p).continuous.fst
  have h4 := (contDiff_sideVector D E p).continuous.snd
  rw [pieceRibbon, ← image_prod]
  refine (isCompact_Icc.prod isCompact_Icc).image ?_
  simp only [ribbonPoint_framedPiece]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  have hu : Continuous fun x : ℝ × ℝ => x.1 := continuous_fst
  fin_cases i <;> simp
  exacts [(h1.comp hu).add ((continuous_const.mul continuous_snd).mul (h3.comp hu)),
    (h2.comp hu).add ((continuous_const.mul continuous_snd).mul (h4.comp hu)), continuous_const]

/-- The ribbons of the legs are compact. -/
theorem isCompact_legRibbons (g : ℕ) (c : Fin n → ℕ) (ε : ℝ) :
    IsCompact (legRibbons g c ε) := by
  have e : legRibbons g c ε = ⋃ q, (fun x : ℝ × ℝ => legRibbonPoint g c q ε x.1 x.2) ''
      (Icc (-1) 1 ×ˢ Icc 0 (netHeight g)) := by
    ext v
    simp only [legRibbons, mem_ofPred_eq, mem_iUnion, mem_image, mem_prod, Prod.exists]
    exact exists_congr fun q => ⟨fun ⟨t, ht, y, hy, e⟩ => ⟨t, y, ⟨ht, hy⟩, e⟩,
      fun ⟨t, y, ⟨ht, hy⟩, e⟩ => ⟨t, ht, y, hy, e⟩⟩
  rw [e]
  refine isCompact_iUnion fun q => (isCompact_Icc.prod isCompact_Icc).image ?_
  have := (contDiff_legLevel g).continuous
  have := (smoothTransition.contDiff (n := 0)).continuous
  unfold legRibbonPoint sideWidth middleWindow
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

/-- **Thin meridian ribbons** lie outside the handlebody. -/
theorem eventually_meridianRibbons {G : Fin g → ℝ × ℝ → ℝ × ℝ}
    (hG : ∀ j m m', ∃ B : PetalBox (netHeight g) (petalCentre j) m m', B.chart = G j)
    {τ : Fin g → Finset ℝ} (hτ : ∀ j, ∀ t ∈ τ j, |t| < 3 / 4) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ v ∈ meridianRibbons G τ ε, v ∉ standardHandlebodyUnion [g] := by
  obtain ⟨M, -, hM⟩ := exists_meridianLink hG τ hτ
  -- an open set off the handlebody round the meridians
  let O : Set Space := {v | v 2 < 0 ∨ 1 < v 2 ∨ 3 * (g : ℝ) + 2 < v 1 ∨
    ∃ j : Fin g, (v 0 - petalCentre j) ^ 2 + v 1 ^ 2 < 1}
  have hO : IsOpen O := by
    have hc := fun i : Fin 3 => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
    refine (isOpen_lt (hc 2) continuous_const).union ((isOpen_lt continuous_const (hc 2)).union
      ((isOpen_lt continuous_const (hc 1)).union ?_))
    show IsOpen {v : Space | ∃ j : Fin g, (v 0 - petalCentre j) ^ 2 + v 1 ^ 2 < 1}
    rw [show {v : Space | ∃ j : Fin g, (v 0 - petalCentre j) ^ 2 + v 1 ^ 2 < 1} =
      ⋃ j : Fin g, {v | (v 0 - petalCentre j) ^ 2 + v 1 ^ 2 < 1} by ext; simp]
    exact isOpen_iUnion fun j =>
      isOpen_lt ((((hc 0).sub continuous_const).pow 2).add ((hc 1).pow 2)) continuous_const
  have hOH : ∀ v ∈ O, v ∉ standardHandlebodyUnion [g] := fun v hv hm => by
    rw [show v = (!₂[v 0, v 1, v 2] : Space) by ext i; fin_cases i <;> rfl,
      mem_handlebody_iff] at hm
    obtain ⟨h1, h2, h3, h4⟩ := hm
    rcases hv with h | h | h | ⟨j, h⟩
    · linarith
    · linarith
    · nlinarith [sq_nonneg (v 0), (Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    · linarith [h2 j]
  have hmem : ∀ i u, (M.band i u).proj ∈ O := fun i u => by
    choose B hB using fun j => hG j 0 0
    have hv : M.band i u ∈ meridianSet G τ := hM ▸ mem_iUnion.2 ⟨i, u, rfl⟩
    simp only [meridianSet, mem_iUnion] at hv
    obtain ⟨j, t, -, q, hq, e⟩ := hv
    rw [← e, ← hB j]
    obtain ⟨hr, -, -⟩ := Skein.Encircling.axisRadiusSq_of_mem_meridianAt hq
    simp only [Skein.Encircling.axisRadiusSq] at hr
    show slabMap (B j).chart q.1 ∈ O
    rw [show slabMap (B j).chart q.1 = (!₂[((B j).chart (q.1 0, q.1 1)).1,
      ((B j).chart (q.1 0, q.1 1)).2, 1 / 2 + 2 * q.1 2] : Space) from rfl]
    by_contra h
    simp only [O, mem_ofPred_eq, not_or, not_lt] at h
    obtain ⟨h2, h2', h1, h0⟩ := h
    simp at h2 h2' h1 h0
    have hq0 : 1 / 2 ≤ |q.1 0| ∧ |q.1 0| ≤ 1 := by
      constructor <;> nlinarith [sq_abs (q.1 0), abs_nonneg (q.1 0)]
    rcases (B j).clear_of_body (q.1 0, q.1 1) hq0.1 hq0.2 with h' | h'
    · exact absurd h' (not_lt.2 (h0 j))
    · simp only [netHeight] at h'
      linarith
  have hev : ∀ i, ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      ribbonPoint ε (M.band i x.1) x.2 ∈ O := fun i => by
    have h1 : Continuous fun u => (M.band i u).proj :=
      (M.isFramedLinkBand.contMDiff_proj i).continuous
    have h2 : Continuous fun u => (show Space from (M.band i u).2) :=
      ((contMDiff_snd_tangentBundle_modelSpace Space 𝓘(ℝ, Space)).comp
        (M.isFramedLinkBand.smooth i)).continuous
    have hc : Continuous fun z : ℝ × ℝ × ℝ => ribbonPoint z.1 (M.band i z.2.1) z.2.2 :=
      (h1.comp (continuous_fst.comp continuous_snd)).add
        ((continuous_fst.mul (continuous_snd.comp continuous_snd)).smul
          (h2.comp (continuous_fst.comp continuous_snd)))
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun x hx =>
      (hO.preimage hc).mem_nhds (x := (0, x)) ?_
    show ribbonPoint (0 : ℝ) (M.band i x.1) x.2 ∈ O
    rw [show ribbonPoint (0 : ℝ) (M.band i x.1) x.2 = (M.band i x.1).proj by
      show (M.band i x.1).proj + ((0 : ℝ) * x.2) • (show Space from (M.band i x.1).2) = _
      rw [zero_mul, zero_smul, add_zero]]
    exact hmem i x.1
  filter_upwards [eventually_all.2 hev] with ε hε
  rintro _ ⟨z, hz, t, ht, rfl⟩
  obtain ⟨i, u, rfl⟩ := mem_iUnion.1 (hM ▸ hz)
  refine hOH _ ?_
  have hp : M.band i u = M.band i (Int.fract u) := by
    simpa using ((M.isFramedLinkBand.periodic i).sub_int_mul_eq (x := u) ⌊u⌋).symm
  rw [hp]
  exact hε i (Int.fract u, t) ⟨⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩, ht⟩

/-- The bands and the meridians of a picture as point sets. -/
theorem image2_ribbonPoint_picture (D : PlanarMatching 0 (petalSize a + bundleSize c))
    (E : PlanarMatching 0 (petalSize b + bundleSize c)) (G : Fin g → ℝ × ℝ → ℝ × ℝ)
    (τ : Fin g → Finset ℝ) (ε : ℝ) :
    image2 (ribbonPoint ε)
        ((⋃ p, (fun u => framedPiece D E p (0, u)) '' Icc 0 1) ∪ meridianSet G τ) (Icc (-1) 1) =
      lowerPart D ε ∪ upperPart E G τ ε := by
  rw [image2_union_left, image2_iUnion_left,
    show (⋃ p, image2 (ribbonPoint ε) ((fun u => framedPiece D E p (0, u)) '' Icc 0 1)
      (Icc (-1) 1)) = ⋃ p, pieceRibbon D E p ε from iUnion_congr fun p => by
        rw [image2_image_left]; rfl,
    iUnion_pieceRibbon, lowerPart, upperPart, meridianRibbons]
  ext v
  simp only [mem_union]
  tauto

end Canon.BHMVPlanar

namespace Canon.BHMVPlanar

variable {g : ℕ} {S : BordismB.ExtendedSurface}

/-- **The standard tangles.**  For pictures over rows of at most `N` and finitely many families of
levels of meridians there are a width, a standard position and a scalar `η κ ^ k` such that the
lower parts are tangles of the inner piece, the upper parts tangles of the outer piece, and the
value of the one on the other is the scalar times the bracket of the picture with its meridians.
The lower tangles come with bands which are products at the cut. -/
theorem exists_standardTangles [ConnectedSpace S.surface.carrier] (P : WRT.BandedPoints S)
    (e₀ : S.surface.toOther.reverse.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Canon.HandlebodyProfile.Surface g)
    (he₀ : Canon.IsOrientationPreserving S.surface.toOther.reverse.orientation
      (Canon.StandardCollar.orientation g) e₀)
    {G : Fin g → ℝ × ℝ → ℝ × ℝ}
    (hG : ∀ j m m', ∃ B : PetalBox (netHeight g) (petalCentre j) m m', B.chart = G j)
    (N : ℕ) {J : Type*} [Finite J] [Nonempty J] (τ : J → Fin g → Finset ℝ)
    (hτ : ∀ i j, ∀ t ∈ τ i j, |t| < 3 / 4)
    {r : ℕ} (hr : 3 ≤ r) {A : ℂˣ} (hA : IsPrimitiveRoot (A : ℂ) (2 * r)) :
    ∃ (ε : ℝ) (e : S.surface.toOther.reverse.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
        Canon.HandlebodyProfile.Surface g)
      (he : Canon.IsOrientationPreserving S.surface.toOther.reverse.orientation
        (Canon.StandardCollar.orientation g) e)
      (w : ℝ) (p₀ : standardHandlebodyUnion [g]) (hp₀ : p₀ ∉ range (rimCollar e)) (k : ℤ),
      IsThin g P.colour ε ∧
      (∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
        e (P.interval i t) = rimPoint g (rimSlope g P.colour ε i t)) ∧
      (∀ d ≤ w + 1, (3 * (g : ℝ) + 2) ^ 2 - crossWindow g < rimRadius g d ^ 2) ∧
      ∀ a : Fin g → ℕ, (∀ j, a j ≤ N) →
      ∀ D : PlanarMatching 0 (petalSize a + bundleSize P.colour),
        (∀ v ∈ lowerPart D ε, v ∉ sectorSet g P.colour ε →
          v ∈ openCore (rimCollar e) (w + 1) ∨ v ∉ standardHandlebodyUnion [g]) ∧
        (∃ (nb nm : ℕ) (bs : Fin nb → ℝ × ℝ →
            (innerPiece (GilmerMasbaum.isBoundaryCollar_rimCollar e he) p₀ w).toBordismB.carrier)
          (rs : Fin nm → ℝ × ℝ →
            (innerPiece (GilmerMasbaum.isBoundaryCollar_rimCollar e he) p₀ w).toBordismB.carrier),
          IsLowerBands he p₀ w D ε bs rs) ∧
        ∃ hK : P.IsTangle
          (innerPiece (GilmerMasbaum.isBoundaryCollar_rimCollar e he) p₀ w).toBordismB.inCollar
          (innerMap (GilmerMasbaum.isBoundaryCollar_rimCollar e he) w ⁻¹'
            (lowerPart D ε ∩ collarCore (rimCollar e) w)),
        ∀ b : Fin g → ℕ, (∀ j, b j ≤ N) →
        ∀ (E : PlanarMatching 0 (petalSize b + bundleSize P.colour)) (i : J),
          ∃ hL : P.IsTangle
            (outerPiece (GilmerMasbaum.isBoundaryCollar_rimCollar e he) hp₀ w).toBordismB.outCollar
            (GilmerMasbaum.outerMap (GilmerMasbaum.isBoundaryCollar_rimCollar e he) hp₀ w ⁻¹'
              (upperPart E G (τ i) ε ∩ (openCore (rimCollar e) w)ᶜ)),
          ∀ L : FramedLink (𝓡 3) Space,
            L.support =
            (⋃ p, (fun t => framedPiece D E p (1, t)) '' Icc 0 1) ∪ meridianSet G (τ i) →
            WRT.PointFilling.testValue r A
              ⟨⟨BordismB.ExtendedSurface.empty, inferInstance⟩,
                innerPiece (GilmerMasbaum.isBoundaryCollar_rimCollar e he) p₀ w, ⟨_, hK⟩⟩
              ⟨⟨BordismB.ExtendedSurface.empty, inferInstance⟩,
                outerPiece (GilmerMasbaum.isBoundaryCollar_rimCollar e he) hp₀ w, ⟨_, hL⟩⟩ =
              WRT.eta r A * WRT.kappa r A ^ k *
                Skein.SpaceBracket.spaceBracket A
                  (SkeinModule.mk (standardOrientation 3) ℂ A L) := by
  classical
  set c := P.colour with hc
  choose M hMd hM using fun i => exists_meridianLink hG (τ i) (hτ i)
  obtain ⟨w0, w1⟩ := crossWindow_mem g
  obtain ⟨y0, y1⟩ := crossHeight_mem g
  -- one width
  let rows : (Fin g → Fin (N + 1)) → Fin g → ℕ := fun a j => a j
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsThin g c ε := by
    have h : ∀ i, ∀ᶠ ε in 𝓝 (0 : ℝ), 4 * ε < slotStep g c i := fun i =>
      (continuous_const.mul continuous_id).continuousAt.eventually_lt continuousAt_const
        (by simpa using slotStep_pos (g := g) c i)
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_all.2 h),
      self_mem_nhdsWithin] with ε hε h0 using ⟨h0, hε⟩
  have hlow : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ a' : Fin g → Fin (N + 1),
      ∀ D : PlanarMatching 0 (petalSize (rows a') + bundleSize c), ∀ v ∈ lowerRibbons D ε,
        v ∈ standardHandlebodyUnion [g] ∧
          v 0 ^ 2 + v 1 ^ 2 ≤ (3 * (g : ℝ) + 2) ^ 2 - crossWindow g / 2 :=
    eventually_nhdsWithin_of_eventually_nhds
      (eventually_all.2 fun a' => eventually_all.2 fun D => eventually_lowerRibbons D)
  have hup : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ b' : Fin g → Fin (N + 1),
      ∀ E : PlanarMatching 0 (petalSize (rows b') + bundleSize c), ∀ v ∈ upperRibbons E ε,
        v ∉ standardHandlebodyUnion [g] :=
    eventually_nhdsWithin_of_eventually_nhds
      (eventually_all.2 fun b' => eventually_all.2 fun E => eventually_upperRibbons E)
  have hmer : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, ∀ v ∈ meridianRibbons G (τ i) ε,
      v ∉ standardHandlebodyUnion [g] :=
    eventually_nhdsWithin_of_eventually_nhds
      (eventually_all.2 fun i => eventually_meridianRibbons hG (hτ i))
  choose ε₀ hε₀ hband using fun (a' b' : Fin g → Fin (N + 1))
      (D : PlanarMatching 0 (petalSize (rows a') + bundleSize c))
      (E : PlanarMatching 0 (petalSize (rows b') + bundleSize c)) (i : J) =>
    (isPieceFamily_framedPiece D E).exists_pos_forall_ribbon_union (M i)
      fun p s u hu => proj_framedPiece_notMem D E hG (hτ i) (hM i) p s (Ico_subset_Icc_self hu)
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ a' b' D E i, ε ≤ ε₀ a' b' D E i := by
    simp only [eventually_all]
    exact fun a' b' D E i =>
      eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (hε₀ a' b' D E i))
  have hcuts : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (a' : Fin g → Fin (N + 1))
      (D : PlanarMatching 0 (petalSize (rows a') + bundleSize c)), _ :=
    eventually_all.2 fun a' => eventually_all.2 fun D =>
      eventually_exists_isLowerBands (S := S) (P := P) D
  obtain ⟨ε, hε, hlow, hup, hmer, hsmall, hcuts, hlegs⟩ := (hpos.and <| hlow.and <| hup.and <|
    hmer.and <| hsmall.and <| hcuts.and <|
      eventually_nhdsWithin_of_eventually_nhds (eventually_legRibbons g c)).exists
  -- one position
  set Z : Set Space := ((⋃ a', ⋃ D : PlanarMatching 0 (petalSize (rows a') + bundleSize c),
      lowerRibbons D ε) ∪ legRibbons g c ε) ∩
    {v | v 0 ^ 2 + v 1 ^ 2 ≤ (3 * (g : ℝ) + 2) ^ 2 - crossWindow g / 2} with hZ
  have hZc : IsCompact Z := by
    refine ((isCompact_iUnion fun a' => isCompact_iUnion fun D => ?_).union
      (isCompact_legRibbons g c ε)).inter_right ?_
    · exact isCompact_iUnion fun i => isCompact_iUnion fun _ => isCompact_pieceRibbon D D _ ε
    · have hc := fun i : Fin 3 => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
      exact isClosed_le (((hc 0).pow 2).add ((hc 1).pow 2)) continuous_const
  have hZg : Z ⊆ (standardHandlebodyUnion [g] : Set Space) := by
    rintro v ⟨hv | hv, hrad⟩
    · obtain ⟨a', hv⟩ := mem_iUnion.1 hv
      obtain ⟨D, hv⟩ := mem_iUnion.1 hv
      exact (hlow a' D v hv).1
    · replace hrad : v 0 ^ 2 + v 1 ^ 2 ≤ (3 * (g : ℝ) + 2) ^ 2 - crossWindow g / 2 := hrad
      rcases hlegs v hv with h | h | h
      · exact mem_handlebody_of_mem_sectorSet hε h (by linarith)
      · exact h.1
      · linarith [h.2]
  obtain ⟨e, he, hint, w, hZw, hw⟩ :=
    GilmerMasbaum.exists_standardPosition P e₀ he₀ hε hZc hZg
  have hcol := GilmerMasbaum.isBoundaryCollar_rimCollar e he
  have : Nonempty S.surface.toOther.reverse.carrier :=
    (inferInstance : Nonempty S.surface.carrier)
  obtain ⟨p₀, hp₀⟩ := Canon.StandardPair.exists_notMem_range hcol
  obtain ⟨k, hk⟩ := GilmerMasbaum.exists_testValue_eq_spaceBracket hcol hp₀ w hr hA
  refine ⟨ε, e, he, w, p₀, hp₀, k, hε, hint, hw, fun a ha D => ?_⟩
  obtain ⟨a', rfl⟩ : ∃ a', rows a' = a :=
    ⟨fun j => ⟨a j, Nat.lt_succ_of_le (ha j)⟩, rfl⟩
  have hZmem : ∀ {a' : Fin g → Fin (N + 1)}
      {D : PlanarMatching 0 (petalSize (rows a') + bundleSize c)} {v : Space},
      v ∈ lowerRibbons D ε → v ∈ openCore (rimCollar e) (w + 1) := fun {a' D v} hv =>
    hZw ⟨.inl (mem_iUnion.2 ⟨a', mem_iUnion.2 ⟨D, hv⟩⟩), (hlow a' D v hv).2⟩
  have hlegA : ∀ v ∈ legRibbons g c ε, v ∉ sectorSet g c ε →
      v ∈ openCore (rimCollar e) (w + 1) ∨ v ∉ standardHandlebodyUnion [g] := by
    intro v hv hs
    rcases hlegs v hv with h | h | h
    exacts [absurd h hs, .inl (hZw ⟨.inr hv, h.2⟩), .inr h.1]
  have hcore : openCore (rimCollar e) (w + 1) ⊆ openCore (rimCollar e) w :=
    GilmerMasbaum.openCore_anti (by linarith)
  have hout : ∀ {v : Space}, v ∉ standardHandlebodyUnion [g] →
      v ∉ collarCore (rimCollar e) w := fun {v} h hv => h (GilmerMasbaum.collarCore_subset w hv)
  have hroom : ∀ v ∈ lowerPart D ε, v ∉ sectorSet g c ε →
      v ∈ openCore (rimCollar e) (w + 1) ∨ v ∉ standardHandlebodyUnion [g] := fun v hv hs =>
    hv.elim (fun h => .inl (hZmem h)) fun h => hlegA v h hs
  refine ⟨hroom, hcuts a' D e he p₀ w hε hint hw (fun v hv => hcore (hZmem hv))
    (fun v hv hs => (hlegA v hv hs).imp_left (hcore ·)), ?_⟩
  -- the cut picture
  have hkey : ∀ (b' : Fin g → Fin (N + 1))
      (E : PlanarMatching 0 (petalSize (rows b') + bundleSize c)) (i : J),
      ∃ (m : ℕ) (B : Fin m → ℝ × ℝ → Space) (hB : _root_.Skein.IsBandFamily (𝓡 3) B),
        _root_.Skein.bandSet B = lowerPart D ε ∪ upperPart E G (τ i) ε ∧
        (∀ L : FramedLink (𝓡 3) Space, L.support =
            (⋃ p, (fun t => framedPiece D E p (1, t)) '' Icc 0 1) ∪ meridianSet G (τ i) →
          (_root_.Skein.OtherBridge.bandLink hB.isBandGerm).IsIsotopic L) ∧
        _root_.Skein.Directed.IsRelLink (𝓡 3) (collarCore (rimCollar e) w)
          (fun j t => GilmerMasbaum.lineCollar (rimCollar e) (w, P.cable j t))
          ((sectorSet g c ε ∪ (lowerPart D ε \ sectorSet g c ε)) ∩ collarCore (rimCollar e) w) ∧
        _root_.Skein.Directed.IsRelLink (𝓡 3) (closure (collarCore (rimCollar e) w)ᶜ)
          (fun j t => GilmerMasbaum.lineCollar (rimCollar e) (w, P.cable j (-t)))
          ((sectorSet g c ε ∪ (upperPart E G (τ i) ε \ sectorSet g c ε)) ∩
            closure (collarCore (rimCollar e) w)ᶜ) := by
    intro b' E i
    obtain ⟨m, B, hB, hBs, hiso, hcut⟩ := hband a' b' D E i ε hε.1 (hsmall a' b' D E i)
    rw [hM i, image2_ribbonPoint_picture] at hBs
    refine ⟨m, B, hB, hBs, fun L hL => hiso L (by rwa [hM i]), ?_⟩
    have hsl : sectorSet g c ε ⊆ lowerPart D ε :=
      (sectorSet_subset_legRibbons g c ε).trans subset_union_right
    have hsu : sectorSet g c ε ⊆ upperPart E G (τ i) ε :=
      (sectorSet_subset_legRibbons g c ε).trans (subset_union_right.trans subset_union_left)
    rw [union_sdiff_self, union_eq_right.2 hsl, union_sdiff_self, union_eq_right.2 hsu]
    -- the crossings
    have hlegC : ∀ v ∈ legRibbons g c ε, v ∉ sectorSet g c ε →
        v ∈ openCore (rimCollar e) w ∨ v ∉ standardHandlebodyUnion [g] := fun v hv hs =>
      (hlegA v hv hs).imp_left (hcore ·)
    have hwb : (3 * (g : ℝ) + 2) ^ 2 - crossWindow g < rimRadius g w ^ 2 :=
      hw w (by linarith)
    have hcut' := hcut (collarCore (rimCollar e) w)
      (GilmerMasbaum.isCompact_collarCore hcol w).isClosed P.strandCount
      (fun j => legStart (rows a') (rows b') c (strandPlace c j))
      (fun j => crossTime (rows a') (rows b') c (strandPlace c j) w ε)
      (fun j => -legSign c (strandPlace c j))
      (fun j t => GilmerMasbaum.lineCollar (rimCollar e) (w, P.cable j t))
      ((injective_legStart _ _ _).comp (injective_strandPlace c))
      (fun j => by rw [legSign]; split_ifs <;> simp)
      (fun j => crossTime_mem hε hwb)
      (fun p u hu t ht => ribbonPoint_mem_frontier_iff D E he hlegC hε hwb
        (fun v hv => hcore (hZmem hv)) (hup b' E) p hu ht)
      (fun z hz t ht hf => by
        refine hmer i _ (mem_image2_of_mem (hM i ▸ hz) ht) ?_
        exact GilmerMasbaum.collarCore_subset w
          ((GilmerMasbaum.isCompact_collarCore hcol w).isClosed.frontier_subset hf))
      (fun j => legStart_side D E hlegC hlegs (strandPlace c j))
      (fun j t ht => (ribbonPoint_crossTime D E hint hε hwb j ht).symm)
    have hin : (lowerPart D ε ∪ upperPart E G (τ i) ε) ∩ collarCore (rimCollar e) w =
        lowerPart D ε ∩ collarCore (rimCollar e) w := by
      refine subset_antisymm ?_ (inter_subset_inter_left _ subset_union_left)
      rintro v ⟨hv | (hv | hv) | hv, hvc⟩
      exacts [⟨hv, hvc⟩, absurd hvc (hout (hup b' E v hv)), ⟨.inr hv, hvc⟩,
        absurd hvc (hout (hmer i v hv))]
    have hex : (lowerPart D ε ∪ upperPart E G (τ i) ε) ∩ closure (collarCore (rimCollar e) w)ᶜ =
        upperPart E G (τ i) ε ∩ closure (collarCore (rimCollar e) w)ᶜ := by
      refine subset_antisymm ?_ (inter_subset_inter_left _ subset_union_right)
      rintro v ⟨(hv | hv) | hv, hvc⟩
      · rw [closure_compl, GilmerMasbaum.interior_collarCore hcol] at hvc
        exact absurd (hcore (hZmem hv)) hvc
      exacts [⟨.inl (.inr hv), hvc⟩, ⟨hv, hvc⟩]
    rw [hBs, hin, hex] at hcut'
    exact hcut'
  obtain ⟨-, -, -, -, -, hK, -⟩ := hkey a' D (Classical.arbitrary J)
  have hT := GilmerMasbaum.isTangle_innerPiece_sectors (p₀ := p₀) he hint hε hw
    (fun v hv => hroom v hv.1 hv.2) hK
  have hsl : sectorSet g c ε ∪ (lowerPart D ε \ sectorSet g c ε) = lowerPart D ε :=
    union_sdiff_self.trans
      (union_eq_right.2 ((sectorSet_subset_legRibbons g c ε).trans subset_union_right))
  simp only [← hc, hsl] at hT
  refine ⟨hT, fun b hb E i => ?_⟩
  obtain ⟨b', rfl⟩ : ∃ b', rows b' = b :=
    ⟨fun j => ⟨b j, Nat.lt_succ_of_le (hb j)⟩, rfl⟩
  obtain ⟨m, B, hB, hBs, hiso, -, hL⟩ := hkey b' E i
  have hT' := GilmerMasbaum.isTangle_outerPiece_sectors he hint hε hw
    (A := upperPart E G (τ i) ε \ sectorSet g c ε) (fun v hv => ?_) hp₀ hL
  · have hsu : sectorSet g c ε ∪ (upperPart E G (τ i) ε \ sectorSet g c ε) =
        upperPart E G (τ i) ε := union_sdiff_self.trans (union_eq_right.2
      ((sectorSet_subset_legRibbons g c ε).trans (subset_union_right.trans subset_union_left)))
    simp only [← hc, hsu] at hT'
    refine ⟨hT', fun L hL' => ?_⟩
    rw [hk P _ _ inter_subset_right inter_subset_right hT hT' B hB ?_,
      SkeinModule.mk_eq_mk_of_isIsotopic (hiso L hL')]
    rw [hBs]
    ext v
    simp only [mem_union, mem_inter_iff, mem_compl_iff]
    constructor
    · rintro (hv | hv)
      · by_cases hvc : v ∈ openCore (rimCollar e) w
        · exact .inr ⟨hv, GilmerMasbaum.openCore_subset_collarCore w hvc⟩
        · rcases hv with hv | hv
          · exact absurd (hcore (hZmem hv)) hvc
          · exact .inl ⟨.inl (.inr hv), hvc⟩
      · by_cases hvc : v ∈ openCore (rimCollar e) w
        · rcases hv with (hv | hv) | hv
          · exact absurd (GilmerMasbaum.openCore_subset_collarCore w hvc) (hout (hup b' E v hv))
          · exact .inr ⟨.inr hv, GilmerMasbaum.openCore_subset_collarCore w hvc⟩
          · exact absurd (GilmerMasbaum.openCore_subset_collarCore w hvc) (hout (hmer i v hv))
        · exact .inl ⟨hv, hvc⟩
    · exact fun h => h.elim (fun h => .inr h.1) fun h => .inl h.1
  · rcases hv.1 with (h | h) | h
    exacts [.inr (hup b' E v h), hlegA v h hv.2, .inr (hmer i v h)]

end Canon.BHMVPlanar

end
