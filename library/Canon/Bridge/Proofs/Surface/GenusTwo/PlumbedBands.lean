/-
Plumbed bands on a surface, squeezed and seen in the surface without one point.
-/
import Canon.Bridge.Proofs.Surface.GenusTwo.PlumbingAction
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.BandTools
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.MappingClass

/-!
# A plumbing off a point

Bands on thin strips, each glued to the next by a quarter turn along a crossing square, are
squeezed into thinner bands.  These miss a point `centre` of the middle band, and a whole plane
about it is fixed by their twists, as is a path to it from the first corner.

## Main definitions

* `Surface.GenusTwo.IsPlumbed`: thin bands glued in a chain.
* `Surface.GenusTwo.IsPlumbed.plumbing`: their plumbing in the surface without `centre`.
* `Surface.GenusTwo.IsPlumbed.disc`, `IsPlumbed.lead`: the fixed plane, the fixed path to it.

## Main results

* `Surface.GenusTwo.IsPlumbed.isOpenEmbedding_disc`, `twist_disc`, `twist_lead`.
-/

open scoped Manifold ContDiff unitInterval
open Set Function Topology
open Canon (IsBandOn IsAnnularBand squeezeLine strip)
open Surface.DehnLickorish (arc)

noncomputable section

namespace Surface.GenusTwo

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- Bands on the strip of half width `ε`, each glued to the next by a quarter turn along the
square at the parameter `t i`, and otherwise apart; the first and the last are not compared. -/
structure IsPlumbed (b : ℕ → ℝ × ℝ → F) (t : ℕ → ℝ) (ε : ℝ) (n : ℕ) : Prop where
  /-- The maps are bands on the strip. -/
  isBandOn : ∀ i ≤ n, IsBandOn (EuclideanSpace ℝ (Fin 2)) (b i) ε
  /-- The squares are well inside one period. -/
  t_mem : ∀ i < n, 4 * ε < t i ∧ t i < 1 - 4 * ε
  /-- The next band in the square is the band turned. -/
  turn : ∀ i < n, ∀ h s, |h| < ε → |s| < ε → b (i + 1) (h, s) = b i (t i - s, h)
  /-- Neighbours meet in the square only. -/
  crossing : ∀ i < n, ∀ p ∈ strip ε, ∀ q ∈ strip ε, b i p = b (i + 1) q →
    ∃ m m' : ℤ, |q.1 - m'| < ε ∧ p = (t i - q.2 + m, q.1 - m')
  /-- Other bands are disjoint. -/
  disjoint : ∀ i ≤ n, ∀ j ≤ n, i + 1 < j → ¬(i = 0 ∧ j = n) →
    Disjoint (b i '' strip ε) (b j '' strip ε)

/-- A twist fixes what misses the middle strip of its band. -/
theorem twist_eq_self {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    {e : ℝ × ℝ → M} (he : IsAnnularBand (𝓡 2) e) {y : M}
    (h : ∀ u s, |s| < 1 / 2 → e (u, s) ≠ y) : Canon.Band.twist e 1 y = y := by
  by_cases hy : y ∈ range e
  · obtain ⟨⟨u, s⟩, rfl⟩ := hy
    have hs : 1 / 2 ≤ |s| := not_lt.1 fun hs => h u s hs rfl
    rw [Canon.Band.twist_apply he, Canon.Band.shear, Int.cast_one, one_mul]
    rcases le_abs.1 hs with hs | hs
    · rw [show Canon.Band.step s = 1 from Real.smoothTransition.one_of_one_le
        (sub_le_iff_le_add.1 (le_trans (by norm_num) hs)),
        he.periodic]
    · rw [show Canon.Band.step s = 0 from Real.smoothTransition.zero_of_nonpos (by linarith),
        add_zero]
  · exact Canon.Band.twist_of_notMem hy 1

/-- The squeeze at one is half the scale. -/
theorem squeezeLine_one (w : ℝ) : squeezeLine w 1 = w / 2 := by
  rw [squeezeLine, Real.arctan_one]
  field_simp
  ring

/-- Below one the squeeze is below half the scale. -/
theorem abs_squeezeLine_lt_half {w : ℝ} (hw : 0 < w) {s : ℝ} (hs : |s| < 1) :
    |squeezeLine w s| < w / 2 := by
  have hm := Canon.strictMono_squeezeLine hw
  obtain ⟨h₁, h₂⟩ := abs_lt.1 hs
  rw [abs_lt]
  exact ⟨by simpa [Canon.squeezeLine_neg, squeezeLine_one] using hm h₁,
    by simpa [squeezeLine_one] using hm h₂⟩

/-- The squeeze is an open embedding of the line. -/
theorem isOpenEmbedding_squeezeLine {w : ℝ} (hw : 0 < w) : IsOpenEmbedding (squeezeLine w) := by
  have hr : range (squeezeLine w) = Ioo (-w) w := by
    refine subset_antisymm (range_subset_iff.2 fun s => abs_lt.1 (Canon.abs_squeezeLine_lt hw s))
      fun r hr => ⟨_, Canon.squeezeLine_tan hw (abs_lt.2 hr)⟩
  exact ⟨(Canon.strictMono_squeezeLine hw).isEmbedding_of_ordConnected
    (hr ▸ ordConnected_Ioo), hr ▸ isOpen_Ioo⟩

namespace IsPlumbed

variable {b : ℕ → ℝ × ℝ → F} {t : ℕ → ℝ} {ε : ℝ} {n : ℕ} (H : IsPlumbed b t ε n)

/-- The band squeezed to the half width `ε / 4`. -/
def squeezed (_ : IsPlumbed b t ε n) (i : ℕ) : ℝ × ℝ → F :=
  fun q => b i (q.1, squeezeLine (ε / 4) q.2)

/-- The point of the middle band that the squeezed bands miss. -/
def centre (_ : IsPlumbed b t ε n) : F := b 2 (t 2 / 2, ε / 2)

/-- An embedded plane about the centre, above all squeezed twists. -/
def disc (_ : IsPlumbed b t ε n) (z : ℂ) : F :=
  b 2 (t 2 / 2 + squeezeLine (ε / 8) z.im, ε / 2 - squeezeLine (ε / 8) z.re)

include H

/-- The width is positive. -/
theorem eps_pos : 0 < ε := (H.isBandOn 0 (Nat.zero_le n)).pos

/-- The squeezed bands are bands. -/
theorem isAnnularBand {i : ℕ} (hi : i ≤ n) : IsAnnularBand (𝓡 2) (H.squeezed i) :=
  (((H.isBandOn i hi).mono (div_pos H.eps_pos zero_lt_four) (div_le_self H.eps_pos.le (by norm_num))
      :
    IsBandOn _ (b i) (ε / 4))).isBand_squeezeLine.1

/-- The squeezed heights are in the strip. -/
theorem abs_squeeze_lt (s : ℝ) : |squeezeLine (ε / 4) s| < ε := by
  linarith [Canon.abs_squeezeLine_lt (show 0 < ε / 4 by linarith [H.eps_pos]) s, H.eps_pos]

/-- Away from the squares a height of the middle band is on no lower height of any band. -/
theorem apply_ne (hn : 3 ≤ n) {j : ℕ} (hj : j ≤ n) {u s : ℝ} (hu : u ∈ Icc ε (t 2 - ε))
    (hs : s < ε) {v z : ℝ} (hz : |z| < s) : b j (v, z) ≠ b 2 (u, s) := by
  intro h
  have hz' : ((v, z) : ℝ × ℝ) ∈ strip ε := lt_trans hz hs
  have hs' : ((u, s) : ℝ × ℝ) ∈ strip ε := by
    change |s| < ε
    rwa [abs_of_pos ((abs_nonneg z).trans_lt hz)]
  obtain ⟨ht₁, ht₂⟩ := H.t_mem 2 (by omega)
  obtain ⟨hu₁, hu₂⟩ := hu
  rcases (show j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 0 ∨ 4 ≤ j by omega) with rfl | rfl | rfl | rfl | h4
  · obtain ⟨m, m', hm, -⟩ := H.crossing 1 (by omega) _ hz' _ hs' h
    obtain ⟨h₁, h₂⟩ := abs_lt.1 hm
    have : ((0 : ℤ) : ℝ) < m' ∧ (m' : ℝ) < ((1 : ℤ) : ℝ) := by
      simp only at h₁ h₂; push_cast; exact ⟨by linarith, by linarith [H.eps_pos]⟩
    have : (0 : ℤ) < m' ∧ m' < 1 := ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
    omega
  · obtain ⟨h₂, -⟩ := (H.isBandOn 2 (by omega)).injective_mod _ hz' _ hs' h
    simp only at h₂
    rw [h₂] at hz
    exact absurd hz (not_lt.2 (le_abs_self s))
  · obtain ⟨m, m', -, he⟩ := H.crossing 2 (by omega) _ hs' _ hz' h.symm
    have he₁ : u = t 2 - z + m := (Prod.ext_iff.1 he).1
    obtain ⟨h₁, h₂⟩ := abs_lt.1 (lt_trans hz hs)
    have : ((-1 : ℤ) : ℝ) < m ∧ (m : ℝ) < ((0 : ℤ) : ℝ) := by
      push_cast; exact ⟨by linarith, by linarith⟩
    have : (-1 : ℤ) < m ∧ m < 0 := ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
    omega
  · exact (H.disjoint 0 hj 2 (by omega) (by omega) (by omega)).le_bot
      ⟨⟨_, hz', h⟩, mem_image_of_mem _ hs'⟩
  · exact (H.disjoint 2 (by omega) j hj (by omega) (by omega)).le_bot
      ⟨mem_image_of_mem _ hs', ⟨_, hz', h⟩⟩

/-- Above height `ε / 8` the middle band is fixed between the squares. -/
theorem twist_middle (hn : 3 ≤ n) {j : ℕ} (hj : j ≤ n) {u s : ℝ} (hu : u ∈ Icc ε (t 2 - ε))
    (hs : s ∈ Ico (ε / 8) ε) : Canon.Band.twist (H.squeezed j) 1 (b 2 (u, s)) = b 2 (u, s) :=
  twist_eq_self (H.isAnnularBand hj) fun v z hz => H.apply_ne hn hj hu hs.2 (by
    have := abs_squeezeLine_lt_half (show 0 < ε / 4 from div_pos H.eps_pos zero_lt_four)
      (show |z| < 1 from hz.trans_le (by norm_num))
    linarith [hs.1])

/-- The squeezed bands miss the centre. -/
theorem squeezed_ne_centre (hn : 3 ≤ n) {j : ℕ} (hj : j ≤ n) (q : ℝ × ℝ) :
    H.squeezed j q ≠ H.centre := by
  have hε := H.eps_pos
  have := (H.t_mem 2 (by omega)).1
  exact H.apply_ne hn hj ⟨by linarith, by linarith⟩ (half_lt_self hε)
    (by linarith [Canon.abs_squeezeLine_lt (show 0 < ε / 4 from div_pos hε zero_lt_four) q.2])

/-- The twists fix the centre. -/
theorem twist_centre (hn : 3 ≤ n) {j : ℕ} (hj : j ≤ n) :
    Canon.Band.twist (H.squeezed j) 1 H.centre = H.centre :=
  Canon.Band.twist_of_notMem (fun ⟨q, hq⟩ => H.squeezed_ne_centre hn hj q hq) 1

variable [IsManifold (𝓡 2) ∞ F] [T2Space F]

/-- The twist of a squeezed band as a homeomorphism. -/
def twistHomeo {i : ℕ} (hi : i ≤ n) : F ≃ₜ F :=
  Canon.Band.twistHomeomorph (H.isAnnularBand hi) 1

/-- A squeezed band in the surface without the centre. -/
def bandY (hn : 3 ≤ n) (i : ℕ) : C(ℝ × ℝ, ({H.centre}ᶜ : Set F)) :=
  ⟨fun q => ⟨H.squeezed (min i n) q, H.squeezed_ne_centre hn (min_le_right i n) q⟩,
    (H.isAnnularBand (min_le_right i n)).contMDiff.continuous.subtype_mk _⟩

/-- A twist in the surface without the centre. -/
def twistY (hn : 3 ≤ n) (i : ℕ) : C(({H.centre}ᶜ : Set F), ({H.centre}ᶜ : Set F)) :=
  ⟨fun y => ⟨H.twistHomeo (min_le_right i n) y, fun hy => y.2 ((H.twistHomeo
      (min_le_right i n)).injective (hy.trans (H.twist_centre hn (min_le_right i n)).symm))⟩,
    ((H.twistHomeo (min_le_right i n)).continuous.comp continuous_subtype_val).subtype_mk _⟩

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- The value of a band without the centre. -/
theorem coe_bandY (hn : 3 ≤ n) {i : ℕ} (hi : i ≤ n) (q : ℝ × ℝ) :
    (H.bandY hn i q : F) = H.squeezed i q := by
  change H.squeezed (min i n) q = _
  rw [min_eq_left hi]

omit [IsManifold (𝓡 2) ∞ F] in
/-- The value of a twist without the centre. -/
theorem coe_twistY (hn : 3 ≤ n) {i : ℕ} (hi : i ≤ n) (y : ({H.centre}ᶜ : Set F)) :
    (H.twistY hn i y : F) = Canon.Band.twist (H.squeezed i) 1 (y : F) := by
  change Canon.Band.twist (H.squeezed (min i n)) 1 _ = _
  rw [min_eq_left hi]

/-- The plumbing of the squeezed bands in the surface without the centre. -/
def plumbing (hn : 3 ≤ n) : Plumbing ({H.centre}ᶜ : Set F) n where
  band := H.bandY hn
  twist := H.twistY hn
  t := t
  d := ε / 8
  κ := ⟨squeezeLine (ε / 4), (Canon.contDiff_squeezeLine _).continuous⟩
  periodic i hi u s := Subtype.ext ((H.isAnnularBand (min_le_right i n)).periodic u s)
  twist_band i hi u s := Subtype.ext (by
    rw [H.coe_twistY hn hi, H.coe_bandY hn hi, H.coe_bandY hn hi,
      Canon.Band.twist_apply (H.isAnnularBand hi)]
    simp [Canon.Band.shear])
  twist_fixed i hi y hy := Subtype.ext (by
    rw [H.coe_twistY hn hi]
    exact twist_eq_self (H.isAnnularBand hi) fun u s hs h =>
      hy u s hs (Subtype.ext ((H.coe_bandY hn hi _).trans h)))
  d_pos := by linarith [H.eps_pos]
  t_mem i hi := by
    have := H.t_mem i hi
    have := H.eps_pos
    constructor <;> linarith
  κ_one := by
    rw [ContinuousMap.coe_mk, squeezeLine_one]; ring
  κ_neg_one := by
    rw [ContinuousMap.coe_mk, Canon.squeezeLine_neg, squeezeLine_one]; ring
  line_left i hi s := Subtype.ext (by
    rw [H.coe_bandY hn hi.le, H.coe_bandY hn hi]
    simp only [squeezed, ContinuousMap.coe_mk, squeezeLine_one, show ε / 4 / 2 = ε / 8 by ring]
    exact (H.turn i hi _ _ (by rw [abs_of_pos] <;> linarith [H.eps_pos])
      (H.abs_squeeze_lt s)).symm)
  line_right i hi s := Subtype.ext (by
    rw [H.coe_bandY hn hi.le, H.coe_bandY hn hi]
    simp only [squeezed, ContinuousMap.coe_mk, squeezeLine_one, show ε / 4 / 2 = ε / 8 by ring]
    exact H.turn i hi _ _ (H.abs_squeeze_lt s) (by rw [abs_of_pos] <;> linarith [H.eps_pos]))
  miss_self i hi u v s hs h := by
    have h' := congrArg Subtype.val h
    rw [H.coe_bandY hn hi, H.coe_bandY hn hi] at h'
    obtain ⟨h₂, -⟩ := (H.isAnnularBand hi).injective_mod _ _ h'
    simp only at h₂
    norm_num [h₂] at hs
  miss_next i hi u v s hs h := by
    have h' := congrArg Subtype.val h
    rw [H.coe_bandY hn hi, H.coe_bandY hn hi.le] at h'
    obtain ⟨m, m', -, he⟩ := H.crossing i hi _ (H.abs_squeeze_lt 1) _ (H.abs_squeeze_lt s) h'.symm
    obtain ⟨h₁, -⟩ := Prod.ext_iff.1 he
    refine ⟨m, ?_⟩
    simp only at h₁
    rw [show u - t i - m = -squeezeLine (ε / 4) s by linarith, abs_neg]
    linarith [abs_squeezeLine_lt_half (show 0 < ε / 4 by linarith [H.eps_pos])
      (show |s| < 1 by linarith)]
  miss_prev i hi u v s hs h := by
    have h' := congrArg Subtype.val h
    rw [H.coe_bandY hn hi, H.coe_bandY hn hi.le] at h'
    obtain ⟨m, m', -, he⟩ := H.crossing i hi _ (H.abs_squeeze_lt s) _ (H.abs_squeeze_lt 1) h'
    obtain ⟨-, h₂⟩ := Prod.ext_iff.1 he
    refine ⟨m', ?_⟩
    simp only at h₂
    rw [← h₂]
    linarith [abs_squeezeLine_lt_half (show 0 < ε / 4 by linarith [H.eps_pos])
      (show |s| < 1 by linarith)]
  miss_far i hi j hj hij h₀ h₁ u v s _ h := by
    have h' := congrArg Subtype.val h
    rw [H.coe_bandY hn hi, H.coe_bandY hn hj] at h'
    have hi' : H.squeezed i (v, s) ∈ b i '' strip ε :=
      mem_image_of_mem _ (H.abs_squeeze_lt s)
    have hj' : H.squeezed j (u, 1) ∈ b j '' strip ε := mem_image_of_mem _ (H.abs_squeeze_lt 1)
    rcases hij with hij | hij
    · exact (H.disjoint i hi j hj hij h₀).le_bot ⟨hi', h' ▸ hj'⟩
    · exact (H.disjoint j hj i hi hij h₁).le_bot ⟨hj', h' ▸ hi'⟩

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- The plane is centred at the centre. -/
theorem disc_zero : H.disc 0 = H.centre := by
  simp [disc, centre, Canon.squeezeLine_zero]

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- The coordinates of the plane stay in the middle band between the squares. -/
theorem disc_mem (hn : 3 ≤ n) (z : ℂ) :
    t 2 / 2 + squeezeLine (ε / 8) z.im ∈ Icc ε (t 2 - ε) ∧
      ε / 2 - squeezeLine (ε / 8) z.re ∈ Ioo (ε / 4) ε := by
  have hε := H.eps_pos
  have := (H.t_mem 2 (by omega)).1
  obtain ⟨h₁, h₂⟩ := abs_lt.1 (Canon.abs_squeezeLine_lt (show 0 < ε / 8 from div_pos hε
      (by norm_num)) z.im)
  obtain ⟨h₃, h₄⟩ := abs_lt.1 (Canon.abs_squeezeLine_lt (show 0 < ε / 8 from div_pos hε
      (by norm_num)) z.re)
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- The plane is embedded. -/
theorem isOpenEmbedding_disc (hn : 3 ≤ n) : IsOpenEmbedding H.disc := by
  have hε := H.eps_pos
  let G : ℂ → ℝ × ℝ := fun z =>
    (t 2 / 2 + squeezeLine (ε / 8) z.im, ε / 2 - squeezeLine (ε / 8) z.re)
  have hG : IsOpenEmbedding G := by
    have hsq := isOpenEmbedding_squeezeLine (show 0 < ε / 8 by linarith)
    exact (((Homeomorph.addLeft (t 2 / 2)).isOpenEmbedding.comp hsq).prodMap
      (((Homeomorph.neg ℝ).trans (Homeomorph.addLeft (ε / 2))).isOpenEmbedding.comp hsq)).comp
      ((Complex.equivRealProdCLM.toHomeomorph.trans (Homeomorph.prodComm ℝ ℝ)).isOpenEmbedding)
  have hmem : ∀ z, G z ∈ strip ε := fun z => by
    obtain ⟨h₁, h₂⟩ := (H.disc_mem hn z).2
    exact abs_lt.2 ⟨by linarith [H.eps_pos], h₂⟩
  have hb := H.isBandOn 2 (by omega)
  have hinj : Injective H.disc := fun z w h => by
    obtain ⟨h₂, m, h₁⟩ := hb.injective_mod _ (hmem z) _ (hmem w) h
    obtain ⟨hz, hw⟩ := (H.disc_mem hn z).1, (H.disc_mem hn w).1
    have := H.t_mem 2 (by omega)
    have hm : m = 0 := Canon.int_eq_zero_of_abs_lt (abs_lt.2
      ⟨by simp only [G] at h₁; linarith [hz.1, hz.2, hw.1, hw.2],
        by simp only [G] at h₁; linarith [hz.1, hz.2, hw.1, hw.2]⟩)
    exact hG.injective (Prod.ext (by simpa [hm] using h₁.symm) h₂)
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ hinj fun V hV => ?_
  · exact continuous_iff_continuousAt.2 fun z =>
      (hb.contMDiffAt _ (hmem z)).continuousAt.comp (f := G) hG.continuous.continuousAt
  · rw [show H.disc '' V = b 2 '' (G '' V) by rw [image_image]; rfl]
    exact hb.isOpen_image (hG.isOpenMap V hV) (image_subset_iff.2 fun z _ => hmem z)

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- The twists fix the plane. -/
theorem twist_disc (hn : 3 ≤ n) {j : ℕ} (hj : j ≤ n) (z : ℂ) :
    Canon.Band.twist (H.squeezed j) 1 (H.disc z) = H.disc z := by
  obtain ⟨h₁, h₂, h₃⟩ := H.disc_mem hn z
  exact H.twist_middle hn hj h₁ ⟨by linarith [H.eps_pos], h₃⟩

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- The point of the middle band below the centre is not the centre. -/
theorem below_ne_centre (hn : 3 ≤ n) {s : ℝ} (hs : s ∈ Icc (ε / 8) (7 * ε / 16)) :
    b 2 (t 2 / 2, s) ≠ H.centre := fun h => by
  have hε := H.eps_pos
  obtain ⟨h₂, -⟩ := (H.isBandOn 2 (by omega)).injective_mod (t 2 / 2, s)
    (show |s| < ε from abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩) (t 2 / 2, ε / 2)
    (show |ε / 2| < ε from abs_lt.2
        ⟨neg_lt_iff_pos_add.2 (add_pos (div_pos hε zero_lt_two) hε), half_lt_self hε⟩) h
  have : ε / 2 = s := h₂.symm
  linarith [hs.2]

/-- The point of the plane at one, off the centre. -/
def rim (hn : 3 ≤ n) : ({H.centre}ᶜ : Set F) :=
  ⟨b 2 (t 2 / 2, 7 * ε / 16),
    H.below_ne_centre hn ⟨by linarith [H.eps_pos], le_rfl⟩⟩

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- The rim is the plane at one. -/
theorem coe_rim (hn : 3 ≤ n) : (H.rim hn : F) = H.disc 1 := by
  simp only [rim, disc, Complex.one_im, Complex.one_re, Canon.squeezeLine_zero, squeezeLine_one,
    add_zero, show ε / 2 - ε / 8 / 2 = 7 * ε / 16 by ring]

/-- The vertical path below the centre. -/
def drop (hn : 3 ≤ n) : Path ((H.plumbing hn).line 2 (t 2 / 2)) (H.rim hn) where
  toFun τ := ⟨b 2 (t 2 / 2, ε / 8 + 5 * ε / 16 * τ),
    H.below_ne_centre hn ⟨by nlinarith [τ.2.1, H.eps_pos], by nlinarith [τ.2.2, H.eps_pos]⟩⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun τ => ?_) _
    refine ((H.isBandOn 2 (by omega)).contMDiffAt _ ?_).continuousAt.comp
      (f := fun τ : I => (t 2 / 2, ε / 8 + 5 * ε / 16 * (τ : ℝ))) (by fun_prop)
    have h₁ := mul_nonneg (H.eps_pos.le) τ.2.1
    have h₂ := mul_le_mul_of_nonneg_left τ.2.2 H.eps_pos.le
    exact (show |ε / 8 + 5 * ε / 16 * (τ : ℝ)| < ε from
      abs_lt.2 ⟨by linarith [H.eps_pos], by linarith [H.eps_pos]⟩)
  source' := Subtype.ext (by
    change _ = (H.bandY hn 2 (t 2 / 2, 1) : F)
    rw [H.coe_bandY hn (by omega)]
    simp [squeezed, squeezeLine_one, show ε / 4 / 2 = ε / 8 by ring])
  target' := Subtype.ext (congrArg (fun s => b 2 (t 2 / 2, s)) (by simp; ring))

/-- The path from the first corner along the lines and down to the plane. -/
def lead (hn : 3 ≤ n) : Path ((H.plumbing hn).corner 0) (H.rim hn) :=
  ((((H.plumbing hn).way 1 (by omega))).trans
    (arc ((H.plumbing hn).line 2) (H.plumbing hn).d (t 2 / 2)
      ((H.plumbing hn).corner_eq (i := 1) (by omega)) rfl)).trans (H.drop hn)

omit [IsManifold (𝓡 2) ∞ F] in
/-- The twists fix the vertical path. -/
theorem twist_drop (hn : 3 ≤ n) {j : ℕ} (hj : j ≤ n) (τ : I) :
    (H.plumbing hn).twist j (H.drop hn τ) = H.drop hn τ := by
  have hε := H.eps_pos
  have ht := (H.t_mem 2 (by omega)).1
  have h₁ := mul_nonneg hε.le τ.2.1
  have h₂ := mul_le_mul_of_nonneg_left τ.2.2 hε.le
  exact Subtype.ext ((H.coe_twistY hn hj _).trans (H.twist_middle hn hj
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩))

omit [IsManifold (𝓡 2) ∞ F] in
/-- The twists fix the path to the plane. -/
theorem twist_lead (hn : 3 ≤ n) {j : ℕ} (hj : j ≤ n) (τ : I) :
    (H.plumbing hn).twist j (H.lead hn τ) = H.lead hn τ := by
  rw [lead, Path.trans_apply]
  split_ifs
  · rw [Path.trans_apply]
    split_ifs
    · exact Plumbing.twist_way hj (by omega) 1 _ _
    · refine Plumbing.twist_between hj (k := 1) (by omega) ?_
      have hε := H.eps_pos
      have ht := (H.t_mem 2 (by omega)).1
      exact Icc_subset_Icc le_rfl (show t 2 / 2 ≤ t 2 - ε / 8 by linarith)
        (Plumbing.segment_mem_Icc (show ε / 8 ≤ t 2 / 2 by linarith) _)
  · exact H.twist_drop hn hj _

end IsPlumbed

end Surface.GenusTwo
