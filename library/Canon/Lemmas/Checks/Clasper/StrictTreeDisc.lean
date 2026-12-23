/-
The underlying surface of a strict tree clasper is a disc.
-/
import Canon.Lemmas.Clasper.AtlasUnique.Rotate
import Canon.Lemmas.Clasper.DiskLeafNormal.Planar
import Canon.Lemmas.Clasper.DiskLeafRetract
import Canon.Lemmas.Clasper.LeafPartner
import Canon.Lemmas.Clasper.TreeCount
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# Strict tree claspers are discs

A graph clasper is a tree clasper (`Clasper.GraphClasper.IsTree`) when its surface is connected and
its nodes and edges form a simply connected set.  The page observes that the surface of a strict
tree clasper, one without leaves, is a disc.  This file proves it, in every Hausdorff manifold.

The surface is built up from one constituent by adding, again and again, a band and the constituent
at its far end.  Since a tree has one edge less than it has constituents, no other band joins the
new constituent to the old ones, so the new pieces meet the old ones in one chord.  The old
constituent at the band, the band and the new constituent together are the image of a long
rectangle, and shortening this rectangle pushes the new pieces back into the old constituent without
moving the rest of the surface.

## Main statement

* `Checks.StrictTreeDisc.nonempty_homeomorph_disc`: the underlying surface of a strict tree clasper
  is homeomorphic to the closed unit disc.
-/

open Set Topology Clasper
open scoped Manifold ContDiff

noncomputable section

namespace Checks.StrictTreeDisc

/-! ### Attaching a rectangle along a side -/

/-- A compact set is homeomorphic to its image under a continuous injective map. -/
theorem nonempty_homeomorph_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {K : Set X} (hK : IsCompact K) {g : X → Y} (hg : ContinuousOn g K)
    (hi : InjOn g K) : Nonempty (K ≃ₜ (g '' K : Set Y)) := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have he : IsClosedEmbedding (K.domRestrict g) :=
    (continuousOn_iff_continuous_domRestrict.1 hg).isClosedEmbedding (injOn_iff_injective.1 hi)
  exact ⟨he.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (range_domRestrict g K))⟩

/-- The rectangle of the numbers with real part between `-2` and `a` and imaginary part at most
`21/10` in absolute value. -/
def strip (a : ℝ) : Set ℂ := Icc (-2) a ×ℂ Icc (-(21 / 10)) (21 / 10)

/-- The inequalities of a rectangle. -/
theorem mem_strip {a : ℝ} {ζ : ℂ} : ζ ∈ strip a ↔ (-2 ≤ ζ.re ∧ ζ.re ≤ a) ∧ |ζ.im| ≤ 21 / 10 := by
  rw [abs_le]
  rfl

/-- The rectangles are compact. -/
theorem isCompact_strip (a : ℝ) : IsCompact (strip a) := isCompact_Icc.reProdIm isCompact_Icc

/-- The map of the plane that is the identity on `Re ζ ≤ 1` and shortens the part `1 ≤ Re ζ` of
horizontal lines so that `36/5` goes to `2`. -/
def shorten (ζ : ℂ) : ℂ := ⟨min ζ.re (1 + (ζ.re - 1) * (5 / 31)), ζ.im⟩

/-- Shortening is continuous. -/
theorem continuous_shorten : Continuous shorten := by
  have h : shorten = fun ζ : ℂ => ((min ζ.re (1 + (ζ.re - 1) * (5 / 31)) : ℝ) : ℂ) +
      (ζ.im : ℂ) * Complex.I := funext fun ζ => Complex.ext (by simp [shorten]) (by simp [shorten])
  rw [h]
  fun_prop

/-- Shortening fixes the points with `Re ζ ≤ 1`. -/
theorem shorten_of_re_le {ζ : ℂ} (h : ζ.re ≤ 1) : shorten ζ = ζ :=
  Complex.ext (min_eq_left (by linarith)) rfl

/-- Shortening is linear on the points with `1 ≤ Re ζ`. -/
theorem shorten_of_le_re {ζ : ℂ} (h : 1 ≤ ζ.re) : (shorten ζ).re = 1 + (ζ.re - 1) * (5 / 31) :=
  min_eq_right (by linarith)

/-- Shortening is injective. -/
theorem shorten_injective : Function.Injective shorten := by
  intro ζ ζ' h
  have h1 := congrArg Complex.re h
  have h2 : (shorten ζ).im = (shorten ζ').im := congrArg Complex.im h
  refine Complex.ext ?_ h2
  rcases le_total ζ.re 1 with a | a <;> rcases le_total ζ'.re 1 with b | b
  · rwa [shorten_of_re_le a, shorten_of_re_le b] at h1
  · rw [shorten_of_re_le a, shorten_of_le_re b] at h1
    linarith
  · rw [shorten_of_le_re a, shorten_of_re_le b] at h1
    linarith
  · rw [shorten_of_le_re a, shorten_of_le_re b] at h1
    linarith

/-- Shortening carries the long rectangle to the short one. -/
theorem shorten_image : shorten '' strip (36 / 5) = strip 2 := by
  ext ζ
  constructor
  · rintro ⟨ζ, hζ, rfl⟩
    obtain ⟨⟨h1, h2⟩, h3⟩ := mem_strip.1 hζ
    refine mem_strip.2 ⟨?_, h3⟩
    rcases le_total ζ.re 1 with a | a
    · rw [shorten_of_re_le a]
      exact ⟨h1, by linarith⟩
    · rw [shorten_of_le_re a]
      exact ⟨by linarith, by linarith⟩
  · intro hζ
    obtain ⟨⟨h1, h2⟩, h3⟩ := mem_strip.1 hζ
    rcases le_total ζ.re 1 with a | a
    · exact ⟨ζ, mem_strip.2 ⟨⟨h1, by linarith⟩, h3⟩, shorten_of_re_le a⟩
    · have e : (⟨1 + (ζ.re - 1) * (31 / 5), ζ.im⟩ : ℂ).re = 1 + (ζ.re - 1) * (31 / 5) := rfl
      refine ⟨⟨1 + (ζ.re - 1) * (31 / 5), ζ.im⟩, mem_strip.2 ⟨⟨?_, ?_⟩, h3⟩, Complex.ext ?_ rfl⟩
      · rw [e]; linarith
      · rw [e]; linarith
      · rw [shorten_of_le_re (by rw [e]; linarith), e]
        ring

/-- A long rectangle in a space, of which a compact set `R` meets only the part `Re ζ ≤ 1`, can
be shortened without moving `R`. -/
theorem nonempty_homeomorph_shorten {M : Type*} [TopologicalSpace M] [T2Space M] {θ : ℂ → M}
    (hθ : ContinuousOn θ (strip (36 / 5))) (hi : InjOn θ (strip (36 / 5))) {R : Set M}
    (hR : IsCompact R) (h : ∀ ζ ∈ strip (36 / 5), θ ζ ∈ R → ζ.re ≤ 1) :
    Nonempty (↥(R ∪ θ '' strip (36 / 5)) ≃ₜ ↥(R ∪ θ '' strip 2)) := by
  classical
  set P := strip (36 / 5) with hP
  have hPc : IsCompact P := isCompact_strip _
  have hmaps : ∀ ζ ∈ P, shorten ζ ∈ P := fun ζ hζ => by
    have h2 := mem_strip.1 (shorten_image ▸ mem_image_of_mem shorten hζ)
    exact mem_strip.2 ⟨⟨h2.1.1, h2.1.2.trans (by norm_num)⟩, h2.2⟩
  -- the inverse of the rectangle
  let inv : M → ℂ := fun z => if hz : z ∈ θ '' P then hz.choose else 0
  have hinv : ∀ ζ ∈ P, inv (θ ζ) = ζ := fun ζ hζ => by
    have hz : θ ζ ∈ θ '' P := mem_image_of_mem θ hζ
    have : inv (θ ζ) = hz.choose := dif_pos hz
    rw [this]
    exact hi hz.choose_spec.1 hζ hz.choose_spec.2
  let Φ : M → M := fun z => if z ∈ R then z else θ (shorten (inv z))
  have hΦR : ∀ z ∈ R, Φ z = z := fun z hz => if_pos hz
  have hΦP : ∀ ζ ∈ P, Φ (θ ζ) = θ (shorten ζ) := fun ζ hζ => by
    by_cases hz : θ ζ ∈ R
    · rw [hΦR _ hz, shorten_of_re_le (h ζ hζ hz)]
    · rw [show Φ (θ ζ) = θ (shorten (inv (θ ζ))) from if_neg hz, hinv ζ hζ]
  have hcR : ContinuousOn Φ R := continuousOn_id.congr hΦR
  have hcP : ContinuousOn Φ (θ '' P) := by
    have : CompactSpace P := isCompact_iff_compactSpace.1 hPc
    have hq : IsQuotientMap (P.imageFactorization θ) := by
      refine IsClosedMap.isQuotientMap ?_ ?_ ?_
      · exact Continuous.isClosedMap
          (Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.1 hθ) _)
      · exact Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.1 hθ) _
      · exact imageFactorization_surjective
    rw [continuousOn_iff_continuous_domRestrict, hq.continuous_iff]
    have hc : ContinuousOn (fun ζ => θ (shorten ζ)) P :=
      hθ.comp continuous_shorten.continuousOn hmaps
    refine (continuousOn_iff_continuous_domRestrict.1 hc).congr fun ζ => ?_
    exact (hΦP ζ.1 ζ.2).symm
  have hcomp : IsCompact (R ∪ θ '' P) := hR.union (hPc.image_of_continuousOn hθ)
  have hcont : ContinuousOn Φ (R ∪ θ '' P) :=
    hcR.union_of_isClosed hcP hR.isClosed (hPc.image_of_continuousOn hθ).isClosed
  have hcross : ∀ z ∈ R, ∀ ζ ∈ P, Φ z = Φ (θ ζ) → z = θ ζ := fun z hz ζ hζ he => by
    rw [hΦR z hz, hΦP ζ hζ] at he
    have h1 : (shorten ζ).re ≤ 1 := h _ (hmaps ζ hζ) (he ▸ hz)
    have h2 : shorten ζ = ζ := shorten_injective (shorten_of_re_le h1)
    rw [he, h2]
  have hinj : InjOn Φ (R ∪ θ '' P) := by
    rintro z (hz | ⟨ζ, hζ, rfl⟩) z' (hz' | ⟨ζ', hζ', rfl⟩) he
    · rwa [hΦR z hz, hΦR z' hz'] at he
    · exact hcross z hz ζ' hζ' he
    · exact (hcross z' hz' ζ hζ he.symm).symm
    · rw [hΦP ζ hζ, hΦP ζ' hζ'] at he
      rw [shorten_injective (hi (hmaps ζ hζ) (hmaps ζ' hζ') he)]
  obtain ⟨e⟩ := nonempty_homeomorph_image hcomp hcont hinj
  refine ⟨e.trans (Homeomorph.setCongr ?_)⟩
  rw [image_union, image_image, image_congr hΦR, image_congr hΦP, image_id',
    ← shorten_image, image_image]

/-! ### The standard disc as a rectangle -/

/-- The standard disc is a neighbourhood of its centre. -/
theorem planarDisc_mem_nhds : planarDisc ∈ 𝓝 (0 : ℂ) :=
  mem_interior_iff_mem_nhds.1
    (closedBall_subset_interior_planarDisc one_lt_two (Metric.mem_closedBall_self zero_le_one))

/-- The short rectangle is a neighbourhood of zero. -/
theorem strip_mem_nhds : strip 2 ∈ 𝓝 (0 : ℂ) := by
  refine Filter.mem_of_superset (Metric.closedBall_mem_nhds (0 : ℂ) two_pos) fun ζ hζ => ?_
  have h : ‖ζ‖ ≤ 2 := by simpa using hζ
  have hre := abs_le.1 ((Complex.abs_re_le_norm ζ).trans h)
  exact mem_strip.2 ⟨hre, ((Complex.abs_im_le_norm ζ).trans h).trans (by norm_num)⟩

/-- The rectangles are convex. -/
theorem convex_strip (a : ℝ) : Convex ℝ (strip a) :=
  ((convex_Icc _ _).linear_preimage Complex.reLm).inter
    ((convex_Icc _ _).linear_preimage Complex.imLm)

/-- Near the chord at slot `0` the disc and the rectangle are the same. -/
theorem mem_planarDisc_iff_of_cone {ζ : ℂ} (h : |ζ.im| ≤ 21 / 20 * ζ.re) :
    ζ ∈ planarDisc ↔ ζ.re ≤ 2 := by
  have h0 : 0 ≤ ζ.re := by linarith [abs_nonneg ζ.im]
  constructor
  · exact fun hζ => re_le_two_of_slotRot_mem_stdDisc (k := 0) (q := ((0 : ℝ), ζ))
      (by rw [slotRot_zero]; exact ⟨rfl, hζ⟩)
  · intro hre
    rcases h0.eq_or_lt with e | hpos
    · have hz : ζ = 0 := Complex.ext e.symm (abs_nonpos_iff.1 (by rwa [← e, mul_zero] at h))
      exact hz ▸ mem_of_mem_nhds planarDisc_mem_nhds
    · have hc : (⟨2, 2 / ζ.re * ζ.im⟩ : ℂ) ∈ planarDisc := by
        refine (stdChord_subset_stdDisc (a := ((0 : ℝ), _)) ⟨rfl, rfl, ?_⟩).2
        show |2 / ζ.re * ζ.im| ≤ 21 / 10
        rw [abs_mul, abs_of_pos (by positivity), div_mul_eq_mul_div, div_le_iff₀ hpos]
        linarith
      have := convex_planarDisc (mem_of_mem_nhds planarDisc_mem_nhds) hc (a := 1 - ζ.re / 2)
        (b := ζ.re / 2) (by linarith) (by linarith) (by ring)
      convert this using 1
      refine Complex.ext ?_ ?_
      · simp
      · simp
        field_simp

/-- A homeomorphism of the plane carries the standard disc to a rectangle.  It fixes the chord at
slot `0`, and moves the points of the disc with `21/10 * Re ζ ≤ |Im ζ|` into `Re ζ ≤ 1`. -/
theorem exists_homeomorph_strip : ∃ F : ℂ ≃ₜ ℂ, F '' planarDisc = strip 2 ∧
    (∀ ζ : ℂ, |ζ.im| ≤ 21 / 20 * ζ.re → F ζ = ζ) ∧
      ∀ ζ ∈ planarDisc, 21 / 10 * ζ.re ≤ |ζ.im| → (F ζ).re ≤ 1 := by
  have hb := NormedSpace.isVonNBounded_of_isBounded ℝ isCompact_planarDisc.isBounded
  have hb' := NormedSpace.isVonNBounded_of_isBounded ℝ (isCompact_strip 2).isBounded
  have him := image_gaugeRescaleHomeomorph_closure convex_planarDisc planarDisc_mem_nhds hb
    (convex_strip 2) strip_mem_nhds hb'
  rw [isCompact_planarDisc.isClosed.closure_eq, (isCompact_strip 2).isClosed.closure_eq] at him
  refine ⟨_, him, fun ζ hζ => ?_, fun ζ hζ hle => ?_⟩
  · have hg : gauge planarDisc ζ = gauge (strip 2) ζ := by
      rw [gauge_def', gauge_def']
      congr 1
      refine Set.ext fun r => and_congr_right fun hr => ?_
      have hr' : 0 < r⁻¹ := inv_pos.2 hr
      have hc : |(r⁻¹ • ζ).im| ≤ 21 / 20 * (r⁻¹ • ζ).re := by
        rw [Complex.smul_re, Complex.smul_im, smul_eq_mul, smul_eq_mul, abs_mul, abs_of_pos hr']
        nlinarith
      rw [mem_planarDisc_iff_of_cone hc, mem_strip]
      have h0 := abs_nonneg (r⁻¹ • ζ).im
      exact ⟨fun h => ⟨⟨by linarith, h⟩, by linarith⟩, fun h => h.1.2⟩
    calc gaugeRescale planarDisc (strip 2) ζ = gaugeRescale (strip 2) (strip 2) ζ := by
          rw [gaugeRescale_def, gaugeRescale_def, hg]
      _ = ζ := gaugeRescale_self_apply (absorbent_nhds_zero strip_mem_nhds) hb' ζ
  · have hm := mem_strip.1 (him ▸ mem_image_of_mem _ hζ)
    have he : gaugeRescaleHomeomorph planarDisc (strip 2) convex_planarDisc planarDisc_mem_nhds hb
        (convex_strip 2) strip_mem_nhds hb' ζ = (gauge planarDisc ζ / gauge (strip 2) ζ) • ζ := rfl
    have hc : 0 ≤ gauge planarDisc ζ / gauge (strip 2) ζ :=
      div_nonneg (gauge_nonneg _) (gauge_nonneg _)
    rw [he] at hm ⊢
    rw [Complex.smul_re, smul_eq_mul]
    have h2 := hm.2
    rw [Complex.smul_im, smul_eq_mul, abs_mul, abs_of_nonneg hc] at h2
    nlinarith [mul_le_mul_of_nonneg_left hle hc]

/-! ### Two discs and a band as a rectangle -/

/-- The standard band, seen in the plane. -/
def band : Set ℂ := {ζ | ((0 : ℝ), ζ) ∈ stdBand}

/-- The standard band is closed. -/
theorem isClosed_band : IsClosed band :=
  isCompact_stdBand.isClosed.preimage (continuous_const.prodMk continuous_id)

/-- The symmetry of the band that exchanges its ends, in the plane. -/
def turnBand (b : Bool) (ζ : ℂ) : ℂ := (stdFlip b (0, ζ)).2

/-- The symmetry of the band keeps the height zero. -/
theorem stdFlip_zero (b : Bool) (ζ : ℂ) : stdFlip b (0, ζ) = (0, turnBand b ζ) :=
  Prod.ext (by cases b <;> simp [stdFlip]) rfl

/-- The symmetry of the band keeps the band. -/
theorem turnBand_mem_band (b : Bool) {ζ : ℂ} (h : ζ ∈ band) : turnBand b ζ ∈ band := by
  have h1 := stdFlip_mem_stdBand b h
  rwa [stdFlip_zero] at h1

/-- The symmetry of the band is an involution. -/
theorem turnBand_turnBand (b : Bool) (ζ : ℂ) : turnBand b (turnBand b ζ) = ζ := by
  cases b <;> simp [turnBand, stdFlip, map_ofNat]

/-- The symmetry of the band is continuous. -/
theorem continuous_turnBand (b : Bool) : Continuous (turnBand b) := by
  cases b
  · exact continuous_const.sub continuous_id
  · exact continuous_const.sub Complex.continuous_conj

/-- The symmetry of the band reverses the direction along the band. -/
theorem turnBand_re (b : Bool) (ζ : ℂ) : (turnBand b ζ).re = 26 / 5 - ζ.re := re_snd_stdFlip b _

/-- The symmetry of the band keeps the distance from the axis of the band. -/
theorem abs_turnBand_im (b : Bool) (ζ : ℂ) : |(turnBand b ζ).im| = |ζ.im| := by
  cases b <;> simp [turnBand, stdFlip]

/-- The rectangle of the disc at the other end of the band. -/
theorem turnBand_mem_strip {b : Bool} {ζ : ℂ} :
    turnBand b ζ ∈ strip 2 ↔ (16 / 5 ≤ ζ.re ∧ ζ.re ≤ 36 / 5) ∧ |ζ.im| ≤ 21 / 10 := by
  rw [mem_strip, turnBand_re, abs_turnBand_im]
  exact and_congr_left' ⟨fun h => ⟨by linarith, by linarith⟩, fun h => ⟨by linarith, by linarith⟩⟩

/-- The long rectangle consists of the image of a disc, a band and the image of a disc. -/
theorem strip_eq_union (b : Bool) : strip (36 / 5) = strip 2 ∪ band ∪ turnBand b ⁻¹' strip 2 := by
  ext ζ
  rw [mem_union, mem_union, mem_preimage, turnBand_mem_strip, mem_strip, mem_strip]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    rcases le_total ζ.re 2 with a | a
    · exact Or.inl (Or.inl ⟨⟨h1, a⟩, h3⟩)
    · rcases le_total ζ.re (16 / 5) with a' | a'
      · exact Or.inl (Or.inr ⟨rfl, a, a', h3⟩)
      · exact Or.inr ⟨⟨a', h2⟩, h3⟩
  · rintro ((⟨⟨h1, h2⟩, h3⟩ | ⟨-, h1, h2, h3⟩) | ⟨⟨h1, h2⟩, h3⟩)
    · exact ⟨⟨h1, by linarith⟩, h3⟩
    · exact ⟨⟨by linarith [show 2 ≤ ζ.re from h1], by linarith [show ζ.re ≤ 16 / 5 from h2]⟩, h3⟩
    · exact ⟨⟨by linarith, h2⟩, h3⟩

section Face

variable {M : Type*} {nl nd nn : ℕ}

/-- The plane of the chart of a constituent, turned so that the slot of a place is slot `0`. -/
def face (χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M) (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3)
    (ζ : ℂ) : M :=
  χ (endConstituent x) (slotRot (endSlot x) (0, ζ))

/-- Without leaves every constituent is a disc. -/
theorem stdPiece_eq (hl : nl = 0) (c : Fin nl ⊕ Fin nd ⊕ Fin nn) : stdPiece c = stdDisc := by
  rcases c with l | d | v
  · subst hl
    exact l.elim0
  · rfl
  · rfl

/-- A constituent, as the image of the disc in the plane. -/
theorem face_image (χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M)
    (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) :
    face χ x '' planarDisc = χ (endConstituent x) '' stdDisc := by
  have h : stdDisc = (fun ζ : ℂ => ((0 : ℝ), ζ)) '' planarDisc := by
    ext p
    exact ⟨fun hp => ⟨p.2, hp.2, Prod.ext hp.1.symm rfl⟩, by rintro ⟨ζ, hζ, rfl⟩; exact ⟨rfl, hζ⟩⟩
  conv_rhs => rw [← slotRot_image_eq (fun m p => slotRot_mem_stdDisc m) (endSlot x), h]
  rw [image_image, image_image]
  rfl

end Face

section Atlas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}
  {nl nd nn ne : ℕ} {leaf : Fin nl → Set M}
  {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M} {edge : Fin ne → Set M}
  {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
  {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

/-- A point of a constituent on the band of another edge lies away from the slot of a place. -/
theorem re_le_of_mem_edge (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    {x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3} (hl : nl = 0) {ζ : ℂ} (hζ : ζ ∈ planarDisc) {e : Fin ne}
    (he : e ≠ (ends x).1) (hm : face χ x ζ ∈ edge e) : 21 / 10 * ζ.re ≤ |ζ.im| := by
  have hD : slotRot (endSlot x) ((0 : ℝ), ζ) ∈ stdDisc := slotRot_mem_stdDisc _ ⟨rfl, hζ⟩
  obtain ⟨w, hw, hc, q, hq, hs⟩ : ∃ w, (ends w).1 = e ∧ endConstituent w = endConstituent x ∧
      ∃ q ∈ stdBand, slotRot (endSlot x) ((0 : ℝ), ζ) = slotRot (endSlot w) q := by
    have h6 := h.2.2.2.2.2.1 (ends.symm (e, false))
    rw [Equiv.apply_symm_apply] at h6
    rw [h6] at hm
    obtain ⟨_, ⟨q, hq, rfl⟩, hz⟩ := hm
    rcases h.eq_or_of_band_eq _ hq (stdPiece_subset_chartDomain _ (stdPiece_eq hl _ ▸ hD)) hz with
      ⟨hc, hs⟩ | ⟨y, -, hy, hc, hs⟩
    · exact ⟨_, by rw [Equiv.apply_symm_apply], hc.symm, q, hq, hs⟩
    · exact ⟨y, by rw [hy, Equiv.apply_symm_apply], hc, _, stdFlip_mem_stdBand _ hq, hs⟩
  have hk : endSlot x ≠ endSlot w := fun hk =>
    he (by rw [← hw, eq_of_endConstituent_eq_of_endSlot_eq hc hk.symm])
  have hre : q.2.re = 2 := re_eq_two_of_slotRot_mem_stdDisc hq (hs ▸ hD)
  have him := abs_le.1 hq.2.2.2
  have h2 : slotDir (endSlot x) * ζ = slotDir (endSlot w) * q.2 := congrArg Prod.snd hs
  have h3 : Real.sqrt 3 < 7 / 4 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h4 : 17 / 10 < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  rcases slotDir_eq_mul_of_ne hk with hd | hd <;> rw [hd, mul_assoc] at h2 <;>
    have h5 := mul_left_cancel₀ (Complex.exp_ne_zero _) h2
  · have hr : ζ.re = -1 / 2 * q.2.re - Real.sqrt 3 / 2 * q.2.im := by rw [h5, Complex.mul_re]
    have hi : ζ.im = -1 / 2 * q.2.im + Real.sqrt 3 / 2 * q.2.re := by rw [h5, Complex.mul_im]
    refine le_trans ?_ (le_abs_self _)
    rw [hr, hi, hre]
    nlinarith
  · have hr : ζ.re = -1 / 2 * q.2.re - -(Real.sqrt 3 / 2) * q.2.im := by rw [h5, Complex.mul_re]
    have hi : ζ.im = -1 / 2 * q.2.im + -(Real.sqrt 3 / 2) * q.2.re := by rw [h5, Complex.mul_im]
    refine le_trans ?_ (neg_le_abs _)
    rw [hr, hi, hre]
    nlinarith

/-- Two constituents joined by an edge, together with the band between them, are the image of a
rectangle, of which the first constituent is the part `Re ζ ≤ 2`. -/
theorem exists_rectangle (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) (hl : nl = 0)
    {x y : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3} (hxy : (ends x).1 = (ends y).1)
    (hc : endConstituent x ≠ endConstituent y) :
    ∃ θ : ℂ → M, ContinuousOn θ (strip (36 / 5)) ∧ InjOn θ (strip (36 / 5)) ∧
      θ '' strip 2 = χ (endConstituent x) '' stdDisc ∧
      θ '' strip (36 / 5) = χ (endConstituent x) '' stdDisc ∪ edge (ends x).1 ∪
        χ (endConstituent y) '' stdDisc ∧
      ∀ ζ ∈ strip 2, ∀ e, e ≠ (ends x).1 → θ ζ ∈ edge e → ζ.re ≤ 1 := by
  classical
  obtain ⟨F, hF, hF1, hF2⟩ := exists_homeomorph_strip
  have hne : x ≠ y := fun e => hc (congrArg _ e)
  have hFs : ∀ {ζ : ℂ}, ζ ∈ strip 2 → F.symm ζ ∈ planarDisc := fun {ζ} hζ => by
    obtain ⟨η, hη, rfl⟩ := hF ▸ hζ
    rwa [Homeomorph.symm_apply_apply]
  have hF1s : ∀ {ζ : ℂ}, |ζ.im| ≤ 21 / 20 * ζ.re → F.symm ζ = ζ := fun {ζ} hζ =>
    F.injective (by rw [Homeomorph.apply_symm_apply, hF1 ζ hζ])
  have hFi : F.symm '' strip 2 = planarDisc := by
    rw [← hF, image_image]
    simp
  -- the charts on the discs
  have hcont : ∀ z : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3,
      ContinuousOn (face χ z) (planarDisc ∪ band) := fun z =>
    (h.1 _).continuousOn.comp
      ((contDiff_slotRot _).continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      fun ζ hζ => hζ.elim
        (fun hζ => stdPiece_subset_chartDomain _
          (stdPiece_eq hl _ ▸ slotRot_mem_stdDisc _ ⟨rfl, hζ⟩))
        fun hζ => slotRot_image_stdBand_subset_chartDomain _ (mem_image_of_mem _ hζ)
  have hinj : ∀ z, InjOn (face χ z) planarDisc := fun z ζ hζ ζ' hζ' he =>
    congrArg Prod.snd (slotRot_injective _ (h.injOn_stdPiece _
      (stdPiece_eq hl _ ▸ slotRot_mem_stdDisc _ ⟨rfl, hζ⟩)
      (stdPiece_eq hl _ ▸ slotRot_mem_stdDisc _ ⟨rfl, hζ'⟩) he))
  have hband : ∀ z, (ends z).1 = (ends x).1 → ∀ ζ ∈ planarDisc, ∀ ζ' ∈ band,
      face χ z ζ = face χ z ζ' → ζ = ζ' := fun z hz ζ hζ ζ' hζ' he => by
    rcases h.eq_or_of_band_eq z hζ' (stdPiece_subset_chartDomain _
      (stdPiece_eq hl _ ▸ slotRot_mem_stdDisc _ ⟨rfl, hζ⟩)) he.symm with
      ⟨-, e⟩ | ⟨w, hwz, hw, hcw, -⟩
    · exact congrArg Prod.snd (slotRot_injective _ e)
    · exfalso
      have hw' := eq_or_eq_of_ends_fst_eq hne hxy.symm (hw.trans hz)
      rcases eq_or_eq_of_ends_fst_eq hne hxy.symm hz with rfl | rfl <;> rcases hw' with rfl | rfl
      · exact hwz rfl
      · exact hc hcw.symm
      · exact hc hcw
      · exact hwz rfl
  -- the band, seen from its other end
  set b := twist (ends x).1
  have hxyb : ∀ {ζ : ℂ}, ζ ∈ band → face χ x ζ = face χ y (turnBand b ζ) := by
    intro ζ hζ
    have := h.band_eq hne hxy hζ
    rwa [stdFlip_zero] at this
  -- the rectangle
  let θ : ℂ → M := fun ζ => if ζ.re ≤ 2 then face χ x (F.symm ζ) else
    if ζ.re ≤ 16 / 5 then face χ x ζ else face χ y (F.symm (turnBand b ζ))
  have hA : ∀ ζ ∈ strip 2, θ ζ = face χ x (F.symm ζ) := fun ζ hζ => if_pos hζ.1.2
  have hB : ∀ ζ ∈ band, θ ζ = face χ x ζ := fun ζ hζ => by
    rcases (show 2 ≤ ζ.re from hζ.2.1).eq_or_lt with e | hlt
    · have h1 : θ ζ = face χ x (F.symm ζ) := if_pos e.ge
      rw [h1, hF1s]
      rw [← e]
      exact hζ.2.2.2.trans (by norm_num)
    · exact (if_neg hlt.not_ge).trans (if_pos hζ.2.2.1)
  have hC : ∀ ζ ∈ turnBand b ⁻¹' strip 2, θ ζ = face χ y (F.symm (turnBand b ζ)) := by
    intro ζ hζ
    obtain ⟨⟨h1, h2⟩, h3⟩ := turnBand_mem_strip.1 hζ
    rcases h1.eq_or_lt with e | hlt
    · have hζb : ζ ∈ band := ⟨rfl, by rw [← e]; norm_num, e.ge, h3⟩
      rw [hB ζ hζb, hxyb hζb, hF1s]
      rw [turnBand_re, abs_turnBand_im, ← e]
      exact h3.trans (by norm_num)
    · exact (if_neg (by linarith)).trans (if_neg hlt.not_ge)
  -- a point of the image of the rectangle of one disc that lies on the band is on the chord
  have hchord : ∀ z, (ends z).1 = (ends x).1 → ∀ ζ ∈ strip 2, ∀ ζ' ∈ band,
      face χ z (F.symm ζ) = face χ z ζ' → ζ = ζ' := fun z hz ζ hζ ζ' hζ' he => by
    have h1 := hband z hz _ (hFs hζ) ζ' hζ' he
    have h2 : ζ'.re ≤ 2 := re_le_two_of_slotRot_mem_stdDisc (k := 0) (q := ((0 : ℝ), ζ'))
      (by rw [slotRot_zero, ← h1]; exact ⟨rfl, hFs hζ⟩)
    have h3 : |ζ'.im| ≤ 21 / 20 * ζ'.re := by
      have := hζ'.2.2.2
      have h4 : 2 ≤ ζ'.re := hζ'.2.1
      change |ζ'.im| ≤ 21 / 10 at this
      linarith
    exact F.symm.injective (by rw [h1, hF1s h3])
  refine ⟨θ, ?_, ?_, ?_, ?_, fun ζ hζ e he hm => ?_⟩
  · rw [strip_eq_union b]
    have hs := (isCompact_strip 2).isClosed
    refine (ContinuousOn.union_of_isClosed ?_ ?_ hs isClosed_band).union_of_isClosed ?_
      (hs.union isClosed_band) (hs.preimage (continuous_turnBand b))
    · exact ((hcont x).comp F.symm.continuous.continuousOn fun ζ hζ => Or.inl (hFs hζ)).congr hA
    · exact ((hcont x).mono subset_union_right).congr hB
    · exact ((hcont y).comp (F.symm.continuous.comp (continuous_turnBand b)).continuousOn
        fun ζ hζ => Or.inl (hFs hζ)).congr hC
  · have hAB : ∀ ζ ∈ strip 2, ∀ ζ' ∈ band, θ ζ = θ ζ' → ζ = ζ' :=
      fun ζ hζ ζ' hζ' he => hchord x rfl ζ hζ ζ' hζ' (by rwa [hA ζ hζ, hB ζ' hζ'] at he)
    have hAC : ∀ ζ ∈ strip 2, ∀ ζ' : ℂ, turnBand b ζ' ∈ strip 2 → θ ζ ≠ θ ζ' :=
      fun ζ hζ ζ' hζ' he => by
        rw [hA ζ hζ, hC ζ' hζ'] at he
        exact (h.disjoint_constituent hc).ne_of_mem
          (by rw [stdPiece_eq hl, ← face_image]; exact mem_image_of_mem _ (hFs hζ))
          (by rw [stdPiece_eq hl, ← face_image]; exact mem_image_of_mem _ (hFs hζ')) he
    have hBC : ∀ ζ ∈ band, ∀ ζ' : ℂ, turnBand b ζ' ∈ strip 2 →
        θ ζ = θ ζ' → ζ = ζ' := fun ζ hζ ζ' hζ' he => by
      rw [hB ζ hζ, hC ζ' hζ', hxyb hζ] at he
      have h1 := hchord y hxy.symm _ hζ' _ (turnBand_mem_band b hζ) he.symm
      rw [← turnBand_turnBand b ζ, ← h1, turnBand_turnBand]
    rw [strip_eq_union b]
    rintro ζ ((hζ | hζ) | hζ) ζ' ((hζ' | hζ') | hζ') he
    · rw [hA ζ hζ, hA ζ' hζ'] at he
      exact F.symm.injective (hinj x (hFs hζ) (hFs hζ') he)
    · exact hAB ζ hζ ζ' hζ' he
    · exact absurd he (hAC ζ hζ ζ' hζ')
    · exact (hAB ζ' hζ' ζ hζ he.symm).symm
    · rw [hB ζ hζ, hB ζ' hζ'] at he
      exact congrArg Prod.snd (h.band_injOn x hζ hζ' he)
    · exact hBC ζ hζ ζ' hζ' he
    · exact absurd he.symm (hAC ζ' hζ' ζ hζ)
    · exact (hBC ζ' hζ' ζ hζ he.symm).symm
    · rw [hC ζ hζ, hC ζ' hζ'] at he
      have h1 := F.symm.injective (hinj y (hFs hζ) (hFs hζ') he)
      rw [← turnBand_turnBand b ζ, h1, turnBand_turnBand]
  · rw [image_congr hA, ← face_image χ x, ← image_image (face χ x) F.symm, hFi]
  · have h1 : face χ x '' band = edge (ends x).1 := by
      have hs : stdBand = (fun ζ : ℂ => ((0 : ℝ), ζ)) '' band := by
        refine Subset.antisymm (fun q hq => ?_) (image_subset_iff.2 fun ζ hζ => hζ)
        have e : ((0 : ℝ), q.2) = q := Prod.ext hq.1.symm rfl
        exact ⟨q.2, e ▸ hq, e⟩
      rw [h.2.2.2.2.2.1 x, hs, image_image, image_image]
      rfl
    have h2 : turnBand b '' (turnBand b ⁻¹' strip 2) = strip 2 :=
      image_preimage_eq _ fun ζ => ⟨turnBand b ζ, turnBand_turnBand b ζ⟩
    rw [strip_eq_union b, image_union, image_union, image_congr hA, image_congr hB,
      image_congr hC, h1, ← image_image (face χ x) F.symm, hFi, face_image,
      ← image_image (fun ζ => face χ y (F.symm ζ)) (turnBand b), h2,
      ← image_image (face χ y) F.symm, hFi, face_image]
  · have h1 := re_le_of_mem_edge h hl (hFs hζ) he (hA ζ hζ ▸ hm)
    have h2 := hF2 _ (hFs hζ) h1
    rwa [Homeomorph.apply_symm_apply] at h2

/-! ### Growing the surface -/

/-- The edges with both ends at constituents of a set. -/
def inside (ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool)
    (S : Finset (Fin nl ⊕ Fin nd ⊕ Fin nn)) : Set (Fin ne) :=
  {e | ∀ x, (ends x).1 = e → endConstituent x ∈ S}

/-- The part of the surface made of the constituents of a set and the edges between them. -/
def part (χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M) (edge : Fin ne → Set M)
    (ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool)
    (S : Finset (Fin nl ⊕ Fin nd ⊕ Fin nn)) : Set M :=
  (⋃ c ∈ S, χ c '' stdDisc) ∪ ⋃ e ∈ inside ends S, edge e

/-- The sets of constituents obtained from one constituent by adding the constituent at the other
end of an edge, again and again. -/
inductive Grown (ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool) :
    Finset (Fin nl ⊕ Fin nd ⊕ Fin nn) → Prop
  | single (c : Fin nl ⊕ Fin nd ⊕ Fin nn) : Grown ends {c}
  | add {S : Finset (Fin nl ⊕ Fin nd ⊕ Fin nn)} {x y : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3}
      (hS : Grown ends S) (hxy : (ends x).1 = (ends y).1) (hx : endConstituent x ∈ S)
      (hy : endConstituent y ∉ S) : Grown ends (insert (endConstituent y) S)

/-- All constituents of a connected surface are reached. -/
theorem grown_univ (hc : (incidenceGraph ends).Connected) : Grown ends Finset.univ := by
  classical
  obtain ⟨c⟩ := hc.nonempty
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image (Finset.univ.filter (Grown ends)) Finset.card
    ⟨{c}, Finset.mem_filter.2 ⟨Finset.mem_univ _, Grown.single c⟩⟩
  have hS' : Grown ends S := (Finset.mem_filter.1 hS).2
  have hne : S.Nonempty := by
    rcases hS' with c | ⟨-, -, -, -⟩
    · exact Finset.singleton_nonempty c
    · exact Finset.insert_nonempty _ _
  obtain ⟨u, hu⟩ := hne
  have hall : S = Finset.univ := Finset.eq_univ_iff_forall.2 fun v => by
    by_contra hv
    obtain ⟨p⟩ := hc.preconnected u v
    obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart S hu hv
    obtain ⟨-, x, y, hx, hy, hxy⟩ := d.adj
    have hg := Grown.add hS' hxy (hx ▸ hd1) (hy ▸ hd2)
    have := hmax _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hg⟩)
    rw [Finset.card_insert_of_notMem (hy ▸ hd2)] at this
    omega
  exact hall ▸ hS'

/-- A grown set of constituents has at least as many edges inside as it has constituents but one,
and if it has no more, its part of the surface is a disc. -/
theorem Grown.nonempty_homeomorph [T2Space M]
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) (hl : nl = 0)
    {S : Finset (Fin nl ⊕ Fin nd ⊕ Fin nn)} (hS : Grown ends S) :
    S.card ≤ (inside ends S).ncard + 1 ∧ ((inside ends S).ncard + 1 ≤ S.card →
      Nonempty (part χ edge ends S ≃ₜ Metric.closedBall (0 : ℂ) 1)) := by
  classical
  have hcomp : ∀ c, IsCompact (χ c '' stdDisc) := fun c =>
    isCompact_stdDisc.image_of_continuousOn
      ((h.1 c).continuousOn.mono (stdPiece_eq hl c ▸ stdPiece_subset_chartDomain c))
  induction hS with
  | single c =>
    refine ⟨by simp, fun hle => ?_⟩
    have h0 : inside ends {c} = ∅ := by
      rw [← ncard_eq_zero (toFinite _)]
      simpa using hle
    have hpart : part χ edge ends {c} = (fun ζ : ℂ => χ c (0, ζ)) '' planarDisc := by
      simp only [part, h0, mem_empty_iff_false, iUnion_false, iUnion_empty, union_empty,
        Finset.mem_singleton, iUnion_iUnion_eq_left]
      refine Subset.antisymm ?_ (image_subset_iff.2 fun ζ hζ => mem_image_of_mem _ ⟨rfl, hζ⟩)
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨p.2, hp.2, congrArg (χ c) (Prod.ext hp.1.symm rfl)⟩
    obtain ⟨e⟩ := nonempty_homeomorph_image isCompact_planarDisc (g := fun ζ : ℂ => χ c (0, ζ))
      ((h.1 c).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun ζ hζ => stdPiece_subset_chartDomain c (stdPiece_eq hl c ▸ ⟨rfl, hζ⟩))
      fun ζ hζ ζ' hζ' he => congrArg Prod.snd (h.injOn_stdPiece c (stdPiece_eq hl c ▸ ⟨rfl, hζ⟩)
        (stdPiece_eq hl c ▸ ⟨rfl, hζ'⟩) he)
    obtain ⟨F, -, hF, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
      convex_planarDisc ⟨0, mem_interior_iff_mem_nhds.2 planarDisc_mem_nhds⟩
      isCompact_planarDisc.isBounded
    rw [isCompact_planarDisc.isClosed.closure_eq] at hF
    exact ⟨(Homeomorph.setCongr hpart).trans (e.symm.trans
      ((F.image planarDisc).trans (Homeomorph.setCongr hF)))⟩
  | @add S x y hS hxy hx hy ih =>
    have hc : endConstituent x ≠ endConstituent y := fun e => hy (e ▸ hx)
    have hne : x ≠ y := fun e => hc (congrArg _ e)
    have he : (ends x).1 ∉ inside ends S := fun hm => hy (hm y hxy.symm)
    have hsub : insert (ends x).1 (inside ends S) ⊆ inside ends (insert (endConstituent y) S) := by
      rintro e (rfl | he') z hz
      · rcases eq_or_eq_of_ends_fst_eq hne hxy.symm hz with rfl | rfl
        · exact Finset.mem_insert_of_mem hx
        · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (he' z hz)
    have hcard := ncard_le_ncard hsub (toFinite _)
    rw [ncard_insert_of_notMem he (toFinite _)] at hcard
    have hS1 := Finset.card_insert_of_notMem hy
    refine ⟨by omega, fun hle => ?_⟩
    have hin : inside ends (insert (endConstituent y) S) = insert (ends x).1 (inside ends S) :=
      (eq_of_subset_of_ncard_le hsub (by
        rw [ncard_insert_of_notMem he (toFinite _)]
        omega) (toFinite _)).symm
    obtain ⟨f⟩ := ih.2 (by omega)
    obtain ⟨θ, hθ, hθi, hθ2, hθ3, hθ4⟩ := exists_rectangle h hl hxy hc
    -- the rest of the surface
    set R : Set M := (⋃ c ∈ S.erase (endConstituent x), χ c '' stdDisc) ∪
      ⋃ e ∈ inside ends S, edge e with hR
    have hedge : ∀ e, IsCompact (edge e) := fun e => by
      have h6 := h.2.2.2.2.2.1 (ends.symm (e, false))
      rw [Equiv.apply_symm_apply] at h6
      rw [h6]
      exact (isCompact_stdBand.image (contDiff_slotRot _).continuous).image_of_continuousOn
        ((h.1 _).continuousOn.mono (slotRot_image_stdBand_subset_chartDomain _))
    have hRc : IsCompact R := ((S.erase _).isCompact_biUnion fun c _ => hcomp c).union
      ((toFinite _).isCompact_biUnion fun e _ => hedge e)
    have hdisj : ∀ {c c' z}, c ≠ c' → z ∈ χ c '' stdDisc → z ∉ χ c' '' stdDisc :=
      fun {c c' z} hcc hz hz' => disjoint_left.1 (h.disjoint_constituent hcc)
        (stdPiece_eq hl c ▸ hz) (stdPiece_eq hl c' ▸ hz')
    have hends : ∀ {c e z}, z ∈ edge e → z ∈ χ c '' stdDisc →
        ∃ b, endConstituent (ends.symm (e, b)) = c := fun {c e z} hz hz' =>
      (h.edge_inter_nonempty_iff_exists e c).1
        ⟨z, hz, by rw [h.constituent_eq, stdPiece_eq hl]; exact hz'⟩
    have hmeet : ∀ ζ ∈ strip (36 / 5), θ ζ ∈ R → ζ.re ≤ 1 := by
      intro ζ hζ hz
      have hz3 := hθ3 ▸ mem_image_of_mem θ hζ
      rcases hz with hz | hz
      · obtain ⟨c, hcS, hz⟩ := mem_iUnion₂.1 hz
        obtain ⟨hcx, hcS⟩ := Finset.mem_erase.1 hcS
        exfalso
        rcases hz3 with (hz3 | hz3) | hz3
        · exact hdisj hcx hz hz3
        · obtain ⟨b, hb⟩ := hends hz3 hz
          rcases eq_or_eq_of_ends_fst_eq hne hxy.symm (x := ends.symm ((ends x).1, b))
            (by rw [Equiv.apply_symm_apply]) with e | e
          · exact hcx (by rw [← hb, e])
          · exact hy (by rw [← e, hb]; exact hcS)
        · exact hdisj (fun e : c = endConstituent y => hy (e ▸ hcS)) hz hz3
      · obtain ⟨e, heS, hz⟩ := mem_iUnion₂.1 hz
        have hee : e ≠ (ends x).1 := fun e' => he (e' ▸ heS)
        rcases hz3 with (hz3 | hz3) | hz3
        · obtain ⟨ζ', hζ', hζz⟩ := hθ2 ▸ hz3
          have hsub2 : ζ' ∈ strip (36 / 5) :=
            ⟨⟨hζ'.1.1, hζ'.1.2.trans (by norm_num)⟩, hζ'.2⟩
          rw [← hθi hsub2 hζ hζz]
          exact hθ4 ζ' hζ' e hee (hζz ▸ hz)
        · exfalso
          rw [h.2.2.2.2.2.1 x] at hz3
          obtain ⟨_, ⟨q, hq, rfl⟩, hqz⟩ := hz3
          exact h.band_notMem_edge x hq hee (hqz ▸ hz)
        · exfalso
          obtain ⟨b, hb⟩ := hends hz hz3
          exact hy (hb ▸ heS _ (by rw [Equiv.apply_symm_apply]))
    have hSx : (⋃ c ∈ S, χ c '' stdDisc) = χ (endConstituent x) '' stdDisc ∪
        ⋃ c ∈ S.erase (endConstituent x), χ c '' stdDisc := by
      conv_lhs => rw [← Finset.insert_erase hx, Finset.set_biUnion_insert]
    obtain ⟨g⟩ := nonempty_homeomorph_shorten hθ hθi hRc hmeet
    refine ⟨(Homeomorph.setCongr ?_).trans (g.trans ((Homeomorph.setCongr ?_).trans f))⟩
    · rw [hθ3, part, hin, Finset.set_biUnion_insert, biUnion_insert, hSx, hR]
      ac_rfl
    · rw [hθ2, part, hSx, hR]
      ac_rfl

end Atlas

/-- **The underlying surface of a strict tree clasper is a disc.** -/
theorem nonempty_homeomorph_disc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] [T2Space M] {o : Manifold.Orientation I M} {γ : Set M}
    {G : GraphClasper o γ} (hT : G.IsTree) (hS : G.IsStrict) :
    Nonempty (G.carrier ≃ₜ Metric.closedBall (0 : ℂ) 1) := by
  obtain ⟨ends, twist, χ, h⟩ := G.exists_atlas'
  have hu := grown_univ (h.connected_incidenceGraph hT.1)
  have hin : inside ends Finset.univ = univ := eq_univ_of_forall fun e x _ => Finset.mem_univ _
  have hcard := hT.numEdges_add_one
  obtain ⟨f⟩ := (hu.nonempty_homeomorph h hS.2).2 (by
    rw [hin, ncard_univ, Nat.card_fin, hcard, Finset.card_univ]
    simp [add_assoc])
  refine ⟨(Homeomorph.setCongr ?_).trans f⟩
  have hD : ∀ c, χ c '' stdDisc = Sum.elim G.leaf (Sum.elim G.diskLeaf G.node) c := fun c => by
    rw [h.constituent_eq, stdPiece_eq hS.2]
  simp only [part, hin, hD, Finset.mem_univ, mem_univ, iUnion_true, iUnion_sum, Sum.elim_inl,
    Sum.elim_inr, GraphClasper.carrier, union_assoc]

end Checks.StrictTreeDisc
