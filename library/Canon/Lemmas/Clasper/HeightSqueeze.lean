/-
Squeezing the heights of the star charts of a graph clasper: a free box in a chart.
-/
import Canon.Clasper.Graph
import Canon.Lemmas.Clasper.StdTube
import Canon.Lemmas.Clasper.SurgeryTube
import Canon.Lemmas.Clasper.HexLattice
import Canon.Lemmas.Clasper.ChartOpen
import Canon.Lemmas.Clasper.MoebiusLoop
import Canon.Lemmas.Clasper.HopfClasp.Calculus
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Squeezing the heights of an atlas of star charts

The star charts of a graph clasper are defined on thickenings `|h| < 1` of standard planar
pieces.  Composing every chart with a map `(h, ζ) ↦ (s h, ζ)`, where `s` is an odd increasing
diffeomorphism of the line which is the identity on `[-r, r]` and maps the interval `(-1, 1)`
into a smaller interval, gives another atlas of the same clasper, with the same solid tori
around its framed link.  The neighbourhood covered by the new atlas is smaller: it contains a
given compact part of the old neighbourhood, if `r` is close to `1`, and misses the part of each
chart at the heights close to `1`.  There a model space is embedded, away from the clasper, from
the compact set and from the link.

## Main definitions and results

* `Clasper.heightSqueeze r`: the odd increasing map of the line.
* `Clasper.IsAtlas.comp_heightMap`: the squeezed charts form an atlas.
* `Clasper.GraphClasper.IsSurgeryTube.exists_squeeze`: a smaller neighbourhood of a graph clasper
  with the same solid tori, which contains a given compact set, and an orientation-preserving
  embedding of the model space `ℝ × ℂ` into the interior of the manifold which misses it and
  misses the link.
* `Clasper.GraphClasper.IsSurgeryTube.exists_squeeze_axis`: the same with a box around a piece of
  the link, next to a disk-leaf which the link crosses once.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

/-! ### The profile -/

/-- The odd profile `x ↦ x` on `[-1, 1]`, which grows more slowly outside and stays between `-2`
and `2`. -/
def squeezeProfile (x : ℝ) : ℝ := compressProfile (x - 1) - compressProfile (-x - 1) - x

/-- The profile is smooth. -/
theorem contDiff_squeezeProfile : ContDiff ℝ ∞ squeezeProfile := by
  unfold squeezeProfile
  exact ((contDiff_compressProfile.comp (contDiff_id.sub contDiff_const)).sub
    (contDiff_compressProfile.comp (contDiff_id.neg.sub contDiff_const))).sub contDiff_id

/-- The profile is odd. -/
theorem squeezeProfile_neg (x : ℝ) : squeezeProfile (-x) = -squeezeProfile x := by
  unfold squeezeProfile
  rw [neg_neg]
  ring_nf

/-- The profile is the identity on `[-1, 1]`. -/
theorem squeezeProfile_of_abs_le {x : ℝ} (hx : |x| ≤ 1) : squeezeProfile x = x := by
  rw [abs_le] at hx
  unfold squeezeProfile
  rw [compressProfile_of_nonpos (by linarith), compressProfile_of_nonpos (by linarith)]
  ring

/-- The derivative of the profile of the compression is `1` on the negative half line. -/
theorem compressProfile_deriv_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    (1 - expNegInvGlue x) / (1 + x * expNegInvGlue x) ^ 2 = 1 := by
  rw [expNegInvGlue.zero_of_nonpos hx]
  simp

/-- The profile has a positive derivative everywhere. -/
theorem exists_hasDerivAt_squeezeProfile (x : ℝ) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt squeezeProfile d x := by
  have h1 : HasDerivAt (fun y : ℝ => compressProfile (y - 1))
      ((1 - expNegInvGlue (x - 1)) / (1 + (x - 1) * expNegInvGlue (x - 1)) ^ 2 * 1) x := by
    have h := (hasDerivAt_compressProfile (x - 1)).comp x ((hasDerivAt_id' x).sub_const 1)
    exact h
  have h2 : HasDerivAt (fun y : ℝ => compressProfile (-y - 1))
      ((1 - expNegInvGlue (-x - 1)) / (1 + (-x - 1) * expNegInvGlue (-x - 1)) ^ 2 * -1) x := by
    have h := (hasDerivAt_compressProfile (-x - 1)).comp x ((hasDerivAt_id' x).neg.sub_const 1)
    exact h
  have h3 := (h1.sub h2).sub (hasDerivAt_id x)
  refine ⟨_, ?_, h3⟩
  rcases le_or_gt x 1 with hx | hx
  · rw [compressProfile_deriv_of_nonpos (by linarith : x - 1 ≤ 0)]
    have := compressProfile_deriv_pos (-x - 1)
    linarith
  · rw [compressProfile_deriv_of_nonpos (by linarith : -x - 1 ≤ 0)]
    have := compressProfile_deriv_pos (x - 1)
    linarith

/-- The profile is strictly increasing. -/
theorem strictMono_squeezeProfile : StrictMono squeezeProfile := by
  refine strictMono_of_deriv_pos fun x => ?_
  obtain ⟨d, hd, h⟩ := exists_hasDerivAt_squeezeProfile x
  rw [h.deriv]
  exact hd

/-- Beyond `1` the profile stays below the identity. -/
theorem squeezeProfile_lt {x : ℝ} (hx : 1 < x) : squeezeProfile x < x := by
  unfold squeezeProfile
  rw [compressProfile_of_nonpos (by linarith : -x - 1 ≤ 0)]
  have h0 : 0 < x - 1 := by linarith
  have h1 : compressProfile (x - 1) < x - 1 := by
    unfold compressProfile
    have hE : 0 < expNegInvGlue (x - 1) := expNegInvGlue.pos_of_pos h0
    have hp : 0 < (x - 1) * (x - 1) * expNegInvGlue (x - 1) := mul_pos (mul_pos h0 h0) hE
    rw [div_lt_iff₀ (by nlinarith)]
    nlinarith
  linarith

/-- The profile is at most `2`. -/
theorem squeezeProfile_le_two (x : ℝ) : squeezeProfile x ≤ 2 := by
  unfold squeezeProfile
  rcases le_or_gt x 1 with hx | hx
  · rw [compressProfile_of_nonpos (by linarith : x - 1 ≤ 0)]
    rcases le_or_gt (-x - 1) 0 with h | h
    · rw [compressProfile_of_nonpos h]
      linarith
    · have := compressProfile_pos h
      linarith
  · rw [compressProfile_of_nonpos (by linarith : -x - 1 ≤ 0)]
    have := compressProfile_le_one (x - 1)
    linarith

/-- The profile stays between `-2` and `2`. -/
theorem abs_squeezeProfile_le_two (x : ℝ) : |squeezeProfile x| ≤ 2 := by
  rw [abs_le]
  refine ⟨?_, squeezeProfile_le_two x⟩
  have := squeezeProfile_le_two (-x)
  rw [squeezeProfile_neg] at this
  linarith

/-! ### The squeeze of the heights -/

/-- The odd increasing map of the line which is the identity on `[-r, r]` and grows more slowly
outside. -/
def heightSqueeze (r h : ℝ) : ℝ := r * squeezeProfile (h / r)

/-- The squeeze is smooth. -/
theorem contDiff_heightSqueeze (r : ℝ) : ContDiff ℝ ∞ (heightSqueeze r) := by
  unfold heightSqueeze
  exact contDiff_const.mul (contDiff_squeezeProfile.comp (contDiff_id.div_const r))

/-- The squeeze is odd. -/
theorem heightSqueeze_neg (r h : ℝ) : heightSqueeze r (-h) = -heightSqueeze r h := by
  unfold heightSqueeze
  rw [neg_div, squeezeProfile_neg]
  ring

/-- The squeeze is the identity on `[-r, r]`. -/
theorem heightSqueeze_of_abs_le {r h : ℝ} (hr : 0 < r) (hh : |h| ≤ r) :
    heightSqueeze r h = h := by
  unfold heightSqueeze
  rw [squeezeProfile_of_abs_le (by rw [abs_div, abs_of_pos hr, div_le_one hr]; exact hh)]
  field_simp

/-- The squeeze has a positive derivative everywhere. -/
theorem exists_hasDerivAt_heightSqueeze {r : ℝ} (hr : 0 < r) (h : ℝ) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt (heightSqueeze r) d h := by
  obtain ⟨d, hd, hder⟩ := exists_hasDerivAt_squeezeProfile (h / r)
  have h1 : HasDerivAt (fun y : ℝ => y / r) (1 / r) h := (hasDerivAt_id h).div_const r
  have h2 : HasDerivAt (fun y : ℝ => squeezeProfile (y / r)) (d * (1 / r)) h := by
    have h' := hder.comp h h1
    exact h'
  have h3 : HasDerivAt (heightSqueeze r) (r * (d * (1 / r))) h := h2.const_mul r
  refine ⟨_, ?_, h3⟩
  have : r * (d * (1 / r)) = d := by
    field_simp
  rw [this]
  exact hd

/-- The squeeze is strictly increasing. -/
theorem strictMono_heightSqueeze {r : ℝ} (hr : 0 < r) : StrictMono (heightSqueeze r) := by
  intro a b hab
  unfold heightSqueeze
  exact mul_lt_mul_of_pos_left (strictMono_squeezeProfile (div_lt_div_of_pos_right hab hr)) hr

/-- The squeeze of `1` is less than `1`. -/
theorem heightSqueeze_one_lt {r : ℝ} (hr : 0 < r) (hr1 : r < 1) : heightSqueeze r 1 < 1 := by
  unfold heightSqueeze
  have h1 : 1 < 1 / r := by rw [lt_div_iff₀ hr]; linarith
  have h2 := squeezeProfile_lt h1
  calc r * squeezeProfile (1 / r) < r * (1 / r) := mul_lt_mul_of_pos_left h2 hr
    _ = 1 := by field_simp

/-- The squeeze maps the interval `(-1, 1)` into the interval between the values at `-1` and
at `1`. -/
theorem abs_heightSqueeze_lt {r : ℝ} (hr : 0 < r) {h : ℝ} (hh : |h| < 1) :
    |heightSqueeze r h| < heightSqueeze r 1 := by
  rw [abs_lt] at hh ⊢
  refine ⟨?_, strictMono_heightSqueeze hr hh.2⟩
  rw [← heightSqueeze_neg]
  exact strictMono_heightSqueeze hr hh.1

/-- The squeeze stays between `-2 r` and `2 r`. -/
theorem abs_heightSqueeze_le {r : ℝ} (hr : 0 < r) (h : ℝ) : |heightSqueeze r h| ≤ 2 * r := by
  unfold heightSqueeze
  rw [abs_mul, abs_of_pos hr, mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_squeezeProfile_le_two _) hr.le

/-! ### Maps of the heights and the chart domains -/

/-- The map `(h, ζ) ↦ (s h, ζ)` of the model space given by a map `s` of the line. -/
def heightMap (s : ℝ → ℝ) (p : ℝ × ℂ) : ℝ × ℂ := (s p.1, p.2)

/-- The map of the heights given by a smooth map is smooth. -/
theorem contDiff_heightMap {s : ℝ → ℝ} (hs : ContDiff ℝ ∞ s) : ContDiff ℝ ∞ (heightMap s) :=
  (hs.comp contDiff_fst).prodMk contDiff_snd

/-- The map of the heights given by a smooth map with positive derivative is smooth with
positive Jacobian. -/
theorem smoothPosAt_heightMap {s : ℝ → ℝ} (hs : ContDiff ℝ ∞ s)
    (hd : ∀ h, ∃ d, 0 < d ∧ HasDerivAt s d h) (p : ℝ × ℂ) : SmoothPosAt (heightMap s) p := by
  obtain ⟨d, hd0, hder⟩ := hd p.1
  exact smoothPosAt_updFst_of_hasDerivAt (G := fun q : ℝ × ℂ => s q.1) hd0
    (hs.contDiffAt.comp p contDiffAt_fst) hder

/-- The map of the heights given by a strictly increasing map is injective. -/
theorem heightMap_injective {s : ℝ → ℝ} (hmono : StrictMono s) :
    Function.Injective (heightMap s) := fun p q hpq => by
  have e1 : s p.1 = s q.1 := congrArg Prod.fst hpq
  have e2 : (heightMap s p).2 = (heightMap s q).2 := congrArg Prod.snd hpq
  exact Prod.ext (hmono.injective e1) e2

/-- A map of the heights commutes with the rotations to the slots. -/
theorem heightMap_slotRot (s : ℝ → ℝ) (k : Fin 3) (q : ℝ × ℂ) :
    heightMap s (slotRot k q) = slotRot k (heightMap s q) := rfl

/-- An odd map of the heights commutes with the symmetries of the box around the band. -/
theorem heightMap_stdFlip {s : ℝ → ℝ} (hodd : ∀ h, s (-h) = -s h) (b : Bool) (q : ℝ × ℂ) :
    heightMap s (stdFlip b q) = stdFlip b (heightMap s q) := by
  cases b
  · rfl
  · simp [heightMap, stdFlip, hodd]

/-- The chart domains are thickenings: a point of a chart domain stays in it when its height
is replaced by another height less than `1` in absolute value. -/
theorem mk_mem_chartDomain {nl nd nn : ℕ} (c : Fin nl ⊕ Fin nd ⊕ Fin nn) {p : ℝ × ℂ}
    (hp : p ∈ chartDomain c) {h : ℝ} (hh : |h| < 1) : (h, p.2) ∈ chartDomain c := by
  have hd : ∀ q : ℝ × ℂ, q ∈ diskLeafDomain → (h, q.2) ∈ diskLeafDomain := by
    rintro q (hq | hq)
    · exact Or.inl ⟨hh, hq.2⟩
    · exact Or.inr ⟨hh, hq.2⟩
  rcases c with l | d | v
  · exact ⟨hd p hp.1, hp.2⟩
  · exact hd p hp
  · rcases hp with hp | hp
    · exact Or.inl ⟨hh, hp.2⟩
    · obtain ⟨k, q, hq, rfl⟩ := mem_iUnion.1 hp
      exact Or.inr (mem_iUnion.2 ⟨k, (h, q.2), ⟨hh, hq.2⟩, rfl⟩)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- **Squeezing the heights of an atlas.**  The star charts of an atlas, composed with the map
`(h, ζ) ↦ (s h, ζ)` given by an odd smooth map `s` of the line with positive derivative which
maps the interval `(-1, 1)` into itself, form an atlas of the same decomposed surface. -/
theorem IsAtlas.comp_heightMap {nl nd nn ne : ℕ} {leaf : Fin nl → Set M}
    {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M} {edge : Fin ne → Set M}
    {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
    {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) {s : ℝ → ℝ}
    (hs : ContDiff ℝ ∞ s) (hodd : ∀ h, s (-h) = -s h) (hmono : StrictMono s)
    (hd : ∀ h, ∃ d, 0 < d ∧ HasDerivAt s d h) (hlt : ∀ h, |h| < 1 → |s h| < 1) :
    IsAtlas o γ leaf diskLeaf node edge ends twist (fun c => χ c ∘ heightMap s) := by
  obtain ⟨hsm, hint, hleaf, hdisk, hnode, hedge, hinj, hγl, hγn, hγd⟩ := h
  have hs0 : s 0 = 0 := by
    have := hodd 0
    rw [neg_zero] at this
    linarith
  have hmem : ∀ c : Fin nl ⊕ Fin nd ⊕ Fin nn, ∀ p ∈ chartDomain c,
      heightMap s p ∈ chartDomain c := fun c p hp =>
    mk_mem_chartDomain c hp (hlt _ (abs_fst_lt_one_of_mem_chartDomain c hp))
  have hfix : ∀ p : ℝ × ℂ, p.1 = 0 → heightMap s p = p := fun p hp =>
    Prod.ext (by show s p.1 = p.1; rw [hp, hs0]) rfl
  have hσinj : Function.Injective (heightMap s) := fun p q hpq => by
    have e1 : s p.1 = s q.1 := congrArg Prod.fst hpq
    have e2 : (heightMap s p).2 = (heightMap s q).2 := congrArg Prod.snd hpq
    exact Prod.ext (hmono.injective e1) e2
  have hσsm : ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ (heightMap s) :=
    (contDiff_heightMap hs).contMDiff
  have hdisc : ∀ p ∈ stdDisc, heightMap s p = p := fun p hp => hfix p hp.1
  refine ⟨fun c => ?_, fun c p hp => ⟨?_, ?_⟩, fun l => ?_, fun d => ?_, fun v => ?_, fun x => ?_,
    fun c c' p p' hp hp' => ?_, fun l p hp => ?_, fun v p hp => ?_, fun d => ?_⟩
  · exact (hsm c).comp hσsm.contMDiffOn fun p hp => hmem c p hp
  · exact (hint c _ (hmem c p hp)).1
  · refine Manifold.Orientation.PreservesAt.comp (hint c _ (hmem c p hp)).2
      (smoothPosAt_heightMap hs hd p).preservesAt ?_ (hσsm.mdifferentiableAt (by simp))
    exact ((hsm c).mdifferentiableOn (by simp) _ (hmem c p hp)).mdifferentiableAt
      ((isOpen_chartDomain c).mem_nhds (hmem c p hp))
  · rw [hleaf l]
    exact image_congr fun p hp => congrArg (χ (Sum.inl l)) (hdisc p hp.1).symm
  · rw [hdisk d]
    exact image_congr fun p hp => congrArg (χ (Sum.inr (Sum.inl d))) (hdisc p hp).symm
  · rw [hnode v]
    exact image_congr fun p hp => congrArg (χ (Sum.inr (Sum.inr v))) (hdisc p hp).symm
  · rw [hedge x]
    refine image_congr fun p hp => congrArg (χ (endConstituent x)) (hfix p ?_).symm
    obtain ⟨q, hq, rfl⟩ := hp
    exact hq.1
  · show χ c (heightMap s p) = χ c' (heightMap s p') ↔ _
    rw [hinj c c' _ _ (hmem c p hp) (hmem c' p' hp')]
    refine or_congr (and_congr_right fun _ => hσinj.eq_iff) (exists_congr fun x =>
      exists_congr fun y => and_congr_right fun _ => and_congr_right fun _ =>
        and_congr_right fun hx => and_congr_right fun _ => ?_)
    constructor
    · rintro ⟨q, hq, h1, h2⟩
      have e1 : s p.1 = q.1 := congrArg Prod.fst h1
      have hq1 : heightMap s (p.1, q.2) = q := Prod.ext e1 rfl
      have hp1 : |p.1| < 1 := abs_fst_lt_one_of_mem_chartDomain c hp
      refine ⟨(p.1, q.2), ⟨hp1, hq.2⟩, hσinj ?_, hσinj ?_⟩
      · rw [heightMap_slotRot, hq1, h1]
      · rw [heightMap_slotRot, heightMap_stdFlip hodd, hq1, h2]
    · rintro ⟨q, hq, rfl, rfl⟩
      exact ⟨heightMap s q, ⟨hlt _ hq.1, hq.2⟩, heightMap_slotRot s _ q, by
        rw [heightMap_slotRot, heightMap_stdFlip hodd]⟩
  · exact hγl l _ (hmem (Sum.inl l) p hp)
  · exact hγn v _ (hmem (Sum.inr (Sum.inr v)) p hp)
  · obtain ⟨F, hF, hFγ⟩ := hγd d
    exact ⟨F, hF, fun p hp => hFγ _ (hmem (Sum.inr (Sum.inl d)) p hp)⟩

/-! ### A box in the chart domains -/

/-- The embedding of the model space `ℝ × ℂ` into the box of the points `(h, ζ)` with
`|h - a| ≤ 2 ρ` and `‖ζ - z‖ ≤ 2 δ`: the heights are squeezed around `a`, the plane is
compressed into a disc, scaled by `δ` and moved to the point `z`. -/
def boxEmbed (a ρ δ : ℝ) (z : ℂ) (p : ℝ × ℂ) : ℝ × ℂ :=
  rigidChart δ z (discMap discCompress (heightMap (fun x => a + heightSqueeze ρ x) p))

/-- The embedding into the box is smooth. -/
theorem contDiff_boxEmbed (a ρ δ : ℝ) (z : ℂ) : ContDiff ℝ ∞ (boxEmbed a ρ δ z) :=
  (contDiff_rigidChart _ _).comp ((contDiff_discMap isDiscCompression_discCompress).comp
    (contDiff_heightMap (contDiff_const.add (contDiff_heightSqueeze ρ))))

/-- The embedding into the box is injective. -/
theorem boxEmbed_injective (a : ℝ) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (z : ℂ) :
    Function.Injective (boxEmbed a ρ δ z) := by
  have h1 : StrictMono fun x => a + heightSqueeze ρ x := fun x y hxy =>
    add_lt_add_right (strictMono_heightSqueeze hρ hxy) a
  have h2 : Function.Injective (discMap discCompress) := fun p q hpq => by
    have e1 : (discMap discCompress p).1 = (discMap discCompress q).1 := congrArg Prod.fst hpq
    have e2 : (discMap discCompress p).2 = (discMap discCompress q).2 := congrArg Prod.snd hpq
    exact Prod.ext e1 (discCompress_injective e2)
  exact (rigidChart_injective (Complex.ofReal_ne_zero.2 hδ.ne') z).comp
    (h2.comp (heightMap_injective h1))

/-- The embedding into the box preserves the standard orientation of `ℝ × ℂ`. -/
theorem preservesAt_boxEmbed (a : ℝ) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (z : ℂ) (p : ℝ × ℂ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      (boxEmbed a ρ δ z) p := by
  have hs : ContDiff ℝ ∞ fun x => a + heightSqueeze ρ x :=
    contDiff_const.add (contDiff_heightSqueeze ρ)
  have hd : ∀ h, ∃ d, 0 < d ∧ HasDerivAt (fun x => a + heightSqueeze ρ x) d h := fun h => by
    obtain ⟨d, hd0, hder⟩ := exists_hasDerivAt_heightSqueeze hρ h
    exact ⟨d, hd0, hder.const_add a⟩
  have h1 := (smoothPosAt_heightMap hs hd p).preservesAt
  have h2 := preservesAt_discMap isDiscCompression_discCompress
    (heightMap (fun x => a + heightSqueeze ρ x) p)
  have h3 := preservesAt_rigidChart (Complex.ofReal_ne_zero.2 hδ.ne') z
    (discMap discCompress (heightMap (fun x => a + heightSqueeze ρ x) p))
  have d1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ)
      (heightMap (fun x => a + heightSqueeze ρ x)) p :=
    (contDiff_heightMap hs).contMDiff.mdifferentiableAt (by simp)
  have d2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (discMap discCompress)
      (heightMap (fun x => a + heightSqueeze ρ x) p) :=
    (contDiff_discMap isDiscCompression_discCompress).contMDiff.mdifferentiableAt (by simp)
  have d3 : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (rigidChart δ z)
      (discMap discCompress (heightMap (fun x => a + heightSqueeze ρ x) p)) :=
    (contDiff_rigidChart _ _).contMDiff.mdifferentiableAt (by simp)
  have h12 := Manifold.Orientation.PreservesAt.comp h2 h1 d2 d1
  exact Manifold.Orientation.PreservesAt.comp h3 h12 d3
    (((contDiff_discMap isDiscCompression_discCompress).comp
      (contDiff_heightMap hs)).contMDiff.mdifferentiableAt (by simp))

/-- The heights of the points of the box differ from `a` by at most `2 ρ`. -/
theorem abs_boxEmbed_fst_sub_le (a : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (δ : ℝ) (z : ℂ) (p : ℝ × ℂ) :
    |(boxEmbed a ρ δ z p).1 - a| ≤ 2 * ρ := by
  show |a + heightSqueeze ρ p.1 - a| ≤ 2 * ρ
  rw [add_sub_cancel_left]
  exact abs_heightSqueeze_le hρ _

/-- The points of the box lie over the disc of radius `2 δ` about the point `z`. -/
theorem norm_boxEmbed_snd_sub_le (a ρ : ℝ) {δ : ℝ} (hδ : 0 < δ) (z : ℂ) (p : ℝ × ℂ) :
    ‖(boxEmbed a ρ δ z p).2 - z‖ ≤ 2 * δ := by
  show ‖(δ : ℂ) * discCompress p.2 + z - z‖ ≤ 2 * δ
  rw [add_sub_cancel_right, norm_mul, Complex.norm_of_nonneg hδ.le, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_discCompress_le_two p.2) hδ.le

/-- The vertical axis goes to the vertical line over the centre of the box. -/
theorem boxEmbed_snd_eq_iff (a ρ : ℝ) {δ : ℝ} (hδ : 0 < δ) (z : ℂ) (p : ℝ × ℂ) :
    (boxEmbed a ρ δ z p).2 = z ↔ p.2 = 0 := by
  show (δ : ℂ) * discCompress p.2 + z = z ↔ p.2 = 0
  rw [add_eq_right, mul_eq_zero, or_iff_right (Complex.ofReal_ne_zero.2 hδ.ne')]
  exact ⟨fun h => discCompress_injective (h.trans
    (discCompress_of_norm_le_one (w := 0) (by simp)).symm), fun h => by
    rw [h, discCompress_of_norm_le_one (by simp)]⟩

/-- A point at distance less than `17/10` from the axis lies in the region of no slot. -/
theorem notMem_bandZone_of_norm_lt {p : ℝ × ℂ} (h : ‖p.2‖ < 17 / 10) (k : Fin 3) :
    p ∉ bandZone k := by
  intro hk
  have h1 := (Complex.re_le_norm ((starRingEnd ℂ) (slotDir k) * p.2)).trans_eq
    (by rw [norm_mul, RCLike.norm_conj, norm_slotDir, one_mul])
  linarith [hk.1]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- **A smaller neighbourhood and a box in a chart.**  Let `κ` be a system of solid tori of the
graph clasper `G` in the neighbourhood `N` covered by the atlas `χ`, let `K` be a compact subset of
`N`, and let the disc of radius `2 δ` about `z` lie in the domain of the chart of `c₀`, near its
axis.  Then `κ` is a system of solid tori of `G` in a neighbourhood `N'` of `G`, covered by another
atlas, which still contains `K`, and the model space embeds in the box over the disc, at heights
which leave `N'` free. -/
theorem IsAtlas.exists_squeeze {G : GraphClasper o γ}
    {ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
      Fin G.numEdges × Bool} {twist : Fin G.numEdges → Bool}
    {χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → M}
    (hχ : IsAtlas o γ G.leaf G.diskLeaf G.node G.edge ends twist χ)
    {κ : Fin G.numEdges × Bool → ℝ × ℂ → M} (hκ : ∀ x t w, ‖w‖ ≤ 1 →
      κ (ends x) (t, w) = χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))))
    {K : Set M} (hK : IsCompact K) (hKN : K ⊆ ⋃ c, χ c '' chartDomain c)
    (c₀ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes) {δ : ℝ} (hδ : 0 < δ) {z : ℂ}
    (hz : ∀ p : ℝ × ℂ, |p.1| < 1 → ‖p.2 - z‖ ≤ 2 * δ →
      p ∈ chartDomain c₀ ∧ ‖p.2‖ < 17 / 10) :
    ∃ (N' : Set M) (a ρ : ℝ), G.IsSurgeryTube N' κ ∧ K ⊆ N' ∧
      (∀ x, boxEmbed a ρ δ z x ∈ chartDomain c₀) ∧
      ContMDiff 𝓘(ℝ, ℝ × ℂ) I ∞ (χ c₀ ∘ boxEmbed a ρ δ z) ∧
      Function.Injective (χ c₀ ∘ boxEmbed a ρ δ z) ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves
        o (χ c₀ ∘ boxEmbed a ρ δ z) ∧
      ∀ x, χ c₀ (boxEmbed a ρ δ z x) ∉ N' := by
  -- the parts of the neighbourhood at the heights less than `r`
  let U : {r : ℝ // 1 / 2 ≤ r ∧ r < 1} → Set M := fun r =>
    ⋃ c, χ c '' (chartDomain c ∩ {p | |p.1| < (r : ℝ)})
  have hUo : ∀ r, IsOpen (U r) := fun r => isOpen_iUnion fun c =>
    hχ.isOpen_image c ((isOpen_chartDomain c).inter
      (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const)) inter_subset_left
  have hcov : K ⊆ ⋃ r, U r := by
    intro y hy
    obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 (hKN hy)
    have hp1 := abs_fst_lt_one_of_mem_chartDomain c hp
    refine mem_iUnion.2 ⟨⟨max (1 / 2) ((|p.1| + 1) / 2), le_max_left _ _,
      max_lt (by norm_num) (by linarith)⟩, mem_iUnion.2 ⟨c, p, ⟨hp, ?_⟩, rfl⟩⟩
    show |p.1| < max (1 / 2) ((|p.1| + 1) / 2)
    exact lt_max_of_lt_right (by linarith)
  have hdir : Directed (· ⊆ ·) U := directed_of_isDirected_le fun r r' hrr' =>
    iUnion_mono fun c => image_mono fun p hp =>
      ⟨hp.1, lt_of_lt_of_le (show |p.1| < (r : ℝ) from hp.2) (show (r : ℝ) ≤ r' from hrr')⟩
  have hne : Nonempty {r : ℝ // 1 / 2 ≤ r ∧ r < 1} := ⟨⟨1 / 2, le_rfl, by norm_num⟩⟩
  obtain ⟨⟨r, hr1, hr2⟩, hKr⟩ := hK.elim_directed_cover U hUo hcov hdir
  have hr0 : 0 < r := by linarith
  have hr'1 : heightSqueeze r 1 < 1 := heightSqueeze_one_lt hr0 hr2
  have hslt : ∀ h, |h| < 1 → |heightSqueeze r h| < heightSqueeze r 1 := fun h hh =>
    abs_heightSqueeze_lt hr0 hh
  have hr'0 : 0 < heightSqueeze r 1 :=
    lt_of_le_of_lt (abs_nonneg _) (hslt 0 (by rw [abs_zero]; exact one_pos))
  have hχ' := hχ.comp_heightMap (contDiff_heightSqueeze r) (heightSqueeze_neg r)
    (strictMono_heightSqueeze hr0) (exists_hasDerivAt_heightSqueeze hr0)
    (fun h hh => (hslt h hh).trans hr'1)
  -- the box at the free heights
  obtain ⟨a, ha⟩ : ∃ a, a = (1 + heightSqueeze r 1) / 2 := ⟨_, rfl⟩
  obtain ⟨ρ, hρr⟩ : ∃ ρ, ρ = (1 - heightSqueeze r 1) / 8 := ⟨_, rfl⟩
  have hρ : 0 < ρ := by linarith
  have hb : ∀ x : ℝ × ℂ, heightSqueeze r 1 < (boxEmbed a ρ δ z x).1 ∧
      (boxEmbed a ρ δ z x).1 < 1 := by
    intro x
    have h1 := abs_boxEmbed_fst_sub_le a hρ δ z x
    rw [abs_le] at h1
    constructor <;> linarith [h1.1, h1.2]
  have hmem : ∀ x : ℝ × ℂ, boxEmbed a ρ δ z x ∈ chartDomain c₀ ∧
      ‖(boxEmbed a ρ δ z x).2‖ < 17 / 10 := fun x =>
    hz _ (by rw [abs_lt]; constructor <;> linarith [(hb x).1, (hb x).2])
      (norm_boxEmbed_snd_sub_le _ _ hδ _ x)
  have hzone : ∀ (x : ℝ × ℂ) (k : Fin 3), boxEmbed a ρ δ z x ∉ bandZone k := fun x k =>
    notMem_bandZone_of_norm_lt (hmem x).2 k
  refine ⟨⋃ c, (χ c ∘ heightMap (heightSqueeze r)) '' chartDomain c, a, ρ,
    ⟨ends, twist, _, hχ', rfl, ?_⟩, ?_, fun x => (hmem x).1, ?_, ?_, ?_, ?_⟩
  · -- the solid tori lie at the heights which the squeeze does not move
    intro x t w hw
    rw [hκ x t w hw]
    show χ (endConstituent x) _ =
      χ (endConstituent x) (heightMap (heightSqueeze r) (slotRot (endSlot x) (stdTube (t, w))))
    rw [heightMap_slotRot]
    congr 2
    have habs : |(stdTube (t, w)).1| ≤ r := by
      obtain ⟨a1, -, -⟩ := stdTube_coords t w
      rw [a1]
      have h1 := Real.sin_le_one (3 * t)
      have h2 := Real.neg_one_le_sin (3 * t)
      have h3 : |w.im| ≤ 1 := (Complex.abs_im_le_norm w).trans hw
      rw [abs_le] at h3 ⊢
      constructor <;> linarith [h3.1, h3.2]
    have e : heightMap (heightSqueeze r) (stdTube (t, w)) = stdTube (t, w) :=
      Prod.ext (heightSqueeze_of_abs_le hr0 habs) rfl
    exact e.symm
  · -- the compact set lies at the heights which the squeeze does not move
    refine hKr.trans fun y hy => ?_
    obtain ⟨c, p, ⟨hp, hpr⟩, rfl⟩ := mem_iUnion.1 hy
    refine mem_iUnion.2 ⟨c, p, hp, ?_⟩
    show χ c (heightMap (heightSqueeze r) p) = χ c p
    congr 1
    exact Prod.ext (heightSqueeze_of_abs_le hr0 (le_of_lt hpr)) rfl
  · exact (hχ.1 c₀).comp_contMDiff (contDiff_boxEmbed _ _ _ _).contMDiff fun x => (hmem x).1
  · intro x y hxy
    exact boxEmbed_injective _ hρ hδ z (hχ.injOn_slotPart c₀ 0
      ⟨(hmem x).1, fun k _ => hzone x k⟩ ⟨(hmem y).1, fun k _ => hzone y k⟩ hxy)
  · intro x
    exact Manifold.Orientation.PreservesAt.comp (hχ.2.1 c₀ _ (hmem x).1).2
      (preservesAt_boxEmbed _ hρ hδ z x)
      (((hχ.1 c₀).mdifferentiableOn (by simp) _ (hmem x).1).mdifferentiableAt
        ((isOpen_chartDomain c₀).mem_nhds (hmem x).1))
      ((contDiff_boxEmbed _ _ _ _).contMDiff.mdifferentiableAt (by simp))
  · intro x hx
    obtain ⟨c, p, hp, hpx⟩ := mem_iUnion.1 hx
    have hp1 := abs_fst_lt_one_of_mem_chartDomain c hp
    have hP : heightMap (heightSqueeze r) p ∈ chartDomain c :=
      mk_mem_chartDomain c hp ((hslt _ hp1).trans hr'1)
    rcases (hχ.2.2.2.2.2.2.1 c c₀ _ _ hP (hmem x).1).1 hpx with
      ⟨-, e⟩ | ⟨x', y', -, -, -, -, q, hq, -, e⟩
    · have e1 : heightSqueeze r p.1 = (boxEmbed a ρ δ z x).1 := congrArg Prod.fst e
      have h1 := hslt _ hp1
      rw [abs_lt] at h1
      linarith [(hb x).1, h1.2]
    · exact hzone x (endSlot y')
        (e ▸ slotRot_mem_bandZone (endSlot y') (stdOverlap_stdFlip_mem _ hq))

/-- **A smaller neighbourhood and a free box.**  Let `κ` be a system of solid tori of the graph
clasper `G` in the neighbourhood `N` covered by an atlas, and let `K` be a compact subset of
`N`.  Then `κ` is a system of solid tori of `G` in a neighbourhood `N'` of `G`, covered by
another atlas, which still contains `K`, and there is a smooth injective map `j` of the model
space `ℝ × ℂ` into the interior of the manifold which preserves orientation and whose image
meets neither `N'` nor `γ`.  The new atlas has the heights of the charts squeezed; the image of
`j` is a box at the heights left free in the chart of a given constituent. -/
theorem GraphClasper.IsSurgeryTube.exists_squeeze {G : GraphClasper o γ} {N : Set M}
    {κ : Fin G.numEdges × Bool → ℝ × ℂ → M} (h : G.IsSurgeryTube N κ) {K : Set M}
    (hK : IsCompact K) (hKN : K ⊆ N)
    (c₀ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes) :
    ∃ (N' : Set M) (j : ℝ × ℂ → M), G.IsSurgeryTube N' κ ∧ K ⊆ N' ∧
      ContMDiff 𝓘(ℝ, ℝ × ℂ) I ∞ j ∧ Function.Injective j ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves
        o j ∧
      (∀ x, j x ∈ I.interior M) ∧ (∀ x, j x ∉ N') ∧ ∀ x, j x ∉ γ := by
  obtain ⟨ends, twist, χ, hχ, rfl, hκ⟩ := h
  have hnorm : ∀ ζ : ℂ, ‖ζ - 1‖ ≤ 2 * (1 / 8 : ℝ) → 3 / 4 ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 5 / 4 := fun ζ hζ => by
    have h1 := norm_sub_norm_le (1 : ℂ) ζ
    have h2 := norm_add_le (ζ - 1) (1 : ℂ)
    rw [norm_one, norm_sub_rev] at h1
    rw [sub_add_cancel, norm_one] at h2
    constructor <;> linarith
  obtain ⟨N', a, ρ, hN', hKN', hmem, hj, hinj, hor, hfree⟩ := hχ.exists_squeeze hκ hK hKN c₀
    (δ := 1 / 8) (by norm_num) (z := 1) fun p h1 h2 => by
      obtain ⟨hlo, hhi⟩ := hnorm _ h2
      have h : p ∈ {q : ℝ × ℂ | |q.1| < 1 ∧ ‖q.2‖ < 3} := ⟨h1, by linarith⟩
      refine ⟨?_, by linarith⟩
      rcases c₀ with l | d | v
      · exact ⟨Or.inl h, by show 2 / 5 < ‖p.2‖; linarith⟩
      · exact Or.inl h
      · exact Or.inl h
  refine ⟨N', _, hN', hKN', hj, hinj, hor, fun x => (hχ.2.1 c₀ _ (hmem x)).1, hfree, fun x => ?_⟩
  rcases c₀ with l | d | v
  · exact hχ.2.2.2.2.2.2.2.1 l _ (hmem x)
  · obtain ⟨F, hF, hFγ⟩ := hχ.2.2.2.2.2.2.2.2.2 d
    intro hγ
    have h1 := hF _ ((hFγ _ (hmem x)).1 hγ)
    linarith [(hnorm _ (norm_boxEmbed_snd_sub_le a ρ (by norm_num : (0 : ℝ) < 1 / 8) 1 x)).1]
  · exact hχ.2.2.2.2.2.2.2.2.1 v _ (hmem x)

/-- A link meets the chart of a disk-leaf which it crosses once in one vertical segment. -/
theorem IsAtlas.exists_axis {nl nd nn ne : ℕ} {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M}
    {node : Fin nn → Set M} {edge : Fin ne → Set M}
    {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
    {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}
    (hχ : IsAtlas o γ leaf diskLeaf node edge ends twist χ) {d : Fin nd} {x : M}
    (hx : diskLeaf d ∩ γ = {x}) :
    ∃ z : ℂ, ‖z‖ < 1 / 2 ∧
      ∀ p ∈ diskLeafDomain, χ (Sum.inr (Sum.inl d)) p ∈ γ ↔ p.2 = z := by
  obtain ⟨F, hF, hFγ⟩ := hχ.2.2.2.2.2.2.2.2.2 d
  have hdisc : ∀ ζ : ℂ, ‖ζ‖ < 1 / 2 → ((0 : ℝ), ζ) ∈ stdDisc := fun ζ hζ =>
    ⟨rfl, by show ‖ζ‖ ≤ 29 / 10; linarith, fun k => by
      have h := (Complex.re_le_norm ((starRingEnd ℂ) (slotDir k) * ζ)).trans_eq
        (by rw [norm_mul, RCLike.norm_conj, norm_slotDir, one_mul])
      show ((starRingEnd ℂ) (slotDir k) * ζ).re ≤ 2
      linarith⟩
  have hval : ∀ ζ ∈ F, χ (Sum.inr (Sum.inl d)) (0, ζ) = x := fun ζ hζ => by
    have hm := hdisc ζ (hF ζ hζ)
    rw [← mem_singleton_iff, ← hx]
    exact ⟨hχ.2.2.2.1 d ▸ mem_image_of_mem _ hm,
      (hFγ _ (stdDisc_subset_diskLeafDomain hm)).2 hζ⟩
  obtain ⟨hxd, hxγ⟩ := hx.symm.subset (mem_singleton x)
  rw [hχ.2.2.2.1 d] at hxd
  obtain ⟨p, hp, rfl⟩ := hxd
  have hpF := (hFγ p (stdDisc_subset_diskLeafDomain hp)).1 hxγ
  refine ⟨p.2, hF _ hpF, fun q hq => (hFγ q hq).trans ⟨fun h => ?_, fun h => h ▸ hpF⟩⟩
  have hz : ∀ ζ ∈ F, ∀ k : Fin 3, ((0 : ℝ), ζ) ∉ bandZone k := fun ζ hζ k =>
    notMem_bandZone_of_norm_lt (by show ‖ζ‖ < 17 / 10; linarith [hF ζ hζ]) k
  have he := hχ.injOn_slotPart (Sum.inr (Sum.inl d)) 0
    ⟨stdDisc_subset_diskLeafDomain (hdisc _ (hF _ h)), fun k _ => hz _ h k⟩
    ⟨stdDisc_subset_diskLeafDomain (hdisc _ (hF _ hpF)), fun k _ => hz _ hpF k⟩
    ((hval _ h).trans (hval _ hpF).symm)
  exact (Prod.ext_iff.1 he).2

/-- **A smaller neighbourhood and a free box around the link.**  If the link crosses a disk-leaf of
the graph clasper once, the box of `Clasper.GraphClasper.IsSurgeryTube.exists_squeeze` can be taken
around a piece of the link, which is the image of the axis of the model space. -/
theorem GraphClasper.IsSurgeryTube.exists_squeeze_axis {G : GraphClasper o γ} {N : Set M}
    {κ : Fin G.numEdges × Bool → ℝ × ℂ → M} (h : G.IsSurgeryTube N κ) {K : Set M}
    (hK : IsCompact K) (hKN : K ⊆ N) {d : Fin G.numDiskLeaves} {y : M}
    (hy : G.diskLeaf d ∩ γ = {y}) :
    ∃ (N' : Set M) (j : ℝ × ℂ → M), G.IsSurgeryTube N' κ ∧ K ⊆ N' ∧
      ContMDiff 𝓘(ℝ, ℝ × ℂ) I ∞ j ∧ Function.Injective j ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves
        o j ∧
      (∀ x, j x ∈ I.interior M) ∧ (∀ x, j x ∉ N') ∧ ∀ x, j x ∈ γ ↔ x ∈ {p : ℝ × ℂ | p.2 = 0} := by
  obtain ⟨ends, twist, χ, hχ, rfl, hκ⟩ := h
  obtain ⟨z, hz, hzγ⟩ := hχ.exists_axis hy
  obtain ⟨N', a, ρ, hN', hKN', hmem, hj, hinj, hor, hfree⟩ := hχ.exists_squeeze hκ hK hKN
    (Sum.inr (Sum.inl d)) (δ := 1 / 2) (by norm_num) (z := z) fun p h1 h2 => by
      have h3 := norm_add_le (p.2 - z) z
      rw [sub_add_cancel] at h3
      exact ⟨Or.inl ⟨h1, by linarith⟩, by linarith⟩
  exact ⟨N', _, hN', hKN', hj, hinj, hor, fun x => (hχ.2.1 _ _ (hmem x)).1, hfree,
    fun x => (hzγ _ (hmem x)).trans (boxEmbed_snd_eq_iff a ρ (by norm_num) z x)⟩

end Clasper
