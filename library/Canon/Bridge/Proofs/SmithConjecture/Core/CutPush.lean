/-
The band of a disc pushed off its axis point into the band of the surface.
-/
import Canon.Bridge.Proofs.SmithConjecture.Core.CutData
import Canon.Other.Proofs.Lemmas.Topology.InverseOn

/-!
# Pushing off the centre of a disc

In the data of a cut the band of the disc is the disc times an interval and the axis is the centre
times the interval.  Sliding the disc along the rays from its centre towards the rim, simultaneously
on all levels, therefore moves the band off the axis into the band of the surface.  It keeps a
neighbourhood of the rim of that band pointwise and never meets the axis.

## Main definitions

* `SmithConjecture.rayGauge`, `rayPush`: the rays of the square from an inner point.
* `SmithConjecture.sideBand`: the band of the surface near the rim of the cut.

## Main results

* `SmithConjecture.IsCutData.exists_push`: the push.
-/

open Set Function Topology Geometry
open scoped Classical

noncomputable section

namespace SmithConjecture

open Canon

section Square

variable {c w : Fin 2 → ℝ} {a : ℝ}

/-- Where a point of the square lies on its ray from the inner point `c`: zero at `c` and one on
the rim. -/
def rayGauge (c w : Fin 2 → ℝ) : ℝ :=
  max (max ((w 0 - c 0) / (1 - c 0)) ((c 0 - w 0) / (1 + c 0)))
    (max ((w 1 - c 1) / (1 - c 1)) ((c 1 - w 1) / (1 + c 1)))

/-- The point moved outwards along its ray from `c` to the place `a` at least. -/
def rayPush (c : Fin 2 → ℝ) (a : ℝ) (w : Fin 2 → ℝ) : Fin 2 → ℝ :=
  c + max 1 (a / rayGauge c w) • (w - c)

/-- The place on a ray is continuous in the point. -/
theorem continuous_rayGauge : Continuous (rayGauge c) := by
  unfold rayGauge
  fun_prop

variable (hc : ∀ i, |c i| < 1)
include hc

/-- The places at most `a` on the rays fill the square shrunk towards `c`. -/
theorem rayGauge_le_iff : rayGauge c w ≤ a ↔
    ∀ i, w i - c i ≤ a * (1 - c i) ∧ c i - w i ≤ a * (1 + c i) := by
  have hpos : ∀ i, 0 < 1 - c i ∧ 0 < 1 + c i := fun i ↦
    ⟨by linarith [(abs_lt.1 (hc i)).2], by linarith [(abs_lt.1 (hc i)).1]⟩
  simp only [rayGauge, max_le_iff, div_le_iff₀ (hpos _).1, div_le_iff₀ (hpos _).2,
    Fin.forall_fin_two]

/-- The square is the set of places at most one. -/
theorem mem_plBall_iff_rayGauge_le : w ∈ plBall 2 ↔ rayGauge c w ≤ 1 := by
  rw [rayGauge_le_iff hc]
  exact forall_congr' fun i ↦ abs_le.trans
    ⟨fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩, fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩⟩

/-- The places are positive off `c`. -/
theorem rayGauge_pos (hw : w ≠ c) : 0 < rayGauge c w := by
  by_contra! h
  refine hw (funext fun i ↦ ?_)
  have := (rayGauge_le_iff hc).1 h i
  linarith [this.1, this.2]

/-- The place one is the rim. -/
theorem rayGauge_eq_one_iff (hw : w ∈ plBall 2) : rayGauge c w = 1 ↔ w ∈ plSphere 1 := by
  have hle := (mem_plBall_iff_rayGauge_le hc).1 hw
  constructor
  · intro h
    refine ⟨hw, ?_⟩
    by_contra! hne
    have hlt : ∀ i, |w i| < 1 := fun i ↦ lt_of_le_of_ne (hw i) (hne i)
    refine h.not_lt ?_
    have hpos : ∀ i, 0 < 1 - c i ∧ 0 < 1 + c i := fun i ↦
      ⟨by linarith [(abs_lt.1 (hc i)).2], by linarith [(abs_lt.1 (hc i)).1]⟩
    simp only [rayGauge, max_lt_iff, div_lt_one (hpos _).1, div_lt_one (hpos _).2]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
      linarith [(abs_lt.1 (hlt 0)).1, (abs_lt.1 (hlt 0)).2, (abs_lt.1 (hlt 1)).1,
        (abs_lt.1 (hlt 1)).2]
  · rintro ⟨-, i, hi⟩
    refine le_antisymm hle ?_
    by_contra! hlt
    have hle' := (rayGauge_le_iff hc).1 (le_refl (rayGauge c w)) i
    have h₁ := (abs_lt.1 (hc i)).1
    have h₂ := (abs_lt.1 (hc i)).2
    rcases (abs_eq zero_le_one).1 hi with e | e <;> nlinarith [hle'.1, hle'.2]

/-- The place of a pushed point. -/
theorem rayGauge_rayPush (hw : w ≠ c) : rayGauge c (rayPush c a w) = max (rayGauge c w) a := by
  have h0 := rayGauge_pos hc hw
  have hm : 0 ≤ max 1 (a / rayGauge c w) := zero_le_one.trans (le_max_left _ _)
  have hscale : ∀ m : ℝ, 0 ≤ m → rayGauge c (c + m • (w - c)) = m * rayGauge c w := fun m hm ↦ by
    simp only [rayGauge, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      mul_max_of_nonneg _ _ hm, ← mul_div_assoc]
    ring_nf
  rw [rayPush, hscale _ hm, max_mul_of_nonneg _ _ h0.le, one_mul, div_mul_cancel₀ _ h0.ne']

/-- A point at the place `a` or beyond is not moved. -/
theorem rayPush_eq_self (hw : w ≠ c) (ha : a ≤ rayGauge c w) : rayPush c a w = w := by
  rw [rayPush, max_eq_left ((div_le_one (rayGauge_pos hc hw)).2 ha), one_smul,
    add_sub_cancel]

/-- A pushed point stays in the square, off `c`. -/
theorem rayPush_mem (hw : w ≠ c) (hwb : w ∈ plBall 2) (ha : a ≤ 1) :
    rayPush c a w ∈ plBall 2 ∧ rayPush c a w ≠ c := by
  refine ⟨(mem_plBall_iff_rayGauge_le hc).2 ?_, fun e ↦ ?_⟩
  · rw [rayGauge_rayPush hc hw]
    exact max_le ((mem_plBall_iff_rayGauge_le hc).1 hwb) ha
  · have h := rayGauge_rayPush hc (a := a) hw
    rw [e] at h
    have h0 : rayGauge c c = 0 := by simp [rayGauge]
    linarith [rayGauge_pos hc hw, le_max_left (rayGauge c w) a]

/-- The push is continuous in the place and the point off `c`. -/
theorem continuousOn_rayPush :
    ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) ↦ rayPush c z.1 z.2) (univ ×ˢ {c}ᶜ) := by
  exact continuousOn_const.add ((continuousOn_const.sup (continuousOn_fst.div
    (continuous_rayGauge.comp continuous_snd).continuousOn fun z hz ↦
      (rayGauge_pos hc hz.2).ne')).smul (continuousOn_snd.sub continuousOn_const))

end Square

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The points of `W` in the band of `S` with value within `δ` of `t`. -/
def sideBand (K : SimplicialComplex ℝ E) (P : E → ℝ) (η t δ : ℝ) (S W : Set E) : Set E :=
  {y | y ∈ W ∧ y ∈ levelBand K P η S ∧ |vertexMap K P y - t| ≤ δ}

variable [FiniteDimensional ℝ E] {K : SimplicialComplex ℝ E} {P : E → ℝ} {S : Set E} {η : ℝ}

/-- The band of an open piece of the level zero is open in the space. -/
theorem exists_isOpen_levelBand (hK : K.faces.Finite) (hP : ∀ s ∈ K.faces, ∀ v ∈ s, η ≤ |P v|)
    (hS : ∃ U, IsOpen U ∧ S = U ∩ {y | y ∈ K.space ∧ vertexMap K P y = 0}) :
    ∃ O, IsOpen O ∧ levelBand K P η S = O ∩ K.space := by
  obtain ⟨U, hU, hSU⟩ := hS
  set D := {x | x ∈ K.space ∧ |vertexMap K P x| < η}
  have hk := (isPiecewiseAffineOn_vertexMap hK P).1
  obtain ⟨O₁, hO₁, hO₁eq⟩ := continuousOn_iff'.1
    ((continuousOn_levelFlow hP hK).comp
      ((continuous_id.prodMk continuous_const).continuousOn (s := D)) fun x hx ↦ ⟨hx, trivial⟩ :
      ContinuousOn (fun x ↦ levelFlow K P x 0) D) U hU
  obtain ⟨O₂, hO₂, hO₂eq⟩ := continuousOn_iff'.1 hk.abs (Iio η) isOpen_Iio
  refine ⟨O₁ ∩ O₂, hO₁.inter hO₂, Subset.antisymm (fun x hx ↦ ⟨⟨?_, ?_⟩, hx.1⟩) ?_⟩
  · exact (hO₁eq.subset ⟨(hSU.subset hx.2.2).1, hx.1, hx.2.1⟩).1
  · exact (hO₂eq.subset ⟨hx.2.1, hx.1⟩).1
  · rintro x ⟨⟨h₁, h₂⟩, hxK⟩
    have hlt : |vertexMap K P x| < η := (hO₂eq.superset ⟨h₂, hxK⟩).1
    have h0 : |(0 : ℝ)| < η := by simpa using (abs_nonneg _).trans_lt hlt
    exact ⟨hxK, hlt, hSU.superset ⟨(hO₁eq.superset ⟨h₁, hxK, hlt⟩).1,
      levelFlow_mem hP hxK hlt h0, (levelFlow_spec hP hxK hlt h0).2.1⟩⟩

namespace IsCutData

variable {g : E ≃L[ℝ] E} {p : ℕ} {r t : ℝ} {K₂ L₂ : SimplicialComplex ℝ E} {h : E → ℝ}
  {j : (Fin 2 → ℝ) → E} {q : E} {η₂ r₂ : ℝ}
  (hC : IsCutData K g p P S η r t K₂ L₂ h j q η₂ r₂)
include hC

/-- The side band is compact within the width of the band. -/
theorem isCompact_sideBand {δ : ℝ} (hδη : r + δ < η) :
    IsCompact (sideBand K P η t δ S L₂.space) := by
  have hc := (isCompact_levelBand hC.le_abs hC.surface.polyhedron.finite hC.surface.isCompact
    (fun _ hy ↦ hC.mem_level hy) hδη).1
  set N := {x | x ∈ K.space ∧ |vertexMap K P x| ≤ r + δ ∧ levelFlow K P x 0 ∈ S}
  have heq : sideBand K P η t δ S L₂.space =
      (N ∩ L₂.space) ∩ {y | |vertexMap K P y - t| ≤ δ} := by
    ext y
    refine ⟨fun hy ↦ ⟨⟨⟨hy.2.1.1, ?_, hy.2.1.2.2⟩, hy.1⟩, hy.2.2⟩,
      fun hy ↦ ⟨hy.1.2, ⟨hy.1.1.1, hy.1.1.2.1.trans_lt hδη, hy.1.1.2.2⟩, hy.2⟩⟩
    have h1 := abs_sub_abs_le_abs_sub (vertexMap K P y) t
    rw [hC.abs_side] at h1
    linarith [show |vertexMap K P y - t| ≤ δ from hy.2.2]
  rw [heq]
  refine (hc.inter_right ?_).of_isClosed_subset ?_ inter_subset_left
  · exact (hC.finite₂.isCompact_biUnion fun s _ ↦
      s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
  · exact ((((isPiecewiseAffineOn_vertexMap hC.surface.polyhedron.finite P).1.mono
      fun y hy ↦ hy.1.1).sub continuousOn_const).abs.preimage_isClosed_of_isClosed
      (hc.inter_right (hC.finite₂.isCompact_biUnion fun s _ ↦
        s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed).isClosed isClosed_Iic)

omit [FiniteDimensional ℝ E] in
/-- A point of the disc slid to a level is in the band of the disc and slides back. -/
theorem levelFlow_mem_disc_band {s : ℝ} (hs : |s| < η₂) {z : E} (hz : z ∈ j '' plBall 2) :
    levelFlow L₂ h z s ∈ levelBand L₂ h η₂ (j '' plBall 2) ∧
      vertexMap L₂ h (levelFlow L₂ h z s) = s ∧ levelFlow L₂ h (levelFlow L₂ h z s) 0 = z :=
  levelFlow_spec_level hC.le_abs₂ (fun _ hy ↦ hC.mem_level₂ hy) hs hz

/-- **The push off the centre.** The closed band of the disc and a narrow side band are moved off
the axis into the side band of width `δ₂`. -/
theorem exists_push {r₃ δ₂ : ℝ} (hr₃η : r₃ < η₂) (hδ₂ : 0 < δ₂)
    (hδη : r + δ₂ < η) :
    ∃ δ, 0 < δ ∧ δ ≤ δ₂ ∧ ∃ H : ℝ × E → E,
      ContinuousOn H (Icc 0 1 ×ˢ ((sideBand K P η t δ S L₂.space ∪
        closedBand L₂ h η₂ r₃ (j '' plBall 2)) \ axis K.space g)) ∧
      ∀ y ∈ (sideBand K P η t δ S L₂.space ∪
          closedBand L₂ h η₂ r₃ (j '' plBall 2)) \ axis K.space g,
        H (0, y) = y ∧ H (1, y) ∈ sideBand K P η t δ₂ S L₂.space \ axis K.space g ∧
        ∀ u ∈ Icc (0 : ℝ) 1, H (u, y) ∈ (sideBand K P η t δ₂ S L₂.space ∪
          closedBand L₂ h η₂ r₃ (j '' plBall 2)) \ axis K.space g := by
  set D := j '' plBall 2 with hDdef
  set Q := closedBand L₂ h η₂ r₃ D
  set A := axis K.space g
  set k := vertexMap K P
  set k₂ := vertexMap L₂ h
  have hjc := hC.disc.isPiecewiseAffineOn.1
  set inv := Function.invFunOn j (plBall 2)
  have hinvc : ContinuousOn inv D :=
    Canon.continuousOn_invFunOn (isCompact_plBall 2) hjc hC.disc.injOn
  have hinvm : ∀ z ∈ D, inv z ∈ plBall 2 ∧ j (inv z) = z := fun z hz ↦
    ⟨Function.invFunOn_mem hz, Function.invFunOn_eq hz⟩
  -- the centre in the square
  obtain ⟨c, hcb, hjq⟩ := hC.centre_spec.1
  have hc : ∀ i, |c i| < 1 := fun i ↦ lt_of_le_of_ne (hcb i) fun e ↦
    hC.not_mem_rim ⟨c, ⟨hcb, i, e⟩, hjq⟩
  have hη₂ : ∀ {s : ℝ}, s ∈ Icc (-r₃) r₃ → |s| < η₂ := fun hs ↦
    (abs_le.2 hs).trans_lt hr₃η
  -- the band in the coordinates of the square and the level
  let F : (Fin 2 → ℝ) × ℝ → E := fun z ↦ levelFlow L₂ h (j z.1) z.2
  have hFc : ContinuousOn F (plBall 2 ×ˢ Icc (-r₃) r₃) := by
    refine (continuousOn_levelFlow hC.le_abs₂ hC.finite₂).comp
      ((hjc.comp continuousOn_fst fun z hz ↦ hz.1).prodMk continuousOn_snd) fun z hz ↦ ?_
    obtain ⟨h₁, h₂⟩ := hC.mem_level₂ (mem_image_of_mem j hz.1)
    exact ⟨⟨h₁, show |k₂ (j z.1)| < η₂ by
      rw [show k₂ (j z.1) = 0 from h₂, abs_zero]; exact hC.eta₂_pos⟩, trivial⟩
  have hFspec : ∀ {w : Fin 2 → ℝ}, w ∈ plBall 2 → ∀ {s : ℝ}, s ∈ Icc (-r₃) r₃ →
      F (w, s) ∈ Q ∧ k₂ (F (w, s)) = s ∧ levelFlow L₂ h (F (w, s)) 0 = j w := by
    intro w hw s hs
    obtain ⟨h₁, h₂, h₃⟩ := hC.levelFlow_mem_disc_band (hη₂ hs) (mem_image_of_mem j hw)
    exact ⟨⟨h₁, (congrArg abs h₂).le.trans (abs_le.2 hs)⟩, h₂, h₃⟩
  have hrimF : ∀ {w : Fin 2 → ℝ}, w ∈ plBall 2 → ∀ {s : ℝ}, s ∈ Icc (-r₃) r₃ →
      (F (w, s) ∈ bandRim K P η t S ↔ w ∈ plSphere 1) := by
    intro w hw s hs
    have hz := hC.levelFlow_mem_disc_band (s := 0) (by simpa using hC.eta₂_pos)
      (mem_image_of_mem j hw)
    have hzb : j w ∈ levelBand L₂ h η₂ D := by
      have := hz.1
      rwa [← (hC.mem_level₂ (mem_image_of_mem j hw)).2, levelFlow_self] at this
    show levelFlow L₂ h (j w) s ∈ _ ↔ _
    rw [hC.levelFlow_mem_rim_iff hzb (hη₂ hs)]
    refine ⟨fun hr ↦ ?_, fun hws ↦ hC.disc.rim_subset (mem_image_of_mem j hws)⟩
    obtain ⟨w', hw', e⟩ := hC.disc.inter_plBoundary.subset
      ⟨mem_image_of_mem j hw, hC.rim_subset_plBoundary hr⟩
    rwa [hC.disc.injOn (plSphere_subset_plBall 1 hw') hw e] at hw'
  -- near the rim all levels are in the side band
  have hWc : IsClosed L₂.space := (hC.finite₂.isCompact_biUnion fun s _ ↦
    s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hk : ContinuousOn k K.space :=
    (isPiecewiseAffineOn_vertexMap hC.surface.polyhedron.finite P).1
  obtain ⟨O, hO, hOeq⟩ := exists_isOpen_levelBand hC.surface.polyhedron.finite hC.le_abs
    hC.surface.exists_isOpen
  set far := L₂.space \ O ∪ L₂.space ∩ {y | δ₂ ≤ |k y - t|} with hfar
  have hfarc : IsClosed far := by
    refine (hWc.sdiff hO).union ?_
    exact ((hk.mono hC.space_subset).sub continuousOn_const).abs.preimage_isClosed_of_isClosed
      hWc isClosed_Ici
  set dom := plBall 2 ×ˢ Icc (-r₃) r₃
  have hdom : IsCompact dom := (isCompact_plBall 2).prod isCompact_Icc
  set bad := dom ∩ F ⁻¹' far
  have hbad : IsCompact bad :=
    hdom.of_isClosed_subset (hFc.preimage_isClosed_of_isClosed hdom.isClosed hfarc)
      inter_subset_left
  have hbad1 : ∀ z ∈ bad, rayGauge c z.1 < 1 := by
    rintro ⟨w, s⟩ ⟨⟨hw, hs⟩, hz⟩
    refine lt_of_le_of_ne ((mem_plBall_iff_rayGauge_le hc).1 hw) fun e ↦ ?_
    have hr := (hrimF hw hs).2 ((rayGauge_eq_one_iff hc hw).1 e)
    rcases hz with hz | hz
    · exact hz.2 (hOeq.subset hr.1).1
    · have h0 : δ₂ ≤ |k (F (w, s)) - t| := hz.2
      rw [show k (F (w, s)) = t from hr.2, sub_self, abs_zero] at h0
      linarith
  obtain ⟨l, hl0, hl1, hl⟩ : ∃ l : ℝ, 0 < l ∧ l < 1 ∧ ∀ z ∈ bad, rayGauge c z.1 < l := by
    rcases bad.eq_empty_or_nonempty with he | hne
    · exact ⟨1 / 2, by norm_num, by norm_num, by simp [he]⟩
    obtain ⟨z₀, hz₀, hmax⟩ := hbad.exists_isMaxOn hne
      (continuous_rayGauge.comp continuous_fst).continuousOn
    obtain ⟨l, hl, hl1⟩ := exists_between (max_lt one_pos (hbad1 z₀ hz₀) : max 0 _ < (1 : ℝ))
    exact ⟨l, (le_max_left _ _).trans_lt hl, hl1,
      fun z hz ↦ (hmax hz).trans_lt ((le_max_right _ _).trans_lt hl)⟩
  -- the part of the band away from the rim misses a narrow side band
  set mid := F '' (dom ∩ {z | rayGauge c z.1 ≤ l}) ∩ sideBand K P η t δ₂ S L₂.space
  have hmid : IsCompact mid := ((hdom.inter_right (isClosed_le
    (continuous_rayGauge.comp continuous_fst) continuous_const)).image_of_continuousOn
      (hFc.mono inter_subset_left)).inter_right (hC.isCompact_sideBand hδη).isClosed
  have hmid0 : ∀ y ∈ mid, 0 < |k y - t| := by
    rintro _ ⟨⟨⟨w, s⟩, ⟨⟨hw, hs⟩, hwl⟩, rfl⟩, hy⟩
    refine abs_pos.2 fun e ↦ ?_
    have hsph := (hrimF hw hs).1 ⟨hy.2.1, sub_eq_zero.1 e⟩
    have := (rayGauge_eq_one_iff hc hw).2 hsph
    linarith [show rayGauge c w ≤ l from hwl]
  obtain ⟨δ, hδ0, hδle, hδ⟩ : ∃ δ, 0 < δ ∧ δ ≤ δ₂ ∧ ∀ y ∈ mid, δ < |k y - t| := by
    rcases mid.eq_empty_or_nonempty with he | hne
    · exact ⟨δ₂, hδ₂, le_rfl, by simp [he]⟩
    obtain ⟨y₀, hy₀, hmin⟩ := hmid.exists_isMinOn hne
      (((hk.mono fun y hy ↦ hC.space_subset hy.2.1).sub continuousOn_const).abs)
    obtain ⟨δ, hδ0, hδ⟩ := exists_between (lt_min hδ₂ (hmid0 y₀ hy₀))
    exact ⟨δ, hδ0, (hδ.trans_le (min_le_left _ _)).le,
      fun y hy ↦ (hδ.trans_le (min_le_right _ _)).trans_le (hmin hy)⟩
  -- coordinates of a point of the band
  let coord : E → Fin 2 → ℝ := fun y ↦ inv (levelFlow L₂ h y 0)
  have hcoord : ∀ y ∈ Q, coord y ∈ plBall 2 ∧ k₂ y ∈ Icc (-r₃) r₃ ∧ F (coord y, k₂ y) = y := by
    intro y hy
    obtain ⟨hm, he⟩ := hinvm _ hy.1.2.2
    refine ⟨hm, abs_le.1 hy.2, ?_⟩
    show levelFlow L₂ h (j (coord y)) (k₂ y) = y
    rw [he]
    exact levelFlow_zero_levelFlow hC.le_abs₂ hy.1
  have hoff : ∀ y ∈ Q, y ∉ A → coord y ≠ c := fun y hy hyA e ↦ hyA
    ⟨hC.space_subset hy.1.1, (hC.apply_eq_iff_levelFlow_eq hy.1).2 (by
      rw [← (hinvm _ hy.1.2.2).2, show inv (levelFlow L₂ h y 0) = c from e, hjq])⟩
  have hkeep : ∀ y ∈ Q, y ∈ sideBand K P η t δ S L₂.space → l < rayGauge c (coord y) := by
    intro y hy hys
    obtain ⟨hw, hs, e⟩ := hcoord y hy
    by_contra! hle
    exact (hδ y ⟨⟨(coord y, k₂ y), ⟨⟨hw, hs⟩, hle⟩, e⟩, hys.1, hys.2.1, hys.2.2.trans hδle⟩).not_ge
      hys.2.2
  let H : ℝ × E → E := fun z ↦
    if z.2 ∈ Q then F (rayPush c (z.1 * l) (coord z.2), k₂ z.2) else z.2
  have hul : ∀ {u : ℝ}, u ∈ Icc (0 : ℝ) 1 → u * l ≤ l := fun hu ↦
    mul_le_of_le_one_left hl0.le hu.2
  set X := (sideBand K P η t δ S L₂.space ∪ Q) \ A
  have hside : ∀ {u : ℝ}, u ∈ Icc (0 : ℝ) 1 → ∀ y ∈ X, y ∈ sideBand K P η t δ S L₂.space →
      H (u, y) = y := by
    intro u hu y hy hys
    by_cases hyQ : y ∈ Q
    · simp only [H, if_pos hyQ]
      rw [rayPush_eq_self hc (hoff y hyQ hy.2) ((hul hu).trans (hkeep y hyQ hys).le)]
      exact (hcoord y hyQ).2.2
    · simp only [H, if_neg hyQ]
  refine ⟨δ, hδ0, hδle, H, ?_, fun y hy ↦ ?_⟩
  · -- continuity on the two closed parts
    have hQc : IsClosed Q := (isCompact_closedBand hC.finite₂ hC.le_abs₂
      (fun _ hy ↦ hC.mem_level₂ hy) hC.isCompact_disc hr₃η).isClosed
    have hSc := (hC.isCompact_sideBand (δ := δ) (by linarith)).isClosed
    have hcoordc : ContinuousOn coord Q := hinvc.comp
      ((continuousOn_levelFlow hC.le_abs₂ hC.finite₂).comp
        (continuous_id.prodMk continuous_const).continuousOn
        fun y hy ↦ ⟨⟨hy.1.1, hy.1.2.1⟩, trivial⟩) fun y hy ↦ hy.1.2.2
    have h₁ : ContinuousOn H (Icc 0 1 ×ˢ (X ∩ Q)) := by
      refine (hFc.comp (((continuousOn_rayPush hc).comp ((continuousOn_fst.mul
        continuousOn_const).prodMk (hcoordc.comp continuousOn_snd fun z hz ↦ hz.2.2))
          fun z hz ↦ ⟨trivial, hoff z.2 hz.2.2 hz.2.1.2⟩).prodMk
        (((isPiecewiseAffineOn_vertexMap hC.finite₂ h).1).comp continuousOn_snd
          fun z hz ↦ hz.2.2.1.1)) fun z hz ↦ ?_).congr fun z hz ↦ by
        simp only [H, if_pos hz.2.2]; rfl
      refine ⟨(rayPush_mem hc (hoff z.2 hz.2.2 hz.2.1.2) (hcoord z.2 hz.2.2).1
        ((hul hz.1).trans hl1.le)).1, (hcoord z.2 hz.2.2).2.1⟩
    have h₂ : ContinuousOn H (Icc 0 1 ×ˢ (X ∩ sideBand K P η t δ S L₂.space)) :=
      continuousOn_snd.congr fun z hz ↦ hside hz.1 z.2 hz.2.1 hz.2.2
    intro z hz
    have hX : Icc (0 : ℝ) 1 ×ˢ X = Icc 0 1 ×ˢ (X ∩ Q) ∪
        Icc 0 1 ×ˢ (X ∩ sideBand K P η t δ S L₂.space) := by
      rw [← prod_union, ← inter_union_distrib_left, union_comm Q, inter_eq_left.2 sdiff_subset]
    rw [hX]
    refine ContinuousWithinAt.union ?_ ?_
    · by_cases hzQ : z.2 ∈ Q
      · exact h₁ z ⟨hz.1, hz.2, hzQ⟩
      · exact continuousWithinAt_of_notMem_closure fun hm ↦ hzQ
          ((closure_minimal (fun w hw ↦ hw.2.2) (hQc.preimage continuous_snd)) hm)
    · by_cases hzS : z.2 ∈ sideBand K P η t δ S L₂.space
      · exact h₂ z ⟨hz.1, hz.2, hzS⟩
      · exact continuousWithinAt_of_notMem_closure fun hm ↦ hzS
          ((closure_minimal (fun w hw ↦ hw.2.2) (hSc.preimage continuous_snd)) hm)
  · by_cases hys : y ∈ sideBand K P η t δ S L₂.space
    · have hys' : y ∈ sideBand K P η t δ₂ S L₂.space :=
        ⟨hys.1, hys.2.1, hys.2.2.trans hδle⟩
      refine ⟨hside ⟨le_rfl, zero_le_one⟩ y hy hys, ?_, fun u hu ↦ ?_⟩
      · rw [hside ⟨zero_le_one, le_rfl⟩ y hy hys]
        exact ⟨hys', hy.2⟩
      · rw [hside hu y hy hys]
        exact ⟨.inl hys', hy.2⟩
    · have hyQ : y ∈ Q := hy.1.resolve_left hys
      obtain ⟨hw, hs, he⟩ := hcoord y hyQ
      have hne := hoff y hyQ hy.2
      have hoffA : ∀ {u : ℝ}, u ∈ Icc (0 : ℝ) 1 → H (u, y) ∈ Q \ A := by
        intro u hu
        simp only [H, if_pos hyQ]
        obtain ⟨hwp, hwc⟩ := rayPush_mem hc (a := u * l) hne hw ((hul hu).trans hl1.le)
        obtain ⟨h₁, -, h₃⟩ := hFspec hwp hs
        refine ⟨h₁, fun hA ↦ hwc ?_⟩
        have e := (hC.apply_eq_iff_levelFlow_eq h₁.1).1 hA.2
        rw [h₃, ← hjq] at e
        exact hC.disc.injOn hwp hcb e
      refine ⟨?_, ?_, fun u hu ↦ ⟨.inr (hoffA hu).1, (hoffA hu).2⟩⟩
      · simp only [H, if_pos hyQ, zero_mul]
        rw [rayPush_eq_self hc hne (rayGauge_pos hc hne).le]
        exact he
      · have hm := hoffA (u := 1) ⟨zero_le_one, le_rfl⟩
        refine ⟨⟨hm.1.1.1, ?_⟩, hm.2⟩
        simp only [H, if_pos hyQ, one_mul] at hm ⊢
        set w' := rayPush c l (coord y)
        have hw' : w' ∈ plBall 2 := (rayPush_mem hc hne hw hl1.le).1
        have hl' : l ≤ rayGauge c w' := (rayGauge_rayPush hc hne).symm ▸ le_max_right _ _
        have hnb : F (w', k₂ y) ∉ far := fun hf ↦ (hl _ ⟨⟨hw', hs⟩, hf⟩).not_ge hl'
        rw [hfar, mem_union, not_or] at hnb
        refine ⟨hOeq.superset ⟨not_not.1 fun hn ↦ hnb.1 ⟨hm.1.1.1, hn⟩,
          hC.space_subset hm.1.1.1⟩, ?_⟩
        exact (not_le.1 fun hle ↦ hnb.2 ⟨hm.1.1.1, hle⟩).le

end IsCutData

end SmithConjecture
