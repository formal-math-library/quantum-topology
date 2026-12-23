/-
The region over a cut sheet squashed onto the region over the sheet.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Squash.Ball
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Squash.Lens

/-!
# The squash of a cut region

Let `Y` be the sheet `X` cut along an interval.  The region `t² ≤ h'` over `Y` is mapped onto the
region `t² ≤ h` over `X`: over the rest away from the band `|z| < c` the fibres are scaled by the
square root of the ratio of the two equations, and the lenses over the half-discs are squashed in
ball coordinates.  The map is onto and identifies exactly the two hemispheres over the half-discs
by the reflection `z ↦ -z`.

## Main definitions

* `DefectTQFT.FRS.IntervalCut.IsSquashData`: the choices.
* `DefectTQFT.FRS.IntervalCut.squashRegion`: the map.

## Main results

* `DefectTQFT.FRS.IntervalCut.exists_isSquashData`: choices exist.
* `DefectTQFT.FRS.IntervalCut.IsSquashData.squashRegion_eq_iff`: the fibres.
* `DefectTQFT.FRS.IntervalCut.IsSquashData.surjOn_squashRegion`: it is onto.
-/

open CategoryTheory MonoidalCategory MonObj Set Filter Function
open DefectTQFT.FlatDisc
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

/-- The heights of the half-disc on the side `b`. -/
def capHeights (r : ℝ) (b : Bool) : Set ℝ :=
  {z | -r < side b * z}

/-- The heights of the strip. -/
def stripHeights (r : ℝ) : Set ℝ :=
  {z | |z| < r}

/-- The strip `|y| ≤ c` of the disc. -/
def closedBand (c : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ unitDisc | |p.2| ≤ c}

theorem side_mul_not (b : Bool) (x : ℝ) : side (!b) * x = -(side b * x) := by
  cases b <;> simp [side]

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X : WorldSheet k A} {f : ℝ × ℝ → X.carrier} {r : ℝ} {M N : Mod C A}
  {U U' : C} {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'}

/-- A closed band inside the strip has a closed image. -/
theorem IsIntervalCollar.isClosed_band (hf : IsIntervalCollar X f r M N) {c : ℝ} (hc : c < r) :
    IsClosed (f '' closedBand c) := by
  have hsub : closedBand c ⊆ discStrip r := fun p hp => ⟨hp.1, hp.2.trans_lt hc⟩
  have hcpt : IsCompact (closedBand c) := by
    refine Metric.isCompact_of_isClosed_isBounded ?_
      ((Metric.isBounded_closedBall (x := (0 : ℝ × ℝ)) (r := 1)).subset fun p hp => ?_)
    · exact IsClosed.inter (isClosed_le (by fun_prop) continuous_const)
        (isClosed_le (f := fun p : ℝ × ℝ => |p.2|) (by fun_prop) continuous_const)
    · have h1 : p.1 ^ 2 + p.2 ^ 2 ≤ 1 := hp.1
      simp only [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs, sup_le_iff]
      refine ⟨?_, ?_⟩ <;> rw [← sq_le_one_iff_abs_le_one] <;> nlinarith
  exact (hcpt.image_of_continuousOn (hf.contMDiffOn.continuousOn.mono hsub)).isClosed

namespace IntervalCut

variable (Y : IntervalCut X f r M N U U' ψ ψ')

/-- The choices for squashing: a profile of width below that of the collar, the factors of the
two equations over the strip and the half-discs, and their ratio over the rest. -/
structure IsSquashData (h : X.carrier → ℝ) (h' : Y.sheet.carrier → ℝ) (c : ℝ) (S : ℝ → ℝ)
    (κ : Carrier → ℝ) (κ' : Bool → Carrier → ℝ) (m : X.carrier → ℝ) : Prop where
  collar : IsIntervalCollar X f r M N
  defining : IsBoundaryDefining h
  defining' : IsBoundaryDefining h'
  lt_width : c < r
  profile : IsSquashProfile c S
  strip : IsLensChart h (f ∘ flatCoord) κ (stripHeights r)
  cap : ∀ b, IsLensChart h' (Y.cap b ∘ flatCoord) (κ' b) (capHeights r b)
  ratio_smooth : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ m (f '' chord)ᶜ
  ratio : ∀ x ∉ f '' chord, 0 < m x ∧ h x = m x * h' (Y.rest x)

/-- The inverse of the rest. -/
def restInv : Y.sheet.carrier → X.carrier :=
  haveI : Nonempty X.carrier := ⟨f 0⟩
  invFunOn Y.rest (f '' chord)ᶜ

/-- It is inverse to the rest. -/
theorem restInv_rest {x : X.carrier} (hx : x ∉ f '' chord) : Y.restInv (Y.rest x) = x :=
  haveI : Nonempty X.carrier := ⟨f 0⟩
  Y.rest_injOn.leftInvOn_invFunOn hx

open Classical in
/-- **The squash of the region over the cut sheet.** -/
def squashRegion (S : ℝ → ℝ) (κ : Carrier → ℝ) (κ' : Bool → Carrier → ℝ) (m : X.carrier → ℝ)
    (w : Y.sheet.carrier × ℝ) : X.carrier × ℝ :=
  if h : ∃ b, w.1 ∈ (Y.cap b ∘ flatCoord) '' heightPart (capHeights r b) then
    lensPoint (f ∘ flatCoord) κ (ballSquash S h.choose
      (lensCoord (Y.cap h.choose ∘ flatCoord) (κ' h.choose) (capHeights r h.choose) w))
  else
    (Y.restInv w.1, w.2 * Real.sqrt (m (Y.restInv w.1)))

/-- **Choices exist for every positive width below that of the collar**, with a profile that is
affine of slope `3 c / 4` on `[0, 1]`. -/
theorem exists_isSquashData (hf : IsIntervalCollar X f r M N) {h : X.carrier → ℝ}
    (hh : IsBoundaryDefining h) {h' : Y.sheet.carrier → ℝ} (hh' : IsBoundaryDefining h') {c : ℝ}
    (hc : 0 < c) (hcr : c < r) : ∃ S κ κ' m, Y.IsSquashData h h' c S κ κ' m ∧
      ∀ s ∈ Icc (0 : ℝ) 1, S s = 3 * c / 4 * (s - 1) := by
  obtain ⟨S, hS, hlin⟩ := exists_squashProfile_linear (c := c) ⟨hc, hcr.trans hf.width.2⟩
  obtain ⟨κ, hκ, hκh⟩ := hf.exists_stripFactor hh
  choose κ' hκ' hκh' using fun b => Y.exists_capFactor hh' b
  have hopen : IsOpen (f '' chord)ᶜ := hf.isClosed_interval.isOpen_compl
  have hbd : ∀ x ∈ (f '' chord)ᶜ, h' (Y.rest x) = 0 ↔ x ∈ (𝓡∂ 2).boundary X.carrier := fun x hx =>
    (hh'.eq_zero_iff _).trans (Y.rest_smooth x hx).2.2
  obtain ⟨m, hm, hmh⟩ := Manifold.HalfSpace.exists_contMDiffOn_pos_eq_mul hopen
    (h := h' ∘ Y.rest) (h' := h)
    (fun x hx => (hh'.contMDiff.contMDiffAt.comp x (Y.rest_smooth x hx).1).contMDiffWithinAt)
    (fun x _ => hh'.nonneg _) hbd (fun x hx hb h0 => by
      refine hh'.mfderiv_ne_zero _ ((Y.rest_smooth x hx).2.2.2 hb) ?_
      have hl := Y.isLocalDiffeomorphAt_rest hf hx
      ext v
      obtain ⟨a, rfl⟩ := (hl.bijective_mfderiv (by simp)).2 v
      rw [← mfderiv_comp_apply x (hh'.contMDiff.mdifferentiableAt (by simp))
        (hl.mdifferentiableAt (by simp)), h0]
      rfl)
    hh.contMDiff.contMDiffOn (fun x _ => hh.nonneg x) (fun x _ => hh.eq_zero_iff x)
    (fun x _ => hh.mfderiv_ne_zero x)
  refine ⟨S, κ, κ', m, ⟨hf, hh, hh', hcr, hS,
    ⟨isOpen_lt continuous_abs continuous_const, fun x hx => (hf.spec hx).1,
      fun x hx y hy e => flatCoord_injective
        (hf.injOn ⟨flatCoord_mem x, hx⟩ ⟨flatCoord_mem y, hy⟩ e), hκ, hκh⟩,
    fun b => ⟨isOpen_lt continuous_const (continuous_const.mul continuous_id),
      fun x hx => flatPt_flatCoord x ▸ Y.isLocalDiffeomorphAt_cap b ⟨flatCoord_mem x, hx⟩,
      fun x hx y hy e => flatCoord_injective
        (Y.cap_injective b b _ _ ⟨flatCoord_mem x, hx⟩ ⟨flatCoord_mem y, hy⟩ e).2,
      hκ' b, hκh' b⟩, hm, hmh⟩, hlin⟩

/-- The point of the cut sheet under a half-disc is under no other. -/
theorem eq_of_mem_image_cap {b b' : Bool} {s : Y.sheet.carrier}
    (h : s ∈ (Y.cap b ∘ flatCoord) '' heightPart (capHeights r b))
    (h' : s ∈ (Y.cap b' ∘ flatCoord) '' heightPart (capHeights r b')) : b = b' := by
  obtain ⟨x, hx, rfl⟩ := h
  obtain ⟨y, hy, e⟩ := h'
  exact (Y.cap_injective b' b _ _ ⟨flatCoord_mem y, hy⟩ ⟨flatCoord_mem x, hx⟩ e).1.symm

/-- The rest over the strip lies under a half-disc. -/
theorem rest_mem_image_cap {x : X.carrier} (hx : x ∉ f '' chord) (hs : x ∈ f '' discStrip r) :
    ∃ b, Y.rest x ∈ (Y.cap b ∘ flatCoord) '' heightPart (capHeights r b) := by
  obtain ⟨p, hp, rfl⟩ := hs
  have hne : p.2 ≠ 0 := fun h => hx ⟨p, ⟨hp.1, h⟩, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, side b * p.2 < 0 := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨true, by simpa [side] using h⟩
    · exact ⟨false, by simpa [side] using h⟩
  have hlow : -r < side b * p.2 := by
    have h := abs_lt.1 hp.2
    cases b <;> simp [side] <;> linarith
  refine ⟨b, flatPt p, ?_, ?_⟩
  · show -r < side b * (flatCoord (flatPt p)).2
    rw [flatCoord_flatPt hp.1]
    exact hlow
  · show Y.cap b (flatCoord (flatPt p)) = _
    rw [flatCoord_flatPt hp.1]
    exact ((Y.overlap _ hx b p ⟨hp.1, hlow⟩).2 ⟨hb, rfl⟩).symm

/-- The map off the half-discs. -/
theorem squashRegion_of_notMem {S : ℝ → ℝ} {κ : Carrier → ℝ} {κ' : Bool → Carrier → ℝ}
    {m : X.carrier → ℝ} {x : X.carrier} (hx : x ∉ f '' chord)
    (hs : x ∉ f '' discStrip r) (t : ℝ) :
    Y.squashRegion S κ κ' m (Y.rest x, t) = (x, t * Real.sqrt (m x)) := by
  rw [squashRegion, dif_neg]
  · rw [Y.restInv_rest hx]
  · rintro ⟨b, y, hy, e⟩
    obtain ⟨hside, rfl⟩ := (Y.overlap x hx b _ ⟨flatCoord_mem y, hy⟩).1 e.symm
    refine hs ⟨_, ⟨flatCoord_mem y, ?_⟩, rfl⟩
    have hy' : -r < side b * (flatCoord y).2 := hy
    rw [abs_lt]
    cases b <;> simp [side] at hy' hside <;> constructor <;> linarith

namespace IsSquashData

variable {Y} {h : X.carrier → ℝ} {h' : Y.sheet.carrier → ℝ} {c : ℝ} {S : ℝ → ℝ}
  {κ : Carrier → ℝ} {κ' : Bool → Carrier → ℝ} {m : X.carrier → ℝ}
  (hd : Y.IsSquashData h h' c S κ κ' m)

include hd

/-- Squashed points lie over the strip. -/
theorem ballSquash_mem (b : Bool) {q : ℝ × ℝ × ℝ} (hq : q ∈ ballPart (capHeights r b)) :
    ballSquash S b q ∈ ballPart (stripHeights r) ∧ side b * (ballSquash S b q).2.2 ≤ 0 := by
  have h1 := hd.profile.sq_squashHeight_le b hq.1
  have h2 := hd.profile.side_mul_squashHeight_le b hq.1
  refine ⟨⟨h1, ?_⟩, h2⟩
  show |squashHeight S b q.1 q.2.1 q.2.2| < r
  have hab : |side b * squashHeight S b q.1 q.2.1 q.2.2| = |squashHeight S b q.1 q.2.1 q.2.2| := by
    cases b <;> simp [side]
  rw [← hab]
  refine abs_lt.2 ⟨?_, h2.trans_lt hd.collar.width.1⟩
  by_contra! hlow
  have h3 := hd.profile.squashHeight_eq_self b h1 (hlow.trans (by linarith [hd.lt_width]))
  have h4 := hd.profile.squashHeight_injOn b h1 hq.1 h3
  rw [h4] at hlow
  exact (hq.2 : -r < side b * q.2.2).not_ge hlow

/-- **The map in ball coordinates.** -/
theorem squashRegion_lensPoint (b : Bool) {q : ℝ × ℝ × ℝ} (hq : q ∈ ballPart (capHeights r b)) :
    Y.squashRegion S κ κ' m (lensPoint (Y.cap b ∘ flatCoord) (κ' b) q) =
      lensPoint (f ∘ flatCoord) κ (ballSquash S b q) := by
  obtain ⟨hmem, hinv⟩ := (hd.cap b).lensPoint_spec hq
  rw [squashRegion, dif_pos ⟨b, hmem.1⟩]
  generalize_proofs hex
  have hc := hex.choose_spec
  rw [Y.eq_of_mem_image_cap hc hmem.1, hinv]

/-- **Off the narrow band only the fibres are scaled.** -/
theorem squashRegion_rest {x : X.carrier} (hx : x ∉ f '' chord)
    (hband : ∀ p ∈ discStrip r, |p.2| < c → f p ≠ x) {t : ℝ} (ht : t ^ 2 ≤ h' (Y.rest x)) :
    Y.squashRegion S κ κ' m (Y.rest x, t) = (x, t * Real.sqrt (m x)) := by
  by_cases hs : x ∈ f '' discStrip r
  swap
  · exact Y.squashRegion_of_notMem hx hs t
  obtain ⟨b, hcap⟩ := Y.rest_mem_image_cap hx hs
  obtain ⟨hq, hqw⟩ := (hd.cap b).lensCoord_spec (w := (Y.rest x, t)) ⟨hcap, ht⟩
  set q := lensCoord (Y.cap b ∘ flatCoord) (κ' b) (capHeights r b) (Y.rest x, t)
  have hp : (q.1, q.2.2) ∈ discCap r b := ⟨mem_disc_of_mem_ballPart hq, hq.2⟩
  have hfc : flatCoord (flatPt (q.1, q.2.2)) = (q.1, q.2.2) :=
    flatCoord_flatPt (mem_disc_of_mem_ballPart hq)
  obtain ⟨e1, e2⟩ := Prod.mk.inj hqw
  have e1' : Y.cap b (q.1, q.2.2) = Y.rest x := (congrArg (Y.cap b) hfc).symm.trans e1
  obtain ⟨hside, hxp⟩ := (Y.overlap x hx b _ hp).1 e1'.symm
  have hlow : side b * q.2.2 ≤ -c := by
    by_contra! hgt
    refine hband (q.1, q.2.2) ⟨hp.1, ?_⟩ ?_ hxp.symm
    all_goals
      have h1 := hp.2
      simp only at hside h1
      rw [abs_lt]
      cases b <;> simp [side] at hside hgt h1 <;> constructor <;>
        linarith [hd.lt_width, hd.profile.width.1]
  rw [← hqw, hd.squashRegion_lensPoint b hq]
  have hsq : ballSquash S b q = q :=
    Prod.ext rfl (Prod.ext rfl (hd.profile.squashHeight_eq_self b hq.1 hlow))
  have hq' : q ∈ ballPart (stripHeights r) := hsq ▸ (hd.ballSquash_mem b hq).1
  rw [hsq]
  refine Prod.ext ((congrArg f hfc).trans hxp.symm) ?_
  show q.2.1 * Real.sqrt (κ _) = t * Real.sqrt (m x)
  rcases eq_or_ne q.2.1 0 with hy0 | hy0
  · rw [← e2, hy0, zero_mul, zero_mul, zero_mul]
  · have hF : 0 < flatHeight (flatPt (q.1, q.2.2)) := by
      rw [flatHeight, hfc]
      linarith [hq.1, pow_two_pos_of_ne_zero hy0]
    obtain ⟨hκ, hκh⟩ := hd.strip.height _ (IsLensChart.flatPt_mem_heightPart hq')
    obtain ⟨hκ', hκh'⟩ := (hd.cap b).height _ (IsLensChart.flatPt_mem_heightPart hq)
    obtain ⟨hm, hmh⟩ := hd.ratio x hx
    rw [comp_apply, hfc, ← hxp, hmh, ← e1'] at hκh
    rw [comp_apply, hfc] at hκh'
    rw [hκh', ← _root_.mul_assoc] at hκh
    rw [← mul_right_cancel₀ hF.ne' hκh, ← e2, Real.sqrt_mul hm.le]
    ring

/-- Where the two equations agree the fibres stay. -/
theorem squashRegion_rest_eq {x : X.carrier} (hx : x ∉ f '' chord)
    (hband : ∀ p ∈ discStrip r, |p.2| < c → f p ≠ x) (he : h' (Y.rest x) = h x) {t : ℝ}
    (ht : t ^ 2 ≤ h x) : Y.squashRegion S κ κ' m (Y.rest x, t) = (x, t) := by
  rw [hd.squashRegion_rest hx hband (he ▸ ht)]
  rcases eq_or_ne t 0 with rfl | ht0
  · rw [zero_mul]
  · have hpos : 0 < h x := (pow_two_pos_of_ne_zero ht0).trans_le ht
    obtain ⟨-, hmh⟩ := hd.ratio x hx
    rw [he] at hmh
    rw [(mul_eq_right₀ hpos.ne').1 hmh.symm, Real.sqrt_one, _root_.mul_one]

/-- A point of the region over the cut sheet is a lens point or lies over the rest off the
strip. -/
theorem exists_cases {w : Y.sheet.carrier × ℝ} (hw : w.2 ^ 2 ≤ h' w.1) :
    (∃ b, ∃ q ∈ ballPart (capHeights r b), lensPoint (Y.cap b ∘ flatCoord) (κ' b) q = w) ∨
      ∃ x, x ∉ f '' chord ∧ x ∉ f '' discStrip r ∧ Y.rest x = w.1 := by
  by_cases h1 : ∃ b, w.1 ∈ (Y.cap b ∘ flatCoord) '' heightPart (capHeights r b)
  · obtain ⟨b, hb⟩ := h1
    obtain ⟨hq, hqw⟩ := (hd.cap b).lensCoord_spec (w := w) ⟨hb, hw⟩
    exact Or.inl ⟨b, _, hq, hqw⟩
  · obtain ⟨x, hx, hxw⟩ := (Y.cover w.1).resolve_right fun ⟨b, p, hp, e⟩ => h1 ⟨b, flatPt p, by
      show -r < side b * (flatCoord (flatPt p)).2
      rw [flatCoord_flatPt hp.1]
      exact hp.2, by
      show Y.cap b (flatCoord (flatPt p)) = w.1
      rw [flatCoord_flatPt hp.1, e]⟩
    exact Or.inr ⟨x, hx, fun hs => h1 (hxw ▸ Y.rest_mem_image_cap hx hs), hxw⟩

/-- The map sends the region into the region. -/
theorem mapsTo_squashRegion :
    MapsTo (Y.squashRegion S κ κ' m) {w | w.2 ^ 2 ≤ h' w.1} {w | w.2 ^ 2 ≤ h w.1} := by
  intro w hw
  rcases hd.exists_cases hw with ⟨b, q, hq, rfl⟩ | ⟨x, hx, hs, hxw⟩
  · rw [hd.squashRegion_lensPoint b hq]
    exact (hd.strip.lensPoint_spec (hd.ballSquash_mem b hq).1).1.2
  · obtain ⟨s, t⟩ := w
    subst hxw
    rw [Y.squashRegion_of_notMem hx hs]
    obtain ⟨hm, hmh⟩ := hd.ratio x hx
    show (t * Real.sqrt (m x)) ^ 2 ≤ h x
    rw [mul_pow, Real.sq_sqrt hm.le, hmh]
    nlinarith [mul_le_mul_of_nonneg_right (show t ^ 2 ≤ h' (Y.rest x) from hw) hm.le]

/-- **The map is onto.** -/
theorem surjOn_squashRegion :
    SurjOn (Y.squashRegion S κ κ' m) {w | w.2 ^ 2 ≤ h' w.1} {w | w.2 ^ 2 ≤ h w.1} := by
  rintro ⟨x, t⟩ ht
  by_cases hs : x ∈ f '' discStrip r
  · obtain ⟨p, hp, hpx⟩ := hs
    have hx : x ∈ (f ∘ flatCoord) '' heightPart (stripHeights r) := by
      refine ⟨flatPt p, ?_, ?_⟩
      · show |(flatCoord (flatPt p)).2| < r
        rw [flatCoord_flatPt hp.1]
        exact hp.2
      · rw [comp_apply, flatCoord_flatPt hp.1, hpx]
    obtain ⟨hq, hqw⟩ := hd.strip.lensCoord_spec (w := (x, t)) ⟨hx, ht⟩
    set q := lensCoord (f ∘ flatCoord) κ (stripHeights r) (x, t)
    obtain ⟨b, hb⟩ : ∃ b, side b * q.2.2 ≤ 0 := by
      rcases le_total q.2.2 0 with h | h
      · exact ⟨true, by simpa [side] using h⟩
      · exact ⟨false, by simpa [side] using h⟩
    obtain ⟨z, hz, hzq⟩ := hd.profile.exists_squashHeight_eq b hq.1 hb
    have hzJ : z ∈ capHeights r b := by
      show -r < side b * z
      by_contra! hle
      rw [hd.profile.squashHeight_eq_self b hz (hle.trans (by linarith [hd.lt_width]))] at hzq
      have h1 : |q.2.2| < r := hq.2
      rw [abs_lt, ← hzq] at h1
      cases b <;> simp [side] at hle <;> linarith [h1.1, h1.2]
    refine ⟨lensPoint (Y.cap b ∘ flatCoord) (κ' b) (q.1, q.2.1, z),
      ((hd.cap b).lensPoint_spec ⟨hz, hzJ⟩).1.2, ?_⟩
    rw [hd.squashRegion_lensPoint b ⟨hz, hzJ⟩, ← hqw]
    exact congrArg _ (Prod.ext rfl (Prod.ext rfl hzq))
  · have hx : x ∉ f '' chord := fun ⟨p, hp, e⟩ =>
      hs ⟨p, ⟨hp.1, by rw [hp.2, abs_zero]; exact hd.collar.width.1⟩, e⟩
    obtain ⟨hm, hmh⟩ := hd.ratio x hx
    refine ⟨(Y.rest x, t / Real.sqrt (m x)), ?_, ?_⟩
    · show (t / Real.sqrt (m x)) ^ 2 ≤ _
      rw [div_pow, Real.sq_sqrt hm.le, div_le_iff₀' hm, ← hmh]
      exact ht
    · rw [Y.squashRegion_of_notMem hx hs, div_mul_cancel₀ _ (Real.sqrt_pos.2 hm).ne']

/-- Two points on different hemispheres over the cuts that are mirror images have one image. -/
theorem squashRegion_flipZ {p : ℝ × ℝ × ℝ} (hp : p ∈ hemisphere true) :
    Y.squashRegion S κ κ' m (lensPoint (Y.cap true ∘ flatCoord) (κ' true) p) =
      Y.squashRegion S κ κ' m (lensPoint (Y.cap false ∘ flatCoord) (κ' false) (flipZ p)) := by
  obtain ⟨h1, h2⟩ := hp
  have h1' : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1 := h1
  have h2' : 0 ≤ p.2.2 := by simpa using h2
  have hR : chordRadius p.1 p.2.1 = p.2.2 := by
    rw [chordRadius, show 1 - p.1 ^ 2 - p.2.1 ^ 2 = p.2.2 ^ 2 by linarith, Real.sqrt_sq h2']
  rw [hd.squashRegion_lensPoint true ⟨h1'.le, by
      show -r < side true * p.2.2
      simp [side]
      linarith [hd.collar.width.1]⟩,
    hd.squashRegion_lensPoint false ⟨show p.1 ^ 2 + p.2.1 ^ 2 + (-p.2.2) ^ 2 ≤ 1 by
      rw [neg_sq]
      exact h1'.le, by
      show -r < side false * -p.2.2
      simp [side]
      linarith [hd.collar.width.1]⟩]
  refine congrArg _ (Prod.ext rfl (Prod.ext rfl ?_))
  show squashHeight S true _ _ _ = squashHeight S false p.1 p.2.1 (-p.2.2)
  rw [hd.profile.squashHeight_top true (by simp [side, hR]),
    hd.profile.squashHeight_top false (by simp [side, hR])]

/-- Two lens points with one image. -/
theorem eq_or_flipZ {b b' : Bool} {q q' : ℝ × ℝ × ℝ} (hq : q ∈ ballPart (capHeights r b))
    (hq' : q' ∈ ballPart (capHeights r b')) (e : ballSquash S b q = ballSquash S b' q') :
    b = b' ∧ q = q' ∨ b' = !b ∧ q ∈ hemisphere b ∧ q' = flipZ q := by
  obtain ⟨x, y, z⟩ := q
  obtain ⟨x', y', z'⟩ := q'
  obtain ⟨rfl, e'⟩ := Prod.mk.inj e
  obtain ⟨rfl, e'⟩ := Prod.mk.inj e'
  simp only at e'
  by_cases hb : b = b'
  · subst hb
    obtain rfl : z = z' := hd.profile.squashHeight_injOn b hq.1 hq'.1 e'
    exact Or.inl ⟨rfl, rfl⟩
  · obtain rfl : b' = !b := by cases b <;> cases b' <;> simp_all
    refine Or.inr ⟨rfl, ?_⟩
    have h1 := hd.profile.side_mul_squashHeight_le b hq.1
    have h2 := hd.profile.side_mul_squashHeight_le (!b) hq'.1
    simp only at h1 h2
    rw [← e', side_mul_not] at h2
    have h0 : squashHeight S b x y z = 0 := by cases b <;> simp [side] at h1 h2 <;> linarith
    have t1 := hd.profile.side_mul_eq_chordRadius b hq.1 h0
    have t2 := hd.profile.side_mul_eq_chordRadius (!b) hq'.1 (e'.symm.trans h0)
    simp only at t1 t2
    rw [side_mul_not] at t2
    have hz : z' = -z := by cases b <;> simp [side] at t1 t2 <;> linarith
    have hsq : x ^ 2 + y ^ 2 ≤ 1 := by
      have h3 : x ^ 2 + y ^ 2 + z ^ 2 ≤ 1 := hq.1
      nlinarith [sq_nonneg z]
    refine ⟨⟨?_, ?_⟩, by rw [hz]; rfl⟩
    · show x ^ 2 + y ^ 2 + z ^ 2 = 1
      have : z ^ 2 = chordRadius x y ^ 2 := by rw [← t1]; cases b <;> simp [side]
      rw [this, chordRadius, Real.sq_sqrt (by linarith)]
      ring
    · show 0 ≤ side b * z
      rw [t1]
      exact Real.sqrt_nonneg _

/-- **The fibres.**  Two points of the region have one image exactly when they are equal or
mirror images on the hemispheres over the two half-discs. -/
theorem squashRegion_eq_iff {w w' : Y.sheet.carrier × ℝ} (hw : w.2 ^ 2 ≤ h' w.1)
    (hw' : w'.2 ^ 2 ≤ h' w'.1) :
    Y.squashRegion S κ κ' m w = Y.squashRegion S κ κ' m w' ↔
      w = w' ∨ ∃ p ∈ hemisphere true,
        (w = lensPoint (Y.cap true ∘ flatCoord) (κ' true) p ∧
          w' = lensPoint (Y.cap false ∘ flatCoord) (κ' false) (flipZ p)) ∨
        (w' = lensPoint (Y.cap true ∘ flatCoord) (κ' true) p ∧
          w = lensPoint (Y.cap false ∘ flatCoord) (κ' false) (flipZ p)) := by
  refine ⟨fun e => ?_, ?_⟩
  · have hstrip : ∀ {b : Bool} {q : ℝ × ℝ × ℝ}, q ∈ ballPart (capHeights r b) →
        (lensPoint (f ∘ flatCoord) κ (ballSquash S b q)).1 ∈ f '' discStrip r := fun {b q} hq => by
      have h1 := (hd.ballSquash_mem b hq).1
      exact ⟨_, ⟨flatCoord_mem _, IsLensChart.flatPt_mem_heightPart h1⟩, rfl⟩
    rcases hd.exists_cases hw with ⟨b, q, hq, rfl⟩ | ⟨x, hx, hs, hxw⟩
    · rcases hd.exists_cases hw' with ⟨b', q', hq', rfl⟩ | ⟨x', hx', hs', hxw'⟩
      · rw [hd.squashRegion_lensPoint b hq, hd.squashRegion_lensPoint b' hq'] at e
        have e' := congrArg (lensCoord (f ∘ flatCoord) κ (stripHeights r)) e
        rw [(hd.strip.lensPoint_spec (hd.ballSquash_mem b hq).1).2,
          (hd.strip.lensPoint_spec (hd.ballSquash_mem b' hq').1).2] at e'
        rcases hd.eq_or_flipZ hq hq' e' with ⟨rfl, rfl⟩ | ⟨rfl, hhem, rfl⟩
        · exact Or.inl rfl
        · cases b
          · refine Or.inr ⟨flipZ q, ?_, Or.inr ⟨rfl, ?_⟩⟩
            · obtain ⟨g1, g2⟩ := hhem
              refine ⟨?_, by simpa [flipZ] using g2⟩
              have g1' : q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 = 1 := g1
              show q.1 ^ 2 + q.2.1 ^ 2 + (-q.2.2) ^ 2 = 1
              rw [neg_sq]
              exact g1'
            · simp [flipZ]
          · exact Or.inr ⟨q, hhem, Or.inl ⟨rfl, rfl⟩⟩
      · obtain ⟨s, t⟩ := w'
        subst hxw'
        rw [hd.squashRegion_lensPoint b hq, Y.squashRegion_of_notMem hx' hs'] at e
        exact absurd (mem_of_eq_of_mem (congrArg Prod.fst e).symm (hstrip hq)) hs'
    · obtain ⟨s, t⟩ := w
      subst hxw
      rw [Y.squashRegion_of_notMem hx hs] at e
      rcases hd.exists_cases hw' with ⟨b', q', hq', rfl⟩ | ⟨x', hx', hs', hxw'⟩
      · rw [hd.squashRegion_lensPoint b' hq'] at e
        exact absurd (mem_of_eq_of_mem (congrArg Prod.fst e) (hstrip hq')) hs
      · obtain ⟨s', t'⟩ := w'
        subst hxw'
        rw [Y.squashRegion_of_notMem hx' hs'] at e
        obtain ⟨rfl, e'⟩ := Prod.mk.inj e
        exact Or.inl (Prod.ext rfl
          (mul_right_cancel₀ (Real.sqrt_pos.2 (hd.ratio x hx).1).ne' e'))
  · rintro (rfl | ⟨p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    exacts [rfl, hd.squashRegion_flipZ hp, (hd.squashRegion_flipZ hp).symm]

end IsSquashData

end IntervalCut

end DefectTQFT.FRS

end
