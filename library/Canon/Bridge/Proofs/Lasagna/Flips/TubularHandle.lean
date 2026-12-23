/-
The parallels of a tube, one of them with a small handle, as a diagram in the cone over the tube.
-/
import Canon.Bridge.Proofs.Lasagna.Flips.SheetMap
import Canon.Lasagna.SphereProduct.Proofs.Shapes.Flipped
import Canon.Lemmas.Lasagna.SphereSquare.Dots.SurfaceUnion
import Canon.Lemmas.Lasagna.Twist.Handle.SheetLevel
import Canon.Lemmas.Lasagna.Twist.Shells.Collar
import Canon.Lemmas.Lasagna.UnitBall.Image

/-!
# A handled parallel

Over each parallel at a real place of the disc lies a sheet of the shell, and one of these sheets
may carry a small handle.  The points do not depend on the directions of the parallels, and for
all directions they carry a diagram between the two copies of the link, collared in the cone over
the tube and framed by the vector `I` of the disc.

## Main definitions and results

* `Lasagna.handledSheets T cmp place a ε`: the points.
* `Lasagna.IsRoomy cmp place a ε`: the handle of size `ε` on `a` has room.
* `Lasagna.exists_isRoomy`, `Lasagna.IsRoomy.exists_tubularShell`: the diagram.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter
open Lasagna.LevelSheet

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} (T : Knot.Tube L)
  {σ : Type} (cmp : σ → Fin m) (place : σ → ℂ) (a : σ) (ε : ℝ)

open Classical in
/-- The equation of the sheet of a parallel: that of `a` has the handle. -/
def sheetEquation (b : σ) : Slice → ℝ := if b = a then handleLevel ε else fun q => q.2

/-- The zeros of the equation of the sheet of a parallel over the ring. -/
def sheetZeros (b : σ) : Set Slice := {q | sheetEquation a ε b q = 0 ∧ 0 ≤ ringFun q}

/-- The sheets of the parallels, with the handle. -/
def handledSheets : Set E4 :=
  ⋃ b, sheetMap T (cmp b) (place b) '' (lift '' sheetZeros a ε b)

/-- A handle of size `ε` on the sheet of `a` has room. -/
structure IsRoomy : Prop where
  /-- The size is positive. -/
  pos : 0 < ε
  /-- The handle keeps off the spheres. -/
  small : ε ≤ 1 / 32
  /-- The handle keeps off the other parallels. -/
  apart : ∀ b, cmp b = cmp a → b ≠ a → 4 * ε ≤ ‖place b - place a‖
  /-- The handle keeps in the tube. -/
  inside : ∀ b, ‖place b‖ + 4 * ε ≤ 1

/-- Small handles have room. -/
theorem exists_isRoomy [Finite σ] (hball : ∀ b, ‖place b‖ < 1)
    (hinj : ∀ b c, cmp b = cmp c → place b = place c → b = c) :
    ∃ ε, IsRoomy cmp place a ε := by
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≤ 1 / 32 :=
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by norm_num))
  have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ b, cmp b = cmp a → b ≠ a →
      4 * ε ≤ ‖place b - place a‖ := by
    refine eventually_all.2 fun b => ?_
    by_cases hb : cmp b = cmp a ∧ b ≠ a
    · have hp : 0 < ‖place b - place a‖ :=
        norm_pos_iff.2 (sub_ne_zero.2 fun e => hb.2 (hinj b a hb.1 e))
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (show (0 : ℝ) <
        ‖place b - place a‖ / 4 by positivity))] with ε hε _ _
      linarith [show ε ≤ ‖place b - place a‖ / 4 from hε]
    · exact Eventually.of_forall fun ε h h' => absurd ⟨h, h'⟩ hb
  have h3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ b, ‖place b‖ + 4 * ε ≤ 1 := by
    refine eventually_all.2 fun b => ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (show (0 : ℝ) <
      (1 - ‖place b‖) / 4 by linarith [hball b]))] with ε hε
    linarith [show ε ≤ (1 - ‖place b‖) / 4 from hε]
  obtain ⟨ε, ⟨⟨hs, ha⟩, hi⟩, hpos⟩ :=
    (((h1.and h2).and h3).and self_mem_nhdsWithin).exists
  exact ⟨ε, hpos, hs, ha, hi⟩

variable {cmp place a ε}

theorem sheetEquation_self : sheetEquation a ε a = handleLevel ε := by
  simp [sheetEquation]

theorem sheetEquation_of_ne {b : σ} (h : b ≠ a) : sheetEquation a ε b = fun q => q.2 := by
  simp [sheetEquation, h]

theorem fst_ne_zero_of_ringFun_nonneg {q : Slice} (h : 0 ≤ ringFun q) : (lift q).1 ≠ 0 :=
  norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) (ringFun_nonneg_iff.1 h).1)

namespace IsRoomy

variable (h : IsRoomy cmp place a ε)
include h

theorem isAnnulusLevel (b : σ) : IsAnnulusLevel (sheetEquation a ε b) := by
  by_cases hb : b = a
  · rw [hb, sheetEquation_self]
    exact isAnnulusLevel_handleLevel h.pos h.small
  · rw [sheetEquation_of_ne hb]
    exact isAnnulusLevel_snd

/-- A sheet keeps within `ε` of the plane. -/
theorem abs_le_size {b : σ} {q : Slice} (hq : sheetEquation a ε b q = 0) : |q.2| ≤ ε := by
  by_cases hb : b = a
  · rw [hb, sheetEquation_self] at hq
    exact abs_le_of_handleLevel_eq_zero h.pos hq
  · rw [sheetEquation_of_ne hb] at hq
    simp [show q.2 = 0 from hq, h.pos.le]

/-- Near the spheres the sheets are the planes. -/
theorem zero_iff_of_margin (b : σ) {q : Slice} (hq : ‖q.1‖ ≤ 5 / 8 ∨ 7 / 8 ≤ ‖q.1‖) :
    sheetEquation a ε b q = 0 ↔ q.2 = 0 := by
  by_cases hb : b = a
  · rw [hb, sheetEquation_self]
    exact handleLevel_eq_zero_iff_of_far h.pos (by linarith [far_of_margin h.pos h.small hq])
  · rw [sheetEquation_of_ne hb]

/-- Different sheets do not meet. -/
theorem eq_of_mem_sheets (hinj : ∀ b c, cmp b = cmp c → place b = place c → b = c) {b c : σ}
    {q q' : Slice} (hq : q ∈ sheetZeros a ε b) (hq' : q' ∈ sheetZeros a ε c)
    (e : sheetMap T (cmp b) (place b) (lift q) = sheetMap T (cmp c) (place c) (lift q')) :
    b = c ∧ q = q' := by
  obtain ⟨hi, hw, hz⟩ := Lasagna.eq_of_sheetMap_eq T (fst_ne_zero_of_ringFun_nonneg hq.2)
    (fst_ne_zero_of_ringFun_nonneg hq'.2) e
  simp only [lift_apply] at hw hz
  have key : b = c := by
    by_contra hne
    by_cases hb : b = a
    · subst hb
      have h1 := h.apart c hi.symm fun e' => hne e'.symm
      have h2 : q'.2 = 0 := by
        simpa [sheetEquation_of_ne (Ne.symm hne)] using hq'.1
      rw [h2, Complex.ofReal_zero, add_zero] at hz
      rw [← hz, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs] at h1
      linarith [h.abs_le_size hq.1, h.pos]
    · have h2 : q.2 = 0 := by simpa [sheetEquation_of_ne hb] using hq.1
      rw [h2, Complex.ofReal_zero, add_zero] at hz
      by_cases hc : c = a
      · subst hc
        have h1 := h.apart b hi hb
        rw [hz, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs] at h1
        linarith [h.abs_le_size hq'.1, h.pos]
      · have h3 : q'.2 = 0 := by simpa [sheetEquation_of_ne hc] using hq'.1
        rw [h3, Complex.ofReal_zero, add_zero] at hz
        exact hne (hinj b c hi hz)
  subst key
  exact ⟨rfl, Prod.ext hw (Complex.ofReal_injective (add_left_cancel hz))⟩

/-- The sheet of one parallel, with either orientation. -/
theorem exists_sheetSurface (b : σ) {s : ℝ} (hs : s * s = 1) :
    ∃ S : Surface (𝓡 4) E4,
      S.carrier = sheetMap T (cmp b) (place b) '' (lift '' sheetZeros a ε b) ∧
      S.boundary =
        sheetMap T (cmp b) (place b) '' (lift '' {q | q.2 = 0 ∧ ringFun q = 0}) ∧
      (∀ ρ t : ℝ, ρ = 1 / 2 ∨ ρ = 1 →
        shellVector T (cmp b) (ρ, place b) t (0, 0, Complex.I) ∈ S.normal) ∧
      ∀ ρ t c : ℝ, ρ = 1 / 2 ∨ ρ = 1 → 0 < c →
        (shellVector T (cmp b) (ρ, place b) t (1, 0, 0),
          shellVector T (cmp b) (ρ, place b) t (0, s * c, 0)) ∈ S.frames := by
  obtain ⟨S₀, hc, hb, hn, hf⟩ := (h.isAnnulusLevel b).exists_sheet hs
  have ho : IsOpen {q : ℂ × ℂ | q.1 ≠ 0} := isOpen_ne.preimage continuous_fst
  have hsub : S₀.carrier ⊆ {q : ℂ × ℂ | q.1 ≠ 0} := by
    rw [hc]
    rintro _ ⟨q, hq, rfl⟩
    exact fst_ne_zero_of_ringFun_nonneg hq.2
  have hdm : ∀ q : ℂ × ℂ, q.1 ≠ 0 → ∀ v : ℂ × ℂ,
      tangentMapWithin 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (sheetMap T (cmp b) (place b))
          {q : ℂ × ℂ | q.1 ≠ 0} ⟨q, v⟩ =
        ⟨sheetMap T (cmp b) (place b) q, fderiv ℝ (sheetMap T (cmp b) (place b)) q v⟩ :=
    fun q hq v => by
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    show mfderivWithin 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, E4) _ _ q v = _
    rw [mfderivWithin_eq_fderivWithin, fderivWithin_of_isOpen ho hq]
    rfl
  obtain ⟨S, hSc, hSb, hSf, hSn⟩ := S₀.exists_image (I' := 𝓡 4) ho.uniqueMDiffOn hsub
    (contMDiffOn_iff_contDiffOn.2 (contDiffOn_sheetMap T (cmp b) (place b)))
    (by
      rw [hc]
      rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ e
      obtain ⟨-, hw, hz⟩ := Lasagna.eq_of_sheetMap_eq T (fst_ne_zero_of_ringFun_nonneg hq.2)
        (fst_ne_zero_of_ringFun_nonneg hq'.2) e
      exact Prod.ext hw (add_left_cancel hz))
    (fun q hq => by
      rw [mfderivWithin_eq_fderivWithin, fderivWithin_of_isOpen ho (hsub hq)]
      exact injective_fderiv_sheetMap T (cmp b) (place b) (hsub hq))
  -- the vectors at a point of a circle
  have hring : ∀ ρ t : ℝ, ρ = 1 / 2 ∨ ρ = 1 →
      0 < ρ ∧ ringFun ((ρ : ℂ) * Complex.exp (t * Complex.I), 0) = 0 := fun ρ t hρ => by
    have hρ0 : 0 < ρ := by rcases hρ with rfl | rfl <;> norm_num
    refine ⟨hρ0, ringFun_eq_zero_iff.2 ?_⟩
    simpa [Complex.norm_exp_ofReal_mul_I, abs_of_pos hρ0] using hρ
  have himg : ∀ ρ t : ℝ, 0 < ρ → ∀ (x y : ℝ) (z : ℂ),
      tangentMapWithin 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (sheetMap T (cmp b) (place b)) {q | q.1 ≠ 0}
          ⟨((ρ : ℂ) * Complex.exp (t * Complex.I), 0),
            (((x : ℂ) + (ρ * y : ℝ) * Complex.I) * Complex.exp (t * Complex.I), z)⟩ =
        shellVector T (cmp b) (ρ, place b) t (x, y, z) := fun ρ t hρ x y z => by
    rw [hdm _ (by simp [hρ.ne', Complex.exp_ne_zero]), sheetMap_polar T _ _ hρ,
      fderiv_sheetMap_polar T _ _ hρ, add_zero]
    rfl
  refine ⟨S, hc ▸ hSc, hb ▸ hSb, fun ρ t hρ => ?_, fun ρ t c hρ hc0 => ?_⟩
  · obtain ⟨hρ0, hw⟩ := hring ρ t hρ
    rw [hSn, hn, ← himg ρ t hρ0 0 0 Complex.I]
    refine ⟨fieldVec ((ρ : ℂ) * Complex.exp (t * Complex.I), 0), ⟨_,
      ⟨((h.isAnnulusLevel b).zero_iff _ hw).2 rfl, hw.ge⟩, rfl⟩, ?_⟩
    simp [fieldVec, lift_apply]
  · obtain ⟨hρ0, hw⟩ := hring ρ t hρ
    rw [hSf]
    refine ⟨(liftVec (_, 0) (((1 : ℝ) : ℂ) * Complex.exp (t * Complex.I), 0),
      liftVec (_, 0) (((ρ * (s * c) : ℝ) : ℂ) * Complex.I * Complex.exp (t * Complex.I), 0)),
      hf _ _ _ hw ?_, ?_⟩
    · have e1 := Complex.normSq_eq_norm_sq (Complex.exp (t * Complex.I))
      rw [Complex.norm_exp_ofReal_mul_I, Complex.normSq_apply] at e1
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      calc (0 : ℝ) < ρ * c * (s * s) * ((Complex.exp (t * Complex.I)).re *
            (Complex.exp (t * Complex.I)).re + (Complex.exp (t * Complex.I)).im *
            (Complex.exp (t * Complex.I)).im) := by
            rw [hs, e1]
            simp [hρ0, hc0]
        _ = _ := by ring
    · rw [Prod.map_apply, ← himg ρ t hρ0 1 0 0, ← himg ρ t hρ0 0 (s * c) 0]
      simp [liftVec, lift_apply]

/-- The sheets of any nonempty set of parallels make a surface. -/
theorem exists_sheetsSurface (hinj : ∀ b c, cmp b = cmp c → place b = place c → b = c)
    {dir : σ → ℝ} (hd : ∀ b, dir b * dir b = 1) {F : Finset σ} (hF : F.Nonempty) :
    ∃ S : Surface (𝓡 4) E4,
      S.carrier = (⋃ b ∈ F, sheetMap T (cmp b) (place b) '' (lift '' sheetZeros a ε b)) ∧
      S.boundary = (⋃ b ∈ F,
        sheetMap T (cmp b) (place b) '' (lift '' {q | q.2 = 0 ∧ ringFun q = 0})) ∧
      (∀ b ∈ F, ∀ ρ t : ℝ, ρ = 1 / 2 ∨ ρ = 1 →
        shellVector T (cmp b) (ρ, place b) t (0, 0, Complex.I) ∈ S.normal) ∧
      ∀ b ∈ F, ∀ ρ t c : ℝ, ρ = 1 / 2 ∨ ρ = 1 → 0 < c →
        (shellVector T (cmp b) (ρ, place b) t (1, 0, 0),
          shellVector T (cmp b) (ρ, place b) t (0, dir b * c, 0)) ∈ S.frames := by
  classical
  induction hF using Finset.Nonempty.cons_induction with
  | singleton b =>
    obtain ⟨S, hc, hb, hn, hf⟩ := h.exists_sheetSurface T b (hd b)
    refine ⟨S, by simpa using hc, by simpa using hb, fun c hc' => ?_, fun c hc' => ?_⟩ <;>
      rw [Finset.mem_singleton] at hc' <;> subst hc'
    exacts [hn, hf]
  | cons b F hbF _ ih =>
    obtain ⟨S₁, hc₁, hb₁, hn₁, hf₁⟩ := h.exists_sheetSurface T b (hd b)
    obtain ⟨S₂, hc₂, hb₂, hn₂, hf₂⟩ := ih
    have hdis : Disjoint S₁.carrier S₂.carrier := by
      rw [hc₁, hc₂, disjoint_left]
      rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩ hx
      simp only [mem_iUnion] at hx
      obtain ⟨c, hcF, _, ⟨q', hq', rfl⟩, e⟩ := hx
      exact hbF ((h.eq_of_mem_sheets T hinj hq' hq e).1 ▸ hcF)
    obtain ⟨S, hc, hb, hf, hn⟩ := Surface.exists_union S₁ S₂ hdis
    refine ⟨S, by rw [hc, hc₁, hc₂]; simp, by rw [hb, hb₁, hb₂]; simp, fun c hc' ρ t hρ => ?_,
      fun c hc' ρ t k hρ hk => ?_⟩ <;> rcases Finset.mem_cons.1 hc' with rfl | hc'
    · exact hn ▸ .inl (hn₁ ρ t hρ)
    · exact hn ▸ .inr (hn₂ c hc' ρ t hρ)
    · exact hf ▸ .inl (hf₁ ρ t k hρ hk)
    · exact hf ▸ .inr (hf₂ c hc' ρ t k hρ hk)

/-- Near the spheres the sheets are the cone over the parallels. -/
theorem mem_handledSheets_iff_of_margin {K : SphereLink} {dir : σ → ℝ}
    (hK : Shape.IsPlaced T K cmp place dir) {r : ℝ} (hr : r ∈ Icc (1 / 2 : ℝ) 1)
    (hr' : r ≤ 5 / 8 ∨ 7 / 8 ≤ r) (p : S3) :
    r • (p : E4) ∈ handledSheets T cmp place a ε ↔ p ∈ K.carrier := by
  have hr0 : 0 < r := by linarith [hr.1]
  rw [hK.carrier_eq]
  constructor
  · simp only [handledSheets, mem_iUnion]
    rintro ⟨b, _, ⟨q, hq, rfl⟩, e⟩
    have hn := congrArg norm e
    rw [norm_sheetMap, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hr0.le,
      lift_apply] at hn
    simp only at hn
    have h2 : q.2 = 0 := (h.zero_iff_of_margin b (hn ▸ hr')).1 hq.1
    refine ⟨b, q.1.arg, Subtype.ext (smul_right_injective E4 hr0.ne' ?_)⟩
    show r • (p : E4) = r • (T (cmp b) (q.1.arg, place b) : E4)
    rw [← e]
    simp only [sheetMap, lift_apply, hn, h2, Complex.ofReal_zero, add_zero]
    rfl
  · rintro ⟨b, t, rfl⟩
    simp only [handledSheets, mem_iUnion]
    refine ⟨b, lift ((r : ℂ) * Complex.exp (t * Complex.I), 0), ⟨_, ⟨?_, ?_⟩, rfl⟩, ?_⟩
    · refine (h.zero_iff_of_margin b ?_).2 rfl
      simpa [Complex.norm_exp_ofReal_mul_I, abs_of_pos hr0] using hr'
    · refine ringFun_nonneg_iff.2 ?_
      simpa [Complex.norm_exp_ofReal_mul_I, abs_of_pos hr0] using hr
    · rw [lift_apply, Complex.ofReal_zero, sheetMap_polar T _ _ hr0, add_zero]
      rfl

/-- The sheets lie in the shell and in the cone over the tube. -/
theorem mem_shell {y : E4} (hy : y ∈ handledSheets T cmp place a ε) :
    ‖y‖ ∈ Icc (1 / 2 : ℝ) 1 ∧ ∃ (i : Fin m) (t : ℝ) (z : ℂ), ‖z‖ ≤ 1 ∧
      y = ‖y‖ • (T i (t, z) : E4) := by
  simp only [handledSheets, mem_iUnion] at hy
  obtain ⟨b, _, ⟨q, hq, rfl⟩, rfl⟩ := hy
  rw [norm_sheetMap]
  refine ⟨ringFun_nonneg_iff.1 hq.2, cmp b, q.1.arg, place b + (q.2 : ℂ), ?_, rfl⟩
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  linarith [h.abs_le_size hq.1, h.inside b, h.pos]

/-- **The handled parallels are a diagram**, for all directions with the same points. -/
theorem exists_tubularShell [Fintype σ]
    (hinj : ∀ b c, cmp b = cmp c → place b = place c → b = c)
    {K : SphereLink} {dir : σ → ℝ} (hK : Shape.IsPlaced T K cmp place dir) :
    ∃ E : Diagram (fun _ : Unit => K) K, (∀ q, (E.ball ()).toFun q = (1 / 2 : ℝ) • q) ∧
      E.surface.carrier = handledSheets T cmp place a ε ∧ E.IsTubularShell T := by
  obtain ⟨S, hc, hb, hn, hf⟩ :=
    h.exists_sheetsSurface T hinj hK.dir_sq (F := Finset.univ) ⟨a, Finset.mem_univ a⟩
  simp only [Finset.mem_univ, iUnion_true] at hc hb
  replace hc : S.carrier = handledSheets T cmp place a ε := hc
  have hkey : ∀ {r : ℝ}, r ∈ Icc (1 / 2 : ℝ) 1 → (r ≤ 5 / 8 ∨ 7 / 8 ≤ r) → ∀ p : S3,
      (r • (p : E4) ∈ S.carrier ↔ p ∈ K.carrier) := fun hr hr' p =>
    hc ▸ h.mem_handledSheets_iff_of_margin T hK hr hr' p
  have hcr : ∀ {ρ : ℝ} (hρ0 : 0 < ρ), ρ = 1 / 2 ∨ ρ = 1 →
      S.Crosses (Ball.affine 0 ρ hρ0) K := fun {ρ} hρ0 hρ => by
    refine Surface.crosses_centred hρ0 (hkey ?_ ?_) (fun v hv => ?_) fun v hv => ?_
    · rcases hρ with rfl | rfl <;> norm_num
    · rcases hρ with rfl | rfl <;> norm_num
    · rw [hK.tangents_eq] at hv
      obtain ⟨b, t, c, hc0, rfl⟩ := hv
      have hs : sphereVec ⟨T (cmp b) (dir b * t, place b),
          c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => T (cmp b) (dir b * s, place b)) t (1 : ℝ)⟩ =
          c • fderiv ℝ (BraidShell.chart T (cmp b)) (dir b * t, place b) (dir b, 0) := by
        rw [BraidShell.fderiv_chart, ← T.mfderiv_parallel_apply]
        exact map_smul _ _ _
      convert hf b (Finset.mem_univ b) ρ (dir b * t) c hρ hc0 using 2 <;>
        refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
      · show (T (cmp b) (dir b * t, place b) : E4) =
          fderiv ℝ (shellMap T (cmp b)) (ρ, dir b * t, place b) (1, 0, 0)
        rw [fderiv_shellMap, one_smul, show ((0 : ℝ), (0 : ℂ)) = 0 from rfl, map_zero, smul_zero,
          add_zero]
        rfl
      · show ρ • sphereVec _ =
          fderiv ℝ (shellMap T (cmp b)) (ρ, dir b * t, place b) (0, dir b * c, 0)
        rw [fderiv_shellMap, hs, zero_smul, zero_add, ← map_smul (c := c)]
        simp [mul_comm]
    · rw [hK.framing_eq] at hv
      obtain ⟨b, t, rfl⟩ := hv
      convert hn b (Finset.mem_univ b) ρ t hρ using 1
      refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
      show ρ • sphereVec _ = fderiv ℝ (shellMap T (cmp b)) (ρ, t, place b) (0, 0, Complex.I)
      rw [fderiv_shellMap, zero_smul, zero_add]
      exact congrArg (ρ • ·) (BraidShell.field_eq T (cmp b) (place b) Complex.I t)
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hb' : ∀ q, (Ball.affine 0 (1 / 2) hhalf).toFun q = (1 / 2 : ℝ) • q := fun q => zero_add _
  have hstd : Ball.affine 0 1 one_pos = Ball.standard := by
    simp only [Ball.affine, Ball.standard, Ball.mk.injEq]
    funext p
    simp
  have hshell : ∀ z ∈ S.carrier, 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1 := fun z hz =>
    (h.mem_shell T (hc ▸ hz)).1
  refine ⟨{
    ball := fun _ => Ball.affine 0 (1 / 2) hhalf
    surface := S
    disjoint' := fun i j hne => absurd (Subsingleton.elim i j) hne
    inter_image' := fun _ => ?_
    crosses' := fun _ => hcr hhalf (.inl rfl)
    image_subset' := fun _ => ?_
    carrier_subset' := fun z hz => mem_closedBall_zero_iff.2 (hshell z hz).2
    crosses_standard' := hstd ▸ hcr one_pos (.inr rfl)
    boundary_eq' := ?_ }, hb', hc, ⟨fun q _ => hb' q, ⟨1 / 8, by norm_num, fun p r hr => ?_⟩,
      ⟨1 / 8, by norm_num, fun p r hr => ?_⟩, fun y hy => (h.mem_shell T (hc ▸ hy)).2⟩⟩
  · refine Subset.antisymm ?_ fun x hx => ?_
    · rintro z ⟨hz, q, hq, rfl⟩
      have hq1 := (hshell _ hz).1
      rw [hb', norm_smul, Real.norm_of_nonneg (by norm_num)] at hq1
      have hqs : q ∈ sphere (0 : E4) 1 := mem_sphere_zero_iff_norm.2
        (le_antisymm (mem_closedBall_zero_iff.1 hq) (by linarith))
      exact (hcr hhalf (.inl rfl)).1 ▸ ⟨hz, ⟨q, hqs⟩, rfl⟩
    · rw [← (hcr hhalf (.inl rfl)).1] at hx
      obtain ⟨hx1, p, rfl⟩ := hx
      exact ⟨hx1, p, sphere_subset_closedBall p.2, rfl⟩
  · rintro _ ⟨q, hq, rfl⟩
    rw [mem_ball_zero_iff, hb', norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [mem_closedBall_zero_iff.1 hq]
  · rw [hb, iUnion_const, hK.carrier_eq]
    ext z
    simp only [mem_iUnion, mem_union]
    constructor
    · rintro ⟨b, _, ⟨q, ⟨hq2, hq⟩, rfl⟩, rfl⟩
      rcases ringFun_eq_zero_iff.1 hq with hn' | hn'
      · refine .inr ⟨T (cmp b) (q.1.arg, place b), ⟨b, _, rfl⟩, ?_⟩
        simp only [sheetMap, lift_apply, hq2, hn', Complex.ofReal_zero, add_zero]
        exact hb' _
      · refine .inl ⟨T (cmp b) (q.1.arg, place b), ⟨b, _, rfl⟩, ?_⟩
        simp only [sheetMap, lift_apply, hq2, hn', Complex.ofReal_zero, add_zero]
        exact (one_smul ℝ _).symm
    · have hmem : ∀ (b : σ) (ρ t : ℝ), ρ = 1 / 2 ∨ ρ = 1 → ∃ c,
          ρ • (T (cmp b) (t, place b) : E4) ∈
            sheetMap T (cmp c) (place c) '' (lift '' {q | q.2 = 0 ∧ ringFun q = 0}) :=
        fun b ρ t hρ => by
        have hρ0 : 0 < ρ := by rcases hρ with rfl | rfl <;> norm_num
        refine ⟨b, lift ((ρ : ℂ) * Complex.exp (t * Complex.I), 0), ⟨_, ⟨rfl, ?_⟩, rfl⟩, ?_⟩
        · refine ringFun_eq_zero_iff.2 ?_
          simpa [Complex.norm_exp_ofReal_mul_I, abs_of_pos hρ0] using hρ
        · rw [lift_apply, Complex.ofReal_zero, sheetMap_polar T _ _ hρ0, add_zero]
          rfl
      rintro (⟨_, ⟨b, t, rfl⟩, rfl⟩ | ⟨_, ⟨b, t, rfl⟩, rfl⟩)
      · simpa [Ball.sphereMap, Ball.standard] using hmem b 1 t (.inr rfl)
      · simpa [Ball.sphereMap, Ball.affine] using hmem b (1 / 2) t (.inl rfl)
  · rw [show S.carrier = _ from rfl]
    exact hkey ⟨hr.1, by linarith [hr.2]⟩ (.inl (by linarith [hr.2])) p
  · exact hkey ⟨by linarith [hr.1], hr.2⟩ (.inr (by linarith [hr.1])) p

end IsRoomy

end Lasagna

end
