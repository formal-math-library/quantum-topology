/-
The surface of two opposite pages of an open book.
-/
import Canon.Lemmas.FloerApplications.Contact.PageTurn
import Canon.Lemmas.Manifold.RegularLevelTube.LevelSet
import Canon.Lemmas.Manifold.RegularLevelTube.Orientation
import Canon.Lemmas.Manifold.RegularLevelTube.Tube
import Canon.Other.Proofs.Lemmas.Manifold.LevelDomain

/-!
# The double of a page

The pages of angle `0` and `π` of an open book make, with the binding, the regular zero level of
a smooth height: the imaginary part of the angle, weighted by the radius near the binding, where
the height is the imaginary part of the disc coordinate.  So they form a closed smooth surface
with a collar on whose two sides the angle is above and below the real axis.

## Main definitions

* `FarFloer.Contact.bookHeight π T`: the height.

## Main results

* `FarFloer.Contact.contMDiff_bookHeight`, `FarFloer.Contact.mfderiv_bookHeight_ne_zero`.
* `FarFloer.Contact.exists_doubleSurface`: the surface and its collar.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Contact

/-- A radius that is the identity up to a half and one from one on. -/
def radialWeight (r : ℝ) : ℝ :=
  1 + (r - 1) * (1 - Real.smoothTransition (2 * r - 1))

/-- The weight is smooth. -/
theorem contDiff_radialWeight : ContDiff ℝ ∞ radialWeight :=
  contDiff_const.add ((contDiff_id.sub contDiff_const).mul (contDiff_const.sub
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))))

/-- Up to a half the weight is the radius. -/
theorem radialWeight_of_le {r : ℝ} (h : r ≤ 1 / 2) : radialWeight r = r := by
  rw [radialWeight, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- From one on the weight is one. -/
theorem radialWeight_of_one_le {r : ℝ} (h : 1 ≤ r) : radialWeight r = 1 := by
  rw [radialWeight, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- Off the centre the weight is positive. -/
theorem radialWeight_pos {r : ℝ} (h : 0 < r) : 0 < radialWeight r := by
  rcases le_or_gt 1 r with h1 | h1
  · rw [radialWeight_of_one_le h1]
    exact one_pos
  · have h0 := Real.smoothTransition.nonneg (2 * r - 1)
    have h2 := Real.smoothTransition.le_one (2 * r - 1)
    rw [radialWeight]
    nlinarith

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n}

open scoped Classical in
/-- The imaginary part of the angle, weighted by the radius in the tubes. -/
def bookHeight (π : M → ℂ) (T : Knot.Tube L) (x : M) : ℝ :=
  if h : ∃ i, ∃ p : ℝ × ℂ, T i p = x then
    radialWeight ‖h.choose_spec.choose.2‖ * (π x).im
  else (π x).im

variable {π : M → ℂ} {T : Knot.Tube L}

/-- In a tube the height is the weight times the imaginary part of the angle. -/
theorem bookHeight_apply (i : Fin n) (p : ℝ × ℂ) :
    bookHeight π T (T i p) = radialWeight ‖p.2‖ * (π (T i p)).im := by
  have h : ∃ j, ∃ q : ℝ × ℂ, T j q = T i p := ⟨i, p, rfl⟩
  rw [bookHeight, dif_pos h,
    show h.choose_spec.choose.2 = p.2 from (T.injective h.choose_spec.choose_spec).2.1]

/-- At a small radius the height is the imaginary part of the disc coordinate. -/
theorem bookHeight_eq_im (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ))
    (i : Fin n) {p : ℝ × ℂ} (hp : ‖p.2‖ ≤ 1 / 2) : bookHeight π T (T i p) = p.2.im := by
  rw [bookHeight_apply, radialWeight_of_le hp]
  rcases eq_or_ne p.2 0 with h | h
  · simp [h]
  · rw [show T i p = T i (p.1, p.2) from rfl, hπ i p.1 p.2 h, Complex.div_ofReal_im]
    field_simp

/-- Off the binding the height is a positive multiple of the imaginary part of the angle. -/
theorem exists_pos_bookHeight_eq {x : M} (hx : x ∉ ⋃ i, range (L i)) :
    ∃ c : ℝ, 0 < c ∧ bookHeight π T x = c * (π x).im := by
  classical
  by_cases h : ∃ i, ∃ p : ℝ × ℂ, T i p = x
  · obtain ⟨i, p, rfl⟩ := h
    refine ⟨_, radialWeight_pos (norm_pos_iff.2 fun h0 => hx ?_), bookHeight_apply i p⟩
    exact mem_iUnion.2 ⟨i, p.1, by rw [← T.core i, ← h0]⟩
  · exact ⟨1, one_pos, by rw [bookHeight, dif_neg h, one_mul]⟩

/-- The height is not negative just on the binding and over the upper half of the circle. -/
theorem nonneg_bookHeight_iff (x : M) :
    0 ≤ bookHeight π T x ↔ x ∈ ⋃ i, range (L i) ∨ 0 ≤ (π x).im := by
  by_cases hx : x ∈ ⋃ i, range (L i)
  · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    refine iff_of_true ?_ (Or.inl hx)
    rw [← T.core i t, bookHeight_apply, radialWeight_of_le (by norm_num)]
    simp
  · obtain ⟨c, hc, he⟩ := exists_pos_bookHeight_eq (T := T) (π := π) hx
    rw [he, mul_nonneg_iff_of_pos_left hc]
    exact (or_iff_right hx).symm

/-- The height is not positive just on the binding and over the lower half of the circle. -/
theorem bookHeight_nonpos_iff (x : M) :
    bookHeight π T x ≤ 0 ↔ x ∈ ⋃ i, range (L i) ∨ (π x).im ≤ 0 := by
  by_cases hx : x ∈ ⋃ i, range (L i)
  · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    refine iff_of_true ?_ (Or.inl hx)
    rw [← T.core i t, bookHeight_apply, radialWeight_of_le (by norm_num)]
    simp
  · obtain ⟨c, hc, he⟩ := exists_pos_bookHeight_eq (T := T) (π := π) hx
    rw [he, mul_nonpos_iff]
    constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      exacts [Or.inr h, absurd h hc.not_ge]
    · exact fun h => Or.inl ⟨hc.le, h.resolve_left hx⟩

/-- The zero level is the binding with the pages of angle `0` and `π`. -/
theorem bookHeight_eq_zero_iff (hone : ∀ x ∉ ⋃ i, range (L i), ‖π x‖ = 1) (x : M) :
    bookHeight π T x = 0 ↔ x ∈ ⋃ i, range (L i) ∨ π x = 1 ∨ π x = -1 := by
  rw [le_antisymm_iff, bookHeight_nonpos_iff, nonneg_bookHeight_iff]
  by_cases hx : x ∈ ⋃ i, range (L i)
  · exact iff_of_true ⟨Or.inl hx, Or.inl hx⟩ (Or.inl hx)
  rw [or_iff_right hx, or_iff_right hx, or_iff_right hx, ← le_antisymm_iff]
  constructor
  · intro h
    have h1 : |(π x).re| = 1 := by rw [Complex.abs_re_eq_norm.2 h, hone x hx]
    rcases eq_or_eq_neg_of_abs_eq h1 with h2 | h2
    · exact Or.inl (Complex.ext h2 h)
    · exact Or.inr (Complex.ext h2 (by simp [h]))
  · rintro (h | h) <;> simp [h]

variable [IsManifold (𝓡 3) ∞ M]

/-- **The height is smooth.** -/
theorem contMDiff_bookHeight [T2Space M]
    (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (bookHeight π T) := by
  intro x
  have him : ∀ y ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun z => (π z).im) y :=
    fun y hy => Complex.imCLM.contDiff.contMDiff.contMDiffAt.comp y (hsm y hy)
  by_cases h : ∃ i, ∃ p : ℝ × ℂ, T i p = x
  · obtain ⟨i, p, rfl⟩ := h
    set l := isLocalDiffeomorphAt_tube T i p with hl
    have hs : l.localInverse.source ∈ 𝓝 (T i p) :=
      l.localInverse.open_source.mem_nhds l.localInverse_mem_source
    have hg : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun y => (l.localInverse y).2) (T i p) :=
      contMDiffAt_snd.comp _ (l.localInverse_contMDiffOn.contMDiffAt hs)
    have hgp : (l.localInverse (T i p)).2 = p.2 :=
      congrArg Prod.snd (l.localInverse_left_inv l.localInverse_mem_target)
    have he : ∀ᶠ y in 𝓝 (T i p), T i (l.localInverse y) = y := by
      filter_upwards [hs] with y hy using l.localInverse_right_inv hy
    by_cases hp : p.2 = 0
    · refine (Complex.imCLM.contDiff.contMDiff.contMDiffAt.comp _ hg).congr_of_eventuallyEq ?_
      have hsmall : ∀ᶠ y in 𝓝 (T i p), ‖(l.localInverse y).2‖ < 1 / 2 :=
        hg.continuousAt.norm.eventually_lt continuousAt_const (by rw [hgp, hp]; norm_num)
      filter_upwards [he, hsmall] with y hy hy'
      rw [comp_apply, Complex.imCLM_apply, ← bookHeight_eq_im hπ i hy'.le, hy]
    · have hxB := notMem_iUnion_range_of_ne_zero T i p.1 hp
      have hn : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞
          (fun y => radialWeight ‖(l.localInverse y).2‖) (T i p) :=
        ContMDiffAt.comp (g := radialWeight ∘ norm) (f := fun y => (l.localInverse y).2)
          (T i p) (contDiff_radialWeight.contDiffAt.comp _
            (contDiffAt_norm ℝ (show (l.localInverse (T i p)).2 ≠ 0 by rwa [hgp]))).contMDiffAt hg
      refine (hn.mul (him _ hxB)).congr_of_eventuallyEq ?_
      filter_upwards [he] with y hy
      show _ = radialWeight ‖(l.localInverse y).2‖ * (π y).im
      conv_lhs => rw [← hy, bookHeight_apply, hy]
  · have hx : x ∈ T.closedTubeᶜ := fun hx => by
      obtain ⟨j, q, -, hq⟩ := mem_iUnion.1 hx
      exact h ⟨j, q, hq⟩
    have hxB : x ∉ ⋃ i, range (L i) := fun hb => h <| by
      obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hb
      exact ⟨j, (s, 0), T.core j s⟩
    refine (him x hxB).congr_of_eventuallyEq ?_
    filter_upwards [T.isCompact_closedTube.isClosed.isOpen_compl.mem_nhds hx] with y hy
    by_cases hy' : ∃ i, ∃ p : ℝ × ℂ, T i p = y
    · obtain ⟨j, q, rfl⟩ := hy'
      rw [bookHeight_apply, radialWeight_of_one_le, one_mul]
      by_contra hq
      exact hy (mem_iUnion.2 ⟨j, q, ⟨mem_univ _, by simpa using (not_le.1 hq).le⟩, rfl⟩)
    · rw [bookHeight, dif_neg hy']

/-- **The zero level is regular.** -/
theorem mfderiv_bookHeight_ne_zero [T2Space M]
    (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ))
    {x : M} (hx : bookHeight π T x = 0) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (bookHeight π T) x ≠ 0 := by
  have hf := contMDiff_bookHeight (fun y hy => (hsm y hy).1) hπ
  intro hzero
  by_cases hxB : x ∈ ⋃ i, range (L i)
  · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hxB
    -- along the imaginary axis of the disc the height is the parameter
    set c : ℝ → M := fun s => T i (t, (s : ℂ) * Complex.I) with hc
    have hcd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) c 0 :=
      ((T.contMDiff i).mdifferentiableAt (by simp)).comp 0
        (mdifferentiableAt_const.prodMk
          ((Complex.ofRealCLM.differentiableAt.mul_const Complex.I).mdifferentiableAt))
    have he : bookHeight π T ∘ c =ᶠ[𝓝 0] id := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (one_half_pos (α := ℝ))] with s hs
      rw [comp_apply, hc, bookHeight_eq_im hπ i (p := (t, (s : ℂ) * Complex.I))]
      · simp
      · simp only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one]
        simpa using (mem_ball_zero_iff.1 hs).le
    have hc0 : c 0 = L i t := by simp [hc, T.core]
    have h1 := mfderiv_comp_apply (0 : ℝ)
      ((hf (c 0)).mdifferentiableAt (by simp)) hcd (1 : ℝ)
    rw [he.mfderiv_eq, mfderiv_id, hc0, hzero] at h1
    exact one_ne_zero (α := ℝ) h1
  · obtain ⟨hs, hone, hd⟩ := hsm x hxB
    have hre : π x = 1 ∨ π x = -1 :=
      ((bookHeight_eq_zero_iff (fun y hy => (hsm y hy).2.1) x).1 hx).resolve_left hxB
    set d : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x with hd'
    set B := ⋃ i, range (L i)
    have hO : Bᶜ ∈ 𝓝 x := L.isClosed_carrier.isOpen_compl.mem_nhds hxB
    -- a curve along which the angle turns
    obtain ⟨u, hu⟩ : ∃ u, d u ≠ 0 := by
      by_contra! h
      exact hd (ContinuousLinearMap.ext h)
    have hπd := hs.mdifferentiableAt (n := ∞) (by simp)
    have hperp : ∀ v, (d v).re = 0 := fun v => by
      have he : (fun z => ‖π z‖ ^ 2) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
        filter_upwards [hO] with z hz
        rw [(hsm z hz).2.1, one_pow]
      have h1 := mfderiv_comp_apply (g := fun z : ℂ => ‖z‖ ^ 2) (f := π) x
        (differentiableAt_id.norm_sq ℝ).mdifferentiableAt hπd v
      rw [show (fun z : ℂ => ‖z‖ ^ 2) ∘ π = fun z => ‖π z‖ ^ 2 from rfl, he.mfderiv_eq,
        mfderiv_const, mfderiv_eq_fderiv, fderiv_norm_sq_apply] at h1
      have h2 : (0 : ℝ) = (2 • innerSL ℝ (π x)) (d v) := h1
      simp only [smul_apply, innerSL_apply_apply, nsmul_eq_mul, Complex.inner] at h2
      rcases hre with h | h <;> simpa [h] using h2.symm
    have him : (d u).im ≠ 0 := fun h => hu (Complex.ext (hperp u) h)
    -- the height is a positive multiple of the imaginary part, which vanishes at the point
    obtain ⟨g, hg, hgx, hge⟩ : ∃ g : M → ℝ, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g x ∧ 0 < g x ∧
        bookHeight π T =ᶠ[𝓝 x] fun y => g y * (π y).im := by
      by_cases h : ∃ i, ∃ p : ℝ × ℂ, T i p = x
      · obtain ⟨i, p, rfl⟩ := h
        set l := isLocalDiffeomorphAt_tube T i p
        have hs' : l.localInverse.source ∈ 𝓝 (T i p) :=
          l.localInverse.open_source.mem_nhds l.localInverse_mem_source
        have hp : p.2 ≠ 0 := fun h0 => hxB (mem_iUnion.2 ⟨i, p.1, by rw [← T.core i, ← h0]⟩)
        have hgp : (l.localInverse (T i p)).2 = p.2 :=
          congrArg Prod.snd (l.localInverse_left_inv l.localInverse_mem_target)
        refine ⟨fun y => radialWeight ‖(l.localInverse y).2‖, ?_, ?_, ?_⟩
        · exact (ContMDiffAt.comp (g := radialWeight ∘ norm) (f := fun y => (l.localInverse y).2)
            (T i p) (contDiff_radialWeight.contDiffAt.comp _
              (contDiffAt_norm ℝ (show (l.localInverse (T i p)).2 ≠ 0 by rwa [hgp]))).contMDiffAt
            (contMDiffAt_snd.comp _
              (l.localInverse_contMDiffOn.contMDiffAt hs'))).mdifferentiableAt (n := ∞) (by simp)
        · beta_reduce
          rw [hgp]
          exact radialWeight_pos (norm_pos_iff.2 hp)
        · filter_upwards [hs'] with y hy
          conv_lhs => rw [← l.localInverse_right_inv hy, bookHeight_apply,
            l.localInverse_right_inv hy]
      · refine ⟨fun _ => 1, mdifferentiableAt_const, one_pos, ?_⟩
        have hx' : x ∈ T.closedTubeᶜ := fun hx' => by
          obtain ⟨j, q, -, hq⟩ := mem_iUnion.1 hx'
          exact h ⟨j, q, hq⟩
        filter_upwards [T.isCompact_closedTube.isClosed.isOpen_compl.mem_nhds hx'] with y hy
        by_cases hy' : ∃ i, ∃ p : ℝ × ℂ, T i p = y
        · obtain ⟨j, q, rfl⟩ := hy'
          rw [bookHeight_apply, radialWeight_of_one_le]
          by_contra hq
          exact hy (mem_iUnion.2 ⟨j, q, ⟨mem_univ _, by simpa using (not_le.1 hq).le⟩, rfl⟩)
        · rw [bookHeight, dif_neg hy', one_mul]
    have himd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (π y).im) x :=
      Complex.imCLM.mdifferentiableAt.comp x hπd
    have h0 : (π x).im = 0 := by rcases hre with h | h <;> simp [h]
    have h2 := mfderiv_comp_apply (g := Complex.imCLM) (f := π) x
      Complex.imCLM.mdifferentiableAt hπd u
    rw [Complex.imCLM.mfderiv_eq] at h2
    have h3 := congrArg (fun (D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) => D u)
      ((hg.hasMFDerivAt.mul himd.hasMFDerivAt).congr_of_eventuallyEq hge).mfderiv
    rw [hzero] at h3
    replace h3 : (0 : ℝ) = g x * (d u).im := by
      refine h3.trans ?_
      show g x * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (π y).im) x u) +
        (π x).im * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x u) = _
      rw [h0]
      have h2' : (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (π y).im) x u) = (d u).im := h2
      exact (congrArg₂ (· + ·) (congrArg (g x * ·) h2') (zero_mul _)).trans (add_zero _)
    rcases mul_eq_zero.1 h3.symm with h | h
    exacts [hgx.ne' h, him h]

/-- **The double of a page.**  The pages of angle `0` and `π` with the binding form a closed
smooth surface with a collar that has the lower half of the book on the non-positive side; a map
into it is smooth where its composition with the inclusion is. -/
theorem exists_doubleSurface [T2Space M] [CompactSpace M] (o : Manifold.Orientation (𝓡 3) M)
    (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) X)
      (_ : IsManifold (𝓡 2) ∞ X) (_ : CompactSpace X) (_ : T2Space X) (ι : X → M)
      (C : X × ℝ → M),
      Nonempty (Manifold.Orientation (𝓡 2) X) ∧
      IsEmbedding ι ∧ ContMDiff (𝓡 2) (𝓡 3) ∞ ι ∧
      (∀ y, Injective (mfderiv (𝓡 2) (𝓡 3) ι y)) ∧
      range ι = {q | q ∈ (⋃ i, range (L i)) ∨ π q = 1 ∨ π q = -1} ∧
      IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ C ∧ Injective C ∧
      (∀ y, C (y, 0) = ι y) ∧
      (∀ y t, C (y, t) ∈ {q | q ∈ (⋃ i, range (L i)) ∨ (π q).im ≤ 0} ↔ t ≤ 0) ∧
      (∀ y t, C (y, t) ∈ {q | q ∈ (⋃ i, range (L i)) ∨ 0 ≤ (π q).im} ↔ 0 ≤ t) ∧
      ∀ {E H P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
        {J : ModelWithCorners ℝ E H} [TopologicalSpace P] [ChartedSpace H P] {g : P → X}
        {s : Set P}, ContMDiffOn J (𝓡 3) ∞ (ι ∘ g) s → ContMDiffOn J (𝓡 2) ∞ g s := by
  set f := bookHeight π T with hfdef
  have hf := contMDiff_bookHeight (fun y hy => (hsm y hy).1) hπ
  let F : Fin 1 → M → ℝ := fun _ => f
  have h : Manifold.IsRegularZeroSet (𝓡 3) 2 F :=
    { contMDiff := fun _ => hf
      isInteriorPoint := fun _ _ => BoundarylessManifold.isInteriorPoint
      finrank_eq := by simp
      surjective := fun x hx w => by
        let D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ :=
          (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x).toLinearMap
        have hD : D ≠ 0 := fun h0 => mfderiv_bookHeight_ne_zero hsm hπ (hx 0)
          (ContinuousLinearMap.ext fun v => LinearMap.congr_fun h0 v)
        obtain ⟨v, hv⟩ := LinearMap.surjective_of_ne_zero hD (w 0)
        exact ⟨v, fun l => hv.trans (congrArg w (Subsingleton.elim 0 l))⟩ }
  let _ := h.chartedSpace
  have := h.isManifold
  have : CompactSpace (Manifold.zeroSet F) :=
    isCompact_iff_compactSpace.1 h.isClosed.isCompact
  obtain ⟨δ, U, hδ, -, hU, hU0, hUl, -, -, -⟩ := h.exists_tube one_pos
    (IsClosed.isCompact (by
      simp only [ofPred_forall]
      exact isClosed_iInter fun _ => isClosed_le hf.continuous.abs continuous_const))
    fun _ _ => BoundarylessManifold.isInteriorPoint
  have hinj : ∀ y : Manifold.zeroSet F,
      Injective (mfderiv (𝓡 2) (𝓡 3) (Subtype.val : Manifold.zeroSet F → M) y) := by
    intro y
    have hl := hUl ((0 : Fin 1 → ℝ), y) fun l => by simpa using hδ
    have hcomp := HasMFDerivAt.comp (g := U) (f := fun z => ((0 : Fin 1 → ℝ), z)) y
      ((hU _).mdifferentiableAt (n := ∞) (by simp)).hasMFDerivAt
      ((hasMFDerivAt_const (0 : Fin 1 → ℝ) y).prodMk (hasMFDerivAt_id y))
    rw [show U ∘ (fun z => ((0 : Fin 1 → ℝ), z)) = Subtype.val from funext hU0] at hcomp
    rw [hcomp.mfderiv]
    refine Injective.comp (g := mfderiv (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 2)) (𝓡 3) U (0, y)) ?_
      fun a b e => congrArg Prod.snd e
    rw [← IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe hl (by simp)]
    exact (hl.mfderivToContinuousLinearEquiv (by simp)).injective
  have hrange : range (Subtype.val : Manifold.zeroSet F → M) = f ⁻¹' {0} := by
    rw [Subtype.range_coe]
    ext x
    exact ⟨fun hx => hx 0, fun hx _ => hx⟩
  obtain ⟨η, hη, C, hC, hCi, hC0, hCh⟩ := Canon.exists_levelCollar hf h.contMDiff_val
    Subtype.val_injective hinj hrange fun y =>
      mfderiv_bookHeight_ne_zero hsm hπ (hrange.le (mem_range_self y))
  refine ⟨Manifold.zeroSet F, inferInstance, h.chartedSpace, h.isManifold, inferInstance,
    inferInstance, Subtype.val, C, ?_, IsEmbedding.subtypeVal, h.contMDiff_val, hinj, ?_, hC, hCi,
    hC0, fun y t => ?_, fun y t => ?_, ?_⟩
  · have : LocallyConnectedSpace (Manifold.zeroSet F) :=
      ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
    obtain ⟨R, -⟩ := Manifold.Orientation.exists_preservesAt_cube_prod o
      (Manifold.Orientation.ofModel 𝓘(ℝ, Fin 1 → ℝ)
        (Module.finBasis ℝ (Fin 1 → ℝ)).orientation) hδ hUl
    exact ⟨R⟩
  · rw [hrange]
    ext x
    exact bookHeight_eq_zero_iff (fun z hz => (hsm z hz).2.1) x
  · rw [mem_ofPred_eq, ← bookHeight_nonpos_iff (T := T) (π := π), hCh,
      Canon.collarHeight_nonpos_iff hη]
  · rw [mem_ofPred_eq, ← nonneg_bookHeight_iff (T := T) (π := π), hCh,
      Canon.collarHeight_nonneg_iff hη]
  · intro E H P _ _ _ J _ _ g s hg
    exact h.contMDiffOn_of_comp_val hg

end FarFloer.Contact
