/-
Null squares from squares whose sides lie in the wall.
-/
import Canon.Bridge.Proofs.Skein.Marked.Collar.Lift
import Canon.Bridge.Proofs.Skein.Marked.Sweep.Setting
import Canon.Bridge.Proofs.Skein.Marked.Sweep.StripExists
import Mathlib.Order.Monotone.Union

/-!
# Sides of null squares

A square on an arc of a tangle whose other three sides lie in the wall, at constant height along
the two sides at the ends, becomes a null square: its sides lift to the covering line of a strip
along the circle, and a change of parameters makes the two sides at the ends linear.

## Main results

* `Skein.MarkedBridge.exists_isNullSquare`.
-/

noncomputable section

open Set Function Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

variable {S : Canon.MarkedSurface}

/-- The inverse of an injective path on the unit interval, read at uniform speed. -/
theorem exists_uniformInverse {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hinj : InjOn f (Icc 0 1)) :
    ∃ ℓ : ℝ → ℝ, Continuous ℓ ∧ (∀ v, ℓ v ∈ Icc (0 : ℝ) 1) ∧ (∀ v ≤ 0, ℓ v = 0) ∧
      (∀ v, 1 ≤ v → ℓ v = 1) ∧ StrictMonoOn ℓ (Icc 0 1) ∧
      ∀ v ∈ Icc (0 : ℝ) 1, f (ℓ v) = f 0 + v * (f 1 - f 0) := by
  have hl : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hr : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hne : f 1 - f 0 ≠ 0 := sub_ne_zero.2 fun h => one_ne_zero (hinj hr hl h)
  set g : Icc (0 : ℝ) 1 → ℝ := fun u => (f u - f 0) / (f 1 - f 0) with hg
  have hgc : Continuous g := (hf.domRestrict.sub continuous_const).div_const _
  have hginj : Injective g := fun u v h => Subtype.ext (hinj u.2 v.2 (by
    simpa [hg, div_left_inj' hne] using h))
  set F : ℝ → ℝ := fun u => (f u - f 0) / (f 1 - f 0) with hF
  have hFc : ContinuousOn F (Icc 0 1) := (hf.sub continuousOn_const).div_const _
  have hF0 : F 0 = 0 := by simp [hF]
  have hF1 : F 1 = 1 := by simp [hF, div_self hne]
  have hFi : InjOn F (Icc 0 1) := fun u hu v hv h =>
    congrArg Subtype.val (hginj (a₁ := ⟨u, hu⟩) (a₂ := ⟨v, hv⟩) h)
  have hFm : StrictMonoOn F (Icc 0 1) :=
    hFc.strictMonoOn_of_injOn_Icc zero_le_one (by rw [hF0, hF1]; exact zero_le_one) hFi
  have hsurj : ∀ v, ∃ u ∈ Icc (0 : ℝ) 1, F u = (projIcc (0 : ℝ) 1 zero_le_one v : ℝ) := fun v =>
    intermediate_value_Icc zero_le_one hFc (by rw [hF0, hF1]; exact (projIcc _ _ _ v).2)
  choose ℓ hℓ hℓF using hsurj
  refine ⟨ℓ, ?_, hℓ, fun v hv => hFi (hℓ v) hl ?_, fun v hv => hFi (hℓ v) hr ?_, ?_,
    fun v hv => ?_⟩
  · have hemb := hgc.isClosedEmbedding hginj
    have : Continuous fun v => (⟨ℓ v, hℓ v⟩ : Icc (0 : ℝ) 1) :=
      hemb.isEmbedding.continuous_iff.2 ((continuous_subtype_val.comp
        continuous_projIcc).congr fun v => (hℓF v).symm)
    exact continuous_subtype_val.comp this
  · rw [hℓF, projIcc_of_le_left _ hv, hF0]
  · rw [hℓF, projIcc_of_right_le _ hv, hF1]
  · intro u hu v hv huv
    by_contra h
    have := hFm.monotoneOn (hℓ v) (hℓ u) (not_lt.1 h)
    rw [hℓF, hℓF, projIcc_of_mem _ hu, projIcc_of_mem _ hv] at this
    exact huv.not_ge this
  · have := hℓF v
    rw [projIcc_of_mem _ hv] at this
    simp only [hF, div_eq_iff hne] at this
    linarith

/-- The three sides of the unit square away from the bottom, as one path. -/
def sidePath (s : ℝ) : ℝ × ℝ := (min 1 (max 0 (2 - s)), min 1 (min s (3 - s)))

/-- The first third of the path runs up the right side. -/
theorem sidePath_of_le_one {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : sidePath s = (1, s) := by
  rw [sidePath, max_eq_right (by linarith [hs.2]), min_eq_left (show (1 : ℝ) ≤ 2 - s by
    linarith [hs.2]), min_eq_left (show s ≤ 3 - s by linarith [hs.2]), min_eq_right hs.2]

/-- The second third of the path runs along the top. -/
theorem sidePath_of_le_two {s : ℝ} (hs : s ∈ Icc (1 : ℝ) 2) : sidePath s = (2 - s, 1) := by
  rw [sidePath, max_eq_right (by linarith [hs.2]), min_eq_right (show (2 : ℝ) - s ≤ 1 by
    linarith [hs.1]), min_eq_left (le_min hs.1 (by linarith [hs.2]))]

/-- The last third of the path runs down the left side. -/
theorem sidePath_of_le_three {s : ℝ} (hs : s ∈ Icc (2 : ℝ) 3) : sidePath s = (0, 3 - s) := by
  rw [sidePath, max_eq_left (by linarith [hs.1]), min_eq_right zero_le_one,
    min_eq_right (show 3 - s ≤ s by linarith [hs.1]), min_eq_right (show 3 - s ≤ 1 by
    linarith [hs.1])]

/-- The path stays in the square. -/
theorem sidePath_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 3) :
    sidePath s ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
  ⟨⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩,
    ⟨le_min zero_le_one (le_min hs.1 (by linarith [hs.2])), min_le_left _ _⟩⟩

/-- The path runs over the sides and the top. -/
theorem sidePath_side {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 3) :
    (sidePath s).1 = 0 ∨ (sidePath s).1 = 1 ∨ (sidePath s).2 = 1 := by
  rcases le_total s 1 with h | h
  · simp [sidePath_of_le_one ⟨hs.1, h⟩]
  rcases le_total s 2 with h' | h'
  · simp [sidePath_of_le_two ⟨h, h'⟩]
  · simp [sidePath_of_le_three ⟨h', hs.2⟩]

/-- The path is embedded. -/
theorem injOn_sidePath : InjOn sidePath (Icc 0 3) := by
  intro u hu v hv he
  have key : ∀ {r}, r ∈ Icc (0 : ℝ) 3 → r = if (sidePath r).1 = 1 then (sidePath r).2 else
      if (sidePath r).2 = 1 then 2 - (sidePath r).1 else 3 - (sidePath r).2 := fun {r} hr => by
    rcases le_total r 1 with h | h
    · simp [sidePath_of_le_one ⟨hr.1, h⟩]
    rcases le_total r 2 with h' | h'
    · rw [sidePath_of_le_two ⟨h, h'⟩]
      simp only [if_true]
      split_ifs with h1
      · linarith
      · ring
    · rw [sidePath_of_le_three ⟨h', hr.2⟩]
      simp only [zero_ne_one, if_false]
      split_ifs with h1 <;> linarith
  rw [key hu, key hv, he]

variable {α : Canon.Skein.StatedTangle S.punctured} {i : Fin α.numArcs}

/-- **A square on an arc with its other sides in the wall gives a null square.** -/
theorem exists_isNullSquare {Q : ℝ × ℝ → S.carrier × ℝ}
    (hQ : ContinuousOn Q (Icc 0 1 ×ˢ Icc 0 1))
    (hbot : ∀ t ∈ Icc (0 : ℝ) 1, Q (t, 0) = arcCurve α i t)
    (hwall : ∀ s ∈ Icc (0 : ℝ) 3, (Q (sidePath s)).1 ∈ S.boundary)
    (hinj : InjOn (fun s => Q (sidePath s)) (Icc 0 3))
    (hflat : ∀ e : Bool, ∀ s ∈ Icc (0 : ℝ) 1, (Q (endTime e, s)).2 = (Q (endTime e, 0)).2)
    (harc : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, 0 < p.2 → Q p ∉ arcCurve α i '' Icc 0 1)
    (hoff : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, Q p ∉ otherSet α i) :
    ∃ (π : ℝ × ℝ → S.carrier) (x : α.End → ℝ × ℝ) (w : ℝ → ℝ × ℝ)
      (Q' : ℝ × ℝ → S.carrier × ℝ), IsBoundaryStrip S π ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ π stripDomain ∧ (∀ θ, depthVelocity π θ 0 ≠ 0) ∧
      (∀ θ : ℝ, Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) π stripDomain (θ, 0))) ∧
      (∀ p ∈ collarEnds π α, arcCurve α p.1 (endTime p.2) = wallMap π 0 (x p)) ∧
      IsNullSquare π α i x w Q' := by
  classical
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hsp : ∀ s ∈ Icc (0 : ℝ) 3, sidePath s ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    fun _ hs => sidePath_mem hs
  have hspc : Continuous sidePath := by unfold sidePath; fun_prop
  -- the circle and the lift of the sides
  have hPc : ContinuousOn (fun s => Q (sidePath s)) (Icc 0 3) :=
    hQ.comp hspc.continuousOn hsp
  obtain ⟨π, hπ, hπs, hπd, hπi, hπo⟩ :=
    exists_isBoundaryStrip S (hwall 0 ⟨le_rfl, by norm_num⟩)
  have hmem : ∀ s ∈ Icc (0 : ℝ) 3, (Q (sidePath s)).1 ∈ outerCircle π := fun s hs => by
    rw [hπo]
    exact (isPreconnected_Icc.image _ (continuous_fst.comp_continuousOn hPc)
      ).subset_connectedComponentIn ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩ (by
        rintro _ ⟨u, hu, rfl⟩; exact hwall u hu)
      ⟨s, hs, rfl⟩
  have h3 : ∀ s ∈ Icc (0 : ℝ) 3, s / 3 ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h3' : MapsTo (fun u : ℝ => 3 * u) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 3) := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  obtain ⟨Γ, hΓc, hΓ⟩ := hπ.exists_lift (γ := fun u => (Q (sidePath (3 * u))).1)
    ((continuous_fst.comp_continuousOn hPc).comp (by fun_prop) h3')
    fun u hu => (hπ.mem_outerCircle_iff.1 (hmem _ (h3' hu))).1
  set θ : ℝ → ℝ := fun s => (Γ (s / 3)).re with hθdef
  have hθc : ContinuousOn θ (Icc 0 3) :=
    Complex.continuous_re.comp_continuousOn (hΓc.comp (by fun_prop) h3)
  have hθ : ∀ s ∈ Icc (0 : ℝ) 3, π (θ s, 0) = (Q (sidePath s)).1 := fun s hs => by
    obtain ⟨him, he⟩ := hΓ _ (h3 s hs)
    simp only [show 3 * (s / 3) = s by ring] at he
    have h0 : (Γ (s / 3)).im = 0 := (hπ.collarStrip_mem_boundary_iff
      ⟨him.1, him.2.trans_lt one_lt_two⟩).1 (by rw [he]; exact hwall s hs)
    rw [← he, collarStrip, h0]
  set w₁ : ℝ → ℝ × ℝ := fun s => (θ s, (Q (sidePath s)).2) with hw₁
  have hw₁c : ContinuousOn w₁ (Icc 0 3) :=
    hθc.prodMk (continuous_snd.comp_continuousOn hPc)
  have hw₁Q : ∀ s ∈ Icc (0 : ℝ) 3, Q (sidePath s) = wallMap π 0 (w₁ s) := fun s hs =>
    Prod.ext (hθ s hs).symm rfl
  have hw₁i : ∀ s ∈ Icc (0 : ℝ) 3, ∀ s' ∈ Icc (0 : ℝ) 3, ∀ k : ℤ,
      w₁ s = w₁ s' + ((k : ℝ), 0) → s = s' := fun s hs s' hs' k he => by
    refine hinj hs hs' ?_
    show Q (sidePath s) = Q (sidePath s')
    rw [hw₁Q s hs, hw₁Q s' hs', he, wallMap, wallMap]
    simp only [Prod.fst_add, Prod.snd_add, add_zero]
    rw [hπ.apply_add_int (p := ((w₁ s').1, 0)) ⟨trivial, le_rfl, two_pos⟩ k]
  -- the sides at the ends are horizontal
  have hI : ∀ s ∈ Icc (0 : ℝ) 1, s ∈ Icc (0 : ℝ) 3 ∧ 3 - s ∈ Icc (0 : ℝ) 3 := fun s hs =>
    ⟨⟨hs.1, by linarith [hs.2]⟩, ⟨by linarith [hs.2], by linarith [hs.1]⟩⟩
  have hh1 : ∀ s ∈ Icc (0 : ℝ) 1, (w₁ s).2 = (w₁ 0).2 := fun s hs => by
    simp only [hw₁, sidePath_of_le_one hs, sidePath_of_le_one h0]
    exact hflat true s hs
  have hh3 : ∀ s ∈ Icc (0 : ℝ) 1, (w₁ (3 - s)).2 = (w₁ 3).2 := fun s hs => by
    have e : ∀ u ∈ Icc (0 : ℝ) 1, sidePath (3 - u) = (0, u) := fun u hu => by
      rw [sidePath_of_le_three ⟨by linarith [hu.2], by linarith [hu.1]⟩, sub_sub_cancel]
    have e0 := e 0 h0
    rw [sub_zero] at e0
    simp only [hw₁, e s hs, e0]
    exact hflat false s hs
  obtain ⟨ℓ, hℓc, hℓI, hℓ0, hℓ1, hℓm, hℓθ⟩ := exists_uniformInverse
    (hθc.mono fun s hs => (hI s hs).1) fun s hs s' hs' he =>
      hw₁i s (hI s hs).1 s' (hI s' hs').1 0 (Prod.ext (by simpa [hw₁] using he)
        (by simpa using (hh1 s hs).trans (hh1 s' hs').symm))
  obtain ⟨ℓ', hℓ'c, hℓ'I, hℓ'0, hℓ'1, hℓ'm, hℓ'θ⟩ := exists_uniformInverse
    (f := fun s => θ (3 - s)) (hθc.comp (by fun_prop) fun s hs => (hI s hs).2)
    fun s hs s' hs' he => by
      have := hw₁i _ (hI s hs).2 _ (hI s' hs').2 0 (Prod.ext (by simpa [hw₁] using he)
        (by simpa using (hh3 s hs).trans (hh3 s' hs').symm))
      linarith
  set c : ℝ → ℝ := fun u => max 0 (min u 1) with hc
  have hc0 : ∀ u ≤ 0, c u = 0 := fun u hu => max_eq_left ((min_le_left _ _).trans hu)
  have hc1 : ∀ u, 1 ≤ u → c u = 1 := fun u hu => by
    simp only [hc, min_eq_right hu, max_eq_right zero_le_one]
  have hcI : ∀ u ∈ Icc (0 : ℝ) 1, c u = u := fun u hu => by
    simp only [hc, min_eq_left hu.2, max_eq_right hu.1]
  set ψ : ℝ → ℝ := fun s => ℓ s + c (s - 1) + (1 - ℓ' (3 - s)) with hψ
  have hψ1 : ∀ s ∈ Icc (0 : ℝ) 1, ψ s = ℓ s := fun s hs => by
    simp only [hψ, hc0 _ (show s - 1 ≤ 0 by linarith [hs.2]),
      hℓ'1 _ (show 1 ≤ 3 - s by linarith [hs.2]), sub_self, add_zero]
  have hψ2 : ∀ s ∈ Icc (1 : ℝ) 2, ψ s = s := fun s hs => by
    simp only [hψ, hℓ1 _ hs.1, hcI _ (show s - 1 ∈ Icc (0 : ℝ) 1 from
      ⟨by linarith [hs.1], by linarith [hs.2]⟩), hℓ'1 _ (show 1 ≤ 3 - s by linarith [hs.2])]
    ring
  have hψ3 : ∀ s ∈ Icc (2 : ℝ) 3, ψ s = 3 - ℓ' (3 - s) := fun s hs => by
    simp only [hψ, hℓ1 _ (show 1 ≤ s by linarith [hs.1]),
      hc1 _ (show 1 ≤ s - 1 by linarith [hs.1])]
    ring
  have hψI : ∀ s, ψ s ∈ Icc (0 : ℝ) 3 := fun s => by
    have h := hℓI s
    have h' := hℓ'I (3 - s)
    have hl : 0 ≤ c (s - 1) := le_max_left _ _
    have hu : c (s - 1) ≤ 1 := max_le zero_le_one (min_le_right _ _)
    exact ⟨by simp only [hψ]; linarith [h.1, h'.2], by simp only [hψ]; linarith [h.2, h'.1]⟩
  have hψm : StrictMonoOn ψ (Icc 0 3) := by
    have m1 : StrictMonoOn ψ (Icc 0 1) := fun u hu v hv huv => by
      rw [hψ1 u hu, hψ1 v hv]; exact hℓm hu hv huv
    have m2 : StrictMonoOn ψ (Icc 1 2) := fun u hu v hv huv => by
      rw [hψ2 u hu, hψ2 v hv]; exact huv
    have m3 : StrictMonoOn ψ (Icc 2 3) := fun u hu v hv huv => by
      rw [hψ3 u hu, hψ3 v hv]
      linarith [hℓ'm ⟨by linarith [hv.2], by linarith [hv.1]⟩
        ⟨by linarith [hu.2], by linarith [hu.1]⟩ (by linarith : 3 - v < 3 - u)]
    have m12 := StrictMonoOn.union m1 m2 (isGreatest_Icc zero_le_one) (isLeast_Icc one_le_two)
    rw [Icc_union_Icc_eq_Icc zero_le_one one_le_two] at m12
    have m := StrictMonoOn.union m12 m3 (isGreatest_Icc zero_le_two) (isLeast_Icc (by norm_num))
    rwa [Icc_union_Icc_eq_Icc zero_le_two (by norm_num)] at m
  set M : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, (1 - p.1) * ℓ' p.2 + p.1 * ℓ p.2) with hM
  have hMm : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, M p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    fun p hp => ⟨hp.1, by
      have := hℓI p.2; have := hℓ'I p.2
      constructor <;> simp only [hM] <;> nlinarith [hp.1.1, hp.1.2, (hℓI p.2).1, (hℓI p.2).2,
        (hℓ'I p.2).1, (hℓ'I p.2).2]⟩
  have hMpos : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, 0 < p.2 → 0 < (M p).2 := fun p hp h => by
    have a := hℓm h0 hp.2 h
    have a' := hℓ'm h0 hp.2 h
    rw [hℓ0 0 le_rfl] at a
    rw [hℓ'0 0 le_rfl] at a'
    simp only [hM]
    rcases hp.1.1.eq_or_lt with h' | h'
    · rw [← h']; linarith
    · nlinarith [mul_pos h' a, mul_nonneg (sub_nonneg.2 hp.1.2) a'.le]
  set w : ℝ → ℝ × ℝ := fun s => w₁ (ψ s) with hw
  set Q' : ℝ × ℝ → S.carrier × ℝ := fun p => Q (M p) with hQ'
  have hbot' : ∀ t ∈ Icc (0 : ℝ) 1, Q' (t, 0) = arcCurve α i t := fun t ht => by
    simp only [hQ', hM, hℓ0 0 le_rfl, hℓ'0 0 le_rfl, mul_zero, add_zero]
    exact hbot t ht
  have hright : ∀ s ∈ Icc (0 : ℝ) 1, Q' (1, s) = wallMap π 0 (w s) := fun s hs => by
    simp only [hQ', hM, hw, sub_self, zero_mul, one_mul, zero_add]
    rw [← sidePath_of_le_one (hℓI s), ← hψ1 s hs, hw₁Q _ (hψI s)]
  have htop : ∀ s ∈ Icc (0 : ℝ) 1, Q' (1 - s, 1) = wallMap π 0 (w (1 + s)) := fun s hs => by
    have hm : 1 + s ∈ Icc (1 : ℝ) 2 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    simp only [hQ', hM, hw, hℓ1 1 le_rfl, hℓ'1 1 le_rfl, hψ2 _ hm, mul_one]
    rw [← hw₁Q _ ⟨by linarith [hs.1], by linarith [hs.2]⟩, sidePath_of_le_two hm]
    congr 2 <;> ring
  have hleft : ∀ s ∈ Icc (0 : ℝ) 1, Q' (0, 1 - s) = wallMap π 0 (w (2 + s)) := fun s hs => by
    have hm : 2 + s ∈ Icc (2 : ℝ) 3 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    simp only [hQ', hM, hw]
    rw [← hw₁Q _ (hψI _), hψ3 _ hm, sidePath_of_le_three ⟨by linarith [(hℓ'I (3 - (2 + s))).2],
      by linarith [(hℓ'I (3 - (2 + s))).1]⟩]
    congr 2
    rw [sub_sub_cancel, zero_mul, sub_zero, one_mul, add_zero,
      show (3 : ℝ) - (2 + s) = 1 - s by ring]
  have hsq : ∀ s ∈ Icc (0 : ℝ) 3, ∃ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      Q p = wallMap π 0 (w s) := fun s hs => ⟨_, hsp _ (hψI s), hw₁Q _ (hψI s)⟩
  -- the coordinates of the ends
  have hends : ∀ p : α.End, p ∈ collarEnds π α → ∃ y : ℝ × ℝ,
      arcCurve α p.1 (endTime p.2) = wallMap π 0 y := fun p hp => by
    obtain ⟨⟨t, r⟩, ⟨-, rfl : r = 0⟩, he⟩ := hp
    exact ⟨(t, (arcCurve α p.1 (endTime p.2)).2), Prod.ext he.symm rfl⟩
  choose! x₀ hx₀ using hends
  have hwi : ∀ b : Bool, arcCurve α i (endTime b) = wallMap π 0 (w (cond b 0 3)) := fun b => by
    cases b
    · have := hleft 1 h1
      rw [sub_self] at this
      rw [show endTime false = 0 from rfl, ← hbot' 0 h0, this, show (2 : ℝ) + 1 = 3 by norm_num]
      rfl
    · rw [show endTime true = 1 from rfl, ← hbot' 1 h1]
      exact hright 0 h0
  set x : α.End → ℝ × ℝ := fun p => if p.1 = i then w (cond p.2 0 3) else x₀ p with hx
  have hxspec : ∀ p ∈ collarEnds π α, arcCurve α p.1 (endTime p.2) = wallMap π 0 (x p) :=
    fun p hp => by
      by_cases h : p.1 = i
      · simp only [hx, if_pos h]; rw [h]; exact hwi p.2
      · simp only [hx, if_neg h]; exact hx₀ p hp
  refine ⟨π, x, w, Q', hπ, hπs, fun t => (hπd t).ne', hπi, hxspec, {
    mem_collarEnds := fun b => ⟨((w (cond b 0 3)).1, 0), ⟨trivial, rfl⟩,
      (congrArg Prod.fst (hwi b)).symm⟩
    continuousOn_side := hw₁c.comp (by simp only [hψ, hc]; fun_prop) fun s _ => hψI s
    side_injective := fun s hs s' hs' k he => hψm.injOn hs hs' (hw₁i _ (hψI s) _ (hψI s') k he)
    side_first := by simp [hx]
    side_last := ⟨0, by simp [hx]⟩
    horizontal_first := ⟨θ 1 - θ 0, fun s hs => ?_⟩
    horizontal_last := ⟨θ (3 - 1) - θ 3, fun s hs => ?_⟩
    side_height := fun s hs => ?_
    side_avoid := fun s hs p hp hne k he => ?_
    continuousOn := hQ.comp (by simp only [hM]; fun_prop) hMm
    bottom := hbot'
    right := hright
    top := htop
    left := hleft
    off_arc := fun p hp h => harc _ (hMm p hp) (hMpos p hp h)
    off := fun p hp => hoff _ (hMm p hp) }⟩
  · simp only [hw, hψ1 s hs, hψ1 0 h0, hℓ0 0 le_rfl]
    refine Prod.ext ?_ ?_
    · simpa [hw₁] using hℓθ s hs
    · simpa using hh1 _ (hℓI s)
  · have hm : 3 - s ∈ Icc (2 : ℝ) 3 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    simp only [hw, hψ3 _ hm, hψ3 3 ⟨by norm_num, le_rfl⟩, sub_sub_cancel, sub_self, hℓ'0 0 le_rfl,
      sub_zero]
    refine Prod.ext ?_ ?_
    · simpa [hw₁] using hℓ'θ s hs
    · simpa using hh3 _ (hℓ'I s)
  · obtain ⟨q, hq, he⟩ := hsq s hs
    by_contra h
    refine hoff q hq (Or.inr ⟨trivial, ?_⟩)
    rw [he]
    exact h
  · obtain ⟨q, hq, hqe⟩ := hsq s hs
    refine hoff q hq (Or.inl (Or.inr (mem_iUnion₂.2 ⟨p.1, hne, endTime p.2, ?_, ?_⟩)))
    · cases p.2
      · exact h0
      · exact h1
    · rw [hqe, hxspec p hp, he, wallMap, wallMap]
      simp only [Prod.fst_add, Prod.snd_add, add_zero]
      rw [hπ.apply_add_int (p := ((x p).1, 0)) ⟨trivial, le_rfl, two_pos⟩ k]

end Skein.MarkedBridge
