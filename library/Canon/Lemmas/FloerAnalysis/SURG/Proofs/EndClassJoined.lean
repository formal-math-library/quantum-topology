/-
The graphs over winding families one turn apart are joined.
-/
import Canon.Lemmas.FloerAnalysis.ISO.StepIsotopy
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.Exchange
import Canon.Lemmas.FloerAnalysis.SURG.BandShiftIsotopy
import Canon.Lemmas.FloerAnalysis.SURG.EndClassFamilies
import Canon.Lemmas.FloerAnalysis.SURG.EndClassProfile

/-!
# Winding families one turn apart

Small graphs over a winding family are a system off the basepoint `w`, and any two are joined by
an isotopy.  Moving a part of the turn across the middle, so little that the curve does not reach
`w`, makes the family with `a + 1` turns on the left disjoint from a small translate of that with
`b + 1` on the right, so an exchange joins the two.

## Main definitions

* `FloerAnalysis.Surgery.stepShift`: the shift of a part of the step.

## Main results

* `FloerAnalysis.Isotopy.IsBand.bandShift_add`: twists add.
* `FloerAnalysis.Surgery.WindingFrame.IsLongitudeBand.exists_pos_isSystem_graphFamily`.
* `FloerAnalysis.Surgery.WindingFrame.IsLongitudeBand.exists_pos_systemsJoined_graphFamily`.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter HeegaardFloer Manifold3

noncomputable section

namespace FloerAnalysis

open Surgery in
/-- Twists in one band add. -/
theorem Isotopy.IsBand.bandShift_add {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {G : ℝ × ℝ → S} (hG : Isotopy.IsBand G) (h h' : ℝ → ℝ) (x : S) :
    bandShift G h (bandShift G h' x) = bandShift G (h + h') x := by
  by_cases hx : ∀ p : ℝ × ℝ, |p.2| < 1 → G p ≠ x
  · rw [bandShift_of_notMem h' hx, bandShift_of_notMem h hx, bandShift_of_notMem _ hx]
  push Not at hx
  obtain ⟨p, hp, rfl⟩ := hx
  rw [hG.bandShift_apply h' hp, hG.bandShift_apply h (p := (p.1 + h' p.2, p.2)) hp,
    hG.bandShift_apply _ hp]
  exact congrArg G (Prod.ext (by simp only [Pi.add_apply]; ring) rfl)

namespace Surgery

open Isotopy (IsBand)

/-- The shift of the part `η` of the step. -/
def stepShift (η θ : ℝ) : ℝ :=
  -(2 * π * (η * stepTurns θ))

/-- From half the band on the step is zero. -/
theorem stepTurns_eq_zero {θ : ℝ} (h : 1 / 2 ≤ |θ|) : stepTurns θ = 0 := by
  rcases le_abs'.1 h with h | h
  · rw [stepTurns_eq.1 (by linarith), Real.smoothStep_of_le (by norm_num) h]
  · rw [stepTurns_eq.2 (by linarith), Real.smoothStep_of_ge (by norm_num) h, sub_self]

/-- The shift of a part of the step is a shift. -/
theorem isShift_stepShift (η : ℝ) : IsShift (1 / 2) (stepShift η) :=
  ⟨by norm_num, (contDiff_const.mul (contDiff_const.mul contDiff_stepTurns)).neg,
    fun t ht => ⟨0, by simp [stepShift, stepTurns_eq_zero ht]⟩⟩

/-- One more turn on the left is the whole step. -/
theorem windingShift_succ (a b : ℕ) : windingShift (1 / 2) (1 / 4) (a + 1) b =
    stepShift 1 + windingShift (1 / 2) (1 / 4) a (b + 1) := funext fun θ => by
  simp only [Pi.add_apply, stepShift, windingShift, ← windingTurns_succ_sub a b θ]
  ring

namespace WindingFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {F : WindingFrame S d}

omit [RiemannSurface S] in
/-- A twist in the band of the meridian fixes the other translates. -/
theorem bandShift_winding_of_ne (a b : ℕ) (h : ℝ → ℝ) {j : Fin d} (hj : j ≠ F.μ) (u : Circle) :
    bandShift (F.band F.μ) h (F.winding a b j u) = F.winding a b j u := by
  obtain ⟨s, rfl⟩ := Circle.exp_surjective u
  rw [F.winding_exp a b hj]
  exact bandShift_of_notMem h fun p hp e => hj (F.band_disjoint F.μ j p _ hp
    ((translateHeight_spec.2.2 s).trans_lt (by norm_num)) e).symm

omit [RiemannSurface S] in
/-- The family with one more turn on the left is the other one twisted by the step. -/
theorem winding_succ (a b : ℕ) (j : Fin d) (u : Circle) :
    F.winding (a + 1) b j u = bandShift (F.band F.μ) (stepShift 1) (F.winding a (b + 1) j u) := by
  rcases eq_or_ne j F.μ with rfl | hj
  · simp only [winding_self, windingCurve, comp_apply, windingShift_succ,
      (F.isBand F.μ).bandShift_add]
  · rw [bandShift_winding_of_ne a (b + 1) _ hj]
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    rw [F.winding_exp _ _ hj, F.winding_exp _ _ hj]

/-- The value of the profile at the height of the basepoint `w`, less the turns on the left. -/
theorem windingTurns_wPoint_mem : windingTurns (1 / 2) (1 / 4) 0 0 (-(1 / 4)) ∈ Ioo (0 : ℝ) 1 := by
  simpa using isMiddle.windingTurns_mem_middle 0 0 (θ := -(1 / 4 : ℝ)) ⟨le_rfl, by norm_num⟩

/-- **Moving a part of the turn misses `w`.** -/
theorem bandShift_winding_ne_wPoint (a b : ℕ) {η : ℝ}
    (h0 : 1 - windingTurns (1 / 2) (1 / 4) 0 0 (-(1 / 4)) < η) (h1 : η ≤ 1) (j : Fin d)
    (u : Circle) :
    bandShift (F.band F.μ) (stepShift η) (F.winding a b j u) ≠ F.wPoint := by
  intro he
  have hstep : stepTurns (-(1 / 4)) = 1 := by
    rw [stepTurns_eq.2 le_rfl, Real.smoothStep_of_le (by norm_num) (by norm_num), sub_zero]
  have hp : |((F.s₀ + 2 * π * η, -(1 / 4)) : ℝ × ℝ).2| < 1 := by norm_num
  have hu : F.winding a b j u = F.band F.μ (F.s₀ + 2 * π * η, -(1 / 4)) := by
    refine ((F.isBand F.μ).shiftDiffeomorph (isShift_stepShift η)).injective (he.trans ?_)
    show F.wPoint = bandShift (F.band F.μ) (stepShift η) _
    rw [(F.isBand F.μ).bandShift_apply _ hp, wPoint]
    exact congrArg _ (Prod.ext (by simp only [stepShift, hstep]; ring) rfl)
  rcases F.winding_cases a b j u with ⟨hj, s, -, hs⟩ | ⟨-, θ, hθ, -, hs⟩ | ⟨-, hne, hs⟩ <;>
    rw [hs] at hu
  · exact hj (F.band_disjoint j F.μ _ _
      ((translateHeight_spec.2.2 s).trans_lt (by norm_num)) hp hu)
  · obtain ⟨h2, k, hk⟩ := (F.isBand F.μ).injective (_, θ) _ (hθ.trans (by norm_num)) hp hu
    obtain rfl : θ = -(1 / 4) := h2
    simp only [windingShift, windingTurns_middle a b (show |(-(1 / 4) : ℝ)| ≤ 1 / 4 by norm_num)]
      at hk
    obtain ⟨hom, hom'⟩ := windingTurns_wPoint_mem
    have hv : windingTurns (1 / 2) (1 / 4) 0 0 (-(1 / 4)) + η = ((-k - a : ℤ) : ℝ) := by
      push_cast
      nlinarith [Real.pi_pos]
    have h3 : (1 : ℤ) < -k - a := by
      exact_mod_cast (show ((1 : ℤ) : ℝ) < ((-k - a : ℤ) : ℝ) by rw [← hv]; push_cast; linarith)
    have h4 : -k - (a : ℤ) < 2 := by
      exact_mod_cast (show ((-k - a : ℤ) : ℝ) < ((2 : ℤ) : ℝ) by rw [← hv]; push_cast; linarith)
    omega
  · exact hne (-(1 / 4)) (by norm_num) (F.eq_of_long_eq hp hu).1

namespace IsLongitudeBand

variable {κ : ℝ} {L : ℝ × ℝ → S} (hL : F.IsLongitudeBand κ L)

include hL

/-- **Small graphs over a winding family are systems** off the basepoint `w`. -/
theorem exists_pos_isSystem_graphFamily :
    ∃ ζ > 0, ζ ≤ 1 / 2 ∧ ∀ (a b : ℕ) (f : Fin d → ℝ → ℝ), (∀ j, ContDiff ℝ ∞ (f j)) →
      (∀ j, Periodic (f j) (2 * π)) → (∀ j s, |f j s| < ζ) →
        MOV.IsSystem {F.wPoint} (F.graphFamily L a b f) := by
  obtain ⟨ζ, hζ, hw⟩ := hL.exists_pos_notMem_graphFamily
  refine ⟨min ζ (1 / 2), lt_min hζ (by norm_num), min_le_right _ _, fun a b f hf hper hsmall => ?_⟩
  have h1 : ∀ j s, |f j s| < 1 := fun j s =>
    (hsmall j s).trans_le ((min_le_right _ _).trans (by norm_num))
  refine ⟨hL.isSmoothEmbedding_graphFamily hf hper h1,
    (hL.isCurveFamily_graphFamily hf hper h1).disjoint, fun j => ?_,
    hL.isPreconnected_graphFamily hper (m := 1 / 2) (by norm_num) fun j s =>
      (hsmall j s).trans_le (min_le_right _ _)⟩
  exact disjoint_singleton_right.2 fun h => hw a b f hper h1 (-(1 / 4)) (by norm_num)
    ((hsmall _ _).trans_le (min_le_left _ _)) (mem_iUnion.2 ⟨j, h⟩)

/-- Small graphs over one winding family are isotopic off `w`. -/
theorem isSmoothCircleIsotopy_graphFamily {ζ : ℝ} (a b : ℕ) {f f' : Fin d → ℝ → ℝ}
    (hsys : ∀ g : Fin d → ℝ → ℝ, (∀ j, ContDiff ℝ ∞ (g j)) → (∀ j, Periodic (g j) (2 * π)) →
      (∀ j s, |g j s| < ζ) → MOV.IsSystem {F.wPoint} (F.graphFamily L a b g))
    (hf : ∀ j, ContDiff ℝ ∞ (f j)) (hper : ∀ j, Periodic (f j) (2 * π))
    (hsmall : ∀ j s, |f j s| < ζ) (hf' : ∀ j, ContDiff ℝ ∞ (f' j))
    (hper' : ∀ j, Periodic (f' j) (2 * π)) (hsmall' : ∀ j s, |f' j s| < ζ) :
    IsSmoothCircleIsotopy {F.wPoint} (F.graphFamily L a b f) (F.graphFamily L a b f') := by
  set g : ℝ → Fin d → ℝ → ℝ := fun t j s => (1 - t) * f j s + t * f' j s with hg
  have hgp : ∀ t j, Periodic (g t j) (2 * π) := fun t j s => by
    simp only [hg, hper j s, hper' j s]
  refine ⟨fun j p => F.graphFamily L a b (g p.1) j p.2, fun j => ?_, ?_, ?_, fun t ht => ?_⟩
  · exact Isotopy.contMDiff_circleDescent_family
      (c := fun q => F.windingBand L a b j (q.2, g q.1 j q.2))
      ((hL.isBand_windingBand j).contMDiff.comp (contDiff_snd.prodMk
        (((contDiff_const.sub contDiff_fst).mul ((hf j).comp contDiff_snd)).add
          (contDiff_fst.mul ((hf' j).comp contDiff_snd)))).contMDiff)
      fun t => (hL.isBand_windingBand j).periodic_graph (hgp t j)
  · simp [hg, comp_def]
  · simp [hg, comp_def]
  · have hs := hsys (g t) (fun j => (contDiff_const.mul (hf j)).add (contDiff_const.mul (hf' j)))
      (hgp t) fun j s => (abs_add_le _ _).trans_lt (by
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 ht.2), abs_of_nonneg ht.1]
        rcases ht.1.eq_or_lt with rfl | h0
        · linarith [hsmall j s]
        · nlinarith [hsmall j s, hsmall' j s, mul_le_mul_of_nonneg_left (hsmall j s).le
            (sub_nonneg.2 ht.2)])
    exact ⟨fun j => ⟨hs.isSmoothEmbedding j, hs.disjoint_avoid j⟩, hs.disjoint⟩

/-- Moved by less than a turn the wound longitude misses a small translate. -/
theorem disjoint_bandShift_winding (a b : ℕ) {η ε : ℝ} (hη : 0 ≤ η) (hε : 0 < ε)
    (hεη : ε < 1 - η) :
    Disjoint (range fun u => bandShift (F.band F.μ) (stepShift η) (F.winding a b F.μ u))
      (range (windingGraph (F.band F.μ) L a b fun _ => -ε)) := by
  rw [disjoint_left]
  rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
  obtain ⟨θ, hθ, rfl⟩ : ∃ θ, |θ| ≤ π ∧ Circle.exp θ = u :=
    ⟨_, Complex.abs_arg_le_pi _, Circle.exp_arg u⟩
  obtain ⟨φ, hφ, rfl⟩ : ∃ φ, |φ| ≤ π ∧ Circle.exp φ = v :=
    ⟨_, Complex.abs_arg_le_pi _, Circle.exp_arg v⟩
  have hG := F.isBand F.μ
  have hs := isMiddle.isShift (by norm_num : (1 / 2 : ℝ) < 1) a b
  have hε1 : |-ε| < 1 := by rw [abs_neg, abs_of_pos hε]; linarith
  simp only [windingGraph, winding_self, windingCurve, comp_apply, graphCircle] at hv
  rw [hG.bandShift_add, add_comm, ← hG.bandShift_add] at hv
  replace hv := (hG.shiftDiffeomorph hs).injective hv
  rw [Manifold.circleDescent_exp (hL.isBand.periodic_graph fun _ => rfl), ← hL.core] at hv
  rcases lt_or_ge |θ| (1 / 2) with h1 | h1
  · rw [hL.apply_eq θ 0 (h1.trans (by norm_num)) (by simp),
      hG.bandShift_apply _ (p := (F.s₀ - κ * 0, θ)) (h1.trans (by norm_num))] at hv
    obtain rfl : φ = θ := hL.eq_height (p := (_, θ)) h1.le hφ hε1 hG hv
    rw [hL.apply_eq φ _ (h1.trans (by norm_num)) hε1] at hv
    obtain ⟨-, k, hk⟩ := hG.injective (_, φ) (_, φ) (h1.trans (by norm_num))
      (h1.trans (by norm_num)) hv
    obtain ⟨hs0, hs1⟩ := stepTurns_mem_Icc φ
    have hκε : 0 < κ * ε := mul_pos hL.pos hε
    have hκε' : κ * ε ≤ ε := mul_le_of_le_one_left hε.le hL.le_one
    have hπ := Real.pi_gt_three
    have hηs : η * stepTurns φ ≤ η := mul_le_of_le_one_right hη hs1
    have hηs0 : 0 ≤ η * stepTurns φ := mul_nonneg hη hs0
    simp only [stepShift] at hk
    have h2 : 0 < (k : ℝ) * (2 * π) := by nlinarith
    have h3 : (k : ℝ) * (2 * π) < 1 * (2 * π) := by nlinarith
    have h4 : (0 : ℝ) < k := pos_of_mul_pos_left h2 (by positivity)
    have h5 : (k : ℝ) < 1 := lt_of_mul_lt_mul_right h3 (by positivity)
    have h6 : (0 : ℤ) < k := by exact_mod_cast h4
    have h7 : k < 1 := by exact_mod_cast h5
    omega
  · rw [hG.bandShift_eq_self (isShift_stepShift η) fun p hp e => ?_] at hv
    · linarith [(hL.isBand.injective (φ, -ε) (θ, 0) hε1 (by simp) hv).1]
    · have := hL.eq_height (p := p) hp.le hθ (by simp) hG e.symm
      rw [this] at h1
      linarith

/-- **One turn apart**: small graphs over the winding families with `a`, `b + 1` and with
`a + 1`, `b` turns are joined off `w`, and so are any two over one winding family. -/
theorem exists_pos_systemsJoined_graphFamily :
    ∃ ζ > 0, ∀ (a b : ℕ) (f f' : Fin d → ℝ → ℝ), (∀ j, ContDiff ℝ ∞ (f j)) →
      (∀ j, Periodic (f j) (2 * π)) → (∀ j s, |f j s| < ζ) → (∀ j, ContDiff ℝ ∞ (f' j)) →
      (∀ j, Periodic (f' j) (2 * π)) → (∀ j s, |f' j s| < ζ) →
        MOV.SystemsJoined {F.wPoint} (F.graphFamily L a b f) (F.graphFamily L a b f') ∧
        MOV.SystemsJoined {F.wPoint} (F.graphFamily L a (b + 1) f)
          (F.graphFamily L (a + 1) b f') := by
  classical
  obtain ⟨ζ, hζ, -, hsys⟩ := hL.exists_pos_isSystem_graphFamily
  have : CompactSpace S := F.isOfType.compactSpace
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := SmoothEmbedding.isManifold_real _
  have hiso : ∀ (a b : ℕ) {f f' : Fin d → ℝ → ℝ}, (∀ j, ContDiff ℝ ∞ (f j)) →
      (∀ j, Periodic (f j) (2 * π)) → (∀ j s, |f j s| < ζ) → (∀ j, ContDiff ℝ ∞ (f' j)) →
      (∀ j, Periodic (f' j) (2 * π)) → (∀ j s, |f' j s| < ζ) →
        MOV.SystemsJoined {F.wPoint} (F.graphFamily L a b f) (F.graphFamily L a b f') :=
    fun a b _ _ h1 h2 h3 h4 h5 h6 => Relation.ReflTransGen.single ⟨hsys a b _ h1 h2 h3,
      hsys a b _ h4 h5 h6,
      Or.inl (hL.isSmoothCircleIsotopy_graphFamily a b (hsys a b) h1 h2 h3 h4 h5 h6)⟩
  obtain ⟨hom0, hom1⟩ := windingTurns_wPoint_mem
  set om := windingTurns (1 / 2) (1 / 4) 0 0 (-(1 / 4)) with hom
  refine ⟨ζ, hζ, fun a b f f' hf hper hsmall hf' hper' hsmall' =>
    ⟨hiso a b hf hper hsmall hf' hper' hsmall', ?_⟩⟩
  have hz : ∀ j, ContDiff ℝ ∞ ((0 : Fin d → ℝ → ℝ) j) := fun _ => contDiff_const
  have hzp : ∀ j, Periodic ((0 : Fin d → ℝ → ℝ) j) (2 * π) := fun _ _ => rfl
  have hzs : ∀ j s, |(0 : Fin d → ℝ → ℝ) j s| < ζ := fun _ _ => by simpa using hζ
  set e := fun η => (F.isBand F.μ).shiftDiffeomorph (isShift_stepShift η)
  set T : ℝ → Fin d → Circle → S := fun η j u =>
    bandShift (F.band F.μ) (stepShift η) (F.winding a (b + 1) j u) with hT
  have hTsys : ∀ η, 1 - om < η → η ≤ 1 → MOV.IsSystem {F.wPoint} (T η) := fun η h0 h1 =>
    ⟨fun j => (F.isSmoothEmbedding_winding a (b + 1) j).diffeomorph_comp (e η),
      fun i j hij => disjoint_left.2 fun x hi hj => by
        obtain ⟨u, rfl⟩ := hi
        obtain ⟨v, hv⟩ := hj
        exact disjoint_left.1 ((F.isCurveFamily_winding a (b + 1)).disjoint hij) ⟨u, rfl⟩
          ⟨v, (e η).injective hv⟩,
      fun j => disjoint_singleton_right.2 fun ⟨u, hu⟩ =>
        bandShift_winding_ne_wPoint a (b + 1) h0 h1 j u hu, by
      have h := (F.isPreconnected_winding a (b + 1)).image (e η) (e η).continuous.continuousOn
      rw [image_compl_eq (f := ⇑(e η)) (e η).bijective, circleSet, image_iUnion] at h
      simp only [← range_comp] at h
      exact h⟩
  set η₀ := 1 - om / 2 with hη₀
  -- the part of the turn
  have hmove : MOV.SystemsJoined {F.wPoint} (T η₀) (F.winding (a + 1) b) := by
    have h := (F.isBand F.μ).isSmoothCircleIsotopy_bandShift (avoid := {F.wPoint})
      (σ := fun t => stepShift (η₀ + t * (1 - η₀)))
      (F := fun j p => F.winding a (b + 1) j p.2)
      ((contDiff_const.mul ((contDiff_const.add (contDiff_fst.mul contDiff_const)).mul
        (contDiff_stepTurns.comp contDiff_snd))).neg)
      (fun t => isShift_stepShift _)
      (fun j => (F.isSmoothEmbedding_winding a (b + 1) j).contMDiff.comp contMDiff_snd)
      (fun _ _ j => F.isSmoothEmbedding_winding a (b + 1) j)
      (fun _ _ => (F.isCurveFamily_winding a (b + 1)).disjoint)
      fun t ht j u h => bandShift_winding_ne_wPoint a (b + 1)
        (by rw [← hom]; nlinarith [ht.1]) (by nlinarith [ht.2]) j u h
    have h1 : F.winding (a + 1) b = T 1 := funext fun j => funext fun u => winding_succ a b j u
    refine Relation.ReflTransGen.single ⟨hTsys _ (by linarith) (by linarith),
      h1 ▸ hTsys 1 (by linarith) le_rfl, Or.inl ?_⟩
    rw [h1]
    simpa [hT] using h
  -- the exchange
  set ε := min (ζ / 2) (om / 4) with hε
  have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
  set g : Fin d → ℝ → ℝ := update 0 F.μ fun _ => -ε with hgdef
  have hg : ∀ j, g j = 0 ∨ g j = fun _ => -ε := fun j => by
    rcases eq_or_ne j F.μ with rfl | hj
    · exact Or.inr (update_self _ _ _)
    · exact Or.inl (update_of_ne hj _ _)
  have hgc : ∀ j, ContDiff ℝ ∞ (g j) := fun j => by
    rcases hg j with h | h <;> rw [h] <;> exact contDiff_const
  have hgp : ∀ j, Periodic (g j) (2 * π) := fun j => by
    rcases hg j with h | h <;> rw [h] <;> exact fun _ => rfl
  have hgs : ∀ j s, |g j s| < ζ := fun j s => by
    rcases hg j with h | h <;> rw [h]
    · simpa using hζ
    · rw [abs_neg, abs_of_pos hε0]
      exact (min_le_left _ _).trans_lt (by linarith)
  have hex : MOV.IsExchange {F.wPoint} (T η₀) (F.graphFamily L a (b + 1) g) := by
    refine ⟨hTsys _ (by linarith) (by linarith), hsys a (b + 1) g hgc hgp hgs, F.μ,
      fun l hl => ?_, ?_, {F.wPoint}, isPreconnected_singleton, subset_rfl, ?_⟩
    · rw [show F.graphFamily L a (b + 1) g l = F.winding a (b + 1) l by
        rw [← hL.graphFamily_zero]
        simp [graphFamily, hgdef, hl]]
      exact congrArg range (funext fun u => (bandShift_winding_of_ne a (b + 1) _ hl u).symm)
    · rw [F.graphFamily_self, hgdef, update_self]
      exact (hL.disjoint_bandShift_winding a (b + 1) (by linarith) hε0
        ((min_le_right _ _).trans_lt (by linarith))).symm
    · rw [disjoint_singleton_left]
      rintro (h | h)
      · obtain ⟨i, hi⟩ := mem_iUnion.1 h
        exact disjoint_singleton_right.1 ((hTsys _ (by linarith) (by linarith)).disjoint_avoid i) hi
      · exact disjoint_singleton_right.1
          ((hsys a (b + 1) g hgc hgp hgs).disjoint_avoid F.μ) h
  have h1 := hiso a (b + 1) hf hper hsmall hgc hgp hgs
  have h2 := hiso (a + 1) b hz hzp hzs hf' hper' hsmall'
  rw [hL.graphFamily_zero] at h2
  exact ((h1.trans (hex.systemsJoined F.isOfType).symm).trans hmove).trans h2

end IsLongitudeBand

end WindingFrame

end Surgery

end FloerAnalysis

end
