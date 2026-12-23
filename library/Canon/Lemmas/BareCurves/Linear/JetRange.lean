/-
Cauchy-Riemann operators on functions that vanish at given points together with their derivative.
-/
import Canon.Lemmas.BareCurves.Linear.Duality
import Canon.Lemmas.BareCurves.Linear.SmallFunctions
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Supplement

/-!
# Functions with given derivatives at given points

Up to forms with small support every form that vanishes at given points is the image, under a
Cauchy-Riemann operator on functions, of a function that vanishes there with its derivative.  A
functional on the derivatives at the points that kills the functions whose images have small support
is a functional on forms.  It is bounded by norms in `L⁴`, so it has a density off the points, which
is zero, and it does not see the images of small functions with a given derivative.

## Main definitions

* `BareCurves.edgeJet`: the values and the derivatives along the edge at given points.

## Main results

* `BareCurves.exists_edgeJet_eq`: functions with given derivatives at given points whose images have
  small support.
* `BareCurves.exists_dbar_add_eq_of_jet`: every form that vanishes at given points is the image of a
  function that vanishes there with its derivative, up to a form with small support.
-/

open FloerAnalysis.Orientation Filter MeasureTheory Metric Set SkeinCount Topology
open scoped ContDiff ENNReal Manifold NNReal

noncomputable section

namespace BareCurves

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [CompactSpace S] {n : ℕ}

/-- The values and the derivatives along the edge at given points. -/
def edgeJet {ι : Type} (n : ℕ) (a : ι → S) :
    realFunctions S n →ₗ[ℝ] ι → (Fin n → ℂ) × (Fin n → ℂ) :=
  LinearMap.pi fun i =>
    ((ContinuousMap.evalCLM ℝ (a i)).toLinearMap ∘ₗ toMap).prod (edgeSlope n (a i))

/-- Functions that vanish near the points have no values and derivatives there. -/
theorem edgeJet_eq_zero {ι : Type} {a : ι → S} {w : realFunctions S n}
    (hw : ∀ i, w.1 =ᶠ[𝓝 (a i)] 0) : edgeJet n a w = 0 :=
  funext fun i => Prod.ext (hw i).self_of_nhds (edgeSlope_eq_zero (hw i))

/-- The terms of order zero are bounded by the supremum. -/
private theorem exists_norm_termForm_le (A : potentials S n) :
    ∃ C : ℝ≥0, ∀ (w : realFunctions S n) (M : ℝ≥0), (∀ p, ‖w.1 p‖ ≤ M) →
      ‖ofForm S n (termForm A w)‖ ≤ C * M := by
  let L (x : Centre S) := (pull (F := Fin n → ℂ) x.1).comp (evalMap (symbol x.1 A))
  refine ⟨∑ x, ‖L x‖₊, fun w M hw => norm_form_le (by positivity) fun x => ?_⟩
  have h1 : ‖toMap w‖ ≤ M := (ContinuousMap.norm_le _ M.coe_nonneg).2 hw
  have h2 : ‖L x‖₊ ≤ ∑ x, ‖L x‖₊ :=
    Finset.single_le_sum (f := fun x => ‖L x‖₊) (fun _ _ => zero_le) (Finset.mem_univ x)
  refine le_trans (b := ‖L x (toMap w)‖) le_rfl (((L x).le_opNorm _).trans ?_)
  exact mul_le_mul (NNReal.coe_le_coe.2 h2) h1 (norm_nonneg _) (NNReal.coe_nonneg _)

/-- **Bounded solutions.** Up to combinations of finitely many forms with support in a given open
set that meets all components, every form is the image of a function that it bounds. -/
private theorem exists_bounded_dbar_add_eq (A : potentials S n) {O : Set S} (hO : IsOpen O)
    (hne : ∀ p, (connectedComponent p ∩ O).Nonempty) :
    ∃ (m : ℕ) (h : Fin m → antilinearForms S n) (C : ℝ), (∀ j, tsupport (h j).1 ⊆ O) ∧
      ∀ f : antilinearForms S n, ∃ (w : realFunctions S n) (c : Fin m → ℝ),
        dbarForm w + termForm A w + ∑ j, c j • h j = f ∧
          ‖ofMap S n w‖ ≤ C * ‖ofForm S n f‖ := by
  have hR := realises_operator A
  have hL := isFredholm_operator A
  obtain ⟨m, ζ, hζ, hs⟩ := (realisation S n).exists_supplement hR hL
    (Z := {h | h ∈ antilinearForms S n ∧ tsupport h ⊆ O}) fun f ε hε => by
      obtain ⟨w, hw, -, h, hh, hhO, hwh⟩ := exists_dbar_add_eq_of_points A hO hne finite_empty f.2
      exact ⟨f, by simpa using hε, w, hw, h, ⟨hh, hhO⟩, funext hwh⟩
  obtain ⟨C, hC⟩ := (realisation S n).exists_norm_le hR hL (fun k => (hζ k).1) hs
  refine ⟨m, fun k => ⟨ζ k, (hζ k).1⟩, C, fun j => (hζ j).2, fun f => ?_⟩
  obtain ⟨c, w, hw, hn⟩ := hC f
  refine ⟨w, c, Subtype.ext (Eq.trans ?_ hw), hn⟩
  rw [Submodule.coe_add, Submodule.coe_sum]
  rfl

section Functional

variable (A : potentials S n) {O : Set S} (hO : IsOpen O)
  (hne : ∀ p, (connectedComponent p ∩ O).Nonempty) {ι : Type} [Fintype ι] {a : ι → S}
  (ha : ∀ i, a i ∉ O) {l : (ι → (Fin n → ℂ) × (Fin n → ℂ)) →ₗ[ℝ] ℝ}
  {T : antilinearForms S n →ₗ[ℝ] ℝ}
  (hT : ∀ (w : realFunctions S n) (h : antilinearForms S n), tsupport h.1 ⊆ O →
    T (dbarForm w + termForm A w + h) = l (edgeJet n a w))
include hO hne ha hT

/-- A functional on forms that is given by the derivatives at the points of a function with the
given image is bounded by the norm of the form and by its derivative near the points. -/
private theorem exists_abs_le {N : ι → Set S} (hN : ∀ i, N i ∈ 𝓝 (a i)) :
    ∃ (ρ : ι → ℝ) (C : ℝ≥0), (∀ i, 0 < ρ i ∧ edgeBall (a i) (ρ i) ⊆ piece (edgeChart (a i)).1 ∧
        ∀ q ∈ edgeBall (a i) (ρ i), bump (edgeChart (a i)).1 (param (edgeChart (a i)).1 q) = 1 ∧
          param (edgeChart (a i)).1 q ∈ N i) ∧
      ∀ (f : antilinearForms S n) (M : ℝ≥0), ‖ofForm S n f‖ ≤ M →
        (∀ i, edgeNorm (edgeChart (a i)).1 (edgeBall (a i) (ρ i)) f ≤ M) → |T f| ≤ C * M := by
  obtain ⟨m, h, C₀, hhO, hC₀⟩ := exists_bounded_dbar_add_eq A hO hne
  have hN' : ∀ i, N i ∩ ⋂ j, (tsupport (h j).1)ᶜ ∈ 𝓝 (a i) := fun i => inter_mem (hN i)
    (iInter_mem.2 fun j => (isClosed_tsupport _).isOpen_compl.mem_nhds fun h => ha i (hhO j h))
  choose ρ hρ h1 h2 C₁ hC₁ using fun i => exists_norm_edgeSlope_le A (a i) (hN' i)
  let l' := LinearMap.toContinuousLinearMap l
  refine ⟨ρ, ‖l'‖₊ * ((1 + ∑ i, C₁ i) * (1 + C₀.toNNReal)), fun i => ⟨hρ i, h1 i, fun q hq =>
    ⟨(h2 i q hq).1, (h2 i q hq).2.1⟩⟩, fun f M hf hM => ?_⟩
  obtain ⟨w, c, hw, hn⟩ := hC₀ f
  have h3 : ∑ j, c j • h j ∈ supportedForms n O :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hhO j)
  have h4 := hT w _ h3
  rw [hw] at h4
  rw [h4]
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0, K = (1 + C₀.toNNReal) * M := ⟨_, rfl⟩
  have hMK : M ≤ K := hK ▸ le_mul_of_one_le_left M.2 le_self_add
  have h5 : ‖ofMap S n w‖ ≤ K := by
    refine hn.trans ?_
    rw [hK]
    push_cast
    have h6 := Real.le_coe_toNNReal C₀
    have h7 : 0 ≤ ‖ofForm S n f‖ := norm_nonneg _
    nlinarith [M.2, C₀.toNNReal.2]
  have h6 : ∀ i, edgeNorm (edgeChart (a i)).1 (edgeBall (a i) (ρ i)) (dbarForm w + termForm A w) ≤
      K := fun i => by
    refine le_trans (le_of_eq ?_) ((hM i).trans (ENNReal.coe_le_coe.2 hMK))
    have h7 : ∀ q ∈ edgeBall (a i) (ρ i),
        (component (edgeChart (a i)).1 (dbarForm w + termForm A w) ∘ param (edgeChart (a i)).1) q =
          (component (edgeChart (a i)).1 f ∘ param (edgeChart (a i)).1) q := fun q hq => by
      have h8 : (∑ j, c j • h j : antilinearForms S n).1 (param (edgeChart (a i)).1 q) = 0 := by
        rw [Submodule.coe_sum, Finset.sum_apply]
        refine Finset.sum_eq_zero fun j _ => ?_
        have h9 := image_eq_zero_of_notMem_tsupport (mem_iInter.1 (h2 i q hq).2.2 j)
        exact (congrArg (c j • ·) h9).trans
          (smul_zero (A := EuclideanSpace ℝ (Fin 2) →L[ℝ] Fin n → ℂ) (c j))
      have h9 : (dbarForm w + termForm A w).1 (param (edgeChart (a i)).1 q) =
          f.1 (param (edgeChart (a i)).1 q) := by
        rw [← hw, Submodule.coe_add _ (∑ j, c j • h j), Pi.add_apply, h8]
        exact (add_zero _).symm
      exact congrArg (fun η : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ) =>
        bump (edgeChart (a i)).1 (param (edgeChart (a i)).1 q) •
          η (inward (edgeChart (a i)).1 (param (edgeChart (a i)).1 q))) h9
    refine eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_edgeBall _ _)] with q hq
    rw [Filter.EventuallyEq.fderivWithin_eq (𝕜 := ℝ) (mem_of_superset (edgeBall_mem hq) h7)
      (h7 q hq)]
  have h7 : ‖edgeJet n a w‖ ≤ ((1 + ∑ i, C₁ i) * K : ℝ≥0) := by
    refine (pi_norm_le_iff_of_nonneg (NNReal.coe_nonneg _)).2 fun i => norm_prod_le_iff.2 ⟨?_, ?_⟩
    · exact (((toMap w).norm_coe_le_norm (a i)).trans ((norm_inclusion_le (ofMap S n w)).trans
        h5)).trans (NNReal.coe_le_coe.2 (le_mul_of_one_le_left K.2 le_self_add))
    · have h8 : C₁ i ≤ 1 + ∑ i, C₁ i := (Finset.single_le_sum (f := C₁) (fun _ _ => zero_le)
        (Finset.mem_univ i)).trans le_add_self
      exact (hC₁ i w K h5 (h6 i)).trans (NNReal.coe_le_coe.2 (mul_le_mul_left h8 K))
  refine (l'.le_opNorm _).trans ((mul_le_mul_of_nonneg_left h7 (norm_nonneg _)).trans_eq ?_)
  rw [hK]
  push_cast
  ring

/-- Such a functional kills the forms that vanish near the given points. -/
private theorem apply_eq_zero_of_forall_eventually {f : antilinearForms S n}
    (hf : ∀ i, ∀ᶠ p in 𝓝 (a i), f.1 p = 0) : T f = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Subsingleton.elim f 0, map_zero]
  have hzero (g : antilinearForms S n) (hg : ∀ᶠ p in 𝓝ˢ ((𝓡∂ 2).boundary S ∪ range a), g.1 p = 0) :
      T g = 0 := by
    refine apply_eq_zero_of_eventually_union (A := A) (O := O) (fun q C hC hCq hCa => ?_)
      (finite_range a) (fun w hw => ?_) hO hne (fun f hf => ?_) g hg
    · obtain ⟨K, hK, hKg⟩ := exists_norm_formsOfChart_le (T := ofForm S n) (fun f hf =>
        continuous_tgt (realisation S n) realises_operator (fun _ hA => continuous_operator hA)
          ⟨0, hn⟩ f hf) hC hCq
      obtain ⟨ρ, C₁, hρ, hb⟩ := exists_abs_le A hO hne ha hT fun i =>
        (isCompact_chartCoord_preimage q hC hCq).isClosed.isOpen_compl.mem_nhds fun h =>
          hCa _ h.2 ⟨i, (chartPoint_chartCoord h.1).symm⟩
      refine ⟨C₁ * K, mul_nonneg C₁.2 hK, fun g hg M hM => ?_⟩
      have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
      refine (hb (formsOfChart q g) ⟨K * M, mul_nonneg hK hM0⟩ (hKg g hg M hM) fun i =>
        (edgeNorm_eq_zero fun r hr => by_contra fun h => ((hρ i).2.2 r hr).2 ?_).trans_le
          zero_le).trans_eq (mul_assoc _ _ _).symm
      have h1 := tsupport_formOfChart_subset q g.2.2.1 g.2.2.2 (subset_tsupport _ h)
      exact ⟨h1.1, hg h1.2⟩
    · have h1 := hT w 0 (by simp [tsupport])
      rw [add_zero, edgeJet_eq_zero fun i =>
        eventually_nhdsSet_iff_forall.1 hw _ (mem_range_self i), map_zero] at h1
      exact h1
    · have h1 := hT 0 f hf
      rwa [map_zero, map_zero, map_zero, add_zero, zero_add, map_zero] at h1
  obtain ⟨ρ, C, hρ, hb⟩ := exists_abs_le A hO hne ha hT hf
  refine abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨χ, g, hgf, hg, hlt⟩ := exists_form_cutoff f (ε := ε / (C + 1)) (by positivity)
  have hg0 (p : S) (hp : f.1 p = 0) : g.1 p = 0 := by
    rw [hgf, hp]
    exact smul_zero (A := EuclideanSpace ℝ (Fin 2) →L[ℝ] Fin n → ℂ) (χ p)
  have h1 : T g = 0 := hzero g (eventually_nhdsSet_iff_forall.2 (by
    rintro p (hp | ⟨i, rfl⟩)
    · exact eventually_nhdsSet_iff_forall.1 hg p hp
    · exact (hf i).mono hg0))
  have h2 := hb (g - f) ‖ofForm S n (g - f)‖₊ le_rfl fun i =>
    (edgeNorm_eq_zero fun r hr => ?_).trans_le zero_le
  · have h3 : T (g - f) = -T f := by
      rw [← zero_sub, ← h1]
      exact map_sub T g f
    have h4 : ‖ofForm S n (g - f)‖ < ε / (C + 1) := by
      refine lt_of_eq_of_lt (congrArg norm ?_) hlt
      exact map_sub (ofForm S n) g f
    rw [h3, abs_neg] at h2
    refine h2.trans ((mul_le_mul_of_nonneg_left h4.le C.coe_nonneg).trans ?_)
    rw [zero_add, mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith
  · have h3 : f.1 (param (edgeChart (a i)).1 r) = 0 := ((hρ i).2.2 r hr).2
    exact (congrArg₂ (· - ·) (hg0 _ h3) h3).trans (sub_self _)

/-- Such a functional does not see the derivatives. -/
private theorem apply_single_eq_zero [DecidableEq ι] (hinj : Function.Injective a) (i : ι)
    {c : Fin n → ℂ} (hc : a i ∈ (𝓡∂ 2).boundary S → ∀ k, (c k).im = 0) :
    l (Pi.single i (0, c)) = 0 := by
  obtain ⟨U, hU, hUd⟩ := (finite_range a).t2_separation
  have hUd' (j : ι) (hj : j ≠ i) : Disjoint (U (a j)) (U (a i)) :=
    hUd (mem_range_self j) (mem_range_self i) (hinj.ne hj)
  have hN (i) : U (a i) ∈ 𝓝 (a i) := (hU _).2.mem_nhds (hU _).1
  obtain ⟨ρ, C, hρ, hb⟩ := exists_abs_le A hO hne ha hT hN
  obtain ⟨C₂, hC₂⟩ := exists_edgeNorm_termForm_le A (hρ i).2.1 (measurableSet_edgeBall _ _)
  obtain ⟨C₃, hC₃⟩ := exists_norm_termForm_le A
  refine abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ≥0, 0 < δ ∧ (C * ((C₂ + C₃) * δ) : ℝ) ≤ ε := by
    refine ⟨⟨ε / (C * (C₂ + C₃) + 1), by positivity⟩,
      NNReal.coe_pos.1 (show 0 < ε / (C * (C₂ + C₃) + 1) by positivity), ?_⟩
    change (C * ((C₂ + C₃) * (ε / (C * (C₂ + C₃) + 1))) : ℝ) ≤ ε
    rw [← mul_assoc, mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨w, hw0, hwi, hwc, hwd, hwn, hwL⟩ :=
    exists_small_realFunction (a i) hc (hN i) (NNReal.coe_pos.2 hδ)
  have hwj (j : ι) (hj : j ≠ i) : w.1 =ᶠ[𝓝 (a j)] 0 := by
    filter_upwards [hN j] with r hr using hw0 r fun h => (hUd' j hj).le_bot ⟨hr, h⟩
  have h1 : edgeJet n a w = Pi.single i (0, c) := funext fun j => by
    by_cases hj : j = i
    · rw [hj, Pi.single_eq_same]
      exact Prod.ext hwi hwc
    · rw [Pi.single_eq_of_ne hj]
      exact Prod.ext (hwj j hj).self_of_nhds (edgeSlope_eq_zero (hwj j hj))
  have h2 : T (dbarForm w) = 0 := apply_eq_zero_of_forall_eventually A hO hne ha hT fun j => by
    by_cases hj : j = i
    · exact hj ▸ hwd
    · exact (eventually_eventually_nhds.2 (hwj j hj)).mono fun r hr =>
        dbar_eq_zero_of_eventuallyEq hr
  have h3 := hT w 0 (by simp [tsupport])
  rw [add_zero, map_add, h2, zero_add, h1] at h3
  rw [← h3, zero_add]
  refine (hb _ ((C₂ + C₃) * δ) ?_ fun j => ?_).trans (by exact_mod_cast hδε)
  · refine (hC₃ w δ hwn).trans ?_
    push_cast
    gcongr
    exact le_add_of_nonneg_left C₂.coe_nonneg
  · by_cases hj : j = i
    · subst hj
      refine (hC₂ w δ (fun q _ => hwn _) ((hwL _ fun q hq => ⟨piece_subset _ ((hρ j).2.1 hq),
        ((hρ j).2.2 q hq).1⟩).trans_eq (ENNReal.ofReal_coe_nnreal))).trans ?_
      push_cast
      gcongr
      exact le_self_add
    · refine (edgeNorm_eq_zero fun q hq => ?_).trans_le zero_le
      have h4 : w.1 (param (edgeChart (a j)).1 q) = 0 :=
        hw0 _ fun h => (hUd' j hj).le_bot ⟨((hρ j).2.2 q hq).2, h⟩
      exact (congrArg (A.1 _) h4).trans (map_zero _)

end Functional

/-- **Given derivatives.** There are functions with given derivatives at given points, where they
vanish, whose images have support in a given open set that meets all components. -/
theorem exists_edgeJet_eq (A : potentials S n) {O : Set S} (hO : IsOpen O)
    (hne : ∀ p, (connectedComponent p ∩ O).Nonempty) {ι : Type} [Fintype ι] {a : ι → S}
    (ha : ∀ i, a i ∉ O) (hinj : Function.Injective a) {c : ι → Fin n → ℂ}
    (hc : ∀ i, a i ∈ (𝓡∂ 2).boundary S → ∀ k, (c i k).im = 0) :
    ∃ w : realFunctions S n, edgeJet n a w = (fun i => (0, c i)) ∧
      tsupport (dbarForm w + termForm A w).1 ⊆ O := by
  classical
  let D := dbarForm + termForm A
  let Y := ((supportedForms n O).comap D).map (edgeJet n a)
  suffices h : (fun i => (0, c i)) ∈ Y by
    obtain ⟨w, hw, hwc⟩ := h
    exact ⟨w, hwc, hw⟩
  rw [← Finset.univ_sum_single fun i => ((0 : Fin n → ℂ), c i)]
  refine Submodule.sum_mem _ fun i _ => by_contra fun hY => ?_
  obtain ⟨l, hl, hlY⟩ := Submodule.exists_le_ker_of_notMem hY
  have hl0 (w : realFunctions S n) (hw : D w ∈ supportedForms n O) : l (edgeJet n a w) = 0 :=
    hlY ⟨w, hw, rfl⟩
  -- the functional on the derivatives as a functional on the forms
  let Φ := D.coprod (supportedForms n O).subtype
  have hΦ : LinearMap.range Φ = ⊤ := LinearMap.range_eq_top.2 fun f => by
    obtain ⟨w, hw, -, h, hh, hhO, hwh⟩ := exists_dbar_add_eq_of_points A hO hne finite_empty f.2
    exact ⟨(⟨w, hw⟩, ⟨⟨h, hh⟩, hhO⟩), Subtype.ext (funext hwh)⟩
  have := @Module.Free.of_divisionRing ℝ (antilinearForms S n) _ _ _
  obtain ⟨g, hg⟩ := Φ.exists_rightInverse_of_surjective hΦ
  refine hl (apply_single_eq_zero A hO hne ha (l := l)
    (T := l ∘ₗ edgeJet n a ∘ₗ LinearMap.fst ℝ _ _ ∘ₗ g) (fun w h hh => ?_) hinj i (hc i))
  have h1 : D (g (dbarForm w + termForm A w + h)).1 + (g (dbarForm w + termForm A w + h)).2.1 =
      D w + h := LinearMap.congr_fun hg (dbarForm w + termForm A w + h)
  have h2 : D ((g (dbarForm w + termForm A w + h)).1 - w) =
      h - (g (dbarForm w + termForm A w + h)).2.1 :=
    (map_sub D _ _).trans (sub_eq_sub_iff_add_eq_add.2 (h1.trans (add_comm _ _)))
  have h3 := hl0 _ (by
    rw [h2]
    exact (tsupport_sub h.1 _).trans
      (union_subset hh (g (dbarForm w + termForm A w + h)).2.2))
  rw [map_sub, map_sub, sub_eq_zero] at h3
  exact h3

/-- **First derivatives.** Every form that vanishes at given points is the image of a function that
vanishes there with its derivative, up to a form with support in a given open set that meets all
components. -/
theorem exists_dbar_add_eq_of_jet (A : potentials S n) {O : Set S} (hO : IsOpen O)
    (hne : ∀ p, (connectedComponent p ∩ O).Nonempty) {P : Set S} (hP : P.Finite)
    {f : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ)} (hf : f ∈ antilinearForms S n)
    (hfP : ∀ p ∈ P, f p = 0) :
    ∃ w ∈ realFunctions S n,
      (∀ p ∈ P, w p = 0 ∧ mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) w p = 0) ∧
      ∃ h ∈ antilinearForms S n, tsupport h ⊆ O ∧ ∀ p, dbar w p + A.1 p (w p) + h p = f p := by
  have hO' : IsOpen (O \ P) := hO.sdiff hP.isClosed
  have hne' (p : S) : (connectedComponent p ∩ (O \ P)).Nonempty := by
    rw [← inter_sdiff_assoc]
    exact nonempty_sdiff_of_finite ((BorderedRiemannSurface.isOpen_connectedComponent p).inter hO)
      (hne p) hP
  have := hP.fintype
  obtain ⟨u, hu, huP, g, hg, hgO, hug⟩ := exists_dbar_add_eq_of_points A hO' hne' hP hf
  obtain ⟨v, hv, hvO⟩ := exists_edgeJet_eq A hO' hne' (a := ((↑) : P → S)) (fun p h => h.2 p.2)
    Subtype.val_injective (c := fun p => edgeSlope n p.1 ⟨u, hu⟩) fun p hp => im_edgeSlope hp _
  have hd (p : S) : dbar (⟨u, hu⟩ - v : realFunctions S n).1 p = dbar u p - dbar v.1 p :=
    congrArg (fun η : antilinearForms S n => η.1 p)
      (map_sub dbarForm (⟨u, hu⟩ : realFunctions S n) v)
  refine ⟨_, (⟨u, hu⟩ - v : realFunctions S n).2, fun p hp => ?_, _,
    (⟨g, hg⟩ + (dbarForm v + termForm A v) : antilinearForms S n).2, ?_, fun p => ?_⟩
  · have h1 := congrFun hv ⟨p, hp⟩
    have h2 : v.1 p = 0 := congrArg Prod.fst h1
    have h3 : edgeSlope n p v = edgeSlope n p ⟨u, hu⟩ := congrArg Prod.snd h1
    have h4 : dbar v.1 p + A.1 p (v.1 p) = 0 :=
      image_eq_zero_of_notMem_tsupport (f := (dbarForm v + termForm A v).1) fun h => (hvO h).2 hp
    have h5 := hug p
    rw [huP p hp, map_zero, add_zero, image_eq_zero_of_notMem_tsupport fun h => (hgO h).2 hp,
      hfP p hp, add_zero] at h5
    rw [h2, map_zero, add_zero] at h4
    refine ⟨(congrArg₂ (· - ·) (huP p hp) h2).trans (sub_self _),
      mfderiv_eq_zero_of_edgeSlope ?_ ?_⟩
    · rw [map_sub, h3, sub_self]
    · rw [hd, h4, h5, sub_self]
  · exact (tsupport_add g (dbarForm v + termForm A v).1).trans
      (union_subset (hgO.trans sdiff_subset) (hvO.trans sdiff_subset))
  · rw [hd, ← hug p]
    change dbar u p - dbar v.1 p + A.1 p (u p - v.1 p) + (g p + (dbar v.1 p + A.1 p (v.1 p))) = _
    rw [map_sub]
    abel

end BareCurves

end
