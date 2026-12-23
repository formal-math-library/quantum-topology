/-
Limits at the ends of the strip, exponential with all derivatives, and their calculus.
-/
import Canon.Lemmas.Analysis.EndomorphismInverse
import Canon.Lemmas.FloerAnalysis.Orientation.BoundedDeriv
import Canon.Lemmas.FloerAnalysis.Transverse.StripBounds
import Mathlib.Topology.MetricSpace.Thickening

/-!
# The calculus of limits at the ends

A function of the strip has the limit `l` at an end when, near the end, its derivatives of all
orders are bounded and it tends to `l` exponentially.  Then it converges there exponentially with
all derivatives, and this property passes to pairs, to smooth functions of the value and of `s`,
and to derivatives.

## Main definitions

* `FloerAnalysis.Orientation.EndLimit f l σ`: `f` has the smooth limit `l` at the end `σ`.

## Main results

* `FloerAnalysis.Orientation.EndLimit.convergesAtEnd`, `FloerAnalysis.Orientation.endLimit_of_convergesAtEnd`:
  the comparison with `HeegaardFloer.ConvergesAtEnd`.
* `FloerAnalysis.Orientation.EndLimit.comp`: smooth functions of the value.
* `FloerAnalysis.Orientation.EndLimit.fderivWithin_apply`: derivatives.
* `FloerAnalysis.Orientation.hasBoundedDeriv_of_endLimits`: bounds on the whole strip.
-/

open Set HeegaardFloer
open FloerAnalysis.Transverse (endMap endMap_apply endMap_endMap endMap_mem_strip
  halfStrip_subset_strip)
open scoped ContDiff Topology

noncomputable section

namespace FloerAnalysis.Orientation

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The function tends at the end `σ` to the smooth function `l` of `s` exponentially and has
bounded derivatives of all orders there. -/
structure EndLimit (f : ℝ × ℝ → F) (l : ℝ → F) (σ : ℤˣ) : Prop where
  contDiffOn_limit : ContDiffOn ℝ ∞ l (Icc 0 1)
  exists_bounds : ∃ T δ C : ℝ, 0 < δ ∧ HasBoundedDerivs (f ∘ endMap σ) T ∧
    ∀ p ∈ halfStrip T, ‖f (endMap σ p) - l p.1‖ ≤ C * Real.exp (-δ * p.2)

/-- The first coordinate is not moved by reading at an end. -/
theorem endMap_fst (σ : ℤˣ) (p : ℝ × ℝ) : (endMap σ p).1 = p.1 := by simp [endMap_apply]

/-- A later half strip is smaller. -/
theorem halfStrip_anti {T T' : ℝ} (h : T ≤ T') : halfStrip T' ⊆ halfStrip T :=
  prod_mono Subset.rfl (Ici_subset_Ici.2 h)

/-- Bounded derivatives on a half strip as uniform bounds. -/
theorem uniformBounds_of_hasBoundedDerivs {f : ℝ × ℝ → F} {T : ℝ} (h : HasBoundedDerivs f T) :
    HasUniformDerivBounds ⊤ (fun _ : Unit => f) (halfStrip T) :=
  ⟨fun _ => h.1.of_le le_rfl, fun k _ => (h.2 k).imp fun _ hC _ p hp => hC p hp⟩

/-- Uniform bounds on a half strip as bounded derivatives. -/
theorem hasBoundedDerivs_of_uniformBounds {f : ℝ × ℝ → F} {T : ℝ}
    (h : HasUniformDerivBounds ⊤ (fun _ : Unit => f) (halfStrip T)) : HasBoundedDerivs f T :=
  ⟨(h.1 ()).of_le le_rfl, fun k => (h.2 k le_top).imp fun _ hC p hp => hC () p hp⟩

namespace EndLimit

variable {f g : ℝ × ℝ → F} {l m : ℝ → F} {σ : ℤˣ}

/-- The bounds hold beyond every time. -/
theorem exists_bounds_ge (h : EndLimit f l σ) (T₀ : ℝ) :
    ∃ T δ C : ℝ, T₀ ≤ T ∧ 0 ≤ T ∧ 0 ≤ C ∧ 0 < δ ∧ HasBoundedDerivs (f ∘ endMap σ) T ∧
      ∀ p ∈ halfStrip T, ‖f (endMap σ p) - l p.1‖ ≤ C * Real.exp (-δ * p.2) := by
  obtain ⟨T, δ, C, hδ, hb, hd⟩ := h.exists_bounds
  refine ⟨max T (max T₀ 0), δ, |C|, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _), abs_nonneg C, hδ,
    Transverse.hasBoundedDerivs_mono (le_max_left _ _) hb, fun p hp => ?_⟩
  exact (hd p (halfStrip_anti (le_max_left _ _) hp)).trans
    (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_nonneg _))

/-- A limit at an end is one with all derivatives. -/
theorem convergesAtEnd (h : EndLimit f l σ) : ConvergesAtEnd f l σ := by
  obtain ⟨T, δ, C, -, hT, -, hδ, hb, hd⟩ := h.exists_bounds_ge 0
  refine Transverse.convergesAtEnd_of_decay σ hb h.contDiffOn_limit hδ (C := C) fun p hp hpT => ?_
  have h2 : (endMap σ p).2 = ((σ : ℤ) : ℝ) * p.2 := by rw [endMap_apply]
  have h3 := hd (endMap σ p) ⟨(endMap_mem_strip σ hp).1, by rw [mem_Ici, h2]; exact hpT⟩
  have habs : |p.2| = ((σ : ℤ) : ℝ) * p.2 := by
    rw [← abs_of_nonneg (hT.trans hpT)]
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  rwa [endMap_endMap, endMap_fst, h2, ← habs] at h3

/-- A function that agrees near the end has the same limit. -/
theorem congr (h : EndLimit f l σ) {T₀ : ℝ}
    (hg : ∀ p ∈ strip, T₀ ≤ ((σ : ℤ) : ℝ) * p.2 → g p = f p) : EndLimit g l σ := by
  obtain ⟨T, δ, C, hT₀, -, -, hδ, hb, hd⟩ := h.exists_bounds_ge T₀
  have he : ∀ p ∈ halfStrip T, g (endMap σ p) = f (endMap σ p) := fun p hp => by
    refine hg _ (endMap_mem_strip σ (halfStrip_subset_strip T hp)) (hT₀.trans ?_)
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simpa [endMap_apply] using hp.2
  exact ⟨h.contDiffOn_limit, T, δ, C, hδ, Transverse.hasBoundedDerivs_congr hb he,
    fun p hp => by rw [he p hp]; exact hd p hp⟩

/-- An equal limit function. -/
theorem congr_limit (h : EndLimit f l σ) (hm : EqOn m l (Icc 0 1)) : EndLimit f m σ := by
  obtain ⟨T, δ, C, hδ, hb, hd⟩ := h.exists_bounds
  exact ⟨h.contDiffOn_limit.congr hm, T, δ, C, hδ, hb, fun p hp => by
    rw [hm hp.1]; exact hd p hp⟩

/-- A smooth function of `s` has itself as limit. -/
theorem of_fst (hl : ContDiffOn ℝ ∞ l (Icc 0 1)) (σ : ℤˣ) :
    EndLimit (fun p : ℝ × ℝ => l p.1) l σ :=
  ⟨hl, 0, 1, 0, one_pos, Transverse.hasBoundedDerivs_end
    (Transverse.hasUniformDerivBounds_comp_fst hl) σ 0, fun p _ => by simp [endMap_fst]⟩

/-- A constant has itself as limit. -/
theorem const (c : F) (σ : ℤˣ) : EndLimit (fun _ => c) (fun _ => c) σ :=
  of_fst (l := fun _ => c) contDiffOn_const σ

/-- Pairs of functions with limits have the pair of the limits. -/
theorem prodMk {f : ℝ × ℝ → F} {f' : ℝ × ℝ → G} {l : ℝ → F} {l' : ℝ → G}
    (h : EndLimit f l σ) (h' : EndLimit f' l' σ) :
    EndLimit (fun p => (f p, f' p)) (fun s => (l s, l' s)) σ := by
  obtain ⟨T, δ, C, -, hT0, hC, hδ, hb, hd⟩ := h.exists_bounds_ge 0
  obtain ⟨T', δ', C', hTT', -, hC', hδ', hb', hd'⟩ := h'.exists_bounds_ge T
  refine ⟨h.contDiffOn_limit.prodMk h'.contDiffOn_limit, T', min δ δ', C + C', lt_min hδ hδ',
    hasBoundedDerivs_of_uniformBounds ((uniformBounds_of_hasBoundedDerivs
      (Transverse.hasBoundedDerivs_mono hTT' hb)).prodMk (uniformBounds_of_hasBoundedDerivs hb')
      (uniqueDiffOn_halfStrip T')), fun p hp => ?_⟩
  have hp0 : 0 ≤ p.2 := (hT0.trans hTT').trans hp.2
  have he : ∀ {D e : ℝ}, 0 ≤ D → min δ δ' ≤ e →
      D * Real.exp (-e * p.2) ≤ D * Real.exp (-min δ δ' * p.2) := fun hD he =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hD
  rw [add_mul, Prod.norm_def]
  exact max_le
    (((hd p ⟨hp.1, hTT'.trans hp.2⟩).trans (he hC (min_le_left _ _))).trans
      (le_add_of_nonneg_right (by positivity)))
    (((hd' p hp).trans (he hC' (min_le_right _ _))).trans
      (le_add_of_nonneg_left (by positivity)))

/-- **Smooth functions of the value.** A function of `s` and of the value that is smooth near the
graph of the limit has at the end its value at the limit. -/
theorem comp [FiniteDimensional ℝ E] {f : ℝ × ℝ → E} {l : ℝ → E} (h : EndLimit f l σ)
    {Φ : ℝ × E → G} {V : Set (ℝ × E)} (hV : IsOpen V)
    (hΦ : ContDiffOn ℝ ∞ Φ (Icc (0 : ℝ) 1 ×ˢ univ ∩ V))
    (hl : ∀ s ∈ Icc (0 : ℝ) 1, (s, l s) ∈ V) :
    EndLimit (fun p => Φ (p.1, f p)) (fun s => Φ (s, l s)) σ := by
  have hK : IsCompact ((fun s => (s, l s)) '' Icc 0 1) :=
    isCompact_Icc.image_of_continuousOn (continuousOn_id.prodMk h.contDiffOn_limit.continuousOn)
  obtain ⟨ρ, hρ, hsub⟩ := hK.exists_thickening_subset_open hV (image_subset_iff.2 hl)
  have hmem : ∀ a ∈ Icc (0 : ℝ) 1 ×ˢ Metric.ball (0 : E) ρ, (a.1, l a.1 + a.2) ∈ V := fun a ha =>
    hsub (Metric.mem_thickening_iff.2 ⟨(a.1, l a.1), mem_image_of_mem _ ha.1, by
      rw [dist_eq_norm]
      simpa [Prod.norm_def, hρ] using ha.2⟩)
  have hG : ContDiffOn ℝ ∞ (fun a : ℝ × E => Φ (a.1, l a.1 + a.2))
      (Icc (0 : ℝ) 1 ×ˢ Metric.ball 0 ρ) :=
    hΦ.comp (contDiff_fst.contDiffOn.prodMk
      ((h.contDiffOn_limit.comp contDiff_fst.contDiffOn fun a ha => ha.1).add
        contDiff_snd.contDiffOn))
      fun a ha => ⟨⟨ha.1, mem_univ _⟩, hmem a ha⟩
  refine ⟨hΦ.comp (contDiffOn_id.prodMk h.contDiffOn_limit)
    fun s hs => ⟨⟨hs, mem_univ _⟩, hl s hs⟩, ?_⟩
  obtain ⟨T, δ, C, -, hT0, hC, hδ, hb, hd⟩ := h.exists_bounds_ge 0
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 (Filter.Tendsto.eventually
    ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Filter.tendsto_id.const_mul_atTop hδ)).const_mul C)
    (gt_mem_nhds (show C * 0 < ρ / 2 by simpa using half_pos hρ)))
  set T' := max T M
  obtain ⟨hcomp, L, hL⟩ := Transverse.hasBoundedDerivs_comp_static (c := (0 : E)) (half_pos hρ).le
    (half_lt_self hρ) hG
  have hfl : HasBoundedDerivs (fun p => f (endMap σ p) - l p.1) T' := by
    refine hasBoundedDerivs_of_uniformBounds ?_
    have h1 := uniformBounds_of_hasBoundedDerivs
      (Transverse.hasBoundedDerivs_mono (le_max_left T M) hb)
    have h2 := (Transverse.hasUniformDerivBounds_comp_fst h.contDiffOn_limit).mono
      (halfStrip_subset_strip T') (uniqueDiffOn_halfStrip T') TR.uniqueDiffOn_strip
    exact h1.sub h2 (uniqueDiffOn_halfStrip T')
  have hsmall : ∀ p ∈ halfStrip T', ‖f (endMap σ p) - l p.1 - 0‖ ≤ ρ / 2 := fun p hp => by
    rw [sub_zero]
    refine (hd p (halfStrip_anti (le_max_left _ _) hp)).trans ?_
    simpa [neg_mul] using (hM p.2 ((le_max_right _ _).trans hp.2)).le
  refine ⟨T', δ, |L| * C, hδ, Transverse.hasBoundedDerivs_congr (hcomp hfl hsmall)
    fun p _ => by simp [endMap_fst], fun p hp => ?_⟩
  have h1 := hL p.1 hp.1 (f (endMap σ p) - l p.1) (hsmall p hp)
  simp only [sub_zero, add_zero, add_sub_cancel] at h1
  simp only [endMap_fst]
  refine h1.trans ?_
  rw [mul_assoc]
  exact mul_le_mul (le_abs_self L) (hd p (halfStrip_anti (le_max_left _ _) hp)) (norm_nonneg _)
    (abs_nonneg L)

/-- A smooth function of the value, defined everywhere. -/
theorem comp_contDiff [FiniteDimensional ℝ E] {f : ℝ × ℝ → E} {l : ℝ → E} (h : EndLimit f l σ)
    {Φ : E → G} (hΦ : ContDiff ℝ ∞ Φ) : EndLimit (fun p => Φ (f p)) (fun s => Φ (l s)) σ :=
  h.comp (Φ := fun a => Φ a.2) isOpen_univ (hΦ.comp contDiff_snd).contDiffOn fun _ _ => mem_univ _

/-- Sums. -/
theorem add [FiniteDimensional ℝ F] (h : EndLimit f l σ) (h' : EndLimit g m σ) :
    EndLimit (fun p => f p + g p) (fun s => l s + m s) σ :=
  (h.prodMk h').comp_contDiff (contDiff_fst.add contDiff_snd)

/-- Products in the algebra of linear maps. -/
theorem mul [FiniteDimensional ℝ E] {A B : ℝ × ℝ → E →L[ℝ] E} {a b : ℝ → E →L[ℝ] E}
    (h : EndLimit A a σ) (h' : EndLimit B b σ) :
    EndLimit (fun p => A p * B p) (fun s => a s * b s) σ :=
  (h.prodMk h').comp_contDiff
    (Φ := fun q : (E →L[ℝ] E) × (E →L[ℝ] E) => q.1 * q.2) (contDiff_fst.clm_comp contDiff_snd)

/-- Inverses in the algebra of linear maps. -/
theorem inverse [FiniteDimensional ℝ E] {A : ℝ × ℝ → E →L[ℝ] E} {a : ℝ → E →L[ℝ] E}
    (h : EndLimit A a σ) (ha : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (a s)) :
    EndLimit (fun p => Ring.inverse (A p)) (fun s => Ring.inverse (a s)) σ :=
  h.comp (Φ := fun q : ℝ × (E →L[ℝ] E) => Ring.inverse q.2)
    (V := {q | IsUnit q.2}) (Units.isOpen.preimage continuous_snd)
    (fun q hq => by
      obtain ⟨u, hu⟩ : IsUnit q.2 := hq.2
      have hd := u.contDiffAt_ringInverse (n := ∞)
      rw [hu] at hd
      exact (hd.comp q contDiffAt_snd).contDiffWithinAt) ha

end EndLimit

/-- A function that is smooth near an end and converges there with all derivatives to a smooth
function of `s` has it as limit. -/
theorem endLimit_of_convergesAtEnd {f : ℝ × ℝ → F} {l : ℝ → F} {σ : ℤˣ} {R : ℝ}
    (hf : ContDiffOn ℝ ∞ f (endRegion σ R)) (hl : ContDiffOn ℝ ∞ l (Icc 0 1))
    (h : ConvergesAtEnd f l σ) : EndLimit f l σ := by
  obtain ⟨δ, hδ, C, R₀, hC⟩ := h 0
  set T := max (R + 1) (max R₀ 0)
  have hmaps : MapsTo (endMap σ) (halfStrip T) (endRegion σ R) := fun p hp => by
    refine ⟨endMap_mem_strip σ (halfStrip_subset_strip T hp), ?_⟩
    show R < ((σ : ℤ) : ℝ) * (endMap σ p).2
    have : R + 1 ≤ p.2 := (le_max_left _ _).trans hp.2
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [endMap_apply] <;> linarith
  have hes : ∀ p : ℝ × ℝ, ((σ : ℤ) : ℝ) * (endMap σ p).2 = p.2 := fun p => by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [endMap_apply]
  have hd : ∀ p ∈ halfStrip T, ‖f (endMap σ p) - l p.1‖ ≤ C * Real.exp (-δ * p.2) := fun p hp => by
    have h0 : 0 ≤ p.2 := ((le_max_right _ _).trans (le_max_right _ _)).trans hp.2
    have h1 := hC (endMap σ p) (endMap_mem_strip σ (halfStrip_subset_strip T hp))
      (by rw [hes]; exact ((le_max_left _ _).trans (le_max_right _ _)).trans hp.2)
    rw [norm_iteratedFDerivWithin_zero, endMap_fst] at h1
    have : |(endMap σ p).2| = p.2 := by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [endMap_apply, abs_of_nonneg h0]
    rwa [this] at h1
  have hsm : ContDiffOn ℝ ∞ (f ∘ endMap σ) (halfStrip T) :=
    hf.comp (endMap σ).toContinuousLinearEquiv.contDiff.contDiffOn hmaps
  have hlb := Transverse.hasBoundedDerivs_end (Transverse.hasUniformDerivBounds_comp_fst hl) σ T
  refine ⟨hl, T, δ, C, hδ, ?_, hd⟩
  suffices hu : HasBoundedDerivs (fun p => f (endMap σ p) - l p.1) T by
    refine Transverse.hasBoundedDerivs_congr (hasBoundedDerivs_of_uniformBounds
      ((uniformBounds_of_hasBoundedDerivs hu).add (uniformBounds_of_hasBoundedDerivs hlb)
        (uniqueDiffOn_halfStrip T))) fun p _ => ?_
    simp [endMap_fst]
  refine ⟨hsm.sub (hl.comp contDiff_fst.contDiffOn fun p hp => hp.1), fun n => ?_⟩
  obtain ⟨δn, hδn, Cn, Rn, hn⟩ := h n
  set g : ℝ × ℝ → F := fun p => f (endMap σ p) - l p.1
  obtain ⟨C₁, hC₁⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := T) (b := max Rn T + 1))).exists_bound_of_continuousOn
    (((hsm.sub (hl.comp contDiff_fst.contDiffOn fun p hp => hp.1) :
      ContDiffOn ℝ ∞ g (halfStrip T)).continuousOn_iteratedFDerivWithin (m := n)
        (by exact_mod_cast le_top) (uniqueDiffOn_halfStrip T)).mono fun p hp => ⟨hp.1, hp.2.1⟩)
  refine ⟨max C₁ |Cn|, fun p hp => ?_⟩
  rcases le_or_gt p.2 (max Rn T + 1) with ht | ht
  · exact (hC₁ p ⟨hp.1, hp.2, ht⟩).trans (le_max_left _ _)
  · have hps := halfStrip_subset_strip T hp
    rw [iteratedFDerivWithin_halfStrip g n (by linarith [le_max_right Rn T]),
      show (Icc 0 1 ×ˢ univ : Set (ℝ × ℝ)) = strip from rfl,
      show g = (fun q => f q - l q.1) ∘ endMap σ from funext fun q => by simp [g, endMap_fst],
      Transverse.norm_iteratedFDerivWithin_endMap _ σ n hps]
    refine (hn _ (endMap_mem_strip σ hps) (by rw [hes]; linarith [le_max_left Rn T])).trans ?_
    refine ((mul_le_mul_of_nonneg_right (le_abs_self Cn) (Real.exp_nonneg _)).trans
      (mul_le_of_le_one_right (abs_nonneg Cn) ?_)).trans (le_max_right _ _)
    exact Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg (endMap σ p).2])

namespace EndLimit

variable {f : ℝ × ℝ → F} {l : ℝ → F} {σ : ℤˣ}

/-- **Derivatives.** The derivative in a fixed direction tends to that of the limit. -/
theorem fderivWithin_apply (h : EndLimit f l σ) (v : ℝ × ℝ) :
    EndLimit (fun p => fderivWithin ℝ f strip p v) (fun s => v.1 • derivWithin l (Icc 0 1) s)
      σ := by
  obtain ⟨T, δ, C, -, hT0, -, hδ, hb, hd⟩ := h.exists_bounds_ge 0
  have hU := uniqueDiffOn_halfStrip T
  have hlb : HasBoundedDerivs (fun p : ℝ × ℝ => l p.1) T := hasBoundedDerivs_of_uniformBounds
    ((Transverse.hasUniformDerivBounds_comp_fst h.contDiffOn_limit).mono
      (halfStrip_subset_strip T) hU TR.uniqueDiffOn_strip)
  set g : ℝ × ℝ → F := fun p => f (endMap σ p) - l p.1 with hg
  have hgb : HasBoundedDerivs g T := hasBoundedDerivs_of_uniformBounds
    ((uniformBounds_of_hasBoundedDerivs hb).sub (uniformBounds_of_hasBoundedDerivs hlb) hU)
  obtain ⟨D, -, hD⟩ := exists_iteratedFDerivWithin_exp_decay hgb hδ.le
    (C := C * Real.exp (-δ * T)) (fun p hp => (hd p hp).trans_eq (by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring)) 1
  set e : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ := (endMap σ).toContinuousLinearEquiv with he
  have hv1 : (endMap σ v).1 = v.1 := endMap_fst σ v
  have hpre : e ⁻¹' strip = strip := by
    ext p
    simp [he, HeegaardFloer.strip, endMap_fst]
  -- the derivative at an end, inside the half strip
  have key : ∀ q ∈ halfStrip (T + 1),
      fderivWithin ℝ f strip (endMap σ q) v =
        fderivWithin ℝ (f ∘ endMap σ) (halfStrip T) q (endMap σ v) := by
    intro q hq
    have hqT : T < q.2 := by
      have := hq.2
      simp only [mem_Ici] at this
      linarith
    have hev : (halfStrip T : Set (ℝ × ℝ)) =ᶠ[𝓝 q] strip := by
      filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hqT] with z hz
      exact propext ⟨fun hz' => halfStrip_subset_strip T hz', fun hz' => ⟨hz'.1, le_of_lt hz⟩⟩
    rw [fderivWithin_congr_set hev]
    have h1 := e.comp_right_fderivWithin (f := f) (s := strip) (x := q)
      (by rw [hpre]; exact TR.uniqueDiffOn_strip q (halfStrip_subset_strip _ hq))
    rw [hpre] at h1
    rw [show f ∘ endMap σ = f ∘ e from rfl, h1]
    show _ = fderivWithin ℝ f strip (e q) (endMap σ (endMap σ v))
    rw [endMap_endMap]
    rfl
  have hbd : HasBoundedDerivs ((fun p => fderivWithin ℝ f strip p v) ∘ endMap σ) (T + 1) := by
    refine Transverse.hasBoundedDerivs_congr (f := fun q =>
      fderivWithin ℝ (f ∘ endMap σ) (halfStrip T) q (endMap σ v)) ?_ key
    refine Transverse.hasBoundedDerivs_mono (le_add_of_nonneg_right zero_le_one) ?_
    exact hasBoundedDerivs_of_uniformBounds ((uniformBounds_of_hasBoundedDerivs hb.fderivWithin).clm_comp
      (ContinuousLinearMap.apply ℝ F (endMap σ v)) hU)
  refine ⟨(h.contDiffOn_limit.derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).const_smul v.1,
    T + 1, δ / 2, D * Real.exp (δ / 2 * T) * ‖endMap σ v‖, half_pos hδ, hbd, fun q hq => ?_⟩
  rw [key q hq]
  have hqT : q ∈ halfStrip T := halfStrip_anti (le_add_of_nonneg_right zero_le_one) hq
  have hl1 : HasFDerivWithinAt (fun p : ℝ × ℝ => l p.1)
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (derivWithin l (Icc 0 1) q.1)).comp
        (ContinuousLinearMap.fst ℝ ℝ ℝ)) (halfStrip T) q :=
    ((h.contDiffOn_limit.differentiableOn (by simp) q.1 hq.1).hasDerivWithinAt.hasFDerivWithinAt).comp
      q hasFDerivWithinAt_fst fun p hp => hp.1
  have h1 : fderivWithin ℝ g (halfStrip T) q (endMap σ v) =
      fderivWithin ℝ (f ∘ endMap σ) (halfStrip T) q (endMap σ v) -
        v.1 • derivWithin l (Icc 0 1) q.1 := by
    have hgd : HasFDerivWithinAt g _ (halfStrip T) q :=
      ((hb.1.differentiableOn (by simp)) q hqT).hasFDerivWithinAt.fun_sub hl1
    rw [hgd.fderivWithin (hU q hqT)]
    simp [hv1]
  rw [← h1]
  refine ((fderivWithin ℝ g (halfStrip T) q).le_opNorm _).trans ?_
  refine (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans_eq (mul_right_comm _ _ _)
  have h2 := hD q hqT
  rw [norm_iteratedFDerivWithin_one _ (hU q hqT)] at h2
  refine h2.trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- Read on the edge `s = c` the function tends to the value of the limit at `c`. -/
theorem atEdge (h : EndLimit f l σ) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    EndLimit (fun p => f (c, p.2)) (fun _ => l c) σ := by
  obtain ⟨T, δ, C, hδ, hb, hd⟩ := h.exists_bounds
  have hU := uniqueDiffOn_halfStrip T
  have hmaps : MapsTo (fun p : ℝ × ℝ => (c, p.2)) (halfStrip T) (halfStrip T) := fun p hp =>
    ⟨hc, hp.2⟩
  have hA : ∀ q ∈ halfStrip T, HasFDerivWithinAt (fun p : ℝ × ℝ => (c, p.2))
      ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) (halfStrip T) q := fun q _ =>
    (hasFDerivWithinAt_const c q _).prodMk hasFDerivWithinAt_snd
  refine ⟨contDiffOn_const, T, δ, C, hδ, ⟨hb.1.comp
    (contDiff_const.prodMk contDiff_snd).contDiffOn hmaps |>.congr fun p _ => ?_, fun n => ?_⟩,
    fun p hp => ?_⟩
  · simp [endMap_apply]
  · obtain ⟨D, -, hD⟩ := (uniformBounds_of_hasBoundedDerivs hb).exists_forall_le n le_top
    refine ⟨n.factorial * D * 1 ^ n, fun p hp => ?_⟩
    rw [iteratedFDerivWithin_congr (f := (f ∘ endMap σ) ∘ fun p : ℝ × ℝ => (c, p.2))
      (f₁ := (fun p => f (c, p.2)) ∘ endMap σ)
      (fun p _ => by simp [endMap_apply]) hp]
    refine norm_iteratedFDerivWithin_comp_le hb.1 (contDiff_const.prodMk contDiff_snd).contDiffOn
      (by exact_mod_cast le_top) hU hU hmaps hp (fun j hj => hD j hj () _ (hmaps hp))
      fun j hj1 _ => ?_
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [one_pow, ← norm_iteratedFDerivWithin_fderivWithin hU hp,
      iteratedFDerivWithin_congr (fun q hq => (hA q hq).fderivWithin (hU q hq)) hp]
    rcases eq_or_ne i 0 with rfl | hi
    · rw [norm_iteratedFDerivWithin_zero]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
      simp [Prod.norm_def]
    · simp [iteratedFDerivWithin_const_of_ne hi]
  · have := hd (c, p.2) ⟨hc, hp.2⟩
    simpa [endMap_apply] using this

end EndLimit

/-- A smooth function of the strip with limits at both ends has bounded derivatives. -/
theorem hasBoundedDeriv_of_endLimits {f : ℝ × ℝ → F} {l m : ℝ → F}
    (hf : ContDiffOn ℝ ∞ f HeegaardFloer.strip) (hl : EndLimit f l 1) (hm : EndLimit f m (-1)) :
    HasBoundedDeriv f HeegaardFloer.strip := by
  obtain ⟨T, -, -, -, hb, -⟩ := hl.exists_bounds
  obtain ⟨T', -, -, hT, -, -, -, hb', -⟩ := hm.exists_bounds_ge T
  have h := Transverse.hasUniformDerivBounds_strip_of_ends hf
    (T := T') (Transverse.hasBoundedDerivs_congr (Transverse.hasBoundedDerivs_mono hT hb)
      fun p _ => by simp [endMap_apply])
    (Transverse.hasBoundedDerivs_congr hb' fun p _ => by
      simp [endMap_apply, Transverse.timeFlip_apply])
  exact ⟨hf, fun n => (h.2 n le_top).imp fun _ hC p hp => hC () p hp⟩

end FloerAnalysis.Orientation
