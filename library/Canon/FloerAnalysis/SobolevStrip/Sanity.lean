/-
Tests for the Sobolev spaces of order one on the strip.
-/
import Canon.FloerAnalysis.SobolevStrip
import Canon.Lemmas.FloerAnalysis.LP.StripComplete
import Canon.Lemmas.FloerAnalysis.LP.WeightedStrip
import Canon.Lemmas.FloerAnalysis.StripModel.StripJets
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Tests for the Sobolev spaces on the strip

A `C^1` map with compact support is, with its classical partial derivatives, a member, also when
it does not vanish on the edges; the derivatives of a member are determined by the map, so that a
member is determined by its first component; the representative continuous on the closed strip is
unique, so that the condition on each edge is a condition on the map.  The bump at the middle of
an edge with real values is a member for real boundary values at that edge, the same bump times
`i` is not, and a zero map with a non-zero derivative is no member.  For `2 < p < ∞` the continuous
representative always exists, so that without conditions on the edges every map of class `W^{1,p}`
is a member, and the space with boundary conditions is a Banach space.  The closed strip gives the
space of the open one, the norm is equivalent to the usual one, a bump with a jump is no member,
and a boundary condition that varies along an edge is taken point by point.  Multiplication by the
weight `e^(δτ/p)` carries the `δ`-weighted spaces to these.
-/

noncomputable section

namespace FloerAnalysis.SobolevStripSanity

open scoped ContDiff ENNReal
open MeasureTheory Set StripModel Filter

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- The classical derivative of a `C^1` map is a weak one, on every domain. -/
theorem hasWeakPartial_fderiv {f : ℝ × ℝ → V} (hf : ContDiff ℝ 1 f) (U : Set (ℝ × ℝ))
    (v : ℝ × ℝ) : HasWeakPartial U v f fun x => fderiv ℝ f x v := by
  intro w hw hc hs
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by simp)
  refine ⟨?_, ?_, setIntegral_smul_fderiv hf hw1 hc (hs.trans interior_subset) v⟩
  · exact ((hw.continuous.smul ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const))
      |>.integrable_of_hasCompactSupport hc.smul_right).integrableOn
  · exact (((hw1.continuous_fderiv one_ne_zero).clm_apply continuous_const |>.smul hf.continuous)
      |>.integrable_of_hasCompactSupport ((hc.fderiv_apply ℝ v).smul_right)).integrableOn

/-- A `C^1` map with compact support, with its partial derivatives, lies in `W^{1,p}`. -/
theorem exists_mem_sobolevSpace_of_contDiff {f : ℝ × ℝ → V} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (U : Set (ℝ × ℝ)) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ ξ ∈ sobolevSpace V U p, ⇑ξ =ᵐ[volume.restrict U] jet f := by
  refine ⟨(memLp_jet hf hc U p).toLp _, ?_, (memLp_jet hf hc U p).coeFn_toLp⟩
  have h := (memLp_jet hf hc U p).coeFn_toLp
  exact ⟨(hasWeakPartial_fderiv hf U (1, 0)).congr
      (h.mono fun x hx => by simp only [hx, jet]) (h.mono fun x hx => by simp only [hx, jet]),
    (hasWeakPartial_fderiv hf U (0, 1)).congr
      (h.mono fun x hx => by simp only [hx, jet]) (h.mono fun x hx => by simp only [hx, jet])⟩

/-- A `C^1` map with compact support whose values on the two edges lie in the given subspaces,
with its partial derivatives, is a member. -/
theorem exists_mem_stripBoundarySpace_of_contDiff {f : ℝ × ℝ → V} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) {F₀ F₁ : ℝ → Submodule ℝ V}
    (hb : ∀ t, f (0, t) ∈ F₀ t ∧ f (1, t) ∈ F₁ t) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ ξ ∈ stripBoundarySpace F₀ F₁ p, ⇑ξ =ᵐ[volume.restrict strip] jet f := by
  obtain ⟨ξ, hξ, he⟩ := exists_mem_sobolevSpace_of_contDiff hf hc strip p
  exact ⟨ξ, ⟨hξ, f, hf.continuous.continuousOn,
    he.mono fun x hx => by simp only [hx, jet], hb⟩, he⟩

/-- Weak derivatives on the strip are unique, up to a null set. -/
theorem hasWeakPartial_unique [FiniteDimensional ℝ V] {p : ℝ≥0∞} (hp : 1 ≤ p) {v : ℝ × ℝ}
    {f g g' : ℝ × ℝ → V} (hg : MemLp g p (volume.restrict strip))
    (hg' : MemLp g' p (volume.restrict strip)) (h : HasWeakPartial strip v f g)
    (h' : HasWeakPartial strip v f g') : g =ᵐ[volume.restrict strip] g' :=
  ae_eq_of_integral_smul_eq hp hg hg' fun w hw hc hs =>
    (h w hw hc hs).2.2.trans (h' w hw hc hs).2.2.symm

/-- A member is determined by its map: the recorded derivatives are no further data. -/
theorem eq_of_fst_ae_eq [FiniteDimensional ℝ V] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {ξ η : Lp (V × V × V) p (volume.restrict strip)} (hξ : ξ ∈ sobolevSpace V strip p)
    (hη : η ∈ sobolevSpace V strip p)
    (h : (fun x => (ξ x).1) =ᵐ[volume.restrict strip] fun x => (η x).1) : ξ = η := by
  have h1 := hasWeakPartial_unique Fact.out (MemLp.fst (MemLp.snd (Lp.memLp ξ))) (MemLp.fst (MemLp.snd (Lp.memLp η)))
    hξ.1 (hη.1.congr h.symm Filter.EventuallyEq.rfl)
  have h2 := hasWeakPartial_unique Fact.out (MemLp.snd (MemLp.snd (Lp.memLp ξ))) (MemLp.snd (MemLp.snd (Lp.memLp η)))
    hξ.2 (hη.2.congr h.symm Filter.EventuallyEq.rfl)
  refine Lp.ext ?_
  filter_upwards [h, h1, h2] with x hx hx1 hx2
  exact Prod.ext hx (Prod.ext hx1 hx2)

/-- The recorded derivatives of a member whose map is `C^1` are the classical ones. -/
theorem ae_eq_jet_of_mem [FiniteDimensional ℝ V] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : ℝ × ℝ → V} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    {ξ : Lp (V × V × V) p (volume.restrict strip)} (hξ : ξ ∈ sobolevSpace V strip p)
    (h : (fun x => (ξ x).1) =ᵐ[volume.restrict strip] f) :
    ⇑ξ =ᵐ[volume.restrict strip] jet f := by
  obtain ⟨η, hη, he⟩ := exists_mem_sobolevSpace_of_contDiff hf hc strip p
  rw [eq_of_fst_ae_eq hξ hη (h.trans (he.mono fun x hx => by simp only [hx, jet]))]
  exact he

/-- The representative continuous on the closed strip of a member takes, at every point of it, the
values of every continuous map equal to the member almost everywhere, so that the edge conditions
hold for each of them. -/
theorem boundary_values_of_mem {p : ℝ≥0∞} [Fact (1 ≤ p)] {F₀ F₁ : ℝ → Submodule ℝ V}
    {ξ : Lp (V × V × V) p (volume.restrict strip)} (hξ : ξ ∈ stripBoundarySpace F₀ F₁ p)
    {f : ℝ × ℝ → V} (hf : ContinuousOn f strip)
    (h : (fun x => (ξ x).1) =ᵐ[volume.restrict strip] f) (t : ℝ) :
    f (0, t) ∈ F₀ t ∧ f (1, t) ∈ F₁ t := by
  obtain ⟨-, u, hu, he, hb⟩ := hξ
  have := eqOn_strip (h.symm.trans he) hf hu
  rw [this ⟨⟨le_rfl, zero_le_one⟩, trivial⟩, this ⟨⟨zero_le_one, le_rfl⟩, trivial⟩]
  exact hb t

/-- A member with non-zero values on an edge: the bump at `(0, 0)`, for real values at `s = 0` and
imaginary ones at `s = 1`. -/
theorem exists_mem_bump_zero :
    haveI : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
    ∃ ξ ∈ stripBoundarySpace (fun _ => Submodule.span ℝ {(1 : ℂ)})
      (fun _ => Submodule.span ℝ {Complex.I}) 3,
      (fun x => (ξ x).1) =ᵐ[volume.restrict strip] fun x => bump 0 x • (1 : ℂ) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  obtain ⟨hf, hc⟩ := contDiff_bump_smul 0 (contDiff_const (c := (1 : ℂ)))
  obtain ⟨ξ, hξ, he⟩ := exists_mem_stripBoundarySpace_of_contDiff
    (F₀ := fun _ => Submodule.span ℝ {(1 : ℂ)}) (F₁ := fun _ => Submodule.span ℝ {Complex.I})
    hf hc (fun t => ⟨Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), by
      rw [bump_eq_zero (by norm_num), zero_smul]; exact zero_mem _⟩) 3
  exact ⟨ξ, hξ, he.mono fun x hx => by simp only [hx, jet]⟩

/-- The bump at the edge `s = 0` times `i` is no member for real values at that edge. -/
theorem not_mem_bump_zero :
    haveI : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
    ¬ ∃ ξ ∈ stripBoundarySpace (fun _ => Submodule.span ℝ {(1 : ℂ)})
      (fun _ => (⊤ : Submodule ℝ ℂ)) 3,
      (fun x => (ξ x).1) =ᵐ[volume.restrict strip] fun x => bump 0 x • Complex.I := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  rintro ⟨ξ, hξ, he⟩
  have h := (boundary_values_of_mem hξ
    ((bump 0).continuous.smul continuous_const).continuousOn he 0).1
  simp only [Pi.smul_apply', bump_center, one_smul, Submodule.mem_span_singleton] at h
  obtain ⟨r, hr⟩ := h
  simpa using congrArg Complex.im hr

/-- The bump at the edge `s = 1` times `i` is no member for real values at that edge. -/
theorem not_mem_bump_one :
    haveI : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
    ¬ ∃ ξ ∈ stripBoundarySpace (fun _ => (⊤ : Submodule ℝ ℂ))
      (fun _ => Submodule.span ℝ {(1 : ℂ)}) 3,
      (fun x => (ξ x).1) =ᵐ[volume.restrict strip] fun x => bump 1 x • Complex.I := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  rintro ⟨ξ, hξ, he⟩
  have h := (boundary_values_of_mem hξ
    ((bump 1).continuous.smul continuous_const).continuousOn he 0).2
  simp only [Pi.smul_apply', bump_center, one_smul, Submodule.mem_span_singleton] at h
  obtain ⟨r, hr⟩ := h
  simpa using congrArg Complex.im hr

/-- The coordinate `s`, cut off, with the derivatives that it has, is in `W^{1,3}`. -/
theorem exists_mem_sobolevSpace_coordinate :
    haveI : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
    ∃ ξ ∈ sobolevSpace ℝ strip 3,
      ⇑ξ =ᵐ[volume.restrict strip] jet fun x : ℝ × ℝ => bump 0 x • x.1 := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  obtain ⟨hf, hc⟩ := contDiff_bump_smul 0 (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (n := ∞))
  exact exists_mem_sobolevSpace_of_contDiff hf hc strip 3

/-- The bump at an edge, with the derivatives that it has, is in `W^{1,3}`: the weak derivative
puts no condition on the values at the edge. -/
theorem exists_mem_sobolevSpace_edge :
    haveI : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
    ∃ ξ ∈ sobolevSpace ℝ strip 3, ⇑ξ =ᵐ[volume.restrict strip] jet fun x => bump 0 x := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  exact exists_mem_sobolevSpace_of_contDiff ((bump 0).contDiff (n := 1))
    (bump 0).hasCompactSupport strip 3

/-- The zero map with a non-zero derivative is no member. -/
theorem not_mem_zero_with_derivative :
    haveI : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
    ¬ ∃ ξ ∈ sobolevSpace ℝ strip 3,
      ⇑ξ =ᵐ[volume.restrict strip] fun x => ((0 : ℝ), bump 0 x, (0 : ℝ)) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  rintro ⟨ξ, hξ, he⟩
  obtain ⟨w, hw, hc, hs, hpos⟩ := exists_test
  have hsi := hs.trans box_subset_interior_strip
  have h := ((hξ.1.congr (f' := fun _ => (0 : ℝ)) (g' := fun x => bump 0 x)
    (he.mono fun x hx => by simp only [hx])
    (he.mono fun x hx => by simp only [hx])) w hw hc hsi).2.2
  simp only [smul_zero, integral_zero, neg_zero] at h
  rw [setIntegral_smul_eq (hsi.trans interior_subset)] at h
  have : (fun x => w x • bump 0 x) = w := funext fun x => by
    by_cases hx : x ∈ box
    · rw [bump_eq_one hx, smul_eq_mul, mul_one]
    · simp [image_eq_zero_of_notMem_tsupport fun h => hx (hs h)]
  rw [this] at h
  exact hpos.ne' h

/-- For `2 < p < ∞` and no condition on the edges the space is all of `W^{1,p}` of the strip: every
such map has a representative continuous on the closed strip. -/
theorem stripBoundarySpace_top {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [FiniteDimensional ℝ V] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) :
    stripBoundarySpace (fun _ => (⊤ : Submodule ℝ V)) (fun _ => ⊤) p = sobolevSpace V strip p := by
  refine le_antisymm (fun ξ hξ => hξ.1) fun ξ hξ => ⟨hξ, ?_⟩
  obtain ⟨C, hC⟩ := FloerAnalysis.LP.exists_continuous_rep_strip (V := V) hp hp'
  obtain ⟨u, hu, he, -, -⟩ := hC _ _ _ (MemLp.fst (Lp.memLp ξ))
    (MemLp.fst (MemLp.snd (Lp.memLp ξ))) (MemLp.snd (MemLp.snd (Lp.memLp ξ))) hξ.1 hξ.2
  exact ⟨u, hu, he, fun _ => ⟨trivial, trivial⟩⟩

/-- For `2 < p < ∞` the space with boundary conditions is a Banach space. -/
theorem completeSpace_of_two_lt {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (F₀ F₁ : ℝ → Submodule ℝ ℂ) : CompleteSpace (stripBoundarySpace F₀ F₁ p) :=
  completeSpace_stripBoundarySpace hp hp' F₀ F₁

/-- The Sobolev space is closed in `L^p`, so it is a Banach space for every domain and exponent. -/
theorem isClosed_sobolev (U : Set (ℝ × ℝ)) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsClosed (sobolevSpace V U p : Set (Lp (V × V × V) p (volume.restrict U))) :=
  isClosed_sobolevSpace U

/-- The closed strip and the open one have the same weak derivatives, so that the space on the
closed strip is the usual one of the open strip. -/
theorem hasWeakPartial_interior_strip (v : ℝ × ℝ) (f g : ℝ × ℝ → V) :
    HasWeakPartial (interior strip) v f g ↔ HasWeakPartial strip v f g := by
  simp only [HasWeakPartial, interior_interior,
    integrableOn_congr_set_ae interior_strip_ae_eq, setIntegral_congr_set interior_strip_ae_eq]

/-- The norm is equivalent to the usual one of `W^{1,p}`: it bounds the `L^p` norms of the map and
of its two partial derivatives and is at most their sum. -/
theorem eLpNorm_components_le (U : Set (ℝ × ℝ)) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (ξ : sobolevSpace V U p) :
    let μ : Measure (ℝ × ℝ) := volume.restrict U
    let η : Lp (V × V × V) p μ := ξ
    eLpNorm (fun x => (η x).1) p μ ≤ ‖η‖ₑ ∧ eLpNorm (fun x => (η x).2.1) p μ ≤ ‖η‖ₑ ∧
      eLpNorm (fun x => (η x).2.2) p μ ≤ ‖η‖ₑ ∧
      ‖η‖ₑ ≤ eLpNorm (fun x => (η x).1) p μ + eLpNorm (fun x => (η x).2.1) p μ +
        eLpNorm (fun x => (η x).2.2) p μ := by
  intro μ η
  have h := Lp.memLp η
  simp only [Lp.enorm_def]
  refine ⟨eLpNorm_mono fun x => norm_fst_le (η x),
    eLpNorm_mono fun x => (norm_fst_le _).trans (norm_snd_le (η x)),
    eLpNorm_mono fun x => (norm_snd_le _).trans (norm_snd_le (η x)), ?_⟩
  have m1 := h.1.fst.norm
  have m2 := h.1.snd.fst.norm
  have m3 := h.1.snd.snd.norm
  calc eLpNorm η p μ
      ≤ eLpNorm ((fun x => ‖(η x).1‖) + (fun x => ‖(η x).2.1‖) + fun x => ‖(η x).2.2‖) p μ := by
        refine eLpNorm_mono_real fun x => ?_
        simp only [Pi.add_apply, Prod.norm_def]
        have := norm_nonneg (η x).1; have := norm_nonneg (η x).2.1; have := norm_nonneg (η x).2.2
        exact max_le (by linarith) (max_le (by linarith) (by linarith))
    _ ≤ _ := by
        refine (eLpNorm_add_le (m1.add m2) m3 Fact.out).trans ?_
        refine (add_le_add (eLpNorm_add_le m1 m2 Fact.out) le_rfl).trans ?_
        simp only [eLpNorm_norm, le_refl]

/-- The weighted spaces of the source come from this one.  Let `τ` be smooth with `τ t = |t|` for
`1 ≤ |t|`.  A map on the strip has finite `δ`-weighted norm, with its two partial derivatives,
exactly when its product with `e^(δτ/p)` is of class `W^{1,p}`. -/
theorem weighted_iff_mem_sobolevSpace {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) {τ : ℝ → ℝ}
    (hτ : ContDiff ℝ ∞ τ) (hτ' : ∀ t, 1 ≤ |t| → τ t = |t|) (δ : ℝ) {f g h : ℝ × ℝ → V}
    (hg : HasWeakPartial strip (1, 0) f g) (hh : HasWeakPartial strip (0, 1) f h) :
    let μ := (volume.restrict strip).withDensity fun x => ENNReal.ofReal (Real.exp (δ * τ x.2))
    (MemLp f p μ ∧ MemLp g p μ ∧ MemLp h p μ) ↔ ∃ ξ ∈ sobolevSpace V strip p,
      (fun x => (ξ x).1) =ᵐ[volume.restrict strip]
        fun x => Real.exp (δ * τ x.2 / p.toReal) • f x := by
  refine Iff.trans ?_ (LP.exists_mem_sobolevSpace_exp_iff hp hτ hτ' δ hg hh).symm
  simp

/-- The same with boundary conditions: a continuous map with edge values in the given subspaces and
finite `δ`-weighted norm, with its two partial derivatives, is one whose product with `e^(δτ/p)` is a
member. -/
theorem weighted_iff_mem_stripBoundarySpace {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) {τ : ℝ → ℝ}
    (hτ : ContDiff ℝ ∞ τ) (hτ' : ∀ t, 1 ≤ |t| → τ t = |t|) (δ : ℝ) {F₀ F₁ : ℝ → Submodule ℝ V}
    {f g h : ℝ × ℝ → V} (hf : ContinuousOn f strip) (hg : HasWeakPartial strip (1, 0) f g)
    (hh : HasWeakPartial strip (0, 1) f h) :
    let μ := (volume.restrict strip).withDensity fun x => ENNReal.ofReal (Real.exp (δ * τ x.2))
    ((∀ t, f (0, t) ∈ F₀ t ∧ f (1, t) ∈ F₁ t) ∧ MemLp f p μ ∧ MemLp g p μ ∧ MemLp h p μ) ↔
      ∃ ξ ∈ stripBoundarySpace F₀ F₁ p, (fun x => (ξ x).1) =ᵐ[volume.restrict strip]
        fun x => Real.exp (δ * τ x.2 / p.toReal) • f x := by
  refine Iff.trans ?_ (LP.exists_mem_stripBoundarySpace_exp_iff hp hτ hτ' δ hf hg hh).symm
  simp

/-- Not every map of class `L^p` is one of class `W^{1,p}`: the bump at an edge, cut off along a
line across the strip, has no weak derivatives in `L^3`. -/
theorem exists_memLp_forall_not_mem :
    haveI : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
    ∃ f : ℝ × ℝ → ℝ, MemLp f 3 (volume.restrict strip) ∧
      ¬ ∃ ξ ∈ sobolevSpace ℝ strip 3, (fun x => (ξ x).1) =ᵐ[volume.restrict strip] f := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  refine ⟨{x : ℝ × ℝ | 0 < x.2}.indicator (bump 0), ?_, ?_⟩
  · exact (((bump 0).continuous.memLp_of_hasCompactSupport (bump 0).hasCompactSupport).indicator
      (measurableSet_lt measurable_const measurable_snd)).restrict _
  rintro ⟨ξ, hξ, he⟩
  have hξ' : ξ ∈ stripBoundarySpace (fun _ => (⊤ : Submodule ℝ ℝ)) (fun _ => ⊤) 3 := by
    rw [stripBoundarySpace_top (by norm_num) (by norm_num)]; exact hξ
  obtain ⟨-, u, hu, hu', -⟩ := hξ'
  have h := hu'.symm.trans he
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ strip := ⟨⟨le_rfl, zero_le_one⟩, trivial⟩
  have key : ∀ (J : Set ℝ) (c : ℝ), IsOpen J → J ⊆ Ioo (-1 / 4) (1 / 4) → (0 : ℝ) ∈ closure J →
      (∀ x ∈ Ioo (0 : ℝ) (1 / 4) ×ˢ J, {x : ℝ × ℝ | 0 < x.2}.indicator (bump 0) x = c) →
      u (0, 0) = c := by
    intro J c hJ hJs hJ0 hc
    have hsub : Ioo (0 : ℝ) (1 / 4) ×ˢ J ⊆ strip := fun x hx =>
      ⟨⟨hx.1.1.le, by linarith [hx.1.2]⟩, trivial⟩
    have hEq : EqOn u (fun _ => c) (Ioo (0 : ℝ) (1 / 4) ×ˢ J) := by
      refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ (isOpen_Ioo.prod hJ) (hu.mono hsub)
        continuousOn_const
      filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) h,
        ae_restrict_mem (measurableSet_Ioo.prod hJ.measurableSet)] with x hx hm
      exact hx.trans (hc x hm)
    have hcl : ((0 : ℝ), (0 : ℝ)) ∈ closure (Ioo (0 : ℝ) (1 / 4) ×ˢ J) := by
      rw [closure_prod_eq, closure_Ioo (by norm_num)]
      exact ⟨⟨le_rfl, by norm_num⟩, hJ0⟩
    exact (Set.EqOn.of_subset_closure hEq
      (hu.mono (inter_subset_left : strip ∩ closure (Ioo (0 : ℝ) (1 / 4) ×ˢ J) ⊆ strip))
      continuousOn_const (fun x hx => ⟨hsub hx, subset_closure hx⟩) inter_subset_right) ⟨h0, hcl⟩
  have h1 : u (0, 0) = 1 := key (Ioo 0 (1 / 4)) 1 isOpen_Ioo
    (Ioo_subset_Ioo_left (by norm_num))
    (by rw [closure_Ioo (by norm_num)]; exact ⟨le_rfl, by norm_num⟩)
    fun x hx => by
      rw [indicator_of_mem (show x ∈ {x : ℝ × ℝ | 0 < x.2} from hx.2.1)]
      exact bump_eq_one ⟨hx.1, by linarith [hx.2.1], hx.2.2⟩
  have h2 : u (0, 0) = 0 := key (Ioo (-1 / 4) 0) 0 isOpen_Ioo
    (Ioo_subset_Ioo_right (by norm_num))
    (by rw [closure_Ioo (by norm_num)]; exact ⟨by norm_num, le_rfl⟩)
    fun x hx => by
      refine indicator_of_notMem ?_ _
      simpa using hx.2.2.le
  exact one_ne_zero (h1.symm.trans h2)

/-- A boundary condition that turns along the edge: the bump times `e^{it}` is a member for the
lines spanned by `e^{it}` at `s = 0`. -/
theorem exists_mem_bump_turning :
    haveI : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
    ∃ ξ ∈ stripBoundarySpace (fun t => Submodule.span ℝ {Complex.exp (t * Complex.I)})
      (fun _ => (⊥ : Submodule ℝ ℂ)) 3,
      (fun x => (ξ x).1) =ᵐ[volume.restrict strip]
        fun x => bump 0 x • Complex.exp (x.2 * Complex.I) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hg : ContDiff ℝ ∞ fun x : ℝ × ℝ => Complex.exp (x.2 * Complex.I) :=
    ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const).cexp
  obtain ⟨hf, hc⟩ := contDiff_bump_smul 0 hg
  obtain ⟨ξ, hξ, he⟩ := exists_mem_stripBoundarySpace_of_contDiff
    (F₀ := fun t => Submodule.span ℝ {Complex.exp (t * Complex.I)})
    (F₁ := fun _ => (⊥ : Submodule ℝ ℂ)) hf hc (fun t =>
      ⟨Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), by
        rw [bump_eq_zero (by norm_num), zero_smul]; exact zero_mem _⟩) 3
  exact ⟨ξ, hξ, he.mono fun x hx => by simp only [hx, jet]⟩

/-- The bump times `e^{it}` is no member for the constant real line at `s = 0`. -/
theorem not_mem_bump_turning :
    haveI : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
    ¬ ∃ ξ ∈ stripBoundarySpace (fun _ => Submodule.span ℝ {(1 : ℂ)})
      (fun _ => (⊥ : Submodule ℝ ℂ)) 3,
      (fun x => (ξ x).1) =ᵐ[volume.restrict strip]
        fun x => bump 0 x • Complex.exp (x.2 * Complex.I) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  rintro ⟨ξ, hξ, he⟩
  have hcont : Continuous fun x : ℝ × ℝ => bump 0 x • Complex.exp (x.2 * Complex.I) :=
    (bump 0).continuous.smul (by fun_prop)
  have h := (boundary_values_of_mem hξ hcont.continuousOn he (1 / 8)).1
  rw [(bump 0).one_of_mem_closedBall, one_smul, Submodule.mem_span_singleton] at h
  · obtain ⟨r, hr⟩ := h
    have := congrArg Complex.im hr
    rw [Complex.exp_ofReal_mul_I_im] at this
    simp at this
    exact (Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi])).ne this
  · simp [Prod.dist_eq, bump]
    norm_num

end FloerAnalysis.SobolevStripSanity

end
