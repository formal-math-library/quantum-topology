/-
Bands at the lines of a space of dimension three that end in its ends.
-/
import Canon.Lemmas.DefectTQFT.Polyhedral.Collared
import Canon.Lemmas.DefectTQFT.Polyhedral.Proofs.Band

/-!
# Bands at lines with ends

A compact line in a space of dimension three, which may end in the ends of the space, has an
embedded band that meets each tube of the line in a half-plane, and that begins at the ends with
given segments.

## Main result

* `CutOpen.exists_bands`
-/

open Set Filter Topology

namespace CutOpen

universe u

variable {X : Type u} [TopologicalSpace X] {E K : Set X}

open Collared

/-- **Bands at lines that end at `E`.** -/
theorem exists_bands [T2Space X] (hE : IsClosed E) (hK : IsCompact K)
    (hin : ∀ x ∈ K, x ∉ E → ∃ f : ℂ × ℝ → X, IsOpenEmbedding f ∧ f (0, 0) = x ∧
      ∀ p, f p ∉ E ∧ (f p ∈ K ↔ p.1 = 0))
    {f : X → ℂ × (Ici 0 : Set ℝ) → X} (hf : ∀ x ∈ K, x ∈ E → IsOpenEmbedding (f x) ∧
      f x (0, ⟨0, self_mem_Ici⟩) = x ∧ ∀ p, (f x p ∈ E ↔ p.2.1 = 0) ∧ (f x p ∈ K ↔ p.1 = 0)) :
    ∃ (b : X → ℝ → X) (ε : ℝ), 0 < ε ∧ IsEmbedding (fun q : K × Icc 0 ε => b q.1 q.2) ∧
      (∀ x ∈ K, b x 0 = x) ∧ (∀ x ∈ K, ∀ r ∈ Icc 0 ε, b x r ∈ E ↔ x ∈ E) ∧
      (∀ x ∈ K, x ∈ E → ∀ r ∈ Icc 0 ε, b x r = f x (r, ⟨0, self_mem_Ici⟩)) ∧
      ∀ x ∈ K, ∀ r₀ ∈ Icc 0 ε,
        (x ∉ E → ∃ h : OpenPartialHomeomorph (ℂ × ℝ) X, ((r₀ : ℂ), (0 : ℝ)) ∈ h.source ∧
          h (r₀, 0) = b x r₀ ∧
          ∀ᶠ p in 𝓝 (r₀, 0), ∀ r ∈ Icc 0 ε, (∃ y ∈ K, b y r = h p) ↔ (r : ℂ) = p.1) ∧
        (x ∈ E → ∀ᶠ p in 𝓝 ((r₀ : ℂ), ⟨0, self_mem_Ici⟩), ∀ r ∈ Icc 0 ε,
          (∃ y ∈ K, b y r = f x p) ↔ (r : ℂ) = p.1) := by
  let L : Set (Collared E) := {q | q.1.1 ∈ K}
  let K' : Set (Collared E) := incl '' K
  have hK' : IsCompact K' := hK.image continuous_incl
  have hKL : K' ⊆ L := image_subset_iff.2 fun _ hx => hx
  have hmem (q : Collared E) : q ∈ K' ↔ q ∈ L ∧ q.1.2 = 0 :=
    ⟨fun ⟨x, hx, h⟩ => h ▸ ⟨hx, rfl⟩, fun h => ⟨q.1.1, h.1, Subtype.ext (Prod.ext rfl h.2.symm)⟩⟩
  have hg (q : Collared E) (hq : q ∈ K') : ∃ g : ℂ × ℝ → Collared E, (IsTube L g ∧ g (0, 0) = q ∧
      ((∀ t, g (0, t) ∈ K') ∨ ∀ t, g (0, t) ∈ K' ↔ 0 ≤ t)) ∧ (q.1.1 ∈ E → (∃ t, g (0, t) ∉ K') ∧
        ∀ p : ℂ × (Ici 0 : Set ℝ), g (p.1, p.2) = incl (f q.1.1 p)) := by
    obtain ⟨x, hx, rfl⟩ := hq
    by_cases hxE : x ∈ E
    · obtain ⟨h1, h2, h3⟩ := hf x hx hxE
      have h4 (t : ℝ) : extend (f x) (fun p => (h3 p).1) (0, t) ∈ K' ↔ 0 ≤ t := by
        refine (hmem _).trans ⟨fun h => min_eq_right_iff.1 h.2, fun h => ⟨?_, min_eq_right h⟩⟩
        exact ((h3 _).2).2 rfl
      refine ⟨extend (f x) fun p => (h3 p).1, ⟨isTube_extend h1 _ fun p => (h3 p).2, ?_, Or.inr h4⟩,
        fun _ => ⟨⟨-1, fun h => by linarith [(h4 _).1 h]⟩, extend_of_nonneg _⟩⟩
      exact (extend_of_nonneg (fun p => (h3 p).1) (0, ⟨0, self_mem_Ici⟩)).trans (congrArg incl h2)
    · obtain ⟨g, h1, h2, h3⟩ := hin x hx hxE
      refine ⟨fun p => incl (g p), ⟨isTube_incl h1 (fun p => (h3 p).1) fun p => (h3 p).2,
        congrArg incl h2, Or.inl fun t => ⟨_, (h3 _).2.2 rfl, rfl⟩⟩, fun h => absurd h hxE⟩
  choose! g hg hgE using hg
  obtain ⟨b, ε, hε, hb, hF⟩ := IsTube.exists_embedded_band hK' hKL hg
  choose! F hF hF0 hFg hFb using hF
  have hpos (q : Collared E) (hq : q ∈ K') (hqE : q.1.1 ∈ E) (t : ℝ) : F q (0, t) ∈ K' → 0 ≤ t := by
    obtain ⟨⟨s, hs⟩, -⟩ := hgE q hq hqE
    rw [hFg q hq ⟨s, hs⟩]
    exact (((hg q hq).2.2.resolve_left fun h => hs (h s)) t).1
  replace hFg (q : Collared E) (hq : q ∈ K') (hqE : q.1.1 ∈ E) (p : ℂ × (Ici 0 : Set ℝ)) :
      F q (p.1, p.2) = incl (f q.1.1 p) := by
    rw [hFg q hq (hgE q hq hqE).1]
    exact (hgE q hq hqE).2 p
  -- small bands stay in the space
  have hoff : IsOpen {q : Collared E | q.1.1 ∉ E} :=
    hE.isOpen_compl.preimage (continuous_fst.comp continuous_subtype_val)
  have hsmall : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ q ∈ K', r ∈ Icc 0 ε →
      (b q r).1.2 = 0 ∧ ((b q r).1.1 ∈ E ↔ q.1.1 ∈ E) := by
    suffices h : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ q ∈ K', q ∈ K' → r ∈ Icc 0 ε →
        (b q r).1.2 = 0 ∧ ((b q r).1.1 ∈ E ↔ q.1.1 ∈ E) from h.mono fun r h q hq => h q hq hq
    refine hK'.eventually_forall_of_forall_eventually fun q hq => ?_
    obtain ⟨τ, hτc, hτ0, hτ⟩ := IsTube.eventually_band_eq hKL (hF q hq) (hF0 q hq) (hFb q hq)
    have hτ := (continuous_snd.tendsto ((0 : ℝ), q)).eventually (eventually_nhdsWithin_iff.1 hτ)
    by_cases hqE : q.1.1 ∈ E
    · filter_upwards [hτ] with z hz hzK hr
      obtain ⟨h1, h2⟩ := hz hzK
      let t : (Ici 0 : Set ℝ) := ⟨τ z.2, hpos q hq hqE _ (h1.symm ▸ hzK)⟩
      have h3 := (hf _ (hKL hq) hqE).2.2
      have h4 : z.2 = incl (f q.1.1 (0, t)) := h1.symm.trans (hFg q hq hqE (0, t))
      rw [h2 _ hr, show F q (z.1, τ z.2) = _ from hFg q hq hqE (z.1, t)]
      refine ⟨rfl, (h3 _).1.trans ?_⟩
      rw [h4]
      exact (h3 (0, t)).1.symm
    · have h3 : ContinuousAt (fun z : ℝ × Collared E => F q (z.1, τ z.2)) (0, q) := by
        refine (hF q hq).isOpenEmbedding.continuous.continuousAt.comp ?_
        refine (Complex.continuous_ofReal.comp continuous_fst).continuousAt.prodMk ?_
        exact ContinuousAt.comp (f := fun z : ℝ × Collared E => z.2) hτc continuous_snd.continuousAt
      have h4 := h3.eventually (hoff.mem_nhds (by
        show (F q (((0 : ℝ) : ℂ), τ q)).1.1 ∉ E
        rwa [hτ0, Complex.ofReal_zero, hF0 q hq]))
      filter_upwards [hτ, h4, (continuous_snd.tendsto ((0 : ℝ), q)).eventually (hoff.mem_nhds hqE)]
        with z hz h4 h5 hzK hr
      rw [(hz hzK).2 _ hr]
      exact ⟨(F q (z.1, τ z.2)).2.2.resolve_right h4, iff_of_false h4 h5⟩
  obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff.1 hsmall
  obtain ⟨η, hη, hηm⟩ := exists_between (lt_min hε hδ)
  have hηε : Icc 0 η ⊆ Icc 0 ε := Icc_subset_Icc_right (hηm.trans_le (min_le_left _ _)).le
  replace hδs (x : X) (hx : x ∈ K) (r : ℝ) (hr : r ∈ Icc 0 η) :
      b (incl x) r = incl (b (incl x) r).1.1 ∧ ((b (incl x) r).1.1 ∈ E ↔ x ∈ E) := by
    obtain ⟨h1, h2⟩ := hδs (by
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hr.1]
      exact hr.2.trans_lt (hηm.trans_le (min_le_right _ _))) _ (mem_image_of_mem _ hx) (hηε hr)
    exact ⟨Subtype.ext (Prod.ext rfl h1), h2⟩
  have hb0 (x : X) (hx : x ∈ K) (r : ℝ) (hr : r ∈ Icc 0 ε) : b (incl x) r = F (incl x) (r, 0) := by
    have h := (hFb _ (mem_image_of_mem incl hx)).self_of_nhds
    rw [hF0 _ (mem_image_of_mem incl hx)] at h
    exact h (mem_image_of_mem incl hx) r hr
  have h0 : (0 : ℝ) ∈ Icc 0 η := ⟨le_rfl, hη.le⟩
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  refine ⟨fun x r => (b (incl x) r).1.1, η, hη, ?_, fun x hx => ?_,
    fun x hx r hr => (hδs x hx r hr).2, fun x hx hxE r hr => ?_,
    fun x hx r₀ hr₀ => ⟨fun hxE => ?_, fun hxE => ?_⟩⟩
  · let j (q : K × Icc 0 η) : K' × Icc 0 ε :=
      (⟨incl q.1, mem_image_of_mem _ q.1.2⟩, ⟨q.2, hηε q.2.2⟩)
    have hj : Continuous j := by
      refine .prodMk (.subtype_mk (continuous_incl.comp (by fun_prop)) _) (by fun_prop)
    refine (Continuous.isClosedEmbedding ?_ fun q q' h => ?_).isEmbedding
    · exact (continuous_fst.comp continuous_subtype_val).comp (hb.continuous.comp hj)
    · have h1 : b (incl q.1) q.2 = b (incl q'.1) q'.2 := by
        rw [(hδs _ q.1.2 _ q.2.2).1, (hδs _ q'.1.2 _ q'.2.2).1]
        exact congrArg incl h
      have h2 := Prod.ext_iff.1 (hb.injective (a₁ := j q) (a₂ := j q') h1)
      exact Prod.ext (Subtype.ext (congrArg (fun z : K' => z.1.1.1) h2.1))
        (Subtype.ext (congrArg (fun z : Icc 0 ε => z.1) h2.2))
  · show (b (incl x) 0).1.1 = x
    rw [hb0 x hx 0 ⟨le_rfl, hε.le⟩, Complex.ofReal_zero, hF0 _ (mem_image_of_mem _ hx)]
    rfl
  · show (b (incl x) r).1.1 = _
    rw [hb0 x hx r (hηε hr)]
    exact congrArg (fun q => q.1.1)
      (hFg _ (mem_image_of_mem _ hx) hxE (r, ⟨0, self_mem_Ici⟩))
  · have hq : incl x ∈ K' := mem_image_of_mem _ hx
    have h1 : (F (incl x) (r₀, 0)).1.1 ∉ E := by
      rw [← hb0 x hx r₀ (hηε hr₀), (hδs x hx r₀ hr₀).2]
      exact hxE
    refine ⟨((hF _ hq).isOpenEmbedding.toOpenPartialHomeomorph _).trans (offEnds hE), ⟨trivial, h1⟩,
      congrArg (fun q => q.1.1) (hb0 x hx r₀ (hηε hr₀)).symm, ?_⟩
    have h2 : ∀ᶠ p : ℂ × ℝ in 𝓝 (r₀, 0), (F (incl x) (0, p.2)).1.1 ∉ E := by
      have h3 : Continuous fun p : ℂ × ℝ => F (incl x) (0, p.2) :=
        (hF _ hq).isOpenEmbedding.continuous.comp (by fun_prop)
      refine h3.continuousAt (hoff.mem_nhds ?_)
      show (F (incl x) (0, 0)).1.1 ∉ E
      rwa [hF0 _ hq]
    have h3 := (hF _ hq).isOpenEmbedding.continuous.continuousAt.eventually (hoff.mem_nhds h1)
    filter_upwards [IsTube.eventually_exists_band_eq_iff hKL (hF _ hq) (hF0 _ hq) hq hb (hFb _ hq)
      (hηε hr₀), h3, h2] with p hp hpE hpE' r hr
    constructor
    · rintro ⟨y, hy, h⟩
      refine ((hp r (hηε hr)).1 ⟨_, mem_image_of_mem _ hy, ?_⟩).2
      rw [(hδs y hy r hr).1, eq_incl hpE]
      exact congrArg incl h
    · intro h
      have h3 : F (incl x) (0, p.2) ∈ K' := (hmem _).2 ⟨((hF _ hq).mem_iff _).2 rfl,
        (F (incl x) (0, p.2)).2.2.resolve_right hpE'⟩
      obtain ⟨_, ⟨y, hy, rfl⟩, h4⟩ := (hp r (hηε hr)).2 ⟨h3, h⟩
      exact ⟨y, hy, congrArg (fun q => q.1.1) h4⟩
  · have hq : incl x ∈ K' := mem_image_of_mem _ hx
    have h1 : Tendsto (fun p : ℂ × (Ici 0 : Set ℝ) => (p.1, (p.2 : ℝ))) (𝓝 (r₀, ⟨0, self_mem_Ici⟩))
        (𝓝 (r₀, 0)) := Continuous.tendsto' (by fun_prop) _ _ rfl
    filter_upwards [h1.eventually (IsTube.eventually_exists_band_eq_iff hKL (hF _ hq) (hF0 _ hq)
      hq hb (hFb _ hq) (hηε hr₀))] with p hp r hr
    have h2 : F (incl x) (p.1, p.2) = incl (f x p) := hFg _ hq hxE p
    constructor
    · rintro ⟨y, hy, h⟩
      refine ((hp r (hηε hr)).1 ⟨_, mem_image_of_mem _ hy, ?_⟩).2
      rw [(hδs y hy r hr).1, h2]
      exact congrArg incl h
    · intro h
      have h3 : F (incl x) (0, p.2) ∈ K' := by
        rw [show F (incl x) (0, p.2) = _ from hFg _ hq hxE (0, p.2)]
        exact mem_image_of_mem _ (((hf x hx hxE).2.2 _).2.2 rfl)
      obtain ⟨_, ⟨y, hy, rfl⟩, h4⟩ := (hp r (hηε hr)).2 ⟨h3, h⟩
      exact ⟨y, hy, congrArg (fun q => q.1.1) (h4.trans h2)⟩

end CutOpen
