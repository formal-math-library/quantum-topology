/-
Ribbon diagrams over a surface whose ribbons run straight near their free bases.
-/
import Canon.Lemmas.FurtherNotions.SurfaceDeformation.Data
import Canon.Lemmas.RibbonGraph.Stacks
import Canon.Lemmas.RibbonGraph.Surface.RibbonPatch
import Canon.Lemmas.RibbonGraph.Surface.Slicing.Level

/-!
# Straight ends over a surface

A ribbon of a diagram over a surface is vertical near a free base, but its parametrisation there
is arbitrary. Here the ribbons are reparametrised so that near every free base, also beyond it,
the ribbon is the vertical line through a point of the boundary at unit speed. The figure does
not change. Diagrams with straight ends can be stacked: their ribbons fit together smoothly. Over
the square this is `RibbonGraphB.Diagram.exists_isStraight`.

## Main definitions

* `Checks.SkeinCategory.IsSmoothRibbon`: smooth framed curves of `M × ℝ` and smooth families of
  them.
* `Checks.SkeinCategory.IsStraight`: diagrams with straight ends.

## Main statements

* `Checks.SkeinCategory.exists_isStraight`: every diagram has the figure of a diagram with straight
  ends.
-/

open CategoryTheory MonoidalCategory Set Function Bundle TopologicalSpace Filter
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace Checks.SkeinCategory

open RibbonGraphB

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]

/-- The differential of a vertical curve. -/
theorem spaceDeriv_mk_const (p : M) (f : ℝ → ℝ) (s : ℝ) :
    spaceDeriv (fun s => (p, f s)) s 1 = (0, 0, deriv f s) := by
  unfold spaceDeriv
  rw [mfderiv_const, fderiv_apply_one_eq_deriv]
  rfl

variable [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]

/-- The curve, or family of curves, `γ` in `M × ℝ` with framing vectors `ν` is smooth. -/
structure IsSmoothRibbon {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (γ : F → M × ℝ)
    (ν : F → ℝ × ℝ × ℝ) : Prop where
  strand : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ × ℝ) ∞ (fun s => (γ s).1) ∧ ContDiff ℝ ∞ fun s => (γ s).2
  framing : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ × ℝ).tangent ∞ (fun s =>
      (⟨(γ s).1, ((ν s).1, (ν s).2.1)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M)) ∧
      ContDiff ℝ ∞ fun s => (ν s).2.2

namespace IsSmoothRibbon

variable {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F']
  [NormedSpace ℝ F']

/-- A framed curve that is smooth near every parameter is smooth. -/
theorem of_eventually {γ : F → M × ℝ} {ν : F → ℝ × ℝ × ℝ} (h : ∀ s₀, ∃ γ' ν',
    IsSmoothRibbon γ' ν' ∧ ∀ᶠ s in 𝓝 s₀, γ s = (γ' s : M × ℝ) ∧ ν s = ν' s) :
    IsSmoothRibbon γ ν := by
  refine ⟨⟨fun s₀ => ?_, contDiff_iff_contDiffAt.2 fun s₀ => ?_⟩,
    fun s₀ => ?_, contDiff_iff_contDiffAt.2 fun s₀ => ?_⟩ <;>
    obtain ⟨γ', ν', hs, he⟩ := h s₀
  · exact (hs.strand.1 s₀).congr_of_eventuallyEq (he.mono fun s hs => congrArg Prod.fst hs.1)
  · exact hs.strand.2.contDiffAt.congr_of_eventuallyEq
      (he.mono fun s hs => congrArg Prod.snd hs.1)
  · exact (hs.framing.1 s₀).congr_of_eventuallyEq (he.mono fun s hs =>
      congrArg (fun x : (M × ℝ) × ℝ × ℝ × ℝ =>
        (⟨x.1.1, (x.2.1, x.2.2.1)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M))
        (show (γ s, ν s) = (γ' s, ν' s) from Prod.ext hs.1 hs.2))
  · exact hs.framing.2.contDiffAt.congr_of_eventuallyEq
      (he.mono fun s hs => congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) hs.2)

/-- A smooth change of parameter keeps a framed curve smooth. -/
theorem comp {γ : F → M × ℝ} {ν : F → ℝ × ℝ × ℝ} (h : IsSmoothRibbon γ ν) {φ : F' → F}
    (hφ : ContDiff ℝ ∞ φ) :
    IsSmoothRibbon (fun s => γ (φ s)) (fun s => ν (φ s)) :=
  ⟨⟨h.strand.1.comp hφ.contMDiff, h.strand.2.comp hφ⟩,
    h.framing.1.comp hφ.contMDiff, h.framing.2.comp hφ⟩

/-- A vertical curve with constant horizontal framing is smooth. -/
theorem vertical (p : M) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (v : ℝ × ℝ) :
    IsSmoothRibbon (fun s => (p, f s)) (fun _ => (v.1, v.2, 0)) :=
  ⟨⟨contMDiff_const, hf⟩, (contMDiff_const : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞
    fun _ : ℝ => (⟨p, v⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M)), contDiff_const⟩

/-- The velocity of a smooth framed curve after a change of parameter. -/
theorem spaceDeriv_comp {γ : ℝ → M × ℝ} {ν : ℝ → ℝ × ℝ × ℝ} (h : IsSmoothRibbon γ ν)
    {φ : ℝ → ℝ} {φ' s : ℝ} (hφ : HasDerivAt φ φ' s) :
    spaceDeriv (fun y => γ (φ y)) s 1 = φ' • spaceDeriv γ (φ s) 1 := by
  rw [RibbonGraphB.spaceDeriv_comp ((h.strand.1.prodMk h.strand.2.contMDiff).mdifferentiableAt
    (by simp)) hφ.hasFDerivAt, ← spaceDeriv_smul]
  congr 1
  simp

end IsSmoothRibbon

/-! ### One straight end -/

/-- The curve `γ` in `M × ℝ` with framing `ν` is straight at its end `e`, which lies at the height
of the face `top` over the base point of the tangent vector `ξ`: for all parameters near the end,
also beyond it, the curve is the vertical line through the point at unit speed and its framing
vector is `ξ`. -/
def IsStraightEnd (γ : ℝ → M × ℝ) (ν : ℝ → ℝ × ℝ × ℝ) (e top : Bool)
    (ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M) : Prop :=
  ∀ᶠ t in 𝓝 (0 : ℝ), γ (fromEnd e t) = (ξ.proj, level top + outward top * t) ∧
    ν (fromEnd e t) = ((ξ.snd : ℝ × ℝ).1, (ξ.snd : ℝ × ℝ).2, 0)

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] in
/-- A straight end is vertical. -/
theorem IsStraightEnd.isSurfaceVerticalEnd {γ : ℝ → M × ℝ} {ν : ℝ → ℝ × ℝ × ℝ} {e top : Bool}
    {ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M} (h : IsStraightEnd γ ν e top ξ) :
    IsSurfaceVerticalEnd γ ν e top ξ := by
  have h0 := h.self_of_nhds
  rw [fromEnd_zero] at h0
  have ht : Tendsto (toEnd e) (𝓝 (level e)) (𝓝 0) := by
    have := (continuous_toEnd e).continuousAt (x := level e)
    rwa [ContinuousAt, toEnd_level] at this
  refine ⟨by rw [h0.1]; simp, h0.2, ?_⟩
  filter_upwards [(ht.eventually h).filter_mono nhdsWithin_le_nhds] with s hs
  rw [fromEnd_toEnd] at hs
  rw [hs.1, hs.2, h0.2]
  exact ⟨rfl, rfl⟩

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] in
/-- A straight end stays straight when the curve is changed away from it. -/
theorem IsStraightEnd.congr {γ γ' : ℝ → M × ℝ} {ν ν' : ℝ → ℝ × ℝ × ℝ} {e top : Bool}
    {ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M} (h : IsStraightEnd γ ν e top ξ)
    (hγ : ∀ᶠ s in 𝓝 (level e), γ' s = γ s ∧ ν' s = ν s) : IsStraightEnd γ' ν' e top ξ := by
  have ht : Tendsto (fromEnd e) (𝓝 0) (𝓝 (level e)) := by
    have := (continuous_fromEnd e).continuousAt (x := 0)
    rwa [ContinuousAt, fromEnd_zero] at this
  filter_upwards [h, ht.eventually hγ] with t ht1 ht2
  rw [ht2.1, ht2.2]
  exact ht1

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] in
/-- A vertical end stays vertical when the curve is changed away from it. -/
theorem isSurfaceVerticalEnd_congr {γ γ' : ℝ → M × ℝ} {ν ν' : ℝ → ℝ × ℝ × ℝ} {e top : Bool}
    {ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M} (h : IsSurfaceVerticalEnd γ ν e top ξ)
    (hγ : ∀ᶠ s in 𝓝 (level e), γ' s = γ s ∧ ν' s = ν s) :
    IsSurfaceVerticalEnd γ' ν' e top ξ := by
  have h0 := hγ.self_of_nhds
  refine ⟨by rw [h0.1, h.1], by rw [h0.2, h.2.1], ?_⟩
  filter_upwards [h.2.2, hγ.filter_mono nhdsWithin_le_nhds] with s hs hs'
  rw [hs'.1, hs'.2, h0.2]
  exact hs

/-- The framed curve `(γ', ν')` runs through the framed curve `(γ, ν)` in the same direction, with
the change of parameter `φ` of `[0, 1]`. -/
structure IsReparam (γ : ℝ → M × ℝ) (ν : ℝ → ℝ × ℝ × ℝ) (γ' : ℝ → M × ℝ) (ν' : ℝ → ℝ × ℝ × ℝ)
    (φ : ℝ → ℝ) : Prop where
  smooth : IsSmoothRibbon γ' ν'
  bijOn : BijOn φ (Icc 0 1) (Icc 0 1)
  map_level (e : Bool) : φ (level e) = level e
  strand_eq (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : γ' s = γ (φ s)
  framing_eq (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ν' s = ν (φ s)
  spaceDeriv_eq (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ c > (0 : ℝ), spaceDeriv γ' s 1 = c • spaceDeriv γ (φ s) 1

/-- A smooth framed curve runs through itself. -/
theorem IsReparam.refl {γ : ℝ → M × ℝ} {ν : ℝ → ℝ × ℝ × ℝ} (h : IsSmoothRibbon γ ν) :
    IsReparam γ ν γ ν id :=
  ⟨h, ⟨fun _ hs => hs, fun _ _ _ _ h => h, fun s hs => ⟨s, hs, rfl⟩⟩, fun _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => ⟨1, one_pos, by rw [one_smul, id]⟩⟩

/-- Two changes of parameter in succession. -/
theorem IsReparam.trans {γ γ' γ'' : ℝ → M × ℝ} {ν ν' ν'' : ℝ → ℝ × ℝ × ℝ} {φ φ' : ℝ → ℝ}
    (h : IsReparam γ ν γ' ν' φ) (h' : IsReparam γ' ν' γ'' ν'' φ') :
    IsReparam γ ν γ'' ν'' (φ ∘ φ') where
  smooth := h'.smooth
  bijOn := h.bijOn.comp h'.bijOn
  map_level e := by rw [comp_apply, h'.map_level, h.map_level]
  strand_eq s hs := by rw [h'.strand_eq s hs, h.strand_eq _ (h'.bijOn.mapsTo hs), comp_apply]
  framing_eq s hs := by rw [h'.framing_eq s hs, h.framing_eq _ (h'.bijOn.mapsTo hs), comp_apply]
  spaceDeriv_eq s hs := by
    obtain ⟨c', hc', e'⟩ := h'.spaceDeriv_eq s hs
    obtain ⟨c, hc, e⟩ := h.spaceDeriv_eq _ (h'.bijOn.mapsTo hs)
    exact ⟨c' * c, mul_pos hc' hc, by rw [e', e, smul_smul, comp_apply]⟩

/-- **One straight end.** A smooth framed curve whose end `e` is vertical at the height of the
face `top`, where it leaves the slab at a non-zero speed, is reparametrised so as to be straight
at that end; at the distance `w` from the end and further inside nothing changes. -/
theorem exists_straight_end {γ : ℝ → M × ℝ} {ν : ℝ → ℝ × ℝ × ℝ} (hγ : IsSmoothRibbon γ ν)
    {e top : Bool} {ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M} (hv : IsSurfaceVerticalEnd γ ν e top ξ)
    (hpos : 0 < outward top * (outward e * deriv (fun s => (γ s).2) (level e))) {w : ℝ}
    (hw : 0 < w) :
    ∃ γ' ν' φ, IsReparam γ ν γ' ν' φ ∧ IsStraightEnd γ' ν' e top ξ ∧
      ∀ s, toEnd e s ≤ -w → γ' s = γ s ∧ ν' s = ν s ∧ φ s = s := by
  set g : ℝ → ℝ := fun s => (γ s).2 with hg
  have hgd : ∀ s, HasDerivAt g (deriv g s) s := fun s =>
    (hγ.strand.2.differentiable (by simp) s).hasDerivAt
  set f : ℝ → ℝ := fun τ => outward top * (g (fromEnd e τ) - level top) with hf
  have hfsm : ContDiff ℝ ∞ f :=
    contDiff_const.mul ((hγ.strand.2.comp (contDiff_fromEnd e)).sub contDiff_const)
  have hfd : ∀ τ, deriv f τ = outward top * (outward e * deriv g (fromEnd e τ)) := fun τ =>
    ((((hgd (fromEnd e τ)).scomp τ (hasDerivAt_fromEnd e τ)).sub_const (level top)).const_mul
      (outward top)).deriv
  have hf0 : f 0 = 0 := by
    simp only [hf, hg, fromEnd_zero, hv.1, sub_self, mul_zero]
  -- a zone in which the curve is vertical and moves outwards
  have hto : Tendsto (fromEnd e) (𝓝[Icc (-1) 0] 0) (𝓝[Icc 0 1] (level e)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun τ hτ => fromEnd_mem hτ⟩
    have := ((continuous_fromEnd e).continuousAt (x := 0)).tendsto
    rw [fromEnd_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hz := (hto.eventually hv.2.2).and
    (((hfsm.continuous_deriv (by simp)).continuousAt.eventually
      (lt_mem_nhds (show 0 < deriv f 0 by rw [hfd, fromEnd_zero]; exact hpos))).filter_mono
      nhdsWithin_le_nhds)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hz
  set η : ℝ := min (ε / 2) (min (1 / 2) w) with hη
  have hη0 : 0 < η := lt_min (by linarith) (lt_min (by norm_num) hw)
  have hη1 : η ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hηw : η ≤ w := (min_le_right _ _).trans (min_le_right _ _)
  have hzone : ∀ τ ∈ Icc (-η) 0, ((γ (fromEnd e τ)).1 = ξ.proj ∧ ν (fromEnd e τ) = ν (level e)) ∧
      0 < deriv f τ := fun τ hτ => hball ⟨by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [hτ.1, hτ.2, min_le_left (ε / 2) (min (1 / 2) w)],
    by linarith [hτ.1], hτ.2⟩
  obtain ⟨h, a, ψ, hh, ha, hhf, hev, hhpos, hψ, hψa, hψ0, hhψ⟩ :=
    exists_straight_profile hfsm hf0 hη0 fun τ hτ => (hzone τ hτ).2
  have ha1 : -1 ≤ a := by linarith [ha.1]
  -- the vertical curve, and where it is the given one
  set V : ℝ → M × ℝ := fun s => (ξ.proj, level top + outward top * h (toEnd e s)) with hV
  set v : ℝ × ℝ × ℝ := ((ξ.snd : ℝ × ℝ).1, (ξ.snd : ℝ × ℝ).2, 0) with hvdef
  have hVs : IsSmoothRibbon V fun _ => v :=
    IsSmoothRibbon.vertical ξ.proj (contDiff_const.add (contDiff_const.mul
      (hh.comp (contDiff_toEnd e)))) ξ.snd
  have hout := outward_mul_self top
  have hγV : ∀ τ ∈ Icc (-η) 0, γ (fromEnd e τ) = (ξ.proj, level top + outward top * f τ) ∧
      ν (fromEnd e τ) = v := fun τ hτ => by
    refine ⟨Prod.ext (hzone τ hτ).1.1 ?_, (hzone τ hτ).1.2.trans hv.2.1⟩
    simp only [hf, hg]
    linear_combination (level top - (γ (fromEnd e τ)).2) * hout
  classical
  set γ' : ℝ → M × ℝ := fun s => if toEnd e s ≤ a then γ s else V s with hγ'
  set ν' : ℝ → ℝ × ℝ × ℝ := fun s => if toEnd e s ≤ a then ν s else v with hν'
  set Ψ : ℝ → ℝ := fun τ => if τ ≤ a then τ else ψ τ with hΨ
  have hlow : ∀ s, toEnd e s ≤ a → γ' s = γ s ∧ ν' s = ν s := fun s hs =>
    ⟨if_pos hs, if_pos hs⟩
  have hhigh : ∀ s, -η < toEnd e s → γ' s = V s ∧ ν' s = v := fun s hs => by
    by_cases hsa : toEnd e s ≤ a
    · have h1 := hγV (toEnd e s) ⟨hs.le, hsa.trans ha.2.le⟩
      rw [fromEnd_toEnd] at h1
      refine ⟨(hlow s hsa).1.trans (h1.1.trans ?_), (hlow s hsa).2.trans h1.2⟩
      simp only [hV, hhf _ hsa]
    · exact ⟨if_neg hsa, if_neg hsa⟩
  have hlow' : ∀ s, toEnd e s < a → ∀ᶠ y in 𝓝 s, γ' y = γ y ∧ ν' y = ν y := fun s hs => by
    filter_upwards [(continuous_toEnd e).continuousAt.eventually (gt_mem_nhds hs)] with y hy
      using hlow y hy.le
  have hhigh' : ∀ s, -η < toEnd e s → ∀ᶠ y in 𝓝 s, γ' y = V y ∧ ν' y = v := fun s hs => by
    filter_upwards [(continuous_toEnd e).continuousAt.eventually (lt_mem_nhds hs)] with y hy
      using hhigh y hy
  have hΨbij : BijOn Ψ (Icc (-1) 0) (Icc (-1) 0) := by
    have h1 : BijOn Ψ (Icc (-1) a) (Icc (-1) a) :=
      (bijOn_id _).congr fun τ hτ => (if_pos hτ.2).symm
    have h2 : BijOn Ψ (Ioc a 0) (Ioc a 0) := by
      have h3 := hψ.sdiff_singleton (left_mem_Icc.2 ha.2.le)
      rw [hψa, Icc_sdiff_left] at h3
      exact h3.congr fun τ hτ => (if_neg (not_le.2 hτ.1)).symm
    rw [← Icc_union_Ioc_eq_Icc ha1 ha.2.le]
    refine h1.union h2 ((injOn_union ?_).2 ⟨h1.injOn, h2.injOn, fun x hx y hy hxy => ?_⟩)
    · exact disjoint_left.2 fun x hx hx' => not_le.2 hx'.1 hx.2
    · exact absurd (hxy ▸ (h1.mapsTo hx).2) (not_le.2 (h2.mapsTo hy).1)
  have hΨhigh : ∀ τ, a ≤ τ → Ψ τ = ψ τ := fun τ hτ => by
    rcases hτ.eq_or_lt with rfl | h1
    · rw [hψa]
      exact if_pos le_rfl
    · exact if_neg (not_le.2 h1)
  have hγhigh : ∀ s ∈ Icc (0 : ℝ) 1, a ≤ toEnd e s → ψ (toEnd e s) ∈ Icc a 0 ∧
      γ (fromEnd e (ψ (toEnd e s))) = V s ∧ ν (fromEnd e (ψ (toEnd e s))) = v := fun s hs hsa => by
    have hτ : toEnd e s ∈ Icc a 0 := ⟨hsa, (toEnd_mem hs).2⟩
    have h1 := hψ.mapsTo hτ
    have h2 := hγV _ ⟨ha.1.le.trans h1.1, h1.2⟩
    exact ⟨h1, h2.1.trans (by simp only [hV, hhψ _ hτ]), h2.2⟩
  refine ⟨γ', ν', fun s => fromEnd e (Ψ (toEnd e s)), ⟨?_, ?_, fun e' => ?_, fun s hs => ?_,
    fun s hs => ?_, fun s hs => ?_⟩, ?_, fun s hs => ?_⟩
  · refine .of_eventually fun s₀ => ?_
    rcases lt_or_ge (toEnd e s₀) a with h1 | h1
    · exact ⟨γ, ν, hγ, hlow' _ h1⟩
    · exact ⟨V, fun _ => v, hVs, hhigh' _ (ha.1.trans_le h1)⟩
  · have h1 : InvOn (fromEnd e) (toEnd e) (Icc 0 1) (Icc (-1) 0) :=
      ⟨fun s _ => fromEnd_toEnd e s, fun τ _ => toEnd_fromEnd e τ⟩
    have h2 : MapsTo (toEnd e) (Icc 0 1) (Icc (-1) 0) := fun s hs => toEnd_mem hs
    have h3 : MapsTo (fromEnd e) (Icc (-1) 0) (Icc 0 1) := fun τ hτ => fromEnd_mem hτ
    exact (h1.symm.bijOn h3 h2).comp (hΨbij.comp (h1.bijOn h2 h3))
  · by_cases he : e' = e
    · rw [he, toEnd_level, hΨhigh 0 ha.2.le, hψ0, fromEnd_zero]
    · obtain rfl : e' = !e := Bool.eq_not_iff.2 he
      rw [toEnd_level_not, show Ψ (-1) = -1 from if_pos ha1, fromEnd_neg_one]
  · rcases le_total (toEnd e s) a with h1 | h1
    · rw [(hlow s h1).1, show Ψ (toEnd e s) = toEnd e s from if_pos h1, fromEnd_toEnd]
    · rw [(hhigh s (ha.1.trans_le h1)).1, hΨhigh _ h1, (hγhigh s hs h1).2.1]
  · rcases le_total (toEnd e s) a with h1 | h1
    · rw [(hlow s h1).2, show Ψ (toEnd e s) = toEnd e s from if_pos h1, fromEnd_toEnd]
    · rw [(hhigh s (ha.1.trans_le h1)).2, hΨhigh _ h1, (hγhigh s hs h1).2.2]
  · rcases lt_or_ge (toEnd e s) a with h1 | h1
    · refine ⟨1, one_pos, ?_⟩
      rw [show Ψ (toEnd e s) = toEnd e s from if_pos h1.le, fromEnd_toEnd, one_smul]
      exact spaceDeriv_congr ((hlow' s h1).mono fun y hy => hy.1) 1
    · have h2 := (hγhigh s hs h1).1
      have hτ' : ψ (toEnd e s) ∈ Icc (-η) 0 := ⟨ha.1.le.trans h2.1, h2.2⟩
      have hfpos := (hzone _ hτ').2
      refine ⟨deriv h (toEnd e s) / deriv f (ψ (toEnd e s)),
        div_pos (hhpos _ ⟨h1, (toEnd_mem hs).2⟩) hfpos, ?_⟩
      rw [hΨhigh _ h1]
      set s' := fromEnd e (ψ (toEnd e s)) with hs'
      have hs'I : s' ∈ Icc (0 : ℝ) 1 := fromEnd_mem ⟨by linarith [hτ'.1], hτ'.2⟩
      obtain ⟨h3, h4⟩ := spaceDeriv_horizontal_eq_zero hs'I
        (hγ.strand.1.mdifferentiableAt (by simp)) (by
          have h5 : -η < toEnd e s' := by rw [hs', toEnd_fromEnd]; linarith [ha.1, h2.1]
          filter_upwards [((continuous_toEnd e).continuousAt.eventually
            (lt_mem_nhds h5)).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hyI
          have h6 := (hzone (toEnd e y) ⟨hy.le, (toEnd_mem hyI).2⟩).1.1
          rw [fromEnd_toEnd] at h6
          exact h6.trans (hzone _ hτ').1.1.symm)
      have h5 : spaceDeriv γ' s 1 = (0, 0, outward top * (outward e * deriv h (toEnd e s))) := by
        rw [spaceDeriv_congr ((hhigh' s (ha.1.trans_le h1)).mono fun y hy => hy.1) 1,
          spaceDeriv_mk_const]
        have h6 := ((hh.differentiable (by simp) (toEnd e s)).hasDerivAt.scomp s
          (hasDerivAt_toEnd e s)).const_mul (outward top)
        exact Prod.ext rfl (Prod.ext rfl (h6.const_add (level top)).deriv)
      have h6 : (spaceDeriv γ s' 1).2.2 = deriv g s' := fderiv_apply_one_eq_deriv
      rw [h5]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp [h3]
      · simp [h4]
      · simp only [Prod.smul_snd, smul_eq_mul, h6]
        rw [div_mul_eq_mul_div, eq_div_iff hfpos.ne', hfd]
        have h7 := outward_mul_self e
        linear_combination (outward e * outward e * deriv h (toEnd e s) * deriv g s') * hout +
          (deriv h (toEnd e s) * deriv g s') * h7
  · have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), -η < t := lt_mem_nhds (by linarith)
    filter_upwards [hev, h1] with t ht ht'
    rw [← toEnd_fromEnd e t] at ht'
    rw [(hhigh _ ht').1, (hhigh _ ht').2]
    exact ⟨by simp only [hV, toEnd_fromEnd, ht], rfl⟩
  · have h1 : toEnd e s ≤ a := by linarith [ha.1]
    exact ⟨(hlow s h1).1, (hlow s h1).2, (congrArg (fromEnd e)
      (show Ψ (toEnd e s) = toEnd e s from if_pos h1)).trans (fromEnd_toEnd e s)⟩

/-! ### Diagrams with straight ends -/

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [IsOrientedAtlas M] {U : Opens M} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- The base `e` of the ribbon `r`, run through as `(γ, ν)`, lies, straight, over the point `a` of
the boundary at the height of the face `top`, which has its colour and direction. -/
def EndsAt (S : SurfaceDiagram U A B) (r : Fin S.graph.ribbons) (γ : ℝ → M × ℝ)
    (ν : ℝ → ℝ × ℝ × ℝ) (e top : Bool) (a : TangentBundle 𝓘(ℝ, ℝ × ℝ) M × C × Bool) : Prop :=
  a ∈ (if top then B else A).pts ∧ S.colouring.ribbon r = a.2.1 ∧
    a.2.2 = S.graph.upward (r, e) top ∧ IsStraightEnd γ ν e top a.1

/-- A diagram over a surface has straight ends: near each free base, every ribbon is the vertical
line through a point of the boundary, run through at unit speed, with constant framing. -/
def IsStraight (S : SurfaceDiagram U A B) : Prop :=
  ∀ r e, S.graph.IsFree (r, e) → ∃ top a, EndsAt S r (S.strand r) (S.framing r) e top a

/-- A free base of a ribbon, near which the ribbon is run through as in the diagram, is made
straight. -/
theorem exists_endsAt (S : SurfaceDiagram U A B) {r : Fin S.graph.ribbons} {e : Bool}
    (he : S.graph.IsFree (r, e)) {γ : ℝ → M × ℝ} {ν : ℝ → ℝ × ℝ × ℝ} {φ : ℝ → ℝ}
    (h : IsReparam (S.strand r) (S.framing r) γ ν φ)
    (hγ : ∀ᶠ s in 𝓝 (level e), γ s = S.strand r s ∧ ν s = S.framing r s) {w : ℝ} (hw : 0 < w) :
    ∃ γ' ν' φ', IsReparam (S.strand r) (S.framing r) γ' ν' φ' ∧
      (∀ s, toEnd e s ≤ -w → γ' s = γ s ∧ ν' s = ν s ∧ φ' s = φ s) ∧
        ∃ top a, EndsAt S r γ' ν' e top a := by
  obtain ⟨top, a, ha, h1, h2, h3⟩ := S.free_end (r, e) he
  obtain ⟨hne, hiff⟩ := S.speed_ne_of_verticalEnd r h3
  have hd : deriv (fun s => (γ s).2) (level e) = S.speed r (level e) :=
    Filter.EventuallyEq.deriv_eq (hγ.mono fun s hs => congrArg Prod.snd hs.1)
  obtain ⟨γ', ν', φ', h4, h5, h6⟩ := exists_straight_end h.smooth
    (isSurfaceVerticalEnd_congr h3 hγ) (by
      rw [hd]
      rcases hne.lt_or_gt with hs | hs
      · have he : ¬e = top := fun he => absurd (hiff.2 he) hs.le.not_gt
        cases e <;> cases top <;> simp [outward] at he ⊢ <;> linarith
      · obtain rfl : e = top := hiff.1 hs
        cases e <;> simp [outward] <;> linarith) hw
  exact ⟨γ', ν', φ ∘ φ', h.trans h4, fun s hs => ⟨(h6 s hs).1, (h6 s hs).2.1,
    congrArg φ (h6 s hs).2.2⟩, top, a, ha, h1, h2, h5⟩

/-- A ribbon is made straight at its free bases; at the distance `w` from them and further inside
nothing changes. -/
theorem exists_straightened (S : SurfaceDiagram U A B) (r : Fin S.graph.ribbons) {w : ℝ}
    (hw : 0 < w) (hw1 : w < 1) : ∃ γ ν φ, IsReparam (S.strand r) (S.framing r) γ ν φ ∧
      (∀ s, (∀ e, S.graph.IsFree (r, e) → toEnd e s ≤ -w) →
        γ s = S.strand r s ∧ ν s = S.framing r s ∧ φ s = s) ∧
      ∀ e, S.graph.IsFree (r, e) → ∃ top a, EndsAt S r γ ν e top a := by
  have hfar : ∀ e, ∀ᶠ s in 𝓝 (level (!e)), toEnd e s ≤ -w := fun e => by
    have h : toEnd e (level (!e)) < -w := by
      rw [toEnd_level_not]
      linarith
    filter_upwards [(continuous_toEnd e).continuousAt.eventually (gt_mem_nhds h)] with s hs
      using le_of_lt hs
  have h0 := IsReparam.refl ⟨S.strand_contMDiff r, S.framing_contMDiff r⟩
  have key : ∃ γ ν φ, IsReparam (S.strand r) (S.framing r) γ ν φ ∧
      (∀ s, (S.graph.IsFree (r, false) → toEnd false s ≤ -w) →
        γ s = S.strand r s ∧ ν s = S.framing r s ∧ φ s = s) ∧
      (S.graph.IsFree (r, false) → ∃ top a, EndsAt S r γ ν false top a) := by
    by_cases he : S.graph.IsFree (r, false)
    · obtain ⟨γ, ν, φ, h1, h2, h3⟩ := exists_endsAt S he h0 (Eventually.of_forall fun s =>
        ⟨rfl, rfl⟩) hw
      exact ⟨γ, ν, φ, h1, fun s hs => h2 s (hs he), fun _ => h3⟩
    · exact ⟨_, _, _, h0, fun s _ => ⟨rfl, rfl, rfl⟩, fun h => absurd h he⟩
  obtain ⟨γ, ν, φ, h1, h2, h3⟩ := key
  by_cases he : S.graph.IsFree (r, true)
  · obtain ⟨γ', ν', φ', h4, h5, h6⟩ := exists_endsAt S he h1 ((hfar false).mono fun s hs =>
      ⟨(h2 s fun _ => hs).1, (h2 s fun _ => hs).2.1⟩) hw
    refine ⟨γ', ν', φ', h4, fun s hs => ?_, fun e hfree => ?_⟩
    · obtain ⟨h7, h8, h9⟩ := h5 s (hs true he)
      obtain ⟨h7', h8', h9'⟩ := h2 s (hs false)
      exact ⟨h7.trans h7', h8.trans h8', h9.trans h9'⟩
    · cases e
      · obtain ⟨top, a, ha, hc, hdir, hst⟩ := h3 hfree
        exact ⟨top, a, ha, hc, hdir, hst.congr ((hfar true).mono fun s hs =>
          ⟨(h5 s hs).1, (h5 s hs).2.1⟩)⟩
      · exact h6
  · refine ⟨γ, ν, φ, h1, fun s hs => h2 s (hs false), fun e hfree => ?_⟩
    cases e
    · exact h3 hfree
    · exact absurd hfree he

open FurtherNotions in
/-- The ribbons of a diagram are run through anew, in the same direction, where annuli do not
change and free bases are straight afterwards. This gives a diagram with the same figure. -/
theorem exists_data_of_isReparam (S : SurfaceDiagram U A B) {γ : Fin S.graph.ribbons → ℝ → M × ℝ}
    {ν : Fin S.graph.ribbons → ℝ → ℝ × ℝ × ℝ} {φ : Fin S.graph.ribbons → ℝ → ℝ}
    (hre : ∀ r, IsReparam (S.strand r) (S.framing r) (γ r) (ν r) (φ r))
    (hann : ∀ r, S.graph.annular r = true → γ r = S.strand r ∧ ν r = S.framing r)
    (hend : ∀ r e, S.graph.IsFree (r, e) → ∃ top a, EndsAt S r (γ r) (ν r) e top a) :
    ∃ S' : SurfaceDiagram U A B, S'.data = ⟨S.graph, S.colouring, γ, ν, S.plaque⟩ ∧
      S'.figure = S.figure := by
  have hinv : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ∀ e, φ r s = level e → s = level e := fun r s hs e h =>
    (hre r).bijOn.injOn hs (level_mem_Icc e) (h.trans ((hre r).map_level e).symm)
  refine ⟨{
    graph := S.graph
    colouring := S.colouring
    strand := γ
    framing := ν
    plaque := S.plaque
    boundary_covered := fun top a ha => by
      obtain ⟨b, hb, h⟩ := S.boundary_covered top a ha
      exact ⟨b, hb, by rw [(hre b.1).strand_eq _ (level_mem_Icc _), (hre b.1).map_level, h]⟩
    plaque_upward := S.plaque_upward
    strand_contMDiff := fun r => (hre r).smooth.strand
    framing_contMDiff := fun r => (hre r).smooth.framing
    plaque_contMDiff := S.plaque_contMDiff
    framing_independent := fun r s hs => by
      obtain ⟨c, hc, h⟩ := (hre r).spaceDeriv_eq s hs
      rw [h, (hre r).framing_eq s hs]
      exact Diagram.Reparam.linearIndependent_smul_left
        (S.framing_independent r _ ((hre r).bijOn.mapsTo hs)) hc.ne'
    plaque_immersion := S.plaque_immersion
    annular_periodic := fun r hr => by
      rw [(hann r hr).1, (hann r hr).2]
      exact S.annular_periodic r hr
    strand_injective := fun r r' s s' hs hs' h => by
      rw [(hre r).strand_eq s hs, (hre r').strand_eq s' hs'] at h
      obtain ⟨rfl, h2⟩ := S.strand_injective r r' _ _ ((hre r).bijOn.mapsTo hs)
        ((hre r').bijOn.mapsTo hs') h
      refine ⟨rfl, h2.imp (fun h2 => (hre r).bijOn.injOn hs hs' h2) fun h2 => ⟨h2.1, ?_⟩⟩
      obtain ⟨e, h3, h4⟩ := exists_level_of_abs_sub_eq_one ((hre r).bijOn.mapsTo hs)
        ((hre r).bijOn.mapsTo hs') h2.2
      rw [hinv r s hs e h3, hinv r s' hs' _ h4]
      cases e <;> simp [level]
    plaque_injective := S.plaque_injective
    strand_plaque := fun r c s q hs hq h => by
      rw [(hre r).strand_eq s hs] at h
      obtain ⟨e, top, h1, h2, h3⟩ := S.strand_plaque r c _ q ((hre r).bijOn.mapsTo hs) hq h
      exact ⟨e, top, h1, hinv r s hs e h2, h3⟩
    legs_attached := fun c top => by
      obtain ⟨xs, hs, hx, hall⟩ := S.legs_attached c top
      refine ⟨xs, hs, hx, hall.imp ?_⟩
      rintro b x ⟨h1, ⟨a, b', hb, h2⟩, h3⟩
      obtain ⟨c', hc', h⟩ := (hre b.1).spaceDeriv_eq _ (level_mem_Icc b.2)
      have h4 := (hre b.1).map_level b.2
      rw [h4] at h
      refine ⟨by rw [(hre b.1).strand_eq _ (level_mem_Icc _), h4, h1],
        ⟨c' * a, c' * b', mul_pos hc' hb, ?_⟩,
        by rw [(hre b.1).framing_eq _ (level_mem_Icc _), h4]; exact h3⟩
      rw [h, smul_comm, h2, smul_add, smul_smul, smul_smul, mul_assoc]
    strand_mem := fun r s hs h => by
      rw [(hre r).strand_eq s hs]
      exact S.strand_mem r _ ((hre r).bijOn.mapsTo hs) fun e he heq => h e he (hinv r s hs e heq)
    plaque_mem := S.plaque_mem
    free_end := fun b hb => by
      obtain ⟨top, a, ha, h1, h2, h3⟩ := hend b.1 b.2 hb
      exact ⟨top, a, ha, h1, h2, h3.isSurfaceVerticalEnd⟩ }, rfl, Prod.ext ?_ rfl⟩
  ext z
  constructor
  · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
    obtain ⟨c', hc', h⟩ := (hre r).spaceDeriv_eq s hs
    refine ⟨r, φ r s, (hre r).bijOn.mapsTo hs, a * c', mul_pos ha hc', b, hb, c * c', ?_⟩
    dsimp only
    rw [h, (hre r).strand_eq s hs, (hre r).framing_eq s hs, smul_smul, smul_smul,
      mul_right_comm a]
  · rintro ⟨r, u, hu, a, ha, b, hb, c, rfl⟩
    obtain ⟨s, hs, rfl⟩ := (hre r).bijOn.surjOn hu
    obtain ⟨c', hc', h⟩ := (hre r).spaceDeriv_eq s hs
    refine ⟨r, s, hs, a / c', div_pos ha hc', b, hb, c / c', ?_⟩
    dsimp only
    rw [h, (hre r).strand_eq s hs, (hre r).framing_eq s hs, smul_smul, smul_smul,
      div_mul_cancel₀ _ hc'.ne', mul_right_comm (a / c'), div_mul_cancel₀ _ hc'.ne']

/-- **Straight ends.** Every diagram over a surface has the figure of a diagram with straight
ends. -/
theorem exists_isStraight (S : SurfaceDiagram U A B) :
    ∃ S' : SurfaceDiagram U A B, S'.figure = S.figure ∧ IsStraight S' := by
  choose γ ν φ hre hfar hend using fun r => exists_straightened S r one_half_pos
    (one_half_lt_one (α := ℝ))
  obtain ⟨⟨Γ, x, γ', ν', κ, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, hd, hf⟩ :=
    exists_data_of_isReparam S hre (fun r hr => by
      have h := fun s => hfar r s fun e he => absurd hr (by rw [he.1]; simp)
      exact ⟨funext fun s => (h s).1, funext fun s => (h s).2.1⟩) hend
  cases hd
  exact ⟨_, hf, hend⟩

end Checks.SkeinCategory

end
