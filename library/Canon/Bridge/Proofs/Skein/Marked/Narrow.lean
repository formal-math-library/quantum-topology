/-
Bands narrowed about a line of levels, and families given only near their middle.
-/
import Canon.Bridge.Proofs.Skein.Marked.Normals
import Canon.Bridge.Proofs.Skein.Marked.Thin

/-!
# Narrow bands

A band is untwisted as soon as it is after a narrowing about a line of levels which changes
nothing at the two ends.  Hence it is untwisted as soon as there is a family of maps, defined near
the line and the places where nothing is narrowed, which starts at the band, keeps the ends, is an
embedding along the line and at these places, and finishes flat there.

## Main definitions and results

* `Skein.MarkedBridge.narrow`, `Skein.MarkedBridge.ratio`: the narrowings.
* `Skein.MarkedBridge.isUntwistedBand_of_comp_narrow`.
* `Skein.MarkedBridge.isUntwistedBand_of_core_family`.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

/-- The levels of the rectangle moved towards the line `σ` in the ratio `ρ`. -/
def narrow (σ ρ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1, σ p.1 + ρ p.1 * (p.2 - σ p.1))

/-- A ratio of narrowing which is one where `ψ` vanishes and small where it does not. -/
def ratio (ψ : ℝ → ℝ) (e t : ℝ) : ℝ := e / (e + ψ t)

theorem narrow_of_eq {σ ρ : ℝ → ℝ} {p : ℝ × ℝ} (h : p.2 = σ p.1 ∨ ρ p.1 = 1) :
    narrow σ ρ p = p := by
  rcases h with h | h <;> exact Prod.ext rfl (by simp [narrow, h])

theorem contDiff_narrow {σ ρ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (hρ : ContDiff ℝ ∞ ρ) :
    ContDiff ℝ ∞ (narrow σ ρ) :=
  contDiff_fst.prodMk ((hσ.comp contDiff_fst).add
    ((hρ.comp contDiff_fst).mul (contDiff_snd.sub (hσ.comp contDiff_fst))))

/-- The derivative of a narrowing. -/
theorem hasFDerivAt_narrow {σ ρ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (hρ : ContDiff ℝ ∞ ρ) (p : ℝ × ℝ) :
    ∃ D : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt (narrow σ ρ) D p ∧ ∀ v, D v = (v.1,
      deriv σ p.1 * v.1 + deriv ρ p.1 * (p.2 - σ p.1) * v.1 +
        ρ p.1 * (v.2 - deriv σ p.1 * v.1)) := by
  have hs : HasFDerivAt (fun q : ℝ × ℝ => σ q.1)
      (deriv σ p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (hσ.differentiable (by simp) p.1).hasDerivAt.comp_hasFDerivAt p hasFDerivAt_fst
  have hr : HasFDerivAt (fun q : ℝ × ℝ => ρ q.1)
      (deriv ρ p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (hρ.differentiable (by simp) p.1).hasDerivAt.comp_hasFDerivAt p hasFDerivAt_fst
  refine ⟨_, hasFDerivAt_fst.prodMk (hs.add (hr.mul (hasFDerivAt_snd.sub hs))), fun v => ?_⟩
  refine Prod.ext rfl ?_
  simp
  ring

theorem narrow_mem {σ ρ : ℝ → ℝ} (hσ : MapsTo σ (Icc 0 1) (Icc (-1) 1))
    (hρ : ∀ t ∈ Icc (0 : ℝ) 1, ρ t ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    narrow σ ρ p ∈ bandRect := by
  refine ⟨hp.1, ?_⟩
  have h := (convex_Icc (-1 : ℝ) 1) (hσ hp.1) hp.2 (sub_nonneg.2 (hρ p.1 hp.1).2)
    (hρ p.1 hp.1).1 (sub_add_cancel 1 _)
  convert h using 1
  simp [narrow]
  ring

section Ratio

variable {ψ : ℝ → ℝ} (hψ : ∀ t, 0 ≤ ψ t) {e : ℝ} (he : 0 < e)
include hψ he

theorem ratio_mem (t : ℝ) : ratio ψ e t ∈ Ioc (0 : ℝ) 1 := by
  have h : 0 < e + ψ t := by linarith [hψ t]
  exact ⟨div_pos he h, (div_le_one h).2 (by linarith [hψ t])⟩

theorem contDiff_ratio (hs : ContDiff ℝ ∞ ψ) : ContDiff ℝ ∞ (ratio ψ e) :=
  contDiff_const.div (contDiff_const.add hs) fun t => (add_pos_of_pos_of_nonneg he (hψ t)).ne'

omit hψ in
theorem ratio_of_eq_zero {t : ℝ} (h : ψ t = 0) : ratio ψ e t = 1 := by
  rw [ratio, h, add_zero, div_self he.ne']

/-- Where `ψ` vanishes the ratio is stationary. -/
theorem deriv_ratio_of_eq_zero {t : ℝ} (h : ψ t = 0) : deriv (ratio ψ e) t = 0 :=
  IsLocalMax.deriv_eq_zero (Eventually.of_forall fun y => by
    rw [ratio_of_eq_zero he h]
    exact (ratio_mem hψ he y).2)

/-- The level after narrowing is small. -/
theorem level_narrow_le {σ : ℝ → ℝ} {p : ℝ × ℝ} (hσ : MapsTo σ (Icc 0 1) (Icc (-1) 1))
    (hp : p ∈ bandRect) :
    |(narrow σ (ratio ψ e) p).2 - σ p.1| * ψ p.1 ≤ 2 * e := by
  have h : 0 < e + ψ p.1 := by linarith [hψ p.1]
  have h2 : |p.2 - σ p.1| ≤ 2 := by
    rw [abs_le]
    have := hσ hp.1
    constructor <;> linarith [hp.2.1, hp.2.2, this.1, this.2]
  simp only [narrow, add_sub_cancel_left, abs_mul, abs_of_pos (ratio_mem hψ he p.1).1]
  have h3 : ratio ψ e p.1 * ψ p.1 ≤ e := by
    rw [ratio, div_mul_eq_mul_div, div_le_iff₀ h]
    nlinarith
  calc ratio ψ e p.1 * |p.2 - σ p.1| * ψ p.1 = |p.2 - σ p.1| * (ratio ψ e p.1 * ψ p.1) := by ring
    _ ≤ 2 * e := mul_le_mul h2 h3 (mul_nonneg (ratio_mem hψ he p.1).1.le (hψ p.1)) (by norm_num)

end Ratio

/-- Where a level is not positive it is small in a neighbourhood, uniformly on a compact set. -/
theorem exists_pos_forall_mem_of_le {X : Type*} [TopologicalSpace X] {K V : Set X} {h : X → ℝ}
    (hK : IsCompact K) (hh : Continuous h) (hV : IsOpen V) (h0 : ∀ x ∈ K, h x ≤ 0 → x ∈ V) :
    ∃ ε > 0, ∀ x ∈ K, h x ≤ ε → x ∈ V := by
  rcases (K \ V).eq_empty_or_nonempty with hE | hE
  · exact ⟨1, one_pos, fun x hx _ => by_contra fun hxV => hE.subset ⟨hx, hxV⟩⟩
  · obtain ⟨z, hz, hmin⟩ := (hK.diff hV).exists_isMinOn hE hh.continuousOn
    have hz0 : 0 < h z := lt_of_not_ge fun hle => hz.2 (h0 z hz.1 hle)
    exact ⟨h z / 2, half_pos hz0, fun x hx hle => by_contra fun hxV =>
      absurd (isMinOn_iff.1 hmin x ⟨hx, hxV⟩) (by linarith)⟩

/-- An injective differential along the places of level `≤ 0` of a map of the rectangle is
injective where the level is small. -/
theorem exists_pos_forall_injective_of_le {M E' H' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace M]
    [ChartedSpace H' M] [IsManifold J ∞ M] {f : ℝ × ℝ → M}
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J ∞ f bandRect) {h : ℝ × ℝ → ℝ} (hh : Continuous h)
    (h0 : ∀ p ∈ bandRect, h p ≤ 0 →
      Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) J f bandRect p)) :
    ∃ ε > 0, ∀ p ∈ bandRect, h p ≤ ε →
      Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) J f bandRect p) := by
  have hev : ∀ p ∈ bandRect, h p ≤ 0 → ∀ᶠ q in 𝓝[bandRect] p,
      Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) J f bandRect q) := by
    intro p hp hle
    have key := KRel.eventually_injective_mfderivWithin_slice_prod (P := ℝ)
      (Φ := fun x : ℝ × (ℝ × ℝ) => f x.2) (x₀ := ((0 : ℝ), p)) uniqueDiffOn_rect
      (hf.comp contDiff_snd.contMDiff.contMDiffOn fun x hx => hx.2) ⟨trivial, hp⟩ (h0 p hp hle)
    have ht : Tendsto (fun q : ℝ × ℝ => ((0 : ℝ), q)) (𝓝[bandRect] p)
        (𝓝[univ ×ˢ bandRect] ((0 : ℝ), p)) :=
      (Continuous.continuousWithinAt (by fun_prop)).tendsto_nhdsWithin fun q hq => ⟨trivial, hq⟩
    exact ht.eventually key
  choose! U hU hpU hUsub using fun p hp hle => mem_nhdsWithin.1 (hev p hp hle)
  obtain ⟨ε, hε, hεV⟩ := exists_pos_forall_mem_of_le (isCompact_Icc.prod isCompact_Icc) hh
    (V := ⋃ p ∈ bandRect ∩ {q | h q ≤ 0}, U p) (isOpen_biUnion fun p hp => hU p hp.1 hp.2)
    fun p hp hle => mem_biUnion (show p ∈ bandRect ∩ {q | h q ≤ 0} from ⟨hp, hle⟩)
      (hpU p hp hle)
  refine ⟨ε, hε, fun p hp hle => ?_⟩
  obtain ⟨p₀, hp₀, hpU'⟩ := mem_iUnion₂.1 (hεV p hp hle)
  exact hUsub p₀ hp₀.1 hp₀.2 ⟨hpU', hp⟩

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  {σ ρ : ℝ → ℝ} {g : ℝ × ℝ → F × ℝ}

section Comp

variable (hσ : ContDiff ℝ ∞ σ) (hσm : MapsTo σ (Icc 0 1) (Icc (-1) 1)) (hρ : ContDiff ℝ ∞ ρ)
  (hρm : ∀ t ∈ Icc (0 : ℝ) 1, ρ t ∈ Ioc (0 : ℝ) 1)
include hσ hσm hρ hρm

/-- The differential of a narrowed map. -/
theorem mfderivWithin_comp_narrow {M E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace M] [ChartedSpace H' M]
    {f : ℝ × ℝ → M} {p : ℝ × ℝ} (hp : p ∈ bandRect)
    (hf : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) J f bandRect (narrow σ ρ p)) (v : ℝ × ℝ) :
    (mfderivWithin 𝓘(ℝ, ℝ × ℝ) J (f ∘ narrow σ ρ) bandRect p v : E') =
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) J f bandRect (narrow σ ρ p) (v.1,
        deriv σ p.1 * v.1 + deriv ρ p.1 * (p.2 - σ p.1) * v.1 +
          ρ p.1 * (v.2 - deriv σ p.1 * v.1)) := by
  obtain ⟨D, hD, hDv⟩ := hasFDerivAt_narrow hσ hρ p
  rw [← hDv]
  exact DFunLike.congr_fun ((hf.hasMFDerivWithinAt.comp p hD.hasMFDerivAt.hasMFDerivWithinAt
    fun q hq => narrow_mem hσm (fun t ht => Ioc_subset_Icc_self (hρm t ht)) hq).mfderivWithin
      (uniqueDiffOn_rect p hp).uniqueMDiffWithinAt) v

/-- An injective differential stays injective after narrowing. -/
theorem injective_mfderivWithin_comp_narrow {M E' H' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace M]
    [ChartedSpace H' M] {f : ℝ × ℝ → M} {p : ℝ × ℝ} (hp : p ∈ bandRect)
    (hf : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) J f bandRect (narrow σ ρ p))
    (hi : Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) J f bandRect (narrow σ ρ p))) :
    Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) J (f ∘ narrow σ ρ) bandRect p) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have e := (mfderivWithin_comp_narrow hσ hσm hρ hρm hp hf v).symm.trans hv
  have e' := hi (e.trans (map_zero _).symm)
  have h1 : v.1 = 0 := congrArg Prod.fst e'
  have h2 := congrArg Prod.snd e'
  simp only [h1, mul_zero, sub_zero, zero_add] at h2
  exact Prod.ext h1 ((mul_eq_zero.1 h2).resolve_left (hρm p.1 hp.1).1.ne')

/-- A narrowed map is a band if it is one at the points which are left. -/
theorem isRectBand_comp_narrow
    (hs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ g bandRect)
    (himm : ∀ p ∈ bandRect,
      Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel g bandRect (narrow σ ρ p)))
    (hinj : InjOn g (narrow σ ρ '' bandRect))
    (hb : ∀ p ∈ bandRect,
      g (narrow σ ρ p) ∈ thickeningModel.boundary (F × ℝ) ↔ p.1 = 0 ∨ p.1 = 1) :
    IsRectBand (𝓡∂ 2) (g ∘ narrow σ ρ) where
  smooth := hs.comp (contDiff_narrow hσ hρ).contMDiff.contMDiffOn fun q hq =>
    narrow_mem hσm (fun t ht => Ioc_subset_Icc_self (hρm t ht)) hq
  immersion p hp := injective_mfderivWithin_comp_narrow hσ hσm hρ hρm hp
    (hs.mdifferentiableOn (by simp) _
      (narrow_mem hσm (fun t ht => Ioc_subset_Icc_self (hρm t ht)) hp)) (himm p hp)
  injOn p hp q hq e := by
    have e' := hinj (mem_image_of_mem _ hp) (mem_image_of_mem _ hq) e
    have h1 : p.1 = q.1 := (congrArg Prod.fst e' :)
    have h2 := congrArg Prod.snd e'
    simp only [narrow, ← h1, add_right_inj, mul_eq_mul_left_iff, sub_left_inj,
      (hρm p.1 hp.1).1.ne', or_false] at h2
    exact Prod.ext h1 h2
  boundary_iff := hb

/-- A narrowed band is a band. -/
theorem IsRectBand.comp_narrow (hg : IsRectBand (𝓡∂ 2) g) :
    IsRectBand (𝓡∂ 2) (g ∘ narrow σ ρ) := by
  have hm : ∀ p ∈ bandRect, narrow σ ρ p ∈ bandRect := fun p hp =>
    narrow_mem hσm (fun t ht => Ioc_subset_Icc_self (hρm t ht)) hp
  exact isRectBand_comp_narrow hσ hσm hρ hρm hg.smooth (fun p hp => hg.immersion _ (hm p hp))
    (hg.injOn.mono (image_subset_iff.2 hm)) fun p hp => hg.boundary_iff _ (hm p hp)

/-- **A band is untwisted if it is after a narrowing which changes nothing at the ends.** -/
theorem isUntwistedBand_of_comp_narrow (hg : IsRectBand (𝓡∂ 2) g) (h0 : ρ 0 = 1) (h1 : ρ 1 = 1)
    (hu : IsUntwistedBand (𝓡∂ 2) (g ∘ narrow σ ρ)) : IsUntwistedBand (𝓡∂ 2) g := by
  set R : ℝ → ℝ → ℝ := fun u t => 1 + Real.smoothTransition u * (ρ t - 1)
  have hR : ∀ u, ∀ t ∈ Icc (0 : ℝ) 1, R u t ∈ Ioc (0 : ℝ) 1 := fun u t ht => by
    obtain ⟨ha, hb⟩ := hρm t ht
    constructor
    · nlinarith [Real.smoothTransition.le_one u, Real.smoothTransition.nonneg u]
    · nlinarith [Real.smoothTransition.nonneg u]
  refine isUntwistedBand_of_deformation (G := fun u => g ∘ narrow σ (R u)) ?_
    (fun u _ => hg.comp_narrow hσ hσm
      (contDiff_const.add (contDiff_const.mul (hρ.sub contDiff_const))) (hR u))
    (fun u _ p _ he => congrArg g (narrow_of_eq (.inr ?_)))
    (fun p _ => congrArg g (narrow_of_eq (.inr (by simp [R])))) ?_
  · refine hg.smooth.comp (f := fun q : ℝ × ℝ × ℝ => narrow σ (R q.1) q.2) ?_
      fun q hq => narrow_mem hσm (fun t ht => Ioc_subset_Icc_self (hR _ t ht)) hq.2
    exact (contDiff_snd.fst.prodMk ((hσ.comp contDiff_snd.fst).add
      ((contDiff_const.add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
        ((hρ.comp contDiff_snd.fst).sub contDiff_const))).mul
          (contDiff_snd.snd.sub (hσ.comp contDiff_snd.fst))))).contMDiff.contMDiffOn
  · rcases he with he | he <;> simp [R, he, h0, h1]
  · have e : R 1 = ρ := funext fun t => by simp [R, Real.smoothTransition.one]
    simpa only [e] using hu

end Comp

/-- A flat band is untwisted. -/
theorem isUntwistedBand_of_isFlatBand (hg : IsRectBand (𝓡∂ 2) g) (hf : IsFlatBand (𝓡∂ 2) g) :
    IsUntwistedBand (𝓡∂ 2) g :=
  ⟨fun _ _ => g, ⟨fun i => i.elim0, fun _ => hg.smooth.comp contDiff_snd.contMDiff.contMDiffOn
    fun _ hp => hp.2⟩, fun _ _ => isBandSystem_single_iff.2 hg, fun _ _ _ _ _ => rfl,
    fun _ _ => rfl, hf⟩

variable [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] {ψ : ℝ → ℝ}

/-- **Families given near the middle.**  A band is untwisted if a family of maps, smooth near the
line and near the parameters where `ψ` vanishes, starts at the band, keeps the ends, is embedded
and transversal to the boundary there and finishes flat there. -/
theorem isUntwistedBand_of_core_family (hg : IsRectBand (𝓡∂ 2) g) (hσ : ContDiff ℝ ∞ σ)
    (hσm : MapsTo σ (Icc 0 1) (Icc (-1) 1)) (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ t, 0 ≤ ψ t)
    (hψl : ψ 0 = 0) (hψr : ψ 1 = 0) {G : ℝ → ℝ × ℝ → F × ℝ} {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hcore : ∀ p ∈ bandRect, p.2 = σ p.1 ∨ ψ p.1 = 0 → p ∈ O)
    (hs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) thickeningModel ∞ (fun q : ℝ × ℝ × ℝ => G q.1 q.2)
      (univ ×ˢ (bandRect ∩ O)))
    (hG0 : ∀ p ∈ bandRect ∩ O, G 0 p = g p)
    (hends : ∀ u, ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → G u p = g p)
    (himm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ bandRect, p.2 = σ p.1 ∨ ψ p.1 = 0 →
      Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel (G u) bandRect p))
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, InjOn (G u) {p | p ∈ bandRect ∧ (p.2 = σ p.1 ∨ ψ p.1 = 0)})
    (hint : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ bandRect, p.2 = σ p.1 ∨ ψ p.1 = 0 →
      G u p ∈ thickeningModel.boundary (F × ℝ) → p.1 = 0 ∨ p.1 = 1)
    (htr : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → (bandVel (G u) p).1 0 ≠ 0)
    (hflat : ∀ p ∈ bandRect, p.2 = σ p.1 ∨ ψ p.1 = 0 →
      Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => (G 1 q).1) bandRect p)) :
    IsUntwistedBand (𝓡∂ 2) g := by
  set h : ℝ × ℝ → ℝ := fun p => |p.2 - σ p.1| * ψ p.1
  have hh : Continuous h :=
    (continuous_snd.sub (hσ.continuous.comp continuous_fst)).abs.mul
      (hψ.continuous.comp continuous_fst)
  have hlev : ∀ {p : ℝ × ℝ}, h p ≤ 0 ↔ (p.2 = σ p.1 ∨ ψ p.1 = 0) := fun {p} => by
    rw [(mul_nonneg (abs_nonneg _) (hψ0 _)).ge_iff_eq', mul_eq_zero, abs_eq_zero, sub_eq_zero]
  have hrect : IsCompact bandRect := isCompact_Icc.prod isCompact_Icc
  have hend : ∀ p : ℝ × ℝ, p.1 = 0 ∨ p.1 = 1 → ψ p.1 = 0 := fun p he => by
    rcases he with he | he <;> rw [he] <;> assumption
  -- a first narrowing into the domain
  obtain ⟨e₀, he₀, hdom⟩ := exists_pos_forall_mem_of_le hrect hh hO
    fun p hp hle => hcore p hp (hlev.1 hle)
  set ρ₀ := ratio ψ (e₀ / 2)
  have hρ₀ : ContDiff ℝ ∞ ρ₀ := contDiff_ratio hψ0 (half_pos he₀) hψ
  have hρ₀m : ∀ t ∈ Icc (0 : ℝ) 1, ρ₀ t ∈ Ioc (0 : ℝ) 1 := fun t _ =>
    ratio_mem hψ0 (half_pos he₀) t
  set Λ₀ := narrow σ ρ₀ with hΛ₀
  have hm₀ : MapsTo Λ₀ bandRect (bandRect ∩ O) := fun p hp => by
    have hp' := narrow_mem hσm (fun t ht => Ioc_subset_Icc_self (hρ₀m t ht)) hp
    refine ⟨hp', hdom _ hp' ?_⟩
    exact (level_narrow_le hψ0 (half_pos he₀) hσm hp).trans_eq (by ring)
  have hfix : ∀ {p : ℝ × ℝ}, (p.2 = σ p.1 ∨ ψ p.1 = 0) → Λ₀ p = p := fun hp =>
    narrow_of_eq (hp.imp_right (ratio_of_eq_zero (half_pos he₀)))
  set Φ : ℝ × (ℝ × ℝ) → F × ℝ := fun x => G x.1 (Λ₀ x.2)
  have hΦ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) thickeningModel ∞ Φ (univ ×ˢ bandRect) :=
    hs.comp (f := fun x : ℝ × ℝ × ℝ => (x.1, Λ₀ x.2))
      (contDiff_fst.prodMk ((contDiff_narrow hσ hρ₀).comp contDiff_snd)).contMDiff.contMDiffOn
      fun x hx => ⟨trivial, hm₀ hx.2⟩
  have hGd : ∀ u, ∀ p ∈ bandRect ∩ O,
      MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) thickeningModel (G u) bandRect p := fun u p hp =>
    ((hs.comp (f := fun q : ℝ × ℝ => (u, q))
      (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
      (fun q hq => ⟨trivial, hq⟩) p hp).mdifferentiableWithinAt (by simp)).mono_of_mem_nhdsWithin
        (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hp.2)))
  obtain ⟨ε, hε, hnear, hηinj⟩ := exists_pos_forall_isBand_near (m := 1) (Φ := fun _ => Φ)
    (fun _ => hΦ)
    (fun _ x hx he => by
      show G x.1 (Λ₀ x.2) ∈ _
      rw [hfix (.inr (hend _ he)), hends _ _ hx.2 he]
      exact (hg.boundary_iff _ hx.2).2 he)
    (K := Icc (0 : ℝ) 1 ×ˢ bandRect) (isCompact_Icc.prod hrect) (fun x hx => ⟨trivial, hx.2⟩)
    (h := fun x => h x.2) (hh.comp continuous_snd)
    (fun _ x hx hle => by
      have e := hfix (hlev.1 hle)
      refine injective_mfderivWithin_comp_narrow hσ hσm hρ₀ hρ₀m hx.2
        (hGd _ _ (hm₀ hx.2)) ?_
      rw [← hΛ₀, e]
      exact himm _ hx.1 _ hx.2 (hlev.1 hle))
    (fun i j x hx y hy hlx hly hxy e => by
      refine ⟨Subsingleton.elim _ _, Prod.ext hxy ?_⟩
      simp only [Φ, hfix (hlev.1 hlx), hfix (hlev.1 hly), ← hxy] at e
      exact hinj _ hx.1 ⟨hx.2, hlev.1 hlx⟩ ⟨hy.2, hlev.1 hly⟩ e)
    (fun _ x hx hle hb => hint _ hx.1 _ hx.2 (hlev.1 hle) (by
      simpa only [Φ, hfix (hlev.1 hle)] using hb))
    (fun _ x hx _ he => by
      have hz := hend _ he
      have e := mfderivWithin_comp_narrow hσ hσm hρ₀ hρ₀m hx.2
        (hGd x.1 _ (hm₀ hx.2)) ((1 : ℝ), (0 : ℝ))
      rw [show ρ₀ x.2.1 = 1 from ratio_of_eq_zero (half_pos he₀) hz,
        deriv_ratio_of_eq_zero hψ0 (half_pos he₀) hz, ← hΛ₀, hfix (.inr hz)] at e
      simp only [mul_one, zero_mul, add_zero, one_mul, zero_sub, add_neg_cancel] at e
      rw [show bandVel (fun q => Φ (x.1, q)) x.2 = bandVel (G x.1) x.2 from e]
      exact htr _ hx.1 _ hx.2 he)
  -- flatness near the middle
  obtain ⟨ε', hε', hflat'⟩ := exists_pos_forall_injective_of_le (f := fun q => (Φ (1, q)).1)
    (contMDiff_fst.comp_contMDiffOn (KRel.contMDiffOn_slice_prod hΦ 1)) hh fun p hp hle => by
      refine injective_mfderivWithin_comp_narrow (f := fun q => (G 1 q).1) hσ hσm hρ₀ hρ₀m hp
        (mdifferentiableAt_fst.comp_mdifferentiableWithinAt _ (hGd _ _ (hm₀ hp))) ?_
      rw [← hΛ₀, hfix (hlev.1 hle)]
      exact hflat p hp (hlev.1 hle)
  -- the second narrowing
  set e₁ := min ε ε' / 2
  have he₁ : 0 < e₁ := half_pos (lt_min hε hε')
  set ρ₁ := ratio ψ e₁
  have hρ₁ : ContDiff ℝ ∞ ρ₁ := contDiff_ratio hψ0 he₁ hψ
  have hρ₁m : ∀ t ∈ Icc (0 : ℝ) 1, ρ₁ t ∈ Ioc (0 : ℝ) 1 := fun t _ => ratio_mem hψ0 he₁ t
  have hm₁ : ∀ p ∈ bandRect, narrow σ ρ₁ p ∈ bandRect := fun p hp =>
    narrow_mem hσm (fun t ht => Ioc_subset_Icc_self (hρ₁m t ht)) hp
  have hle₁ : ∀ p ∈ bandRect, h (narrow σ ρ₁ p) ≤ ε ∧ h (narrow σ ρ₁ p) ≤ ε' := fun p hp => by
    have := level_narrow_le hψ0 he₁ hσm hp
    constructor <;> refine this.trans ?_ <;> simp [e₁, mul_div_cancel₀]
  have hband : ∀ u ∈ Icc (0 : ℝ) 1,
      IsRectBand (𝓡∂ 2) ((fun q => Φ (u, q)) ∘ narrow σ ρ₁) := fun u hu =>
    isRectBand_comp_narrow hσ hσm hρ₁ hρ₁m (KRel.contMDiffOn_slice_prod hΦ u)
      (fun p hp => (hnear 0 (u, _) ⟨hu, hm₁ p hp⟩ (hle₁ p hp).1).1)
      (by
        rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ e
        exact (Prod.ext_iff.1 (hηinj 0 0 (u, _) ⟨hu, hm₁ p hp⟩ (u, _) ⟨hu, hm₁ q hq⟩
          (hle₁ p hp).1 (hle₁ q hq).1 rfl e).2).2)
      fun p hp => (hnear 0 (u, _) ⟨hu, hm₁ p hp⟩ (hle₁ p hp).1).2.1
  refine isUntwistedBand_of_comp_narrow hσ hσm hρ₀ hρ₀m hg (ratio_of_eq_zero (half_pos he₀) hψl)
    (ratio_of_eq_zero (half_pos he₀) hψr) ?_
  refine isUntwistedBand_of_comp_narrow hσ hσm hρ₁ hρ₁m (hg.comp_narrow hσ hσm hρ₀ hρ₀m)
    (ratio_of_eq_zero he₁ hψl) (ratio_of_eq_zero he₁ hψr) ?_
  refine isUntwistedBand_of_deformation (G := fun u => (fun q => Φ (u, q)) ∘ narrow σ ρ₁)
    (hΦ.comp (f := fun x : ℝ × ℝ × ℝ => (x.1, narrow σ ρ₁ x.2))
      (contDiff_fst.prodMk ((contDiff_narrow hσ hρ₁).comp contDiff_snd)).contMDiff.contMDiffOn
      fun x hx => ⟨trivial, hm₁ _ hx.2⟩) hband (fun u _ p hp he => ?_) (fun p hp => ?_)
    (isUntwistedBand_of_isFlatBand (hband 1 (right_mem_Icc.2 zero_le_one)) fun p hp => ?_)
  · show G u (Λ₀ (narrow σ ρ₁ p)) = g (Λ₀ (narrow σ ρ₁ p))
    rw [narrow_of_eq (ρ := ρ₁) (.inr (ratio_of_eq_zero he₁ (hend _ he))),
      hfix (.inr (hend _ he))]
    exact hends u p hp he
  · exact hG0 _ (hm₀ (hm₁ p hp))
  · refine injective_mfderivWithin_comp_narrow (f := fun q => (Φ (1, q)).1) hσ hσm hρ₁ hρ₁m hp ?_
      (hflat' _ (hm₁ p hp) (hle₁ p hp).2)
    exact ((contMDiff_fst.comp_contMDiffOn (KRel.contMDiffOn_slice_prod hΦ 1)) _
      (hm₁ p hp)).mdifferentiableWithinAt (by simp)

end Skein.MarkedBridge
