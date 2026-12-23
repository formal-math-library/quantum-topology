import Canon.Manifold.IBundle
import Canon.Lemmas.Manifold.IntervalBundle

/-!
# The zero section of a smooth `I`-bundle

The zero section of a smooth bundle with fibre the closed unit interval is normalised to the level
`1/2` of the local trivialisations. Every smooth section through the interiors of the fibres gives
the same notion: a local trivialisation is changed over its base set by fractional linear maps of
the fibres that depend smoothly on the point of the base.
-/

open Bundle Set
open unitInterval (fracHomeomorph fracMap fracMap_den_pos fracMap_mem fracMap_level)
open scoped Manifold ContDiff

noncomputable section

namespace Checks

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] {p : M → F} {s : F → M}

/-- The fractional linear map of the fibre `[0, 1]` with parameter `a`, and the identity unless `a`
is positive. -/
def fibreMap (a : ℝ) : unitInterval ≃ₜ unitInterval :=
  if h : 0 < a then fracHomeomorph a h else Homeomorph.refl _

/-- The fractional linear maps of the fibres depend smoothly on the parameter. -/
theorem contMDiffOn_fibreMap {a : F → ℝ} {U : Set F} (ha : ContMDiffOn J 𝓘(ℝ) ∞ a U)
    (hpos : ∀ y ∈ U, 0 < a y) :
    ContMDiffOn (J.prod (𝓡∂ 1)) (J.prod (𝓡∂ 1)) ∞
      (fun q : F × unitInterval => (q.1, fibreMap (a q.1) q.2)) (U ×ˢ univ) := by
  refine contMDiff_fst.contMDiffOn.prodMk ?_
  have hv : ContMDiff (J.prod (𝓡∂ 1)) 𝓘(ℝ) ∞ (fun q : F × unitInterval => (q.2 : ℝ)) :=
    contMDiff_subtypeVal_Icc.comp contMDiff_snd
  have ha' : ContMDiffOn (J.prod (𝓡∂ 1)) 𝓘(ℝ) ∞ (fun q : F × unitInterval => a q.1)
      (U ×ˢ univ) := ha.comp contMDiff_fst.contMDiffOn fun q hq => hq.1
  have hnum := ha'.mul hv.contMDiffOn
  have hfrac : ContMDiffOn (J.prod (𝓡∂ 1)) 𝓘(ℝ) ∞
      (fun q : F × unitInterval => fracMap (a q.1) q.2) (U ×ˢ univ) :=
    hnum.div₀ (hnum.add (contMDiff_const.sub hv).contMDiffOn)
      fun q hq => (fracMap_den_pos (hpos _ hq.1) q.2.2).ne'
  have hproj : ContMDiffOn 𝓘(ℝ) (𝓡∂ 1) ∞ (projIcc (0 : ℝ) 1 zero_le_one) (Icc 0 1) :=
    contMDiffOn_projIcc
  refine (hproj.comp hfrac fun q hq => fracMap_mem (hpos _ hq.1) q.2.2).congr fun q hq => ?_
  rw [fibreMap, dif_pos (hpos _ hq.1), Function.comp_apply,
    projIcc_of_mem zero_le_one (fracMap_mem (hpos _ hq.1) q.2.2)]
  rfl

/-- The inverse of a fractional linear map of the fibre. -/
theorem fibreMap_symm {a : ℝ} (ha : 0 < a) : (fibreMap a).symm = fibreMap a⁻¹ := by
  rw [fibreMap, fibreMap, dif_pos ha, dif_pos (inv_pos.2 ha)]
  exact Homeomorph.ext fun _ => rfl

/-- A local trivialisation followed by the fractional linear maps of the fibres with a smooth
parameter. -/
def changeFibres (e : Trivialization unitInterval p) {a : F → ℝ}
    (ha : ContMDiffOn J 𝓘(ℝ) ∞ a e.baseSet) (hpos : ∀ y ∈ e.baseSet, 0 < a y) :
    Trivialization unitInterval p where
  toOpenPartialHomeomorph := e.toOpenPartialHomeomorph.trans'
    { toFun := fun q => (q.1, fibreMap (a q.1) q.2)
      invFun := fun q => (q.1, (fibreMap (a q.1)).symm q.2)
      source := e.baseSet ×ˢ univ
      target := e.baseSet ×ˢ univ
      map_source' := fun q hq => ⟨hq.1, mem_univ _⟩
      map_target' := fun q hq => ⟨hq.1, mem_univ _⟩
      left_inv' := fun q _ => by simp
      right_inv' := fun q _ => by simp
      open_source := e.open_baseSet.prod isOpen_univ
      open_target := e.open_baseSet.prod isOpen_univ
      continuousOn_toFun := (contMDiffOn_fibreMap ha hpos).continuousOn
      continuousOn_invFun := by
        refine (contMDiffOn_fibreMap (a := fun y => (a y)⁻¹) (ha.inv₀ fun y hy => (hpos y hy).ne')
          fun y hy => inv_pos.2 (hpos y hy)).continuousOn.congr fun q hq => ?_
        rw [fibreMap_symm (hpos _ hq.1)] }
    e.target_eq
  baseSet := e.baseSet
  open_baseSet := e.open_baseSet
  source_eq := e.source_eq
  target_eq := rfl
  proj_toFun := e.proj_toFun

/-- The zero section may be any smooth section through the interiors of the fibres. -/
theorem isIBundleWithZeroSection_iff_section :
    Manifold.IsIBundleWithZeroSection I J p s ↔
      ContMDiff J I ∞ s ∧ (∀ y, p (s y) = y) ∧
        ∀ b : F, ∃ e : Trivialization unitInterval p, b ∈ e.baseSet ∧
          ContMDiffOn I (J.prod (𝓡∂ 1)) ∞ e e.source ∧
          ContMDiffOn (J.prod (𝓡∂ 1)) I ∞ e.toOpenPartialHomeomorph.symm e.target ∧
          ∀ y ∈ e.baseSet, 0 < ((e (s y)).2 : ℝ) ∧ ((e (s y)).2 : ℝ) < 1 := by
  constructor
  · intro h
    refine ⟨fun b => ?_, fun y => ?_, fun b => ?_⟩
    · obtain ⟨e, hb, -, he', hs⟩ := h b
      exact (e.contMDiffOn_section_of_level he' ⟨1 / 2, one_half_pos.le, one_half_lt_one.le⟩
        fun y hy => ⟨(hs y hy).1, Subtype.ext (hs y hy).2⟩).contMDiffAt (e.open_baseSet.mem_nhds hb)
    · obtain ⟨e, hy, -, -, hs⟩ := h y
      exact (hs y hy).1
    · obtain ⟨e, hb, he, he', hs⟩ := h b
      exact ⟨e, hb, he, he', fun y hy => by rw [(hs y hy).2]; exact ⟨one_half_pos, one_half_lt_one⟩⟩
  · rintro ⟨hs, hps, h⟩ b
    obtain ⟨e, hb, he, he', hI⟩ := h b
    have hsrc : ∀ y ∈ e.baseSet, s y ∈ e.source := fun y hy => by rwa [e.mem_source, hps]
    have hc : ContMDiffOn J 𝓘(ℝ) ∞ (fun y => ((e (s y)).2 : ℝ)) e.baseSet :=
      (contMDiff_subtypeVal_Icc.comp contMDiff_snd).comp_contMDiffOn
        (he.comp hs.contMDiffOn hsrc)
    have ha : ContMDiffOn J 𝓘(ℝ) ∞ (fun y => (1 - ((e (s y)).2 : ℝ)) / ((e (s y)).2 : ℝ))
        e.baseSet := (contMDiffOn_const.sub hc).div₀ hc fun y hy => (hI y hy).1.ne'
    have hpos : ∀ y ∈ e.baseSet, 0 < (1 - ((e (s y)).2 : ℝ)) / ((e (s y)).2 : ℝ) := fun y hy =>
      div_pos (sub_pos.2 (hI y hy).2) (hI y hy).1
    refine ⟨changeFibres e ha hpos, hb, ?_, ?_, fun y hy => ⟨hps y, ?_⟩⟩
    · exact (contMDiffOn_fibreMap ha hpos).comp he fun x hx => e.target_eq ▸ e.map_source hx
    · refine he'.comp ((contMDiffOn_fibreMap (ha.inv₀ fun y hy => (hpos y hy).ne')
        fun y hy => inv_pos.2 (hpos y hy)).congr fun q hq => ?_) fun q hq => ?_
      · rw [← fibreMap_symm (hpos _ hq.1)]
        rfl
      · exact e.mem_target.2 hq.1
    · have h1 : (e (s y)).1 = y := (e.coe_fst (hsrc y hy)).trans (hps y)
      change (fibreMap ((1 - ((e (s (e (s y)).1)).2 : ℝ)) / ((e (s (e (s y)).1)).2 : ℝ))
        (e (s y)).2 : ℝ) = 1 / 2
      rw [h1, fibreMap, dif_pos (hpos y hy)]
      exact fracMap_level (hI y hy).1 (hI y hy).2

end Checks
