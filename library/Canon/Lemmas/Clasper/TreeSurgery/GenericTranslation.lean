/-
The components of a curve system as curves on the line, and translations in general position.
-/
import Canon.Lemmas.Clasper.CurveSystem
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Components of curve systems and general position

A parameter of a curve system that is not an end point of an arc lies on a component, which is
parametrised by an open set of the line.  By Sard's lemma almost every small vector is a regular
value of countably many smooth maps of `ℝ × ℂ` to itself; for differences of curves and moving
curves this makes their meetings transverse.

## Main results

* `Clasper.component`, `componentDomain`, `coord`, `componentOf`: the components.
* `Clasper.velocity_component`: velocities along a component.
* `Clasper.frequently_regularValue`: small regular values.
-/

open Set Function Filter MeasureTheory
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

variable {a c : ℕ}

/-- A component as a map of the line; an arc is continued constantly beyond its ends. -/
def component : Fin a ⊕ Fin c → ℝ → CurveParam a c
  | .inl i, t => .inl (i, projIcc 0 1 zero_le_one t)
  | .inr j, t => .inr (j, t)

/-- The parameters of a component that are not end points. -/
def componentDomain : Fin a ⊕ Fin c → Set ℝ
  | .inl _ => Ioo 0 1
  | .inr _ => univ

/-- The position of a parameter on its component. -/
def coord : CurveParam a c → ℝ
  | .inl p => p.2
  | .inr p => p.2

/-- The component of a parameter. -/
def componentOf : CurveParam a c → Fin a ⊕ Fin c
  | .inl p => .inl p.1
  | .inr p => .inr p.1

/-- One parameter for each point: the circles are cut to one period. -/
def fundamentalParams (a c : ℕ) : Set (CurveParam a c) :=
  (Sum.inl '' univ) ∪ (Sum.inr '' (univ ×ˢ Icc 0 (2 * Real.pi)))

/-- The domain of a component is open. -/
theorem isOpen_componentDomain (i : Fin a ⊕ Fin c) : IsOpen (componentDomain i) := by
  cases i
  · exact isOpen_Ioo
  · exact isOpen_univ

/-- The components are continuous. -/
theorem continuous_component (i : Fin a ⊕ Fin c) :
    Continuous (component i : ℝ → CurveParam a c) := by
  rcases i with i | j
  · exact continuous_inl.comp (continuous_const.prodMk continuous_projIcc)
  · exact continuous_inr.comp (continuous_const.prodMk continuous_id)

/-- The position is continuous. -/
theorem continuous_coord : Continuous (coord : CurveParam a c → ℝ) :=
  continuous_sum_dom.2 ⟨continuous_subtype_val.comp continuous_snd, continuous_snd⟩

/-- The component is locally constant. -/
theorem eventually_componentOf (x : CurveParam a c) :
    ∀ᶠ z in 𝓝 x, componentOf z = componentOf x := by
  rcases x with p | p
  · filter_upwards [(isOpenMap_inl.image_mem_nhds
      (continuous_fst.continuousAt.preimage_mem_nhds ((isOpen_discrete {p.1}).mem_nhds rfl)))]
      with z ⟨q, (hq : q.1 = p.1), hz⟩
    subst hz
    exact congrArg Sum.inl hq
  · filter_upwards [(isOpenMap_inr.image_mem_nhds
      (continuous_fst.continuousAt.preimage_mem_nhds ((isOpen_discrete {p.1}).mem_nhds rfl)))]
      with z ⟨q, (hq : q.1 = p.1), hz⟩
    subst hz
    exact congrArg Sum.inr hq

/-- A parameter is recovered from its component and position. -/
theorem component_componentOf (x : CurveParam a c) : component (componentOf x) (coord x) = x := by
  rcases x with ⟨i, t⟩ | ⟨j, s⟩
  · simp [component, componentOf, coord]
  · rfl

/-- The position of a point inside a component is the line's parameter. -/
theorem coord_component {i : Fin a ⊕ Fin c} {t : ℝ} (ht : t ∈ componentDomain i) :
    coord (component i t : CurveParam a c) = t := by
  rcases i with i | j
  · exact congrArg Subtype.val (projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht))
  · rfl

/-- The parameters of one period form a compact set. -/
theorem isCompact_fundamentalParams : IsCompact (fundamentalParams a c) :=
  (isCompact_univ.image continuous_inl).union
    ((isCompact_univ.prod isCompact_Icc).image continuous_inr)

/-- Every parameter stands for the same point as one of the fundamental ones. -/
theorem exists_fundamentalParam (x : CurveParam a c) :
    ∃ z ∈ fundamentalParams a c, SameParam x z := by
  rcases x with p | ⟨j, s⟩
  · exact ⟨_, Or.inl ⟨p, mem_univ _, rfl⟩, SameParam.refl _⟩
  · refine ⟨Sum.inr (j, toIcoMod Real.two_pi_pos 0 s), Or.inr ⟨_, ⟨mem_univ _, ?_⟩, rfl⟩,
      sameParam_inr_inr.2 ⟨rfl, toIcoDiv Real.two_pi_pos 0 s, ?_⟩⟩
    · have h := toIcoMod_mem_Ico Real.two_pi_pos 0 s
      exact ⟨h.1, by linarith [h.2]⟩
    · show s - toIcoMod Real.two_pi_pos 0 s = _
      rw [self_sub_toIcoMod, zsmul_eq_mul]

section Curves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S : CurveParam a c → M}

/-- A parameter with image in the interior is not an end point. -/
theorem coord_mem_componentDomain (hS : IsProper I S) {x : CurveParam a c}
    (hx : S x ∈ I.interior M) : coord x ∈ componentDomain (componentOf x) := by
  rcases x with ⟨i, t⟩ | p
  · refine ⟨lt_of_le_of_ne t.2.1 fun h => ?_, lt_of_le_of_ne t.2.2 fun h => ?_⟩
    · exact (ModelWithCorners.disjoint_interior_boundary (I := I) (M := M)).le_bot
        ⟨hx, (hS.1 i t).2 (Or.inl h.symm)⟩
    · exact (ModelWithCorners.disjoint_interior_boundary (I := I) (M := M)).le_bot
        ⟨hx, (hS.1 i t).2 (Or.inr h)⟩
  · exact mem_univ _

/-- A smooth curve system is smooth along each component. -/
theorem contMDiffOn_component
    (harc : ∀ i : Fin a, ContMDiff (𝓡∂ 1) I ∞ fun t : Icc (0 : ℝ) 1 => S (Sum.inl (i, t)))
    (hcirc : ∀ j : Fin c, ContMDiff 𝓘(ℝ, ℝ) I ∞ fun s : ℝ => S (Sum.inr (j, s)))
    (i : Fin a ⊕ Fin c) : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (S ∘ component i) (componentDomain i) := by
  rcases i with i | j
  · exact ((harc i).comp_contMDiffOn (contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1))).mono
      Ioo_subset_Icc_self
  · exact (hcirc j).contMDiffOn

/-- The velocity at a parameter inside a component is the derivative along it. -/
theorem velocity_component
    (harc : ∀ i : Fin a, ContMDiff (𝓡∂ 1) I ∞ fun t : Icc (0 : ℝ) 1 => S (Sum.inl (i, t)))
    {i : Fin a ⊕ Fin c} {t : ℝ} (ht : t ∈ componentDomain i) :
    velocity I S (component i t) = mfderiv 𝓘(ℝ, ℝ) I (S ∘ component i) t (1 : ℝ) := by
  rcases i with i | j
  · have hn : Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hp : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 1) (projIcc (0 : ℝ) 1 zero_le_one) t :=
      ((contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := ∞)).contMDiffAt hn).mdifferentiableAt
        (by simp)
    have h1 : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 1) (projIcc (0 : ℝ) 1 zero_le_one) t 1 = 1 := by
      have h := mfderivWithin_projIcc_one (x := (0 : ℝ)) (y := 1) (Ioo_subset_Icc_self ht)
      rwa [mfderivWithin_eq_mfderiv (uniqueMDiffOn_iff_uniqueDiffOn.2 (uniqueDiffOn_Icc zero_lt_one)
        t (Ioo_subset_Icc_self ht)) hp] at h
    have h2 := mfderiv_comp_apply (g := fun s => S (Sum.inl (i, s)))
      (f := projIcc (0 : ℝ) 1 zero_le_one) t ((harc i).mdifferentiableAt (by simp)) hp (1 : ℝ)
    show mfderiv (𝓡∂ 1) I (fun s => S (Sum.inl (i, s))) (projIcc 0 1 zero_le_one t) 1 = _
    refine Eq.trans ?_ h2.symm
    exact (congrArg (mfderiv (𝓡∂ 1) I (fun s => S (Sum.inl (i, s))) _) h1).symm
  · rfl

end Curves

/-! ### General position -/

/-- Arbitrarily small vectors are regular values of countably many smooth maps of `ℝ × ℂ` to
itself at once. -/
theorem frequently_regularValue {ι : Type*} [Countable ι] {Ω : ι → Set (ℝ × ℂ)}
    (hΩ : ∀ i, IsOpen (Ω i)) {Φ : ι → ℝ × ℂ → ℝ × ℂ} (hΦ : ∀ i, ContDiffOn ℝ ∞ (Φ i) (Ω i)) :
    ∃ᶠ z in 𝓝 (0 : ℝ × ℂ), ∀ i, ∀ p ∈ Ω i, Φ i p = z → Bijective (fderiv ℝ (Φ i) p) := by
  have : (volume : Measure (ℝ × ℂ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℂ)
  set bad : Set (ℝ × ℂ) := ⋃ i, Φ i '' {p ∈ Ω i | (fderiv ℝ (Φ i) p).det = 0}
  have hbad : volume bad = 0 := measure_iUnion_null fun i =>
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun p hp => (((hΦ i).differentiableOn (by simp)).differentiableAt
        ((hΩ i).mem_nhds hp.1)).hasFDerivAt.hasFDerivWithinAt) fun p hp => hp.2
  have hdense : ∃ᶠ z in 𝓝 (0 : ℝ × ℂ), z ∉ bad := by
    refine frequently_iff.2 fun {U} hU => ?_
    by_contra h
    simp only [not_exists, not_and, not_not] at h
    have := measure_mono_null (fun z hz => h z hz) hbad
    exact (Measure.measure_pos_of_mem_nhds volume hU).ne' this
  refine hdense.mono fun z hz i p hp he => ?_
  have hdet : (fderiv ℝ (Φ i) p).det ≠ 0 := fun h0 =>
    hz (mem_iUnion.2 ⟨i, p, ⟨hp, h0⟩, he⟩)
  exact (LinearMap.equivOfDetNeZero (fderiv ℝ (Φ i) p : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ) hdet).bijective

end Clasper
