/-
Charts at the bottom of a placed handlebody and across the seam of a product layer.
-/
import Canon.Lemmas.FiniteTypeFoundations.Examples.ProductOrientation
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Factor.Engulfing
import Canon.Lemmas.FiniteTypeFoundations.Cobordism.LowerLayer
import Canon.Lemmas.FiniteTypeFoundations.Topology.CompositeSplit
import Canon.Lemmas.FiniteTypeFoundations.Topology.FactorOrientation
import Canon.Lemmas.TopManifold.BoundaryCollar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Charts for the finger

In a cobordism stacked on a product layer two positive charts of the whole of space: one in which a
placed handlebody above the layer is the upper half space near the middle of its bottom face, and
one in which the layer is the lower half space near the middle of the right part of its top.

## Main definitions and results

* `FiniteTypeFoundations.boxModel`: the placement of the box extended to space.
* `FiniteTypeFoundations.squashPoint`: space squashed into a small box about a point.
* `FiniteTypeFoundations.exists_bottomChart`, `FiniteTypeFoundations.exists_seamChart`.
-/

open AlgebraicTopology Set Topology TopManifold Clasper Real
open scoped unitInterval

noncomputable section

namespace FiniteTypeFoundations

open FiniteTypeFoundations.LocalDegree

/-! ### Squashing space -/

/-- Space squashed into the box of half width `2 η` about `c`, each coordinate by the arctangent. -/
def squashPoint (c : Space) (η : ℝ) (u : Space) : Space :=
  c + η • !₂[arctan (u 0), arctan (u 1), arctan (u 2)]

@[simp] theorem squashPoint_apply (c : Space) (η : ℝ) (u : Space) (l : Fin 3) :
    squashPoint c η u l = c l + η * arctan (u l) := by
  fin_cases l <;> simp [squashPoint]

theorem continuous_squashPoint (c : Space) (η : ℝ) : Continuous (squashPoint c η) := by
  unfold squashPoint
  fun_prop

theorem squashPoint_injective (c : Space) {η : ℝ} (hη : η ≠ 0) :
    Function.Injective (squashPoint c η) := fun u v e => PiLp.ext fun l => by
  have h := congrArg (fun x : Space => x l) e
  simp only [squashPoint_apply, add_right_inj] at h
  exact arctan_injective (mul_left_cancel₀ hη h)

theorem abs_squashPoint_sub_lt (c : Space) {η : ℝ} (hη : 0 < η) (u : Space) (l : Fin 3) :
    |squashPoint c η u l - c l| < 2 * η := by
  have h := abs_lt.2 ⟨neg_pi_div_two_lt_arctan (u l), arctan_lt_pi_div_two (u l)⟩
  rw [squashPoint_apply, add_sub_cancel_left, abs_mul, abs_of_pos hη, mul_comm]
  gcongr
  linarith [pi_lt_four]

theorem squashPoint_zero (c : Space) (η : ℝ) : squashPoint c η 0 = c := by
  ext l
  simp [squashPoint_apply]

/-- Squashing preserves the orientation at the centre. -/
theorem carries_squashPoint (c : Space) {η : ℝ} (hη : 0 < η) :
    Carries spaceClass spaceClass (squashPoint c η) 0 := by
  refine carries_spaceClass_of_isOrientationPreservingAt isOpen_univ
    (continuous_squashPoint c η).continuousOn (squashPoint_injective c hη.ne').injOn (mem_univ _) ?_
  refine isOrientationPreservingAt_of_hasFDerivAt (L := η • ContinuousLinearMap.id ℝ Space) ?_
    (Filter.Eventually.of_forall fun y => (continuous_squashPoint c η).continuousAt) ?_
  · rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
    intro l
    rw [hasFDerivWithinAt_univ]
    have h1 : HasFDerivAt (fun u : Space => u l) (EuclideanSpace.proj l : Space →L[ℝ] ℝ) 0 :=
      (EuclideanSpace.proj l : Space →L[ℝ] ℝ).hasFDerivAt
    have h2 := ((Real.hasDerivAt_arctan ((0 : Space) l)).comp_hasFDerivAt 0 h1).const_mul η
    refine ((h2.const_add (c l)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u => squashPoint_apply c η u l)).congr_fderiv ?_
    ext v
    simp
  · have e : LinearMap.det ((η • ContinuousLinearMap.id ℝ Space : Space →L[ℝ] Space) :
        Space →ₗ[ℝ] Space) = η ^ 3 := by
      rw [show ((η • ContinuousLinearMap.id ℝ Space : Space →L[ℝ] Space) : Space →ₗ[ℝ] Space) =
        η • LinearMap.id from rfl, LinearMap.det_smul, LinearMap.det_id, mul_one,
        finrank_euclideanSpace_fin]
    rw [ContinuousLinearMap.det, e]
    positivity

/-! ### The box of the placement extended to space -/

/-- The placement of the box, extended to the whole of space. -/
def boxModel (q : Space) : Space := toSpace (30 * q 1, boxPlane (2 * q 0) (q 2))

theorem continuous_boxModel : Continuous boxModel := by
  have h1 : Continuous fun q : Space => 30 * q 1 := by fun_prop
  have h0 : Continuous fun q : Space => ((2 * q 0, q 2) : ℝ × ℝ) := by fun_prop
  exact toSpace.continuous.comp (h1.prodMk ((continuous_boxPlane).comp
    (f := fun q : Space => ((2 * q 0, q 2) : ℝ × ℝ)) h0))

theorem boxModel_injective : Function.Injective boxModel := fun p q e => by
  obtain ⟨e1, e2⟩ := Prod.mk.injEq _ _ _ _ ▸ toSpace.injective e
  obtain ⟨e0, e3⟩ := boxPlane_injective e2
  exact PiLp.ext fun l => by fin_cases l <;> simp <;> linarith

theorem capPlace_eq_boxModel {q : Space} (h : q 2 ≤ 0) : capPlace q = boxModel q :=
  congrArg toSpace (handlebodyPlacement_of_nonpos h)

/-- The extended placement preserves the orientation of space. -/
theorem carries_boxModel (q : Space) : Carries spaceClass spaceClass boxModel q := by
  have he : IsOpenEmbedding ((univ : Set Space).domRestrict boxModel) :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap
      continuous_boxModel.continuousOn.domRestrict boxModel_injective.injOn.injective
      fun V hV => by
        rw [show (univ : Set Space).domRestrict boxModel '' V = boxModel '' (Subtype.val '' V) by
          rw [image_image]; rfl]
        exact Brouwer.isOpen_image_of_injOn (isOpen_univ.isOpenEmbedding_subtypeVal.isOpenMap _ hV)
          continuous_boxModel.continuousOn boxModel_injective.injOn
  let p₀ : Space := !₂[0, 3 / 4, 1 / 2]
  let D : Set Space := {p | |p 0| * 18 < 3 * p 2 ∧ p 2 < 1}
  have hD : IsOpen D := by
    have c1 : Continuous fun p : Space => |p 0| * 18 := by fun_prop
    have c2 : Continuous fun p : Space => 3 * p 2 := by fun_prop
    exact (isOpen_lt c1 c2).inter (isOpen_lt (continuous_coord 2) continuous_const)
  have h₀ : p₀ ∈ D := ⟨by simp [p₀], by simp [p₀]; norm_num⟩
  have heq : (boxModel ∘ fun p => p + -vertical) =ᶠ[𝓝 p₀] patchScale :=
    Filter.eventually_of_mem (hD.mem_nhds h₀) fun p hp => by
      rw [Function.comp_apply, ← sub_eq_add_neg, ← capPlace_eq_boxModel (by simp [vertical]; linarith [hp.2]),
        capPlace_sub_vertical hp.1.le hp.2.le]
  have h1 : Carries spaceClass spaceClass boxModel (p₀ + -vertical) :=
    Carries.of_comp (f := fun p : Space => p + -vertical) isOpen_univ (mem_univ p₀)
      (show IsOpenEmbedding ((univ : Set Space).domRestrict fun p => p + -vertical) from
        (Homeomorph.addRight (-vertical)).isOpenEmbedding.comp
          isOpen_univ.isOpenEmbedding_subtypeVal)
      (carries_spaceClass_translation (-vertical) p₀)
      ((carries_spaceClass_linear patchScale det_patchScale_pos p₀).congr heq.symm)
  exact LocalDegree.carries_of_carries isFamilyOn_spaceClass isFamilyOn_spaceClass
    isPreconnected_univ he (mapsTo_univ _ _) (mem_univ _) h1 (mem_univ q)

/-- Near the middle of the bottom face the placed handlebody is over the face. -/
theorem exists_bottomBox :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 100 ∧ ∀ u : Space,
      boxModel (squashPoint !₂[0, 0, -2] η u) ∈ modelOpen ∧
      (boxModel (squashPoint !₂[0, 0, -2] η u) ∈ modelCore ↔ 0 ≤ u 2) := by
  set p : Space := !₂[0, 0, -2]
  let H : Set Space := capPlace '' (standardHandlebody 3 ∩ {v | 0 ≤ v 2})
  have hH : IsClosed H := (((isCompact_standardHandlebody 3).inter_right
    (isClosed_le continuous_const (by fun_prop))).image_of_continuousOn
      (continuousOn_capPlace.mono inter_subset_left)).isClosed
  let O : Set Space := boxModel ⁻¹' (modelOpen ∩ Hᶜ)
  have hp : p ∈ standardHandlebody 3 := ⟨by simp [p], by simp [p], Or.inl (by simp [p])⟩
  have hpe : capPlace p = boxModel p := capPlace_eq_boxModel (by simp [p])
  have hpO : p ∈ O := by
    refine ⟨hpe ▸ modelCore_subset_modelOpen ⟨p, hp, rfl⟩, ?_⟩
    rintro ⟨v, ⟨hv, hv2⟩, e⟩
    rw [← hpe] at e
    rw [injOn_capPlace hv hp e] at hv2
    simp [p] at hv2
    linarith
  have hO : IsOpen O := (isOpen_modelOpen.inter hH.isOpen_compl).preimage continuous_boxModel
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hO p hpO
  refine ⟨min (δ / 8) (1 / 100), by positivity, min_le_right _ _, fun u => ?_⟩
  set η := min (δ / 8) (1 / 100)
  have hη : 0 < η := by positivity
  set q := squashPoint p η u with hq
  have hb : ∀ l, |q l - p l| < 2 * η := abs_squashPoint_sub_lt p hη u
  have hη1 : η ≤ 1 / 100 := min_le_right _ _
  have hqO : q ∈ O := hball (by
    rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq, Real.sqrt_lt' hδ,
      Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, PiLp.sub_apply]
    have : η ≤ δ / 8 := min_le_left _ _
    nlinarith [hb 0, hb 1, hb 2, abs_nonneg (q 0 - p 0), abs_nonneg (q 1 - p 1),
      abs_nonneg (q 2 - p 2)])
  have h0 := abs_lt.1 (hb 0)
  have h1 := abs_lt.1 (hb 1)
  have h2 := abs_lt.1 (hb 2)
  simp [p] at h0 h1 h2
  refine ⟨hqO.1, fun ⟨v, hv, e⟩ => ?_, fun hu => ⟨q, ⟨?_, ?_, Or.inl ⟨?_, ?_⟩⟩, ?_⟩⟩
  · have hv2 : v 2 ≤ 0 := le_of_not_gt fun h => hqO.2 ⟨v, ⟨hv, h.le⟩, e⟩
    rw [capPlace_eq_boxModel hv2] at e
    have h3 : -2 ≤ q 2 := by
      rw [← boxModel_injective e]
      rcases hv.2.2 with h | h
      · exact h.1
      · linarith [h.1]
    rw [hq, squashPoint_apply] at h3
    simp [p] at h3
    exact arctan_nonneg.1 (nonneg_of_mul_nonneg_right h3 hη)
  · exact abs_le.2 ⟨by linarith, by linarith⟩
  · exact abs_le.2 ⟨by linarith, by linarith⟩
  · rw [hq, squashPoint_apply]
    simp [p]
    exact mul_nonneg hη.le (arctan_nonneg.2 hu)
  · linarith
  · exact capPlace_eq_boxModel (by linarith)

namespace Cobordism

variable {g h f : ℕ}

section Composite

variable {M : Cobordism g h} {N : Cobordism h f} {X : Cobordism g f}
  {i : C(M.carrier, X.carrier)} {j : C(N.carrier, X.carrier)}

/-- The interior off the lower factor is the interior of the upper one. -/
theorem interior_sdiff_range_lower (hi : IsEmbedding i) (hcov : range i ∪ range j = univ)
    (hm : ∀ a b, i a = j b ↔ ∃ x, a = M.bottom x ∧ b = N.top x)
    (ht : ∀ x, X.top x = i (M.top x))
    (hu : ∀ p q : sideFaces, (q : Space) 0 = (p : Space) 0 → (q : Space) 1 = (p : Space) 1 →
      (q : Space) 2 = 2 * (p : Space) 2 - 1 → X.side p = i (M.side q)) :
    manifoldInterior 3 X.carrier \ range j = i '' manifoldInterior 3 M.carrier := by
  have hie := (preservesOn_upper hi hcov hm ht).1
  have hM := M.isTopologicalManifold
  have := hM.t2Space
  refine Subset.antisymm (fun x ⟨hx, hxj⟩ => ?_) ?_
  · obtain ⟨a, rfl⟩ := (hcov.symm.subset (mem_univ x)).resolve_right hxj
    refine ⟨a, fun {_} ha => ?_, rfl⟩
    obtain ⟨c, rfl⟩ := M.range_param.ge ha
    rcases modelSurface_cases' c with ⟨y, rfl⟩ | ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact hx (ht y ▸ X.param_mem_boundary _)
    · have hy := abs_le.1 y.2.2
      refine hx ?_
      have e := hu ⟨!₂[(y : Space) 0, (y : Space) 1, ((y : Space) 2 + 1) / 2], by
        simpa using y.2.1, by simpa using abs_le.2 ⟨by linarith, by linarith⟩⟩ y rfl rfl
        (by simp; ring)
      exact e ▸ X.param_mem_boundary _
    · exact hxj ⟨_, ((hm _ _).2 ⟨y, rfl, rfl⟩).symm⟩
  · rintro _ ⟨a, ha, rfl⟩
    refine ⟨(mem_manifoldInterior_iff_of_embedding (LocalDegree.isOpen_manifoldInterior hM) hie
      ha).2 ha, fun ⟨b, e⟩ => ?_⟩
    obtain ⟨x, rfl, -⟩ := (hm _ _).1 e.symm
    exact ha (M.param_mem_boundary _)

/-- The lower factor meets the boundary of a composite in its bottom and side. -/
theorem mem_bottom_or_side_of_lower (hj : IsEmbedding j)
    (hm : ∀ a b, i a = j b ↔ ∃ x, a = M.bottom x ∧ b = N.top x)
    (ht : ∀ x, X.top x = i (M.top x)) (hbo : ∀ x, X.bottom x = j (N.bottom x))
    (hu : ∀ p q : sideFaces, (q : Space) 0 = (p : Space) 0 → (q : Space) 1 = (p : Space) 1 →
      (q : Space) 2 = 2 * (p : Space) 2 - 1 → X.side p = i (M.side q))
    (hdn : ∀ p q : sideFaces, (q : Space) 0 = (p : Space) 0 → (q : Space) 1 = (p : Space) 1 →
      (q : Space) 2 = 2 * (p : Space) 2 + 1 → X.side p = j (N.side q))
    {a : N.carrier} (ha : j a ∈ range X.param) : a ∈ range N.bottom ∪ range N.side := by
  obtain ⟨c, hc⟩ := ha
  rcases modelSurface_cases' c with ⟨y, rfl⟩ | ⟨y, rfl⟩ | ⟨y, rfl⟩
  · obtain ⟨x, e, -⟩ := (hm _ _).1 ((ht y).symm.trans hc)
    exact absurd (M.isEmbedding_param.injective e) (modelTop_ne_modelBottom y x)
  · have hy := abs_le.1 y.2.2
    rcases le_total ((y : Space) 2) 0 with h0 | h0
    · have e := hdn y ⟨!₂[(y : Space) 0, (y : Space) 1, 2 * (y : Space) 2 + 1], by
        simpa using y.2.1, by simpa using abs_le.2 ⟨by linarith, by linarith⟩⟩ rfl rfl rfl
      exact Or.inr ⟨_, hj.injective (e.symm.trans hc)⟩
    · have e := hu y ⟨!₂[(y : Space) 0, (y : Space) 1, 2 * (y : Space) 2 - 1], by
        simpa using y.2.1, by simpa using abs_le.2 ⟨by linarith, by linarith⟩⟩ rfl rfl rfl
      obtain ⟨x, ex, rfl⟩ := (hm _ _).1 (e.symm.trans hc)
      exact Or.inr (IsLowerFactor.top_mem_range_side (IsLowerFactor.mem_boundary_of_bottom_mem_side ⟨_, ex⟩))
  · exact Or.inl ⟨y, hj.injective ((hbo y).symm.trans hc)⟩

end Composite

/-- The slab over the flat part of `F_f` right of the handles is positive in the product. -/
theorem carries_flatSlab {f : ℕ} {S : Space → (Cobordism.identity f).carrier} {D : Set Space}
    (hD : IsOpen D) (hS : ContinuousOn S D) (hc : IsPreconnected D)
    (hbox : ∀ q ∈ D, |q 0| < 1 ∧ |q 1| < 1 ∧ |q 2| < 1)
    (hcoord : ∀ q ∈ D, ((S q).1 : Space) = !₂[q 0, q 1, 0] ∧ ((S q).2 : ℝ) = q 2)
    {q₀ : Space} (hq₀ : q₀ ∈ D) (hy₀ : 1 / 2 < q₀ 1) {q : Space} (hq : q ∈ D) :
    Carries spaceClass (localClass (Cobordism.identity f).orientation) S q := by
  have hX := (Cobordism.identity f).isTopologicalManifold
  have := hX.t2Space
  have := regularSpace_of_manifold hX
  have hSi : InjOn S D := fun a ha b hb e => by
    obtain ⟨a1, a2⟩ := hcoord a ha
    obtain ⟨b1, b2⟩ := hcoord b hb
    rw [e, b1] at a1
    rw [e, b2] at a2
    have h0 := congrArg (fun p : Space => p 0) a1
    have h1 := congrArg (fun p : Space => p 1) a1
    simp at h0 h1
    exact PiLp.ext fun l => by fin_cases l <;> simp [h0, h1, a2]
  have hemb := isOpenEmbedding_interior_of_injective hX (X := D) (fun d => by
    have : Nonempty D := ⟨d⟩
    exact ⟨hD.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _, trivial⟩)
    hS.domRestrict hSi.injective
  refine LocalDegree.carries_of_carries (isFamilyOn_spaceClass.mono hD (subset_univ _))
    (isFamilyOn_localClass _ hX) hc hemb.1 (fun y hy => hemb.2 ⟨y, hy⟩) hq₀ ?_ hq
  obtain ⟨φ, hφ, H⟩ := Cobordism.identity_orientation_standard f
  obtain ⟨b0, b1, b2⟩ := hbox q₀ hq₀
  have k0 := abs_lt.1 b0
  have k1 := abs_lt.1 b1
  have k2 := abs_lt.1 b2
  obtain ⟨-, hint, hcl⟩ := H q₀ k0 ⟨hy₀, k1.2⟩ k2
  rw [localClass_eq (Cobordism.identity f).orientation ⟨φ q₀, hint⟩] at hcl
  let W : Set Space := {q | q 0 ∈ Ioo (-1) 1 ∧ q 1 ∈ Ioo (1 / 2) 1 ∧ q 2 ∈ Ioo (-1) 1}
  have hW : IsOpen W := (isOpen_Ioo.preimage (continuous_coord 0)).inter
    ((isOpen_Ioo.preimage (continuous_coord 1)).inter (isOpen_Ioo.preimage (continuous_coord 2)))
  have hφe : ∀ q ∈ W ∩ D, φ q = S q := fun q hq => by
    obtain ⟨⟨a1, a2⟩, -⟩ := H q hq.1.1 hq.1.2.1 hq.1.2.2
    obtain ⟨c1, c2⟩ := hcoord q hq.2
    exact Prod.ext (Subtype.ext (a1.trans c1.symm)) (Subtype.ext (a2.trans c2.symm))
  let back : standardSurface f × Icc (-1 : ℝ) 1 → Space := fun z =>
    (z.1 : Space) + (z.2 : ℝ) • vertical
  let D' : Set Space := {q | q 0 ∈ Ioo (-1) 1 ∧ q 1 ∈ Ioo (1 / 2) 1 ∧ q 2 ∈ Ioc (-1) 1}
  have hback : ∀ a ∈ D', back (φ a) = a := fun a ha => by
    let L : ℝ → Space := fun t => !₂[a 0, a 1, t]
    have hL : MapsTo L (Ioc (-1) 1) D' := fun t ht =>
      ⟨by simpa [L] using ha.1, by simpa [L] using ha.2.1, by simpa [L] using ht⟩
    have h1 : EqOn (back ∘ φ ∘ L) L (Ioo (-1) 1) := fun t ht => by
      obtain ⟨⟨a1, a2⟩, -⟩ := H (L t) (by simpa [L] using ha.1) (by simpa [L] using ha.2.1)
        (by simpa [L] using ht)
      show ((φ (L t)).1 : Space) + ((φ (L t)).2 : ℝ) • vertical = L t
      rw [a1, a2]
      ext l
      fin_cases l <;> simp [L, vertical]
    have hLc : Continuous L := by fun_prop
    have h2 := h1.of_subset_closure (((continuous_subtype_val.comp continuous_fst).add
      ((continuous_subtype_val.comp continuous_snd).smul continuous_const)).comp_continuousOn
        (hφ.comp hLc.continuousOn hL)) hLc.continuousOn Ioo_subset_Ioc_self
      (by rw [closure_Ioo (by norm_num)]; exact Ioc_subset_Icc_self) ha.2.2
    have e : L (a 2) = a := by
      ext l
      fin_cases l <;> simp [L]
    show back (φ a) = a
    change back (φ (L (a 2))) = L (a 2) at h2
    rwa [e] at h2
  refine Carries.congr ?_ (Filter.eventually_of_mem ((hW.inter hD).mem_nhds
    ⟨⟨k0, ⟨hy₀, k1.2⟩, k2⟩, hq₀⟩) hφe)
  exact (hasSimplexClass_iff_carries hφ
    (fun a ha b hb e => by rw [← hback a ha, ← hback b hb, e]) hW
    (fun q hq => ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.le⟩)
    (show q₀ ∈ W from ⟨k0, ⟨hy₀, k1.2⟩, k2⟩) _).1 hcl

/-- **The chart at the bottom of a placed handlebody.** -/
theorem exists_bottomChart {X : Cobordism g f} {E : Space → X.carrier}
    (hE : IsOpenEmbedding (modelOpen.domRestrict E))
    (hEc : ∀ x ∈ modelOpen, Carries spaceClass (localClass X.orientation) E x) :
    ∃ (η : ℝ) (ψ : Space → X.carrier) (C : Set X.carrier), 0 < η ∧ η ≤ 1 / 100 ∧
      IsOpenEmbedding ψ ∧ (∀ u, ψ u ∈ manifoldInterior 3 X.carrier) ∧
      Carries spaceClass (localClass X.orientation) ψ 0 ∧
      IsClosed C ∧ range ψ ⊆ C ∧ C ⊆ E '' modelOpen ∧
      (∀ u, ψ u ∈ E '' modelCore ↔ 0 ≤ u 2) ∧
      ∀ u : Space, u 2 = 0 → ψ u = E (capPlace !₂[η * arctan (u 0), η * arctan (u 1), -2]) := by
  have := X.isTopologicalManifold.t2Space
  obtain ⟨η₀, hη₀, hη1, hbox⟩ := exists_bottomBox
  set p : Space := !₂[0, 0, -2]
  set η := η₀ / 4
  have hη : 0 < η := by positivity
  set ψ := E ∘ boxModel ∘ squashPoint p η
  -- a point squashed more is one squashed less
  have hre : ∀ a : Space, (∀ l, |a l - p l| ≤ 2 * η) → ∃ u, squashPoint p η₀ u = a := fun a ha => by
    refine ⟨!₂[tan ((a 0 - p 0) / η₀), tan ((a 1 - p 1) / η₀), tan ((a 2 - p 2) / η₀)],
      PiLp.ext fun l => ?_⟩
    have hl := abs_le.1 (ha l)
    have hb : |(a l - p l) / η₀| < π / 2 := by
      rw [abs_div, abs_of_pos hη₀, div_lt_iff₀ hη₀]
      have : π / 2 * η₀ > 2 * η := by
        show 2 * (η₀ / 4) < π / 2 * η₀
        nlinarith [pi_gt_three]
      linarith [abs_le.2 hl]
    have e : ∀ x, arctan (tan ((a x - p x) / η₀)) = (a x - p x) / η₀ ∨ x ≠ l := fun x => by
      by_cases hx : x = l
      · subst hx
        exact Or.inl (arctan_tan (abs_lt.1 hb).1 (abs_lt.1 hb).2)
      · exact Or.inr hx
    rw [squashPoint_apply]
    have e' := (e l).resolve_right (not_not.2 rfl)
    fin_cases l <;> simp at e' ⊢ <;> rw [e', mul_div_cancel₀ _ hη₀.ne'] <;> ring
  let A : Set Space := {a | ∀ l, |a l - p l| ≤ 2 * η}
  have hA : IsCompact A := by
    refine (isCompact_closedBall p (6 * η)).of_isClosed_subset ?_ fun a ha => ?_
    · simp only [A, ofPred_forall]
      exact isClosed_iInter fun l => isClosed_le (by fun_prop) continuous_const
    · rw [Metric.mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq,
        Real.sqrt_le_left (by positivity), Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, PiLp.sub_apply]
      nlinarith [ha 0, ha 1, ha 2, abs_nonneg (a 0 - p 0), abs_nonneg (a 1 - p 1),
        abs_nonneg (a 2 - p 2)]
  have hAO : MapsTo boxModel A modelOpen := fun a ha => by
    obtain ⟨u, rfl⟩ := hre a ha
    exact (hbox u).1
  have hsq : ∀ u, squashPoint p η u ∈ A := fun u l => (abs_squashPoint_sub_lt p hη u l).le
  have hEcn : ContinuousOn E modelOpen := continuousOn_iff_continuous_domRestrict.2 hE.continuous
  have hEi : InjOn E modelOpen := injOn_iff_injective.2 hE.injective
  have hψc : Continuous ψ := hEcn.comp_continuous
    (continuous_boxModel.comp (continuous_squashPoint p η)) fun u => hAO (hsq u)
  have hψi : Function.Injective ψ := fun u v e => squashPoint_injective p hη.ne'
    (boxModel_injective (hEi (hAO (hsq u)) (hAO (hsq v)) e))
  obtain ⟨hψe, hψin⟩ := isOpenEmbedding_interior_of_injective X.isTopologicalManifold
    (fun u => ⟨OpenPartialHomeomorph.refl Space, mem_univ u⟩) hψc hψi
  refine ⟨η, ψ, (E ∘ boxModel) '' A, hη, by show η₀ / 4 ≤ _; linarith, hψe, hψin, ?_,
    (hA.image_of_continuousOn (hEcn.comp continuous_boxModel.continuousOn hAO)).isClosed,
    ?_, ?_, fun u => ?_, fun u hu => ?_⟩
  · refine ((carries_squashPoint p hη).comp (g := E ∘ boxModel) ?_)
    exact (carries_boxModel _).comp (hEc _ (hAO (hsq 0)))
  · rintro _ ⟨u, rfl⟩
    exact ⟨_, hsq u, rfl⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨_, hAO ha, rfl⟩
  · obtain ⟨v, hv⟩ := hre _ (hsq u)
    show E (boxModel (squashPoint p η u)) ∈ E '' modelCore ↔ _
    rw [hEi.mem_image_iff modelCore_subset_modelOpen (hAO (hsq u)), ← hv, (hbox v).2]
    have e := congrArg (fun x : Space => x 2) hv
    simp only [squashPoint_apply, add_right_inj] at e
    rw [← arctan_nonneg, ← arctan_nonneg (x := u 2)]
    constructor <;> intro h <;> nlinarith [mul_pos hη hη₀]
  · show E (boxModel (squashPoint p η u)) = _
    have e : squashPoint p η u = !₂[η * arctan (u 0), η * arctan (u 1), -2] :=
      PiLp.ext fun l => by fin_cases l <;> simp [p, hu]
    rw [e, capPlace_eq_boxModel (by simp)]

/-- **The chart across the seam**, off a closed set above the layer. -/
theorem exists_seamChart (m : ℕ) {M : Cobordism g f} {X : Cobordism g f} {i : C(M.carrier, X.carrier)}
    {j : C((Cobordism.identity f).carrier, X.carrier)} (hi : IsEmbedding i) (hj : IsEmbedding j)
    (hcov : range i ∪ range j = univ)
    (hm : ∀ a b, i a = j b ↔ ∃ x, a = M.bottom x ∧ b = (Cobordism.identity f).top x)
    (hdn : ∀ p q : sideFaces, (q : Space) 0 = (p : Space) 0 → (q : Space) 1 = (p : Space) 1 →
      (q : Space) 2 = 2 * (p : Space) 2 + 1 → X.side p = j ((Cobordism.identity f).side q))
    {C : Set X.carrier} (hC : IsClosed C) (hCj : Disjoint C (range j)) :
    ∃ (η : ℝ) (β : Space → X.carrier), 0 < η ∧ η ≤ 1 / 100 ∧ IsOpenEmbedding β ∧
      (∀ u, β u ∈ manifoldInterior 3 X.carrier) ∧
      Carries spaceClass (localClass X.orientation) β 0 ∧ Disjoint (range β) C ∧
      (∀ u, β u ∈ range j ↔ u 2 ≤ 0) ∧
      ∀ u : Space, u 2 = 0 →
        β u = j (seamRight f m !₂[η * arctan (u 0), η * arctan (u 1), 1]) := by
  have hX := X.isTopologicalManifold
  have := hX.t2Space
  have := regularSpace_of_manifold hX
  have := M.compactSpace
  obtain ⟨k, hk, hk0, hkb, -⟩ := exists_boundaryCollar M.isTopologicalManifold
  set c : Space := !₂[0, 0, 1]
  let B : Set Space := {p | |p 0| ≤ 1 / 20 ∧ |p 1| ≤ 1 / 20 ∧ |p 2 - 1| ≤ 1 / 4}
  let low : Space → Space := fun p => !₂[p 0, p 1, min (p 2) 1]
  let flat : Space → standardSurface f := fun p => (seamRight f m !₂[p 0, p 1, 1]).1
  let up : Space → boundary 3 M.carrier × I := fun p =>
    (⟨M.bottom (flat p), M.param_mem_boundary _⟩, projIcc 0 1 zero_le_one (p 2 - 1))
  let Γ : Space → X.carrier := fun p => if p 2 ≤ 1 then j (seamRight f m (low p)) else i (k (up p))
  have hmemB : ∀ {p}, p ∈ B → ∀ t : ℝ, |t| ≤ 1 → |(!₂[p 0, p 1, t] : Space) 0| ≤ 1 ∧
      |(!₂[p 0, p 1, t] : Space) 1| ≤ 1 ∧ |(!₂[p 0, p 1, t] : Space) 2| ≤ 1 :=
    fun {p} hp t ht => ⟨by simp; linarith [hp.1], by simp; linarith [hp.2.1], by simpa using ht⟩
  have hjoin : ∀ p ∈ B, p 2 = 1 → j (seamRight f m (low p)) = i (k (up p)) := fun p hp h1 => by
    obtain ⟨-, e2⟩ := seamRight_apply f m (hmemB hp 1 (by norm_num)).1 (hmemB hp 1 (by norm_num)).2.1
      (hmemB hp 1 (by norm_num)).2.2
    have e : k (up p) = M.bottom (flat p) := by
      rw [show up p = (⟨M.bottom (flat p), M.param_mem_boundary _⟩, 0) from
        Prod.ext rfl (Subtype.ext (by simp [up, h1]))]
      exact hk0 _
    rw [e]
    refine ((hm _ _).2 ⟨flat p, rfl, ?_⟩).symm
    refine Eq.trans ?_ (productParam_top _).symm
    refine Prod.ext (congrArg (fun a => (seamRight f m a).1) ?_) (Subtype.ext ?_)
    · simp [low, h1]
    · simpa [low, h1] using e2
  have hone : ∀ p ∈ B, ((seamRight f m !₂[p 0, p 1, 1]).2 : ℝ) = 1 := fun p hp => by
    obtain ⟨-, e2⟩ := seamRight_apply f m (hmemB hp 1 (by norm_num)).1 (hmemB hp 1 (by norm_num)).2.1
      (hmemB hp 1 (by norm_num)).2.2
    simpa using e2
  have hlc : Continuous low := by fun_prop
  have hfc : Continuous flat :=
    continuous_fst.comp ((seamRight f m).continuous.comp (by fun_prop))
  have huc : Continuous up :=
    ((M.bottom.continuous.comp hfc).subtype_mk _).prodMk
      (continuous_projIcc.comp (by fun_prop))
  have hΓc : ContinuousOn Γ B := by
    refine ContinuousOn.if (fun p hp => hjoin p hp.1 ?_)
      ((j.continuous.comp ((seamRight f m).continuous.comp hlc)).continuousOn)
      ((i.continuous.comp (k.continuous.comp huc)).continuousOn)
    have h := frontier_le_subset_eq (continuous_coord 2) continuous_const hp.2
    exact h
  have hlow : ∀ p ∈ B, p 2 ≤ 1 → low p = p := fun p _ h =>
    PiLp.ext fun l => by fin_cases l <;> simp [low, min_eq_left h]
  have hlow' : ∀ p ∈ B, |p 0| ≤ 1 ∧ |p 1| ≤ 1 ∧ p 2 ≤ 1 → |p 2| ≤ 1 := fun p hp h =>
    abs_le.2 ⟨by linarith [(abs_le.1 hp.2.2).1], h.2.2⟩
  have hcube : ∀ p ∈ B, p 2 ≤ 1 → p ∈ {q : Space | |q 0| ≤ 1 ∧ |q 1| ≤ 1 ∧ |q 2| ≤ 1} :=
    fun p hp h => ⟨by linarith [hp.1], by linarith [hp.2.1],
      hlow' p hp ⟨by linarith [hp.1], by linarith [hp.2.1], h⟩⟩
  have hproj : ∀ p ∈ B, 1 < p 2 → ((up p).2 : ℝ) = p 2 - 1 := fun p hp h =>
    congrArg Subtype.val (projIcc_of_mem zero_le_one
      ⟨by linarith, by linarith [(abs_le.1 hp.2.2).2]⟩)
  have hupj : ∀ p ∈ B, 1 < p 2 → i (k (up p)) ∉ range j := fun p hp h ⟨b, e⟩ => by
    obtain ⟨x, ex, -⟩ := (hm _ _).1 e.symm
    have e0 : (up p).2 = 0 := hkb (up p).1 (up p).2 (ex ▸ M.param_mem_boundary _)
    have := hproj p hp h
    rw [e0] at this
    simp at this
    linarith
  have hΓi : InjOn Γ B := by
    intro a ha b hb e
    simp only [Γ] at e
    split_ifs at e with h h' h'
    · rw [hlow a ha h, hlow b hb h'] at e
      exact injOn_seamRight f m (hcube a ha h) (hcube b hb h') (hj.injective e)
    · exact absurd ⟨_, e⟩ (hupj b hb (not_le.1 h'))
    · exact absurd ⟨_, e.symm⟩ (hupj a ha (not_le.1 h))
    · have e' := hk.injective (hi.injective e)
      have e2 := congrArg (fun z : boundary 3 M.carrier × I => (z.2 : ℝ)) e'
      simp only [hproj a ha (not_le.1 h), hproj b hb (not_le.1 h')] at e2
      have ef : flat a = flat b := modelBottom_injective (M.isEmbedding_param.injective
        (congrArg (fun z : boundary 3 M.carrier × I => (z.1 : M.carrier)) e'))
      have e3 : (!₂[a 0, a 1, 1] : Space) = !₂[b 0, b 1, 1] :=
        injOn_seamRight f m (hmemB ha 1 (by norm_num)) (hmemB hb 1 (by norm_num)) (Prod.ext ef
          (Subtype.ext ((hone a ha).trans (hone b hb).symm)))
      have e0 := congrArg (fun z : Space => z 0) e3
      have e1 := congrArg (fun z : Space => z 1) e3
      simp at e0 e1
      exact PiLp.ext fun l => by fin_cases l <;> simp [e0, e1] <;> linarith
  have hcB : c ∈ B := ⟨by simp [c], by simp [c], by simp [c]⟩
  have hc0 : Γ c ∉ C := fun h => disjoint_left.1 hCj h (by
    show Γ c ∈ range j
    simp only [Γ]
    rw [if_pos (by simp [c])]
    exact ⟨_, rfl⟩)
  obtain ⟨δ, hδ, hδC⟩ : ∃ δ > 0, ∀ p ∈ B, (∀ l, |p l - c l| ≤ δ) → Γ p ∉ C := by
    obtain ⟨U, hU, hUeq⟩ := continuousOn_iff'.1 hΓc Cᶜ hC.isOpen_compl
    have hcU : c ∈ U := (hUeq.subset ⟨hc0, hcB⟩).1
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU c hcU
    refine ⟨δ / 4, by positivity, fun p hp hl => ((hUeq.symm.subset ⟨hball ?_, hp⟩)).1⟩
    rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq, Real.sqrt_lt' hδ,
      Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, PiLp.sub_apply]
    nlinarith [hl 0, hl 1, hl 2, abs_nonneg (p 0 - c 0), abs_nonneg (p 1 - c 1),
      abs_nonneg (p 2 - c 2)]
  set η := min (δ / 2) (1 / 100)
  have hη : 0 < η := by positivity
  have hη1 : η ≤ 1 / 100 := min_le_right _ _
  have hsq : ∀ u, squashPoint c η u ∈ B := fun u => by
    have h0 := abs_squashPoint_sub_lt c hη u 0
    have h1 := abs_squashPoint_sub_lt c hη u 1
    have h2 := abs_squashPoint_sub_lt c hη u 2
    rw [show c 0 = 0 from rfl, sub_zero] at h0
    rw [show c 1 = 0 from rfl, sub_zero] at h1
    rw [show c 2 = 1 from rfl] at h2
    exact ⟨by linarith, by linarith, by linarith⟩
  set β := Γ ∘ squashPoint c η
  have hβc : Continuous β := hΓc.comp_continuous (continuous_squashPoint c η) hsq
  have hβi : Function.Injective β := fun u v e =>
    squashPoint_injective c hη.ne' (hΓi (hsq u) (hsq v) e)
  obtain ⟨hβe, hβin⟩ := isOpenEmbedding_interior_of_injective hX
    (fun u => ⟨OpenPartialHomeomorph.refl Space, mem_univ u⟩) hβc hβi
  have hh2 : ∀ u, squashPoint c η u 2 ≤ 1 ↔ u 2 ≤ 0 := fun u => by
    rw [squashPoint_apply]
    simp [c]
    rw [mul_nonpos_iff]
    simp [hη.le, hη.not_ge]
  refine ⟨η, β, hη, hη1, hβe, hβin, ?_, ?_, fun u => ?_, fun u hu => ?_⟩
  rotate_left
  · refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩
    exact hδC _ (hsq u) fun l => (abs_squashPoint_sub_lt c hη u l).le.trans
      (by linarith [min_le_left (δ / 2) (1 / 100)])
  · rw [← hh2]
    show (if squashPoint c η u 2 ≤ 1 then _ else _) ∈ range j ↔ _
    split_ifs with h
    · exact iff_of_true ⟨_, rfl⟩ h
    · exact iff_of_false (hupj _ (hsq u) (not_le.1 h)) h
  · show Γ _ = _
    simp only [Γ]
    rw [if_pos ((hh2 u).2 hu.le), hlow _ (hsq u) ((hh2 u).2 hu.le)]
    congr 2
    exact PiLp.ext fun l => by fin_cases l <;> simp [c, hu]
  -- below the seam the chart is a slab of the product
  let sx : ℝ := 2 * ((f : ℝ) + 1 / 2) / ((f : ℝ) + 1) - 1
  have hf : (0 : ℝ) < (f : ℝ) + 1 := by positivity
  have hsx : -1 < sx ∧ sx < 1 := by
    constructor <;> simp only [sx, lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ hf,
      div_lt_iff₀ hf] <;> linarith [(Nat.cast_nonneg f : (0 : ℝ) ≤ f)]
  let D : Set Space :=
    {q | q 0 ∈ Ioo sx 1 ∧ q 1 ∈ Ioo (-1) 1 ∧ q 2 ∈ Ioo (-1) 1} ∪
      {q | q 0 ∈ Ioo (-1) 1 ∧ q 1 ∈ Ioo (1 / 12) 1 ∧ q 2 ∈ Ioo (-1) 1}
  have hopen : ∀ a b : ℝ, IsOpen {q : Space | q 0 ∈ Ioo a 1 ∧ q 1 ∈ Ioo b 1 ∧ q 2 ∈ Ioo (-1) 1} :=
    fun a b => (isOpen_Ioo.preimage (continuous_coord 0)).inter
      ((isOpen_Ioo.preimage (continuous_coord 1)).inter (isOpen_Ioo.preimage (continuous_coord 2)))
  have hconv : ∀ a b : ℝ,
      Convex ℝ {q : Space | q 0 ∈ Ioo a 1 ∧ q 1 ∈ Ioo b 1 ∧ q 2 ∈ Ioo (-1) 1} := fun a b =>
    ((convex_Ioo a 1).linear_preimage (PiLp.projₗ 2 (fun _ : Fin 3 => ℝ) 0)).inter
      (((convex_Ioo b 1).linear_preimage (PiLp.projₗ 2 (fun _ : Fin 3 => ℝ) 1)).inter
        ((convex_Ioo (-1 : ℝ) 1).linear_preimage (PiLp.projₗ 2 (fun _ : Fin 3 => ℝ) 2)))
  have hD : IsOpen D := (hopen _ _).union (hopen _ _)
  let q₀ : Space := !₂[(sx + 1) / 2, 3 / 4, 0]
  have hq₀a : q₀ ∈ {q : Space | q 0 ∈ Ioo sx 1 ∧ q 1 ∈ Ioo (-1) 1 ∧ q 2 ∈ Ioo (-1) 1} := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [q₀] <;> constructor <;> linarith [hsx.1, hsx.2]
  have hq₀b : q₀ ∈ {q : Space | q 0 ∈ Ioo (-1) 1 ∧ q 1 ∈ Ioo (1 / 12) 1 ∧ q 2 ∈ Ioo (-1) 1} := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [q₀] <;> constructor <;> linarith [hsx.1, hsx.2]
  have hDc : IsPreconnected D :=
    (hconv _ _).isPreconnected.union q₀ hq₀a hq₀b (hconv _ _).isPreconnected
  have hbox : ∀ q ∈ D, |q 0| < 1 ∧ |q 1| < 1 ∧ |q 2| < 1 := by
    rintro q (⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩)
    · exact ⟨abs_lt.2 ⟨by linarith [h0.1, hsx.1], h0.2⟩, abs_lt.2 h1, abs_lt.2 h2⟩
    · exact ⟨abs_lt.2 h0, abs_lt.2 ⟨by linarith [h1.1], h1.2⟩, abs_lt.2 h2⟩
  have hflat : ∀ q ∈ D, (!₂[q 0, q 1, 0] : Space) ∈ standardSurface f := fun q hq => by
    obtain ⟨b0, b1, -⟩ := hbox q hq
    refine ⟨by simpa using b0.le, by simpa using b1.le, by simp, Or.inl ⟨by simp, fun l => ?_⟩⟩
    by_contra hlt
    have h3 := abs_le.1 (abs_handleCoord_le (not_le.1 hlt).le)
    simp [handleCoord] at h3
    have h4 := (bounds_of_coreDistSq_le (not_le.1 hlt).le).2.2
    simp at h4
    rcases hq with ⟨h0, -⟩ | ⟨-, h1, -⟩
    · have hl : ((l : ℕ) : ℝ) + 1 ≤ f := by exact_mod_cast l.isLt
      have h5 : 2 * ((f : ℝ) + 1 / 2) < (q 0 + 1) * ((f : ℝ) + 1) :=
        (div_lt_iff₀ hf).1 (by linarith [h0.1] : 2 * ((f : ℝ) + 1 / 2) / ((f : ℝ) + 1) < q 0 + 1)
      nlinarith
    · linarith [(abs_le.1 h4).2, h1.1]
  classical
  let S : Space → (Cobordism.identity f).carrier := fun q =>
    (if h : q ∈ D then ⟨_, hflat q h⟩ else surfaceBasepoint f,
      projIcc (-1) 1 (by norm_num) (q 2))
  have hS : ∀ q ∈ D, ((S q).1 : Space) = !₂[q 0, q 1, 0] ∧ ((S q).2 : ℝ) = q 2 := fun q hq =>
    ⟨by simp [S, hq], congrArg Subtype.val (projIcc_of_mem (by norm_num)
      ⟨(abs_lt.1 (hbox q hq).2.2).1.le, (abs_lt.1 (hbox q hq).2.2).2.le⟩)⟩
  have hSc : ContinuousOn S D := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.prodMk ?_ (continuous_projIcc.comp
      ((continuous_coord 2).comp continuous_subtype_val))
    refine continuous_induced_rng.2 ?_
    rw [show Subtype.val ∘ (fun q : D => (S q).1) =
        fun q : D => (!₂[(q : Space) 0, (q : Space) 1, 0] : Space) from
      funext fun q => (hS q q.2).1]
    fun_prop
  let L : Space ≃L[ℝ] Space :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun p => !₂[p 0 / (13 * ((f : ℝ) + 1)), p 1, p 2]
        map_add' := fun p q => by ext l; fin_cases l <;> simp <;> ring
        map_smul' := fun r p => by ext l; fin_cases l <;> simp <;> ring
        invFun := fun p => !₂[p 0 * (13 * ((f : ℝ) + 1)), p 1, p 2]
        left_inv := fun p => by ext l; fin_cases l <;> simp <;> field_simp
        right_inv := fun p => by ext l; fin_cases l <;> simp <;> field_simp }
  have hL : 0 < LinearMap.det (L.toLinearEquiv : Space →ₗ[ℝ] Space) := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, L]
    positivity
  let a : Space := !₂[2 * ((f : ℝ) + 1 / 2 + 1 / 26) / ((f : ℝ) + 1) - 1, 0, 0]
  let u₀ : Space := !₂[0, 0, -1]
  have hneg : IsOpen {u : Space | u 2 < 0} := isOpen_lt (continuous_coord 2) continuous_const
  have hlowD : ∀ u : Space, u 2 < 0 →
      L (squashPoint c η u) + a ∈ D ∧
        seamRight f m (squashPoint c η u) = S (L (squashPoint c η u) + a) := fun u hu => by
    set p := squashPoint c η u with hp
    obtain ⟨hp0, hp1, hp2⟩ := hsq u
    have hp2' : p 2 < 1 := by
      rw [hp, squashPoint_apply]
      simp [c]
      exact mul_neg_of_pos_of_neg hη (arctan_lt_zero.2 hu)
    obtain ⟨e1, e2⟩ := seamRight_apply f m (hcube p (hsq u) hp2'.le).1 (hcube p (hsq u) hp2'.le).2.1
      (hcube p (hsq u) hp2'.le).2.2
    have hblend : seamBlend (p 1) = 0 := by
      rw [seamBlend, max_eq_left (by linarith), min_eq_right zero_le_one]
    have hX0 : ((0 : ℝ) + 1) / 2 * (p 0 + 1) ≤ 1 / 2 + ((0 : ℝ) + 1) / 2 * (p 0 + 1) / 13 := by
      linarith [(abs_le.1 hp0).2]
    have hr : rightCoord f 0 (p 0) = (L p + a) 0 := by
      rw [rightCoord, rightStretch, Nat.cast_zero, max_eq_right hX0]
      simp [L, a]
      field_simp
      ring
    have hq : L p + a ∈ D := by
      refine Or.inl ⟨?_, ?_, ?_⟩
      · have e : (L p + a) 0 =
            (2 * ((f : ℝ) + 1 / 2) + (1 + p 0) / 13) / ((f : ℝ) + 1) - 1 := by
          simp [L, a]
          field_simp
          ring
        rw [e]
        have hp0' := abs_le.1 hp0
        constructor
        · simp only [sx]
          gcongr
          linarith
        · rw [sub_lt_iff_lt_add, div_lt_iff₀ hf]
          linarith
      · simp [L, a]
        exact abs_lt.1 (lt_of_le_of_lt hp1 (by norm_num))
      · simp [L, a]
        exact ⟨by linarith [(abs_le.1 hp2).1], hp2'⟩
    refine ⟨hq, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · rw [e1, (hS _ hq).1, hblend, sub_zero, one_mul, zero_mul, add_zero, hr]
      simp [L, a]
    · rw [e2, (hS _ hq).2]
      simp [L, a]
  have hI := (Cobordism.identity f).isTopologicalManifold
  have := hI.t2Space
  obtain ⟨hjo, hjp⟩ := preservesOn_lower hj hcov hm hdn
  have hS₀ := carries_flatSlab hD hSc hDc hbox hS (Or.inl hq₀a) (by simp [q₀]; norm_num)
    (hlowD u₀ (by simp [u₀])).1
  have hu₀ : u₀ 2 < 0 := by simp [u₀]
  have hint : S (L (squashPoint c η u₀) + a) ∈
      manifoldInterior 3 (Cobordism.identity f).carrier := by
    have hSi : InjOn S D := fun x hx y hy e => by
      obtain ⟨x1, x2⟩ := hS x hx
      obtain ⟨y1, y2⟩ := hS y hy
      rw [e, y1] at x1
      rw [e, y2] at x2
      have g0 := congrArg (fun p : Space => p 0) x1
      have g1 := congrArg (fun p : Space => p 1) x1
      simp at g0 g1
      exact PiLp.ext fun l => by fin_cases l <;> simp [g0, g1, x2]
    exact fun {_} hb => (isOpenEmbedding_interior_of_injective hI (X := D) (fun d => by
      have : Nonempty D := ⟨d⟩
      exact ⟨hD.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _, trivial⟩)
      hSc.domRestrict hSi.injective).2 ⟨_, (hlowD u₀ hu₀).1⟩ hb
  have hsqc : Carries spaceClass spaceClass (squashPoint c η) u₀ :=
    LocalDegree.carries_of_carries isFamilyOn_spaceClass isFamilyOn_spaceClass isPreconnected_univ
      (isOpenEmbedding_interior_of_injective
        (IsTopologicalManifold.of_chartedSpace_euclideanSpace (n := 3) (X := Space))
        (X := (univ : Set Space)) (fun d => by
          have : Nonempty (univ : Set Space) := ⟨d⟩
          exact ⟨isOpen_univ.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _, trivial⟩)
        (continuous_squashPoint c η).continuousOn.domRestrict
        (squashPoint_injective c hη.ne').injOn.injective).1
      (mapsTo_univ _ _) (mem_univ 0) (carries_squashPoint c hη) (mem_univ u₀)
  have hat : Carries spaceClass (localClass X.orientation) β u₀ := by
    refine (((hsqc.comp (carries_spaceClass_linear L hL _)).comp
      (carries_spaceClass_translation a _)).comp (hS₀.comp
        ((preservesOn_iff hI hX (LocalDegree.isOpen_manifoldInterior hI) hjo).1 hjp _ hint
          hint))).congr (Filter.eventually_of_mem (hneg.mem_nhds hu₀) fun u hu => ?_)
    show j (S (L (squashPoint c η u) + a)) = Γ (squashPoint c η u)
    simp only [Γ]
    rw [if_pos ((hh2 u).2 (le_of_lt hu)), hlow _ (hsq u) ((hh2 u).2 (le_of_lt hu)),
      (hlowD u hu).2]
  exact LocalDegree.carries_of_carries isFamilyOn_spaceClass
    (isFamilyOn_localClass _ hX) isPreconnected_univ
    (hβe.comp isOpen_univ.isOpenEmbedding_subtypeVal) (fun u _ => hβin u) (mem_univ _) hat
    (mem_univ 0)

end Cobordism

end FiniteTypeFoundations

end
