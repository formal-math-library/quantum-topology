/-
Branched covers of the sphere: orders, fibres, and coverings.
-/
import Canon.Lemmas.BareCurves.Basic
import Canon.Lemmas.StableMappingClass.Moduli.Compact.BoundedCover

/-!
# Branched covers of the sphere

A function on a compact Riemann surface with a pole on each component is a continuous map to the
sphere.  It takes each value finitely often, on each component at least once, and it is a covering
off its branch values.

## Main results

* `BareCurves.IsBranchedCover.finite_setOf_eq`: the fibres are finite.
* `BareCurves.IsBranchedCover.exists_eq`: each value is taken on each component.
* `BareCurves.IsBranchedCover.isCoveringMapOn`: the covering off the branch values.
* `BareCurves.IsBranchedCover.exists_sphereMap`: the map to the sphere.
-/

open Filter Set TopologicalSpace
open StableMappingClass.Moduli
open scoped Manifold OnePoint

noncomputable section

namespace BareCurves.IsBranchedCover

variable {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [RiemannSurface D]
  {f : D → ℂ} {P : Finset D} {Z : Finset ℂ} {d : ℕ} (hf : IsBranchedCover f P Z d)

include hf

/-- The orders of the difference of a branched cover and a number. -/
theorem order_sub (w : ℂ) :
    RiemannSurface.MeromorphicOn (fun x => f x - w) univ ∧
      (∀ p ∈ P, RiemannSurface.order (fun x => f x - w) p < 0) ∧
      (∀ x ∉ P, 0 ≤ RiemannSurface.order (fun x => f x - w) x ∧
        (0 < RiemannSurface.order (fun x => f x - w) x ↔ f x = w)) ∧
      ∀ x, RiemannSurface.order (fun x => f x - w) x ≠ ⊤ := by
  have h1 : ∀ p ∈ P, RiemannSurface.order (fun x => f x - w) p < 0 := fun p hp => by
    refine (show _ = _ from ?_).trans_lt (hf.order_neg p hp)
    show meromorphicOrderAt ((f ∘ (chartAt ℂ p).symm) + fun _ => -w) _ = _
    exact meromorphicOrderAt_add_eq_left_of_lt (MeromorphicAt.const _ _)
      ((hf.order_neg p hp).trans_le analyticAt_const.meromorphicOrderAt_nonneg)
  have h2 : ∀ x ∉ P, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun x => f x - w) x := fun x hx =>
    (hf.mdifferentiableAt x hx).sub mdifferentiableAt_const
  have h3 := meromorphicOn_of_finset h2 h1
  refine ⟨h3, h1, fun x hx => ?_, fun x h => ?_⟩
  · have h4 := analyticAt_chart (mem_chart_source ℂ x) (eventually_of_mem
      (P.finite_toSet.isClosed.isOpen_compl.mem_nhds hx) h2)
    refine ⟨h4.meromorphicOrderAt_nonneg, fun h => sub_eq_zero.1 (apply_eq_zero_of_order_pos
      (g := fun x => f x - w) (h2 x hx) h),
        fun h => (tendsto_zero_iff_meromorphicOrderAt_pos h4.meromorphicAt).1 ?_⟩
    simpa [ContinuousAt, h] using h4.continuousAt.mono_left nhdsWithin_le_nhds
  · obtain ⟨p, hp, hpx⟩ := hf.exists_mem x
    exact (h1 p hp).ne_top (order_eq_top_of_mem_connectedComponent h3 h hpx)

variable [CompactSpace D]

/-- The fibres of a branched cover are finite. -/
theorem finite_setOf_eq (w : ℂ) : {x | x ∉ P ∧ f x = w}.Finite := by
  obtain ⟨h1, -, h2, h3⟩ := hf.order_sub w
  exact (finite_setOf_order_ne_zero h1 h3).subset fun x hx => ((h2 x hx.1).2.2 hx.2).ne'

/-- A branched cover takes each value in each open and closed part. -/
theorem exists_eq {C : Set D} (hC : IsClopen C) (hne : C.Nonempty) (w : ℂ) :
    ∃ x ∈ C, x ∉ P ∧ f x = w := by
  obtain ⟨h1, h2, h3, h4⟩ := hf.order_sub w
  by_contra! h
  obtain ⟨x, hx⟩ := hne
  obtain ⟨p, hp, hpx⟩ := hf.exists_mem x
  have hpC : p ∈ C := hC.connectedComponent_subset hx hpx
  -- the orders add up to zero
  have h5 := finsum_mem_order_eq_zero hC h1 fun x _ => h4 x
  rw [finsum_mem_def, ← neg_eq_zero, ← finsum_neg_distrib] at h5
  refine (finsum_pos (fun y => ?_) ⟨p, ?_⟩ ?_).ne' h5
  · rw [neg_nonneg]
    refine indicator_nonpos (fun y hy => ?_) y
    have h6 : RiemannSurface.order (fun x => f x - w) y ≤ 0 := by
      by_cases hyP : y ∈ P
      · exact (h2 y hyP).le
      · exact not_lt.1 fun h7 => h y hy hyP ((h3 y hyP).2.1 h7)
    exact WithTop.untop₀_le_untop₀ WithTop.zero_ne_top h6
  · rw [indicator_of_mem hpC, neg_pos]
    have h6 := h2 p hp
    rw [← WithTop.coe_untop₀_of_ne_top (h4 p)] at h6
    exact_mod_cast h6
  · refine (finite_setOf_order_ne_zero h1 h4).subset fun y hy h6 => hy ?_
    simp [h6, indicator]

/-- A branched cover has sheets. -/
theorem pos [Nonempty D] : 0 < d := by
  obtain ⟨w, hw⟩ := Infinite.exists_notMem_finset Z
  obtain ⟨x, -, hx⟩ := hf.exists_eq isClopen_univ univ_nonempty w
  have h := hf.encard_eq w hw
  rw [Nat.pos_iff_ne_zero]
  rintro rfl
  rw [Nat.cast_zero, encard_eq_zero] at h
  exact eq_empty_iff_forall_notMem.1 h x hx

/-- Off its poles and branch values a branched cover is a covering. -/
theorem isCoveringMapOn {O : Opens D} (hO : (O : Set D) = (↑P)ᶜ) :
    IsCoveringMapOn (fun x : O => f x) (↑Z)ᶜ ∧
      ∀ w ∉ Z, ((fun x : O => f x) ⁻¹' {w}).encard = d := by
  have hW : IsOpen (Z : Set ℂ)ᶜ := Z.finite_toSet.isClosed.isOpen_compl
  have hmem (x : O) : (x : D) ∉ P := fun h => hO.subset x.2 h
  have hFc : Continuous fun x : O => f x := continuous_iff_continuousAt.2 fun x =>
    (hf.mdifferentiableAt x (hmem x)).continuousAt.comp continuous_subtype_val.continuousAt
  refine ⟨?_, fun w hw => ?_⟩
  · let O' : Opens D := ⟨(P : Set D)ᶜ ∩ f ⁻¹' (↑Z)ᶜ, by
      rw [← hO, ← Subtype.image_preimage_coe]
      exact O.2.isOpenMap_subtype_val _ (hW.preimage hFc)⟩
    obtain ⟨-, hcov, -⟩ := isCoveringMapOn_of_isCompact_preimage hW
      (fun x hx hxZ => hf.isLocalDiffeomorphAt x hx hxZ)
      (fun K _ hK => isCompact_compl_inter_preimage hf.mdifferentiableAt hf.order_neg hK)
      (O := O') rfl
    let e : (fun x : O => f x) ⁻¹' (↑Z)ᶜ ≃ₜ (fun x : O' => f x) ⁻¹' (↑Z)ᶜ :=
      { toFun := fun x => ⟨⟨x.1.1, hmem x.1, x.2⟩, x.2⟩
        invFun := fun x => ⟨⟨x.1.1, hO.symm.subset x.1.2.1⟩, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact IsCoveringMapOn.of_isCoveringMap_restrictPreimage _ hW (hW.preimage hFc)
      (hcov.isCoveringMap_restrictPreimage.comp_homeomorph e)
  · rw [← hf.encard_eq w hw, ← Subtype.val_injective.encard_image]
    congr 1
    ext x
    exact ⟨fun ⟨y, hy, h⟩ => h ▸ ⟨hmem y, hy⟩, fun h => ⟨⟨x, hO.symm.subset h.1⟩, h.2, rfl⟩⟩

/-- A branched cover is a continuous map to the sphere. -/
theorem exists_sphereMap : ∃ F : D → OnePoint ℂ, Continuous F ∧ (∀ p ∈ P, F p = ∞) ∧
    ∀ x ∉ P, F x = f x := by
  classical
  refine ⟨fun x => if x ∈ P then ∞ else f x, continuous_iff_continuousAt.2 fun x => ?_,
    fun p hp => if_pos hp, fun x hx => if_neg hx⟩
  by_cases hx : x ∈ P
  · rw [ContinuousAt, if_pos hx, OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
    rintro K ⟨-, hK⟩
    filter_upwards [(isCompact_compl_inter_preimage hf.mdifferentiableAt hf.order_neg
      hK).isClosed.isOpen_compl.mem_nhds fun h => h.1 hx] with y hy
    split_ifs with hyP
    · exact Or.inr rfl
    · exact Or.inl (mem_image_of_mem _ fun h => hy ⟨hyP, h⟩)
  · refine ContinuousAt.congr (OnePoint.continuous_coe.continuousAt.comp
      (hf.mdifferentiableAt x hx).continuousAt) ?_
    filter_upwards [P.finite_toSet.isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact (if_neg hy).symm

end BareCurves.IsBranchedCover
