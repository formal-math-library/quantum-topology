/-
The preimages of points of the surface along a Whitney disc in a symmetric product.
-/
import Canon.Lemmas.FloerAnalysis.EN.PreimageCount
import Canon.HeegaardFloer.Holomorphic.SymmetricProduct
import Canon.Lemmas.HeegaardFloer.MultiplicityUnique
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The counts of preimages along a Whitney disc

For a Whitney disc the preimages of a point of the surface off the curves form a compact subset
of the open disc; when they are finitely many crossings of the divisor of the point, their signed
count is the multiplicity of the disc there.  The curves are null, so the points on them do not
count for an integral over the surface.

## Main results

* `FloerAnalysis.isChartNull_range`: a smooth closed curve is null.
* `FloerAnalysis.isCompact_setOf_mem_points`: the preimages of a point off the curves.
* `FloerAnalysis.hasMultiplicity_sum_sign`: their signed count is the multiplicity.
-/

noncomputable section

open MeasureTheory Set Function Complex Metric Filter SymmetricProductSpace HeegaardFloer
open scoped ENNReal NNReal Topology Manifold ContDiff

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]

omit [Nonempty S] in
/-- A smooth closed curve is null. -/
theorem isChartNull_range {γ : Circle → S} (hγ : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ) :
    IsChartNull (range γ) := by
  intro c
  set δ : ℝ → S := fun t => γ (Circle.exp t) with hδ
  have hd : ∀ t, MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) δ t := fun t =>
    ((hγ (Circle.exp t)).comp t (contMDiff_circleExp (m := ∞) t)).mdifferentiableAt (by simp)
  set A : Set ℂ := {z | z.im = 0 ∧ δ z.re ∈ (chartAt ℂ c).source} with hA
  have hf : DifferentiableOn ℝ (fun z : ℂ => chartAt ℂ c (δ z.re)) A := fun z hz => by
    have hm := ((mdifferentiable_chart (I := 𝓘(ℝ, ℂ)) c).mdifferentiableAt hz.2).comp z.re
      (hd z.re)
    exact ((mdifferentiableAt_iff_differentiableAt.1 hm).comp z
      Complex.reCLM.differentiableAt).differentiableWithinAt
  have hA0 : volume A = 0 :=
    measure_mono_null (fun z hz => hz.1) (by
      refine Measure.addHaar_submodule volume (LinearMap.ker Complex.imLm) fun h => ?_
      have : I ∈ LinearMap.ker Complex.imLm := h ▸ Submodule.mem_top
      simp at this)
  refine measure_mono_null ?_ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    volume hf hA0)
  rintro _ ⟨x, ⟨⟨q, rfl⟩, hx⟩, rfl⟩
  obtain ⟨t, rfl⟩ : ∃ t, Circle.exp t = q := ⟨Complex.arg q, Circle.exp_arg q⟩
  exact ⟨(t : ℂ), ⟨by simp, by simpa [hδ] using hx⟩, by simp [hδ]⟩

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- The tuples containing a point form a closed set. -/
theorem isClosed_setOf_mem_points {d : ℕ} [T1Space S] (w : S) :
    IsClosed {x : SymmetricProductSpace S d | w ∈ points x} := by
  rw [← isOpen_compl_iff]
  have h : {x : SymmetricProductSpace S d | w ∈ points x}ᶜ =
      {x | ∀ y ∈ points x, y ∈ ({w} : Set S)ᶜ} := by
    ext x
    exact ⟨fun h y hy hyw => h (by simpa [Set.mem_singleton_iff.1 hyw] using hy),
      fun h hx => h w hx rfl⟩
  rw [h]
  exact isOpen_setOf_forall_mem isOpen_compl_singleton

section Disc

variable {d : ℕ} {a b : Fin d → Set S} {x y : SymmetricProductSpace S d}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- A Whitney disc takes a tuple with a point off the curves in the open disc alone. -/
theorem mem_ball_of_mem_points (hu : IsWhitneyDisk (torus a) (torus b) x y u) {w : S}
    (hw : w ∉ ⋃ k, a k ∪ b k) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    (hwz : w ∈ points (diskExtension u z)) : z ∈ ball (0 : ℂ) 1 := by
  by_contra hzb
  have hz1 : ‖z‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 hz)
    (not_lt.1 fun h => hzb (mem_ball_zero_iff.2 h))
  have hvz : diskExtension u z = u ⟨z, hz⟩ := by rw [diskExtension, dif_pos hz]
  obtain ⟨q, hq, hqv⟩ : ∃ q : Fin d → S, (∀ k, q k ∈ a k ∪ b k) ∧
      SymmetricProductSpace.mk q = diskExtension u z := by
    rcases le_total 0 z.re with hre | hre
    · obtain ⟨q, hq, hqv⟩ := hu.2.2.1 ⟨z, hz⟩ hz1 hre
      exact ⟨q, fun k => Or.inl (hq k), hqv.trans hvz.symm⟩
    · obtain ⟨q, hq, hqv⟩ := hu.2.2.2 ⟨z, hz⟩ hz1 hre
      exact ⟨q, fun k => Or.inr (hq k), hqv.trans hvz.symm⟩
  obtain ⟨k, rfl⟩ := mem_points_mk.1 (hqv.symm ▸ hwz : w ∈ points (SymmetricProductSpace.mk q))
  exact hw (mem_iUnion.2 ⟨k, hq k⟩)

omit [Nonempty S] in
/-- The preimage in the open disc of the tuples with a given point off the curves is compact. -/
theorem isCompact_setOf_mem_points (hu : IsWhitneyDisk (torus a) (torus b) x y u) {w : S}
    (hw : w ∉ ⋃ k, a k ∪ b k) :
    IsCompact {z ∈ ball (0 : ℂ) 1 | w ∈ points (diskExtension u z)} := by
  have he : {z ∈ ball (0 : ℂ) 1 | w ∈ points (diskExtension u z)} =
      closedBall (0 : ℂ) 1 ∩ diskExtension u ⁻¹' {x | w ∈ points x} := by
    ext z
    exact ⟨fun h => ⟨ball_subset_closedBall h.1, h.2⟩,
      fun h => ⟨mem_ball_of_mem_points hu hw h.1 h.2, h.2⟩⟩
  rw [he]
  exact (isCompact_closedBall _ _).of_isClosed_subset
    ((MultiplicityUnique.continuousOn_diskExtension u).preimage_isClosed_of_isClosed
      isClosed_closedBall (isClosed_setOf_mem_points w)) inter_subset_left

/-- Where all the preimages of a point in the closed disc lie inside and are crossings of its
divisor, the sum of their signs is the multiplicity of the disc there. -/
theorem hasMultiplicity_of_crossings {w : S} {F : Finset ℂ} {ε : ℂ → ℤ}
    (hin : ∀ z ∈ closedBall (0 : ℂ) 1, w ∈ points (diskExtension u z) → z ∈ ball (0 : ℂ) 1)
    (hF : ∀ z, z ∈ ball (0 : ℂ) 1 ∧ w ∈ points (diskExtension u z) ↔ z ∈ F)
    (hε : ∀ z ∈ F, (ε z = 1 ∨ ε z = -1) ∧ ∃ W P k, z ∈ W ∧
      IsLocalLift (diskExtension u) W P ∧ P z k = w ∧
      0 < (ε z : ℝ) * (derivAt (fun z => P z k) z).det) :
    HasMultiplicity SymmetricProductSpace.mk w u (∑ z ∈ F, ε z) := by
  refine ⟨F, ε, fun z hz => ?_, fun z₀ hz₀ => ?_, rfl⟩
  · constructor
    · rintro ⟨p, hp, k, hk⟩
      have hwz : w ∈ points (diskExtension u z) := by
        rw [← hp]
        exact mem_points_mk.2 ⟨k, hk⟩
      exact (hF z).1 ⟨hin z hz hwz, hwz⟩
    · intro hzF
      obtain ⟨p, hp⟩ := SymmetricProductSpace.mk_surjective (diskExtension u z)
      obtain ⟨k, hk⟩ := mem_points_mk.1 (hp.symm ▸ ((hF z).2 hzF).2 :
        w ∈ points (SymmetricProductSpace.mk p))
      exact ⟨p, hp, k, hk⟩
  · obtain ⟨hε', W, P, k, hzW, hP, hPk, hdet⟩ := hε z₀ hz₀
    refine ⟨mem_ball_zero_iff.1 ((hF z₀).2 hz₀).1, fun p hp => ?_,
      fun z => P z k, derivAt (fun z => P z k) z₀, hPk,
      ((hP.2 z₀ hzW).2.2.1 k).continuousAt, ?_, ?_, hε', hdet⟩
    · obtain ⟨σ, rfl⟩ := (mk_eq_mk_iff (P z₀) p).1 ((hP.2 z₀ hzW).1.trans hp.symm)
      exact ⟨σ.symm k, by simp [hPk], fun k' hk' => σ.injective
        ((hP.2 z₀ hzW).2.1 (by simpa [hPk] using hk'))⟩
    · filter_upwards [hP.1.mem_nhds hzW] with z hz
      exact ⟨P z, (hP.2 z hz).1, k, rfl⟩
    · have := StandardDisk.hasFDerivAt_chartAt_comp ((hP.2 z₀ hzW).2.2.1 k)
        (L := derivAt (fun z => P z k) z₀) rfl
      simpa [hPk] using this

/-- Where all the preimages of a point off the curves are crossings of its divisor, the sum of
their signs is the multiplicity of the disc there. -/
theorem hasMultiplicity_sum_sign (hu : IsWhitneyDisk (torus a) (torus b) x y u) {w : S}
    (hw : w ∉ ⋃ k, a k ∪ b k) {F : Finset ℂ} {ε : ℂ → ℤ}
    (hF : ∀ z, z ∈ ball (0 : ℂ) 1 ∧ w ∈ points (diskExtension u z) ↔ z ∈ F)
    (hε : ∀ z ∈ F, (ε z = 1 ∨ ε z = -1) ∧ ∃ W P k, z ∈ W ∧
      IsLocalLift (diskExtension u) W P ∧ P z k = w ∧
      0 < (ε z : ℝ) * (derivAt (fun z => P z k) z).det) :
    HasMultiplicity SymmetricProductSpace.mk w u (∑ z ∈ F, ε z) :=
  hasMultiplicity_of_crossings (fun _ => mem_ball_of_mem_points hu hw) hF hε

end Disc

end FloerAnalysis
