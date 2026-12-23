/-
Compressing discs of an injective surface meet the axis.
-/
import Canon.Bridge.Proofs.SmithConjecture.Core.CutData
import Canon.Bridge.Proofs.SmithConjecture.Core.LoopKernel
import Canon.Other.Proofs.Lemmas.Manifold.PL.RoundSphere

/-!
# Discs meeting the axis

A disc in the complement of the band of a surface which is injective off the axis, with rim
essential in one rim of the band, meets the axis: slid along the band its rim would otherwise be
null-homotopic off the axis, so in the surface, so in the rim of the band.

## Main results

* `SmithConjecture.exists_homeomorph_circle`: the rim of an injective disc is a circle.
* `SmithConjecture.IsInvariantSurface.nonempty_inter_axis`: the disc meets the axis.
-/

open Set Function Topology Geometry
open scoped unitInterval

namespace SmithConjecture

open Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- The rim of an injective disc is a circle. -/
theorem exists_homeomorph_circle {j : (Fin 2 → ℝ) → E} (hj : ContinuousOn j (plBall 2))
    (hinj : InjOn j (plBall 2)) : Nonempty (Circle ≃ₜ j '' plSphere 1) := by
  have : CompactSpace (plSphere 1) := isCompact_iff_compactSpace.1 (isCompact_plSphere 1)
  let e₁ : plSphere 1 ≃ₜ j '' plSphere 1 := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.Set.imageOfInjOn j (plSphere 1) (hinj.mono (plSphere_subset_plBall 1)))
    ((continuousOn_iff_continuous_domRestrict.1
      (hj.mono (plSphere_subset_plBall 1))).subtype_mk _)
  let e₂ : Circle ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype fun z ↦ by
      simp [Submonoid.unitSphere]
  exact ⟨e₂.trans ((plSphereHomeomorph 1).symm.trans e₁)⟩

variable [FiniteDimensional ℝ E] {K : SimplicialComplex ℝ E} {g : E ≃L[ℝ] E} {p : ℕ} {P : E → ℝ}
  {S : Set E} {η r t : ℝ}

/-- **A compressing disc of a surface injective off the axis meets the axis.** -/
theorem IsInvariantSurface.nonempty_inter_axis (hS : IsInvariantSurface K g p P S)
    (hinj : IsInjectiveOffAxis K.space g S) (hP : ∀ s ∈ K.faces, ∀ v ∈ s, η ≤ |P v|)
    (hr : 0 < r) (hrη : r < η) (ht : t = r ∨ t = -r) {j : (Fin 2 → ℝ) → E}
    (hj : IsPLDiscIn (outerPart K P η r S) (bandRim K P η t S) j)
    (hess : IsEssential (bandRim K P η t S) (ContinuousMap.id _) (j '' plSphere 1)) :
    (j '' plBall 2 ∩ axis K.space g).Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  obtain ⟨hsub, hess⟩ := hess
  refine hess ?_
  have hjc := hj.isPiecewiseAffineOn.1
  obtain ⟨e⟩ := exists_homeomorph_circle hjc hj.injOn
  set D := j '' plBall 2
  set A := axis K.space g
  have hDY : D ⊆ K.space \ A := fun x hx ↦
    ⟨(hj.mapsTo.image_subset hx).1, fun hxA ↦ hne.subset ⟨hx, hxA⟩⟩
  have hK := hS.polyhedron.finite
  have hS0 : ∀ y ∈ S, y ∈ K.space ∧ vertexMap K P y = 0 := fun y hy ↦ by
    obtain ⟨U, -, hU⟩ := hS.exists_isOpen
    exact (hU.subset hy).2
  have htη : |t| < η := abs_rimLevel hr ht ▸ hrη
  have hRD : j '' plSphere 1 ⊆ D := image_mono (plSphere_subset_plBall 1)
  have hband : ∀ z : Circle, (e z : E) ∈ levelBand K P η S ∧ vertexMap K P (e z) = t :=
    fun z ↦ hsub (e z).2
  have hst : ∀ s : I, |(s : ℝ) * t| < η := fun s ↦ by
    rw [abs_mul, abs_of_nonneg s.2.1]
    exact (mul_le_of_le_one_left (abs_nonneg t) s.2.2).trans_lt htη
  -- the rim slides off the axis to the surface
  have hflow : ∀ (z : Circle) (s : ℝ), |s| < η → levelFlow K P (e z) s ∈ K.space \ A :=
    fun z s hs ↦ ⟨levelFlow_mem hP (hband z).1.1 (hband z).1.2.1 hs, fun h' ↦
      (hDY (hRD (e z).2)).2 ⟨(hband z).1.1, (hS.polyhedron.apply_levelFlow_eq_iff subset_rfl hP
        (hband z).1.1 (hband z).1.2.1 hs).1 h'.2⟩⟩
  have hF : Continuous fun q : I × Circle ↦ levelFlow K P (e q.2) ((q.1 : ℝ) * t) :=
    (continuousOn_levelFlow hP hK).comp_continuous
      (f := fun q : I × Circle ↦ ((e q.2 : E), (q.1 : ℝ) * t)) (by fun_prop)
      fun q ↦ ⟨⟨(hband q.2).1.1, (hband q.2).1.2.1⟩, trivial⟩
  let γ : C(Circle, E) := ⟨fun z ↦ levelFlow K P (e z) ((0 : I) * t),
    hF.comp (continuous_const.prodMk continuous_id)⟩
  have hγ : ∀ z, γ z ∈ S \ A := fun z ↦ by
    refine ⟨?_, (hflow z _ (hst 0)).2⟩
    show levelFlow K P (e z) _ ∈ S
    rw [show ((0 : I) : ℝ) * t = 0 by simp]
    exact (hband z).1.2.2
  have hnull : (⟨fun z ↦ ⟨γ z, (hS0 _ (hγ z).1).1, (hγ z).2⟩, γ.continuous.subtype_mk _⟩ :
      C(Circle, ↥(K.space \ A))).Nullhomotopic := by
    have : CompactSpace (plBall 2) := isCompact_iff_compactSpace.1 (isCompact_plBall 2)
    have : ContractibleSpace (plBall 2) :=
      (convex_plBall 2).contractibleSpace ⟨0, by simp [plBall]⟩
    let eD : plBall 2 ≃ₜ D := Continuous.homeoOfEquivCompactToT2
      (f := Equiv.Set.imageOfInjOn j (plBall 2) hj.injOn)
      ((continuousOn_iff_continuous_domRestrict.1 hjc).subtype_mk _)
    have : ContractibleSpace D := eD.symm.contractibleSpace
    obtain ⟨c, hc⟩ := ((id_nullhomotopic D).comp_right (⟨Set.inclusion hDY,
      continuous_inclusion hDY⟩ : C(D, ↥(K.space \ A)))).comp_left
      ⟨fun z ↦ (⟨e z, hRD (e z).2⟩ : D),
        (continuous_subtype_val.comp e.continuous).subtype_mk _⟩
    refine ⟨c, ContinuousMap.Homotopic.trans ⟨⟨⟨fun q : I × Circle ↦
      ⟨levelFlow K P (e q.2) ((q.1 : ℝ) * t), hflow q.2 _ (hst q.1)⟩, hF.subtype_mk _⟩,
      fun z ↦ rfl, fun z ↦ Subtype.ext ?_⟩⟩ hc⟩
    show levelFlow K P (e z) ((1 : I) * t) = e z
    rw [show ((1 : I) : ℝ) * t = vertexMap K P (e z) by simp [(hband z).2]]
    exact levelFlow_self
  have hnullS := hinj.nullhomotopic (fun y hy ↦ (hS0 y hy).1) hγ hnull
  let back : C(S, bandRim K P η t S) := ⟨fun y ↦ ⟨levelFlow K P y t,
      (levelFlow_spec_level hP hS0 htη y.2).1, (levelFlow_spec_level hP hS0 htη y.2).2.1⟩,
    (continuousOn_iff_continuous_domRestrict.1
      (continuousOn_levelFlow_level hK hP hS0 (hr.trans hrη))).subtype_mk _⟩
  convert (hnullS.comp_right back).comp_left (⟨e.symm, e.symm.continuous⟩ : C(_, Circle)) using 1
  refine ContinuousMap.ext fun x ↦ Subtype.ext ?_
  show (x : E) = levelFlow K P (levelFlow K P (e (e.symm x)) ((0 : I) * t)) t
  rw [show ((0 : I) : ℝ) * t = 0 by simp, e.apply_symm_apply, ← (hsub x.2).2]
  exact (levelFlow_zero_levelFlow hP (hsub x.2).1).symm

end SmithConjecture
