/-
The class of a degree cylinder, and the uniqueness of degree cylinders.
-/
import Canon.Lemmas.AlgebraicTopology.RelativeValues
import Canon.Lemmas.CGP.CylinderUnique
import Canon.Lemmas.CGP.DegreeShift

/-!
# The class of a degree cylinder

Let `M` be a decorated cobordism from `S` to itself, identified with the cylinder over `S` by a
cylinder map `ψ`, whose graph is formed by the vertical ribbons over the marked points.  A class
of the complement of the graph, relative to the base points of the two ends, which vanishes on
every loop and takes the value `φ i` on the vertical path over the `i`-th base point, is the
coboundary class `CGP.DecoratedCobordism.shiftClass` of the function `φ` on the components of
the outgoing end.  So the class of a degree cylinder of `φ` is the pull-back of the class of `S`
plus this coboundary class.

## Main results

* `CGP.DecoratedCobordism.eq_shiftClass_of_isCylinderMap`: the characterisation of the
  coboundary class by its values.
* `CGP.DecoratedCobordism.IsDegreeCylinder.exists_cohomologyClass_eq`: the class of a degree
  cylinder.
* `CGP.DecoratedCobordism.IsDegreeCylinder.isMappingCylinder_refl`: a degree cylinder of the
  zero class is a mapping cylinder of the identity.
* `CGP.DecoratedCobordism.IsDegreeCylinder.isDiffeomorphic`: two degree cylinders of one class
  are diffeomorphic.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB Set

namespace CGP

namespace DecoratedCobordism

variable {r : ℕ} [NeZero r] {S : DecoratedSurface r} {M : DecoratedCobordism S S}
  {ψ : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), (𝓡∂ 1).prod (𝓡 2)⟯
    (Icc (0 : ℝ) 1 × S.surface.carrier)}

/-- In a cylinder over a decorated surface whose graph is formed by the vertical ribbons over
the marked points, a class of the complement of the graph which vanishes on every loop and
takes the value `φ i` on the vertical path over the `i`-th base point, for every `i`, is the
coboundary class of the function `φ` on the components of the outgoing end. -/
theorem eq_shiftClass_of_isCylinderMap (hψ : IsCylinderMap M.toBordismB id ψ)
    (hfig : M.graph.figure =
      verticalFigure S (fun t x => ψ.symm (projIcc (0 : ℝ) 1 zero_le_one t, x)))
    (φ : Fin S.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (d : relativeCohomology ℤ ↥(M.graph.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      M.graph.basePoints 1)
    (hloop : ∀ (y : ↥(M.graph.support)ᶜ) (γ : Path y y),
      relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ d = 0)
    (hpath : ∀ (i : Fin S.numComponentsB) (y₀ y₁ : ↥(M.graph.support)ᶜ)
      (h₀ : y₀ ∈ M.graph.basePoints) (h₁ : y₁ ∈ M.graph.basePoints) (γ : Path y₀ y₁),
      (∀ t : unitInterval, (γ t : M.toBordismB.carrier) = ψ.symm (t, S.base i)) →
      relativeCohomology.evalPath ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ h₀ h₁ γ d = φ i) :
    d = M.shiftClass φ := by
  refine relativeCohomology.eq_of_evalLoop_of_evalPath _ _ _ (fun y γ => ?_)
    fun y₀ y₁ h₀ h₁ γ => ?_
  · rw [hloop, M.evalLoop_shiftClass]
  · have hπ : Continuous fun x : ↥(M.graph.support)ᶜ => (ψ (x : M.toBordismB.carrier)).2 :=
      continuous_snd.comp (ψ.continuous.comp continuous_subtype_val)
    have key : ∀ y ∈ M.graph.basePoints, ∃ i, (ψ (y : M.toBordismB.carrier)).2 = S.base i ∧
        (M.toBordismB.inEnd (S.base i) = (y : M.toBordismB.carrier) ∨
          M.toBordismB.outEnd (S.base i) = (y : M.toBordismB.carrier)) := by
      rintro y (⟨_, ⟨i, rfl⟩, hy⟩ | ⟨_, ⟨i, rfl⟩, hy⟩)
      · refine ⟨i, ?_, Or.inl hy⟩
        rw [← hy, hψ.apply_inEnd_eq]
        rfl
      · refine ⟨i, ?_, Or.inr hy⟩
        rw [← hy, hψ.apply_outEnd_eq]
    obtain ⟨i, hi, hi'⟩ := key y₀ h₀
    obtain ⟨j, hj, hj'⟩ := key y₁ h₁
    have hij : i = j := by
      have hjoin : Joined (S.base i) (S.base j) := by
        rw [← hi, ← hj]
        exact ⟨γ.map hπ⟩
      rw [← S.componentIndex_base i, ← S.componentIndex_base j]
      exact S.componentIndex_eq_of_joined hjoin
    subst hij
    obtain ⟨z₀, z₁, k₀, k₁, δ, hz₀, hz₁, hδ⟩ := exists_verticalPath hψ hfig i
    have hv := hpath i z₀ z₁ k₀ k₁ δ hδ
    rcases hi' with hi' | hi' <;> rcases hj' with hj' | hj'
    · obtain rfl : y₀ = y₁ := Subtype.ext (hi'.symm.trans hj')
      rw [relativeCohomology.evalPath_eq_evalLoop, hloop,
        relativeCohomology.evalPath_eq_evalLoop, M.evalLoop_shiftClass]
    · obtain rfl : z₀ = y₀ := Subtype.ext (hz₀.symm.trans hi')
      obtain rfl : z₁ = y₁ := Subtype.ext (hz₁.symm.trans hj')
      rw [relativeCohomology.evalPath_eq_add_evalLoop _ h₀ h₁ γ δ, hloop, add_zero,
        M.evalPath_shiftClass φ h₀ h₁ γ hi' hj']
      exact hv
    · obtain rfl : z₀ = y₁ := Subtype.ext (hz₀.symm.trans hj')
      obtain rfl : z₁ = y₀ := Subtype.ext (hz₁.symm.trans hi')
      have e1 := relativeCohomology.evalPath_symm M.graph.basePoints h₁ h₀ γ.symm d
      have e2 := relativeCohomology.evalPath_symm M.graph.basePoints h₁ h₀ γ.symm
        (M.shiftClass φ)
      rw [Path.symm_symm] at e1 e2
      rw [e1, e2, relativeCohomology.evalPath_eq_add_evalLoop _ h₁ h₀ γ.symm δ, hloop, add_zero,
        M.evalPath_shiftClass φ h₁ h₀ γ.symm hj' hi']
      exact congrArg Neg.neg hv
    · obtain rfl : y₀ = y₁ := Subtype.ext (hi'.symm.trans hj')
      rw [relativeCohomology.evalPath_eq_evalLoop, hloop,
        relativeCohomology.evalPath_eq_evalLoop, M.evalLoop_shiftClass]

/-- The class of a degree cylinder of `φ` is the pull-back class of its definition plus the
coboundary class of the function `φ` on the components of the outgoing end. -/
theorem IsDegreeCylinder.exists_cohomologyClass_eq
    {φ : Fin S.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} (h : M.IsDegreeCylinder φ) :
    ∃ (ψ : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), (𝓡∂ 1).prod (𝓡 2)⟯
        (Icc (0 : ℝ) 1 × S.surface.carrier))
      (c : relativeCohomology ℤ ↥(M.graph.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        M.graph.basePoints 1),
      IsCylinderMap M.toBordismB id ψ ∧
      M.graph.figure =
        verticalFigure S (fun t x => ψ.symm (projIcc (0 : ℝ) 1 zero_le_one t, x)) ∧
      M.weight = 0 ∧
      relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
        (fun x => (ψ x).2) c S.cohomologyClass ∧
      M.cohomologyClass = c + M.shiftClass φ := by
  obtain ⟨ψ, hψ, hfig, hw, c, hc, hloop, hpath⟩ := h
  refine ⟨ψ, c, hψ, hfig, hw, hc, ?_⟩
  rw [← eq_shiftClass_of_isCylinderMap hψ hfig φ _ hloop hpath, add_sub_cancel]

/-- A degree cylinder of the zero class is a mapping cylinder of the identity. -/
theorem IsDegreeCylinder.isMappingCylinder_refl (h : M.IsDegreeCylinder 0) :
    M.IsMappingCylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) := by
  obtain ⟨ψ, c, hψ, hfig, hw, hc, hM⟩ := h.exists_cohomologyClass_eq
  rw [M.shiftClass_zero, add_zero] at hM
  rw [← hM] at hc
  exact ⟨ψ, hψ, hfig, hc, hw⟩

/-- **Uniqueness of degree cylinders.**  Two degree cylinders of one class of `H⁰` over a
decorated surface are diffeomorphic decorated cobordisms. -/
theorem IsDegreeCylinder.isDiffeomorphic {M' : DecoratedCobordism S S}
    {φ : Fin S.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} (h : M.IsDegreeCylinder φ)
    (h' : M'.IsDegreeCylinder φ) : M.IsDiffeomorphic M' := by
  obtain ⟨ψ, c, hψ, hfig, hw, ⟨ι, hι, hιv, hιc⟩, hM⟩ := h.exists_cohomologyClass_eq
  obtain ⟨ψ', c', hψ', hfig', hw', ⟨ι', hι', hιv', hιc'⟩, hM'⟩ := h'.exists_cohomologyClass_eq
  refine isDiffeomorphic_of_isCylinderMap hψ hψ' hfig hfig' (hw.trans hw'.symm)
    fun ι₀ hι₀ hv => ?_
  have hΨ : ∀ x : ↥(M.graph.support)ᶜ, ψ' (ι₀ x : M'.toBordismB.carrier) = ψ x := by
    intro x
    rw [hv x, Diffeomorph.apply_symm_apply]
  have hcomp : MapsTo (ι'.comp ι₀) M.graph.basePoints (Subtype.val ⁻¹' range S.base) :=
    hι'.comp hι₀
  have heq : ι'.comp ι₀ = ι := ContinuousMap.ext fun x => Subtype.ext <|
    (hιv' _).trans ((congrArg Prod.snd (hΨ x)).trans (hιv x).symm)
  have hfun : M'.outFunction φ ∘ ι₀ = M.outFunction φ := by
    funext x
    rw [Function.comp_apply]
    by_cases hx : ∃ y, M.toBordismB.outEnd y = (x : M.toBordismB.carrier)
    · obtain ⟨y, hy⟩ := hx
      have hy' : M'.toBordismB.outEnd y = (ι₀ x : M'.toBordismB.carrier) :=
        ψ'.injective (((hψ'.apply_outEnd_eq y).trans
          ((hψ.apply_outEnd_eq y).symm.trans (congrArg ψ hy))).trans (hΨ x).symm)
      rw [M.outFunction_outEnd φ hy, M'.outFunction_outEnd φ hy']
    · have hx' : ¬ ∃ y, M'.toBordismB.outEnd y = (ι₀ x : M'.toBordismB.carrier) := by
        rintro ⟨y, hy⟩
        exact hx ⟨y, ψ.injective (((hψ.apply_outEnd_eq y).trans
          ((hψ'.apply_outEnd_eq y).symm.trans (congrArg ψ' hy))).trans (hΨ x))⟩
      rw [M.outFunction_of_not_exists φ hx, M'.outFunction_of_not_exists φ hx']
  rw [hM', hM, map_add, ← hιc', ← hιc, relativeCohomology.map_map ℤ _ 1 ι' ι₀ hι' hι₀ _ hcomp,
    relativeCohomology.map_congr ℤ _ 1 hcomp hι heq, shiftClass, shiftClass,
    relativeCohomology.map_coboundaryClass ℤ M.graph.eq_of_joined_basePoints, hfun]

end DecoratedCobordism

end CGP
