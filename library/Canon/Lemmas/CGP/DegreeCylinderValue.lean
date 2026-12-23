/-
Existence of degree cylinders, and the values of their classes.
-/
import Canon.CGP.Cylinder
import Canon.Lemmas.CGP.CylinderMap
import Canon.Lemmas.CGP.CylinderSupport
import Canon.Lemmas.CGP.DegreeCylinder
import Canon.Lemmas.CGP.DegreeShift
import Canon.Lemmas.CGP.IdentityCylinder
import Canon.Lemmas.CGP.MappingCylinder

/-!
# Existence of degree cylinders and the values of their classes

Every decorated surface `S` has a degree cylinder of every function `φ` on its components: an
identity cylinder of `S` with its class changed by the coboundary class of the function which is
`φ` on the outgoing end and `0` elsewhere.  When the class of `S` is zero, the class of a degree
cylinder of `φ` takes the value `φ i` on every path from the `i`-th base point of the incoming
end to the `i`-th base point of the outgoing end, and such paths exist; so a degree cylinder
determines `φ`.

## Main results

* `CGP.DecoratedCobordism.exists_isDegreeCylinder`: degree cylinders exist.
* `CGP.DecoratedCobordism.IsDegreeCylinder.exists_path`: the path over a base point.
* `CGP.DecoratedCobordism.IsDegreeCylinder.evalPath_eq`: the values of the class.
* `CGP.DecoratedCobordism.IsDegreeCylinder.eq_of_isDegreeCylinder`: the class of `H⁰` is
  determined.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB Set

namespace CGP

namespace DecoratedCobordism

variable {r : ℕ} [NeZero r] {S : DecoratedSurface r}

/-- Every decorated surface `S` has a degree cylinder of every function `φ` on its components:
an identity cylinder of `S` with its class changed by the coboundary class of the function which
takes the value `φ i` on the `i`-th component of the outgoing end and `0` elsewhere. -/
theorem exists_isDegreeCylinder (S : DecoratedSurface r)
    (φ : Fin S.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    ∃ M : DecoratedCobordism S S, M.IsDegreeCylinder φ := by
  obtain ⟨M₀, ψ, hψ, hfig, hc, hw⟩ :=
    exists_isMappingCylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞)
      (MarkDiscs.preserves_refl S) (fun i => ⟨i, rfl⟩) (MarkDiscs.map_refl_image_marks S)
      S.isPullbackOn_refl
  refine ⟨M₀.degreeShift φ, ψ, hψ, hfig, hw, M₀.cohomologyClass, hc, fun y γ => ?_,
    fun i y₀ y₁ h₀ h₁ γ hγ => ?_⟩
  · change relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ
      (M₀.cohomologyClass + M₀.shiftClass φ - M₀.cohomologyClass) = 0
    rw [add_sub_cancel_left]
    exact M₀.evalLoop_shiftClass φ γ
  · change relativeCohomology.evalPath ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ h₀ h₁ γ
      (M₀.cohomologyClass + M₀.shiftClass φ - M₀.cohomologyClass) = φ i
    rw [add_sub_cancel_left]
    refine M₀.evalPath_shiftClass φ h₀ h₁ γ (x := S.base i) ?_ ?_
    · rw [← γ.source, hγ 0, ← ψ.symm_apply_apply (M₀.toBordismB.inEnd (S.base i)),
        IsCylinderMap.apply_inEnd_eq hψ]
      rfl
    · rw [← γ.target, hγ 1, ← ψ.symm_apply_apply (M₀.toBordismB.outEnd (S.base i)),
        IsCylinderMap.apply_outEnd_eq hψ]
      rfl

variable {M : DecoratedCobordism S S}
  {φ : Fin S.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}

/-- In a degree cylinder there is a path of the complement of the graph from the `i`-th base
point of the incoming end to the `i`-th base point of the outgoing end. -/
theorem IsDegreeCylinder.exists_path (h : M.IsDegreeCylinder φ) (i : Fin S.numComponentsB) :
    ∃ (y₀ y₁ : ↥(M.graph.support)ᶜ) (_ : y₀ ∈ M.graph.basePoints)
      (_ : y₁ ∈ M.graph.basePoints) (_ : Path y₀ y₁),
      M.toBordismB.inEnd (S.base i) = (y₀ : M.toBordismB.carrier) ∧
        M.toBordismB.outEnd (S.base i) = (y₁ : M.toBordismB.carrier) := by
  obtain ⟨ψ, hψ, hfig, -⟩ := h
  obtain ⟨y₀, y₁, h₀, h₁, γ, hy₀, hy₁, -⟩ := exists_verticalPath hψ hfig i
  exact ⟨y₀, y₁, h₀, h₁, γ, hy₀, hy₁⟩

/-- Over a decorated surface with the zero class, the class of a degree cylinder of `φ` takes
the value `φ i` on every path, in the complement of the graph, from the `i`-th base point of the
incoming end to the `i`-th base point of the outgoing end. -/
theorem IsDegreeCylinder.evalPath_eq (hS : S.cohomologyClass = 0) (h : M.IsDegreeCylinder φ)
    (i : Fin S.numComponentsB) {y₀ y₁ : ↥(M.graph.support)ᶜ}
    (h₀ : y₀ ∈ M.graph.basePoints) (h₁ : y₁ ∈ M.graph.basePoints) (γ : Path y₀ y₁)
    (hy₀ : M.toBordismB.inEnd (S.base i) = y₀) (hy₁ : M.toBordismB.outEnd (S.base i) = y₁) :
    relativeCohomology.evalPath ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ h₀ h₁ γ
      M.cohomologyClass = φ i := by
  obtain ⟨ψ, hψ, hfig, -, c, ⟨ι, hι, -, hc⟩, hloop, hpath⟩ := h
  have hc0 : c = 0 := by rw [← hc, hS, map_zero]
  subst hc0
  simp only [sub_zero] at hloop hpath
  obtain ⟨z₀, z₁, k₀, k₁, δ, hz₀, hz₁, hδ⟩ := exists_verticalPath hψ hfig i
  obtain rfl : z₀ = y₀ := Subtype.ext (hz₀.symm.trans hy₀)
  obtain rfl : z₁ = y₁ := Subtype.ext (hz₁.symm.trans hy₁)
  rw [relativeCohomology.evalPath_eq_add_evalLoop _ h₀ h₁ γ δ, hloop, add_zero]
  exact hpath i _ _ h₀ h₁ δ hδ

/-- Over a decorated surface with the zero class, a degree cylinder determines its class of
`H⁰`: a decorated cobordism which is a degree cylinder of `φ` and of `φ'` has `φ = φ'`. -/
theorem IsDegreeCylinder.eq_of_isDegreeCylinder (hS : S.cohomologyClass = 0)
    {φ' : Fin S.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (h : M.IsDegreeCylinder φ) (h' : M.IsDegreeCylinder φ') : φ = φ' := by
  funext i
  obtain ⟨y₀, y₁, h₀, h₁, γ, hy₀, hy₁⟩ := h.exists_path i
  rw [← h.evalPath_eq hS i h₀ h₁ γ hy₀ hy₁, h'.evalPath_eq hS i h₀ h₁ γ hy₀ hy₁]

end DecoratedCobordism

end CGP
