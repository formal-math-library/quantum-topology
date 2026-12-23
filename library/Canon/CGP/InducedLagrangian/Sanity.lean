/-
Tests for the Lagrangian subspaces induced by a decorated cobordism.
-/
import Canon.CGP.InducedLagrangian
import Canon.Bordism.Extended.Sanity
import Canon.CGP.Cylinder.Sanity
import Canon.Lemmas.Bordism.CarriedLagrangian
import Canon.Lemmas.CGP.CylinderPullLagrangian

/-!
# Tests for the Lagrangians induced by a decorated cobordism

* Membership: the classes of one surface that extend over the cobordism to a class whose
  restriction to the other surface lies in its Lagrangian subspace.
* Values: a mapping cylinder of `f` moves the two subspaces along `f`; the cylinder between two
  Lagrangian subspaces induces each on the other side.  On the torus the two lines are different,
  neither is zero or everything, and neither is the subspace of the decoration at its own end.
* Properties: for every decorated cobordism both subspaces are Lagrangian, in particular
  isotropic and maximal such; they contain the restrictions of the classes of the cobordism which
  vanish on the other end, so nothing is lost when a restriction to an end is not injective.
-/

namespace CGP.InducedLagrangianSanity

open scoped Manifold ContDiff
open AlgebraicTopology BordismB Set

variable {r : ℕ} [NeZero r] {S S' : DecoratedSurface r}

/-- A class of the outgoing surface lies in `M_*(L₋)` exactly when it is the restriction of a
class of the cobordism whose restriction to the incoming surface lies in `L₋`. -/
theorem mem_pushLagrangian_iff (M : DecoratedCobordism S S')
    (b : singularCohomologyB ℝ S'.surface.carrier ℝ 1) :
    b ∈ M.pushLagrangian ↔ ∃ c : singularCohomologyB ℝ M.toBordismB.carrier ℝ 1,
      singularCohomologyB.map ℝ ℝ 1 M.toBordismB.inEnd c ∈ S.lagrangian ∧
        singularCohomologyB.map ℝ ℝ 1 M.toBordismB.outEnd c = b :=
  Iff.rfl

/-- A class of the incoming surface lies in `M^*(L₊)` exactly when it is the restriction of a
class of the cobordism whose restriction to the outgoing surface lies in `L₊`. -/
theorem mem_pullLagrangian_iff (M : DecoratedCobordism S S')
    (a : singularCohomologyB ℝ S.surface.carrier ℝ 1) :
    a ∈ M.pullLagrangian ↔ ∃ c : singularCohomologyB ℝ M.toBordismB.carrier ℝ 1,
      singularCohomologyB.map ℝ ℝ 1 M.toBordismB.outEnd c ∈ S'.lagrangian ∧
        singularCohomologyB.map ℝ ℝ 1 M.toBordismB.inEnd c = a :=
  Iff.rfl

/-- A mapping cylinder of `f` carries the Lagrangian subspace of `S` to the classes of `S'` whose
pull-back along `f` lies in it, and that of `S'` back to its pull-backs along `f`. -/
theorem pushLagrangian_pullLagrangian_of_isMappingCylinder
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier} {M : DecoratedCobordism S S'}
    (h : M.IsMappingCylinder f) :
    M.pushLagrangian = S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) ∧
      M.pullLagrangian =
        S'.lagrangian.map (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) := by
  obtain ⟨ψ, hψ, -⟩ := h
  exact ⟨hψ.pushLagrangian_eq S.lagrangian, hψ.pullLagrangian_eq S'.lagrangian⟩

/-- Real example: for a decorated surface `S` and a second Lagrangian subspace `L'` there is a
decorated cobordism to the same surface decorated by `L'`, the cylinder; it induces the
subspace of `S` on the outgoing surface and `L'` on the incoming one, both Lagrangian. -/
theorem exists_cylinder_lagrangians (S : DecoratedSurface r)
    (L' : Submodule ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1))
    (hL' : S.surface.IsLagrangianB L') :
    ∃ M : DecoratedCobordism S (CylinderSanity.withLagrangian S L' hL'),
      M.pushLagrangian = S.lagrangian ∧ M.pullLagrangian = L' ∧
        S.surface.IsLagrangianB M.pushLagrangian ∧
        S.surface.IsLagrangianB M.pullLagrangian := by
  obtain ⟨M, hM⟩ := CylinderSanity.exists_isMappingCylinder_lagrangian S L' hL'
  have hid : (⟨Diffeomorph.refl (𝓡 2) S.surface.carrier ∞,
      (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞).continuous⟩ :
        C(S.surface.carrier, S.surface.carrier)) = ContinuousMap.id S.surface.carrier := rfl
  obtain ⟨h₁, h₂⟩ := pushLagrangian_pullLagrangian_of_isMappingCylinder hM
  have e₁ : M.pushLagrangian = S.lagrangian := by
    refine h₁.trans ?_
    show S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1
      (⟨Diffeomorph.refl (𝓡 2) S.surface.carrier ∞,
        (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞).continuous⟩ :
          C(S.surface.carrier, S.surface.carrier))) = S.lagrangian
    rw [hid, singularCohomologyB.map_id, Submodule.comap_id]
  have e₂ : M.pullLagrangian = L' := by
    refine h₂.trans ?_
    show L'.map (singularCohomologyB.map ℝ ℝ 1
      (⟨Diffeomorph.refl (𝓡 2) S.surface.carrier ∞,
        (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞).continuous⟩ :
          C(S.surface.carrier, S.surface.carrier))) = L'
    rw [hid, singularCohomologyB.map_id, Submodule.map_id]
  exact ⟨M, e₁, e₂, by rw [e₁]; exact S.isLagrangian, by rw [e₂]; exact hL'⟩

open Manifold.FlatTorus in
/-- Neither line of a winding class is the whole first cohomology of the torus. -/
theorem span_windingClass_ne_top :
    Submodule.span ℝ {windingClassOne ℝ} ≠ ⊤ ∧ Submodule.span ℝ {windingClassTwo ℝ} ≠ ⊤ := by
  have hne : Submodule.span ℝ {windingClassOne ℝ} ≠ Submodule.span ℝ {windingClassTwo ℝ} :=
    extendedTorus_lagrangian_ne
  constructor
  · intro h
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1
      (Submodule.eq_top_iff'.1 h (windingClassTwo ℝ))
    have ha0 : a ≠ 0 := fun h0 => windingClassTwo_ne_zero ℝ (by rw [← ha, h0, zero_smul])
    exact hne (by rw [← ha, Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.2 ha0)])
  · intro h
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1
      (Submodule.eq_top_iff'.1 h (windingClassOne ℝ))
    have ha0 : a ≠ 0 := fun h0 => windingClassOne_ne_zero ℝ (by rw [← ha, h0, zero_smul])
    exact hne (by rw [← ha, Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.2 ha0)])

open Manifold.FlatTorus in
/-- The torus decorated by the line of the first winding class, at the incoming end, and by the
line of the second, at the outgoing end: some decorated cobordism induces the first line on the
outgoing torus and the second on the incoming one.  So neither induced subspace is the one of
the decoration at its end, and neither is zero or everything. -/
theorem exists_torus_lagrangians
    (c : relativeCohomology ℤ (TorusCompl r) (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (torusBase r) 1) :
    ∃ M : DecoratedCobordism (torusSurface r c)
        (CylinderSanity.withLagrangian (torusSurface r c) (Submodule.span ℝ {windingClassTwo ℝ})
          (isLagrangian_flatTorus_span_singleton (windingClassTwo_ne_zero ℝ))),
      M.pushLagrangian = Submodule.span ℝ {windingClassOne ℝ} ∧
      M.pullLagrangian = Submodule.span ℝ {windingClassTwo ℝ} ∧
      M.pushLagrangian ≠ M.pullLagrangian ∧ M.pushLagrangian ≠ ⊥ ∧ M.pullLagrangian ≠ ⊥ ∧
      M.pushLagrangian ≠ ⊤ ∧ M.pullLagrangian ≠ ⊤ := by
  obtain ⟨M, h₁', h₂, -, -⟩ :=
    exists_cylinder_lagrangians (torusSurface r c) (Submodule.span ℝ {windingClassTwo ℝ})
      (isLagrangian_flatTorus_span_singleton (windingClassTwo_ne_zero ℝ))
  have hne : Submodule.span ℝ {windingClassOne ℝ} ≠ Submodule.span ℝ {windingClassTwo ℝ} :=
    extendedTorus_lagrangian_ne
  have h₁ : M.pushLagrangian = Submodule.span ℝ {windingClassOne ℝ} := h₁'
  refine ⟨M, h₁, h₂, fun h => hne (h₁.symm.trans (h.trans h₂)), fun h => ?_, fun h => ?_,
    fun h => ?_, fun h => ?_⟩
  · exact windingClassOne_ne_zero ℝ (Submodule.span_singleton_eq_bot.1 (h₁.symm.trans h))
  · exact windingClassTwo_ne_zero ℝ (Submodule.span_singleton_eq_bot.1 (h₂.symm.trans h))
  · exact span_windingClass_ne_top.1 (h₁.symm.trans h)
  · exact span_windingClass_ne_top.2 (h₂.symm.trans h)

/-- The induced subspaces are isotropic for the intersection forms of the two surfaces. -/
theorem induced_apply_eq_zero (M : DecoratedCobordism S S')
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1)}
    {β' : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S'.surface.carrier ℝ 1)}
    (hβ : S.surface.IsCupPairing (p := 1) (q := 1) ℝ β)
    (hβ' : S'.surface.IsCupPairing (p := 1) (q := 1) ℝ β') :
    (∀ a ∈ M.pushLagrangian, ∀ b ∈ M.pushLagrangian, β' a b = 0) ∧
      ∀ a ∈ M.pullLagrangian, ∀ b ∈ M.pullLagrangian, β a b = 0 := by
  obtain ⟨γ, hγ, hL⟩ := S.isLagrangian
  obtain ⟨γ', hγ', hL'⟩ := S'.isLagrangian
  exact ⟨pushLagrangian_apply_eq_zero M.toBordismB hγ hβ' hL.1,
    pullLagrangian_apply_eq_zero M.toBordismB hβ hγ' hL'.1⟩

/-- **Both induced subspaces are Lagrangian**, for every decorated cobordism, whether or not the
restrictions to its ends are injective. -/
theorem isLagrangianB_induced (M : DecoratedCobordism S S') :
    S'.surface.IsLagrangianB M.pushLagrangian ∧ S.surface.IsLagrangianB M.pullLagrangian := by
  obtain ⟨γ, hγ, hL⟩ := S.isLagrangian
  obtain ⟨γ', hγ', hL'⟩ := S'.isLagrangian
  exact ⟨⟨γ', hγ', isLagrangianB_pushLagrangian M.toBordismB hγ hγ' hL⟩,
    ⟨γ, hγ, isLagrangianB_pullLagrangian M.toBordismB hγ hγ' hL'⟩⟩

/-- The classes of the cobordism that vanish on the incoming surface restrict into `M_*(L₋)`, and
those that vanish on the outgoing one into `M^*(L₊)`, whatever the decorations. -/
theorem map_ker_le_induced (M : DecoratedCobordism S S') :
    (LinearMap.ker (singularCohomologyB.map ℝ ℝ 1 M.toBordismB.inEnd)).map
        (singularCohomologyB.map ℝ ℝ 1 M.toBordismB.outEnd) ≤ M.pushLagrangian ∧
      (LinearMap.ker (singularCohomologyB.map ℝ ℝ 1 M.toBordismB.outEnd)).map
        (singularCohomologyB.map ℝ ℝ 1 M.toBordismB.inEnd) ≤ M.pullLagrangian := by
  constructor <;> rintro _ ⟨c, hc, rfl⟩
  · refine (mem_pushLagrangian_iff M _).2 ⟨c, ?_, rfl⟩
    rw [LinearMap.mem_ker.1 hc]
    exact zero_mem _
  · refine (mem_pullLagrangian_iff M _).2 ⟨c, ?_, rfl⟩
    rw [LinearMap.mem_ker.1 hc]
    exact zero_mem _

end CGP.InducedLagrangianSanity
