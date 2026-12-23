/-
Tests for the Lagrangian subspaces of the first homology of a closed oriented surface.
-/
import Canon.Bordism.IntegralLagrangian
import Canon.Bordism.Lagrangian.Sanity
import Canon.Bordism.SurfaceIntersectionPairing.Sanity
import Canon.Lemmas.Bordism.ComponentLagrangian
import Canon.Lemmas.Bordism.SphereLagrangian
import Canon.Lemmas.Bordism.SplitLagrangian
import Canon.Lemmas.Bordism.SumPoincareDual

/-!
# Tests for the Lagrangian subspaces of the first homology of a closed oriented surface

## The subgroups of the first homology

* A subgroup of the first homology is a Lagrangian subspace exactly when it is the image, under
  the Poincaré duality map, of a subgroup of the first cohomology which is Lagrangian for the cup
  product pairing, component by component.  The intersection pairing vanishes on a Lagrangian
  subspace of a connected surface.
* Lagrangian for the whole surface and component by component: the Lagrangian subspaces are the
  images of the subgroups of the first cohomology which are Lagrangian for the cup product
  pairing of the whole surface and which are the sum of their parts in the summands of the
  components.
* Connected surfaces, the first case of the source: where the Poincaré duality map in degree one
  is bijective, as it is on the torus, the Lagrangian subspaces are the subgroups which are
  maximal among those on which the intersection pairing vanishes.
* The orientation does not matter.
* The torus `ℝ² / ℤ²`, with the classes `a` and `b` of its two circles: the subgroup spanned by
  `m a + n b` is a Lagrangian subspace exactly when `m` and `n` are coprime.  This holds the
  example `ℤ·a` of the source.  The zero subgroup, the whole first homology and the subgroup
  spanned by `2 a` are not Lagrangian subspaces.  The two sides of Poincaré duality correspond:
  a subgroup of the first cohomology is Lagrangian for the cup product pairing exactly when the
  duals of its classes are maximal among the subgroups of the first homology on which the
  intersection pairing vanishes.
* The sphere: the zero subgroup is its only Lagrangian subspace.
* Two components, the second case of the source: the Lagrangian subspaces of a disjoint union of
  two connected surfaces are given by a Lagrangian subgroup for each of the two pieces.  In the
  disjoint union of two tori, the duals of a subgroup with Lagrangian parts which is not the sum
  of its parts do not form a Lagrangian subspace, and neither do the duals of a subgroup which
  is maximal among those on which the pairing vanishes but has trivial parts.

## The subgroups of the dual classes in the first cohomology

* The summand of a component: in a connected surface it is the whole first cohomology; in a
  disjoint union of two connected surfaces the summand of a component consists of the classes
  which vanish on the other piece.
* Connected surfaces: a subgroup is Lagrangian exactly when it is maximal among the subgroups on
  which the cup product pairing vanishes; then it consists of the classes whose pairing with all
  of its classes vanishes.
* The choice of the cup product pairing in the definition is harmless, a surface having exactly
  one; the definition is unfolded for a given cup product pairing.
* The orientation does not matter: the surface with the opposite orientation has the same
  Lagrangian subgroups.
* The torus `ℝ² / ℤ²`: the subgroup spanned by a class is Lagrangian exactly when the class is
  primitive, that is its two periods are coprime, and every Lagrangian subgroup is spanned by a
  primitive class.  The classes dual to the two circles are the second winding class and minus
  the first, and the subgroups which they span are Lagrangian.  The zero subgroup, the whole
  group and the subgroup spanned by twice a winding class are not Lagrangian.
* The sphere, and every surface whose first cohomology vanishes: the zero subgroup is
  Lagrangian.
* Two components: the Lagrangian subgroups of a disjoint union of two connected surfaces are the
  subgroups `L₁ ⊕ L₂` with `L₁` and `L₂` Lagrangian.  In the disjoint union of two tori, a
  subgroup with Lagrangian parts which is not the sum of its parts is not Lagrangian, and
  neither is a subgroup which is maximal among those on which the cup product pairing vanishes
  but has trivial parts.
-/

namespace BordismB.IntegralLagrangianSanity

open AlgebraicTopology Manifold.FlatTorus LinearMap.BilinForm
open scoped Manifold

section General

variable {S : ClosedOrientedManifold 2}
  {β : LinearMap.BilinForm ℤ (singularCohomologyB ℤ S.carrier ℤ 1)}
  {L : Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1)}

/-- In a connected surface the summand of the component of a point is the whole first
cohomology. -/
theorem componentClasses_eq_top [PreconnectedSpace S.carrier] (p : S.carrier) :
    S.componentClasses p = ⊤ :=
  singularCohomologyB.ker_map_val_compl_connectedComponent ℤ ℤ 1 p

/-- **Connected surfaces**, the first case of the source: a subgroup of the first cohomology of
a connected closed oriented surface is Lagrangian exactly when it is maximal among the subgroups
on which the cup product pairing of the surface vanishes. -/
theorem isIntegralLagrangian_iff_of_preconnected [PreconnectedSpace S.carrier] :
    S.IsCupLagrangian L ↔
      ∃ β : LinearMap.BilinForm ℤ (singularCohomologyB ℤ S.carrier ℤ 1),
        S.IsCupPairing (p := 1) (q := 1) ℤ β ∧ β.IsLagrangianB L :=
  exists_congr fun β => and_congr Iff.rfl
    (singularCohomologyB.iSup_inf_ker_and_isLagrangianB_restrict_iff β L)

/-- The choice of the cup product pairing is harmless, and the definition unfolded: for the
cup product pairing `β` of the surface, `L` is Lagrangian exactly when it is the sum of its
parts in the summands of the components and, for each component, `β` vanishes on the part of `L`
and every subgroup of the summand which contains the part of `L` and on which `β` vanishes is
contained in `L`. -/
theorem isIntegralLagrangian_iff_of_isCupPairing (hβ : S.IsCupPairing (p := 1) (q := 1) ℤ β) :
    S.IsCupLagrangian L ↔
      L = ⨆ p, L ⊓ S.componentClasses p ∧
        ∀ p, (∀ a ∈ L ⊓ S.componentClasses p, ∀ b ∈ L ⊓ S.componentClasses p, β a b = 0) ∧
          ∀ L' : Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1), L' ≤ S.componentClasses p →
            L ⊓ S.componentClasses p ≤ L' → (∀ a ∈ L', ∀ b ∈ L', β a b = 0) → L' ≤ L := by
  constructor
  · rintro ⟨β', hβ', h1, h2⟩
    obtain rfl : β' = β :=
      (ClosedOrientedManifold.existsUnique_isCupPairing (p := 1) (q := 1) S ℤ).unique hβ' hβ
    exact ⟨h1, fun p => (isLagrangianB_restrict_comap_iff _ _ _).1 (h2 p)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨β, hβ, h1, fun p => (isLagrangianB_restrict_comap_iff _ _ _).2 (h2 p)⟩

/-- A Lagrangian subgroup of a connected surface consists of the classes whose cup product
pairing with all of its classes vanishes: it is its own orthogonal.  In particular the pairing
vanishes on it. -/
theorem IsCupLagrangian.mem_iff_of_preconnected [PreconnectedSpace S.carrier]
    (hL : S.IsCupLagrangian L) (hβ : S.IsCupPairing (p := 1) (q := 1) ℤ β)
    (a : singularCohomologyB ℤ S.carrier ℤ 1) : a ∈ L ↔ ∀ b ∈ L, β a b = 0 := by
  obtain ⟨β', hβ', h⟩ := isIntegralLagrangian_iff_of_preconnected.1 hL
  obtain rfl : β' = β :=
    (ClosedOrientedManifold.existsUnique_isCupPairing (p := 1) (q := 1) S ℤ).unique hβ' hβ
  exact h.mem_iff (ClosedOrientedManifold.IsCupPairing.isAlt hβ) a

/-- The orientation does not matter: the surface with the opposite orientation has the same
Lagrangian subgroups. -/
theorem isIntegralLagrangian_reverse_iff
    (L : Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1)) :
    S.reverse.IsCupLagrangian L ↔ S.IsCupLagrangian L := by
  have key : ∀ (γ : LinearMap.BilinForm ℤ (singularCohomologyB ℤ S.carrier ℤ 1))
      (H : Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1)),
      ((-γ).restrict H).IsLagrangianB (L.comap H.subtype) ↔
        (γ.restrict H).IsLagrangianB (L.comap H.subtype) := by
    intro γ H
    rw [isLagrangianB_restrict_comap_iff, isLagrangianB_restrict_comap_iff]
    simp only [LinearMap.neg_apply, neg_eq_zero]
  constructor
  · rintro ⟨β, hβ, h1, h2⟩
    exact ⟨-β,
      (ClosedOrientedManifold.isCupPairing_reverse_iff (p := 1) (q := 1) (M := S) β).1 hβ, h1,
      fun p => (key β _).2 (h2 p)⟩
  · rintro ⟨β, hβ, h1, h2⟩
    exact ⟨-β,
      (ClosedOrientedManifold.isCupPairing_reverse_iff (p := 1) (q := 1) (M := S) (-β)).2
        (by rwa [neg_neg]), h1, fun p => (key β _).2 (h2 p)⟩

/-- A surface whose first cohomology vanishes: its zero subgroup, the only one, is
Lagrangian. -/
theorem isIntegralLagrangian_of_subsingleton [Subsingleton (singularCohomologyB ℤ S.carrier ℤ 1)]
    (L : Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1)) : S.IsCupLagrangian L := by
  obtain ⟨β, hβ⟩ := (ClosedOrientedManifold.existsUnique_isCupPairing (p := 1) (q := 1) S ℤ).exists
  refine ⟨β, hβ, Subsingleton.elim _ _, fun p => isLagrangian_of_forall_mem_iff fun a => ?_⟩
  rw [Subsingleton.elim a 0]
  simp

end General

section Torus

variable {L : Submodule ℤ (singularCohomologyB ℤ (Manifold.FlatTorus 2) ℤ 1)}

/-- **The torus `ℝ² / ℤ²`**: a subgroup of its first cohomology is Lagrangian exactly when it
consists of the classes `v` with `p₁(v) p₂(w) - p₂(v) p₁(w) = 0` for all of its classes `w`,
where `p₁` and `p₂` are the periods along the two circles. -/
theorem isIntegralLagrangian_flatTorus_iff :
    flatTorus.IsCupLagrangian L ↔
      ∀ v, v ∈ L ↔ ∀ w ∈ L, periodOne ℤ v * periodTwo ℤ w - periodTwo ℤ v * periodOne ℤ w = 0 := by
  have : ConnectedSpace flatTorus.carrier := connectedSpace_two
  have hpf : flatTorus.IsCupPairing (p := 1) (q := 1) ℤ (periodForm ℤ) :=
    ClosedOrientedManifold.isCupPairing_flatTorus_periodForm ℤ
  constructor
  · intro h v
    exact IsCupLagrangian.mem_iff_of_preconnected (S := flatTorus) h hpf v
  · intro h
    exact (isIntegralLagrangian_iff_of_preconnected (S := flatTorus)).2
      ⟨periodForm ℤ, hpf, isLagrangian_of_forall_mem_iff h⟩

/-- On the torus, the Lagrangian subgroups are those which are Lagrangian for the period
form. -/
theorem isIntegralLagrangian_flatTorus_iff_periodForm :
    flatTorus.IsCupLagrangian L ↔ (periodForm ℤ).IsLagrangianB L := by
  rw [isIntegralLagrangian_flatTorus_iff]
  exact ((isAlt_periodForm ℤ).isLagrangian_iff (L := L)).symm

/-- **Primitive classes.**  The subgroup spanned by a class of the torus is Lagrangian exactly
when the class is primitive: its two periods are coprime. -/
theorem isIntegralLagrangian_flatTorus_span_singleton_iff
    (v : singularCohomologyB ℤ (Manifold.FlatTorus 2) ℤ 1) :
    flatTorus.IsCupLagrangian (Submodule.span ℤ {v}) ↔
      IsCoprime (periodOne ℤ v) (periodTwo ℤ v) :=
  isIntegralLagrangian_flatTorus_iff_periodForm.trans
    (isLagrangian_periodForm_span_singleton_iff v)

/-- **Every Lagrangian subgroup of the torus is spanned by a primitive class.** -/
theorem exists_isCoprime_of_isIntegralLagrangian_flatTorus
    (hL : flatTorus.IsCupLagrangian L) :
    ∃ v : singularCohomologyB ℤ (Manifold.FlatTorus 2) ℤ 1,
      IsCoprime (periodOne ℤ v) (periodTwo ℤ v) ∧ L = Submodule.span ℤ {v} :=
  exists_isCoprime_of_isLagrangian_periodForm (isIntegralLagrangian_flatTorus_iff_periodForm.1 hL)

/-- The classes dual to the two circles of the torus: the cup product pairing of a class `v`
with the second winding class is the period of `v` along the first circle, and its pairing with
minus the first winding class is the period of `v` along the second circle. -/
theorem flatTorus_apply_dual_circles
    {β : LinearMap.BilinForm ℤ (singularCohomologyB ℤ (Manifold.FlatTorus 2) ℤ 1)}
    (hβ : flatTorus.IsCupPairing (p := 1) (q := 1) ℤ β) :
    (∀ v, β v (windingClassTwo ℤ) = periodOne ℤ v) ∧
      ∀ v, β v (-windingClassOne ℤ) = periodTwo ℤ v := by
  obtain rfl : β = periodForm ℤ :=
    (ClosedOrientedManifold.existsUnique_isCupPairing (p := 1) (q := 1) flatTorus ℤ).unique hβ
      (ClosedOrientedManifold.isCupPairing_flatTorus_periodForm ℤ)
  refine ⟨fun v => periodForm_windingClassTwo ℤ v, fun v => ?_⟩
  rw [periodForm_apply, map_neg, map_neg, periodOne_windingClassOne, periodTwo_windingClassOne]
  ring

/-- **The example of the source**: on the torus, the subgroup `ℤ·a` spanned by the class of one
of the two circles is Lagrangian.  The class dual to the first circle is the second winding
class, and the class dual to the second circle is minus the first winding class. -/
theorem isIntegralLagrangian_flatTorus_span_windingClass :
    flatTorus.IsCupLagrangian (Submodule.span ℤ {windingClassTwo ℤ}) ∧
      flatTorus.IsCupLagrangian (Submodule.span ℤ {-windingClassOne ℤ}) := by
  refine ⟨(isIntegralLagrangian_flatTorus_span_singleton_iff _).2 ?_,
    (isIntegralLagrangian_flatTorus_span_singleton_iff _).2 ?_⟩
  · rw [periodOne_windingClassTwo, periodTwo_windingClassTwo]
    exact isCoprime_zero_left.2 isUnit_one
  · rw [map_neg, map_neg, periodOne_windingClassOne, periodTwo_windingClassOne, neg_zero]
    exact isCoprime_zero_right.2 isUnit_one.neg

/-- The subgroup spanned by the sum of the two winding classes, the diagonal, is Lagrangian. -/
theorem isIntegralLagrangian_flatTorus_span_add :
    flatTorus.IsCupLagrangian
      (Submodule.span ℤ {windingClassOne ℤ + windingClassTwo ℤ}) := by
  refine (isIntegralLagrangian_flatTorus_span_singleton_iff _).2 ?_
  rw [map_add, map_add, periodOne_windingClassOne, periodOne_windingClassTwo,
    periodTwo_windingClassOne, periodTwo_windingClassTwo, add_zero, zero_add]
  exact isCoprime_one_left

/-- **Non-examples on the torus**: the zero subgroup is not Lagrangian, the cup product pairing
vanishing on larger subgroups; the whole first cohomology is not, the pairing not vanishing on
it; and the subgroup spanned by twice the second winding class is not, although the pairing
vanishes on it and it has the rank of a Lagrangian subgroup. -/
theorem not_isIntegralLagrangian_flatTorus :
    ¬ flatTorus.IsCupLagrangian ⊥ ∧ ¬ flatTorus.IsCupLagrangian ⊤ ∧
      ¬ flatTorus.IsCupLagrangian
        (Submodule.span ℤ {windingClassTwo ℤ + windingClassTwo ℤ}) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact not_isLagrangian_periodForm_bot ℤ (isIntegralLagrangian_flatTorus_iff_periodForm.1 h)
  · exact not_isLagrangian_periodForm_top ℤ (isIntegralLagrangian_flatTorus_iff_periodForm.1 h)
  · have h2 := (isIntegralLagrangian_flatTorus_span_singleton_iff _).1 h
    rw [map_add, map_add, periodOne_windingClassTwo, periodTwo_windingClassTwo, add_zero] at h2
    have h3 := isCoprime_zero_left.1 h2
    rw [Int.isUnit_iff] at h3
    omega

end Torus

section Sphere

/-- **The sphere**: the first integral cohomology of the sphere of dimension two vanishes, and
its zero subgroup is Lagrangian. -/
theorem isIntegralLagrangian_sphere
    (L : Submodule ℤ (singularCohomologyB ℤ (ClosedOrientedManifold.sphere 2).carrier ℤ 1)) :
    (ClosedOrientedManifold.sphere 2).IsCupLagrangian L ∧ L = ⊥ := by
  have : Subsingleton (singularCohomologyB ℤ (ClosedOrientedManifold.sphere 2).carrier ℤ 1) :=
    subsingleton_singularCohomology_one_sphere ℤ ℤ le_rfl
  exact ⟨isIntegralLagrangian_of_subsingleton L, Subsingleton.elim _ _⟩

end Sphere

section TwoComponents

variable {M N : ClosedOrientedManifold 2}

/-- In a disjoint union of two connected surfaces, the summand of the component of a point of
the first piece consists of the classes which vanish on the second piece, and the summand of the
component of a point of the second piece of those which vanish on the first. -/
theorem componentClasses_sum [ConnectedSpace M.carrier] [ConnectedSpace N.carrier]
    (x : M.carrier) (y : N.carrier) :
    (M.sum N).componentClasses (Sum.inl x) =
        LinearMap.ker (singularCohomologyB.map ℤ ℤ 1
          (⟨Sum.inr, continuous_inr⟩ : C(N.carrier, (M.sum N).carrier))) ∧
      (M.sum N).componentClasses (Sum.inr y) =
        LinearMap.ker (singularCohomologyB.map ℤ ℤ 1
          (⟨Sum.inl, continuous_inl⟩ : C(M.carrier, (M.sum N).carrier))) :=
  ⟨singularCohomologyB.ker_map_val_compl_connectedComponent_inl (Y := N.carrier) ℤ ℤ 1 x,
    singularCohomologyB.ker_map_val_compl_connectedComponent_inr (X := M.carrier) ℤ ℤ 1 y⟩

/-- **Two components**, the second case of the source: the Lagrangian subgroups of a disjoint
union of two connected surfaces are the subgroups `L₁ ⊕ L₂`, consisting of the classes whose
restrictions to the two pieces lie in `L₁` and in `L₂`, for a Lagrangian subgroup `L₁` of the
first surface and a Lagrangian subgroup `L₂` of the second. -/
theorem isIntegralLagrangian_sum_iff [ConnectedSpace M.carrier] [ConnectedSpace N.carrier]
    (L : Submodule ℤ (singularCohomologyB ℤ (M.sum N).carrier ℤ 1)) :
    (M.sum N).IsCupLagrangian L ↔
      ∃ (L₁ : Submodule ℤ (singularCohomologyB ℤ M.carrier ℤ 1))
        (L₂ : Submodule ℤ (singularCohomologyB ℤ N.carrier ℤ 1)),
        M.IsCupLagrangian L₁ ∧ N.IsCupLagrangian L₂ ∧
          L = L₁.comap (singularCohomologyB.map ℤ ℤ 1
              (⟨Sum.inl, continuous_inl⟩ : C(M.carrier, (M.sum N).carrier))) ⊓
            L₂.comap (singularCohomologyB.map ℤ ℤ 1
              (⟨Sum.inr, continuous_inr⟩ : C(N.carrier, (M.sum N).carrier))) := by
  constructor
  · rintro ⟨β, hβ, h⟩
    obtain ⟨β₁, hβ₁⟩ :=
      (ClosedOrientedManifold.existsUnique_isCupPairing (p := 1) (q := 1) M ℤ).exists
    obtain ⟨β₂, hβ₂⟩ :=
      (ClosedOrientedManifold.existsUnique_isCupPairing (p := 1) (q := 1) N ℤ).exists
    obtain rfl : β = singularCohomologyB.sumForm β₁ β₂ :=
      (ClosedOrientedManifold.existsUnique_isCupPairing (p := 1) (q := 1) (M.sum N) ℤ).unique hβ
        (hβ₁.sumForm hβ₂)
    obtain ⟨L₁, L₂, hL₁, hL₂, hL⟩ :=
      (singularCohomologyB.iSup_inf_ker_and_isLagrangianB_restrict_sum_iff β₁ β₂ L).1 h
    exact ⟨L₁, L₂, isIntegralLagrangian_iff_of_preconnected.2 ⟨β₁, hβ₁, hL₁⟩,
      isIntegralLagrangian_iff_of_preconnected.2 ⟨β₂, hβ₂, hL₂⟩, hL⟩
  · rintro ⟨L₁, L₂, hL₁, hL₂, hL⟩
    obtain ⟨β₁, hβ₁, hL₁⟩ := isIntegralLagrangian_iff_of_preconnected.1 hL₁
    obtain ⟨β₂, hβ₂, hL₂⟩ := isIntegralLagrangian_iff_of_preconnected.1 hL₂
    exact ⟨singularCohomologyB.sumForm β₁ β₂, hβ₁.sumForm hβ₂,
      (singularCohomologyB.iSup_inf_ker_and_isLagrangianB_restrict_sum_iff β₁ β₂ L).2
        ⟨L₁, L₂, hL₁, hL₂, hL⟩⟩

/-- An example with two components: in the disjoint union of two tori, the classes whose
restriction to the first torus is a multiple of the class dual to the first circle and whose
restriction to the second torus is a multiple of the class dual to the second circle form a
Lagrangian subgroup. -/
theorem isIntegralLagrangian_sum_flatTorus :
    (flatTorus.sum flatTorus).IsCupLagrangian
      ((Submodule.span ℤ {windingClassTwo ℤ}).comap (singularCohomologyB.map ℤ ℤ 1
          (⟨Sum.inl, continuous_inl⟩ :
            C(Manifold.FlatTorus 2, Manifold.FlatTorus 2 ⊕ Manifold.FlatTorus 2))) ⊓
        (Submodule.span ℤ {-windingClassOne ℤ}).comap (singularCohomologyB.map ℤ ℤ 1
          (⟨Sum.inr, continuous_inr⟩ :
            C(Manifold.FlatTorus 2, Manifold.FlatTorus 2 ⊕ Manifold.FlatTorus 2)))) := by
  have : ConnectedSpace flatTorus.carrier := connectedSpace_two
  exact (isIntegralLagrangian_sum_iff (M := flatTorus) (N := flatTorus) _).2
    ⟨_, _, isIntegralLagrangian_flatTorus_span_windingClass.1,
      isIntegralLagrangian_flatTorus_span_windingClass.2, rfl⟩

/-- **Lagrangian parts are not enough.**  In the disjoint union of two tori, the subgroup of the
classes with the same second period on the two tori is not Lagrangian: its parts in the summands
of the two components are Lagrangian there, but it is not the sum of its parts. -/
theorem not_isIntegralLagrangian_sum_flatTorus_ker_periodTwo_sub :
    ¬ (flatTorus.sum flatTorus).IsCupLagrangian
      (LinearMap.ker
        (periodTwo ℤ ∘ₗ singularCohomologyB.map ℤ ℤ 1 (⟨Sum.inl, continuous_inl⟩ :
            C(Manifold.FlatTorus 2, Manifold.FlatTorus 2 ⊕ Manifold.FlatTorus 2)) -
          periodTwo ℤ ∘ₗ singularCohomologyB.map ℤ ℤ 1 (⟨Sum.inr, continuous_inr⟩ :
            C(Manifold.FlatTorus 2, Manifold.FlatTorus 2 ⊕ Manifold.FlatTorus 2)))) := by
  have : ConnectedSpace flatTorus.carrier := connectedSpace_two
  intro h
  obtain ⟨L₁, L₂, -, -, hL⟩ :=
    (isIntegralLagrangian_sum_iff (M := flatTorus) (N := flatTorus) _).1 h
  exact ker_periodTwo_sub_ne_comap_inf_comap L₁ L₂ hL

/-- The parts of the subgroup of the last test are Lagrangian: for the cup product pairing of
the disjoint union of two tori, the part of the subgroup of the classes with the same second
period on the two tori in the summand of each component is Lagrangian there. -/
theorem isLagrangianB_restrict_componentClasses_ker_periodTwo_sub
    {β : LinearMap.BilinForm ℤ (singularCohomologyB ℤ (flatTorus.sum flatTorus).carrier ℤ 1)}
    (hβ : (flatTorus.sum flatTorus).IsCupPairing (p := 1) (q := 1) ℤ β)
    (p : (flatTorus.sum flatTorus).carrier) :
    (β.restrict ((flatTorus.sum flatTorus).componentClasses p)).IsLagrangianB
      ((LinearMap.ker
        (periodTwo ℤ ∘ₗ singularCohomologyB.map ℤ ℤ 1 (⟨Sum.inl, continuous_inl⟩ :
            C(Manifold.FlatTorus 2, Manifold.FlatTorus 2 ⊕ Manifold.FlatTorus 2)) -
          periodTwo ℤ ∘ₗ singularCohomologyB.map ℤ ℤ 1 (⟨Sum.inr, continuous_inr⟩ :
            C(Manifold.FlatTorus 2, Manifold.FlatTorus 2 ⊕ Manifold.FlatTorus 2)))).comap
        ((flatTorus.sum flatTorus).componentClasses p).subtype) := by
  obtain rfl : β = singularCohomologyB.sumForm (periodForm ℤ) (periodForm ℤ) :=
    (ClosedOrientedManifold.existsUnique_isCupPairing (p := 1) (q := 1)
      (flatTorus.sum flatTorus) ℤ).unique hβ
      (ClosedOrientedManifold.IsCupPairing.sumForm (M := flatTorus) (N := flatTorus)
        (ClosedOrientedManifold.isCupPairing_flatTorus_periodForm ℤ)
        (ClosedOrientedManifold.isCupPairing_flatTorus_periodForm ℤ))
  exact isLagrangianB_restrict_comap_ker_periodTwo_sub p

/-- **Maximal isotropic is not enough.**  In the disjoint union of two tori, the subgroup of the
classes with the same first period and opposite second periods on the two tori is maximal among
the subgroups on which the cup product pairing vanishes, but it is not Lagrangian: its parts in
the summands of the two components are zero. -/
theorem not_isIntegralLagrangian_sum_flatTorus_ker_inf_ker :
    ¬ (flatTorus.sum flatTorus).IsCupLagrangian
      (LinearMap.ker
          (periodOne ℤ ∘ₗ singularCohomologyB.map ℤ ℤ 1 (⟨Sum.inl, continuous_inl⟩ :
              C(Manifold.FlatTorus 2, Manifold.FlatTorus 2 ⊕ Manifold.FlatTorus 2)) -
            periodOne ℤ ∘ₗ singularCohomologyB.map ℤ ℤ 1 (⟨Sum.inr, continuous_inr⟩ :
              C(Manifold.FlatTorus 2, Manifold.FlatTorus 2 ⊕ Manifold.FlatTorus 2))) ⊓
        LinearMap.ker
          (periodTwo ℤ ∘ₗ singularCohomologyB.map ℤ ℤ 1 (⟨Sum.inl, continuous_inl⟩ :
              C(Manifold.FlatTorus 2, Manifold.FlatTorus 2 ⊕ Manifold.FlatTorus 2)) +
            periodTwo ℤ ∘ₗ singularCohomologyB.map ℤ ℤ 1 (⟨Sum.inr, continuous_inr⟩ :
              C(Manifold.FlatTorus 2, Manifold.FlatTorus 2 ⊕ Manifold.FlatTorus 2)))) := by
  have : ConnectedSpace flatTorus.carrier := connectedSpace_two
  intro h
  obtain ⟨L₁, L₂, -, -, hL⟩ :=
    (isIntegralLagrangian_sum_iff (M := flatTorus) (N := flatTorus) _).1 h
  exact ker_inf_ker_ne_comap_inf_comap L₁ L₂ hL

/-- The subgroup of the last test is maximal among the subgroups on which the intersection
pairing of the disjoint union of two tori vanishes. -/
theorem isLagrangianB_sum_flatTorus_ker_inf_ker :
    ∃ β : LinearMap.BilinForm ℤ (singularCohomologyB ℤ (flatTorus.sum flatTorus).carrier ℤ 1),
      (flatTorus.sum flatTorus).IsCupPairing (p := 1) (q := 1) ℤ β ∧ β.IsLagrangianB
      (LinearMap.ker
          (periodOne ℤ ∘ₗ singularCohomologyB.map ℤ ℤ 1 (⟨Sum.inl, continuous_inl⟩ :
              C(Manifold.FlatTorus 2, Manifold.FlatTorus 2 ⊕ Manifold.FlatTorus 2)) -
            periodOne ℤ ∘ₗ singularCohomologyB.map ℤ ℤ 1 (⟨Sum.inr, continuous_inr⟩ :
              C(Manifold.FlatTorus 2, Manifold.FlatTorus 2 ⊕ Manifold.FlatTorus 2))) ⊓
        LinearMap.ker
          (periodTwo ℤ ∘ₗ singularCohomologyB.map ℤ ℤ 1 (⟨Sum.inl, continuous_inl⟩ :
              C(Manifold.FlatTorus 2, Manifold.FlatTorus 2 ⊕ Manifold.FlatTorus 2)) +
            periodTwo ℤ ∘ₗ singularCohomologyB.map ℤ ℤ 1 (⟨Sum.inr, continuous_inr⟩ :
              C(Manifold.FlatTorus 2, Manifold.FlatTorus 2 ⊕ Manifold.FlatTorus 2)))) :=
  ⟨singularCohomologyB.sumForm (periodForm ℤ) (periodForm ℤ),
    ClosedOrientedManifold.IsCupPairing.sumForm (M := flatTorus) (N := flatTorus)
      (ClosedOrientedManifold.isCupPairing_flatTorus_periodForm ℤ)
      (ClosedOrientedManifold.isCupPairing_flatTorus_periodForm ℤ),
    isLagrangian_sumForm_periodForm_ker_inf_ker⟩

end TwoComponents

section Homology

open CategoryTheory

variable {S : ClosedOrientedManifold 2}
  {Λ : Submodule ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S.carrier))}
  {L : Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1)}

/-- The Poincaré duals of the classes of a subgroup `L` of the first cohomology form the image
of `L` under the Poincaré duality map. -/
theorem exists_isPoincareDual_iff_mem_map
    (L : Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1))
    (c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S.carrier)) :
    (∃ a ∈ L, S.IsPoincareDual (q := 1) (p := 1) a c) ↔
      c ∈ L.map (S.poincareDualMap (q := 1) (p := 1)) := by
  rw [Submodule.mem_map]
  exact exists_congr fun a =>
    and_congr Iff.rfl ClosedOrientedManifold.isPoincareDual_iff_poincareDualMap_eq

/-- **Homology and cohomology.**  A subgroup of the first homology is a Lagrangian subspace
exactly when it is the image, under the Poincaré duality map, of a subgroup of the first
cohomology which is Lagrangian for the cup product pairing, component by component. -/
theorem isHomologyLagrangian_iff_exists_map :
    S.IsHomologyLagrangian Λ ↔
      ∃ L : Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1),
        S.IsCupLagrangian L ∧ Λ = L.map (S.poincareDualMap (q := 1) (p := 1)) := by
  refine exists_congr fun L => and_congr Iff.rfl ⟨fun h => ?_, fun h c => ?_⟩
  · exact Submodule.ext fun c => (h c).trans (exists_isPoincareDual_iff_mem_map L c)
  · rw [h]
    exact (exists_isPoincareDual_iff_mem_map L c).symm

/-- **The pairing of the whole surface.**  Let `β` be the cup product pairing of the surface `S`.
The Lagrangian subspaces of the first homology are the images, under the Poincaré duality map, of
the subgroups of the first cohomology which are Lagrangian for `β`, the pairing of the whole
surface, and which are the sum of their parts in the summands of the components. -/
theorem isHomologyLagrangian_iff_exists_isLagrangianB
    {β : LinearMap.BilinForm ℤ (singularCohomologyB ℤ S.carrier ℤ 1)}
    (hβ : S.IsCupPairing (p := 1) (q := 1) ℤ β) :
    S.IsHomologyLagrangian Λ ↔
      ∃ L : Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1),
        (β.IsLagrangianB L ∧ L = ⨆ p, L ⊓ S.componentClasses p) ∧
          Λ = L.map (S.poincareDualMap (q := 1) (p := 1)) :=
  isHomologyLagrangian_iff_exists_map.trans (exists_congr fun L =>
    and_congr (ClosedOrientedManifold.isCupLagrangian_iff_isLagrangianB hβ L) Iff.rfl)

/-- Where the Poincaré duality map is injective, as it is on the torus and on the disjoint
union of two tori, the image of a subgroup `L` of the first cohomology is a Lagrangian subspace
of the first homology exactly when `L` is Lagrangian for the cup product pairing. -/
theorem isHomologyLagrangian_map_iff
    (hinj : Function.Injective (S.poincareDualMap (q := 1) (p := 1)))
    (L : Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1)) :
    S.IsHomologyLagrangian (L.map (S.poincareDualMap (q := 1) (p := 1))) ↔
      S.IsCupLagrangian L := by
  refine ⟨fun h => ?_, fun h => isHomologyLagrangian_iff_exists_map.2 ⟨L, h, rfl⟩⟩
  obtain ⟨L', hL', h'⟩ := isHomologyLagrangian_iff_exists_map.1 h
  rwa [Submodule.map_injective_of_injective hinj h']

/-- **The intersection pairing vanishes on a Lagrangian subspace**: two classes of a Lagrangian
subspace of the first homology of a connected closed oriented surface have the intersection
number zero. -/
theorem IsHomologyLagrangian.apply_eq_zero [PreconnectedSpace S.carrier]
    (h : S.IsHomologyLagrangian Λ)
    {ω : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S.carrier))}
    (hω : S.IsIntersectionPairing ω) : ∀ c ∈ Λ, ∀ d ∈ Λ, ω c d = 0 := by
  intro c hc d hd
  obtain ⟨L, hL, hΛ⟩ := h
  obtain ⟨a, ha, hac⟩ := (hΛ c).1 hc
  obtain ⟨b, hb, hbd⟩ := (hΛ d).1 hd
  obtain ⟨β, hβ, hlag⟩ := isIntegralLagrangian_iff_of_preconnected.1 hL
  rw [SurfaceIntersectionPairingSanity.apply_eq_cupPairing S ω β a b c d hω hβ hac hbd]
  exact hlag.1 a ha b hb

/-- **Connected surfaces**, the first case of the source: on a connected closed oriented
surface whose Poincaré duality map in degree one is bijective, as it is on the torus, a subgroup
of the first homology is a Lagrangian subspace exactly when it is maximal among the subgroups on
which the intersection pairing vanishes. -/
theorem isHomologyLagrangian_iff_of_bijective [PreconnectedSpace S.carrier]
    (hbij : Function.Bijective (S.poincareDualMap (q := 1) (p := 1))) :
    S.IsHomologyLagrangian Λ ↔
      ∃ ω : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S.carrier)),
        S.IsIntersectionPairing ω ∧ ω.IsLagrangianB Λ := by
  obtain ⟨β, hβ⟩ :=
    (ClosedOrientedManifold.existsUnique_isCupPairing (p := 1) (q := 1) S ℤ).exists
  let e := LinearEquiv.ofBijective (S.poincareDualMap (q := 1) (p := 1)) hbij
  have hcoe : (e : singularCohomologyB ℤ S.carrier ℤ 1 →ₗ[ℤ] _) =
      S.poincareDualMap (q := 1) (p := 1) := LinearMap.ext fun _ => rfl
  have hdual : ∀ c, S.IsPoincareDual (q := 1) (p := 1) (e.symm c) c := fun c =>
    ClosedOrientedManifold.isPoincareDual_iff_poincareDualMap_eq.2 (e.apply_symm_apply c)
  let ω₀ : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S.carrier)) :=
    β.compl₁₂ (e.symm : _ →ₗ[ℤ] singularCohomologyB ℤ S.carrier ℤ 1)
      (e.symm : _ →ₗ[ℤ] singularCohomologyB ℤ S.carrier ℤ 1)
  have hω₀ : S.IsIntersectionPairing ω₀ :=
    ⟨β, hβ, fun c d => ⟨e.symm c, e.symm d, hdual c, hdual d, rfl⟩⟩
  have hiso : ∀ a b, ω₀ (e a) (e b) = β a b := fun a b => by
    change β (e.symm (e a)) (e.symm (e b)) = β a b
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  have key : S.IsHomologyLagrangian Λ ↔ ω₀.IsLagrangianB Λ := by
    rw [isHomologyLagrangian_iff_exists_map, ← hcoe]
    constructor
    · rintro ⟨L, hL, rfl⟩
      obtain ⟨β', hβ', hL'⟩ := isIntegralLagrangian_iff_of_preconnected.1 hL
      obtain rfl : β' = β :=
        (ClosedOrientedManifold.existsUnique_isCupPairing (p := 1) (q := 1) S ℤ).unique hβ' hβ
      exact (LinearMap.BilinForm.isLagrangianB_map_equiv_iff e hiso L).2 hL'
    · intro h
      have hmap : (Λ.map (e.symm : _ →ₗ[ℤ] singularCohomologyB ℤ S.carrier ℤ 1)).map
          (e : singularCohomologyB ℤ S.carrier ℤ 1 →ₗ[ℤ] _) = Λ := by
        ext c
        constructor
        · rintro ⟨a, ⟨c', hc', rfl⟩, rfl⟩
          simpa using hc'
        · intro hc
          exact ⟨e.symm c, ⟨c, hc, rfl⟩, e.apply_symm_apply c⟩
      refine ⟨Λ.map (e.symm : _ →ₗ[ℤ] singularCohomologyB ℤ S.carrier ℤ 1), ?_, hmap.symm⟩
      refine isIntegralLagrangian_iff_of_preconnected.2 ⟨β, hβ, ?_⟩
      rw [← LinearMap.BilinForm.isLagrangianB_map_equiv_iff e hiso, hmap]
      exact h
  rw [key]
  constructor
  · exact fun h => ⟨ω₀, hω₀, h⟩
  · rintro ⟨ω, hω, h⟩
    rwa [SurfaceIntersectionPairingSanity.eq_of_isIntersectionPairing S ω ω₀ hω hω₀] at h

/-- The orientation does not matter: the surface with the opposite orientation has the same
Lagrangian subspaces of the first homology. -/
theorem isHomologyLagrangian_reverse_iff
    (Λ : Submodule ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S.carrier))) :
    S.reverse.IsHomologyLagrangian Λ ↔ S.IsHomologyLagrangian Λ := by
  constructor
  · rintro ⟨L, hL, h⟩
    refine ⟨L, (isIntegralLagrangian_reverse_iff (S := S) L).1 hL, fun c => (h c).trans ?_⟩
    constructor
    · rintro ⟨a, ha, hac⟩
      exact ⟨-a, L.neg_mem ha, ClosedOrientedManifold.IsPoincareDual.neg_of_reverse hac⟩
    · rintro ⟨a, ha, hac⟩
      exact ⟨-a, L.neg_mem ha, ClosedOrientedManifold.IsPoincareDual.reverse_neg hac⟩
  · rintro ⟨L, hL, h⟩
    refine ⟨L, (isIntegralLagrangian_reverse_iff (S := S) L).2 hL, fun c => (h c).trans ?_⟩
    constructor
    · rintro ⟨a, ha, hac⟩
      exact ⟨-a, L.neg_mem ha, ClosedOrientedManifold.IsPoincareDual.reverse_neg hac⟩
    · rintro ⟨a, ha, hac⟩
      exact ⟨-a, L.neg_mem ha, ClosedOrientedManifold.IsPoincareDual.neg_of_reverse hac⟩

end Homology

section HomologyTorus

open CategoryTheory

variable {Λ : Submodule ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Manifold.FlatTorus 2)))}

/-- **The torus `ℝ² / ℤ²`**, as in the first case of the source: a subgroup of its first
homology is a Lagrangian subspace exactly when it is maximal among the subgroups on which the
intersection pairing of the torus vanishes. -/
theorem isHomologyLagrangian_flatTorus_iff :
    flatTorus.IsHomologyLagrangian Λ ↔
      ∃ ω : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Manifold.FlatTorus 2))),
        flatTorus.IsIntersectionPairing ω ∧ ω.IsLagrangianB Λ :=
  haveI : ConnectedSpace flatTorus.carrier := connectedSpace_two
  isHomologyLagrangian_iff_of_bijective (S := flatTorus) dualMap_bijective

/-- On the torus, the Lagrangian subspaces of the first homology are the subgroups which are
Lagrangian for the form of the intersection numbers, for which the two circles, in this order,
have the intersection number `1`. -/
theorem isHomologyLagrangian_flatTorus_iff_homologyForm :
    flatTorus.IsHomologyLagrangian Λ ↔ homologyForm.IsLagrangianB Λ := by
  rw [isHomologyLagrangian_flatTorus_iff]
  constructor
  · rintro ⟨ω, hω, h⟩
    rwa [(SurfaceIntersectionPairingSanity.isIntersectionPairing_flatTorus_iff ω).1 hω] at h
  · exact fun h => ⟨homologyForm,
      SurfaceIntersectionPairingSanity.isIntersectionPairing_flatTorus_homologyForm, h⟩

/-- **The two sides of Poincaré duality on the torus.**  A subgroup of the first cohomology of
the torus is Lagrangian for the cup product pairing exactly when the Poincaré duals of its
classes form a subgroup of the first homology which is maximal among the subgroups on which the
intersection pairing vanishes. -/
theorem isIntegralLagrangian_flatTorus_iff_map_dualEquiv
    (L : Submodule ℤ (singularCohomologyB ℤ (Manifold.FlatTorus 2) ℤ 1)) :
    flatTorus.IsCupLagrangian L ↔
      ∃ ω : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Manifold.FlatTorus 2))),
        flatTorus.IsIntersectionPairing ω ∧ ω.IsLagrangianB
          (L.map (dualEquiv : singularCohomologyB ℤ (Manifold.FlatTorus 2) ℤ 1 →ₗ[ℤ] _)) :=
  isIntegralLagrangian_flatTorus_iff_periodForm.trans
    ((isLagrangianB_homologyForm_map_dualEquiv_iff (L := L)).symm.trans
      (isHomologyLagrangian_flatTorus_iff_homologyForm.symm.trans
        isHomologyLagrangian_flatTorus_iff))

/-- The class `m a + n b` of the first homology of the torus, for the classes `a` and `b` of
the two circles, is the Poincaré dual of `m` times the second winding class minus `n` times the
first. -/
theorem dualEquiv_smul_sub_smul (m n : ℤ) :
    dualEquiv (m • windingClassTwo ℤ - n • windingClassOne ℤ) = m • circleOne + n • circleTwo := by
  rw [dualEquiv_apply, LinearMap.map_sub, map_zsmul, map_zsmul, dualMap_windingClassTwo,
    dualMap_windingClassOne, zsmul_neg, sub_neg_eq_add]

/-- **Primitive classes.**  The subgroup of the first homology of the torus spanned by the class
`m a + n b`, for the classes `a` and `b` of the two circles, is a Lagrangian subspace exactly
when `m` and `n` are coprime. -/
theorem isHomologyLagrangian_flatTorus_span_singleton_iff (m n : ℤ) :
    flatTorus.IsHomologyLagrangian (Submodule.span ℤ {m • circleOne + n • circleTwo}) ↔
      IsCoprime m n := by
  have hspan : Submodule.span ℤ {m • circleOne + n • circleTwo} =
      (Submodule.span ℤ {m • windingClassTwo ℤ - n • windingClassOne ℤ}).map
        (dualEquiv : singularCohomologyB ℤ (Manifold.FlatTorus 2) ℤ 1 →ₗ[ℤ] _) := by
    rw [Submodule.map_span, Set.image_singleton]
    exact congrArg (fun x => Submodule.span ℤ {x}) (dualEquiv_smul_sub_smul m n).symm
  have key : homologyForm.IsLagrangianB (Submodule.span ℤ {m • circleOne + n • circleTwo}) ↔
      IsCoprime m n := by
    rw [hspan, isLagrangianB_homologyForm_map_dualEquiv_iff,
      isLagrangian_periodForm_span_singleton_iff]
    simp only [map_sub, map_zsmul, periodOne_windingClassTwo, periodOne_windingClassOne,
      periodTwo_windingClassTwo, periodTwo_windingClassOne, smul_eq_mul, mul_zero, mul_one,
      zero_sub, sub_zero]
    rw [IsCoprime.neg_left_iff]
    exact isCoprime_comm
  exact isHomologyLagrangian_flatTorus_iff_homologyForm.trans key

/-- **The example of the source**: on the torus, the subgroup `ℤ·a` spanned by the class of one
of the two circles is a Lagrangian subspace of the first homology. -/
theorem isHomologyLagrangian_flatTorus_span_circle :
    flatTorus.IsHomologyLagrangian (Submodule.span ℤ {circleOne}) ∧
      flatTorus.IsHomologyLagrangian (Submodule.span ℤ {circleTwo}) := by
  have h1 := (isHomologyLagrangian_flatTorus_span_singleton_iff 1 0).2 isCoprime_one_left
  have h2 := (isHomologyLagrangian_flatTorus_span_singleton_iff 0 1).2 isCoprime_one_right
  rw [one_smul, zero_smul, add_zero] at h1
  rw [one_smul, zero_smul, zero_add] at h2
  exact ⟨h1, h2⟩

/-- The subgroup spanned by the sum of the classes of the two circles, the diagonal, is a
Lagrangian subspace, and so is the subgroup spanned by `2 a + 3 b`. -/
theorem isHomologyLagrangian_flatTorus_span_add :
    flatTorus.IsHomologyLagrangian (Submodule.span ℤ {circleOne + circleTwo}) ∧
      flatTorus.IsHomologyLagrangian
        (Submodule.span ℤ {(2 : ℤ) • circleOne + (3 : ℤ) • circleTwo}) := by
  have h1 := (isHomologyLagrangian_flatTorus_span_singleton_iff 1 1).2 isCoprime_one_left
  rw [one_smul, one_smul] at h1
  exact ⟨h1, (isHomologyLagrangian_flatTorus_span_singleton_iff 2 3).2 ⟨-1, 1, by norm_num⟩⟩

/-- **Non-examples on the torus**: the zero subgroup of the first homology is not a Lagrangian
subspace, the intersection pairing vanishing on larger subgroups; the whole first homology is
not, the two circles having the intersection number `1`; and the subgroup spanned by twice the
class of the first circle is not, although the intersection pairing vanishes on it and it has
the rank of a Lagrangian subspace. -/
theorem not_isHomologyLagrangian_flatTorus :
    ¬ flatTorus.IsHomologyLagrangian ⊥ ∧ ¬ flatTorus.IsHomologyLagrangian ⊤ ∧
      ¬ flatTorus.IsHomologyLagrangian (Submodule.span ℤ {circleOne + circleOne}) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h1 := isHomologyLagrangian_flatTorus_iff_homologyForm.1 h
    have h2 : Submodule.span ℤ {circleOne} ≤ ⊥ := h1.2 _ bot_le
      (isHomologyLagrangian_flatTorus_iff_homologyForm.1
        isHomologyLagrangian_flatTorus_span_circle.1).1
    have h3 : circleOne = 0 := by simpa using h2 (Submodule.mem_span_singleton_self circleOne)
    have h4 := homologyForm_circleOne_circleTwo
    rw [h3, map_zero, LinearMap.zero_apply] at h4
    exact zero_ne_one h4
  · have h1 := (isHomologyLagrangian_flatTorus_iff_homologyForm.1 h).1 circleOne
      (Submodule.mem_top (x := circleOne)) circleTwo (Submodule.mem_top (x := circleTwo))
    rw [homologyForm_circleOne_circleTwo] at h1
    exact one_ne_zero h1
  · have h1 : Submodule.span ℤ {circleOne + circleOne} =
        Submodule.span ℤ {(2 : ℤ) • circleOne + (0 : ℤ) • circleTwo} := by
      rw [zero_zsmul, add_zero, two_zsmul]
    obtain ⟨u, v, huv⟩ := (isHomologyLagrangian_flatTorus_span_singleton_iff 2 0).1 (h1 ▸ h)
    omega

end HomologyTorus

section HomologySphere

open CategoryTheory

/-- **The sphere**: the only Lagrangian subspace of the first homology of the sphere of
dimension two is the zero subgroup. -/
theorem isHomologyLagrangian_sphere_iff
    (Λ : Submodule ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (ClosedOrientedManifold.sphere 2).carrier))) :
    (ClosedOrientedManifold.sphere 2).IsHomologyLagrangian Λ ↔ Λ = ⊥ := by
  have hsub : Subsingleton
      (singularCohomologyB ℤ (ClosedOrientedManifold.sphere 2).carrier ℤ 1) :=
    subsingleton_singularCohomology_one_sphere ℤ ℤ le_rfl
  have key : ∀ (L : Submodule ℤ
      (singularCohomologyB ℤ (ClosedOrientedManifold.sphere 2).carrier ℤ 1)) c,
      (∃ a ∈ L, (ClosedOrientedManifold.sphere 2).IsPoincareDual (q := 1) (p := 1) a c) ↔
        c = 0 := by
    intro L c
    constructor
    · rintro ⟨a, -, hac⟩
      rw [Subsingleton.elim a 0] at hac
      exact hac.eq (ClosedOrientedManifold.isPoincareDual_zero _)
    · rintro rfl
      exact ⟨0, L.zero_mem, ClosedOrientedManifold.isPoincareDual_zero _⟩
  constructor
  · rintro ⟨L, -, h⟩
    exact Submodule.ext fun c => ((h c).trans (key L c)).trans (Submodule.mem_bot ℤ).symm
  · rintro rfl
    exact ⟨⊥, isIntegralLagrangian_of_subsingleton ⊥, fun c =>
      (Submodule.mem_bot ℤ).trans (key ⊥ c).symm⟩

end HomologySphere

section HomologyTwoComponents

open CategoryTheory

variable {M N : ClosedOrientedManifold 2}

/-- **Two components**, the second case of the source: the Lagrangian subspaces of the first
homology of a disjoint union of two connected surfaces are the subgroups of the Poincaré duals
of the classes whose restrictions to the two pieces lie in `L₁` and in `L₂`, for subgroups `L₁`
and `L₂` of the first cohomologies of the two pieces which are maximal among the subgroups on
which the cup product pairing vanishes. -/
theorem isHomologyLagrangian_sum_iff [ConnectedSpace M.carrier] [ConnectedSpace N.carrier]
    (Λ : Submodule ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (M.sum N).carrier))) :
    (M.sum N).IsHomologyLagrangian Λ ↔
      ∃ (L₁ : Submodule ℤ (singularCohomologyB ℤ M.carrier ℤ 1))
        (L₂ : Submodule ℤ (singularCohomologyB ℤ N.carrier ℤ 1)),
        M.IsCupLagrangian L₁ ∧ N.IsCupLagrangian L₂ ∧
          Λ = (L₁.comap (singularCohomologyB.map ℤ ℤ 1
              (⟨Sum.inl, continuous_inl⟩ : C(M.carrier, (M.sum N).carrier))) ⊓
            L₂.comap (singularCohomologyB.map ℤ ℤ 1
              (⟨Sum.inr, continuous_inr⟩ : C(N.carrier, (M.sum N).carrier)))).map
            ((M.sum N).poincareDualMap (q := 1) (p := 1)) := by
  rw [isHomologyLagrangian_iff_exists_map]
  constructor
  · rintro ⟨L, hL, rfl⟩
    obtain ⟨L₁, L₂, h₁, h₂, rfl⟩ := (isIntegralLagrangian_sum_iff L).1 hL
    exact ⟨L₁, L₂, h₁, h₂, rfl⟩
  · rintro ⟨L₁, L₂, h₁, h₂, rfl⟩
    exact ⟨_, (isIntegralLagrangian_sum_iff _).2 ⟨L₁, L₂, h₁, h₂, rfl⟩, rfl⟩

/-- An example with two components: in the disjoint union of two tori, the Poincaré duals of
the classes whose restriction to the first torus is a multiple of the class dual to the first
circle and whose restriction to the second torus is a multiple of the class dual to the second
circle form a Lagrangian subspace of the first homology. -/
theorem isHomologyLagrangian_sum_flatTorus :
    (flatTorus.sum flatTorus).IsHomologyLagrangian
      (((Submodule.span ℤ {windingClassTwo ℤ}).comap (singularCohomologyB.map ℤ ℤ 1
          (⟨Sum.inl, continuous_inl⟩ :
            C(Manifold.FlatTorus 2, Manifold.FlatTorus 2 ⊕ Manifold.FlatTorus 2))) ⊓
        (Submodule.span ℤ {-windingClassOne ℤ}).comap (singularCohomologyB.map ℤ ℤ 1
          (⟨Sum.inr, continuous_inr⟩ :
            C(Manifold.FlatTorus 2, Manifold.FlatTorus 2 ⊕ Manifold.FlatTorus 2)))).map
        ((flatTorus.sum flatTorus).poincareDualMap (q := 1) (p := 1))) :=
  isHomologyLagrangian_iff_exists_map.2 ⟨_, isIntegralLagrangian_sum_flatTorus, rfl⟩

/-- **Lagrangian parts are not enough.**  In the disjoint union of two tori, the Poincaré duals
of the classes with the same second period on the two tori do not form a Lagrangian subspace of
the first homology: the parts of this subgroup in the summands of the two components are
Lagrangian there, but it is not the sum of its parts. -/
theorem not_isHomologyLagrangian_sum_flatTorus_ker_periodTwo_sub :
    ¬ (flatTorus.sum flatTorus).IsHomologyLagrangian
      ((LinearMap.ker
        (periodTwo ℤ ∘ₗ singularCohomologyB.map ℤ ℤ 1 (⟨Sum.inl, continuous_inl⟩ :
            C(Manifold.FlatTorus 2, Manifold.FlatTorus 2 ⊕ Manifold.FlatTorus 2)) -
          periodTwo ℤ ∘ₗ singularCohomologyB.map ℤ ℤ 1 (⟨Sum.inr, continuous_inr⟩ :
            C(Manifold.FlatTorus 2, Manifold.FlatTorus 2 ⊕ Manifold.FlatTorus 2)))).map
        ((flatTorus.sum flatTorus).poincareDualMap (q := 1) (p := 1))) := fun h =>
  not_isIntegralLagrangian_sum_flatTorus_ker_periodTwo_sub
    ((isHomologyLagrangian_map_iff
      ClosedOrientedManifold.poincareDualMap_sum_flatTorus_injective _).1 h)

/-- **Maximal isotropic is not enough.**  In the disjoint union of two tori, the Poincaré duals
of the classes with the same first period and opposite second periods on the two tori do not
form a Lagrangian subspace of the first homology, although this subgroup of the first
cohomology is maximal among the subgroups on which the cup product pairing vanishes: its parts
in the summands of the two components are zero. -/
theorem not_isHomologyLagrangian_sum_flatTorus_ker_inf_ker :
    ¬ (flatTorus.sum flatTorus).IsHomologyLagrangian
      ((LinearMap.ker
          (periodOne ℤ ∘ₗ singularCohomologyB.map ℤ ℤ 1 (⟨Sum.inl, continuous_inl⟩ :
              C(Manifold.FlatTorus 2, Manifold.FlatTorus 2 ⊕ Manifold.FlatTorus 2)) -
            periodOne ℤ ∘ₗ singularCohomologyB.map ℤ ℤ 1 (⟨Sum.inr, continuous_inr⟩ :
              C(Manifold.FlatTorus 2, Manifold.FlatTorus 2 ⊕ Manifold.FlatTorus 2))) ⊓
        LinearMap.ker
          (periodTwo ℤ ∘ₗ singularCohomologyB.map ℤ ℤ 1 (⟨Sum.inl, continuous_inl⟩ :
              C(Manifold.FlatTorus 2, Manifold.FlatTorus 2 ⊕ Manifold.FlatTorus 2)) +
            periodTwo ℤ ∘ₗ singularCohomologyB.map ℤ ℤ 1 (⟨Sum.inr, continuous_inr⟩ :
              C(Manifold.FlatTorus 2, Manifold.FlatTorus 2 ⊕ Manifold.FlatTorus 2)))).map
        ((flatTorus.sum flatTorus).poincareDualMap (q := 1) (p := 1))) := fun h =>
  not_isIntegralLagrangian_sum_flatTorus_ker_inf_ker
    ((isHomologyLagrangian_map_iff
      ClosedOrientedManifold.poincareDualMap_sum_flatTorus_injective _).1 h)

end HomologyTwoComponents

end BordismB.IntegralLagrangianSanity
