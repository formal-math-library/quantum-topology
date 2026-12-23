/-
Tests for the disjoint union of marked surfaces and of their morphisms.
-/
import Canon.Bordism.MarkedSurfaceUnion
import Canon.Bordism.MarkedSurface.Sanity
import Canon.Lemmas.Bordism.MarkedTorusComp
import Canon.Lemmas.FurtherNotions.MarkedUnion.Composition

/-!
# Tests for the disjoint union of marked surfaces and of their morphisms

* The surface of the union is the disjoint union of the two surfaces, and the inclusions of the
  two surfaces preserve orientation.
* The marked points of the union are the marked points of the two surfaces: a point of the first
  surface is marked in the union exactly when it is marked in the first surface, likewise for
  the second, and the numbers of marked points add up.  The first surface is the first summand.
* The tangent ray of the union at a marked point of one of the surfaces is the image of the ray
  of that surface under the differential of the inclusion, which is the identity.
* The subgroup of the union is the direct sum `L₁ ⊕ L₂`: its restrictions to the two surfaces
  are `L₁` and `L₂`, it is the direct sum of its parts on the two surfaces, and for connected
  surfaces it is the only Lagrangian subgroup of the union with these restrictions.
* The example of the source: the union of two marked tori.
* The union of the morphisms `(f₁, s₁)` and `(f₂, s₂)` is the class of the diffeomorphisms
  acting as `f₁` on the first surface and as `f₂` on the second, with the integer `s₁ + s₂`;
  every diffeomorphism of this class carries each of the two surfaces into itself, and the same
  class with another integer is not the union.
* The union is compatible with the structure of the morphisms: the identities go to the
  identity, inverses to inverses, and the union of two composites is the composite of the unions,
  integers included.
* On two tori: the union of the Dehn twist of the first with the integer `1` and the identity
  of the second with the integer `2` twists the first torus and has the integer `3`; the union
  of the identity morphisms is the identity morphism of the union of the two marked tori, which
  has the two origins as its marked points, the ray of `∂/∂x` at both, and the subgroup
  `ℤ a ⊕ ℤ b`.
-/

namespace BordismB.MarkedSurfaceUnionSanity

open AlgebraicTopology Manifold.FlatTorus MarkedSurfaceSanity BordismB.MarkedSurface
open scoped Manifold ContDiff

section Points

/-- The surface of the union is the disjoint union of the two surfaces, the first surface
first. -/
theorem surface_sum (S T : MarkedSurface) : (S.union T).surface = S.surface.sum T.surface :=
  rfl

/-- The union is oriented by the orientations of the two surfaces: the inclusions of the two
surfaces preserve orientation, and at no point does the inclusion of the first surface carry
the orientation of the first surface to the opposite of the orientation of the union. -/
theorem preserves_inl_inr_sum (S T : MarkedSurface) :
    S.surface.orientation.Preserves (S.union T).surface.orientation Sum.inl ∧
      T.surface.orientation.Preserves (S.union T).surface.orientation Sum.inr ∧
      ∀ a : S.surface.carrier,
        ¬ S.surface.orientation.PreservesAt (-(S.union T).surface.orientation) Sum.inl a :=
  ⟨Manifold.Orientation.preserves_inl _ _, Manifold.Orientation.preserves_inr _ _,
    fun a => (Manifold.Orientation.preserves_inl _ _ a).not_neg⟩

/-- A point of the first surface is marked in the union exactly when it is marked in the first
surface. -/
theorem inl_mem_points_sum (S T : MarkedSurface) (a : S.surface.carrier) :
    (Sum.inl a : (S.union T).surface.carrier) ∈ (S.union T).points ↔ a ∈ S.points :=
  Finset.inl_mem_disjSum

/-- A point of the second surface is marked in the union exactly when it is marked in the second
surface. -/
theorem inr_mem_points_sum (S T : MarkedSurface) (b : T.surface.carrier) :
    (Sum.inr b : (S.union T).surface.carrier) ∈ (S.union T).points ↔ b ∈ T.points :=
  Finset.inr_mem_disjSum

/-- The union has as many marked points as the two surfaces together. -/
theorem card_points_sum (S T : MarkedSurface) :
    (S.union T).points.card = S.points.card + T.points.card :=
  Finset.card_disjSum _ _

/-- **The first surface first**: in the union of a torus with one marked point and a torus
without marked points, in this order, the marked point lies in the first summand. -/
theorem mem_points_sum_flatTorus (q : Manifold.FlatTorus 2) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ≠ 0) {L L' : Submodule ℤ (singularCohomologyB ℤ flatTorus.carrier ℤ 1)}
    (hL : flatTorus.IsCupLagrangian L) (hL' : flatTorus.IsCupLagrangian L')
    (p : Manifold.FlatTorus 2 ⊕ Manifold.FlatTorus 2) :
    p ∈ (MarkedSurface.union ⟨flatTorus, {q}, fun _ => rayOfNeZero ℝ v hv, L, hL⟩
        ⟨flatTorus, ∅, fun p => absurd p.2 (Finset.notMem_empty _), L', hL'⟩).points ↔
      p = Sum.inl q := by
  rcases p with a | b
  · exact Finset.inl_mem_disjSum.trans
      ⟨fun h => congrArg Sum.inl (Finset.mem_singleton.1 h),
        fun h => Finset.mem_singleton.2 (Sum.inl_injective h)⟩
  · exact Finset.inr_mem_disjSum.trans
      ⟨fun h => absurd h (Finset.notMem_empty _), fun h => absurd h Sum.inr_ne_inl⟩

end Points

section Rays

/-- **The tangent rays of the first surface**: the differential of the inclusion of the first
surface carries a tangent vector which spans the ray at a marked point to a tangent vector
which spans the ray of the union at this point. -/
theorem ray_sum_inl (S T : MarkedSurface) {a : S.surface.carrier} (ha : a ∈ S.points)
    (ha' : (Sum.inl a : (S.union T).surface.carrier) ∈ (S.union T).points)
    {v : TangentSpace (𝓡 2) a} (hv : v ≠ 0) (h : S.ray ⟨a, ha⟩ = rayOfNeZero ℝ v hv) :
    ∃ hv' : mfderiv (𝓡 2) (𝓡 2)
        (Sum.inl : S.surface.carrier → (S.union T).surface.carrier) a v ≠ 0,
      (S.union T).ray ⟨Sum.inl a, ha'⟩ = rayOfNeZero ℝ _ hv' := by
  have hd : mfderiv (𝓡 2) (𝓡 2)
      (Sum.inl : S.surface.carrier → (S.union T).surface.carrier) a v = v := by
    rw [show (Sum.inl : S.surface.carrier → (S.union T).surface.carrier) =
      (Sum.inl : S.surface.carrier → S.surface.carrier ⊕ T.surface.carrier) from rfl,
      mfderiv_sumInl (p := Sum.inl a)]
    rfl
  refine ⟨fun h0 => hv (hd.symm.trans h0), ?_⟩
  refine h.trans ?_
  congr 1
  exact hd.symm

/-- **The tangent rays of the second surface**: the differential of the inclusion of the second
surface carries a tangent vector which spans the ray at a marked point to a tangent vector
which spans the ray of the union at this point. -/
theorem ray_sum_inr (S T : MarkedSurface) {b : T.surface.carrier} (hb : b ∈ T.points)
    (hb' : (Sum.inr b : (S.union T).surface.carrier) ∈ (S.union T).points)
    {v : TangentSpace (𝓡 2) b} (hv : v ≠ 0) (h : T.ray ⟨b, hb⟩ = rayOfNeZero ℝ v hv) :
    ∃ hv' : mfderiv (𝓡 2) (𝓡 2)
        (Sum.inr : T.surface.carrier → (S.union T).surface.carrier) b v ≠ 0,
      (S.union T).ray ⟨Sum.inr b, hb'⟩ = rayOfNeZero ℝ _ hv' := by
  have hd : mfderiv (𝓡 2) (𝓡 2)
      (Sum.inr : T.surface.carrier → (S.union T).surface.carrier) b v = v := by
    rw [show (Sum.inr : T.surface.carrier → (S.union T).surface.carrier) =
      (Sum.inr : T.surface.carrier → S.surface.carrier ⊕ T.surface.carrier) from rfl,
      mfderiv_sumInr]
    rfl
  refine ⟨fun h0 => hv (hd.symm.trans h0), ?_⟩
  refine h.trans ?_
  congr 1
  exact hd.symm

end Rays

section Lagrangian

/-- **The subgroup of the union restricts to the two subgroups**: the restrictions to the first
surface of the classes of the subgroup of the union make up the subgroup of the first surface,
and likewise for the second surface. -/
theorem map_lagrangian_sum (S T : MarkedSurface) :
    (S.union T).lagrangian.map (singularCohomologyB.map ℤ ℤ 1
        (⟨Sum.inl, continuous_inl⟩ : C(S.surface.carrier, (S.union T).surface.carrier))) =
        S.lagrangian ∧
      (S.union T).lagrangian.map (singularCohomologyB.map ℤ ℤ 1
        (⟨Sum.inr, continuous_inr⟩ : C(T.surface.carrier, (S.union T).surface.carrier))) =
        T.lagrangian :=
  ⟨Submodule.map_comap_inf_comap_left
      (fun a => singularCohomologyB.exists_map_inl_eq_and_map_inr_eq ℤ ℤ 1 a 0) _ _,
    Submodule.map_comap_inf_comap_right
      (fun b => singularCohomologyB.exists_map_inl_eq_and_map_inr_eq ℤ ℤ 1 0 b) _ _⟩

/-- **The subgroup of the union is a direct sum**: it is the sum of its part on the first
surface, its classes which vanish on the second surface, and of its part on the second surface,
and the two parts have only zero in common. -/
theorem lagrangian_sum_eq_sup (S T : MarkedSurface) :
    (S.union T).lagrangian =
        (S.union T).lagrangian ⊓ LinearMap.ker (singularCohomologyB.map ℤ ℤ 1
          (⟨Sum.inr, continuous_inr⟩ : C(T.surface.carrier, (S.union T).surface.carrier))) ⊔
        (S.union T).lagrangian ⊓ LinearMap.ker (singularCohomologyB.map ℤ ℤ 1
          (⟨Sum.inl, continuous_inl⟩ : C(S.surface.carrier, (S.union T).surface.carrier))) ∧
      ((S.union T).lagrangian ⊓ LinearMap.ker (singularCohomologyB.map ℤ ℤ 1
          (⟨Sum.inr, continuous_inr⟩ : C(T.surface.carrier, (S.union T).surface.carrier)))) ⊓
        ((S.union T).lagrangian ⊓ LinearMap.ker (singularCohomologyB.map ℤ ℤ 1
          (⟨Sum.inl, continuous_inl⟩ : C(S.surface.carrier, (S.union T).surface.carrier)))) = ⊥ :=
  ⟨Submodule.comap_inf_comap_eq_sup
      (fun a => singularCohomologyB.exists_map_inl_eq_and_map_inr_eq ℤ ℤ 1 a 0) _ _,
    Submodule.inf_ker_inf_inf_ker_eq_bot
      (fun a h1 h2 =>
        singularCohomologyB.eq_zero_of_map_inl_eq_zero_of_map_inr_eq_zero ℤ ℤ 1 a h1 h2) _⟩

/-- **The subgroup of the union is determined by the two subgroups**: for connected surfaces, a
Lagrangian subgroup of the disjoint union whose restrictions to the two surfaces are the
subgroups of the two marked surfaces is the subgroup of their union. -/
theorem eq_lagrangian_sum_of_map_eq (S T : MarkedSurface) [ConnectedSpace S.surface.carrier]
    [ConnectedSpace T.surface.carrier]
    {L : Submodule ℤ (singularCohomologyB ℤ (S.union T).surface.carrier ℤ 1)}
    (hL : (S.union T).surface.IsCupLagrangian L)
    (h1 : L.map (singularCohomologyB.map ℤ ℤ 1
      (⟨Sum.inl, continuous_inl⟩ : C(S.surface.carrier, (S.union T).surface.carrier))) =
        S.lagrangian)
    (h2 : L.map (singularCohomologyB.map ℤ ℤ 1
      (⟨Sum.inr, continuous_inr⟩ : C(T.surface.carrier, (S.union T).surface.carrier))) =
        T.lagrangian) : L = (S.union T).lagrangian := by
  obtain ⟨L₁, L₂, -, -, rfl⟩ :=
    (IntegralLagrangianSanity.isIntegralLagrangian_sum_iff (M := S.surface) (N := T.surface) L).1 hL
  have e1 := Submodule.map_comap_inf_comap_left
    (fun a => singularCohomologyB.exists_map_inl_eq_and_map_inr_eq
      (X := S.surface.carrier) (Y := T.surface.carrier) ℤ ℤ 1 a 0) L₁ L₂
  have e2 := Submodule.map_comap_inf_comap_right
    (fun b => singularCohomologyB.exists_map_inl_eq_and_map_inr_eq
      (X := S.surface.carrier) (Y := T.surface.carrier) ℤ ℤ 1 0 b) L₁ L₂
  obtain rfl : L₁ = S.lagrangian := e1.symm.trans h1
  obtain rfl : L₂ = T.lagrangian := e2.symm.trans h2
  rfl

end Lagrangian

section Example

/-- **The example of the source**, the union of two marked tori: the union of two copies of the
torus `ℝ² / ℤ²` with one marked point has two marked points, the image of the origin in each of
the two tori. -/
theorem sum_torusOnePoint_points :
    (∀ p : (torusOnePoint.union torusOnePoint).surface.carrier,
        p ∈ (torusOnePoint.union torusOnePoint).points ↔
          p = Sum.inl (proj 0 : Manifold.FlatTorus 2) ∨
            p = Sum.inr (proj 0 : Manifold.FlatTorus 2)) ∧
      (torusOnePoint.union torusOnePoint).points.card = 2 := by
  refine ⟨fun p => ?_, rfl⟩
  rcases p with a | b
  · exact (inl_mem_points_sum torusOnePoint torusOnePoint a).trans
      ⟨fun h => Or.inl (congrArg Sum.inl (Finset.mem_singleton.1 h)),
        fun h => h.elim (fun h => Finset.mem_singleton.2 (Sum.inl_injective h))
          fun h => absurd h Sum.inl_ne_inr⟩
  · exact (inr_mem_points_sum torusOnePoint torusOnePoint b).trans
      ⟨fun h => Or.inr (congrArg Sum.inr (Finset.mem_singleton.1 h)),
        fun h => h.elim (fun h => absurd h Sum.inr_ne_inl)
          fun h => Finset.mem_singleton.2 (Sum.inr_injective h)⟩

/-- The tangent rays of the example: at each of the two marked points the ray of the first
coordinate vector `∂/∂x`. -/
theorem sum_torusOnePoint_ray (p : (torusOnePoint.union torusOnePoint).points) :
    (torusOnePoint.union torusOnePoint).ray p =
      rayOfNeZero ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) single_zero_one_ne_zero := by
  obtain ⟨a | b, h⟩ := p
  · rfl
  · rfl

/-- The subgroup of the example is `ℤ·a₁ ⊕ ℤ·a₂`, for the first circles `a₁` and `a₂` of the two
tori: it is spanned by two classes, one restricting to the class dual to the first circle on the
first torus and to zero on the second, the other the other way round. -/
theorem sum_torusOnePoint_lagrangian :
    ∃ a₁ a₂ : singularCohomologyB ℤ (torusOnePoint.union torusOnePoint).surface.carrier ℤ 1,
      singularCohomologyB.map ℤ ℤ 1 (⟨Sum.inl, continuous_inl⟩ :
          C(Manifold.FlatTorus 2, (torusOnePoint.union torusOnePoint).surface.carrier)) a₁ =
          windingClassTwo ℤ ∧
        singularCohomologyB.map ℤ ℤ 1 (⟨Sum.inr, continuous_inr⟩ :
          C(Manifold.FlatTorus 2, (torusOnePoint.union torusOnePoint).surface.carrier)) a₁ = 0 ∧
        singularCohomologyB.map ℤ ℤ 1 (⟨Sum.inl, continuous_inl⟩ :
          C(Manifold.FlatTorus 2, (torusOnePoint.union torusOnePoint).surface.carrier)) a₂ = 0 ∧
        singularCohomologyB.map ℤ ℤ 1 (⟨Sum.inr, continuous_inr⟩ :
          C(Manifold.FlatTorus 2, (torusOnePoint.union torusOnePoint).surface.carrier)) a₂ =
          windingClassTwo ℤ ∧
        (torusOnePoint.union torusOnePoint).lagrangian = Submodule.span ℤ {a₁, a₂} := by
  obtain ⟨a₁, h11, h12⟩ := singularCohomologyB.exists_map_inl_eq_and_map_inr_eq
    (X := Manifold.FlatTorus 2) (Y := Manifold.FlatTorus 2) ℤ ℤ 1 (windingClassTwo ℤ) 0
  obtain ⟨a₂, h21, h22⟩ := singularCohomologyB.exists_map_inl_eq_and_map_inr_eq
    (X := Manifold.FlatTorus 2) (Y := Manifold.FlatTorus 2) ℤ ℤ 1 0 (windingClassTwo ℤ)
  exact ⟨a₁, a₂, h11, h12, h21, h22,
    Submodule.comap_span_inf_comap_span_eq_span_pair
      (fun a h1 h2 => singularCohomologyB.eq_zero_of_map_inl_eq_zero_of_map_inr_eq_zero
        (X := Manifold.FlatTorus 2) (Y := Manifold.FlatTorus 2) ℤ ℤ 1 a h1 h2) h11 h12 h21 h22⟩

/-- The subgroup of the example is not bigger: a class whose restriction to the first torus is
the first winding class, which is dual to the second circle, does not lie in it. -/
theorem notMem_sum_torusOnePoint_lagrangian
    (a : singularCohomologyB ℤ (torusOnePoint.union torusOnePoint).surface.carrier ℤ 1)
    (ha : singularCohomologyB.map ℤ ℤ 1 (⟨Sum.inl, continuous_inl⟩ :
      C(Manifold.FlatTorus 2, (torusOnePoint.union torusOnePoint).surface.carrier)) a =
        windingClassOne ℤ) : a ∉ (torusOnePoint.union torusOnePoint).lagrangian := by
  intro h
  have h0 : Submodule.span ℤ {windingClassTwo ℤ} ≤ LinearMap.ker (periodOne ℤ) :=
    Submodule.span_le.2
      (Set.singleton_subset_iff.2 (LinearMap.mem_ker.2 (periodOne_windingClassTwo ℤ)))
  have h1 : windingClassOne ℤ ∈ Submodule.span ℤ {windingClassTwo ℤ} := by
    rw [← ha]
    exact h.1
  have h2 : periodOne ℤ (windingClassOne ℤ) = 0 := LinearMap.mem_ker.1 (h0 h1)
  rw [periodOne_windingClassOne] at h2
  exact one_ne_zero h2

end Example

section MorphismValues

variable {S₁ S₂ S₁' S₂' : MarkedSurface}

/-- **The union of `(f₁, s₁)` and `(f₂, s₂)` is `(f₁ ⊔ f₂, s₁ + s₂)`**: for diffeomorphisms `φ₁`
and `φ₂` of marked surfaces and integers `s₁` and `s₂`, the union of the morphisms `(φ₁, s₁)`
and `(φ₂, s₂)` is the class of the diffeomorphism `φ₁ ⊔ φ₂` with the integer `s₁ + s₂`; and
`φ₁ ⊔ φ₂` is `φ₁` on the first surface and `φ₂` on the second. -/
theorem sum_mk (φ₁ : Morphism.MarkedDiffeo S₁ S₁') (φ₂ : Morphism.MarkedDiffeo S₂ S₂')
    (s₁ s₂ : ℤ) :
    (⟨Quot.mk _ φ₁, s₁⟩ : Morphism S₁ S₁').sum (⟨Quot.mk _ φ₂, s₂⟩ : Morphism S₂ S₂') =
        ⟨Quot.mk _ (φ₁.sum φ₂), s₁ + s₂⟩ ∧
      (∀ x : S₁.surface.carrier, (φ₁.sum φ₂).1 (Sum.inl x) = Sum.inl (φ₁.1 x)) ∧
      ∀ y : S₂.surface.carrier, (φ₁.sum φ₂).1 (Sum.inr y) = Sum.inr (φ₂.1 y) :=
  ⟨rfl, fun _ => rfl, fun _ => rfl⟩

/-- The integer of the union of two morphisms is the sum of their integers. -/
theorem weight_sum (f₁ : Morphism S₁ S₁') (f₂ : Morphism S₂ S₂') :
    (f₁.sum f₂).weight = f₁.weight + f₂.weight :=
  rfl

/-- **The class `f₁ ⊔ f₂` restricts to the two surfaces**: every diffeomorphism of the class of
the union of `(φ₁, s₁)` and `(φ₂, s₂)`, that is, every diffeomorphism of marked surfaces
isotopic to `φ₁ ⊔ φ₂`, carries the first surface into the first surface and the second into the
second. -/
theorem isotopic_sum_apply (φ₁ : Morphism.MarkedDiffeo S₁ S₁')
    (φ₂ : Morphism.MarkedDiffeo S₂ S₂') {ψ : Morphism.MarkedDiffeo (S₁.union S₂) (S₁'.union S₂')}
    (h : Morphism.Isotopic (φ₁.sum φ₂) ψ) :
    (∀ x : S₁.surface.carrier, ∃ y : S₁'.surface.carrier, ψ.1 (Sum.inl x) = Sum.inl y) ∧
      ∀ x : S₂.surface.carrier, ∃ y : S₂'.surface.carrier, ψ.1 (Sum.inr x) = Sum.inr y := by
  obtain ⟨F, hF, h0, rfl⟩ := h
  have key : ∀ (z : S₁.surface.carrier ⊕ S₂.surface.carrier)
      (U : Set (S₁'.surface.carrier ⊕ S₂'.surface.carrier)), IsClopen U →
      (φ₁.sum φ₂).1 z ∈ U → (F 1).1 z ∈ U := by
    intro z U hU hz
    have hc : Continuous fun t : ℝ => (F t).1 z :=
      hF.continuous.comp (Continuous.prodMk continuous_id continuous_const)
    have hclopen : IsClopen ((fun t : ℝ => (F t).1 z) ⁻¹' U) := hU.preimage hc
    have h0' : (0 : ℝ) ∈ (fun t : ℝ => (F t).1 z) ⁻¹' U := by
      change (F 0).1 z ∈ U
      rw [h0]
      exact hz
    have huniv := hclopen.eq_univ ⟨0, h0'⟩
    exact (Set.eq_univ_iff_forall.1 huniv) 1
  refine ⟨fun x => ?_, fun x => ?_⟩
  · exact key (Sum.inl x) (Set.range Sum.inl) ⟨isClosed_range_inl, isOpen_range_inl⟩
      ⟨φ₁.1 x, rfl⟩ |>.imp fun y hy => hy.symm
  · exact key (Sum.inr x) (Set.range Sum.inr) ⟨isClosed_range_inr, isOpen_range_inr⟩
      ⟨φ₂.1 x, rfl⟩ |>.imp fun y hy => hy.symm

/-- **Failing example**: the class of `φ₁ ⊔ φ₂` with an integer other than `s₁ + s₂` is not the
union of `(φ₁, s₁)` and `(φ₂, s₂)`. -/
theorem sum_ne_of_weight_ne (φ₁ : Morphism.MarkedDiffeo S₁ S₁')
    (φ₂ : Morphism.MarkedDiffeo S₂ S₂') {s₁ s₂ s : ℤ} (hs : s ≠ s₁ + s₂) :
    (⟨Quot.mk _ φ₁, s₁⟩ : Morphism S₁ S₁').sum (⟨Quot.mk _ φ₂, s₂⟩ : Morphism S₂ S₂') ≠
      ⟨Quot.mk _ (φ₁.sum φ₂), s⟩ := by
  intro h
  exact hs (congrArg Morphism.weight h).symm

/-- **The integer of a union depends neither on the order nor on the bracketing**: the unions
of two morphisms taken in the two orders have the same integer, and so have the two ways of
taking the union of three morphisms. -/
theorem weight_sum_comm_assoc {S₃ S₃' : MarkedSurface} (f₁ : Morphism S₁ S₁')
    (f₂ : Morphism S₂ S₂') (f₃ : Morphism S₃ S₃') :
    (f₁.sum f₂).weight = (f₂.sum f₁).weight ∧
      ((f₁.sum f₂).sum f₃).weight = (f₁.sum (f₂.sum f₃)).weight :=
  ⟨Int.add_comm _ _, Int.add_assoc _ _ _⟩

end MorphismValues

section Functor

variable {S₁ S₂ S₃ T₁ T₂ T₃ : MarkedSurface}

/-- The union of the identity morphisms `(id, 0)` of two marked surfaces is the identity
morphism of their union. -/
theorem sum_id (S T : MarkedSurface) :
    (Morphism.id S).sum (Morphism.id T) = Morphism.id (S.union T) :=
  Morphism.ext (congrArg (Quot.mk _) (Subtype.ext (Diffeomorph.ext fun x => by
    rcases x with x | x <;> rfl))) (add_zero 0)

/-- **The union is oriented by the two surfaces**: the union of the identity morphisms of two
marked surfaces is the identity morphism of a marked surface into which both surfaces embed
preserving orientation. -/
theorem sum_id_preserves (S T : MarkedSurface) :
    (Morphism.id S).sum (Morphism.id T) = Morphism.id (S.union T) ∧
      S.surface.orientation.Preserves (S.union T).surface.orientation Sum.inl ∧
      T.surface.orientation.Preserves (S.union T).surface.orientation Sum.inr :=
  ⟨sum_id S T, (preserves_inl_inr_sum S T).1, (preserves_inl_inr_sum S T).2.1⟩

/-- **The first surface is the first summand**: the union of the identity morphisms of a torus
with one marked point `q` and of a torus without marked points is the identity morphism of the
union of the two marked tori, and the one marked point of this union is the point `q` of the
first torus. -/
theorem sum_id_flatTorus (q : Manifold.FlatTorus 2) {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0)
    {L L' : Submodule ℤ (singularCohomologyB ℤ flatTorus.carrier ℤ 1)}
    (hL : flatTorus.IsCupLagrangian L) (hL' : flatTorus.IsCupLagrangian L') :
    (Morphism.id ⟨flatTorus, {q}, fun _ => rayOfNeZero ℝ v hv, L, hL⟩).sum
        (Morphism.id ⟨flatTorus, ∅, fun p => absurd p.2 (Finset.notMem_empty _), L', hL'⟩) =
      Morphism.id (MarkedSurface.union ⟨flatTorus, {q}, fun _ => rayOfNeZero ℝ v hv, L, hL⟩
        ⟨flatTorus, ∅, fun p => absurd p.2 (Finset.notMem_empty _), L', hL'⟩) ∧
    ∀ p : Manifold.FlatTorus 2 ⊕ Manifold.FlatTorus 2,
      p ∈ (MarkedSurface.union ⟨flatTorus, {q}, fun _ => rayOfNeZero ℝ v hv, L, hL⟩
          ⟨flatTorus, ∅, fun p => absurd p.2 (Finset.notMem_empty _), L', hL'⟩).points ↔
        p = Sum.inl q :=
  ⟨sum_id _ _, mem_points_sum_flatTorus q hv hL hL'⟩

/-- The union of the inverses `(f₁⁻¹, -s₁)` and `(f₂⁻¹, -s₂)` of two morphisms is the inverse of
their union. -/
theorem sum_inv (f₁ : Morphism S₁ S₂) (f₂ : Morphism T₁ T₂) :
    f₁.inv.sum f₂.inv = (f₁.sum f₂).inv := by
  obtain ⟨c₁, s₁⟩ := f₁
  obtain ⟨c₂, s₂⟩ := f₂
  induction c₁ using Quot.ind with | mk φ₁ => ?_
  induction c₂ using Quot.ind with | mk φ₂ => ?_
  refine Morphism.ext (congrArg (Quot.mk _) (Subtype.ext (Diffeomorph.ext fun x => ?_)))
    (neg_add s₁ s₂).symm
  rcases x with x | x <;> rfl

/-- **The union is compatible with the composition of the classes**: the class of the union of
two composites is the composite of the classes of the unions,
`(g₁ ∘ f₁) ⊔ (g₂ ∘ f₂) = (g₁ ⊔ g₂) ∘ (f₁ ⊔ f₂)` on the isotopy classes. -/
theorem isotopyClass_sum_comp (g₁ : Morphism S₂ S₃) (f₁ : Morphism S₁ S₂) (g₂ : Morphism T₂ T₃)
    (f₂ : Morphism T₁ T₂) :
    ((g₁.comp f₁).sum (g₂.comp f₂)).isotopyClass =
      ((g₁.sum g₂).comp (f₁.sum f₂)).isotopyClass := by
  obtain ⟨c₁, s₁⟩ := f₁
  obtain ⟨c₂, s₂⟩ := f₂
  obtain ⟨d₁, t₁⟩ := g₁
  obtain ⟨d₂, t₂⟩ := g₂
  induction c₁ using Quot.ind with | mk φ₁ => ?_
  induction c₂ using Quot.ind with | mk φ₂ => ?_
  induction d₁ using Quot.ind with | mk ψ₁ => ?_
  induction d₂ using Quot.ind with | mk ψ₂ => ?_
  refine congrArg (Quot.mk _) (Subtype.ext (Diffeomorph.ext fun x => ?_))
  rcases x with x | x <;> rfl

/-- **On the category of marked surfaces, disjoint union is an operation**: the union of two
composites is the composite of the unions, `(g₁ ∘ f₁) ⊔ (g₂ ∘ f₂) = (g₁ ⊔ g₂) ∘ (f₁ ⊔ f₂)`.  The
integers of the composites, which Wall's index of three subgroups corrects, add up too. -/
theorem sum_comp (g₁ : Morphism S₂ S₃) (f₁ : Morphism S₁ S₂) (g₂ : Morphism T₂ T₃)
    (f₂ : Morphism T₁ T₂) :
    (g₁.comp f₁).sum (g₂.comp f₂) = (g₁.sum g₂).comp (f₁.sum f₂) :=
  FurtherNotions.MarkedUnion.comp_sum_comp g₁ f₁ g₂ f₂

end Functor

section Torus

/-- **Example, two tori.**  On the union of the torus with the subgroup `ℤ a` and the torus with
the subgroup `ℤ b`, both marked at the origin with the ray of `∂/∂x`: the union of the Dehn
twist `(x, y) ↦ (x + y, y)` of the first torus with the integer `1` and of the identity of the
second torus with the integer `2` is the class of the diffeomorphism which twists the first
torus and fixes the second, with the integer `3`. -/
theorem sum_originTorusDehnTwist_originTorusRefl :
    (⟨Quot.mk _ (originTorusDehnTwist _ _), 1⟩ : Morphism originTorusOne originTorusOne).sum
        (⟨Quot.mk _ (originTorusRefl _ _), 2⟩ : Morphism originTorusTwo originTorusTwo) =
      ⟨Quot.mk _ ((originTorusDehnTwist _ _).sum (originTorusRefl _ _)), 3⟩ ∧
    ∀ a b : ℝ, ((originTorusDehnTwist isIntegralLagrangian_flatTorus_span_windingClassOne
          isIntegralLagrangian_flatTorus_span_windingClassOne).sum
        (originTorusRefl isIntegralLagrangian_flatTorus_span_windingClassTwo
          isIntegralLagrangian_flatTorus_span_windingClassTwo)).1 (Sum.inl (proj (pt a b))) =
        Sum.inl (proj (pt (a + b) b)) :=
  ⟨rfl, fun a b => congrArg Sum.inl (dehnTwist_proj a b)⟩

/-- **The marking of the union of two marked tori.**  The union of the identity morphisms of
the torus with the subgroup `ℤ a` and of the torus with the subgroup `ℤ b`, both marked at the
origin with the ray of `∂/∂x`, is the identity morphism of the union of the two marked tori.
This union has two marked points, the origins of the two tori, and the ray of `∂/∂x` at
both. -/
theorem sum_id_originTorus_marking :
    (Morphism.id originTorusOne).sum (Morphism.id originTorusTwo) =
      Morphism.id (originTorusOne.union originTorusTwo) ∧
    (∀ p : Manifold.FlatTorus 2 ⊕ Manifold.FlatTorus 2,
      p ∈ (originTorusOne.union originTorusTwo).points ↔
        p = Sum.inl (proj 0 : Manifold.FlatTorus 2) ∨
          p = Sum.inr (proj 0 : Manifold.FlatTorus 2)) ∧
    ∀ p : (originTorusOne.union originTorusTwo).points,
      (originTorusOne.union originTorusTwo).ray p =
        rayOfNeZero ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) single_zero_one_ne_zero := by
  refine ⟨sum_id _ _, fun p => ?_, fun p => ?_⟩
  · rcases p with a | b
    · exact (inl_mem_points_sum originTorusOne originTorusTwo a).trans
        ⟨fun h => Or.inl (congrArg Sum.inl (Finset.mem_singleton.1 h)),
          fun h => h.elim (fun h => Finset.mem_singleton.2 (Sum.inl_injective h))
            fun h => absurd h Sum.inl_ne_inr⟩
    · exact (inr_mem_points_sum originTorusOne originTorusTwo b).trans
        ⟨fun h => Or.inr (congrArg Sum.inr (Finset.mem_singleton.1 h)),
          fun h => h.elim (fun h => absurd h Sum.inr_ne_inl)
            fun h => Finset.mem_singleton.2 (Sum.inr_injective h)⟩
  · obtain ⟨a | b, h⟩ := p
    · rfl
    · rfl

/-- **The subgroup of the union of two marked tori.**  The identity morphism of the union of
the torus with the subgroup `ℤ a` and the torus with the subgroup `ℤ b`, the union of the two
identity morphisms, is a morphism of a marked surface with the subgroup `ℤ a ⊕ ℤ b`: the
classes whose restriction to the first torus lies in `ℤ a` and whose restriction to the second
torus lies in `ℤ b`. -/
theorem sum_id_originTorus_lagrangian :
    (Morphism.id originTorusOne).sum (Morphism.id originTorusTwo) =
      Morphism.id (originTorusOne.union originTorusTwo) ∧
    ∀ x : singularCohomologyB ℤ (originTorusOne.union originTorusTwo).surface.carrier ℤ 1,
      x ∈ (originTorusOne.union originTorusTwo).lagrangian ↔
        singularCohomologyB.map ℤ ℤ 1 (⟨Sum.inl, continuous_inl⟩ :
            C(Manifold.FlatTorus 2, (originTorusOne.union originTorusTwo).surface.carrier)) x ∈
          Submodule.span ℤ {windingClassOne ℤ} ∧
        singularCohomologyB.map ℤ ℤ 1 (⟨Sum.inr, continuous_inr⟩ :
            C(Manifold.FlatTorus 2, (originTorusOne.union originTorusTwo).surface.carrier)) x ∈
          Submodule.span ℤ {windingClassTwo ℤ} :=
  ⟨sum_id _ _, fun _ => Iff.rfl⟩

end Torus

end BordismB.MarkedSurfaceUnionSanity
