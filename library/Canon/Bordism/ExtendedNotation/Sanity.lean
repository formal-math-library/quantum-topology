/-
Tests for the notation for extended objects.
-/
import Canon.Bordism.ExtendedNotation
import Canon.Bordism.ExtendedThreeManifold.Sanity
import Canon.Bordism.ExtendedMorphism.Sanity

/-!
# Tests for `Canon.Bordism.ExtendedNotation`

The eight components of `BordismB.extendedNotation` are written `extendedNotation.1`,
`extendedNotation.2.1`, …, the last being `extendedNotation.2.2.2.2.2.2.2`: in this order
`M ↦ M^♭`, `M ↦ L_M`, `M ↦ n_M`, `Y ↦ Y^♭`, `Y ↦ L_Y`, the framing number of an extended
morphism, `(W, L) ↦ (W, L, 0)` and `c ↦ (c, 0)`.

The components.  They are the fields and the named functions of the library.  An extended
3-manifold is the triple `(M^♭, L_M, n_M)` and an extended surface is the pair `(Y^♭, L_Y)`.

The Lagrangian subspace `L_M`.  It is the subspace of the boundary `∂M = (∂M^♭, L_M)`, maximal
among the subspaces on which the intersection form of the boundary surface vanishes.  It is zero
for the 3-ball and for closed 3-manifolds, the sum of the two chosen lines for the cylinder over
the torus, and it is a piece of data: the same 3-manifold with the same framing number carries
different subspaces.

The framing number `n_M`.  The 3-sphere with the integer `n` has the framing number `n`, so
every integer is a framing number; the framing number is the weight of the extended bordism
from the empty surface that an extended 3-manifold is; the framing number of a gluing is the sum
of the framing number and the weight of the pieces minus a Maslov index, and the plain sum for
closed pieces; it is a piece of data.

Extended surfaces.  The torus with the line of a winding class has the torus for underlying
surface and this line for `L_Y`; the underlying surface does not determine `L_Y`.

No framing number given.  The extended 3-manifold `(W, L)` has the pieces `W`, `L` and `0`; the
extended 3-manifolds of this form are those of framing number `0`; the 3-ball `(B³, 0)` is the
triple `(B³, 0, 0)` and the 3-sphere is the 3-sphere with the integer `0`, not with `1`.

Extended morphisms.  An extended morphism is the pair of its class and its framing number; the
framing number of a composite is the sum of the two framing numbers and Wall's triple index; on
the torus the composite of two extended morphisms of framing number `0` has the framing number
`1`; for the empty extended surface the framing number identifies the extended morphisms with
the integers, composition with addition.  The extended morphisms given without a framing number
are those of framing number `0`; the identity is one of them, and they are not closed under
composition.
-/

namespace BordismB.ExtendedNotationSanity

open scoped Manifold ContDiff
open AlgebraicTopology ClosedOrientedManifold Set Manifold.FlatTorus

/-! ### The components -/

/-- The first three components are the 3-manifold of an extended 3-manifold, its Lagrangian
subspace and its framing number, which is its integer. -/
theorem extendedNotation_threeManifold (M : ExtendedThreeManifold) :
    extendedNotation.1 M = M.manifold ∧ extendedNotation.2.1 M = M.lagrangian ∧
      extendedNotation.2.2.1 M = M.framingNumber ∧ extendedNotation.2.2.1 M = M.weight :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The fourth and the fifth component are the surface and the Lagrangian subspace of an
extended surface. -/
theorem extendedNotation_surface (Y : ExtendedSurface) :
    extendedNotation.2.2.2.1 Y = Y.surface ∧ extendedNotation.2.2.2.2.1 Y = Y.lagrangian :=
  ⟨rfl, rfl⟩

/-- The sixth component is the framing number of an extended morphism, its integer. -/
theorem extendedNotation_morphism {Y₁ Y₂ : ExtendedSurface} (f : ExtendedMorphism Y₁ Y₂) :
    extendedNotation.2.2.2.2.2.1 Y₁ Y₂ f = f.framingNumber ∧ extendedNotation.2.2.2.2.2.1 Y₁ Y₂ f = f.2 :=
  ⟨rfl, rfl⟩

/-- The last two components are the extended 3-manifold and the extended morphism which are
written without a framing number. -/
theorem extendedNotation_default {S : ClosedOrientedManifold 2}
    (W : BordismB (ClosedOrientedManifold.empty 2) S)
    (L : Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1)) (hL : S.IsLagrangianB L)
    {Y₁ Y₂ : ExtendedSurface} (c : IsotopyClass Y₁.surface Y₂.surface) :
    extendedNotation.2.2.2.2.2.2.1 S W L hL = ExtendedThreeManifold.ofManifold W L hL ∧
      extendedNotation.2.2.2.2.2.2.2 Y₁ Y₂ c = ExtendedMorphism.ofIsotopyClass c :=
  ⟨rfl, rfl⟩

/-! ### The triple `M = (M^♭, L_M, n_M)` and the pair `Y = (Y^♭, L_Y)` -/

/-- **`M = (M^♭, L_M, n_M)`**: an extended 3-manifold is the triple of its underlying
3-manifold, its Lagrangian subspace and its framing number. -/
theorem eq_mk (M : ExtendedThreeManifold) :
    M = ⟨⟨M.boundary.surface, extendedNotation.2.1 M, M.boundary.isLagrangian⟩, extendedNotation.1 M, extendedNotation.2.2.1 M⟩ :=
  rfl

/-- The three pieces of a triple `(W, L, n)` are `W`, `L` and `n`. -/
theorem mk_pieces {S : ClosedOrientedManifold 2}
    (W : BordismB (ClosedOrientedManifold.empty 2) S)
    (L : Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1)) (hL : S.IsLagrangianB L) (n : ℤ) :
    extendedNotation.1 (⟨⟨S, L, hL⟩, W, n⟩ : ExtendedThreeManifold) = W ∧
      extendedNotation.2.1 (⟨⟨S, L, hL⟩, W, n⟩ : ExtendedThreeManifold) = L ∧
      extendedNotation.2.2.1 (⟨⟨S, L, hL⟩, W, n⟩ : ExtendedThreeManifold) = n :=
  ⟨rfl, rfl, rfl⟩

/-- **`Y = (Y^♭, L_Y)`**: an extended surface is the pair of its underlying surface and its
Lagrangian subspace. -/
theorem surface_eq_mk (Y : ExtendedSurface) :
    Y = ⟨extendedNotation.2.2.2.1 Y, extendedNotation.2.2.2.2.1 Y, Y.isLagrangian⟩ :=
  rfl

/-! ### The Lagrangian subspace `L_M` -/

/-- `L_M` is the subspace of the boundary of `M`: the boundary is the extended surface
`(∂M^♭, L_M)`, and `L_M` is the subspace `L_Y` of this extended surface `Y`. -/
theorem boundary_eq_mk (M : ExtendedThreeManifold) :
    M.boundary = ⟨M.boundary.surface, extendedNotation.2.1 M, M.boundary.isLagrangian⟩ ∧
      extendedNotation.2.1 M = extendedNotation.2.2.2.2.1 M.boundary :=
  ⟨rfl, rfl⟩

/-- **The boundary of `M^♭` is the underlying surface of the boundary of `M`**, oriented with
the outward normal first: the collar of the boundary surface in `M^♭` reverses the product
orientation of `[0, ∞) × (∂M)^♭`, whose first factor points into the 3-manifold. -/
theorem reverses_outCollar (M : ExtendedThreeManifold) :
    (halfLine.prod (extendedNotation.2.2.2.1 M.boundary).orientation).Reverses (extendedNotation.1 M).orientation
      (extendedNotation.1 M).outCollar :=
  ExtendedThreeManifoldSanity.reverses_outCollar M

/-- `L_M` is a Lagrangian subspace for the boundary surface: the intersection form vanishes on
it, and it is maximal among the subspaces on which the form vanishes. -/
theorem lagrangian_maximal (M : ExtendedThreeManifold) :
    ∃ β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ M.boundary.surface.carrier ℝ 1),
      M.boundary.surface.IsCupPairing (p := 1) (q := 1) ℝ β ∧
      (∀ a ∈ extendedNotation.2.1 M, ∀ b ∈ extendedNotation.2.1 M, β a b = 0) ∧
      ∀ L' : Submodule ℝ (singularCohomologyB ℝ M.boundary.surface.carrier ℝ 1),
        extendedNotation.2.1 M ≤ L' → (∀ a ∈ L', ∀ b ∈ L', β a b = 0) → L' ≤ extendedNotation.2.1 M :=
  ExtendedThreeManifoldSanity.lagrangian_maximal M

/-- If the boundary surface is the sphere `S²`, as for the 3-ball, then `L_M = 0`. -/
theorem lagrangian_eq_bot_of_surface_eq_sphere (M : ExtendedThreeManifold)
    (h : M.boundary.surface = ClosedOrientedManifold.sphere 2) : extendedNotation.2.1 M = ⊥ :=
  ExtendedThreeManifoldSanity.lagrangian_eq_bot_of_surface_eq_sphere M h

/-- If the underlying 3-manifold is closed, then `L_M = 0`. -/
theorem lagrangian_eq_bot_of_isEmpty (M : ExtendedThreeManifold)
    [IsEmpty M.boundary.surface.carrier] : extendedNotation.2.1 M = ⊥ :=
  ExtendedThreeManifoldSanity.lagrangian_eq_bot_of_isEmpty M

/-- If the boundary surface is the torus together with the torus with the opposite orientation,
as for the cylinder over the torus, then `L_M` is neither zero nor the whole first cohomology. -/
theorem lagrangian_ne_bot_and_ne_top_of_surface_eq_flatTorus_sum (M : ExtendedThreeManifold)
    (h : M.boundary.surface = flatTorus.sum flatTorus.reverse) :
    extendedNotation.2.1 M ≠ ⊥ ∧ extendedNotation.2.1 M ≠ ⊤ :=
  ExtendedThreeManifoldSanity.lagrangian_ne_bot_and_ne_top_of_surface_eq_flatTorus_sum M h

/-- **`L_M` for the cylinder over the torus** with the lines of two non-zero classes `u` and `v`
for its two ends: a class of the boundary lies in `L_M` exactly when its restriction to the
first torus is a multiple of `u` and its restriction to the second torus is a multiple of
`v`. -/
theorem mem_lagrangian_cylinder_flatTorus_iff
    {u v : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1} (hu : u ≠ 0) (hv : v ≠ 0) (n : ℤ)
    (a : singularCohomologyB ℝ (flatTorus.sum flatTorus.reverse).carrier ℝ 1) :
    a ∈ extendedNotation.2.1 (⟨⟨flatTorus.sum flatTorus.reverse,
        sumLagrangian (Submodule.span ℝ {u}) (Submodule.span ℝ {v}),
        (ExtendedThreeManifoldSanity.isLagrangianB_flatTorus_span hu).sum
          (ExtendedThreeManifoldSanity.isLagrangianB_flatTorus_span hv).reverse⟩,
        (BordismB.cylinder flatTorus).bendIn, n⟩ : ExtendedThreeManifold) ↔
      (∃ r : ℝ, r • u = singularCohomologyB.map ℝ ℝ 1 (⟨Sum.inl, continuous_inl⟩ :
          C(flatTorus.carrier, (flatTorus.sum flatTorus.reverse).carrier)) a) ∧
        ∃ s : ℝ, s • v = singularCohomologyB.map ℝ ℝ 1 (⟨Sum.inr, continuous_inr⟩ :
          C(flatTorus.reverse.carrier, (flatTorus.sum flatTorus.reverse).carrier)) a :=
  and_congr Submodule.mem_span_singleton Submodule.mem_span_singleton

/-- **`L_M` is a piece of data**: it is not determined by the underlying 3-manifold and the
framing number.  The cylinder over the torus, with the same framing number, is an extended
3-manifold with two different Lagrangian subspaces. -/
theorem exists_lagrangian_ne :
    ∃ (S : ClosedOrientedManifold 2) (W : BordismB (ClosedOrientedManifold.empty 2) S)
      (L L' : Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1)) (hL : S.IsLagrangianB L)
      (hL' : S.IsLagrangianB L') (n : ℤ),
      extendedNotation.2.1 (⟨⟨S, L, hL⟩, W, n⟩ : ExtendedThreeManifold) ≠
        extendedNotation.2.1 (⟨⟨S, L', hL'⟩, W, n⟩ : ExtendedThreeManifold) := by
  have h1 := ExtendedThreeManifoldSanity.isLagrangianB_flatTorus_span (windingClassOne_ne_zero ℝ)
  have h2 := ExtendedThreeManifoldSanity.isLagrangianB_flatTorus_span (windingClassTwo_ne_zero ℝ)
  refine ⟨flatTorus.sum flatTorus.reverse, (BordismB.cylinder flatTorus).bendIn,
    sumLagrangian (Submodule.span ℝ {windingClassOne ℝ}) (Submodule.span ℝ {windingClassOne ℝ}),
    sumLagrangian (Submodule.span ℝ {windingClassTwo ℝ}) (Submodule.span ℝ {windingClassOne ℝ}),
    h1.sum h1.reverse, h2.sum h1.reverse, 0, fun h => ?_⟩
  obtain ⟨a, ha1, ha2⟩ := singularCohomologyB.exists_map_inl_eq_and_map_inr_eq
    (X := Manifold.FlatTorus 2) (Y := Manifold.FlatTorus 2) ℝ ℝ 1 (windingClassOne ℝ) 0
  have hmem : a ∈ sumLagrangian (M := flatTorus) (M' := flatTorus.reverse)
      (Submodule.span ℝ {windingClassOne ℝ}) (Submodule.span ℝ {windingClassOne ℝ}) :=
    ⟨(congrArg (· ∈ Submodule.span ℝ {windingClassOne ℝ}) ha1).mpr
        (Submodule.mem_span_singleton_self _),
      (congrArg (· ∈ Submodule.span ℝ {windingClassOne ℝ}) ha2).mpr (Submodule.zero_mem _)⟩
  have hmem' : a ∈ sumLagrangian (M := flatTorus) (M' := flatTorus.reverse)
      (Submodule.span ℝ {windingClassTwo ℝ}) (Submodule.span ℝ {windingClassOne ℝ}) :=
    (congrArg (a ∈ ·) h).mp hmem
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1
    ((congrArg (· ∈ Submodule.span ℝ {windingClassTwo ℝ}) ha1).mp hmem'.1)
  have h3 := congrArg (periodOne ℝ) hr
  rw [map_smul, periodOne_windingClassTwo, periodOne_windingClassOne, smul_zero] at h3
  exact zero_ne_one h3

/-! ### The framing number `n_M` -/

/-- **The 3-sphere with the integer `n` has the framing number `n`.** -/
theorem framingNumber_threeSphere (n : ℤ) :
    extendedNotation.2.2.1 (⟨ExtendedSurface.empty, sphere 2, n⟩ : ExtendedThreeManifold) = n :=
  rfl

/-- Every integer, positive or negative, is the framing number of an extended 3-manifold whose
underlying 3-manifold is the 3-sphere. -/
theorem exists_framingNumber_eq (n : ℤ) :
    ∃ M : ExtendedThreeManifold, extendedNotation.2.2.1 M = n ∧
      Nonempty ((extendedNotation.1 M).carrier ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  obtain ⟨M, -, -, hn, hM, -⟩ := ExtendedThreeManifoldSanity.exists_threeSphere n
  exact ⟨M, hn, hM⟩

/-- **The framing number is a piece of data**: two extended 3-manifolds with the same
underlying 3-manifold and the same Lagrangian subspace are equal exactly when their framing
numbers are equal. -/
theorem mk_eq_mk_iff_framingNumber_eq (Y : ExtendedSurface)
    (W : BordismB (ClosedOrientedManifold.empty 2) Y.surface) (n n' : ℤ) :
    (⟨Y, W, n⟩ : ExtendedThreeManifold) = ⟨Y, W, n'⟩ ↔
      extendedNotation.2.2.1 (⟨Y, W, n⟩ : ExtendedThreeManifold) = extendedNotation.2.2.1 (⟨Y, W, n'⟩ : ExtendedThreeManifold) :=
  ExtendedThreeManifoldSanity.mk_eq_mk_iff Y W n n'

/-- **The framing number is the weight of an extended bordism.**  An extended bordism `X` from
the empty extended surface to an extended surface `Z` is an extended 3-manifold with boundary
`Z`, and its framing number is the weight of `X`. -/
theorem framingNumber_mk_extendedBordismB {Z : ExtendedSurface}
    (X : ExtendedBordismB ExtendedSurface.empty Z) :
    extendedNotation.2.2.1 (⟨Z, X.toBordismB, X.weight⟩ : ExtendedThreeManifold) = X.weight :=
  rfl

/-- The extended 3-manifolds are the extended bordisms from the empty extended surface to an
extended surface, the underlying 3-manifold being the bordism and the framing number the
weight. -/
theorem exists_equiv_sigma_extendedBordismB :
    ∃ e : ExtendedThreeManifold ≃ Σ S : ExtendedSurface, ExtendedBordismB ExtendedSurface.empty S,
      ∀ M : ExtendedThreeManifold, e M = ⟨M.boundary, extendedNotation.1 M, extendedNotation.2.2.1 M⟩ :=
  ExtendedThreeManifoldSanity.exists_equiv_sigma_extendedBordismB

/-- **The framing number of a gluing.**  Let an extended 3-manifold `M`, as an extended bordism
from the empty surface to its boundary, be glued with an extended bordism `W` from its boundary
to `Z`.  The framing number of the result is the framing number of `M` plus the weight of `W`
minus the Maslov index, for any intersection form of the boundary surface of `M`, of three
subspaces: the classes of the boundary surface which extend over the underlying 3-manifold,
the Lagrangian subspace `L_M`, and the Lagrangian subspace of `Z` carried back through `W`. -/
theorem framingNumber_of_isGluing (M : ExtendedThreeManifold) {Z : ExtendedSurface}
    (W : ExtendedBordismB M.boundary Z) (X : ExtendedBordismB ExtendedSurface.empty Z)
    {j₁ : M.manifold.carrier → X.toBordismB.carrier}
    {j₂ : W.toBordismB.carrier → X.toBordismB.carrier}
    (h : (⟨extendedNotation.1 M, extendedNotation.2.2.1 M⟩ :
      ExtendedBordismB ExtendedSurface.empty M.boundary).IsGluing W X j₁ j₂)
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ M.boundary.surface.carrier ℝ 1)}
    (hβ : M.boundary.surface.IsCupPairing (p := 1) (q := 1) ℝ β) :
    extendedNotation.2.2.1 (⟨Z, X.toBordismB, X.weight⟩ : ExtendedThreeManifold) =
      extendedNotation.2.2.1 M + W.weight -
        β.maslovIndexB (M.manifold.pushLagrangian ExtendedSurface.empty.lagrangian)
          (extendedNotation.2.1 M) (W.toBordismB.pullLagrangian Z.lagrangian) :=
  h.weight_eq hβ

/-- **Framing numbers of closed pieces add up**: if the underlying 3-manifold of `M` is closed,
the framing number of a gluing of `M` with an extended bordism `W`, their disjoint union, is
the framing number of `M` plus the weight of `W`. -/
theorem framingNumber_of_isGluing_of_isEmpty (M : ExtendedThreeManifold)
    [IsEmpty M.boundary.surface.carrier] {Z : ExtendedSurface}
    (W : ExtendedBordismB M.boundary Z) (X : ExtendedBordismB ExtendedSurface.empty Z)
    {j₁ : M.manifold.carrier → X.toBordismB.carrier}
    {j₂ : W.toBordismB.carrier → X.toBordismB.carrier}
    (h : (⟨extendedNotation.1 M, extendedNotation.2.2.1 M⟩ :
      ExtendedBordismB ExtendedSurface.empty M.boundary).IsGluing W X j₁ j₂) :
    extendedNotation.2.2.1 (⟨Z, X.toBordismB, X.weight⟩ : ExtendedThreeManifold) = extendedNotation.2.2.1 M + W.weight :=
  h.weight_eq_add_of_isEmpty

/-! ### Extended surfaces -/

/-- **The torus with the line of a non-zero class** `u` of its first cohomology: the underlying
surface is the torus, and a class lies in `L_Y` exactly when it is a multiple of `u`. -/
theorem extendedTorus_pieces {u : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1} (hu : u ≠ 0)
    (a : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1) :
    extendedNotation.2.2.2.1 (extendedTorus u hu) = flatTorus ∧
      (a ∈ extendedNotation.2.2.2.2.1 (extendedTorus u hu) ↔ ∃ r : ℝ, r • u = a) := by
  refine ⟨rfl, ?_⟩
  show a ∈ Submodule.span ℝ {u} ↔ _
  exact Submodule.mem_span_singleton

/-- **The underlying surface does not determine `L_Y`**: the torus with the line of the first
winding class and the torus with the line of the second one have the same underlying surface
and different Lagrangian subspaces. -/
theorem extendedTorus_lagrangian_ne :
    extendedNotation.2.2.2.1 (extendedTorus (windingClassOne ℝ) (windingClassOne_ne_zero ℝ)) =
        extendedNotation.2.2.2.1 (extendedTorus (windingClassTwo ℝ) (windingClassTwo_ne_zero ℝ)) ∧
      extendedNotation.2.2.2.2.1 (extendedTorus (windingClassOne ℝ) (windingClassOne_ne_zero ℝ)) ≠
        extendedNotation.2.2.2.2.1 (extendedTorus (windingClassTwo ℝ) (windingClassTwo_ne_zero ℝ)) :=
  ⟨rfl, BordismB.extendedTorus_lagrangian_ne⟩

/-- The empty extended surface has the empty surface for underlying surface and the zero
subspace for `L_Y`. -/
theorem empty_pieces :
    extendedNotation.2.2.2.1 ExtendedSurface.empty = ClosedOrientedManifold.empty 2 ∧
      extendedNotation.2.2.2.2.1 ExtendedSurface.empty = ⊥ :=
  ⟨rfl, rfl⟩

/-! ### No framing number given: extended 3-manifolds -/

/-- The pieces of the extended 3-manifold `(W, L)` given without a framing number: the
underlying 3-manifold is `W`, the Lagrangian subspace is `L`, and the framing number is `0`. -/
theorem ofManifold_pieces {S : ClosedOrientedManifold 2}
    (W : BordismB (ClosedOrientedManifold.empty 2) S)
    (L : Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1)) (hL : S.IsLagrangianB L) :
    extendedNotation.1 (extendedNotation.2.2.2.2.2.2.1 S W L hL) = W ∧ extendedNotation.2.1 (extendedNotation.2.2.2.2.2.2.1 S W L hL) = L ∧ extendedNotation.2.2.1 (extendedNotation.2.2.2.2.2.2.1 S W L hL) = 0 :=
  ⟨rfl, rfl, rfl⟩

/-- The boundary of the extended 3-manifold `(W, L)` given without a framing number is the
extended surface `(S, L)`: its underlying surface is the boundary surface `S` of `W`, and its
Lagrangian subspace is `L`. -/
theorem boundary_ofManifold_pieces {S : ClosedOrientedManifold 2}
    (W : BordismB (ClosedOrientedManifold.empty 2) S)
    (L : Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1)) (hL : S.IsLagrangianB L) :
    extendedNotation.2.2.2.1 (extendedNotation.2.2.2.2.2.2.1 S W L hL).boundary = S ∧ extendedNotation.2.2.2.2.1 (extendedNotation.2.2.2.2.2.2.1 S W L hL).boundary = L :=
  ⟨rfl, rfl⟩

/-- **The extended 3-manifolds given without a framing number are those of framing number
`0`**: an extended 3-manifold `M` is the pair `(M^♭, L_M)` exactly when `n_M = 0`. -/
theorem eq_ofManifold_iff (M : ExtendedThreeManifold) :
    M = extendedNotation.2.2.2.2.2.2.1 M.boundary.surface (extendedNotation.1 M) (extendedNotation.2.1 M) M.boundary.isLagrangian ↔ extendedNotation.2.2.1 M = 0 :=
  ⟨fun h => (congrArg ExtendedThreeManifold.framingNumber h).trans rfl, fun h => by
    obtain ⟨Y, W, n⟩ := M
    change n = 0 at h
    subst h
    rfl⟩

/-- **The 3-ball.**  The 3-ball `B³` with the zero subspace, given without a framing number, is
the triple `(B³, 0, 0)`: its boundary surface is the sphere `S²`, its Lagrangian subspace is
zero, its framing number is `0`, and its underlying 3-manifold is carried onto the closed unit
ball of space by a smooth injective map. -/
theorem exists_threeBall :
    ∃ (W : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.sphere 2))
      (h : (ClosedOrientedManifold.sphere 2).IsLagrangianB ⊥) (ι : W.carrier → ℝ × ℝ × ℝ),
      ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ ι ∧ Function.Injective ι ∧
        range ι = {p | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1} ∧
        extendedNotation.2.2.2.2.2.2.1 (ClosedOrientedManifold.sphere 2) W ⊥ h =
          ⟨⟨ClosedOrientedManifold.sphere 2, ⊥, h⟩, W, 0⟩ ∧
        extendedNotation.2.1 (extendedNotation.2.2.2.2.2.2.1 (ClosedOrientedManifold.sphere 2) W ⊥ h) = ⊥ ∧
        extendedNotation.2.2.1 (extendedNotation.2.2.2.2.2.2.1 (ClosedOrientedManifold.sphere 2) W ⊥ h) = 0 := by
  obtain ⟨W, ι, -, ⟨h1, h2, h3, -⟩, -, -⟩ := CGP.UnitBall.exists_ballBordism
  exact ⟨W, ClosedOrientedManifold.exists_isIntersectionForm_isLagrangian_sphere ⊥, ι, h1, h2,
    h3, rfl, rfl, rfl⟩

/-- The 3-sphere given without a framing number is the 3-sphere with the integer `0`, and it is
not the 3-sphere with the integer `1`. -/
theorem ofManifold_threeSphere :
    extendedNotation.2.2.2.2.2.2.1 (ClosedOrientedManifold.empty 2) (sphere 2) ⊥ ExtendedSurface.empty.isLagrangian =
        ⟨ExtendedSurface.empty, sphere 2, 0⟩ ∧
      extendedNotation.2.2.2.2.2.2.1 (ClosedOrientedManifold.empty 2) (sphere 2) ⊥ ExtendedSurface.empty.isLagrangian ≠
        ⟨ExtendedSurface.empty, sphere 2, 1⟩ :=
  ⟨rfl, fun h => zero_ne_one (congrArg ExtendedThreeManifold.weight h)⟩

/-- An extended bordism of weight `0` from the empty extended surface to `Z` is the extended
3-manifold given by its bordism and the Lagrangian subspace of `Z`, without a framing
number. -/
theorem mk_extendedBordismB_eq_ofManifold {Z : ExtendedSurface}
    (X : ExtendedBordismB ExtendedSurface.empty Z) (h : X.weight = 0) :
    (⟨Z, X.toBordismB, X.weight⟩ : ExtendedThreeManifold) =
      extendedNotation.2.2.2.2.2.2.1 Z.surface X.toBordismB (extendedNotation.2.2.2.2.1 Z) Z.isLagrangian := by
  rw [h]
  rfl

/-! ### Extended morphisms -/

section Morphism

variable {Y₁ Y₂ Y₃ : ExtendedSurface}

/-- An extended morphism is the pair of its class and its framing number, and two extended
morphisms are equal exactly when they have the same class and the same framing number. -/
theorem eq_mk_and_ext_iff (f g : ExtendedMorphism Y₁ Y₂) :
    f = (f.1, extendedNotation.2.2.2.2.2.1 Y₁ Y₂ f) ∧ (f = g ↔ f.1 = g.1 ∧ extendedNotation.2.2.2.2.2.1 Y₁ Y₂ f = extendedNotation.2.2.2.2.2.1 Y₁ Y₂ g) :=
  ⟨rfl, Prod.ext_iff⟩

/-- **The framing number of a composite** of extended morphisms: for every intersection form of
the last surface it is the sum of the two framing numbers and of Wall's triple index, for this
form, of the Lagrangian subspace of the first surface carried by the composite class, the
Lagrangian subspace of the middle surface carried by the second class, and the Lagrangian
subspace of the last surface. -/
theorem framingNumber_comp (g : ExtendedMorphism Y₂ Y₃) (f : ExtendedMorphism Y₁ Y₂)
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ Y₃.surface.carrier ℝ 1)}
    (hβ : Y₃.surface.IsCupPairing (p := 1) (q := 1) ℝ β)
    {A B C : Submodule ℝ (singularCohomologyB ℝ Y₃.surface.carrier ℝ 1)}
    (eA : (g.1.comp f.1).push (extendedNotation.2.2.2.2.1 Y₁) = A) (eB : g.1.push (extendedNotation.2.2.2.2.1 Y₂) = B)
    (eC : extendedNotation.2.2.2.2.1 Y₃ = C) (hA : ∀ a ∈ A, ∀ b ∈ A, β a b = 0)
    (hB : ∀ a ∈ B, ∀ b ∈ B, β a b = 0) (hC : ∀ a ∈ C, ∀ b ∈ C, β a b = 0) :
    extendedNotation.2.2.2.2.2.1 Y₁ Y₃ (g.comp f) = extendedNotation.2.2.2.2.2.1 Y₂ Y₃ g + extendedNotation.2.2.2.2.2.1 Y₁ Y₂ f + β.wallTripleIndex hA hB hC :=
  g.comp_snd f hβ eA eB eC hA hB hC

/-- Framing numbers add up when the first extended morphism carries Lagrangian subspace onto
Lagrangian subspace. -/
theorem framingNumber_comp_of_push_eq (g : ExtendedMorphism Y₂ Y₃) (f : ExtendedMorphism Y₁ Y₂)
    (h : f.1.push (extendedNotation.2.2.2.2.1 Y₁) = extendedNotation.2.2.2.2.1 Y₂) :
    extendedNotation.2.2.2.2.2.1 Y₁ Y₃ (g.comp f) = extendedNotation.2.2.2.2.2.1 Y₂ Y₃ g + extendedNotation.2.2.2.2.2.1 Y₁ Y₂ f :=
  g.comp_snd_of_push_eq f h

/-- **Framing numbers do not simply add up.**  On the torus let `L₁`, `L₂`, `L₃` be the lines
of the first winding class, of the second, and of their sum.  The composite of an extended
morphism `f` from `L₁` to `L₂` and an extended morphism `g` from `L₂` to `L₃`, both with the
class of the identity, has the framing number of `g` plus the framing number of `f` plus
`1`. -/
theorem framingNumber_comp_one_flatTorus
    (g : ExtendedMorphism (extendedTorus (windingClassTwo ℝ) (windingClassTwo_ne_zero ℝ))
      (extendedTorus (windingClassOne ℝ + windingClassTwo ℝ)
        windingClassOne_add_windingClassTwo_ne_zero))
    (f : ExtendedMorphism (extendedTorus (windingClassOne ℝ) (windingClassOne_ne_zero ℝ))
      (extendedTorus (windingClassTwo ℝ) (windingClassTwo_ne_zero ℝ)))
    (hg : g.1 = IsotopyClass.one flatTorus) (hf : f.1 = IsotopyClass.one flatTorus) :
    extendedNotation.2.2.2.2.2.1 _ _ (g.comp f) = extendedNotation.2.2.2.2.2.1 _ _ g + extendedNotation.2.2.2.2.2.1 _ _ f + 1 :=
  ExtendedMorphism.comp_one_flatTorus g f hg hf

/-- **The extended morphisms of the empty extended surface are the integers**: the framing
number is a bijection from them onto the integers, and the framing number of a composite is the
sum of the framing numbers. -/
theorem bijective_framingNumber_empty :
    Function.Bijective (extendedNotation.2.2.2.2.2.1 ExtendedSurface.empty ExtendedSurface.empty) ∧
      ∀ g f : ExtendedMorphism ExtendedSurface.empty ExtendedSurface.empty,
        extendedNotation.2.2.2.2.2.1 _ _ (g.comp f) = extendedNotation.2.2.2.2.2.1 _ _ g + extendedNotation.2.2.2.2.2.1 _ _ f :=
  ⟨⟨fun f g h => Prod.ext (ExtendedMorphism.comp_empty f g).1 h,
    fun n => ⟨(IsotopyClass.one ExtendedSurface.empty.surface, n), rfl⟩⟩,
    fun g f => (ExtendedMorphism.comp_empty g f).2⟩

/-! ### No framing number given: extended morphisms -/

/-- The extended morphism given by a class `c` without a framing number has the class `c` and
the framing number `0`. -/
theorem ofIsotopyClass_fst_and_framingNumber (c : IsotopyClass Y₁.surface Y₂.surface) :
    (extendedNotation.2.2.2.2.2.2.2 Y₁ Y₂ c).1 = c ∧ extendedNotation.2.2.2.2.2.1 Y₁ Y₂ (extendedNotation.2.2.2.2.2.2.2 Y₁ Y₂ c) = 0 :=
  ⟨rfl, rfl⟩

/-- **The extended morphisms given without a framing number are those of framing number `0`**:
an extended morphism is the one given by its class exactly when its framing number is `0`. -/
theorem eq_ofIsotopyClass_iff (f : ExtendedMorphism Y₁ Y₂) :
    f = extendedNotation.2.2.2.2.2.2.2 Y₁ Y₂ f.1 ↔ extendedNotation.2.2.2.2.2.1 Y₁ Y₂ f = 0 :=
  ⟨fun h => (congrArg ExtendedMorphism.framingNumber h).trans rfl, fun h => Prod.ext rfl h⟩

/-- **The identity is given without a framing number**: the extended morphism of the class of
the identity, with no framing number, is a unit for the composition of extended morphisms on
both sides. -/
theorem ofIsotopyClass_one_comp_and_comp (f : ExtendedMorphism Y₁ Y₂) :
    (extendedNotation.2.2.2.2.2.2.2 Y₂ Y₂ (IsotopyClass.one Y₂.surface)).comp f = f ∧
      f.comp (extendedNotation.2.2.2.2.2.2.2 Y₁ Y₁ (IsotopyClass.one Y₁.surface)) = f :=
  ExtendedMorphism.one_comp_and_comp_one f

/-- If the class `c` carries Lagrangian subspace onto Lagrangian subspace, the composite of the
extended morphisms given by `c` and by a class `d`, without framing numbers, is the extended
morphism given by the composite class, without a framing number. -/
theorem ofIsotopyClass_comp_of_push_eq (d : IsotopyClass Y₂.surface Y₃.surface)
    (c : IsotopyClass Y₁.surface Y₂.surface) (h : c.push (extendedNotation.2.2.2.2.1 Y₁) = extendedNotation.2.2.2.2.1 Y₂) :
    (extendedNotation.2.2.2.2.2.2.2 Y₂ Y₃ d).comp (extendedNotation.2.2.2.2.2.2.2 Y₁ Y₂ c) = extendedNotation.2.2.2.2.2.2.2 Y₁ Y₃ (d.comp c) :=
  Prod.ext rfl ((ExtendedMorphism.comp_snd_of_push_eq (Y₁ := Y₁) (Y₂ := Y₂) (Y₃ := Y₃) (d, 0) (c, 0)
    h).trans (add_zero 0))

/-- **The extended morphisms given without a framing number are not closed under
composition.**  On the torus, with the lines of the first winding class, of the second and of
their sum, the composite of the two extended morphisms given by the class of the identity,
without framing numbers, has the framing number `1`. -/
theorem framingNumber_ofIsotopyClass_comp_flatTorus :
    extendedNotation.2.2.2.2.2.1 _ _
        ((extendedNotation.2.2.2.2.2.2.2 (extendedTorus (windingClassTwo ℝ) (windingClassTwo_ne_zero ℝ))
            (extendedTorus (windingClassOne ℝ + windingClassTwo ℝ)
              windingClassOne_add_windingClassTwo_ne_zero)
            (IsotopyClass.one flatTorus)).comp
          (extendedNotation.2.2.2.2.2.2.2 (extendedTorus (windingClassOne ℝ) (windingClassOne_ne_zero ℝ))
            (extendedTorus (windingClassTwo ℝ) (windingClassTwo_ne_zero ℝ))
            (IsotopyClass.one flatTorus))) =
      1 :=
  (ExtendedMorphism.comp_one_flatTorus (IsotopyClass.one flatTorus, 0)
    (IsotopyClass.one flatTorus, 0) rfl rfl).trans (by norm_num)

end Morphism

end BordismB.ExtendedNotationSanity
