/-
Tests for extended surfaces and extended bordisms.
-/
import Canon.Bordism.Extended
import Canon.Bordism.Circle
import Canon.Bordism.TwoDim
import Canon.Lemmas.Bordism.CarriedLagrangian
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.CircleReduction
import Canon.Lemmas.Bordism.CylinderEnds
import Canon.Lemmas.Bordism.IntersectionFormEnds
import Canon.Lemmas.Bordism.MappingCylinderIsotopy
import Canon.Lemmas.Bordism.MaslovSum
import Canon.Lemmas.Bordism.SphereLagrangian
import Canon.Lemmas.Bordism.SumLagrangian
import Canon.Lemmas.Bordism.TwoDim
import Canon.Lemmas.Bordism.TorusCohomology
import Canon.Lemmas.Bordism.TorusIntersectionForm
import Canon.Lemmas.Checks.BordismB.HomologyLagrangian
import Canon.Lemmas.FurtherTheory.SMoveTorus.Gluing
import Canon.Lemmas.FurtherNotions.SurgeryHQFT.SolidTorus
import Canon.Bordism.Glue
import Canon.Lemmas.Bordism.Reverse
import Canon.Lemmas.SingularCohomology.One
import Canon.Lemmas.Manifold.TorusMatrixCohomology
import Canon.Lemmas.RelativeCohomology.TriadCup
import Canon.Lemmas.Manifold.FundamentalCycleMaps
import Canon.LinearAlgebra.MaslovIndex.Sanity
import Canon.FurtherNotions.SurfaceUnion.Morphism

/-!
# Tests for extended surfaces and extended bordisms

* The Lagrangian subspace of an extended surface is its own orthogonal for an intersection form
  of the surface, which is alternating.  A surface has only one intersection form, so a subspace
  is Lagrangian for the surface exactly when it is so for any given intersection form.
* The 2-sphere with the zero subspace is an extended surface with points; the first real
  cohomology of the torus is not zero, so the torus with the zero subspace is not an extended
  surface: the Lagrangian subspace of an extended surface with non-zero cohomology is not zero.
* A surface without points has one Lagrangian subspace, zero; the empty extended surface is such
  a surface.  The Lagrangian subspace of a disjoint union consists of the classes whose
  restrictions lie in the two given subspaces.  The disjoint union of extended surfaces is
  commutative and associative and has the empty extended surface as a unit: the canonical
  diffeomorphisms of disjoint unions carry Lagrangian subspace to Lagrangian subspace.  The
  Lagrangian subspace of a disjoint union is not zero as soon as that of one of the two
  surfaces is not.
* Carrying subspaces through a bordism: membership, monotonicity, the reversed bordism carries
  back what the bordism carries forth, and a subspace is recovered up to the classes that do not
  extend over the bordism.
* Isotropy: classes of the two ends of a bordism which are homologous in it have the same
  intersection numbers, so a subspace on which the intersection form vanishes is carried, in
  either direction, to such a subspace, and the three subspaces of the Maslov index of a gluing
  are isotropic.
* Cylinders: a subspace carried through a cylinder, in either direction, is the subspace itself;
  over the circle the zero subspace and the whole cohomology are two different subspaces carried
  to themselves.  A mapping cylinder transports subspaces by the diffeomorphism, and a disjoint
  union of bordisms carries a direct sum of subspaces piece by piece.
* The disc: no class of the circle other than zero extends over the disc, so the disc carries
  every subspace to the zero subspace of the cohomology of the circle, and the reversed disc
  carries every subspace back to it; the cylinder over the circle does not.
* Closed extended 3-manifolds: the 3-sphere with any weight.  Different weights give different
  extended bordisms.
* Gluing: the underlying bordisms are glued by the same maps, two extended bordisms have a gluing
  for every intersection form of the middle surface, and along a surface without points the
  weights add up, the Maslov index being zero.  The weight of a gluing is given by every
  intersection form of the middle surface, and two gluings of the same pieces have the same
  weight.
* Gluing the cylinder between two Lagrangian subspaces changes the weight by a Maslov index, and
  gluing the cylinder over an extended surface does not change it; the cylinder over the
  2-sphere glued to itself, a gluing along a surface with points.  Going from a Lagrangian
  subspace to another one and back gives the weight zero.
* Disjoint unions add weights; reversal negates the weight and is an involution on weights.
  Reversing an extended bordism twice gives it back, and the reversal of a disjoint union is the
  disjoint union of the reversals.  The double of an extended bordism, a gluing with its
  reversal, has the weight `0`; gluing the disjoint union of two cylinders to a disjoint union
  gives the sum of the two weights; disjoint unions of 3-spheres glue with the sum of all
  weights, and a 3-sphere glued to a reversed 3-sphere with the difference of the weights.
* The interchange law: the disjoint union of two gluings is a gluing of the disjoint unions, by
  the disjoint unions of the maps, when the first real cohomology of the two middle surfaces has
  finite dimension; the Maslov index is additive on direct sums, so that the weights of a
  disjoint union add up with no correction term, and every gluing of the disjoint unions has the
  sum of the weights of the two gluings.
* Associativity: a gluing carries subspaces through its two pieces one after the other, and three
  extended bordisms glued in the two orders have the same weight.
* The torus: every line of its first cohomology is Lagrangian, so the torus with such a line is
  an extended surface of genus one, and the lines of the two winding classes give two different
  ones; the zero subspace is not Lagrangian.  Every intersection form of the torus is `1` on
  the first and the second winding class, and every gluing of the cylinders between the lines of
  the first winding class, of the second and of their sum has the weight `1`: a gluing with a
  non-zero Maslov index, which fixes the sign of the correction term; the cylinder over the
  torus with the weight `1` is such a gluing.  The first cohomology of the torus has finite
  dimension, and the disjoint unions of these two cylinders with 3-spheres of weights `n` and `n'`
  glue with the weight `1 + n + n'`.
* The disjoint union of two extended tori: the Lagrangian subspace of the torus with the line
  of the first winding class and the torus with the line of the second contains a class which
  is the first winding class on the first torus and zero on the second, and no class which is
  the second winding class on the first torus.  Two Lagrangian subspaces of one surface, taken
  in the two orders, give disjoint unions with the same surface and different Lagrangian
  subspaces, so the exchange of the two tori does not carry the Lagrangian subspace to itself:
  the disjoint union is commutative only through the exchange.
* Mapping cylinders: the mapping cylinder of the identity between two Lagrangian subspaces is
  the cylinder between them, and the bordism of a mapping cylinder is equivalent to the cylinder
  over the source with its outgoing end read through the diffeomorphism, so that the choice of
  the model does not matter.  Its two ends; it transports subspaces by the diffeomorphism, in
  both directions.  Isotopic diffeomorphisms have equivalent mapping cylinders.  Mapping
  cylinders compose as diffeomorphisms do, a gluing of two of them having the weight minus a
  Maslov index, which is `0` when the first carries Lagrangian subspace to Lagrangian subspace:
  the exchange of the two summands of a disjoint union and the exchange back glue to the cylinder
  with the weight `0`, while the mapping cylinders of the identity of the torus between the three
  lines above glue with the weight `1`.  The mapping cylinder of the exchange of two copies of a
  surface with points, such as the 2-sphere, is not equivalent to the cylinder.
* The Dehn twist `(x, y) ↦ (x + y, y)` of the torus, a diffeomorphism of a connected surface
  which is not the identity: equivalent bordisms carry the same subspaces, and the mapping
  cylinder of the twist carries the line of the sum of the two winding classes to the line of
  the first, so it is not equivalent to the cylinder over the torus.  Glued to the cylinder from
  the line of the second winding class to the line of the sum, the mapping cylinder of the twist
  gives the weight `1` where the cylinder gives the weight `0`; the mapping cylinders of the
  twist and of its inverse glue to the cylinder with the weight `0`.
* Diffeomorphisms and Lagrangian subspaces: the intersection form is natural under
  orientation-preserving diffeomorphisms, so a diffeomorphism carries Lagrangian subspaces to
  Lagrangian subspaces, and the subspaces carried through a mapping cylinder, in either
  direction, from a Lagrangian subspace are Lagrangian.  The cylinders between the three lines
  of the torus in the opposite order glue with the weight `-1`.
* Surfaces with boundary circles, which are stored through the closed surfaces obtained by
  capping the circles: two of them have a disjoint union, whose capped surface is the disjoint
  union of the two capped surfaces, for example two annuli side by side; when there are no
  circles this is the disjoint union of extended surfaces.  Two maps have a disjoint union, which
  acts as the two maps side by side and has the sum of the two integers; for diffeomorphisms of
  closed surfaces its mapping cylinder is the disjoint union of the two mapping cylinders.
* All bordisms carry Lagrangian subspaces to Lagrangian subspaces, in either direction.  In the
  first homology this is `(f₊)⁻¹ (f₋ (L))` for the inclusions `f₋` and `f₊` of the ends.  A filling
  of a surface makes it an extended surface, by the classes which bound.  The solid torus gives
  the line of the classes of the torus which vanish on the meridian.
-/

namespace BordismB

open scoped Manifold ContDiff
open AlgebraicTopology CategoryTheory Simplicial Opposite

section Surface

/-- The Lagrangian subspace of an extended surface is its own orthogonal for an intersection
form of the surface, and this form is alternating. -/
theorem ExtendedSurface.exists_isAlt_and_mem_lagrangian_iff (S : ExtendedSurface) :
    ∃ β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1),
      S.surface.IsCupPairing (p := 1) (q := 1) ℝ β ∧ β.IsAlt ∧
      ∀ a, a ∈ S.lagrangian ↔ ∀ b ∈ S.lagrangian, β a b = 0 := by
  obtain ⟨β, hβ, hL⟩ := S.isLagrangian
  exact ⟨β, hβ, hβ.isAlt, hL.mem_iff hβ.isAlt⟩

/-- The intersection form vanishes on the Lagrangian subspace of an extended surface. -/
theorem ExtendedSurface.exists_apply_eq_zero (S : ExtendedSurface) :
    ∃ β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1),
      S.surface.IsCupPairing (p := 1) (q := 1) ℝ β ∧
      ∀ a ∈ S.lagrangian, ∀ b ∈ S.lagrangian, β a b = 0 := by
  obtain ⟨β, hβ, hL⟩ := S.isLagrangian
  exact ⟨β, hβ, hL.1⟩

/-- **The choice of the intersection form does not matter.**  A closed oriented surface has only
one intersection form, so a subspace is Lagrangian for the surface exactly when it is a
Lagrangian subspace for this form. -/
theorem ClosedOrientedManifold.isLagrangian_iff_of_isIntersectionForm
    {S : ClosedOrientedManifold 2}
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S.carrier ℝ 1)}
    (hβ : S.IsCupPairing (p := 1) (q := 1) ℝ β)
    (L : Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1)) :
    S.IsLagrangianB L ↔ β.IsLagrangianB L :=
  ⟨fun ⟨_, hβ', hL⟩ => hβ'.eq hβ ▸ hL, fun hL => ⟨β, hβ, hL⟩⟩

/-- The Lagrangian subspace of an extended surface is a Lagrangian subspace for every
intersection form of the surface, and it is its own orthogonal for it. -/
theorem ExtendedSurface.isLagrangian_of_isIntersectionForm (S : ExtendedSurface)
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1)}
    (hβ : S.surface.IsCupPairing (p := 1) (q := 1) ℝ β) :
    β.IsLagrangianB S.lagrangian ∧ ∀ a, a ∈ S.lagrangian ↔ ∀ b ∈ S.lagrangian, β a b = 0 :=
  have h := (ClosedOrientedManifold.isLagrangian_iff_of_isIntersectionForm hβ _).1 S.isLagrangian
  ⟨h, h.mem_iff hβ.isAlt⟩

/-- The first real cohomology of a surface without points is zero. -/
theorem subsingleton_singularCohomology_one_of_isEmpty (S : ClosedOrientedManifold 2)
    [IsEmpty S.carrier] : Subsingleton (singularCohomologyB ℝ S.carrier ℝ 1) := by
  have : IsEmpty ((TopCat.toSSet.obj (TopCat.of S.carrier)) _⦋1⦌) := isEmpty_singularSimplex 1
  unfold singularCohomologyB
  infer_instance

/-- An extended surface without points has the zero Lagrangian subspace. -/
theorem ExtendedSurface.lagrangian_eq_bot_of_isEmpty (S : ExtendedSurface)
    [IsEmpty S.surface.carrier] : S.lagrangian = ⊥ := by
  have := subsingleton_singularCohomology_one_of_isEmpty S.surface
  exact Subsingleton.elim _ _

/-- The empty extended surface is the empty surface with the zero subspace. -/
theorem ExtendedSurface.empty_lagrangian : ExtendedSurface.empty.lagrangian = ⊥ :=
  rfl

/-- The surface of a disjoint union of extended surfaces is the disjoint union of the
surfaces. -/
theorem ExtendedSurface.sum_surface (S S' : ExtendedSurface) :
    (S.sum S').surface = S.surface.sum S'.surface :=
  rfl

/-- A class of a disjoint union lies in the Lagrangian subspace exactly when its restrictions to
the two surfaces lie in their Lagrangian subspaces. -/
theorem ExtendedSurface.mem_sum_lagrangian_iff (S S' : ExtendedSurface)
    (c : singularCohomologyB ℝ (S.sum S').surface.carrier ℝ 1) :
    c ∈ (S.sum S').lagrangian ↔
      singularCohomologyB.map ℝ ℝ 1 (⟨Sum.inl, continuous_inl⟩ :
          C(S.surface.carrier, (S.surface.sum S'.surface).carrier)) c ∈ S.lagrangian ∧
        singularCohomologyB.map ℝ ℝ 1 (⟨Sum.inr, continuous_inr⟩ :
          C(S'.surface.carrier, (S.surface.sum S'.surface).carrier)) c ∈ S'.lagrangian :=
  Iff.rfl

/-- The Lagrangian subspace of an extended surface whose first real cohomology is not zero is
not the zero subspace: the intersection form is alternating, so the line spanned by a non-zero
class is isotropic, and the zero subspace is not a maximal isotropic subspace. -/
theorem ExtendedSurface.lagrangian_ne_bot (S : ExtendedSurface)
    [Nontrivial (singularCohomologyB ℝ S.surface.carrier ℝ 1)] : S.lagrangian ≠ ⊥ := by
  intro h
  obtain ⟨β, hβ, hL⟩ := S.isLagrangian
  obtain ⟨a, ha⟩ := exists_ne (0 : singularCohomologyB ℝ S.surface.carrier ℝ 1)
  refine ha ((Submodule.mem_bot ℝ).1 ?_)
  rw [← h]
  refine (hL.mem_iff hβ.isAlt a).2 fun b hb => ?_
  rw [h] at hb
  rw [(Submodule.mem_bot ℝ).1 hb, map_zero]

/-- The first real cohomology of the torus is not zero, so its zero subspace is not Lagrangian:
the torus with the zero subspace is not an extended surface. -/
theorem not_isLagrangian_torus_bot : ¬ CircleWitness.torus.IsLagrangianB ⊥ := fun h => by
  have : Nontrivial (singularCohomologyB ℝ CircleWitness.torus.carrier ℝ 1) :=
    Manifold.nontrivial_singularCohomology_one_torusOverEuclidean
  exact ExtendedSurface.lagrangian_ne_bot ⟨CircleWitness.torus, ⊥, h⟩ rfl

/-- The 2-sphere with the zero subspace of its first real cohomology, an extended surface with
points. -/
noncomputable abbrev extendedTwoSphere : ExtendedSurface where
  surface := ClosedOrientedManifold.sphere 2
  lagrangian := ⊥
  isLagrangian := ClosedOrientedManifold.exists_isIntersectionForm_isLagrangian_sphere ⊥

/-- The extended 2-sphere has a point. -/
theorem nonempty_extendedTwoSphere_carrier : Nonempty extendedTwoSphere.surface.carrier :=
  ClosedOrientedManifold.nonempty_sphere_carrier 2

/-- On the 2-sphere every subspace of the first real cohomology is Lagrangian, and it is the
zero subspace. -/
theorem isLagrangian_sphere
    (L : Submodule ℝ (singularCohomologyB ℝ (ClosedOrientedManifold.sphere 2).carrier ℝ 1)) :
    (ClosedOrientedManifold.sphere 2).IsLagrangianB L ∧ L = ⊥ := by
  have : Subsingleton (singularCohomologyB ℝ (ClosedOrientedManifold.sphere 2).carrier ℝ 1) :=
    subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
  exact ⟨ClosedOrientedManifold.exists_isIntersectionForm_isLagrangian_sphere L,
    Subsingleton.elim _ _⟩

/-- A disjoint union of extended surfaces has a point if the second surface has one. -/
theorem ExtendedSurface.nonempty_sum_carrier_right (S S' : ExtendedSurface)
    [Nonempty S'.surface.carrier] : Nonempty (S.sum S').surface.carrier :=
  ‹Nonempty S'.surface.carrier›.map Sum.inr

/-- A disjoint union of extended surfaces has a point if the first surface has one. -/
theorem ExtendedSurface.nonempty_sum_carrier_left (S S' : ExtendedSurface)
    [Nonempty S.surface.carrier] : Nonempty (S.sum S').surface.carrier :=
  ‹Nonempty S.surface.carrier›.map Sum.inl

/-- The disjoint union of extended surfaces is commutative: the exchange `S ⊔ S' ≃ S' ⊔ S`
carries Lagrangian subspace to Lagrangian subspace.  The classes of `S' ⊔ S` in its Lagrangian
subspace are those whose pull-back along the exchange lies in the Lagrangian subspace of
`S ⊔ S'`. -/
theorem ExtendedSurface.sum_lagrangian_comap_sumComm (S S' : ExtendedSurface) :
    (S.sum S').lagrangian.comap (singularCohomologyB.map ℝ ℝ 1
        ⟨ClosedOrientedManifold.sumComm S.surface S'.surface,
          (ClosedOrientedManifold.sumComm S.surface S'.surface).continuous⟩) =
      (S'.sum S).lagrangian :=
  sumLagrangian_comap_sumComm S.lagrangian S'.lagrangian

/-- The disjoint union of extended surfaces is associative: the classes of `S ⊔ (S' ⊔ S'')` in
its Lagrangian subspace are those whose pull-back along `(S ⊔ S') ⊔ S'' ≃ S ⊔ (S' ⊔ S'')` lies
in the Lagrangian subspace of `(S ⊔ S') ⊔ S''`. -/
theorem ExtendedSurface.sum_lagrangian_comap_sumAssoc (S S' S'' : ExtendedSurface) :
    ((S.sum S').sum S'').lagrangian.comap (singularCohomologyB.map ℝ ℝ 1
        ⟨ClosedOrientedManifold.sumAssoc S.surface S'.surface S''.surface,
          (ClosedOrientedManifold.sumAssoc S.surface S'.surface S''.surface).continuous⟩) =
      (S.sum (S'.sum S'')).lagrangian :=
  sumLagrangian_comap_sumAssoc S.lagrangian S'.lagrangian S''.lagrangian

/-- The empty extended surface is a left unit for the disjoint union: the classes of `S` in its
Lagrangian subspace are those whose pull-back along `∅ ⊔ S ≃ S` lies in the Lagrangian subspace
of `∅ ⊔ S`. -/
theorem ExtendedSurface.empty_sum_lagrangian_comap_emptySum (S : ExtendedSurface) :
    (ExtendedSurface.empty.sum S).lagrangian.comap (singularCohomologyB.map ℝ ℝ 1
        ⟨ClosedOrientedManifold.emptySum S.surface,
          (ClosedOrientedManifold.emptySum S.surface).continuous⟩) =
      S.lagrangian :=
  sumLagrangian_comap_emptySum S.lagrangian

/-- The empty extended surface is a right unit for the disjoint union: the classes of `S` in its
Lagrangian subspace are those whose pull-back along `S ⊔ ∅ ≃ S` lies in the Lagrangian subspace
of `S ⊔ ∅`. -/
theorem ExtendedSurface.sum_empty_lagrangian_comap_sumEmpty (S : ExtendedSurface) :
    (S.sum ExtendedSurface.empty).lagrangian.comap (singularCohomologyB.map ℝ ℝ 1
        ⟨ClosedOrientedManifold.sumEmpty S.surface,
          (ClosedOrientedManifold.sumEmpty S.surface).continuous⟩) =
      S.lagrangian :=
  sumLagrangian_comap_sumEmpty S.lagrangian

/-- The empty extended surface is a unit for the disjoint union: there is an
orientation-preserving diffeomorphism of the surface of `S ⊔ ∅` onto the surface of `S` which
carries Lagrangian subspace to Lagrangian subspace.  In particular the empty extended surface
adds no point to `S`. -/
theorem ExtendedSurface.exists_sum_empty_diffeomorph (S : ExtendedSurface) :
    ∃ f : (S.sum ExtendedSurface.empty).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier,
      (S.sum ExtendedSurface.empty).surface.orientation.Preserves S.surface.orientation f ∧
        (S.sum ExtendedSurface.empty).lagrangian.comap
            (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) = S.lagrangian :=
  ⟨ClosedOrientedManifold.sumEmpty S.surface, ClosedOrientedManifold.preserves_sumEmpty S.surface,
    sumLagrangian_comap_sumEmpty S.lagrangian⟩

/-- The Lagrangian subspace of the disjoint union of the 2-sphere and an extended surface `S`
consists of the classes whose restriction to `S` lies in the Lagrangian subspace of `S`: the
2-sphere has no first cohomology. -/
theorem ExtendedSurface.mem_extendedTwoSphere_sum_lagrangian_iff (S : ExtendedSurface)
    (c : singularCohomologyB ℝ (extendedTwoSphere.sum S).surface.carrier ℝ 1) :
    c ∈ (extendedTwoSphere.sum S).lagrangian ↔
      singularCohomologyB.map ℝ ℝ 1 (⟨Sum.inr, continuous_inr⟩ :
        C(S.surface.carrier, (extendedTwoSphere.surface.sum S.surface).carrier)) c ∈
          S.lagrangian := by
  have : Subsingleton (singularCohomologyB ℝ (ClosedOrientedManifold.sphere 2).carrier ℝ 1) :=
    subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
  rw [ExtendedSurface.mem_sum_lagrangian_iff]
  exact ⟨fun h => h.2, fun h => ⟨(Submodule.mem_bot ℝ).2 (Subsingleton.elim _ _), h⟩⟩

/-- The Lagrangian subspace of a disjoint union contains the Lagrangian subspace of the second
surface, extended by zero: if the Lagrangian subspace of `S'` is not zero, neither is that of
`S ⊔ S'`, whatever the first surface. -/
theorem ExtendedSurface.sum_lagrangian_ne_bot_right (S S' : ExtendedSurface)
    (h : S'.lagrangian ≠ ⊥) : (S.sum S').lagrangian ≠ ⊥ := by
  intro h0
  obtain ⟨a, ha, ha0⟩ := (Submodule.ne_bot_iff _).1 h
  obtain ⟨b, hb1, hb2⟩ := singularCohomologyB.exists_map_inr_eq_and_map_inl_eq_zero
    (X := S.surface.carrier) ℝ ℝ 1 a
  have hb : b ∈ (S.sum S').lagrangian :=
    (ExtendedSurface.mem_sum_lagrangian_iff S S' b).2
      ⟨by erw [hb2]; exact S.lagrangian.zero_mem, by erw [hb1]; exact ha⟩
  have hb0 : b = 0 := (Submodule.eq_bot_iff _).1 h0 b hb
  exact ha0 (hb1.symm.trans ((congrArg _ hb0).trans (map_zero _)))

/-- The Lagrangian subspace of a disjoint union contains the Lagrangian subspace of the first
surface, extended by zero: if the Lagrangian subspace of `S` is not zero, neither is that of
`S ⊔ S'`, whatever the second surface. -/
theorem ExtendedSurface.sum_lagrangian_ne_bot_left (S S' : ExtendedSurface)
    (h : S.lagrangian ≠ ⊥) : (S.sum S').lagrangian ≠ ⊥ := by
  intro h0
  obtain ⟨a, ha, ha0⟩ := (Submodule.ne_bot_iff _).1 h
  obtain ⟨b, hb1, hb2⟩ := singularCohomologyB.exists_map_inl_eq_and_map_inr_eq_zero
    (Y := S'.surface.carrier) ℝ ℝ 1 a
  have hb : b ∈ (S.sum S').lagrangian :=
    (ExtendedSurface.mem_sum_lagrangian_iff S S' b).2
      ⟨by erw [hb1]; exact ha, by erw [hb2]; exact S'.lagrangian.zero_mem⟩
  have hb0 : b = 0 := (Submodule.eq_bot_iff _).1 h0 b hb
  exact ha0 (hb1.symm.trans ((congrArg _ hb0).trans (map_zero _)))

end Surface

section Carry

variable {m : ℕ} {M N : ClosedOrientedManifold m} (W : BordismB M N)

/-- A class of the outgoing end lies in the subspace carried through the bordism exactly when it
is the restriction of a class of the bordism whose restriction to the incoming end lies in the
given subspace. -/
theorem mem_pushLagrangian_iff (L : Submodule ℝ (singularCohomologyB ℝ M.carrier ℝ 1))
    (b : singularCohomologyB ℝ N.carrier ℝ 1) :
    b ∈ W.pushLagrangian L ↔ ∃ c : singularCohomologyB ℝ W.carrier ℝ 1,
      singularCohomologyB.map ℝ ℝ 1 W.inEnd c ∈ L ∧ singularCohomologyB.map ℝ ℝ 1 W.outEnd c = b :=
  Iff.rfl

/-- A class of the incoming end lies in the subspace carried back through the bordism exactly
when it is the restriction of a class of the bordism whose restriction to the outgoing end lies
in the given subspace. -/
theorem mem_pullLagrangian_iff (L : Submodule ℝ (singularCohomologyB ℝ N.carrier ℝ 1))
    (a : singularCohomologyB ℝ M.carrier ℝ 1) :
    a ∈ W.pullLagrangian L ↔ ∃ c : singularCohomologyB ℝ W.carrier ℝ 1,
      singularCohomologyB.map ℝ ℝ 1 W.outEnd c ∈ L ∧ singularCohomologyB.map ℝ ℝ 1 W.inEnd c = a :=
  Iff.rfl

/-- Carrying subspaces through a bordism is monotone. -/
theorem pushLagrangian_mono {L L' : Submodule ℝ (singularCohomologyB ℝ M.carrier ℝ 1)}
    (h : L ≤ L') : W.pushLagrangian L ≤ W.pushLagrangian L' :=
  Submodule.map_mono (Submodule.comap_mono h)

/-- Carrying subspaces back through a bordism is monotone. -/
theorem pullLagrangian_mono {L L' : Submodule ℝ (singularCohomologyB ℝ N.carrier ℝ 1)}
    (h : L ≤ L') : W.pullLagrangian L ≤ W.pullLagrangian L' :=
  Submodule.map_mono (Submodule.comap_mono h)

/-- The whole cohomology of the incoming end is carried to the classes of the outgoing end which
extend over the bordism. -/
theorem pushLagrangian_top :
    W.pushLagrangian ⊤ = LinearMap.range (singularCohomologyB.map ℝ ℝ 1 W.outEnd) := by
  rw [pushLagrangian, Submodule.comap_top, Submodule.map_top]

/-- The whole cohomology of the outgoing end is carried back to the classes of the incoming end
which extend over the bordism. -/
theorem pullLagrangian_top :
    W.pullLagrangian ⊤ = LinearMap.range (singularCohomologyB.map ℝ ℝ 1 W.inEnd) := by
  rw [pullLagrangian, Submodule.comap_top, Submodule.map_top]

/-- The reversed bordism carries forth what the bordism carries back. -/
theorem pushLagrangian_reverse (L : Submodule ℝ (singularCohomologyB ℝ N.carrier ℝ 1)) :
    W.reverse.pushLagrangian L = W.pullLagrangian L :=
  rfl

/-- The reversed bordism carries back what the bordism carries forth. -/
theorem pullLagrangian_reverse (L : Submodule ℝ (singularCohomologyB ℝ M.carrier ℝ 1)) :
    W.reverse.pullLagrangian L = W.pushLagrangian L :=
  rfl

/-- A subspace carried through a bordism and back contains its classes which extend over the
bordism. -/
theorem inf_range_le_pullLagrangian_pushLagrangian
    (L : Submodule ℝ (singularCohomologyB ℝ M.carrier ℝ 1)) :
    L ⊓ LinearMap.range (singularCohomologyB.map ℝ ℝ 1 W.inEnd) ≤
      W.pullLagrangian (W.pushLagrangian L) := by
  rintro a ⟨ha, c, rfl⟩
  exact ⟨c, ⟨c, ha, rfl⟩, rfl⟩

/-- A subspace carried back through a bordism and forth again lies in the subspace, up to the
classes of the bordism which vanish on the outgoing end: if two classes of the bordism have the
same restriction to the outgoing end, they are carried to the same class. -/
theorem pushLagrangian_pullLagrangian_le
    (L : Submodule ℝ (singularCohomologyB ℝ N.carrier ℝ 1))
    (h : Function.Injective (singularCohomologyB.map ℝ ℝ 1 W.inEnd)) :
    W.pushLagrangian (W.pullLagrangian L) ≤ L := by
  rintro b ⟨c, ⟨c', hc', hcc'⟩, rfl⟩
  rw [← h hcc']
  exact hc'

end Carry

section Isotropy

variable {M N : ClosedOrientedManifold 2} (W : BordismB M N)
  {βM : LinearMap.BilinForm ℝ (singularCohomologyB ℝ M.carrier ℝ 1)}
  {βN : LinearMap.BilinForm ℝ (singularCohomologyB ℝ N.carrier ℝ 1)}

/-- **Classes of the two ends which are homologous in the bordism have the same intersection
numbers**: on the restrictions of two classes of a bordism of surfaces to its two ends, the
intersection forms of the two ends agree. -/
theorem apply_map_outEnd_eq_apply_map_inEnd (hM : M.IsCupPairing (p := 1) (q := 1) ℝ βM)
    (hN : N.IsCupPairing (p := 1) (q := 1) ℝ βN) (c c' : singularCohomologyB ℝ W.carrier ℝ 1) :
    βN (singularCohomologyB.map ℝ ℝ 1 W.outEnd c) (singularCohomologyB.map ℝ ℝ 1 W.outEnd c') =
      βM (singularCohomologyB.map ℝ ℝ 1 W.inEnd c) (singularCohomologyB.map ℝ ℝ 1 W.inEnd c') :=
  intersectionForm_map_outEnd (k := 1) W hM hN c c'

/-- **Carrying a subspace through a bordism keeps it isotropic**: if the intersection form of
the incoming surface vanishes on a subspace, the intersection form of the outgoing surface
vanishes on the subspace carried through the bordism.  This is the first half of the statement
that a Lagrangian subspace is carried to a Lagrangian subspace. -/
theorem pushLagrangian_apply_eq_zero (hM : M.IsCupPairing (p := 1) (q := 1) ℝ βM)
    (hN : N.IsCupPairing (p := 1) (q := 1) ℝ βN)
    {L : Submodule ℝ (singularCohomologyB ℝ M.carrier ℝ 1)} (hL : ∀ a ∈ L, ∀ b ∈ L, βM a b = 0) :
    ∀ a ∈ W.pushLagrangian L, ∀ b ∈ W.pushLagrangian L, βN a b = 0 := by
  rintro _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩
  rw [apply_map_outEnd_eq_apply_map_inEnd W hM hN]
  exact hL _ hc _ hc'

/-- Carrying a subspace back through a bordism keeps it isotropic. -/
theorem pullLagrangian_apply_eq_zero (hM : M.IsCupPairing (p := 1) (q := 1) ℝ βM)
    (hN : N.IsCupPairing (p := 1) (q := 1) ℝ βN)
    {L : Submodule ℝ (singularCohomologyB ℝ N.carrier ℝ 1)} (hL : ∀ a ∈ L, ∀ b ∈ L, βN a b = 0) :
    ∀ a ∈ W.pullLagrangian L, ∀ b ∈ W.pullLagrangian L, βM a b = 0 := by
  rintro _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩
  rw [← apply_map_outEnd_eq_apply_map_inEnd W hM hN]
  exact hL _ hc _ hc'

/-- A Lagrangian subspace of the incoming surface is carried to an isotropic subspace of the
outgoing surface, whatever the intersection form taken for the latter. -/
theorem pushLagrangian_apply_eq_zero_of_isLagrangian
    {L : Submodule ℝ (singularCohomologyB ℝ M.carrier ℝ 1)} (hL : M.IsLagrangianB L)
    (hN : N.IsCupPairing (p := 1) (q := 1) ℝ βN) :
    ∀ a ∈ W.pushLagrangian L, ∀ b ∈ W.pushLagrangian L, βN a b = 0 := by
  obtain ⟨β, hβ, hL⟩ := hL
  exact pushLagrangian_apply_eq_zero W hβ hN hL.1

/-- The classes of the outgoing surface which extend over the bordism to classes vanishing on
the incoming surface are orthogonal to all the classes which extend over the bordism: in terms
of homology, a class which bounds in the bordism does not meet the classes coming from the other
end. -/
theorem pushLagrangian_bot_le_orthogonal (hM : M.IsCupPairing (p := 1) (q := 1) ℝ βM)
    (hN : N.IsCupPairing (p := 1) (q := 1) ℝ βN) :
    ∀ a ∈ W.pushLagrangian ⊥, ∀ b ∈ W.pushLagrangian ⊤, βN a b = 0 := by
  rintro _ ⟨c, hc, rfl⟩ _ ⟨c', -, rfl⟩
  rw [apply_map_outEnd_eq_apply_map_inEnd W hM hN, (Submodule.mem_bot ℝ).1 hc]
  exact LinearMap.map_zero₂ _ _

end Isotropy

section Cylinders

variable {m : ℕ}

/-- A subspace carried through the cylinder over a manifold is the subspace itself. -/
theorem cylinder_pushLagrangian (M : ClosedOrientedManifold m)
    (L : Submodule ℝ (singularCohomologyB ℝ M.carrier ℝ 1)) :
    (BordismB.cylinder M).pushLagrangian L = L :=
  map_comap_map_inEnd_cylinder M L

/-- A subspace carried back through the cylinder over a manifold is the subspace itself. -/
theorem cylinder_pullLagrangian (M : ClosedOrientedManifold m)
    (L : Submodule ℝ (singularCohomologyB ℝ M.carrier ℝ 1)) :
    (BordismB.cylinder M).pullLagrangian L = L :=
  map_comap_map_outEnd_cylinder M L

/-- The zero subspace and the whole first real cohomology of the circle are different. -/
theorem bot_ne_top_singularCohomology_circle :
    (⊥ : Submodule ℝ (singularCohomologyB ℝ circle.carrier ℝ 1)) ≠ ⊤ := by
  have : Nontrivial (singularCohomologyB ℝ circle.carrier ℝ 1) :=
    (singularCohomologyOneCircle ℝ ℝ).toEquiv.nontrivial
  exact bot_ne_top

/-- The cylinder over the circle carries the zero subspace and the whole cohomology of the circle
to two different subspaces. -/
theorem cylinder_circle_pushLagrangian_bot_ne_top :
    (BordismB.cylinder circle).pushLagrangian ⊥ ≠ (BordismB.cylinder circle).pushLagrangian ⊤ := by
  rw [cylinder_pushLagrangian, cylinder_pushLagrangian]
  exact bot_ne_top_singularCohomology_circle

/-- The cylinder over the circle carries the zero subspace and the whole cohomology of the circle
back to two different subspaces. -/
theorem cylinder_circle_pullLagrangian_bot_ne_top :
    (BordismB.cylinder circle).pullLagrangian ⊥ ≠ (BordismB.cylinder circle).pullLagrangian ⊤ := by
  rw [cylinder_pullLagrangian, cylinder_pullLagrangian]
  exact bot_ne_top_singularCohomology_circle

variable {M M' N N' : ClosedOrientedManifold m}

/-- Through the mapping cylinder of a diffeomorphism `f : M' ≃ M`, the cylinder over `M` with
its incoming end read through `f`, a subspace of the cohomology of `M'` is carried to the classes
of `M` whose pull-back along `f` lies in it. -/
theorem relabelIn_cylinder_pushLagrangian (f : M'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier)
    (hf : M'.orientation.Preserves M.orientation f)
    (L : Submodule ℝ (singularCohomologyB ℝ M'.carrier ℝ 1)) :
    ((BordismB.cylinder M).relabelIn f hf).pushLagrangian L =
      L.comap (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) :=
  map_comap_map_inEnd_relabelIn_cylinder f hf L

/-- Through the mapping cylinder of a diffeomorphism `f : M' ≃ M` a subspace of the cohomology of
`M` is carried back to the pull-backs along `f` of its classes. -/
theorem relabelIn_cylinder_pullLagrangian (f : M'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier)
    (hf : M'.orientation.Preserves M.orientation f)
    (L : Submodule ℝ (singularCohomologyB ℝ M.carrier ℝ 1)) :
    ((BordismB.cylinder M).relabelIn f hf).pullLagrangian L =
      L.map (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) :=
  map_comap_map_outEnd_relabelIn_cylinder f hf L

/-- A direct sum of two subspaces carried through a disjoint union of two bordisms is the direct
sum of the two subspaces carried through the two bordisms. -/
theorem sum_pushLagrangian_sumLagrangian (W : BordismB M N) (W' : BordismB M' N')
    (L : Submodule ℝ (singularCohomologyB ℝ M.carrier ℝ 1))
    (L' : Submodule ℝ (singularCohomologyB ℝ M'.carrier ℝ 1)) :
    (W.sum W').pushLagrangian (sumLagrangian L L') =
      sumLagrangian (W.pushLagrangian L) (W'.pushLagrangian L') :=
  map_comap_map_inEnd_sum W W' L L'

/-- A direct sum of two subspaces carried back through a disjoint union of two bordisms is the
direct sum of the two subspaces carried back through the two bordisms. -/
theorem sum_pullLagrangian_sumLagrangian (W : BordismB M N) (W' : BordismB M' N')
    (L : Submodule ℝ (singularCohomologyB ℝ N.carrier ℝ 1))
    (L' : Submodule ℝ (singularCohomologyB ℝ N'.carrier ℝ 1)) :
    (W.sum W').pullLagrangian (sumLagrangian L L') =
      sumLagrangian (W.pullLagrangian L) (W'.pullLagrangian L') :=
  map_comap_map_outEnd_sum W W' L L'

end Cylinders

section Disc

/-- The first real cohomology of the disc is zero. -/
theorem subsingleton_singularCohomology_one_disc :
    Subsingleton (singularCohomologyB ℝ disc.carrier ℝ 1) := by
  obtain ⟨ι, h⟩ := disc_spec
  have := Metric.contractibleSpace_closedBall (x := (0 : ℂ)) zero_le_one
  have := (h.1.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr h.2.1)).contractibleSpace
  exact subsingleton_singularCohomology_of_contractibleSpace (R := ℝ) (A := ℝ) disc.carrier
    one_ne_zero

/-- No class of the circle other than zero extends over the disc: the disc, a bordism from the
empty manifold to the circle, carries every subspace to the zero subspace of the cohomology of
the circle. -/
theorem disc_pushLagrangian
    (L : Submodule ℝ (singularCohomologyB ℝ (ClosedOrientedManifold.empty 1).carrier ℝ 1)) :
    disc.pushLagrangian L = ⊥ := by
  have := subsingleton_singularCohomology_one_disc
  refine (Submodule.eq_bot_iff _).2 fun b hb => ?_
  obtain ⟨c, -, rfl⟩ := (mem_pushLagrangian_iff disc L b).1 hb
  rw [Subsingleton.elim c 0, map_zero]

/-- The reversed disc, a bordism from the circle to the empty manifold, carries every subspace
back to the zero subspace of the cohomology of the circle. -/
theorem cap_pullLagrangian
    (L : Submodule ℝ (singularCohomologyB ℝ (ClosedOrientedManifold.empty 1).carrier ℝ 1)) :
    cap.pullLagrangian L = ⊥ :=
  (pullLagrangian_reverse disc L).trans (disc_pushLagrangian L)

/-- The disc and the cylinder over the circle carry subspaces to different subspaces of the
cohomology of the circle: through the disc everything goes to zero, through the cylinder the
whole cohomology goes to itself. -/
theorem disc_pushLagrangian_ne_cylinder_circle_pushLagrangian_top
    (L : Submodule ℝ (singularCohomologyB ℝ (ClosedOrientedManifold.empty 1).carrier ℝ 1)) :
    disc.pushLagrangian L ≠ (BordismB.cylinder circle).pushLagrangian ⊤ := by
  rw [disc_pushLagrangian, cylinder_pushLagrangian]
  exact bot_ne_top_singularCohomology_circle

end Disc

section Closed

/-- The 3-sphere with the weight `n`, a closed extended 3-manifold. -/
noncomputable abbrev extendedSphere (n : ℤ) :
    ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty where
  toBordismB := BordismB.sphere 2
  weight := n

/-- The weight of the 3-sphere with weight `n`. -/
theorem extendedSphere_weight (n : ℤ) : (extendedSphere n).weight = n :=
  rfl

/-- The 3-spheres with different weights are different extended bordisms. -/
theorem extendedSphere_injective : Function.Injective extendedSphere := fun n n' h => by
  have := congrArg ExtendedBordismB.weight h
  exact this

/-- Every integer is the weight of a closed extended 3-manifold: the 3-sphere with that
weight. -/
theorem exists_weight_eq (n : ℤ) :
    ∃ W : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty, W.weight = n :=
  ⟨extendedSphere n, rfl⟩

/-- Reversal changes the weight of some extended 3-manifold: the 3-sphere with the weight `1` is
not the 3-sphere with the weight of its reversal, which is `-1`.  So the weights are not all
fixed by the change of sign. -/
theorem ExtendedBordismB.exists_mk_reverse_weight_ne :
    ∃ W : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty,
      (⟨W.toBordismB, W.reverse.weight⟩ :
        ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty) ≠ W := by
  refine ⟨extendedSphere 1, fun h => ?_⟩
  have h1 : (-1 : ℤ) = 1 := congrArg ExtendedBordismB.weight h
  omega

/-- The extended 3-sphere has a point. -/
theorem nonempty_extendedSphere_carrier (n : ℤ) : Nonempty (extendedSphere n).toBordismB.carrier :=
  nonempty_sphere_carrier 2

end Closed

section Gluing

variable {M N P : ExtendedSurface} {W₁ : ExtendedBordismB M N} {W₂ : ExtendedBordismB N P}
  {X : ExtendedBordismB M P} {j₁ : W₁.toBordismB.carrier → X.toBordismB.carrier}
  {j₂ : W₂.toBordismB.carrier → X.toBordismB.carrier}

/-- The maps of a gluing of extended bordisms make the bordism a gluing of their bordisms. -/
theorem ExtendedBordismB.IsGluing.toBordism_isGluing (h : W₁.IsGluing W₂ X j₁ j₂) :
    BordismB.IsGluing W₁.toBordismB W₂.toBordismB X.toBordismB j₁ j₂ :=
  h.1

/-- The maps of a gluing of extended bordisms are injective, and together they reach every point
of the glued 3-manifold. -/
theorem ExtendedBordismB.IsGluing.injective_and_range_union (h : W₁.IsGluing W₂ X j₁ j₂) :
    Function.Injective j₁ ∧ Function.Injective j₂ ∧ Set.range j₁ ∪ Set.range j₂ = Set.univ :=
  ⟨h.1.injective_left, h.1.injective_right, h.1.range_union⟩

/-- Along a surface without points the weights add up: the Maslov index of the gluing is zero.
This is the case of closed extended 3-manifolds, whose disjoint union has the sum of the
weights. -/
theorem ExtendedBordismB.IsGluing.weight_eq_add_of_isEmpty [IsEmpty N.surface.carrier]
    (h : W₁.IsGluing W₂ X j₁ j₂) : X.weight = W₁.weight + W₂.weight := by
  obtain ⟨-, β, -, hw⟩ := h
  have := subsingleton_singularCohomology_one_of_isEmpty N.surface
  have hβ : ∀ x, β x x = 0 := fun x => by
    rw [Subsingleton.elim x 0, map_zero]
  rw [hw, Subsingleton.elim (W₁.toBordismB.pushLagrangian M.lagrangian) N.lagrangian,
    LinearMap.BilinForm.maslovIndex_self_left β hβ, sub_zero]

/-- The weight of a gluing differs from the sum of the weights by the Maslov index of three
subspaces for an intersection form of the middle surface, which is alternating, so that the
difference changes sign when the first two subspaces are exchanged. -/
theorem ExtendedBordismB.IsGluing.exists_weight_eq (h : W₁.IsGluing W₂ X j₁ j₂) :
    ∃ β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ N.surface.carrier ℝ 1),
      N.surface.IsCupPairing (p := 1) (q := 1) ℝ β ∧ β.IsAlt ∧
      X.weight = W₁.weight + W₂.weight +
        β.maslovIndexB N.lagrangian (W₁.toBordismB.pushLagrangian M.lagrangian)
          (W₂.toBordismB.pullLagrangian P.lagrangian) := by
  obtain ⟨-, β, hβ, hw⟩ := h
  refine ⟨β, hβ, hβ.isAlt, ?_⟩
  rw [hw, LinearMap.BilinForm.maslovIndex_swap_left β hβ.isAlt]
  ring

/-- If the subspace carried through the first piece is the Lagrangian subspace of the middle
surface, the weights add up. -/
theorem ExtendedBordismB.IsGluing.weight_eq_add_of_pushLagrangian_eq
    (h : W₁.IsGluing W₂ X j₁ j₂)
    (hL : W₁.toBordismB.pushLagrangian M.lagrangian = N.lagrangian) :
    X.weight = W₁.weight + W₂.weight := by
  obtain ⟨-, β, hβ, hw⟩ := h
  rw [hw, hL, LinearMap.BilinForm.maslovIndex_self_left β hβ.isAlt, sub_zero]

/-- If the subspace carried back through the second piece is the Lagrangian subspace of the
middle surface, the weights add up. -/
theorem ExtendedBordismB.IsGluing.weight_eq_add_of_pullLagrangian_eq
    (h : W₁.IsGluing W₂ X j₁ j₂)
    (hL : W₂.toBordismB.pullLagrangian P.lagrangian = N.lagrangian) :
    X.weight = W₁.weight + W₂.weight := by
  obtain ⟨-, β, hβ, hw⟩ := h
  rw [hw, hL, LinearMap.BilinForm.maslovIndex_self_right β hβ.isAlt, sub_zero]

/-- Two extended bordisms have a gluing for every intersection form of the middle surface,
whose weight is the sum of the weights minus the Maslov index for this form. -/
theorem ExtendedBordismB.exists_isGluing_weight_eq (W₁ : ExtendedBordismB M N)
    (W₂ : ExtendedBordismB N P)
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ N.surface.carrier ℝ 1)}
    (hβ : N.surface.IsCupPairing (p := 1) (q := 1) ℝ β) :
    ∃ (X : ExtendedBordismB M P) (j₁ : W₁.toBordismB.carrier → X.toBordismB.carrier)
      (j₂ : W₂.toBordismB.carrier → X.toBordismB.carrier), W₁.IsGluing W₂ X j₁ j₂ ∧
      X.weight = W₁.weight + W₂.weight -
        β.maslovIndexB (W₁.toBordismB.pushLagrangian M.lagrangian) N.lagrangian
          (W₂.toBordismB.pullLagrangian P.lagrangian) := by
  obtain ⟨X₀, j₁, j₂, h⟩ := BordismB.exists_isGluing W₁.toBordismB W₂.toBordismB
  exact ⟨⟨X₀, W₁.weight + W₂.weight -
    β.maslovIndexB (W₁.toBordismB.pushLagrangian M.lagrangian) N.lagrangian
      (W₂.toBordismB.pullLagrangian P.lagrangian)⟩, j₁, j₂, ⟨h, β, hβ, rfl⟩, rfl⟩

/-- Two extended bordisms have a gluing. -/
theorem ExtendedBordismB.exists_isGluing (W₁ : ExtendedBordismB M N) (W₂ : ExtendedBordismB N P) :
    ∃ (X : ExtendedBordismB M P) (j₁ : W₁.toBordismB.carrier → X.toBordismB.carrier)
      (j₂ : W₂.toBordismB.carrier → X.toBordismB.carrier), W₁.IsGluing W₂ X j₁ j₂ := by
  obtain ⟨β, hβ, -⟩ := N.isLagrangian
  obtain ⟨X, j₁, j₂, hX, -⟩ := W₁.exists_isGluing_weight_eq W₂ hβ
  exact ⟨X, j₁, j₂, hX⟩

/-- **The weight of a gluing is given by every intersection form of the middle surface**: the
surface has only one intersection form, so the form chosen in the definition does not matter. -/
theorem ExtendedBordismB.IsGluing.weight_eq (h : W₁.IsGluing W₂ X j₁ j₂)
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ N.surface.carrier ℝ 1)}
    (hβ : N.surface.IsCupPairing (p := 1) (q := 1) ℝ β) :
    X.weight = W₁.weight + W₂.weight -
      β.maslovIndexB (W₁.toBordismB.pushLagrangian M.lagrangian) N.lagrangian
        (W₂.toBordismB.pullLagrangian P.lagrangian) := by
  obtain ⟨-, β', hβ', hw⟩ := h
  rw [hw, hβ'.eq hβ]

/-- A gluing of extended bordisms, in terms of any intersection form of the middle surface: the
bordisms are glued and the weight is the sum of the weights minus the Maslov index for this
form. -/
theorem ExtendedBordismB.isGluing_iff_of_isIntersectionForm
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ N.surface.carrier ℝ 1)}
    (hβ : N.surface.IsCupPairing (p := 1) (q := 1) ℝ β) :
    W₁.IsGluing W₂ X j₁ j₂ ↔ BordismB.IsGluing W₁.toBordismB W₂.toBordismB X.toBordismB j₁ j₂ ∧
      X.weight = W₁.weight + W₂.weight -
        β.maslovIndexB (W₁.toBordismB.pushLagrangian M.lagrangian) N.lagrangian
          (W₂.toBordismB.pullLagrangian P.lagrangian) :=
  ⟨fun h => ⟨h.1, h.weight_eq hβ⟩, fun h => ⟨h.1, β, hβ, h.2⟩⟩

/-- **The weight of a gluing is determined by the two pieces**: two gluings of the same extended
bordisms have the same weight, whatever the maps. -/
theorem ExtendedBordismB.IsGluing.weight_eq_weight {X' : ExtendedBordismB M P}
    {j₁' : W₁.toBordismB.carrier → X'.toBordismB.carrier}
    {j₂' : W₂.toBordismB.carrier → X'.toBordismB.carrier} (h : W₁.IsGluing W₂ X j₁ j₂)
    (h' : W₁.IsGluing W₂ X' j₁' j₂') : X.weight = X'.weight := by
  obtain ⟨β, hβ, -⟩ := N.isLagrangian
  rw [h.weight_eq hβ, h'.weight_eq hβ]

/-- The three subspaces of the Maslov index of a gluing are isotropic for the intersection form
of the middle surface: the Lagrangian subspace of the first surface carried through the first
piece, the Lagrangian subspace of the middle surface, and the Lagrangian subspace of the last
surface carried back through the second piece. -/
theorem ExtendedBordismB.apply_eq_zero_of_isIntersectionForm (W₁ : ExtendedBordismB M N)
    (W₂ : ExtendedBordismB N P)
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ N.surface.carrier ℝ 1)}
    (hβ : N.surface.IsCupPairing (p := 1) (q := 1) ℝ β) :
    (∀ a ∈ W₁.toBordismB.pushLagrangian M.lagrangian,
        ∀ b ∈ W₁.toBordismB.pushLagrangian M.lagrangian, β a b = 0) ∧
      (∀ a ∈ N.lagrangian, ∀ b ∈ N.lagrangian, β a b = 0) ∧
      ∀ a ∈ W₂.toBordismB.pullLagrangian P.lagrangian,
        ∀ b ∈ W₂.toBordismB.pullLagrangian P.lagrangian, β a b = 0 := by
  obtain ⟨βP, hβP, hP⟩ := P.isLagrangian
  exact ⟨pushLagrangian_apply_eq_zero_of_isLagrangian W₁.toBordismB M.isLagrangian hβ,
    (N.isLagrangian_of_isIntersectionForm hβ).1.1,
    pullLagrangian_apply_eq_zero W₂.toBordismB hβ hβP hP.1⟩

/-- Reversing the orientation of a gluing gives a gluing of the reversed pieces in the opposite
order, by the same maps: the three weights and the Maslov index change sign. -/
theorem ExtendedBordismB.IsGluing.reverse (h : W₁.IsGluing W₂ X j₁ j₂) :
    W₂.reverse.IsGluing W₁.reverse X.reverse j₂ j₁ := by
  obtain ⟨hg, β, hβ, hw⟩ := h
  refine ⟨hg.reverse, β, hβ, ?_⟩
  show -X.weight = -W₂.weight + -W₁.weight -
    β.maslovIndexB (W₂.toBordismB.pullLagrangian P.lagrangian) N.lagrangian
      (W₁.toBordismB.pushLagrangian M.lagrangian)
  rw [hw, LinearMap.BilinForm.maslovIndex_swap_outer β hβ.isAlt]
  ring

/-- Gluing the cylinder between two Lagrangian subspaces `L` and `L'` of a surface to an extended
bordism `W` into the surface with `L` changes the weight by a Maslov index for an intersection
form of the surface: that of the subspace carried through `W`, of `L` and of `L'`. -/
theorem ExtendedBordismB.IsGluing.exists_weight_eq_of_cylinder {S : ClosedOrientedManifold 2}
    {L L' : Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1)} {hL : S.IsLagrangianB L}
    {hL' : S.IsLagrangianB L'} {W : ExtendedBordismB M ⟨S, L, hL⟩}
    {X : ExtendedBordismB M ⟨S, L', hL'⟩} {j₁ : W.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : (ExtendedBordismB.cylinder S hL hL').toBordismB.carrier → X.toBordismB.carrier}
    (h : W.IsGluing (ExtendedBordismB.cylinder S hL hL') X j₁ j₂) :
    ∃ β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S.carrier ℝ 1),
      S.IsCupPairing (p := 1) (q := 1) ℝ β ∧
      X.weight = W.weight - β.maslovIndexB (W.toBordismB.pushLagrangian M.lagrangian) L L' := by
  obtain ⟨-, β, hβ, hw⟩ := h
  refine ⟨β, hβ, ?_⟩
  rw [hw]
  show W.weight + 0 - β.maslovIndexB (W.toBordismB.pushLagrangian M.lagrangian) L
    ((BordismB.cylinder S).pullLagrangian L') = _
  rw [cylinder_pullLagrangian, add_zero]

/-- Gluing the cylinder over the outgoing extended surface to an extended bordism does not change
the weight. -/
theorem ExtendedBordismB.IsGluing.weight_eq_of_cylinder {W : ExtendedBordismB M N}
    {X : ExtendedBordismB M N} {j₁ : W.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : (ExtendedBordismB.cylinder N.surface N.isLagrangian N.isLagrangian).toBordismB.carrier →
      X.toBordismB.carrier}
    (h : W.IsGluing (ExtendedBordismB.cylinder N.surface N.isLagrangian N.isLagrangian) X j₁ j₂) :
    X.weight = W.weight := by
  have := h.weight_eq_add_of_pullLagrangian_eq (cylinder_pullLagrangian N.surface N.lagrangian)
  rw [this]
  exact add_zero _

/-- Gluing an extended bordism to the cylinder over its incoming extended surface does not
change the weight. -/
theorem ExtendedBordismB.IsGluing.weight_eq_of_cylinder_left {W : ExtendedBordismB M N}
    {X : ExtendedBordismB M N}
    {j₁ : (ExtendedBordismB.cylinder M.surface M.isLagrangian M.isLagrangian).toBordismB.carrier →
      X.toBordismB.carrier} {j₂ : W.toBordismB.carrier → X.toBordismB.carrier}
    (h : (ExtendedBordismB.cylinder M.surface M.isLagrangian M.isLagrangian).IsGluing W X j₁ j₂) :
    X.weight = W.weight := by
  have := h.weight_eq_add_of_pushLagrangian_eq (cylinder_pushLagrangian M.surface M.lagrangian)
  rw [this]
  exact zero_add _

/-- Going from a Lagrangian subspace `L` to another one `L'` and back: every gluing of the
cylinder from `L` to `L'` with the cylinder from `L'` to `L` has the weight `0`. -/
theorem ExtendedBordismB.IsGluing.weight_eq_zero_of_cylinder_cylinder
    {S : ClosedOrientedManifold 2} {L L' : Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1)}
    {hL : S.IsLagrangianB L} {hL' : S.IsLagrangianB L'} {X : ExtendedBordismB ⟨S, L, hL⟩ ⟨S, L, hL⟩}
    {j₁ : (ExtendedBordismB.cylinder S hL hL').toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : (ExtendedBordismB.cylinder S hL' hL).toBordismB.carrier → X.toBordismB.carrier}
    (h : (ExtendedBordismB.cylinder S hL hL').IsGluing (ExtendedBordismB.cylinder S hL' hL) X
      j₁ j₂) :
    X.weight = 0 := by
  obtain ⟨-, β, hβ, hw⟩ := h
  rw [hw]
  show (0 : ℤ) + 0 - β.maslovIndexB ((BordismB.cylinder S).pushLagrangian L) L'
    ((BordismB.cylinder S).pullLagrangian L) = 0
  rw [cylinder_pushLagrangian, cylinder_pullLagrangian,
    LinearMap.BilinForm.maslovIndex_self_outer β hβ.isAlt]
  norm_num

/-- The cylinder over the extended 2-sphere, an extended bordism between surfaces with points. -/
noncomputable abbrev cylinderTwoSphere : ExtendedBordismB extendedTwoSphere extendedTwoSphere :=
  ExtendedBordismB.cylinder (ClosedOrientedManifold.sphere 2) extendedTwoSphere.isLagrangian
    extendedTwoSphere.isLagrangian

/-- The cylinder over the extended 2-sphere has a gluing with itself along the sphere, a surface
with points, and every such gluing has the weight `0`. -/
theorem exists_isGluing_cylinderTwoSphere :
    (∃ X j₁ j₂, cylinderTwoSphere.IsGluing cylinderTwoSphere X j₁ j₂) ∧
      ∀ X j₁ j₂, cylinderTwoSphere.IsGluing cylinderTwoSphere X j₁ j₂ → X.weight = 0 :=
  ⟨ExtendedBordismB.exists_isGluing _ _, fun _ _ _ h => h.weight_eq_of_cylinder⟩

/-- The 3-spheres of weights `n` and `n'` have a gluing along the empty surface, and every
gluing of them has the weight `n + n'`. -/
theorem exists_isGluing_extendedSphere (n n' : ℤ) :
    (∃ X j₁ j₂, (extendedSphere n).IsGluing (extendedSphere n') X j₁ j₂) ∧
      ∀ X j₁ j₂, (extendedSphere n).IsGluing (extendedSphere n') X j₁ j₂ → X.weight = n + n' :=
  ⟨ExtendedBordismB.exists_isGluing _ _, fun _ _ _ h => h.weight_eq_add_of_isEmpty⟩

end Gluing

section Operations

variable {M N M' N' : ExtendedSurface} (W : ExtendedBordismB M N) (W' : ExtendedBordismB M' N')

/-- The weight of a disjoint union is the sum of the weights. -/
theorem ExtendedBordismB.sum_weight : (W.sum W').weight = W.weight + W'.weight :=
  rfl

/-- The bordism of a disjoint union is the disjoint union of the bordisms. -/
theorem ExtendedBordismB.sum_toBordism : (W.sum W').toBordismB = W.toBordismB.sum W'.toBordismB :=
  rfl

/-- Reversal negates the weight. -/
theorem ExtendedBordismB.reverse_weight : W.reverse.weight = -W.weight :=
  rfl

/-- Reversing twice gives back the weight. -/
theorem ExtendedBordismB.reverse_reverse_weight : W.reverse.reverse.weight = W.weight :=
  neg_neg _

/-- The bordism of the reversed extended bordism is the reversed bordism. -/
theorem ExtendedBordismB.reverse_toBordism : W.reverse.toBordismB = W.toBordismB.reverse :=
  rfl

/-- Reversal commutes with disjoint unions on weights. -/
theorem ExtendedBordismB.reverse_sum_weight :
    (W.sum W').reverse.weight = (W.reverse.sum W'.reverse).weight := by
  show -(W.weight + W'.weight) = -W.weight + -W'.weight
  ring

/-- The Lagrangian subspace of a disjoint union carried through a disjoint union of extended
bordisms is the direct sum of the carried Lagrangian subspaces. -/
theorem ExtendedBordismB.sum_pushLagrangian :
    (W.sum W').toBordismB.pushLagrangian (M.sum M').lagrangian =
      sumLagrangian (W.toBordismB.pushLagrangian M.lagrangian)
        (W'.toBordismB.pushLagrangian M'.lagrangian) :=
  sum_pushLagrangian_sumLagrangian W.toBordismB W'.toBordismB M.lagrangian M'.lagrangian

/-- The Lagrangian subspace of a disjoint union carried back through a disjoint union of extended
bordisms is the direct sum of the Lagrangian subspaces carried back. -/
theorem ExtendedBordismB.sum_pullLagrangian :
    (W.sum W').toBordismB.pullLagrangian (N.sum N').lagrangian =
      sumLagrangian (W.toBordismB.pullLagrangian N.lagrangian)
        (W'.toBordismB.pullLagrangian N'.lagrangian) :=
  sum_pullLagrangian_sumLagrangian W.toBordismB W'.toBordismB N.lagrangian N'.lagrangian

/-- Reversing an extended bordism twice gives it back. -/
theorem ExtendedBordismB.reverse_reverse : W.reverse.reverse = W := by
  obtain ⟨B, n⟩ := W
  show (⟨B.reverse.reverse, - -n⟩ : ExtendedBordismB M N) = ⟨B, n⟩
  have hB : B.reverse.reverse = B := by
    cases B
    dsimp only [BordismB.reverse]
    congr 1
    exact Manifold.Orientation.neg_neg _
  rw [hB, neg_neg]

/-- Reversal commutes with the disjoint union of extended bordisms: the reversal of a disjoint
union is the disjoint union of the reversals. -/
theorem ExtendedBordismB.reverse_sum : (W.sum W').reverse = W.reverse.sum W'.reverse := by
  obtain ⟨B, n⟩ := W
  obtain ⟨B', n'⟩ := W'
  show (⟨(B.sum B').reverse, -(n + n')⟩ : ExtendedBordismB (N.sum N') (M.sum M')) =
    ⟨B.reverse.sum B'.reverse, -n + -n'⟩
  have hB : (B.sum B').reverse = B.reverse.sum B'.reverse := by
    dsimp only [BordismB.reverse, BordismB.sum]
    congr 1
    exact Manifold.Orientation.neg_sum _ _
  rw [hB, neg_add]

variable {W W'}

/-- **The double of an extended bordism has the weight `0`.**  Every gluing of an extended
bordism with its reversal along the outgoing surface has the weight `0`: the two weights cancel,
and the Maslov index vanishes, since the Lagrangian subspace of the incoming surface carried
through the bordism is also the one carried back through the reversal. -/
theorem ExtendedBordismB.IsGluing.weight_eq_zero_of_reverse {X : ExtendedBordismB M M}
    {j₁ : W.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : W.reverse.toBordismB.carrier → X.toBordismB.carrier}
    (h : W.IsGluing W.reverse X j₁ j₂) : X.weight = 0 := by
  obtain ⟨-, β, hβ, hw⟩ := h
  rw [hw]
  show W.weight + -W.weight - β.maslovIndexB (W.toBordismB.pushLagrangian M.lagrangian)
    N.lagrangian (W.toBordismB.pushLagrangian M.lagrangian) = 0
  rw [LinearMap.BilinForm.maslovIndex_self_outer β hβ.isAlt]
  ring

/-- All doubles have the same weight, stated without numerals: if `X` is a gluing of `W` with
its reversal and `X'` is a gluing of another extended bordism `V` with its reversal, then `X` is
its own bordism with the weight of `X'`. -/
theorem ExtendedBordismB.IsGluing.mk_weight_eq_of_reverse {V : ExtendedBordismB M N'}
    {X X' : ExtendedBordismB M M} {j₁ : W.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : W.reverse.toBordismB.carrier → X.toBordismB.carrier}
    {j₁' : V.toBordismB.carrier → X'.toBordismB.carrier}
    {j₂' : V.reverse.toBordismB.carrier → X'.toBordismB.carrier}
    (h : W.IsGluing W.reverse X j₁ j₂) (h' : V.IsGluing V.reverse X' j₁' j₂') :
    (⟨X.toBordismB, X'.weight⟩ : ExtendedBordismB M M) = X := by
  have h0 : X.weight = 0 := h.weight_eq_zero_of_reverse
  have h0' : X'.weight = 0 := h'.weight_eq_zero_of_reverse
  rw [h0', ← h0]

/-- Gluing the disjoint union of the cylinders over the two outgoing extended surfaces to a
disjoint union of two extended bordisms gives the sum of the two weights: the Lagrangian
subspace of the disjoint union is carried back to itself, so there is no correction. -/
theorem ExtendedBordismB.IsGluing.weight_eq_of_sum_cylinder
    {X : ExtendedBordismB (M.sum M') (N.sum N')}
    {j₁ : (W.sum W').toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : ((ExtendedBordismB.cylinder N.surface N.isLagrangian N.isLagrangian).sum
      (ExtendedBordismB.cylinder N'.surface N'.isLagrangian
        N'.isLagrangian)).toBordismB.carrier → X.toBordismB.carrier}
    (h : (W.sum W').IsGluing ((ExtendedBordismB.cylinder N.surface N.isLagrangian
      N.isLagrangian).sum (ExtendedBordismB.cylinder N'.surface N'.isLagrangian N'.isLagrangian))
      X j₁ j₂) :
    X.weight = W.weight + W'.weight := by
  have hL : ((ExtendedBordismB.cylinder N.surface N.isLagrangian N.isLagrangian).sum
      (ExtendedBordismB.cylinder N'.surface N'.isLagrangian
        N'.isLagrangian)).toBordismB.pullLagrangian (N.sum N').lagrangian =
      (N.sum N').lagrangian := by
    have h1 := ExtendedBordismB.sum_pullLagrangian
      (ExtendedBordismB.cylinder N.surface N.isLagrangian N.isLagrangian)
      (ExtendedBordismB.cylinder N'.surface N'.isLagrangian N'.isLagrangian)
    have h2 : (ExtendedBordismB.cylinder N.surface N.isLagrangian
        N.isLagrangian).toBordismB.pullLagrangian N.lagrangian = N.lagrangian :=
      cylinder_pullLagrangian N.surface N.lagrangian
    have h3 : (ExtendedBordismB.cylinder N'.surface N'.isLagrangian
        N'.isLagrangian).toBordismB.pullLagrangian N'.lagrangian = N'.lagrangian :=
      cylinder_pullLagrangian N'.surface N'.lagrangian
    rw [h2, h3] at h1
    exact h1
  have := h.weight_eq_add_of_pullLagrangian_eq hL
  rw [this]
  show W.weight + W'.weight + ((0 : ℤ) + 0) = _
  ring

end Operations

/-- The disjoint union of the 3-spheres of weights `n` and `n'` has a gluing, along the empty
surface, with the disjoint union of the 3-spheres of weights `k` and `k'`, and every such gluing
has the weight `n + n' + k + k'`. -/
theorem exists_isGluing_sum_extendedSphere (n n' k k' : ℤ) :
    (∃ X j₁ j₂, ((extendedSphere n).sum (extendedSphere n')).IsGluing
        ((extendedSphere k).sum (extendedSphere k')) X j₁ j₂) ∧
      ∀ X j₁ j₂, ((extendedSphere n).sum (extendedSphere n')).IsGluing
        ((extendedSphere k).sum (extendedSphere k')) X j₁ j₂ → X.weight = n + n' + k + k' := by
  refine ⟨ExtendedBordismB.exists_isGluing _ _, fun X j₁ j₂ h => ?_⟩
  rw [h.weight_eq_add_of_isEmpty]
  show n + n' + (k + k') = _
  ring

/-- The 3-sphere of weight `n` has a gluing with the reversal of the 3-sphere of weight `n'`,
and every such gluing has the weight `n - n'`. -/
theorem exists_isGluing_extendedSphere_reverse (n n' : ℤ) :
    (∃ X j₁ j₂, (extendedSphere n).IsGluing (extendedSphere n').reverse X j₁ j₂) ∧
      ∀ X j₁ j₂, (extendedSphere n).IsGluing (extendedSphere n').reverse X j₁ j₂ →
        X.weight = n - n' := by
  refine ⟨ExtendedBordismB.exists_isGluing _ _, fun X j₁ j₂ h => ?_⟩
  rw [h.weight_eq_add_of_isEmpty]
  show n + -n' = _
  ring

section Interchange

variable {M N P M' N' P' : ExtendedSurface} {W₁ : ExtendedBordismB M N}
  {W₂ : ExtendedBordismB N P} {X : ExtendedBordismB M P}
  {j₁ : W₁.toBordismB.carrier → X.toBordismB.carrier}
  {j₂ : W₂.toBordismB.carrier → X.toBordismB.carrier} {W₁' : ExtendedBordismB M' N'}
  {W₂' : ExtendedBordismB N' P'} {X' : ExtendedBordismB M' P'}
  {j₁' : W₁'.toBordismB.carrier → X'.toBordismB.carrier}
  {j₂' : W₂'.toBordismB.carrier → X'.toBordismB.carrier}

/-- **The interchange law: the disjoint union of two gluings is a gluing of the disjoint
unions.**  If `X` is a gluing of `W₁` and `W₂` along `N` and `X'` is a gluing of `W₁'` and `W₂'`
along `N'`, the disjoint union of `X` and `X'` is a gluing of the disjoint unions of `W₁` and
`W₁'` and of `W₂` and `W₂'` along the disjoint union of `N` and `N'`, by the disjoint unions of
the maps.  The Maslov index of the three direct sums of subspaces is the sum of the two Maslov
indices, so the weights of a disjoint union add up with no correction term.  The first real
cohomology of the two middle surfaces is taken of finite dimension: beyond, the Maslov index is
zero by default. -/
theorem ExtendedBordismB.IsGluing.sum
    [FiniteDimensional ℝ (singularCohomologyB ℝ N.surface.carrier ℝ 1)]
    [FiniteDimensional ℝ (singularCohomologyB ℝ N'.surface.carrier ℝ 1)]
    (h : W₁.IsGluing W₂ X j₁ j₂) (h' : W₁'.IsGluing W₂' X' j₁' j₂') :
    (W₁.sum W₁').IsGluing (W₂.sum W₂') (X.sum X') (Sum.map j₁ j₁') (Sum.map j₂ j₂') := by
  obtain ⟨hg, β, hβ, hw⟩ := h
  obtain ⟨hg', β', hβ', hw'⟩ := h'
  refine ⟨hg.sum hg', singularCohomologyB.sumForm β β', hβ.sum hβ', ?_⟩
  rw [ExtendedBordismB.sum_pushLagrangian, ExtendedBordismB.sum_pullLagrangian]
  show X.weight + X'.weight = W₁.weight + W₁'.weight + (W₂.weight + W₂'.weight) -
    (singularCohomologyB.sumForm β β').maslovIndexB
      (sumLagrangian (W₁.toBordismB.pushLagrangian M.lagrangian)
        (W₁'.toBordismB.pushLagrangian M'.lagrangian))
      (sumLagrangian N.lagrangian N'.lagrangian)
      (sumLagrangian (W₂.toBordismB.pullLagrangian P.lagrangian)
        (W₂'.toBordismB.pullLagrangian P'.lagrangian))
  rw [maslovIndex_sumForm_sumLagrangian, hw, hw']
  ring

/-- Every gluing of the disjoint unions of the pieces of two gluings has the sum of the weights
of the two gluings, when the first real cohomology of the two middle surfaces has finite
dimension. -/
theorem ExtendedBordismB.IsGluing.weight_eq_add_of_sum
    [FiniteDimensional ℝ (singularCohomologyB ℝ N.surface.carrier ℝ 1)]
    [FiniteDimensional ℝ (singularCohomologyB ℝ N'.surface.carrier ℝ 1)]
    (h : W₁.IsGluing W₂ X j₁ j₂) (h' : W₁'.IsGluing W₂' X' j₁' j₂')
    {Y : ExtendedBordismB (M.sum M') (P.sum P')}
    {i₁ : (W₁.sum W₁').toBordismB.carrier → Y.toBordismB.carrier}
    {i₂ : (W₂.sum W₂').toBordismB.carrier → Y.toBordismB.carrier}
    (hY : (W₁.sum W₁').IsGluing (W₂.sum W₂') Y i₁ i₂) : Y.weight = X.weight + X'.weight :=
  hY.weight_eq_weight (h.sum h')

end Interchange

section Associativity

/-- **Carrying through a gluing** is carrying through its two pieces one after the other. -/
theorem IsGluing.pushLagrangian_pullLagrangian {m : ℕ} {M N P : ClosedOrientedManifold m}
    {W₁ : BordismB M N} {W₂ : BordismB N P} {X : BordismB M P} {j₁ : W₁.carrier → X.carrier}
    {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂)
    (L : Submodule ℝ (singularCohomologyB ℝ M.carrier ℝ 1))
    (L' : Submodule ℝ (singularCohomologyB ℝ P.carrier ℝ 1)) :
    X.pushLagrangian L = W₂.pushLagrangian (W₁.pushLagrangian L) ∧
      X.pullLagrangian L' = W₁.pullLagrangian (W₂.pullLagrangian L') :=
  ⟨h.pushLagrangian_eq L, h.pullLagrangian_eq L'⟩

variable {M N P Q : ExtendedSurface} {W₁ : ExtendedBordismB M N} {W₂ : ExtendedBordismB N P}
  {W₃ : ExtendedBordismB P Q} {X : ExtendedBordismB M P} {Y : ExtendedBordismB N Q}
  {Z Z' : ExtendedBordismB M Q}
  {j₁ : W₁.toBordismB.carrier → X.toBordismB.carrier}
  {j₂ : W₂.toBordismB.carrier → X.toBordismB.carrier}
  {k₁ : X.toBordismB.carrier → Z.toBordismB.carrier}
  {k₂ : W₃.toBordismB.carrier → Z.toBordismB.carrier}
  {j₁' : W₂.toBordismB.carrier → Y.toBordismB.carrier}
  {j₂' : W₃.toBordismB.carrier → Y.toBordismB.carrier}
  {k₁' : W₁.toBordismB.carrier → Z'.toBordismB.carrier}
  {k₂' : Y.toBordismB.carrier → Z'.toBordismB.carrier}

/-- **The weights of gluings are associative**: three extended bordisms glued in the two orders
have the same weight. -/
theorem ExtendedBordismB.IsGluing.weight_assoc (hX : W₁.IsGluing W₂ X j₁ j₂)
    (hZ : X.IsGluing W₃ Z k₁ k₂) (hY : W₂.IsGluing W₃ Y j₁' j₂') (hZ' : W₁.IsGluing Y Z' k₁' k₂') :
    Z.weight = Z'.weight := by
  obtain ⟨βN, hβN, hN⟩ := N.isLagrangian
  obtain ⟨βP, hβP, hP⟩ := P.isLagrangian
  obtain ⟨βM, hβM, hM⟩ := M.isLagrangian
  obtain ⟨βQ, hβQ, hQ⟩ := Q.isLagrangian
  have key := W₂.toBordismB.maslovIndexB_exchange hβN hβP
    (W₁.toBordismB.isLagrangianB_pushLagrangian hβM hβN hM) hN hP
    (W₃.toBordismB.isLagrangianB_pullLagrangian hβP hβQ hQ)
  rw [hZ.weight_eq hβP, hX.weight_eq hβN, hZ'.weight_eq hβN, hY.weight_eq hβP,
    hX.toBordism_isGluing.pushLagrangian_eq, hY.toBordism_isGluing.pullLagrangian_eq]
  linarith

end Associativity

section Torus

open Manifold.FlatTorus

/-- Every line of the first real cohomology of the torus is a Lagrangian subspace: the form
`p₁(v) p₂(w) - p₂(v) p₁(w)` of the two periods is an intersection form of the torus. -/
theorem isLagrangian_flatTorus_span_singleton
    {u : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1} (hu : u ≠ 0) :
    flatTorus.IsLagrangianB (Submodule.span ℝ {u}) :=
  ⟨_, isIntersectionForm_flatTorus_periodForm ℝ, isLagrangian_periodForm_span_singleton hu⟩

/-- The torus with the line of a non-zero class of its first cohomology: an extended surface of
genus one. -/
noncomputable abbrev extendedTorus (u : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1)
    (hu : u ≠ 0) : ExtendedSurface :=
  ⟨flatTorus, Submodule.span ℝ {u}, isLagrangian_flatTorus_span_singleton hu⟩

/-- The lines of the two winding classes of the torus are two different Lagrangian subspaces:
the torus carries more than one extended surface. -/
theorem extendedTorus_lagrangian_ne :
    (extendedTorus (windingClassOne ℝ) (windingClassOne_ne_zero ℝ)).lagrangian ≠
      (extendedTorus (windingClassTwo ℝ) (windingClassTwo_ne_zero ℝ)).lagrangian := by
  intro h
  have hmem : windingClassOne ℝ ∈ Submodule.span ℝ {windingClassTwo ℝ} := by
    rw [← show Submodule.span ℝ {windingClassOne ℝ} = Submodule.span ℝ {windingClassTwo ℝ} from h]
    exact Submodule.mem_span_singleton_self _
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hmem
  have h1 := congrArg (periodOne ℝ) ha
  rw [map_smul, periodOne_windingClassTwo, periodOne_windingClassOne, smul_zero] at h1
  exact zero_ne_one h1

/-- The zero subspace of the first cohomology of the flat torus is not Lagrangian, whatever the
intersection form. -/
theorem not_isLagrangian_flatTorus_bot : ¬ flatTorus.IsLagrangianB ⊥ := fun h => by
  have : Nontrivial (singularCohomologyB ℝ flatTorus.carrier ℝ 1) :=
    ⟨⟨windingClassOne ℝ, 0, windingClassOne_ne_zero ℝ⟩⟩
  exact ExtendedSurface.lagrangian_ne_bot ⟨flatTorus, ⊥, h⟩ rfl

/-- The sum of the two winding classes of the torus is not zero. -/
theorem windingClassOne_add_windingClassTwo_ne_zero :
    windingClassOne ℝ + windingClassTwo ℝ ≠ 0 := fun h => by
  have h1 := congrArg (periodOne ℝ) h
  rw [map_add, periodOne_windingClassOne, periodOne_windingClassTwo, map_zero, add_zero] at h1
  exact one_ne_zero h1

/-- **The sign of the intersection form.**  Every intersection form of the torus `ℝ² / ℤ²` with
its standard orientation takes the value `1` on the first and the second winding class, in this
order, and `-1` in the other order: the classes of `dx` and `dy` have the cup product of total
value `1`. -/
theorem apply_windingClassOne_windingClassTwo_of_isIntersectionForm
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ flatTorus.carrier ℝ 1)}
    (hβ : flatTorus.IsCupPairing (p := 1) (q := 1) ℝ β) :
    β (windingClassOne ℝ) (windingClassTwo ℝ) = 1 ∧
      β (windingClassTwo ℝ) (windingClassOne ℝ) = -1 := by
  rw [hβ.eq (isIntersectionForm_flatTorus_periodForm ℝ)]
  exact ⟨periodForm_windingClassOne_windingClassTwo ℝ,
    periodForm_windingClassTwo_windingClassOne ℝ⟩

/-- **The sign of the correction term.**  On the torus let `L₁`, `L₂`, `L₃` be the lines of the
first winding class, of the second, and of their sum.  Every gluing of the cylinder from `L₁` to
`L₂` and the cylinder from `L₂` to `L₃`, which have the weight `0`, has the weight `1`, and not
`-1`: the Maslov index of the three lines for the intersection form of the torus is `-1`. -/
theorem ExtendedBordismB.IsGluing.weight_eq_one_of_cylinder_flatTorus
    {X : ExtendedBordismB
      (extendedTorus (windingClassOne ℝ) (windingClassOne_ne_zero ℝ))
      (extendedTorus (windingClassOne ℝ + windingClassTwo ℝ)
        windingClassOne_add_windingClassTwo_ne_zero)}
    {j₁ : (BordismB.cylinder flatTorus).carrier → X.toBordismB.carrier}
    {j₂ : (BordismB.cylinder flatTorus).carrier → X.toBordismB.carrier}
    (h : (ExtendedBordismB.cylinder flatTorus
          (isLagrangian_flatTorus_span_singleton (windingClassOne_ne_zero ℝ))
          (isLagrangian_flatTorus_span_singleton (windingClassTwo_ne_zero ℝ))).IsGluing
        (ExtendedBordismB.cylinder flatTorus
          (isLagrangian_flatTorus_span_singleton (windingClassTwo_ne_zero ℝ))
          (isLagrangian_flatTorus_span_singleton windingClassOne_add_windingClassTwo_ne_zero))
        X j₁ j₂) : X.weight = 1 ∧ X.weight ≠ -1 := by
  have key : (periodForm ℝ).maslovIndexB (Submodule.span ℝ {windingClassOne ℝ})
      (Submodule.span ℝ {windingClassTwo ℝ})
      (Submodule.span ℝ {windingClassOne ℝ + windingClassTwo ℝ}) = -1 :=
    LinearMap.BilinForm.maslovIndex_span_singleton _ (periodForm_self ℝ)
      (periodForm_windingClassOne_windingClassTwo ℝ)
  have hw : X.weight = 1 := by
    refine (h.weight_eq (isIntersectionForm_flatTorus_periodForm ℝ)).trans ?_
    show (0 : ℤ) + 0 - (periodForm ℝ).maslovIndexB
      ((BordismB.cylinder flatTorus).pushLagrangian (Submodule.span ℝ {windingClassOne ℝ}))
      (Submodule.span ℝ {windingClassTwo ℝ})
      ((BordismB.cylinder flatTorus).pullLagrangian
        (Submodule.span ℝ {windingClassOne ℝ + windingClassTwo ℝ})) = 1
    rw [cylinder_pushLagrangian, cylinder_pullLagrangian]
    exact (congrArg (fun z : ℤ => 0 + 0 - z) key).trans (by norm_num)
  exact ⟨hw, by rw [hw]; norm_num⟩

/-- **A gluing with a non-zero Maslov index.**  On the torus let `L₁`, `L₂`, `L₃` be the lines of
the first winding class, of the second, and of their sum.  The cylinders from `L₁` to `L₂` and
from `L₂` to `L₃` have the weight `0`, and they have a gluing of weight `1`: the Maslov index of
the three lines for the intersection form of the torus given by the periods is `-1`. -/
theorem exists_isGluing_cylinder_flatTorus :
    ∃ X j₁ j₂, (ExtendedBordismB.cylinder flatTorus
          (isLagrangian_flatTorus_span_singleton (windingClassOne_ne_zero ℝ))
          (isLagrangian_flatTorus_span_singleton (windingClassTwo_ne_zero ℝ))).IsGluing
        (ExtendedBordismB.cylinder flatTorus
          (isLagrangian_flatTorus_span_singleton (windingClassTwo_ne_zero ℝ))
          (isLagrangian_flatTorus_span_singleton windingClassOne_add_windingClassTwo_ne_zero))
        X j₁ j₂ ∧ X.weight = 1 := by
  obtain ⟨X, j₁, j₂, hX⟩ := ExtendedBordismB.exists_isGluing
    (ExtendedBordismB.cylinder flatTorus
      (isLagrangian_flatTorus_span_singleton (windingClassOne_ne_zero ℝ))
      (isLagrangian_flatTorus_span_singleton (windingClassTwo_ne_zero ℝ)))
    (ExtendedBordismB.cylinder flatTorus
      (isLagrangian_flatTorus_span_singleton (windingClassTwo_ne_zero ℝ))
      (isLagrangian_flatTorus_span_singleton windingClassOne_add_windingClassTwo_ne_zero))
  exact ⟨X, j₁, j₂, hX, hX.weight_eq_one_of_cylinder_flatTorus.1⟩

/-- The first real cohomology of the torus has finite dimension: it is spanned by the two winding
classes. -/
theorem finiteDimensional_singularCohomology_one_flatTorus :
    FiniteDimensional ℝ (singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1) := by
  refine Module.Finite.of_fg_top ?_
  have h : (⊤ : Submodule ℝ (singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1)) =
      Submodule.span ℝ {windingClassOne ℝ, windingClassTwo ℝ} := by
    refine le_antisymm (fun v _ => ?_) le_top
    rw [eq_periodOne_smul_add_periodTwo_smul ℝ v]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  rw [h]
  exact Submodule.fg_span (Set.toFinite _)

/-- **A disjoint union with a non-zero Maslov index.**  On the torus let `L₁`, `L₂`, `L₃` be the
lines of the first winding class, of the second, and of their sum.  The disjoint union of the
cylinder from `L₁` to `L₂` and the 3-sphere of weight `n` has a gluing with the disjoint union
of the cylinder from `L₂` to `L₃` and the 3-sphere of weight `n'`, and every such gluing has the
weight `1 + n + n'`: the weight `1` of the gluing of the two cylinders, which comes from a
Maslov index, plus the weight `n + n'` of the gluing of the two spheres. -/
theorem exists_isGluing_sum_cylinder_flatTorus_extendedSphere (n n' : ℤ) :
    (∃ X j₁ j₂, ((ExtendedBordismB.cylinder flatTorus
          (isLagrangian_flatTorus_span_singleton (windingClassOne_ne_zero ℝ))
          (isLagrangian_flatTorus_span_singleton (windingClassTwo_ne_zero ℝ))).sum
          (extendedSphere n)).IsGluing
        ((ExtendedBordismB.cylinder flatTorus
          (isLagrangian_flatTorus_span_singleton (windingClassTwo_ne_zero ℝ))
          (isLagrangian_flatTorus_span_singleton
            windingClassOne_add_windingClassTwo_ne_zero)).sum (extendedSphere n')) X j₁ j₂) ∧
      ∀ X j₁ j₂, ((ExtendedBordismB.cylinder flatTorus
          (isLagrangian_flatTorus_span_singleton (windingClassOne_ne_zero ℝ))
          (isLagrangian_flatTorus_span_singleton (windingClassTwo_ne_zero ℝ))).sum
          (extendedSphere n)).IsGluing
        ((ExtendedBordismB.cylinder flatTorus
          (isLagrangian_flatTorus_span_singleton (windingClassTwo_ne_zero ℝ))
          (isLagrangian_flatTorus_span_singleton
            windingClassOne_add_windingClassTwo_ne_zero)).sum (extendedSphere n')) X j₁ j₂ →
        X.weight = 1 + n + n' := by
  refine ⟨ExtendedBordismB.exists_isGluing _ _, fun X j₁ j₂ h => ?_⟩
  obtain ⟨X₀, i₁, i₂, hX₀, hw₀⟩ := exists_isGluing_cylinder_flatTorus
  obtain ⟨⟨Y₀, k₁, k₂, hY₀⟩, hY⟩ := exists_isGluing_extendedSphere n n'
  have : FiniteDimensional ℝ (singularCohomologyB ℝ
      (extendedTorus (windingClassTwo ℝ) (windingClassTwo_ne_zero ℝ)).surface.carrier ℝ 1) :=
    finiteDimensional_singularCohomology_one_flatTorus
  have := subsingleton_singularCohomology_one_of_isEmpty ExtendedSurface.empty.surface
  rw [hX₀.weight_eq_add_of_sum hY₀ h, hw₀, hY _ _ _ hY₀]
  ring

end Torus

section TorusSum

open Manifold.FlatTorus

/-- Every class of the Lagrangian subspace of the first of two extended surfaces extends by zero
to a class of the Lagrangian subspace of their disjoint union. -/
theorem ExtendedSurface.exists_mem_sum_lagrangian_of_mem (S S' : ExtendedSurface)
    {a : singularCohomologyB ℝ S.surface.carrier ℝ 1} (ha : a ∈ S.lagrangian) :
    ∃ c ∈ (S.sum S').lagrangian,
      singularCohomologyB.map ℝ ℝ 1 (⟨Sum.inl, continuous_inl⟩ :
        C(S.surface.carrier, (S.surface.sum S'.surface).carrier)) c = a ∧
      singularCohomologyB.map ℝ ℝ 1 (⟨Sum.inr, continuous_inr⟩ :
        C(S'.surface.carrier, (S.surface.sum S'.surface).carrier)) c = 0 := by
  obtain ⟨b, hb1, hb2⟩ := singularCohomologyB.exists_map_inl_eq_and_map_inr_eq_zero
    (Y := S'.surface.carrier) ℝ ℝ 1 a
  exact ⟨b, (ExtendedSurface.mem_sum_lagrangian_iff S S' b).2
    ⟨by erw [hb1]; exact ha, by erw [hb2]; exact S'.lagrangian.zero_mem⟩, hb1, hb2⟩

/-- Property (the intersection form of a disjoint union). The intersection form of the disjoint
union of two extended surfaces is the orthogonal sum of their intersection forms, each with its
own sign: no orientation is reversed. -/
theorem ExtendedSurface.isIntersectionForm_sum (S S' : ExtendedSurface)
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1)}
    {β' : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S'.surface.carrier ℝ 1)}
    (hβ : S.surface.IsCupPairing (p := 1) (q := 1) ℝ β)
    (hβ' : S'.surface.IsCupPairing (p := 1) (q := 1) ℝ β') :
    (S.sum S').surface.IsCupPairing (p := 1) (q := 1) ℝ (singularCohomologyB.sumForm β β') :=
  hβ.sum hβ'

/-- The second winding class of the torus is not a multiple of the first. -/
theorem windingClassTwo_notMem_span_windingClassOne :
    windingClassTwo ℝ ∉ Submodule.span ℝ {windingClassOne ℝ} := fun h => by
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h
  have h1 := congrArg (periodTwo ℝ) ha
  rw [map_smul, periodTwo_windingClassOne, periodTwo_windingClassTwo, smul_zero] at h1
  exact zero_ne_one h1

/-- **The disjoint union of two extended tori**, an extended surface of genus `1 + 1`.  Let `S₁`
and `S₂` be the torus with the line of the first and of the second winding class.  The Lagrangian
subspace of `S₁ ⊔ S₂` contains a class which restricts to the first winding class on the first
torus and to zero on the second, and no class in it restricts to the second winding class on the
first torus: the first summand carries the subspace of the first surface. -/
theorem exists_mem_extendedTorus_sum_lagrangian :
    (∃ c ∈ ((extendedTorus (windingClassOne ℝ) (windingClassOne_ne_zero ℝ)).sum
          (extendedTorus (windingClassTwo ℝ) (windingClassTwo_ne_zero ℝ))).lagrangian,
        singularCohomologyB.map ℝ ℝ 1 (⟨Sum.inl, continuous_inl⟩ :
          C(flatTorus.carrier, (flatTorus.sum flatTorus).carrier)) c = windingClassOne ℝ ∧
        singularCohomologyB.map ℝ ℝ 1 (⟨Sum.inr, continuous_inr⟩ :
          C(flatTorus.carrier, (flatTorus.sum flatTorus).carrier)) c = 0) ∧
      ∀ c ∈ ((extendedTorus (windingClassOne ℝ) (windingClassOne_ne_zero ℝ)).sum
          (extendedTorus (windingClassTwo ℝ) (windingClassTwo_ne_zero ℝ))).lagrangian,
        singularCohomologyB.map ℝ ℝ 1 (⟨Sum.inl, continuous_inl⟩ :
          C(flatTorus.carrier, (flatTorus.sum flatTorus).carrier)) c ≠ windingClassTwo ℝ :=
  ⟨ExtendedSurface.exists_mem_sum_lagrangian_of_mem
      (extendedTorus (windingClassOne ℝ) (windingClassOne_ne_zero ℝ))
      (extendedTorus (windingClassTwo ℝ) (windingClassTwo_ne_zero ℝ))
      (Submodule.mem_span_singleton_self (windingClassOne ℝ)),
    fun c hc h2 => windingClassTwo_notMem_span_windingClassOne
      (h2 ▸ ((ExtendedSurface.mem_sum_lagrangian_iff
        (extendedTorus (windingClassOne ℝ) (windingClassOne_ne_zero ℝ))
        (extendedTorus (windingClassTwo ℝ) (windingClassTwo_ne_zero ℝ)) c).1 hc).1)⟩

/-- **The disjoint union is commutative only through the exchange.**  If `L` and `L'` are two
Lagrangian subspaces of the same surface `S` and `L` is not contained in `L'`, then the extended
surfaces `(S, L) ⊔ (S, L')` and `(S, L') ⊔ (S, L)`, which have the same surface, have different
Lagrangian subspaces. -/
theorem ExtendedSurface.sum_lagrangian_ne_sum_lagrangian (S : ClosedOrientedManifold 2)
    {L L' : Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1)} (hL : S.IsLagrangianB L)
    (hL' : S.IsLagrangianB L') (h : ¬ L ≤ L') :
    (ExtendedSurface.sum ⟨S, L, hL⟩ ⟨S, L', hL'⟩).lagrangian ≠
      (ExtendedSurface.sum ⟨S, L', hL'⟩ ⟨S, L, hL⟩).lagrangian := by
  intro heq
  obtain ⟨a, ha, ha'⟩ := Set.not_subset.1 h
  obtain ⟨c, hc, hc1, -⟩ :=
    ExtendedSurface.exists_mem_sum_lagrangian_of_mem ⟨S, L, hL⟩ ⟨S, L', hL'⟩ ha
  rw [heq] at hc
  exact ha' (hc1 ▸ ((ExtendedSurface.mem_sum_lagrangian_iff ⟨S, L', hL'⟩ ⟨S, L, hL⟩ c).1 hc).1)

/-- **The exchange of two extended tori.**  The exchange of the two copies of the torus does not
carry the Lagrangian subspace of `S₁ ⊔ S₂`, the torus with the line of the first winding class
and the torus with the line of the second, to itself: it carries it to the Lagrangian subspace
of `S₂ ⊔ S₁`, which is another subspace of the cohomology of the two tori. -/
theorem extendedTorus_sum_lagrangian_comap_sumComm_ne :
    ((extendedTorus (windingClassOne ℝ) (windingClassOne_ne_zero ℝ)).sum
        (extendedTorus (windingClassTwo ℝ) (windingClassTwo_ne_zero ℝ))).lagrangian.comap
      (singularCohomologyB.map ℝ ℝ 1 ⟨ClosedOrientedManifold.sumComm flatTorus flatTorus,
        (ClosedOrientedManifold.sumComm flatTorus flatTorus).continuous⟩) ≠
      ((extendedTorus (windingClassOne ℝ) (windingClassOne_ne_zero ℝ)).sum
        (extendedTorus (windingClassTwo ℝ) (windingClassTwo_ne_zero ℝ))).lagrangian := fun heq =>
  ExtendedSurface.sum_lagrangian_ne_sum_lagrangian flatTorus
    (isLagrangian_flatTorus_span_singleton (windingClassTwo_ne_zero ℝ))
    (isLagrangian_flatTorus_span_singleton (windingClassOne_ne_zero ℝ))
    (fun hle => windingClassTwo_notMem_span_windingClassOne
      (hle (Submodule.mem_span_singleton_self _)))
    ((ExtendedSurface.sum_lagrangian_comap_sumComm
      (extendedTorus (windingClassOne ℝ) (windingClassOne_ne_zero ℝ))
      (extendedTorus (windingClassTwo ℝ) (windingClassTwo_ne_zero ℝ))).symm.trans heq)

end TorusSum

section MappingCylinder

open BordismB.ClosedOrientedManifold

variable {S S' S'' P : ExtendedSurface}

/-- The mapping cylinder of the identity of a surface, between two Lagrangian subspaces, is the
cylinder between them. -/
theorem ExtendedBordismB.mappingCylinder_refl (S : ClosedOrientedManifold 2)
    {L L' : Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1)} (hL : S.IsLagrangianB L)
    (hL' : S.IsLagrangianB L')
    (h : S.orientation.Preserves S.orientation (Diffeomorph.refl (𝓡 2) S.carrier ∞)) :
    ExtendedBordismB.mappingCylinder (S := ⟨S, L, hL⟩) (S' := ⟨S, L', hL'⟩)
        (Diffeomorph.refl (𝓡 2) S.carrier ∞) h = ExtendedBordismB.cylinder S hL hL' :=
  rfl

/-- The choice of the model does not matter: the bordism of the mapping cylinder of `f`, the
cylinder over the target with its incoming end read through `f`, is equivalent to the cylinder
over the source with its outgoing end read through `f`. -/
theorem ExtendedBordismB.mappingCylinder_toBordism_equiv_ofDiffeo
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier)
    (hf : S.surface.orientation.Preserves S'.surface.orientation f) :
    (ExtendedBordismB.mappingCylinder f hf).toBordismB.Equiv (BordismB.ofDiffeo f hf) :=
  (ofDiffeo_equiv_relabelIn_cylinder f hf).symm

/-- The class of a mapping cylinder depends on the diffeomorphism only up to isotopy: isotopic
diffeomorphisms have equivalent mapping cylinders. -/
theorem ExtendedBordismB.mappingCylinder_toBordism_equiv_of_isotopic
    {f g : OrientedDiffeo S.surface S'.surface} (h : f.Isotopic g) :
    (ExtendedBordismB.mappingCylinder f.1 f.2).toBordismB.Equiv
      (ExtendedBordismB.mappingCylinder g.1 g.2).toBordismB :=
  (ofDiffeo_equiv_relabelIn_cylinder f.1 f.2).symm.trans
    ((Hom.mk_eq_mk_iff.1 h.ofDiffeo_eq).trans (ofDiffeo_equiv_relabelIn_cylinder g.1 g.2))

/-- The two ends of a mapping cylinder: a point `x` of the source lies at the point `f x` of the
incoming end of the cylinder over the target, and a point of the target at itself in the
outgoing end. -/
theorem ExtendedBordismB.mappingCylinder_inEnd_outEnd
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier)
    (hf : S.surface.orientation.Preserves S'.surface.orientation f)
    (x : S.surface.carrier) (y : S'.surface.carrier) :
    (ExtendedBordismB.mappingCylinder f hf).toBordismB.inEnd x =
        (BordismB.cylinder S'.surface).inEnd (f x) ∧
      (ExtendedBordismB.mappingCylinder f hf).toBordismB.outEnd y =
        (BordismB.cylinder S'.surface).outEnd y :=
  ⟨rfl, rfl⟩

/-- A mapping cylinder transports subspaces by its diffeomorphism, in both directions. -/
theorem ExtendedBordismB.mappingCylinder_pushLagrangian_pullLagrangian
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier)
    (hf : S.surface.orientation.Preserves S'.surface.orientation f)
    (L : Submodule ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1))
    (L' : Submodule ℝ (singularCohomologyB ℝ S'.surface.carrier ℝ 1)) :
    (ExtendedBordismB.mappingCylinder f hf).toBordismB.pushLagrangian L =
        L.comap (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) ∧
      (ExtendedBordismB.mappingCylinder f hf).toBordismB.pullLagrangian L' =
        L'.map (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) :=
  ⟨relabelIn_cylinder_pushLagrangian f hf L, relabelIn_cylinder_pullLagrangian f hf L'⟩

/-- **Mapping cylinders compose as diffeomorphisms do.**  Every gluing of the mapping cylinder
of `f` and the mapping cylinder of `g` has a bordism equivalent to that of the mapping cylinder
of `g ∘ f`. -/
theorem ExtendedBordismB.IsGluing.toBordism_equiv_mappingCylinder_trans
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier}
    {hf : S.surface.orientation.Preserves S'.surface.orientation f}
    {g : S'.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S''.surface.carrier}
    {hg : S'.surface.orientation.Preserves S''.surface.orientation g}
    {X : ExtendedBordismB S S''}
    {j₁ : (ExtendedBordismB.mappingCylinder f hf).toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : (ExtendedBordismB.mappingCylinder g hg).toBordismB.carrier → X.toBordismB.carrier}
    (h : (ExtendedBordismB.mappingCylinder f hf).IsGluing
      (ExtendedBordismB.mappingCylinder g hg) X j₁ j₂) :
    X.toBordismB.Equiv (ExtendedBordismB.mappingCylinder (S := S) (S' := S'')
      (f.trans g) (preserves_trans hf hg)).toBordismB := by
  have hm : ∀ {T T' : ExtendedSurface}
      (k : T.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T'.surface.carrier)
      (hk : T.surface.orientation.Preserves T'.surface.orientation k),
      Hom.mk (ExtendedBordismB.mappingCylinder k hk).toBordismB = Hom.ofDiffeo k hk :=
    fun k hk => (Hom.mk_eq_mk (ofDiffeo_equiv_relabelIn_cylinder k hk)).symm
  refine Hom.mk_eq_mk_iff.1 ?_
  rw [← Hom.mk_comp_mk_eq_of_isGluing h.1, hm f hf, hm g hg, hm, Hom.ofDiffeo_comp_ofDiffeo]

/-- Gluing a mapping cylinder on the left: the weight of a gluing of the mapping cylinder of `f`
with an extended bordism `W` is the weight of `W` minus the Maslov index of the Lagrangian
subspace of the source transported by `f`, the Lagrangian subspace of the target, and the
Lagrangian subspace of the far end carried back through `W`.  The mapping cylinder itself
contributes no weight. -/
theorem ExtendedBordismB.IsGluing.weight_eq_of_mappingCylinder_left
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier}
    {hf : S.surface.orientation.Preserves S'.surface.orientation f}
    {W : ExtendedBordismB S' P} {X : ExtendedBordismB S P}
    {j₁ : (ExtendedBordismB.mappingCylinder f hf).toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : W.toBordismB.carrier → X.toBordismB.carrier}
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S'.surface.carrier ℝ 1)}
    (hβ : S'.surface.IsCupPairing (p := 1) (q := 1) ℝ β)
    (h : (ExtendedBordismB.mappingCylinder f hf).IsGluing W X j₁ j₂) :
    X.weight = W.weight -
      β.maslovIndexB (S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩))
        S'.lagrangian (W.toBordismB.pullLagrangian P.lagrangian) := by
  have hw := h.weight_eq hβ
  rw [show (ExtendedBordismB.mappingCylinder f hf).toBordismB.pushLagrangian S.lagrangian =
      S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) from
    relabelIn_cylinder_pushLagrangian f hf S.lagrangian] at hw
  rw [hw]
  show (0 : ℤ) + W.weight - _ = _
  rw [zero_add]

/-- **The weight of a composite of mapping cylinders.**  Every gluing of the mapping cylinders
of `f : S ≃ S'` and `g : S' ≃ S''` has the weight `-μ(f(L), L', g⁻¹(L''))`: minus the Maslov
index, for the intersection form of `S'`, of the Lagrangian subspace of `S` transported by `f`,
the Lagrangian subspace of `S'`, and the Lagrangian subspace of `S''` transported back by `g`. -/
theorem ExtendedBordismB.IsGluing.weight_eq_of_mappingCylinder_mappingCylinder
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier}
    {hf : S.surface.orientation.Preserves S'.surface.orientation f}
    {g : S'.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S''.surface.carrier}
    {hg : S'.surface.orientation.Preserves S''.surface.orientation g}
    {X : ExtendedBordismB S S''}
    {j₁ : (ExtendedBordismB.mappingCylinder f hf).toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : (ExtendedBordismB.mappingCylinder g hg).toBordismB.carrier → X.toBordismB.carrier}
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S'.surface.carrier ℝ 1)}
    (hβ : S'.surface.IsCupPairing (p := 1) (q := 1) ℝ β)
    (h : (ExtendedBordismB.mappingCylinder f hf).IsGluing
      (ExtendedBordismB.mappingCylinder g hg) X j₁ j₂) :
    X.weight =
      -β.maslovIndexB (S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩))
        S'.lagrangian (S''.lagrangian.map (singularCohomologyB.map ℝ ℝ 1 ⟨g, g.continuous⟩)) := by
  rw [h.weight_eq_of_mappingCylinder_left hβ,
    show (ExtendedBordismB.mappingCylinder g hg).toBordismB.pullLagrangian S''.lagrangian =
      S''.lagrangian.map (singularCohomologyB.map ℝ ℝ 1 ⟨g, g.continuous⟩) from
    relabelIn_cylinder_pullLagrangian g hg S''.lagrangian]
  show (0 : ℤ) - _ = _
  rw [zero_sub]

/-- The mapping cylinders of `f : S ≃ S'` and `g : S' ≃ S''` glue with the weight `0` when `f`
carries the Lagrangian subspace of `S` onto that of `S'`. -/
theorem ExtendedBordismB.IsGluing.weight_eq_zero_of_mappingCylinder_mappingCylinder
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier}
    {hf : S.surface.orientation.Preserves S'.surface.orientation f}
    {g : S'.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S''.surface.carrier}
    {hg : S'.surface.orientation.Preserves S''.surface.orientation g}
    {X : ExtendedBordismB S S''}
    {j₁ : (ExtendedBordismB.mappingCylinder f hf).toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : (ExtendedBordismB.mappingCylinder g hg).toBordismB.carrier → X.toBordismB.carrier}
    (hL : S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) = S'.lagrangian)
    (h : (ExtendedBordismB.mappingCylinder f hf).IsGluing
      (ExtendedBordismB.mappingCylinder g hg) X j₁ j₂) : X.weight = 0 :=
  h.weight_eq_add_of_pushLagrangian_eq ((relabelIn_cylinder_pushLagrangian f hf _).trans hL)

/-- **The exchange and back.**  The mapping cylinders of the exchange `S ⊔ S' ≃ S' ⊔ S` and of
the exchange `S' ⊔ S ≃ S ⊔ S'` glue to the identity: every gluing of them has a bordism
equivalent to the cylinder over `S ⊔ S'`, and the weight `0`, the exchange carrying Lagrangian
subspace to Lagrangian subspace. -/
theorem ExtendedBordismB.IsGluing.of_mappingCylinder_sumComm (S S' : ExtendedSurface)
    {X : ExtendedBordismB (S.sum S') (S.sum S')}
    {j₁ : (ExtendedBordismB.mappingCylinder (S := S.sum S') (S' := S'.sum S)
      (sumComm S.surface S'.surface) (preserves_sumComm S.surface S'.surface)).toBordismB.carrier →
        X.toBordismB.carrier}
    {j₂ : (ExtendedBordismB.mappingCylinder (S := S'.sum S) (S' := S.sum S')
      (sumComm S'.surface S.surface) (preserves_sumComm S'.surface S.surface)).toBordismB.carrier →
        X.toBordismB.carrier}
    (h : (ExtendedBordismB.mappingCylinder (S := S.sum S') (S' := S'.sum S)
        (sumComm S.surface S'.surface) (preserves_sumComm S.surface S'.surface)).IsGluing
      (ExtendedBordismB.mappingCylinder (S := S'.sum S) (S' := S.sum S')
        (sumComm S'.surface S.surface) (preserves_sumComm S'.surface S.surface)) X j₁ j₂) :
    X.toBordismB.Equiv (BordismB.cylinder (S.sum S').surface) ∧ X.weight = 0 := by
  constructor
  · have h1 := h.toBordism_equiv_mappingCylinder_trans
    refine h1.trans (Hom.mk_eq_mk_iff.1 ?_)
    have h2 : Hom.mk (ExtendedBordismB.mappingCylinder (S := S.sum S') (S' := S.sum S')
        ((sumComm S.surface S'.surface).trans (sumComm S'.surface S.surface))
        (preserves_trans (preserves_sumComm S.surface S'.surface)
          (preserves_sumComm S'.surface S.surface))).toBordismB =
        Hom.ofDiffeo ((sumComm S.surface S'.surface).trans (sumComm S'.surface S.surface))
          (preserves_trans (preserves_sumComm S.surface S'.surface)
            (preserves_sumComm S'.surface S.surface)) :=
      (Hom.mk_eq_mk (ofDiffeo_equiv_relabelIn_cylinder _ _)).symm
    refine h2.trans ((Hom.ofDiffeo_congr _ (preserves_refl (S.sum S').surface) fun x => ?_).trans
      (Hom.ofDiffeo_refl (S.sum S').surface))
    rcases x with x | x <;> rfl
  · have hw := h.weight_eq_add_of_pushLagrangian_eq
      ((relabelIn_cylinder_pushLagrangian (sumComm S.surface S'.surface)
        (preserves_sumComm S.surface S'.surface) (S.sum S').lagrangian).trans
        (ExtendedSurface.sum_lagrangian_comap_sumComm S S'))
    rw [hw]
    rfl

/-- **A mapping cylinder which is not a cylinder.**  For a surface `S` with points, the bordism of
the mapping cylinder of the exchange of the two copies of `S` in `S ⊔ S` is not equivalent to
the cylinder over `S ⊔ S`: the diffeomorphism matters. -/
theorem ExtendedBordismB.not_equiv_cylinder_mappingCylinder_sumComm (S : ExtendedSurface)
    [Nonempty S.surface.carrier] :
    ¬ (ExtendedBordismB.mappingCylinder (S := S.sum S) (S' := S.sum S)
        (sumComm S.surface S.surface) (preserves_sumComm S.surface S.surface)).toBordismB.Equiv
      (BordismB.cylinder (S.sum S).surface) := fun h =>
  Hom.ofDiffeo_sumComm_ne_id S.surface
    ((Hom.mk_eq_mk (ofDiffeo_equiv_relabelIn_cylinder _ _)).trans (Hom.mk_eq_mk h))

/-- The mapping cylinder of the exchange of two 2-spheres: its bordism is not equivalent to the
cylinder over the two spheres. -/
theorem not_equiv_cylinder_mappingCylinder_sumComm_extendedTwoSphere :
    ¬ (ExtendedBordismB.mappingCylinder (S := extendedTwoSphere.sum extendedTwoSphere)
        (S' := extendedTwoSphere.sum extendedTwoSphere)
        (sumComm (ClosedOrientedManifold.sphere 2) (ClosedOrientedManifold.sphere 2))
        (preserves_sumComm (ClosedOrientedManifold.sphere 2)
          (ClosedOrientedManifold.sphere 2))).toBordismB.Equiv
      (BordismB.cylinder (extendedTwoSphere.sum extendedTwoSphere).surface) :=
  haveI := nonempty_extendedTwoSphere_carrier
  ExtendedBordismB.not_equiv_cylinder_mappingCylinder_sumComm extendedTwoSphere

open Manifold.FlatTorus in
/-- **Mapping cylinders of the identity with a non-zero Maslov index.**  On the torus let `L₁`,
`L₂`, `L₃` be the lines of the first winding class, of the second, and of their sum.  The
mapping cylinders of the identity of the torus from `L₁` to `L₂` and from `L₂` to `L₃` have a
gluing, and every gluing of them has the weight `1`, while its bordism is equivalent to the
cylinder over the torus: a mapping cylinder of the identity is the identity of the extended
surface only between equal Lagrangian subspaces. -/
theorem exists_isGluing_mappingCylinder_flatTorus :
    (∃ X j₁ j₂, (ExtendedBordismB.mappingCylinder
          (S := extendedTorus (windingClassOne ℝ) (windingClassOne_ne_zero ℝ))
          (S' := extendedTorus (windingClassTwo ℝ) (windingClassTwo_ne_zero ℝ))
          (Diffeomorph.refl (𝓡 2) flatTorus.carrier ∞) (preserves_refl flatTorus)).IsGluing
        (ExtendedBordismB.mappingCylinder
          (S := extendedTorus (windingClassTwo ℝ) (windingClassTwo_ne_zero ℝ))
          (S' := extendedTorus (windingClassOne ℝ + windingClassTwo ℝ)
            windingClassOne_add_windingClassTwo_ne_zero)
          (Diffeomorph.refl (𝓡 2) flatTorus.carrier ∞) (preserves_refl flatTorus)) X j₁ j₂) ∧
      ∀ X j₁ j₂, (ExtendedBordismB.mappingCylinder
          (S := extendedTorus (windingClassOne ℝ) (windingClassOne_ne_zero ℝ))
          (S' := extendedTorus (windingClassTwo ℝ) (windingClassTwo_ne_zero ℝ))
          (Diffeomorph.refl (𝓡 2) flatTorus.carrier ∞) (preserves_refl flatTorus)).IsGluing
        (ExtendedBordismB.mappingCylinder
          (S := extendedTorus (windingClassTwo ℝ) (windingClassTwo_ne_zero ℝ))
          (S' := extendedTorus (windingClassOne ℝ + windingClassTwo ℝ)
            windingClassOne_add_windingClassTwo_ne_zero)
          (Diffeomorph.refl (𝓡 2) flatTorus.carrier ∞) (preserves_refl flatTorus)) X j₁ j₂ →
        X.weight = 1 ∧ X.toBordismB.Equiv (BordismB.cylinder flatTorus) :=
  ⟨ExtendedBordismB.exists_isGluing _ _, fun _ _ _ h =>
    ⟨(ExtendedBordismB.IsGluing.weight_eq_one_of_cylinder_flatTorus h).1,
      h.toBordism_equiv_mappingCylinder_trans⟩⟩

end MappingCylinder

section DehnTwist

open Manifold.FlatTorus BordismB.ClosedOrientedManifold

/-- Equivalent bordisms carry every subspace of the first real cohomology of the incoming end to
the same subspace of the cohomology of the outgoing end. -/
theorem Equiv.pushLagrangian_eq {m : ℕ} {M N : ClosedOrientedManifold m} {W W' : BordismB M N}
    (h : W.Equiv W') (L : Submodule ℝ (singularCohomologyB ℝ M.carrier ℝ 1)) :
    W.pushLagrangian L = W'.pushLagrangian L := by
  obtain ⟨e, -, ⟨ε, hε, hin⟩, ⟨δ, hδ, hout⟩⟩ := h
  have hin' : W'.inEnd = (⟨e, e.continuous⟩ : C(W.carrier, W'.carrier)).comp W.inEnd :=
    ContinuousMap.ext fun x =>
      (hin (Manifold.halfLineMk 0, x) (by simpa [Manifold.halfLineMk] using hε)).symm
  have hout' : W'.outEnd = (⟨e, e.continuous⟩ : C(W.carrier, W'.carrier)).comp W.outEnd :=
    ContinuousMap.ext fun y =>
      (hout (Manifold.halfLineMk 0, y) (by simpa [Manifold.halfLineMk] using hδ)).symm
  have hsurj : Function.Surjective
      (singularCohomologyB.map ℝ ℝ 1 (⟨e, e.continuous⟩ : C(W.carrier, W'.carrier))) := by
    intro c
    refine ⟨singularCohomologyB.map ℝ ℝ 1
      (⟨e.symm, e.symm.continuous⟩ : C(W'.carrier, W.carrier)) c, ?_⟩
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
    have hid : (⟨e.symm, e.symm.continuous⟩ : C(W'.carrier, W.carrier)).comp
        (⟨e, e.continuous⟩ : C(W.carrier, W'.carrier)) = ContinuousMap.id W.carrier :=
      ContinuousMap.ext e.symm_apply_apply
    rw [hid, singularCohomologyB.map_id, LinearMap.id_apply]
  unfold BordismB.pushLagrangian
  rw [hin', hout', singularCohomologyB.map_comp, singularCohomologyB.map_comp, Submodule.comap_comp,
    Submodule.map_comp, Submodule.map_comap_eq_of_surjective hsurj]

/-- Equivalent bordisms carry every subspace of the first real cohomology of the outgoing end
back to the same subspace of the cohomology of the incoming end. -/
theorem Equiv.pullLagrangian_eq {m : ℕ} {M N : ClosedOrientedManifold m} {W W' : BordismB M N}
    (h : W.Equiv W') (L : Submodule ℝ (singularCohomologyB ℝ N.carrier ℝ 1)) :
    W.pullLagrangian L = W'.pullLagrangian L := by
  obtain ⟨e, -, ⟨ε, hε, hin⟩, ⟨δ, hδ, hout⟩⟩ := h
  have hin' : W'.inEnd = (⟨e, e.continuous⟩ : C(W.carrier, W'.carrier)).comp W.inEnd :=
    ContinuousMap.ext fun x =>
      (hin (Manifold.halfLineMk 0, x) (by simpa [Manifold.halfLineMk] using hε)).symm
  have hout' : W'.outEnd = (⟨e, e.continuous⟩ : C(W.carrier, W'.carrier)).comp W.outEnd :=
    ContinuousMap.ext fun y =>
      (hout (Manifold.halfLineMk 0, y) (by simpa [Manifold.halfLineMk] using hδ)).symm
  have hsurj : Function.Surjective
      (singularCohomologyB.map ℝ ℝ 1 (⟨e, e.continuous⟩ : C(W.carrier, W'.carrier))) := by
    intro c
    refine ⟨singularCohomologyB.map ℝ ℝ 1
      (⟨e.symm, e.symm.continuous⟩ : C(W'.carrier, W.carrier)) c, ?_⟩
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
    have hid : (⟨e.symm, e.symm.continuous⟩ : C(W'.carrier, W.carrier)).comp
        (⟨e, e.continuous⟩ : C(W.carrier, W'.carrier)) = ContinuousMap.id W.carrier :=
      ContinuousMap.ext e.symm_apply_apply
    rw [hid, singularCohomologyB.map_id, LinearMap.id_apply]
  unfold BordismB.pullLagrangian
  rw [hin', hout', singularCohomologyB.map_comp, singularCohomologyB.map_comp, Submodule.comap_comp,
    Submodule.map_comp, Submodule.map_comap_eq_of_surjective hsurj]

/-- The first winding class of the torus is not a multiple of the sum of the two winding
classes. -/
theorem windingClassOne_notMem_span_add :
    windingClassOne ℝ ∉ Submodule.span ℝ {windingClassOne ℝ + windingClassTwo ℝ} := fun h => by
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h
  have h1 := congrArg (periodOne ℝ) ha
  have h2 := congrArg (periodTwo ℝ) ha
  rw [map_smul, map_add, periodOne_windingClassOne, periodOne_windingClassTwo, add_zero,
    smul_eq_mul, mul_one] at h1
  rw [map_smul, map_add, periodTwo_windingClassOne, periodTwo_windingClassTwo, zero_add,
    smul_eq_mul, mul_one] at h2
  exact zero_ne_one (h2.symm.trans h1)

/-- **The Dehn twist moves points.**  The Dehn twist of the torus `ℝ² / ℤ²` sends the class of
`(a, b)` to the class of `(a + b, b)`; it is not the identity: it fixes the class of `(1/2, 0)`
and it sends the class of `(0, 1/2)` to the class of `(1/2, 1/2)`, another point. -/
theorem dehnTwist_proj_pt (a b : ℝ) :
    dehnTwist (proj (pt a b)) = proj (pt (a + b) b) ∧
      dehnTwist (proj (pt (1 / 2) 0)) = proj (pt (1 / 2) 0) ∧
      dehnTwist (proj (pt 0 (1 / 2))) ≠ proj (pt 0 (1 / 2)) := by
  refine ⟨dehnTwist_proj a b, ?_, fun h => ?_⟩
  · rw [dehnTwist_proj, add_zero]
  · rw [dehnTwist_proj, zero_add, proj_eq_proj_iff] at h
    obtain ⟨n, hn⟩ := h 0
    have h1 : ((pt 0 (1 / 2)) 0 : ℝ) = 0 := rfl
    have h2 : ((pt (1 / 2) (1 / 2)) 0 : ℝ) = 1 / 2 := rfl
    rw [h1, h2] at hn
    have h3 : (2 * n : ℤ) = -1 := by
      have : ((2 * n : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast this
    omega

/-- **The Dehn twist on the lines of the cohomology of the torus.**  The classes whose pull-back
along the Dehn twist `(x, y) ↦ (x + y, y)` is a multiple of the sum `dx + dy` of the two winding
classes are the multiples of the first winding class `dx`, and the pull-backs of the multiples
of `dx` are the multiples of `dx + dy`; the pull-backs of the multiples of the second winding
class `dy` are the multiples of `dy`. -/
theorem comap_map_dehnTwist_span :
    (Submodule.span ℝ {windingClassOne ℝ + windingClassTwo ℝ}).comap
          (singularCohomologyB.map ℝ ℝ 1 ⟨dehnTwist, dehnTwist.continuous⟩) =
        Submodule.span ℝ {windingClassOne ℝ} ∧
      (Submodule.span ℝ {windingClassOne ℝ}).map
          (singularCohomologyB.map ℝ ℝ 1 ⟨dehnTwist, dehnTwist.continuous⟩) =
        Submodule.span ℝ {windingClassOne ℝ + windingClassTwo ℝ} ∧
      (Submodule.span ℝ {windingClassTwo ℝ}).map
          (singularCohomologyB.map ℝ ℝ 1 ⟨dehnTwist, dehnTwist.continuous⟩) =
        Submodule.span ℝ {windingClassTwo ℝ} := by
  refine ⟨?_, ?_, ?_⟩
  · ext v
    rw [Submodule.mem_comap, Submodule.mem_span_singleton, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨c, hc⟩
      have h1 := congrArg (periodOne ℝ) hc
      have h2 := congrArg (periodTwo ℝ) hc
      rw [map_smul, map_add, periodOne_windingClassOne, periodOne_windingClassTwo, add_zero,
        smul_eq_mul, mul_one, periodOne_map_dehnTwist] at h1
      rw [map_smul, map_add, periodTwo_windingClassOne, periodTwo_windingClassTwo, zero_add,
        smul_eq_mul, mul_one, periodTwo_map_dehnTwist] at h2
      refine ⟨periodOne ℝ v, eq_of_periodOne_eq_of_periodTwo_eq ℝ ?_ ?_⟩
      · rw [map_smul, periodOne_windingClassOne, smul_eq_mul, mul_one]
      · rw [map_smul, periodTwo_windingClassOne, smul_zero]
        linarith
    · rintro ⟨c, rfl⟩
      exact ⟨c, by rw [map_smul, map_dehnTwist_windingClassOne]⟩
  · rw [Submodule.map_span, Set.image_singleton, map_dehnTwist_windingClassOne]
  · rw [Submodule.map_span, Set.image_singleton, map_dehnTwist_windingClassTwo]

/-- **The mapping cylinder of the Dehn twist.**  The Dehn twist `(x, y) ↦ (x + y, y)` of the
torus `ℝ² / ℤ²` preserves orientation, so it has a mapping cylinder between any two extended
tori.  This mapping cylinder carries the line of the sum `dx + dy` of the two winding classes to
the line of the first winding class `dx`, and it carries the line of `dx` back to the line of
`dx + dy`: the classes are transported by the twist, not by the identity.  The line of the
second winding class `dy`, which the twist fixes, is carried back to itself. -/
theorem mappingCylinder_dehnTwist_pushLagrangian_pullLagrangian
    {u u' : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1} (hu : u ≠ 0) (hu' : u' ≠ 0) :
    (ExtendedBordismB.mappingCylinder (S := extendedTorus u hu) (S' := extendedTorus u' hu')
          dehnTwist preserves_dehnTwist).toBordismB.pushLagrangian
          (Submodule.span ℝ {windingClassOne ℝ + windingClassTwo ℝ}) =
        Submodule.span ℝ {windingClassOne ℝ} ∧
      (ExtendedBordismB.mappingCylinder (S := extendedTorus u hu) (S' := extendedTorus u' hu')
          dehnTwist preserves_dehnTwist).toBordismB.pullLagrangian
          (Submodule.span ℝ {windingClassOne ℝ}) =
        Submodule.span ℝ {windingClassOne ℝ + windingClassTwo ℝ} ∧
      (ExtendedBordismB.mappingCylinder (S := extendedTorus u hu) (S' := extendedTorus u' hu')
          dehnTwist preserves_dehnTwist).toBordismB.pullLagrangian
          (Submodule.span ℝ {windingClassTwo ℝ}) =
        Submodule.span ℝ {windingClassTwo ℝ} := by
  have h := ExtendedBordismB.mappingCylinder_pushLagrangian_pullLagrangian
    (S := extendedTorus u hu) (S' := extendedTorus u' hu') dehnTwist preserves_dehnTwist
    (Submodule.span ℝ {windingClassOne ℝ + windingClassTwo ℝ})
    (Submodule.span ℝ {windingClassOne ℝ})
  have h' := ExtendedBordismB.mappingCylinder_pushLagrangian_pullLagrangian
    (S := extendedTorus u hu) (S' := extendedTorus u' hu') dehnTwist preserves_dehnTwist
    (Submodule.span ℝ {windingClassOne ℝ + windingClassTwo ℝ})
    (Submodule.span ℝ {windingClassTwo ℝ})
  exact ⟨h.1.trans comap_map_dehnTwist_span.1, h.2.trans comap_map_dehnTwist_span.2.1,
    h'.2.trans comap_map_dehnTwist_span.2.2⟩

/-- **A mapping cylinder over a connected surface which is not a cylinder.**  The bordism of the
mapping cylinder of the Dehn twist of the torus is not equivalent to the cylinder over the
torus: the cylinder carries the line of `dx + dy` to itself, the mapping cylinder of the twist
carries it to the line of `dx`. -/
theorem not_equiv_cylinder_mappingCylinder_dehnTwist
    {u u' : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1} (hu : u ≠ 0) (hu' : u' ≠ 0) :
    ¬ (ExtendedBordismB.mappingCylinder (S := extendedTorus u hu) (S' := extendedTorus u' hu')
        dehnTwist preserves_dehnTwist).toBordismB.Equiv (BordismB.cylinder flatTorus) := fun h => by
  have h1 := h.pushLagrangian_eq (Submodule.span ℝ {windingClassOne ℝ + windingClassTwo ℝ})
  rw [(mappingCylinder_dehnTwist_pushLagrangian_pullLagrangian hu hu').1,
    cylinder_pushLagrangian] at h1
  exact windingClassOne_notMem_span_add (h1 ▸ Submodule.mem_span_singleton_self _)

/-- **The weight sees the diffeomorphism.**  On the torus let `L₁`, `L₂`, `L₃` be the lines of
the first winding class `dx`, of the second `dy`, and of their sum.  The mapping cylinder of the
Dehn twist `(x, y) ↦ (x + y, y)` from `L₃` to `L₂` has a gluing with the cylinder from `L₂` to
`L₃`, and every such gluing has the weight `1`: the twist carries `L₃` to `L₁`, and the Maslov
index of `L₁`, `L₂`, `L₃` is `-1`.  With the identity in place of the twist, that is for the
cylinder from `L₃` to `L₂`, every gluing has the weight `0`. -/
theorem exists_isGluing_mappingCylinder_dehnTwist :
    (∃ X j₁ j₂, (ExtendedBordismB.mappingCylinder
          (S := extendedTorus (windingClassOne ℝ + windingClassTwo ℝ)
            windingClassOne_add_windingClassTwo_ne_zero)
          (S' := extendedTorus (windingClassTwo ℝ) (windingClassTwo_ne_zero ℝ))
          dehnTwist preserves_dehnTwist).IsGluing
        (ExtendedBordismB.cylinder flatTorus
          (isLagrangian_flatTorus_span_singleton (windingClassTwo_ne_zero ℝ))
          (isLagrangian_flatTorus_span_singleton windingClassOne_add_windingClassTwo_ne_zero))
        X j₁ j₂) ∧
      (∀ X j₁ j₂, (ExtendedBordismB.mappingCylinder
          (S := extendedTorus (windingClassOne ℝ + windingClassTwo ℝ)
            windingClassOne_add_windingClassTwo_ne_zero)
          (S' := extendedTorus (windingClassTwo ℝ) (windingClassTwo_ne_zero ℝ))
          dehnTwist preserves_dehnTwist).IsGluing
        (ExtendedBordismB.cylinder flatTorus
          (isLagrangian_flatTorus_span_singleton (windingClassTwo_ne_zero ℝ))
          (isLagrangian_flatTorus_span_singleton windingClassOne_add_windingClassTwo_ne_zero))
        X j₁ j₂ → X.weight = 1) ∧
      ∀ X j₁ j₂, (ExtendedBordismB.cylinder flatTorus
          (isLagrangian_flatTorus_span_singleton windingClassOne_add_windingClassTwo_ne_zero)
          (isLagrangian_flatTorus_span_singleton (windingClassTwo_ne_zero ℝ))).IsGluing
        (ExtendedBordismB.cylinder flatTorus
          (isLagrangian_flatTorus_span_singleton (windingClassTwo_ne_zero ℝ))
          (isLagrangian_flatTorus_span_singleton windingClassOne_add_windingClassTwo_ne_zero))
        X j₁ j₂ → X.weight = 0 := by
  refine ⟨ExtendedBordismB.exists_isGluing _ _, ?_, ?_⟩
  · intro X j₁ j₂ h
    have key : (periodForm ℝ).maslovIndexB (Submodule.span ℝ {windingClassOne ℝ})
        (Submodule.span ℝ {windingClassTwo ℝ})
        (Submodule.span ℝ {windingClassOne ℝ + windingClassTwo ℝ}) = -1 :=
      LinearMap.BilinForm.maslovIndex_span_singleton _ (periodForm_self ℝ)
        (periodForm_windingClassOne_windingClassTwo ℝ)
    refine (h.weight_eq (isIntersectionForm_flatTorus_periodForm ℝ)).trans ?_
    show (0 : ℤ) + 0 - (periodForm ℝ).maslovIndexB
      ((ExtendedBordismB.mappingCylinder
          (S := extendedTorus (windingClassOne ℝ + windingClassTwo ℝ)
            windingClassOne_add_windingClassTwo_ne_zero)
          (S' := extendedTorus (windingClassTwo ℝ) (windingClassTwo_ne_zero ℝ))
          dehnTwist preserves_dehnTwist).toBordismB.pushLagrangian
        (Submodule.span ℝ {windingClassOne ℝ + windingClassTwo ℝ}))
      (Submodule.span ℝ {windingClassTwo ℝ})
      ((BordismB.cylinder flatTorus).pullLagrangian
        (Submodule.span ℝ {windingClassOne ℝ + windingClassTwo ℝ})) = 1
    rw [(mappingCylinder_dehnTwist_pushLagrangian_pullLagrangian _ _).1, cylinder_pullLagrangian]
    exact (congrArg (fun z : ℤ => 0 + 0 - z) key).trans (by norm_num)
  · intro X j₁ j₂ h
    refine (h.weight_eq (isIntersectionForm_flatTorus_periodForm ℝ)).trans ?_
    show (0 : ℤ) + 0 - (periodForm ℝ).maslovIndexB
      ((BordismB.cylinder flatTorus).pushLagrangian
        (Submodule.span ℝ {windingClassOne ℝ + windingClassTwo ℝ}))
      (Submodule.span ℝ {windingClassTwo ℝ})
      ((BordismB.cylinder flatTorus).pullLagrangian
        (Submodule.span ℝ {windingClassOne ℝ + windingClassTwo ℝ})) = 0
    rw [cylinder_pushLagrangian, cylinder_pullLagrangian]
    exact (congrArg (fun z : ℤ => 0 + 0 - z)
      (LinearMap.BilinForm.maslovIndex_self_outer _ (periodForm_self ℝ) _ _)).trans (by norm_num)

/-- **The twist and back.**  The mapping cylinder of the Dehn twist from the line of `dx + dy` to
the line of `dx`, which is the image of the first line under the twist, and the mapping cylinder
of the inverse twist back glue to the identity: every gluing of them has a bordism equivalent to
the cylinder over the torus, and the weight `0`. -/
theorem ExtendedBordismB.IsGluing.of_mappingCylinder_dehnTwist_symm
    {X : ExtendedBordismB
      (extendedTorus (windingClassOne ℝ + windingClassTwo ℝ)
        windingClassOne_add_windingClassTwo_ne_zero)
      (extendedTorus (windingClassOne ℝ + windingClassTwo ℝ)
        windingClassOne_add_windingClassTwo_ne_zero)}
    {j₁ : (ExtendedBordismB.mappingCylinder
        (S := extendedTorus (windingClassOne ℝ + windingClassTwo ℝ)
          windingClassOne_add_windingClassTwo_ne_zero)
        (S' := extendedTorus (windingClassOne ℝ) (windingClassOne_ne_zero ℝ))
        dehnTwist preserves_dehnTwist).toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : (ExtendedBordismB.mappingCylinder
        (S := extendedTorus (windingClassOne ℝ) (windingClassOne_ne_zero ℝ))
        (S' := extendedTorus (windingClassOne ℝ + windingClassTwo ℝ)
          windingClassOne_add_windingClassTwo_ne_zero)
        dehnTwist.symm (preserves_symm (A := flatTorus) (B := flatTorus) dehnTwist
          preserves_dehnTwist)).toBordismB.carrier → X.toBordismB.carrier}
    (h : (ExtendedBordismB.mappingCylinder
        (S := extendedTorus (windingClassOne ℝ + windingClassTwo ℝ)
          windingClassOne_add_windingClassTwo_ne_zero)
        (S' := extendedTorus (windingClassOne ℝ) (windingClassOne_ne_zero ℝ))
        dehnTwist preserves_dehnTwist).IsGluing
      (ExtendedBordismB.mappingCylinder
        (S := extendedTorus (windingClassOne ℝ) (windingClassOne_ne_zero ℝ))
        (S' := extendedTorus (windingClassOne ℝ + windingClassTwo ℝ)
          windingClassOne_add_windingClassTwo_ne_zero)
        dehnTwist.symm
        (preserves_symm (A := flatTorus) (B := flatTorus) dehnTwist preserves_dehnTwist))
      X j₁ j₂) :
    X.toBordismB.Equiv (BordismB.cylinder flatTorus) ∧ X.weight = 0 := by
  constructor
  · refine h.toBordism_equiv_mappingCylinder_trans.trans (Hom.mk_eq_mk_iff.1 ?_)
    have h2 : Hom.mk (ExtendedBordismB.mappingCylinder
        (S := extendedTorus (windingClassOne ℝ + windingClassTwo ℝ)
          windingClassOne_add_windingClassTwo_ne_zero)
        (S' := extendedTorus (windingClassOne ℝ + windingClassTwo ℝ)
          windingClassOne_add_windingClassTwo_ne_zero)
        (dehnTwist.trans dehnTwist.symm)
        (preserves_trans (M := flatTorus) (N := flatTorus) (P := flatTorus) preserves_dehnTwist
          (preserves_symm (A := flatTorus) (B := flatTorus) dehnTwist
            preserves_dehnTwist))).toBordismB =
        Hom.ofDiffeo (dehnTwist.trans dehnTwist.symm)
          (preserves_trans (M := flatTorus) (N := flatTorus) (P := flatTorus) preserves_dehnTwist
            (preserves_symm (A := flatTorus) (B := flatTorus) dehnTwist preserves_dehnTwist)) :=
      (Hom.mk_eq_mk (ofDiffeo_equiv_relabelIn_cylinder _ _)).symm
    exact h2.trans ((Hom.ofDiffeo_congr _ (preserves_refl flatTorus)
      fun x => dehnTwist.symm_apply_apply x).trans (Hom.ofDiffeo_refl flatTorus))
  · have hw := h.weight_eq_add_of_pushLagrangian_eq
      (mappingCylinder_dehnTwist_pushLagrangian_pullLagrangian _ _).1
    rw [hw]
    rfl

end DehnTwist

section Transport

open Manifold.FlatTorus BordismB.ClosedOrientedManifold

/-- **The intersection form is natural under orientation-preserving diffeomorphisms.**  If `f`
is an orientation-preserving diffeomorphism from `M` onto `N` and `β` is an intersection form
of `M`, then `(a, b) ↦ β (f^* a) (f^* b)` is an intersection form of `N`: the image of a
fundamental cycle of `M` is a fundamental cycle of `N`. -/
theorem ClosedOrientedManifold.IsCupPairing.compl₁₂_map {k : ℕ}
    {M N : ClosedOrientedManifold (k + k)} {R : Type*} [CommRing R]
    {β : LinearMap.BilinForm R (singularCohomologyB R M.carrier R k)}
    (hβ : M.IsCupPairing R β)
    (f : M.carrier ≃ₘ^∞⟮𝓡 (k + k), 𝓡 (k + k)⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) :
    N.IsCupPairing R (β.compl₁₂ (singularCohomologyB.map R R k ⟨f, f.continuous⟩)
      (singularCohomologyB.map R R k ⟨f, f.continuous⟩)) := by
  obtain ⟨z, hz, h⟩ := hβ
  refine ⟨singularChainPush (k + k) ⟨f, f.continuous⟩ z, hz.push_diffeomorph f hf, fun φ ψ => ?_⟩
  refine (h (singularCocycleMap R R k ⟨f, f.continuous⟩ φ)
    (singularCocycleMap R R k ⟨f, f.continuous⟩ ψ)).trans ?_
  rw [linearCombination_singularChainPush, coe_singularCocycleMap, coe_singularCocycleMap,
    ← singularCochainMap_cochainCup]
  rfl

/-- The pull-back of cohomology classes along a diffeomorphism is surjective: the pull-back
along the inverse diffeomorphism is a right inverse. -/
theorem surjective_map_diffeomorph {m : ℕ} {M N : ClosedOrientedManifold m}
    (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier) :
    Function.Surjective (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) := fun c => by
  refine ⟨singularCohomologyB.map ℝ ℝ 1 ⟨f.symm, f.symm.continuous⟩ c, ?_⟩
  rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
  have hid : (⟨f.symm, f.symm.continuous⟩ : C(N.carrier, M.carrier)).comp
      (⟨f, f.continuous⟩ : C(M.carrier, N.carrier)) = ContinuousMap.id M.carrier :=
    ContinuousMap.ext f.symm_apply_apply
  rw [hid, singularCohomologyB.map_id, LinearMap.id_apply]

/-- **A diffeomorphism carries Lagrangian subspaces to Lagrangian subspaces.**  If `f` is an
orientation-preserving diffeomorphism from the surface `S` onto the surface `S'` and `L` is a
Lagrangian subspace of the first cohomology of `S`, then the classes of `S'` whose pull-back
along `f` lies in `L` form a Lagrangian subspace of `S'`. -/
theorem ClosedOrientedManifold.IsLagrangianB.comap_map {S S' : ClosedOrientedManifold 2}
    {L : Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1)} (hL : S.IsLagrangianB L)
    (f : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.carrier) (hf : S.orientation.Preserves S'.orientation f) :
    S'.IsLagrangianB (L.comap (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩)) := by
  obtain ⟨β, hβ, hiso, hmax⟩ := hL
  refine ⟨_, hβ.compl₁₂_map f hf, fun a ha b hb => hiso _ ha _ hb, fun L' hL' hiso' a ha => ?_⟩
  refine hmax (L'.map (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩)) (fun x hx => ?_) ?_
    ⟨a, ha, rfl⟩
  · obtain ⟨y, rfl⟩ := surjective_map_diffeomorph f x
    exact ⟨y, hL' hx, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact hiso' x hx y hy

/-- **A mapping cylinder carries Lagrangian subspaces to Lagrangian subspaces**, in both
directions: the subspace carried through the mapping cylinder of `f` from a Lagrangian subspace
of the source is a Lagrangian subspace of the target, and the subspace carried back from a
Lagrangian subspace of the target is a Lagrangian subspace of the source. -/
theorem ExtendedBordismB.mappingCylinder_isLagrangian {S S' : ExtendedSurface}
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier)
    (hf : S.surface.orientation.Preserves S'.surface.orientation f)
    {L : Submodule ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1)}
    {L' : Submodule ℝ (singularCohomologyB ℝ S'.surface.carrier ℝ 1)}
    (hL : S.surface.IsLagrangianB L) (hL' : S'.surface.IsLagrangianB L') :
    S'.surface.IsLagrangianB ((ExtendedBordismB.mappingCylinder f hf).toBordismB.pushLagrangian L) ∧
      S.surface.IsLagrangianB
        ((ExtendedBordismB.mappingCylinder f hf).toBordismB.pullLagrangian L') := by
  have h := ExtendedBordismB.mappingCylinder_pushLagrangian_pullLagrangian f hf L L'
  rw [h.1, h.2]
  refine ⟨hL.comap_map f hf, ?_⟩
  have hmap : L'.map (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) =
      L'.comap (singularCohomologyB.map ℝ ℝ 1 ⟨f.symm, f.symm.continuous⟩) := by
    have h1 : ∀ c, singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩
        (singularCohomologyB.map ℝ ℝ 1 ⟨f.symm, f.symm.continuous⟩ c) = c := fun c => by
      rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
      have hid : (⟨f.symm, f.symm.continuous⟩ : C(S'.surface.carrier, S.surface.carrier)).comp
          (⟨f, f.continuous⟩ : C(S.surface.carrier, S'.surface.carrier)) =
          ContinuousMap.id S.surface.carrier := ContinuousMap.ext f.symm_apply_apply
      rw [hid, singularCohomologyB.map_id, LinearMap.id_apply]
    have h2 : ∀ c, singularCohomologyB.map ℝ ℝ 1 ⟨f.symm, f.symm.continuous⟩
        (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩ c) = c := fun c => by
      rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
      have hid : (⟨f, f.continuous⟩ : C(S.surface.carrier, S'.surface.carrier)).comp
          (⟨f.symm, f.symm.continuous⟩ : C(S'.surface.carrier, S.surface.carrier)) =
          ContinuousMap.id S'.surface.carrier := ContinuousMap.ext f.apply_symm_apply
      rw [hid, singularCohomologyB.map_id, LinearMap.id_apply]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (Submodule.mem_comap).2 ((h2 y).symm ▸ hy)
    · intro hx
      exact ⟨_, hx, h1 x⟩
  rw [hmap]
  exact hL'.comap_map f.symm (preserves_symm f hf)

/-- **A gluing of weight `-1`.**  On the torus let `L₁`, `L₂`, `L₃` be the lines of the first
winding class, of the second, and of their sum.  In the order opposite to that of
`exists_isGluing_cylinder_flatTorus`, the cylinder from `L₃` to `L₂` and the cylinder from `L₂`
to `L₁` have a gluing, and every gluing of them has the weight `-1`: the Maslov index changes
sign when the two outer subspaces are exchanged.  So gluing alone gives negative weights. -/
theorem exists_isGluing_cylinder_flatTorus_neg :
    (∃ X j₁ j₂, (ExtendedBordismB.cylinder flatTorus
          (isLagrangian_flatTorus_span_singleton windingClassOne_add_windingClassTwo_ne_zero)
          (isLagrangian_flatTorus_span_singleton (windingClassTwo_ne_zero ℝ))).IsGluing
        (ExtendedBordismB.cylinder flatTorus
          (isLagrangian_flatTorus_span_singleton (windingClassTwo_ne_zero ℝ))
          (isLagrangian_flatTorus_span_singleton (windingClassOne_ne_zero ℝ))) X j₁ j₂) ∧
      ∀ X j₁ j₂, (ExtendedBordismB.cylinder flatTorus
          (isLagrangian_flatTorus_span_singleton windingClassOne_add_windingClassTwo_ne_zero)
          (isLagrangian_flatTorus_span_singleton (windingClassTwo_ne_zero ℝ))).IsGluing
        (ExtendedBordismB.cylinder flatTorus
          (isLagrangian_flatTorus_span_singleton (windingClassTwo_ne_zero ℝ))
          (isLagrangian_flatTorus_span_singleton (windingClassOne_ne_zero ℝ))) X j₁ j₂ →
        X.weight = -1 := by
  refine ⟨ExtendedBordismB.exists_isGluing _ _, fun X j₁ j₂ h => ?_⟩
  have key : (periodForm ℝ).maslovIndexB (Submodule.span ℝ {windingClassOne ℝ})
      (Submodule.span ℝ {windingClassTwo ℝ})
      (Submodule.span ℝ {windingClassOne ℝ + windingClassTwo ℝ}) = -1 :=
    LinearMap.BilinForm.maslovIndex_span_singleton _ (periodForm_self ℝ)
      (periodForm_windingClassOne_windingClassTwo ℝ)
  have key' : (periodForm ℝ).maslovIndexB (Submodule.span ℝ {windingClassOne ℝ + windingClassTwo ℝ})
      (Submodule.span ℝ {windingClassTwo ℝ}) (Submodule.span ℝ {windingClassOne ℝ}) = 1 := by
    rw [LinearMap.BilinForm.maslovIndex_swap_outer _ (periodForm_self ℝ), key]
    norm_num
  refine (h.weight_eq (isIntersectionForm_flatTorus_periodForm ℝ)).trans ?_
  show (0 : ℤ) + 0 - (periodForm ℝ).maslovIndexB
    ((BordismB.cylinder flatTorus).pushLagrangian
      (Submodule.span ℝ {windingClassOne ℝ + windingClassTwo ℝ}))
    (Submodule.span ℝ {windingClassTwo ℝ})
    ((BordismB.cylinder flatTorus).pullLagrangian (Submodule.span ℝ {windingClassOne ℝ})) = -1
  rw [cylinder_pushLagrangian, cylinder_pullLagrangian]
  exact (congrArg (fun z : ℤ => 0 + 0 - z) key').trans (by norm_num)

end Transport

section Circles

open ParametrizedSurface Metric Set FurtherNotions

/-- Two surfaces with boundary circles have a disjoint union with boundary circles.  Its capped
surface is the disjoint union of the two capped surfaces, it has the circles of both, and it
consists of the two surfaces. -/
theorem ParametrizedSurface.nonempty_union_surfaceSum (S T : ParametrizedSurface) :
    Nonempty (ParametrizedSurface.Union S T (surfaceSum S T)) ∧
      (surfaceSum S T).toExtendedSurface = S.toExtendedSurface.sum T.toExtendedSurface ∧
      Nat.card (surfaceSum S T).index = Nat.card S.index + Nat.card T.index ∧
      (surfaceSum S T).body = (Sum.inl '' S.body ∪ Sum.inr '' T.body :
        Set (S.surface.carrier ⊕ T.surface.carrier)) := by
  refine ⟨⟨surfaceSumUnion S T⟩, rfl, Nat.card_sum, ?_⟩
  change (⋃ i : S.index ⊕ T.index,
    Sum.elim (fun i => Sum.inl ∘ S.disc i) (fun j => Sum.inr ∘ T.disc j) i '' ball 0 1)ᶜ = _
  ext (x | x) <;> simp [body]

/-- The disjoint union of two surfaces without boundary circles has none either, and it is the
disjoint union of closed extended surfaces. -/
theorem ParametrizedSurface.surfaceSum_of_isEmpty (S T : ParametrizedSurface) [IsEmpty S.index]
    [IsEmpty T.index] : IsEmpty (surfaceSum S T).index ∧
      (surfaceSum S T).toExtendedSurface = S.toExtendedSurface.sum T.toExtendedSurface :=
  ⟨inferInstanceAs (IsEmpty (S.index ⊕ T.index)), rfl⟩

/-- Without boundary circles the two disjoint unions agree: a surface is a disjoint union of two
closed surfaces exactly when it is closed and an orientation-preserving homeomorphism onto their
disjoint union as extended surfaces carries Lagrangian subspace to Lagrangian subspace. -/
theorem ParametrizedSurface.nonempty_union_iff_of_isEmpty {S T U : ParametrizedSurface}
    [IsEmpty S.index] [IsEmpty T.index] :
    Nonempty (ParametrizedSurface.Union S T U) ↔ IsEmpty U.index ∧
      ∃ e : U.surface.carrier ≃ₜ
          (S.toExtendedSurface.sum T.toExtendedSurface).surface.carrier,
        U.surface.orientation.HomeomorphPreserves
            (S.toExtendedSurface.sum T.toExtendedSurface).surface.orientation e ∧
          (S.toExtendedSurface.sum T.toExtendedSurface).lagrangian.map
            (singularCohomologyB.map ℝ ℝ 1 (e : C(U.surface.carrier,
              (S.toExtendedSurface.sum T.toExtendedSurface).surface.carrier))) =
            U.lagrangian := by
  refine ⟨fun ⟨P⟩ => ⟨P.indexEquiv.isEmpty, P.homeo, P.preserves, P.lagrangian_eq.symm⟩,
    fun ⟨h, e, he, hL⟩ => ⟨?_⟩⟩
  exact
    { homeo := e
      preserves := he
      indexEquiv := _root_.Equiv.equivOfIsEmpty _ _
      disc_inl := fun i => isEmptyElim i
      disc_inr := fun i => isEmptyElim i
      lagrangian_eq := hL.symm }

/-- An annulus: the sphere with two holes. -/
noncomputable abbrev twoHoledSphere : ParametrizedSurface where
  toExtendedSurface := StereoSphere.extended
  index := Fin 2
  disc k := FurtherTheory.SMoveTorus.threeHoled.disc k.castSucc
  continuousOn_disc _ := FurtherTheory.SMoveTorus.threeHoled.continuousOn_disc _
  injOn_disc _ := FurtherTheory.SMoveTorus.threeHoled.injOn_disc _
  disjoint_disc _ _ h :=
    FurtherTheory.SMoveTorus.threeHoled.disjoint_disc ((Fin.castSucc_injective 2).ne h)
  preserves_disc _ := FurtherTheory.SMoveTorus.threeHoled.preserves_disc _

/-- Two annuli side by side: the capped surface is the disjoint union of two spheres, and there
are four boundary circles. -/
theorem nonempty_union_twoHoledSphere :
    Nonempty (ParametrizedSurface.Union twoHoledSphere twoHoledSphere
        (surfaceSum twoHoledSphere twoHoledSphere)) ∧
      (surfaceSum twoHoledSphere twoHoledSphere).toExtendedSurface =
        StereoSphere.extended.sum StereoSphere.extended ∧
      Nat.card (surfaceSum twoHoledSphere twoHoledSphere).index = 4 :=
  ⟨⟨surfaceSumUnion _ _⟩, rfl, Nat.card_sum.trans (by simp)⟩

/-- The disjoint union of two morphisms of surfaces with boundary circles: it is represented by
the two homeomorphisms side by side, and its integer is the sum of the two integers. -/
theorem ParametrizedSurface.Morphism.isRepresentedBy_sumCongr {S S' T T' : ParametrizedSurface}
    {f : Morphism S S'} {g : Morphism T T'} {h : S.surface.carrier ≃ₜ S'.surface.carrier}
    {k : T.surface.carrier ≃ₜ T'.surface.carrier} (hf : f.IsRepresentedBy h)
    (hg : g.IsRepresentedBy k) :
    (morphismSum f g).IsRepresentedBy (h.sumCongr k) ∧
      (morphismSum f g).weight = f.weight + g.weight := by
  obtain ⟨hh, eh⟩ := hf
  obtain ⟨hk, ek⟩ := hg
  refine ⟨⟨Union.isDiscHomeo_homeoMap (surfaceSumUnion S T) (surfaceSumUnion S' T') hh hk, ?_⟩,
    rfl⟩
  simp only [morphismSum, Union.morphism]
  rw [← eh, ← ek]
  rfl

/-- The disjoint union `f ⊔ g` of two diffeomorphisms of closed surfaces: its mapping cylinder is
the disjoint union of the mapping cylinders of `f` and of `g`, with the sum of their weights. -/
theorem ExtendedBordismB.sum_mappingCylinder_equiv {S S' T T' : ExtendedSurface}
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier)
    (hf : S.surface.orientation.Preserves S'.surface.orientation f)
    (g : T.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T'.surface.carrier)
    (hg : T.surface.orientation.Preserves T'.surface.orientation g) :
    ((mappingCylinder f hf).sum (mappingCylinder g hg)).toBordismB.Equiv
        (mappingCylinder (S := S.sum T) (S' := S'.sum T')
          (ClosedOrientedManifold.sumCongr f g)
          (ClosedOrientedManifold.preserves_sumCongr hf hg)).toBordismB ∧
      ((mappingCylinder f hf).sum (mappingCylinder g hg)).weight =
        (mappingCylinder (S := S.sum T) (S' := S'.sum T')
          (ClosedOrientedManifold.sumCongr f g)
          (ClosedOrientedManifold.preserves_sumCongr hf hg)).weight :=
  ⟨(relabelIn_sum_equiv _ _ f hf g hg).trans
    ((cylinder_sum_equiv S'.surface T'.surface).relabelIn _ _), add_zero 0⟩

end Circles

section AnyBordism

variable {M N : ClosedOrientedManifold 2} (W : BordismB M N)

/-- **Each bordism carries Lagrangian subspaces forwards to Lagrangian subspaces.** -/
theorem isLagrangian_pushLagrangian {L : Submodule ℝ (singularCohomologyB ℝ M.carrier ℝ 1)}
    (hL : M.IsLagrangianB L) : N.IsLagrangianB (W.pushLagrangian L) := by
  obtain ⟨βM, hM, hL⟩ := hL
  obtain ⟨βN, hN⟩ := FarTopology.ConformalBlocks.exists_isCupPairing_real_one N
  exact ⟨βN, hN, W.isLagrangianB_pushLagrangian hM hN hL⟩

/-- **Each bordism carries Lagrangian subspaces back to Lagrangian subspaces.** -/
theorem isLagrangian_pullLagrangian {L : Submodule ℝ (singularCohomologyB ℝ N.carrier ℝ 1)}
    (hL : N.IsLagrangianB L) : M.IsLagrangianB (W.pullLagrangian L) :=
  isLagrangian_pushLagrangian W.reverse hL

variable {DM : singularCohomologyB ℝ M.carrier ℝ 1 ≃ₗ[ℝ] Checks.HomologyOne M.carrier}
  {DN : singularCohomologyB ℝ N.carrier ℝ 1 ≃ₗ[ℝ] Checks.HomologyOne N.carrier}

/-- In the first homology, by Poincaré duality, a bordism with the inclusions `f₋` and `f₊` of its
ends carries `L` forwards to `(f₊)⁻¹ (f₋ (L))` and `L'` back to `(f₋)⁻¹ (f₊ (L'))`. -/
theorem map_pushLagrangian_and_map_pullLagrangian (hM : Checks.IsDuality M DM)
    (hN : Checks.IsDuality N DN) (L : Submodule ℝ (singularCohomologyB ℝ M.carrier ℝ 1))
    (L' : Submodule ℝ (singularCohomologyB ℝ N.carrier ℝ 1)) :
    (W.pushLagrangian L).map DN.toLinearMap = ((L.map DM.toLinearMap).map
        (Checks.HomologyOne.map W.inEnd)).comap (Checks.HomologyOne.map W.outEnd) ∧
      (W.pullLagrangian L').map DM.toLinearMap = ((L'.map DN.toLinearMap).map
        (Checks.HomologyOne.map W.outEnd)).comap (Checks.HomologyOne.map W.inEnd) :=
  ⟨Checks.map_pushLagrangian W hM hN L, Checks.map_pullLagrangian W hM hN L'⟩

/-- **A filling** `W` of the closed surface `N` makes it an extended surface: the classes which
bound in `W` are the Poincaré duals of a Lagrangian subspace. -/
theorem exists_isLagrangian_map_eq_ker [IsEmpty M.carrier] (hN : Checks.IsDuality N DN) :
    ∃ L, N.IsLagrangianB L ∧
      L.map DN.toLinearMap = LinearMap.ker (Checks.HomologyOne.map W.outEnd) :=
  ⟨_, isLagrangian_pushLagrangian W (M.isLagrangian_of_isEmpty ⊥),
    Checks.map_pushLagrangian_bot W hN⟩

open FurtherNotions.SurgeryHQFT in
/-- The solid torus carries the zero subspace of the empty surface to the classes of the torus which
vanish on the meridian, a line. -/
theorem solidTorus_pushLagrangian :
    solidTorusBordism.pushLagrangian ⊥ =
      Submodule.span ℝ {Manifold.FlatTorus.windingClassTwo ℝ} := by
  have := subsingleton_singularCohomology_one_of_isEmpty (ClosedOrientedManifold.empty 2)
  rw [← range_map_solidTorusEnd, Subsingleton.elim (⊥ : Submodule ℝ (singularCohomologyB ℝ
    (ClosedOrientedManifold.empty 2).carrier ℝ 1)) ⊤, pushLagrangian, Submodule.comap_top,
    Submodule.map_top]
  rfl

open FurtherNotions.SurgeryHQFT in
/-- The reversed solid torus carries it back to the same line. -/
theorem reverse_solidTorus_pullLagrangian :
    solidTorusBordism.reverse.pullLagrangian ⊥ =
      Submodule.span ℝ {Manifold.FlatTorus.windingClassTwo ℝ} :=
  solidTorus_pushLagrangian

end AnyBordism

end BordismB

namespace AdditionalLemmas

section GluedCylinder

open BordismB Manifold.FlatTorus

/-- **The glued cylinder.**  On the torus let `L₁`, `L₂`, `L₃` be the lines of the first winding
class, of the second, and of their sum.  The cup product pairing of the torus is the period form,
for which `μ(L₁, L₂, L₃) = -1`, and the cylinder from `L₁` to `L₃` is a gluing of the cylinders from
`L₁` to `L₂` and from `L₂` to `L₃` exactly with the weight `-μ(L₁, L₂, L₃) = 1`. -/
theorem isGluing_cylinder_torus_iff :
    flatTorus.IsCupPairing (p := 1) (q := 1) ℝ (periodForm ℝ) ∧
      (periodForm ℝ).maslovIndexB (Submodule.span ℝ {windingClassOne ℝ})
        (Submodule.span ℝ {windingClassTwo ℝ})
        (Submodule.span ℝ {windingClassOne ℝ + windingClassTwo ℝ}) = -1 ∧
      ∀ n : ℤ, (∃ j₁ j₂, (ExtendedBordismB.cylinder flatTorus
            (isLagrangian_flatTorus_span_singleton (windingClassOne_ne_zero ℝ))
            (isLagrangian_flatTorus_span_singleton (windingClassTwo_ne_zero ℝ))).IsGluing
          (ExtendedBordismB.cylinder flatTorus
            (isLagrangian_flatTorus_span_singleton (windingClassTwo_ne_zero ℝ))
            (isLagrangian_flatTorus_span_singleton windingClassOne_add_windingClassTwo_ne_zero))
          ⟨BordismB.cylinder flatTorus, n⟩ j₁ j₂) ↔ n = 1 := by
  refine ⟨isIntersectionForm_flatTorus_periodForm ℝ,
    LinearMap.BilinForm.maslovIndex_span_singleton _ (periodForm_self ℝ)
      (periodForm_windingClassOne_windingClassTwo ℝ), fun n => ⟨?_, ?_⟩⟩
  · rintro ⟨j₁, j₂, h⟩
    exact h.weight_eq_one_of_cylinder_flatTorus.1
  · rintro rfl
    obtain ⟨X, i₁, i₂, hX⟩ := exists_isGluing_cylinder_flatTorus
    obtain ⟨j₁, j₂, h⟩ := exists_isGluing_cylinder_self (BordismB.cylinder flatTorus)
    obtain ⟨⟨-, β, hβ, e⟩, w⟩ := hX
    exact ⟨j₁, j₂, h, β, hβ, w.symm.trans e⟩

end GluedCylinder

section WindingLine

open BordismB Manifold.FlatTorus

/-- The line of the first winding class of the torus is neither zero nor the whole first cohomology:
the subspace of an extended surface is a proper choice. -/
theorem lagrangian_extendedTorus_ne :
    (extendedTorus (windingClassOne ℝ) (windingClassOne_ne_zero ℝ)).lagrangian ≠ ⊥ ∧
      (extendedTorus (windingClassOne ℝ) (windingClassOne_ne_zero ℝ)).lagrangian ≠ ⊤ := by
  refine ⟨Submodule.span_singleton_eq_bot.not.2 (windingClassOne_ne_zero ℝ), fun h => ?_⟩
  have hmem : windingClassTwo ℝ ∈ Submodule.span ℝ {windingClassOne ℝ} :=
    (show Submodule.span ℝ {windingClassOne ℝ} = ⊤ from h) ▸ Submodule.mem_top
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hmem
  have h₁ := congrArg (periodTwo ℝ) ha
  rw [map_smul, periodTwo_windingClassOne, periodTwo_windingClassTwo, smul_zero] at h₁
  exact zero_ne_one h₁

end WindingLine

end AdditionalLemmas
