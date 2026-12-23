import Canon.AlgebraicTopology.TQFT.Segal.Basic
import Canon.Geometry.Manifold.Bordism.Cobordism.Sanity
import Canon.Geometry.Manifold.Bordism.CobordismCategory.Construction.Units
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Tests for *-manifolds and Segal's state spaces

The types of additional structure used here are: no structure (`bare`), a label that
isomorphisms keep (`labelled`), a base point that they carry along (`pointed`), and orientations. The
oriented unit circle is built from the velocity of `t ↦ exp (t i)`; its rotations, among them the
half turn, preserve the orientation, and the reflection `z ↦ z⁻¹` reverses it.

Three theories of state spaces are used: the trivial one, one in which the dimension depends on
the label, and the theory of point states, whose state space is the space of square-summable
functions on the set of points. In the last one the action on states depends on the isomorphism:
the half turn of the circle does not act as the identity.

For *-cobordisms: the boundary is the disjoint union of the incoming and the outgoing manifold,
a *-cobordism is closed exactly when both ends are empty, and it is compact. For the orientation
structure the *-cobordisms are the cobordisms of closed oriented manifolds, with the same
diffeomorphisms; the oriented interval over a point is the example, two straight and two crossing
strands are not diffeomorphic, the incoming end carries the opposite of the induced
orientation, and the empty manifold is a *-cobordism between empty manifolds. The cylinder
`Y × [0, 1]` over a closed oriented manifold `Y` is a *-cobordism from `Y` to `Y`; over the
oriented circle it is a surface between two circles.

For transition amplitudes: the trivial theory, with state space `ℂ` and the identity for every
*-cobordism; a theory whose amplitude is zero for the interval from two points to none; and in
every theory the cylinder over two points acts by the identity, two crossing intervals act as the
exchange of the points, and the interval run backwards has the amplitude of the interval, to
which it is diffeomorphic. The theory which follows the components gives two crossing intervals
an amplitude other than the identity, so they are no cylinder. When the interior may carry
marks, a marked product is no cylinder, and a theory in which each mark doubles the states does
not act on it as the identity.

For bordism structures: a structure on two intervals makes them a *-cobordism between pairs of
points, and a structure-preserving diffeomorphism of *-cobordisms restricts to an isomorphism of
their incoming ends.

For the Euclidean path integral: with no action it is the total mass of the measure on fields,
at a single field it is the weight `exp (-S)`, adding a constant to the action rescales it, a
larger action gives a smaller value, and the Gaussian action on constant fields, summed over all
values of the field, gives `√(2π)`, while with no action it diverges there.
-/

namespace StarManifoldSanity

universe u w uE uH

open Set Module Manifold
open scoped Manifold ContDiff

variable {E : Type uE} {H : Type uH} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

/-- No additional structure at all: every manifold carries exactly one structure of this type, and
every diffeomorphism carries it to itself. -/
def bare (I : ModelWithCorners ℝ E H) : ExtraStructure.{u} I where
  Str _ _ _ _ := PUnit
  Preserves _ _ _ := True
  preserves_refl _ := trivial
  preserves_trans _ _ := trivial
  exists_preserves _ _ := ⟨PUnit.unit, trivial⟩
  eq_of_preserves_refl _ := rfl

/-- A label in `L` attached to the manifold, which every isomorphism has to keep. -/
def labelled (I : ModelWithCorners ℝ E H) (L : Type) : ExtraStructure.{u} I where
  Str _ _ _ _ := ULift L
  Preserves s s' _ := s.down = s'.down
  preserves_refl _ := rfl
  preserves_trans h h' := h.trans h'
  exists_preserves s _ := ⟨⟨s.down⟩, rfl⟩
  eq_of_preserves_refl h := ULift.ext _ _ h

section Generic

variable {M N P : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]

/-- A diffeomorphism carries `s` to `s'` exactly when its inverse carries `s'` to `s`. -/
theorem preserves_symm_iff (S : ExtraStructure.{u} I) (s : S.Str M) (s' : S.Str N)
    (φ : Diffeomorph I I M N ∞) : S.Preserves s' s φ.symm ↔ S.Preserves s s' φ :=
  ⟨fun h => (Diffeomorph.ext fun _ => rfl : φ.symm.symm = φ) ▸ S.preserves_symm h,
    S.preserves_symm⟩

/-- Two diffeomorphisms out of `M` that carry `s` to `s'` and to `s''` differ by one that carries
`s'` to `s''`. -/
theorem preserves_symm_trans (S : ExtraStructure.{u} I) {s : S.Str M} {s' : S.Str N}
    {s'' : S.Str P} {φ : Diffeomorph I I M N ∞} {ψ : Diffeomorph I I M P ∞}
    (h : S.Preserves s s' φ) (h' : S.Preserves s s'' ψ) : S.Preserves s' s'' (φ.symm.trans ψ) :=
  S.preserves_trans (S.preserves_symm h) h'

/-- A relation that no diffeomorphism of `M` satisfies at `(s, s)` is not the preservation relation
of a type of additional structure. -/
theorem not_forall_not_preserves (S : ExtraStructure.{u} I) (s : S.Str M) :
    ¬ ∀ φ : Diffeomorph I I M M ∞, ¬ S.Preserves s s φ :=
  fun h => h _ (S.preserves_refl s)

end Generic

section Star

variable {S : ExtraStructure.{u} I}

/-- The inverse of an isomorphism of *-manifolds. -/
noncomputable def isoSymm {X Y : StarManifold S} (f : X.Iso Y) : Y.Iso X :=
  ⟨f.toDiffeomorph.symm, S.preserves_symm f.preserves⟩

/-- An isomorphism of *-manifolds is determined by its diffeomorphism. -/
theorem iso_ext {X Y : StarManifold S} {f g : X.Iso Y}
    (h : f.toDiffeomorph = g.toDiffeomorph) : f = g := by
  cases f; cases g; cases h; rfl

/-- The underlying map of a composite of isomorphisms is the composite of the maps, second after
first. -/
theorem iso_trans_apply {X Y Z : StarManifold S} (f : X.Iso Y) (g : Y.Iso Z) (x : X.carrier) :
    (f.trans g).toDiffeomorph x = g.toDiffeomorph (f.toDiffeomorph x) :=
  rfl

/-- The identity isomorphism is the identity map. -/
theorem iso_refl_apply (X : StarManifold S) (x : X.carrier) :
    (StarManifold.Iso.refl X).toDiffeomorph x = x :=
  rfl

/-- An isomorphism followed by its inverse is the identity isomorphism. -/
theorem iso_trans_isoSymm {X Y : StarManifold S} (f : X.Iso Y) :
    f.trans (isoSymm f) = StarManifold.Iso.refl X :=
  iso_ext (Diffeomorph.ext fun x => f.toDiffeomorph.symm_apply_apply x)

/-- The inverse of an isomorphism followed by it is the identity isomorphism. -/
theorem isoSymm_trans {X Y : StarManifold S} (f : X.Iso Y) :
    (isoSymm f).trans f = StarManifold.Iso.refl Y :=
  iso_ext (Diffeomorph.ext fun x => f.toDiffeomorph.apply_symm_apply x)

/-- Equivalence of *-manifolds is an equivalence relation. -/
theorem equivalence_equivalent (S : ExtraStructure.{u} I) :
    Equivalence (StarManifold.Equivalent (S := S)) :=
  ⟨fun X => ⟨.refl X⟩, fun h => h.elim fun f => ⟨isoSymm f⟩,
    fun h h' => h.elim fun f => h'.elim fun g => ⟨f.trans g⟩⟩

/-- Equivalent *-manifolds are diffeomorphic. -/
theorem nonempty_diffeomorph_of_equivalent {X Y : StarManifold S} (h : X.Equivalent Y) :
    Nonempty (Diffeomorph I I X.carrier Y.carrier ∞) :=
  h.elim fun f => ⟨f.toDiffeomorph⟩

/-- Two *-manifolds are equivalent exactly when some diffeomorphism carries the structure of the
first to that of the second. -/
theorem equivalent_iff_exists_preserves (X Y : StarManifold S) :
    X.Equivalent Y ↔ ∃ φ : Diffeomorph I I X.carrier Y.carrier ∞, S.Preserves X.str Y.str φ :=
  ⟨fun h => h.elim fun f => ⟨f.toDiffeomorph, f.preserves⟩, fun ⟨φ, h⟩ => ⟨⟨φ, h⟩⟩⟩

/-- With no additional structure, the isomorphisms of *-manifolds are the diffeomorphisms. -/
noncomputable def bareIsoEquiv (X Y : StarManifold (bare.{u} I)) :
    X.Iso Y ≃ Diffeomorph I I X.carrier Y.carrier ∞ where
  toFun f := f.toDiffeomorph
  invFun φ := ⟨φ, trivial⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- With no additional structure, equivalent means diffeomorphic. -/
theorem bare_equivalent_iff (X Y : StarManifold (bare.{u} I)) :
    X.Equivalent Y ↔ Nonempty (Diffeomorph I I X.carrier Y.carrier ∞) :=
  ⟨nonempty_diffeomorph_of_equivalent, fun h => h.elim fun φ => ⟨⟨φ, trivial⟩⟩⟩

/-- Labelled manifolds are equivalent exactly when they are diffeomorphic and have the same
label. -/
theorem labelled_equivalent_iff {L : Type} (X Y : StarManifold (labelled.{u} I L)) :
    X.Equivalent Y ↔
      Nonempty (Diffeomorph I I X.carrier Y.carrier ∞) ∧ X.str.down = Y.str.down :=
  ⟨fun h => h.elim fun f => ⟨⟨f.toDiffeomorph⟩, f.preserves⟩,
    fun ⟨h, h'⟩ => h.elim fun φ => ⟨⟨φ, h'⟩⟩⟩

/-- The structure is part of the object: one manifold with two different labels gives two
*-manifolds that are not equivalent, and there is no isomorphism between them. -/
theorem labelled_not_equivalent (M : Type u) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] :
    ¬ (⟨M, ⟨true⟩⟩ : StarManifold (labelled.{u} I Bool)).Equivalent ⟨M, ⟨false⟩⟩ :=
  fun h => Bool.noConfusion ((labelled_equivalent_iff _ _).1 h).2

/-- There is no isomorphism between *-manifolds with different labels. -/
theorem labelled_isEmpty_iso {L : Type} (X Y : StarManifold (labelled.{u} I L))
    (h : X.str.down ≠ Y.str.down) : IsEmpty (X.Iso Y) :=
  ⟨fun f => h f.preserves⟩

/-- A diffeomorphism carries each structure to exactly one structure. -/
theorem existsUnique_preserves (S : ExtraStructure.{u} I) {M N : Type u} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] (s : S.Str M) (φ : Diffeomorph I I M N ∞) :
    ∃! s', S.Preserves s s' φ :=
  let ⟨s', h⟩ := S.exists_preserves s φ
  ⟨s', h, fun _ h' => S.eq_of_preserves h' h⟩

/-- A relation that lets the identity change a structure is not the preservation relation of a
type of structure, so labels that every diffeomorphism is free to change are not one. -/
theorem not_preserves_refl_of_ne (S : ExtraStructure.{u} I) {M : Type u} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {s s' : S.Str M} (h : s ≠ s') :
    ¬ S.Preserves s s' (Diffeomorph.refl I M ∞) :=
  fun h' => h (S.eq_of_preserves_refl h')

/-- A *-manifold need not be compact: the real line with no additional structure is one. -/
theorem exists_starManifold_not_compactSpace :
    ∃ X : StarManifold (bare.{0} 𝓘(ℝ, ℝ)), ¬ CompactSpace X.carrier :=
  ⟨⟨ℝ, PUnit.unit⟩, not_compactSpace_iff.2 inferInstance⟩

/-- A *-manifold may have boundary: the unit interval with no additional structure is one. -/
theorem exists_starManifold_boundary_nonempty :
    ∃ X : StarManifold (bare.{0} (𝓡∂ 1)), ((𝓡∂ 1).boundary X.carrier).Nonempty :=
  haveI : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  ⟨⟨Icc (0 : ℝ) 1, PUnit.unit⟩, ⊥, Icc_isBoundaryPoint_bot⟩

/-- A manifold that carries no structure of the given type is not a *-manifold: with labels in the
empty type there are no *-manifolds at all. -/
theorem isEmpty_starManifold_labelled_empty : IsEmpty (StarManifold (labelled.{u} I Empty)) :=
  ⟨fun X => X.str.down.elim⟩

end Star

section Pointed

/-- A base point: the structure is a point of the manifold, and a diffeomorphism preserves it
when it sends the base point of its source to the base point of its target. -/
def pointed (I : ModelWithCorners ℝ E H) : ExtraStructure.{u} I where
  Str M _ _ _ := ULift.{uE} M
  Preserves p q φ := φ p.down = q.down
  preserves_refl _ := rfl
  preserves_trans {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} h h' := by
    rw [← h', ← h]; rfl
  exists_preserves p φ := ⟨⟨φ p.down⟩, rfl⟩
  eq_of_preserves_refl h := ULift.ext _ _ h

/-- The multiplication by a nonzero real number, as a diffeomorphism of the real line. -/
noncomputable def scaling (c : ℝ) (hc : c ≠ 0) : Diffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ∞ :=
  (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 c hc)).toDiffeomorph

/-- An isomorphism goes from its source to its target: every isomorphism from the line with base
point `1` to the line with base point `2` sends `1` to `2`. -/
theorem pointed_line_iso_apply
    (f : StarManifold.Iso (S := pointed.{0} 𝓘(ℝ, ℝ)) ⟨ℝ, ⟨1⟩⟩ ⟨ℝ, ⟨2⟩⟩) :
    f.toDiffeomorph (1 : ℝ) = (2 : ℝ) :=
  f.preserves

/-- The doubling map is an isomorphism from the line with base point `1` to the line with base
point `2`. -/
theorem exists_pointed_line_iso_double :
    ∃ f : StarManifold.Iso (S := pointed.{0} 𝓘(ℝ, ℝ)) ⟨ℝ, ⟨1⟩⟩ ⟨ℝ, ⟨2⟩⟩,
      ∀ x : ℝ, f.toDiffeomorph x = x * 2 :=
  ⟨⟨scaling 2 two_ne_zero, show (1 : ℝ) * 2 = 2 by norm_num⟩, fun _ => rfl⟩

/-- The halving map, the inverse of the doubling map, is not an isomorphism from the line with
base point `1` to the line with base point `2`: it is one in the other direction. -/
theorem not_exists_pointed_line_iso_half :
    ¬ ∃ f : StarManifold.Iso (S := pointed.{0} 𝓘(ℝ, ℝ)) ⟨ℝ, ⟨1⟩⟩ ⟨ℝ, ⟨2⟩⟩,
      ∀ x : ℝ, f.toDiffeomorph x = x / 2 := by
  rintro ⟨f, hf⟩
  have h := pointed_line_iso_apply f
  rw [hf] at h
  norm_num at h

end Pointed

section Closed

variable {S : ExtraStructure.{u} I}

/-- The carrier of a closed *-manifold is compact. -/
theorem isCompact_univ_carrier (X : ClosedStarManifold S) : IsCompact (univ : Set X.carrier) :=
  haveI := X.compactSpace
  isCompact_univ

/-- A closed *-manifold has no boundary point. -/
theorem boundary_carrier (X : ClosedStarManifold S) : I.boundary X.carrier = ∅ :=
  haveI := X.boundaryless
  ModelWithCorners.Boundaryless.boundary_eq_empty

/-- The real line, which is not compact, is not homeomorphic to a closed *-manifold, whatever the
type of structure. -/
theorem isEmpty_homeomorph_real (X : ClosedStarManifold S) : IsEmpty (X.carrier ≃ₜ ℝ) :=
  ⟨fun e => haveI := X.compactSpace
    not_compactSpace_iff.2 inferInstance e.compactSpace⟩

/-- A closed interval, which has two boundary points, is not diffeomorphic to a closed
*-manifold, whatever the type of structure. -/
theorem isEmpty_diffeomorph_Icc {S : ExtraStructure.{0} (𝓡∂ 1)} (X : ClosedStarManifold S)
    {x y : ℝ} [Fact (x < y)] :
    IsEmpty (Diffeomorph (𝓡∂ 1) (𝓡∂ 1) X.carrier (Icc x y) ∞) :=
  ⟨fun φ => by
    have := X.boundaryless
    have h := φ.symm.preimage_boundary (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty, preimage_empty, boundary_Icc] at h
    exact (insert_nonempty _ _).ne_empty h.symm⟩

end Closed

section Segal

variable {S : ExtraStructure.{u} I}

/-- The trivial theory: the state space of every closed *-manifold is `ℂ`, and every isomorphism
acts as the identity. -/
noncomputable def trivialTheory (S : ExtraStructure.{u} I) : SegalStateSpaces.{u, 0} S where
  hilbertSpace _ := Hil.mk ℂ
  transport _ := LinearIsometryEquiv.refl ℂ ℂ
  transport_refl _ := rfl
  transport_trans _ _ := by ext; rfl

/-- The identification of two coordinate spaces of the same dimension. -/
noncomputable def castIsometry {m n : ℕ} (h : m = n) :
    EuclideanSpace ℂ (Fin m) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) :=
  h ▸ LinearIsometryEquiv.refl ℂ _

theorem castIsometry_trans {m n k : ℕ} (h : m = n) (h' : n = k) :
    castIsometry (h.trans h') = (castIsometry h).trans (castIsometry h') := by
  subst h h'
  rfl

/-- A theory on labelled manifolds in which the state space depends on the label: it is
`ℂ ^ d l` on a closed manifold with label `l`. -/
noncomputable def labelTheory (I : ModelWithCorners ℝ E H) {L : Type} (d : L → ℕ) :
    SegalStateSpaces.{u, 0} (labelled.{u} I L) where
  hilbertSpace X := Hil.mk (EuclideanSpace ℂ (Fin (d X.str.down)))
  transport f := castIsometry (congrArg d f.preserves)
  transport_refl _ := rfl
  transport_trans f g := castIsometry_trans (congrArg d f.preserves) (congrArg d g.preserves)

/-- In the trivial theory every state space is one-dimensional. -/
theorem trivialTheory_finrank (X : ClosedStarManifold S) :
    finrank ℂ ((trivialTheory S).hilbertSpace X) = 1 :=
  Module.finrank_self ℂ

/-- In the label theory the state space of a closed manifold with label `l` has dimension
`d l`. -/
theorem labelTheory_finrank {L : Type} (d : L → ℕ) (X : ClosedStarManifold (labelled.{u} I L)) :
    finrank ℂ ((labelTheory I d).hilbertSpace X) = d X.str.down :=
  finrank_euclideanSpace_fin

/-- The state space depends on the structure, not on the manifold alone: one closed manifold
with its two labels receives spaces of dimensions `1` and `2`, which are not isomorphic. -/
theorem labelTheory_not_linearEquiv (X Y : ClosedStarManifold (labelled.{u} I Bool))
    (hX : X.str.down = true) (hY : Y.str.down = false) :
    IsEmpty ((labelTheory I fun b => cond b 1 2).hilbertSpace X ≃ₗ[ℂ]
      (labelTheory I fun b => cond b 1 2).hilbertSpace Y) :=
  ⟨fun e => by
    have h := e.finrank_eq
    rw [labelTheory_finrank, labelTheory_finrank, hX, hY] at h
    exact absurd h (by decide)⟩

/-- The identity isomorphism acts as the identity on states. -/
theorem transport_refl_apply (T : SegalStateSpaces.{u, w} S) (X : ClosedStarManifold S)
    (v : T.hilbertSpace X) : T.transport (StarManifold.Iso.refl X.toStarManifold) v = v := by
  rw [T.transport_refl]; rfl

/-- The inverse isomorphism acts by the inverse operator. -/
theorem transport_isoSymm (T : SegalStateSpaces.{u, w} S) {X Y : ClosedStarManifold S}
    (f : StarManifold.Iso X.toStarManifold Y.toStarManifold) :
    T.transport (isoSymm f) = (T.transport f).symm := by
  have h := T.transport_trans f (isoSymm f)
  rw [iso_trans_isoSymm, T.transport_refl] at h
  ext v
  have h' := congrArg (fun e => e ((T.transport f).symm v)) h
  simpa using h'.symm

/-- Isomorphisms act on the state spaces by isometries. -/
theorem norm_transport (T : SegalStateSpaces.{u, w} S) {X Y : ClosedStarManifold S}
    (f : StarManifold.Iso X.toStarManifold Y.toStarManifold) (v : T.hilbertSpace X) :
    ‖T.transport f v‖ = ‖v‖ :=
  (T.transport f).norm_map v

/-- Isomorphisms act on the state spaces by operators that keep the inner product. -/
theorem inner_transport (T : SegalStateSpaces.{u, w} S) {X Y : ClosedStarManifold S}
    (f : StarManifold.Iso X.toStarManifold Y.toStarManifold) (v v' : T.hilbertSpace X) :
    inner ℂ (T.transport f v) (T.transport f v') = inner ℂ v v' :=
  (T.transport f).inner_map_map v v'

/-- Isomorphisms act on the state spaces by unitary operators: the adjoint of the action is its
inverse. -/
theorem adjoint_transport (T : SegalStateSpaces.{u, w} S) {X Y : ClosedStarManifold S}
    (f : StarManifold.Iso X.toStarManifold Y.toStarManifold) :
    ContinuousLinearMap.adjoint (T.transport f : T.hilbertSpace X →L[ℂ] T.hilbertSpace Y) =
      ((T.transport f).symm : T.hilbertSpace Y →L[ℂ] T.hilbertSpace X) :=
  (T.transport f).adjoint_eq_symm

/-- The state space is determined by the closed *-manifold up to equivalence: equivalent closed
*-manifolds have state spaces of the same dimension. In particular no theory gives `ℂ` to one and
`ℂ²` to the other. -/
theorem finrank_eq_of_equivalent (T : SegalStateSpaces.{u, w} S) {X Y : ClosedStarManifold S}
    (h : X.toStarManifold.Equivalent Y.toStarManifold) :
    finrank ℂ (T.hilbertSpace X) = finrank ℂ (T.hilbertSpace Y) :=
  h.elim fun f => (T.transport f).toLinearEquiv.finrank_eq

end Segal

section Orientation

variable {M N : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] {m : ℕ}

/-- When `m` is the dimension, a diffeomorphism preserves two orientations exactly when its
differential carries the first to the second at every point. -/
theorem orientation_preserves_iff_map [FiniteDimensional ℝ E] (hm : finrank ℝ E = m)
    (o : TangentOrientation I M m) (o' : TangentOrientation I N m) (φ : Diffeomorph I I M N ∞) :
    (ExtraStructure.orientation I m hm).Preserves o o' φ ↔ ∀ x,
      Orientation.map (Fin m) (φ.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
        (o.toFun x) = o'.toFun (φ x) := by
  constructor
  · intro h x
    set D := (φ.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv with hD
    let b : Basis (Fin m) ℝ (TangentSpace I x) := Module.finBasisOfFinrankEq ℝ E hm
    have key := h x b (b.map D) fun i => by rw [Basis.map_apply]; rfl
    rcases b.orientation_eq_or_eq_neg (o.toFun x) with hb | hb
    · rw [hb, ← Basis.orientation_map]
      exact key.1 hb.symm
    · have h1 : o'.toFun (φ x) ≠ (b.map D).orientation := fun h2 =>
        Module.Ray.ne_neg_self _ ((key.2 h2.symm).trans hb)
      rw [Basis.orientation_ne_iff_eq_neg, Basis.orientation_map] at h1
      rw [h1, hb, Orientation.map_neg]
  · intro h x b b' hb
    set D := (φ.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv with hD
    have hb' : b' = b.map D := Basis.eq_of_apply_eq fun i => by rw [Basis.map_apply, hb i]; rfl
    rw [hb', Basis.orientation_map, ← h x]
    exact (Orientation.map (Fin m) D).injective.eq_iff.symm

/-- A basis gives the reverse of an orientation exactly when it does not give the orientation. -/
theorem basis_orientation_eq_neg_iff {V : Type*} [AddCommGroup V] [Module ℝ V] {k : ℕ}
    (e : Basis (Fin k) ℝ V) (z : Orientation ℝ V (Fin k)) :
    e.orientation = -z ↔ e.orientation ≠ z := by
  rcases e.orientation_eq_or_eq_neg z with h | h
  · subst h
    exact iff_of_false (Module.Ray.ne_neg_self _) fun h => h rfl
  · rw [h]
    exact iff_of_true (neg_neg e.orientation).symm (Module.Ray.ne_neg_self _)

/-- The identity map does not carry an orientation to its reverse: a manifold and the same
manifold with the reversed orientation are different *-manifolds, and the identity is not an
isomorphism between them. -/
theorem orientation_not_preserves_neg_refl [FiniteDimensional ℝ E] (hm : finrank ℝ E = m)
    (o : TangentOrientation I M m) (x : M)
    (b : Basis (Fin m) ℝ (TangentSpace I x)) :
    ¬ (ExtraStructure.orientation I m hm).Preserves o o.neg (Diffeomorph.refl I M ∞) := by
  intro h
  have key := h x b b fun i => by rw [Diffeomorph.coe_refl, mfderiv_id]; rfl
  change b.orientation = o.toFun x ↔ b.orientation = -o.toFun x at key
  exact iff_not_self (key.trans (basis_orientation_eq_neg_iff b _))

/-- Reversing both orientations does not change whether a diffeomorphism preserves them. -/
theorem orientation_preserves_neg_neg [FiniteDimensional ℝ E] (hm : finrank ℝ E = m)
    (o : TangentOrientation I M m)
    (o' : TangentOrientation I N m) (φ : Diffeomorph I I M N ∞) :
    (ExtraStructure.orientation I m hm).Preserves o.neg o'.neg φ ↔
      (ExtraStructure.orientation I m hm).Preserves o o' φ := by
  change (∀ x (b : Basis (Fin m) ℝ (TangentSpace I x))
      (b' : Basis (Fin m) ℝ (TangentSpace I (φ x))), (∀ i, b' i = mfderiv I I φ x (b i)) →
        (b.orientation = -o.toFun x ↔ b'.orientation = -o'.toFun (φ x))) ↔
    ∀ x (b : Basis (Fin m) ℝ (TangentSpace I x))
      (b' : Basis (Fin m) ℝ (TangentSpace I (φ x))), (∀ i, b' i = mfderiv I I φ x (b i)) →
        (b.orientation = o.toFun x ↔ b'.orientation = o'.toFun (φ x))
  refine forall_congr' fun x => forall_congr' fun b => forall_congr' fun b' =>
    imp_congr_right fun _ => ?_
  rw [basis_orientation_eq_neg_iff, basis_orientation_eq_neg_iff]
  exact not_iff_not

/-- For surfaces, a diffeomorphism preserves two orientations exactly when its differential
carries the first to the second at every point. -/
theorem orientation_surface_preserves_iff {M N : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N] [IsManifold (𝓡 2) ∞ N]
    (o : TangentOrientation (𝓡 2) M 2) (o' : TangentOrientation (𝓡 2) N 2)
    (φ : Diffeomorph (𝓡 2) (𝓡 2) M N ∞) :
    (ExtraStructure.orientation (𝓡 2) 2 finrank_euclideanSpace_fin).Preserves o o' φ ↔ ∀ x,
      Orientation.map (Fin 2) (φ.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
        (o.toFun x) = o'.toFun (φ x) :=
  orientation_preserves_iff_map finrank_euclideanSpace_fin o o' φ

/-- The positive orientation of a point. -/
noncomputable def pointOrientation : TangentOrientation (𝓡 0) (EuclideanSpace ℝ (Fin 0)) 0 :=
  ⟨fun _ => positiveOrientation, fun _ => ⟨univ, Filter.univ_mem, fun i => i.elim0,
    fun i => i.elim0, true, fun x _ =>
      haveI : Subsingleton (TangentSpace (𝓡 0) x) :=
        ⟨fun a b => (Module.finrank_zero_iff.mp finrank_euclideanSpace_fin :
          Subsingleton (EuclideanSpace ℝ (Fin 0))).elim a b⟩
      ⟨Basis.empty _, fun i => i.elim0, iff_of_true (Basis.orientation_isEmpty _) rfl⟩⟩⟩

/-- A point carries an orientation of rank `0`. -/
theorem nonempty_orientation_point :
    Nonempty ((ExtraStructure.orientation.{0} (𝓡 0) 0
      finrank_euclideanSpace_fin).Str (EuclideanSpace ℝ (Fin 0))) :=
  ⟨pointOrientation⟩

/-- A point has two different orientations: an orientation is a choice, not only orientability. -/
theorem orientation_point_two :
    ∃ o o' : (ExtraStructure.orientation.{0} (𝓡 0) 0
      finrank_euclideanSpace_fin).Str (EuclideanSpace ℝ (Fin 0)), o ≠ o' :=
  ⟨pointOrientation, pointOrientation.neg,
    fun h => TangentOrientation.neg_toFun_ne pointOrientation 0
      (congrArg (fun p : TangentOrientation (𝓡 0) (EuclideanSpace ℝ (Fin 0)) 0 => p.toFun 0)
        h.symm)⟩

end Orientation

section Circle

attribute [local instance] finrank_real_complex_fact'

/-- A point has no more than two orientations. -/
theorem orientation_point_not_three :
    ¬ ∃ f : Fin 3 → (ExtraStructure.orientation.{0} (𝓡 0) 0 finrank_euclideanSpace_fin).Str
      (EuclideanSpace ℝ (Fin 0)), Function.Injective f := by
  rintro ⟨f, hf⟩
  change Fin 3 → TangentOrientation (𝓡 0) (EuclideanSpace ℝ (Fin 0)) 0 at f
  have hext : ∀ o o' : TangentOrientation (𝓡 0) (EuclideanSpace ℝ (Fin 0)) 0,
      o.toFun = o'.toFun → o = o' := by
    rintro ⟨a, _⟩ ⟨b, _⟩ rfl
    rfl
  have key : ∀ i, (f i).toFun 0 = positiveOrientation ∨ (f i).toFun 0 = -positiveOrientation :=
    fun i => Orientation.eq_or_eq_neg_of_isEmpty _
  have heq : ∀ i j, (f i).toFun 0 = (f j).toFun 0 → i = j := fun i j h => hf <| hext _ _ <|
    funext fun x => by
      obtain rfl : x = 0 := Subsingleton.elim _ _
      exact h
  rcases key 0 with h0 | h0 <;> rcases key 1 with h1 | h1 <;> rcases key 2 with h2 | h2
  all_goals first
    | exact absurd (heq 0 1 (h0.trans h1.symm)) (by decide)
    | exact absurd (heq 0 2 (h0.trans h2.symm)) (by decide)
    | exact absurd (heq 1 2 (h1.trans h2.symm)) (by decide)

/-- Orientations vary continuously: the line, being connected, carries at most two of them, although
the pointwise choices of a direction are infinitely many. -/
theorem orientation_line_not_three :
    ¬ ∃ f : Fin 3 → (ExtraStructure.orientation.{0} (𝓡 1) 1 finrank_euclideanSpace_fin).Str
      (EuclideanSpace ℝ (Fin 1)), Function.Injective f := by
  rintro ⟨f, hf⟩
  change Fin 3 → TangentOrientation (𝓡 1) (EuclideanSpace ℝ (Fin 1)) 1 at f
  rcases TangentOrientation.eq_or_eq_neg (f 0) (f 1) with h1 | h1
  · exact absurd (hf h1) (by decide)
  rcases TangentOrientation.eq_or_eq_neg (f 0) (f 2) with h2 | h2
  · exact absurd (hf h2) (by decide)
  exact absurd (hf (h1.trans h2.symm)) (by decide)

/-- The identity carries the positive orientation of a point to the positive one and to no other. -/
theorem orientation_point_carried_unique
    (o : (ExtraStructure.orientation.{0} (𝓡 0) 0 finrank_euclideanSpace_fin).Str
      (EuclideanSpace ℝ (Fin 0))) :
    (ExtraStructure.orientation.{0} (𝓡 0) 0 finrank_euclideanSpace_fin).Preserves pointOrientation o
      (Diffeomorph.refl (𝓡 0) (EuclideanSpace ℝ (Fin 0)) ∞) ↔ pointOrientation = o :=
  ⟨fun h => ExtraStructure.eq_of_preserves_refl _ h, fun h => by
    subst h; exact ExtraStructure.preserves_refl _ _⟩

/-- The velocity at `t = 0` of the counterclockwise parametrisation `t ↦ exp (t i)` of the unit
circle, a tangent vector at `1`. -/
noncomputable def circleVelocity : GroupLieAlgebra (𝓡 1) Circle :=
  mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp 0 1

theorem circleVelocity_ne_zero : circleVelocity ≠ 0 := by
  intro h
  let c : Circle → ℂ := fun z => (z : ℂ)
  have hc : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) c (Circle.exp 0) :=
    (contMDiff_coe_sphere (m := 1) _).mdifferentiableAt one_ne_zero
  have he : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp 0 :=
    (contMDiff_circleExp (m := 1) 0).mdifferentiableAt one_ne_zero
  have key := mfderiv_comp (x := (0 : ℝ)) hc he
  have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (c ∘ Circle.exp) 0 1 = 0 := by
    rw [key, ContinuousLinearMap.comp_apply]
    exact (congrArg _ h).trans (map_zero _)
  have h2 : c ∘ Circle.exp = fun t : ℝ => Complex.exp (t * Complex.I) := by
    ext t; simp [c, Circle.coe_exp]
  have h3 : HasDerivAt (fun t : ℝ => Complex.exp (t * Complex.I)) Complex.I 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp
    simpa using this
  have h4 : fderiv ℝ (fun t : ℝ => Complex.exp (t * Complex.I)) 0 (1 : ℝ) = (0 : ℂ) := by
    rw [← mfderiv_eq_fderiv, ← h2]
    exact h1
  rw [fderiv_apply_one_eq_deriv, h3.deriv] at h4
  exact Complex.I_ne_zero h4

/-- The counterclockwise unit vector field on the circle: the left-invariant field with value
`circleVelocity` at `1`. -/
noncomputable def circleField (g : Circle) : TangentSpace (𝓡 1) g :=
  mulInvariantVectorField (I := 𝓡 1) circleVelocity g

/-- The field at `g` is the velocity at `t = 0` of the curve `t ↦ g * exp (t i)`, which runs
through `g` counterclockwise. -/
theorem circleField_eq_velocity (g : Circle) :
    circleField g = mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun t : ℝ => g * Circle.exp t) 0 1 := by
  have hg : MDifferentiableAt (𝓡 1) (𝓡 1) (fun x : Circle => g * x) (Circle.exp 0) :=
    (contMDiff_mul_left (I := 𝓡 1) (n := 3) (a := g)).contMDiffAt.mdifferentiableAt (by norm_num)
  have he : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp 0 :=
    (contMDiff_circleExp (m := 1) 0).mdifferentiableAt one_ne_zero
  have key := mfderiv_comp (x := (0 : ℝ)) hg he
  have h1 : (fun x : Circle => g * x) ∘ Circle.exp = fun t : ℝ => g * Circle.exp t := rfl
  rw [h1] at key
  rw [key, ContinuousLinearMap.comp_apply]
  have h0 : (mfderiv (𝓡 1) (𝓡 1) (fun x : Circle => g * x) (Circle.exp 0) :
      EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) =
      mfderiv (𝓡 1) (𝓡 1) (fun x : Circle => g * x) 1 := by rw [Circle.exp_zero]
  exact (congrFun (congrArg DFunLike.coe h0) _).symm

theorem mfderiv_mul_left_circleField (h g : Circle) :
    mfderiv (𝓡 1) (𝓡 1) (fun x : Circle => h * x) g (circleField g) = circleField (h * g) := by
  have M : (3 : ℕ∞ω) ≠ 0 := by norm_num
  have key := mfderiv_comp_of_eq (I' := 𝓡 1) (x := (1 : Circle)) (y := g)
    ((contMDiff_mul_left (I := 𝓡 1) (n := 3) (a := h)).contMDiffAt.mdifferentiableAt M)
    ((contMDiff_mul_left (I := 𝓡 1) (n := 3) (a := g)).contMDiffAt.mdifferentiableAt M)
    (mul_one g)
  have D : (fun x : Circle => h * x) ∘ (fun x => g * x) = fun x => h * g * x := by
    ext x; simp [mul_assoc]
  rw [D] at key
  show mfderiv (𝓡 1) (𝓡 1) (fun x : Circle => h * x) g
      (mfderiv (𝓡 1) (𝓡 1) (fun x : Circle => g * x) 1 circleVelocity) =
    mfderiv (𝓡 1) (𝓡 1) (fun x : Circle => h * g * x) 1 circleVelocity
  have hy : (mfderiv (𝓡 1) (𝓡 1) (fun x : Circle => h * x) (g * 1) :
      EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) =
      mfderiv (𝓡 1) (𝓡 1) (fun x : Circle => h * x) g := by rw [mul_one]
  rw [key]
  exact (congrFun (congrArg DFunLike.coe hy) _).symm

theorem circleField_one : circleField 1 = circleVelocity := by
  show mfderiv (𝓡 1) (𝓡 1) (fun x : Circle => 1 * x) 1 circleVelocity = circleVelocity
  rw [show (fun x : Circle => 1 * x) = id from funext one_mul, mfderiv_id]; rfl

theorem circleField_ne_zero (g : Circle) : circleField g ≠ 0 := by
  intro h
  have := mfderiv_mul_left_circleField g⁻¹ g
  rw [h, map_zero] at this
  have h1 : circleField (g⁻¹ * g) = circleVelocity := by rw [inv_mul_cancel]; exact circleField_one
  exact circleVelocity_ne_zero (h1 ▸ this).symm

/-- The frame of the tangent line at `g` consisting of the counterclockwise vector. -/
noncomputable def circleBasis (g : Circle) : Basis (Fin 1) ℝ (TangentSpace (𝓡 1) g) :=
  basisOfLinearIndependentOfCardEqFinrank
    ((linearIndependent_unique_iff (v := fun _ : Fin 1 => circleField g)).2
      (circleField_ne_zero g))
    (by rw [Fintype.card_fin]; exact finrank_euclideanSpace_fin.symm)

theorem circleBasis_apply (g : Circle) (i : Fin 1) : circleBasis g i = circleField g := by
  rw [circleBasis, coe_basisOfLinearIndependentOfCardEqFinrank]

/-- The counterclockwise orientation of the unit circle. -/
noncomputable def circleOrientation : TangentOrientation (𝓡 1) Circle 1 where
  toFun g := (circleBasis g).orientation
  exists_frame _ :=
    ⟨univ, Filter.univ_mem, fun _ g => (circleField g : TangentBundle (𝓡 1) Circle),
      fun _ =>
        (contMDiff_mulInvariantVectorField (I := 𝓡 1) circleVelocity).continuous.continuousOn,
      true, fun g _ => ⟨circleBasis g, fun i => ⟨rfl, circleBasis_apply g i⟩, iff_of_true rfl rfl⟩⟩

/-- Rotation of the circle by `h`. -/
noncomputable def rotation (h : Circle) : Diffeomorph (𝓡 1) (𝓡 1) Circle Circle ∞ where
  toEquiv := Equiv.mulLeft h
  contMDiff_toFun := contMDiff_mul_left
  contMDiff_invFun := contMDiff_mul_left

/-- The oriented unit circle, a closed oriented `1`-manifold. -/
noncomputable def orientedCircle : ClosedStarManifold (ExtraStructure.orientation.{0} (𝓡 1) 1
      finrank_euclideanSpace_fin) :=
  { carrier := Circle, str := circleOrientation }

/-- A frame at `g` whose vector is the velocity of the counterclockwise curve `t ↦ g * exp (t i)`
is positive for the orientation of the circle. -/
theorem circleOrientation_velocity (g : Circle) (b : Basis (Fin 1) ℝ (TangentSpace (𝓡 1) g))
    (hb : b 0 = mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun t : ℝ => g * Circle.exp t) 0 1) :
    b.orientation = circleOrientation.toFun g := by
  have : b = circleBasis g := Basis.eq_of_apply_eq fun i => by
    rw [Subsingleton.elim i 0, hb, circleBasis_apply, circleField_eq_velocity]
  rw [this]; rfl

/-- Every rotation of the circle preserves its orientation. -/
theorem rotation_preserves (h : Circle) :
    (ExtraStructure.orientation.{0} (𝓡 1) 1
      finrank_euclideanSpace_fin).Preserves circleOrientation circleOrientation
      (rotation h) := by
  intro g b b' hb
  set D := (rotation h).mfderivToContinuousLinearEquiv (by simp) g
  have hb' : b' = b.map D.toLinearEquiv := Basis.eq_of_apply_eq fun i => by
    rw [Basis.map_apply, hb i]; rfl
  have hc : circleBasis (rotation h g) = (circleBasis g).map D.toLinearEquiv :=
    Basis.eq_of_apply_eq fun i => by
      rw [Basis.map_apply, circleBasis_apply, circleBasis_apply]
      exact (mfderiv_mul_left_circleField h g).symm
  change b.orientation = (circleBasis g).orientation ↔
    b'.orientation = (circleBasis (rotation h g)).orientation
  rw [hb', hc, Basis.orientation_map, Basis.orientation_map]
  exact (Orientation.map (Fin 1) D.toLinearEquiv).injective.eq_iff.symm

/-- The half turn of the oriented circle, rotation by `exp (i π)`: an isomorphism of the oriented
circle with itself. -/
noncomputable def halfTurn :
    StarManifold.Iso orientedCircle.toStarManifold orientedCircle.toStarManifold :=
  ⟨rotation (Circle.exp Real.pi), rotation_preserves _⟩

/-- The half turn sends `z` to `-z`. -/
theorem halfTurn_apply (z : Circle) : (halfTurn.toDiffeomorph z : Circle) = -z := by
  change Circle.exp Real.pi * z = -z
  refine Circle.ext ?_
  rw [Circle.coe_mul, Circle.coe_exp, Complex.exp_pi_mul_I, neg_one_mul, Circle.coe_neg]

/-- Two half turns make the identity. -/
theorem halfTurn_trans_halfTurn :
    halfTurn.trans halfTurn = StarManifold.Iso.refl orientedCircle.toStarManifold :=
  have key (z : Circle) : (halfTurn.toDiffeomorph (halfTurn.toDiffeomorph z) : Circle) = z := by
    rw [halfTurn_apply, halfTurn_apply, neg_neg]
  iso_ext (Diffeomorph.ext key)

/-- The half turn is not the identity. -/
theorem halfTurn_ne_refl : halfTurn ≠ StarManifold.Iso.refl orientedCircle.toStarManifold :=
  fun h => Circle.neg_ne_self 1 ((halfTurn_apply 1).symm.trans (by rw [h]; rfl))

/-- The reflection `z ↦ z⁻¹` of the circle (complex conjugation). -/
noncomputable def reflection : Diffeomorph (𝓡 1) (𝓡 1) Circle Circle ∞ where
  toEquiv := Equiv.inv Circle
  contMDiff_toFun := contMDiff_inv (𝓡 1) ∞
  contMDiff_invFun := contMDiff_inv (𝓡 1) ∞

/-- The reflection reverses the counterclockwise field. -/
theorem mfderiv_reflection_circleField (g : Circle) :
    mfderiv (𝓡 1) (𝓡 1) reflection g (circleField g) = -circleField g⁻¹ := by
  have hι : MDifferentiableAt (𝓡 1) (𝓡 1) (reflection : Circle → Circle) g :=
    reflection.mdifferentiable (by simp) g
  have hγ (a : Circle) (t : ℝ) :
      MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) (fun t : ℝ => a * Circle.exp t) t :=
    ((contMDiff_mul_left (I := 𝓡 1) (n := 1) (a := a)).comp
      (contMDiff_circleExp (m := 1))).contMDiffAt.mdifferentiableAt one_ne_zero
  have h1 := mfderiv_comp_of_eq (x := (0 : ℝ)) (y := g) hι (hγ g 0)
    (by rw [Circle.exp_zero, mul_one])
  have h2 : (reflection : Circle → Circle) ∘ (fun t : ℝ => g * Circle.exp t) =
      (fun t : ℝ => g⁻¹ * Circle.exp t) ∘ fun t : ℝ => -t := by
    funext t
    change (g * Circle.exp t)⁻¹ = g⁻¹ * Circle.exp (-t)
    rw [mul_inv, Circle.exp_neg]
  have hn : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -t) 0 :=
    (differentiable_neg 0).mdifferentiableAt
  have h3 := mfderiv_comp_of_eq (x := (0 : ℝ)) (y := (0 : ℝ)) (hγ g⁻¹ 0) hn neg_zero
  have h4 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -t) 0 : ℝ →L[ℝ] ℝ) (1 : ℝ) = (-1 : ℝ) := by
    have h5 : (fderiv ℝ (fun t : ℝ => -t) 0) (1 : ℝ) = -1 := by
      rw [(hasDerivAt_neg' (0 : ℝ)).hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply,
        one_smul]
    exact (congrFun (congrArg DFunLike.coe
      (mfderiv_eq_fderiv (f := fun t : ℝ => -t) (x := (0 : ℝ)))) (1 : ℝ)).trans h5
  have hy : (mfderiv (𝓡 1) (𝓡 1) (reflection : Circle → Circle) (g * Circle.exp 0) :
      EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) =
      mfderiv (𝓡 1) (𝓡 1) (reflection : Circle → Circle) g := by rw [Circle.exp_zero, mul_one]
  have hy' : (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun t : ℝ => g⁻¹ * Circle.exp t) (-0) :
      ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)) =
      mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun t : ℝ => g⁻¹ * Circle.exp t) 0 := by rw [neg_zero]
  rw [circleField_eq_velocity, circleField_eq_velocity]
  have e1 : (mfderiv (𝓡 1) (𝓡 1) (reflection : Circle → Circle) g :
      EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))
        ((mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun t : ℝ => g * Circle.exp t) 0 :
          ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)) (1 : ℝ)) =
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1)
        ((reflection : Circle → Circle) ∘ fun t : ℝ => g * Circle.exp t) 0 :
          ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)) (1 : ℝ) := by
    rw [← hy]
    exact (congrFun (congrArg DFunLike.coe h1) (1 : ℝ)).symm
  have e2 : (mfderiv 𝓘(ℝ, ℝ) (𝓡 1)
        ((fun t : ℝ => g⁻¹ * Circle.exp t) ∘ fun t : ℝ => -t) 0 :
          ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)) (1 : ℝ) =
      -(mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun t : ℝ => g⁻¹ * Circle.exp t) 0 :
          ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)) (1 : ℝ) := by
    refine (congrFun (congrArg DFunLike.coe h3) (1 : ℝ)).trans ?_
    change (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun t : ℝ => g⁻¹ * Circle.exp t) (-0) :
      ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1))
        ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -t) 0 : ℝ →L[ℝ] ℝ) (1 : ℝ)) = _
    rw [h4, hy']
    exact ContinuousLinearMap.map_neg _ (1 : ℝ)
  refine e1.trans ?_
  rw [h2]
  exact e2

/-- A frame of a line whose vector is the negative of that of another frame gives the reverse
orientation. -/
theorem orientation_eq_neg_of_apply_eq_neg {V : Type*} [AddCommGroup V] [Module ℝ V]
    (e e' : Basis (Fin 1) ℝ V) (h : e' 0 = -e 0) : e'.orientation = -e.orientation := by
  have : e' = e.unitsSMul fun _ => -1 := Basis.eq_of_apply_eq fun i => by
    rw [Subsingleton.elim i 0, h, Basis.unitsSMul_apply, Units.neg_smul, one_smul]
  rw [this, Basis.orientation_unitsSMul]
  simp

/-- The reflection carries the counterclockwise orientation of the circle to the clockwise
one. -/
theorem reflection_preserves :
    (ExtraStructure.orientation.{0} (𝓡 1) 1
      finrank_euclideanSpace_fin).Preserves circleOrientation circleOrientation.neg
      reflection := by
  intro g b b' hb
  set D := reflection.mfderivToContinuousLinearEquiv (by simp) g
  have hb' : b' = b.map D.toLinearEquiv := Basis.eq_of_apply_eq fun i => by
    rw [Basis.map_apply, hb i]; rfl
  have hc : ((circleBasis g).map D.toLinearEquiv).orientation =
      -(circleBasis (reflection g)).orientation :=
    orientation_eq_neg_of_apply_eq_neg _ _ (by
      rw [Basis.map_apply, circleBasis_apply, circleBasis_apply]
      exact mfderiv_reflection_circleField g)
  change b.orientation = (circleBasis g).orientation ↔
    b'.orientation = -(circleBasis (reflection g)).orientation
  rw [hb', ← hc, Basis.orientation_map, Basis.orientation_map]
  exact (Orientation.map (Fin 1) D.toLinearEquiv).injective.eq_iff.symm

/-- The reflection does not preserve the counterclockwise orientation. -/
theorem reflection_not_preserves :
    ¬ (ExtraStructure.orientation.{0} (𝓡 1) 1
      finrank_euclideanSpace_fin).Preserves circleOrientation circleOrientation
      reflection := fun h => by
  have h1 := preserves_symm_trans _ h reflection_preserves
  rw [Diffeomorph.symm_trans_self] at h1
  exact orientation_not_preserves_neg_refl finrank_euclideanSpace_fin circleOrientation 1 (circleBasis 1) h1

/-- The circle with the clockwise orientation. -/
noncomputable def clockwiseCircle : ClosedStarManifold (ExtraStructure.orientation.{0} (𝓡 1) 1
      finrank_euclideanSpace_fin) :=
  { carrier := Circle, str := circleOrientation.neg }

/-- The reflection, as an isomorphism from the counterclockwise circle to the clockwise one. -/
noncomputable def reflectionIso :
    StarManifold.Iso orientedCircle.toStarManifold clockwiseCircle.toStarManifold :=
  ⟨reflection, reflection_preserves⟩

/-- The reflection sends `z` to `z⁻¹`, its complex conjugate. -/
theorem reflectionIso_apply (z : Circle) : (reflectionIso.toDiffeomorph z : Circle) = z⁻¹ :=
  rfl

/-- The counterclockwise and the clockwise circle are equivalent *-manifolds, by the reflection
(though not by the identity). -/
theorem orientedCircle_equivalent_clockwiseCircle :
    orientedCircle.toStarManifold.Equivalent clockwiseCircle.toStarManifold :=
  ⟨reflectionIso⟩

/-- The clockwise circle is another *-manifold than the counterclockwise one: the identity map is
not an isomorphism between them. -/
theorem not_exists_iso_clockwiseCircle_id :
    ¬ ∃ f : StarManifold.Iso orientedCircle.toStarManifold clockwiseCircle.toStarManifold,
      ∀ z : Circle, f.toDiffeomorph z = z := by
  rintro ⟨f, hf⟩
  have h : f.toDiffeomorph = Diffeomorph.refl (𝓡 1) Circle ∞ := Diffeomorph.ext hf
  have h1 := f.preserves
  rw [h] at h1
  exact orientation_not_preserves_neg_refl finrank_euclideanSpace_fin circleOrientation 1 (circleBasis 1) h1

/-- Every theory of oriented curves gives the clockwise circle a state space of the same dimension
as that of the counterclockwise circle, because the two are equivalent. -/
theorem finrank_hilbertSpace_clockwiseCircle
    (T : SegalStateSpaces.{0, w} (ExtraStructure.orientation.{0} (𝓡 1) 1
      finrank_euclideanSpace_fin)) :
    finrank ℂ (T.hilbertSpace clockwiseCircle) = finrank ℂ (T.hilbertSpace orientedCircle) :=
  (finrank_eq_of_equivalent T orientedCircle_equivalent_clockwiseCircle).symm

/-- The trivial theory of oriented curves gives the one-dimensional space `ℂ` to the oriented
circle, and the half turn acts on it as the identity. -/
theorem trivialTheory_orientedCircle (v : ℂ) :
    (trivialTheory (ExtraStructure.orientation.{0} (𝓡 1) 1
      finrank_euclideanSpace_fin)).transport halfTurn v = v :=
  rfl

end Circle

section PointStates

open scoped ENNReal

/-- A square-summable function stays square-summable when it is carried along a bijection of the
index sets. -/
theorem memℓp_comp_equiv {α β : Type u} (e : α ≃ β) {v : α → ℂ} (hv : Memℓp v 2) :
    Memℓp (fun b => v (e.symm b)) 2 := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff hp] at hv ⊢
  exact (e.symm.summable_iff (f := fun a => ‖v a‖ ^ (2 : ℝ≥0∞).toReal)).mpr hv

/-- Carrying the square-summable functions along a bijection of the index sets, a unitary
operator. -/
noncomputable def lpReindex {α β : Type u} (e : α ≃ β) :
    lp (fun _ : α => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : β => ℂ) 2 where
  toFun v := ⟨fun b => v (e.symm b), memℓp_comp_equiv e (lp.memℓp v)⟩
  invFun v := ⟨fun a => v (e a), memℓp_comp_equiv e.symm (lp.memℓp v)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := lp.ext (funext fun a => congrArg v (e.symm_apply_apply a))
  right_inv v := lp.ext (funext fun b => congrArg v (e.apply_symm_apply b))
  norm_map' v := by
    have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
    congr 1
    exact e.symm.tsum_eq fun a => ‖v a‖ ^ (2 : ℝ≥0∞).toReal

/-- The reindexed function at `b` is the function at the point that goes to `b`. -/
theorem lpReindex_apply {α β : Type u} (e : α ≃ β) (v : lp (fun _ : α => ℂ) 2) (b : β) :
    lpReindex e v b = v (e.symm b) :=
  rfl

open scoped Classical in
/-- Reindexing carries the function concentrated at `a` to the function concentrated at the image
of `a`. -/
theorem lpReindex_single {α β : Type u} (e : α ≃ β) (a : α) (c : ℂ) :
    lpReindex e (lp.single (E := fun _ : α => ℂ) 2 a c) =
      lp.single (E := fun _ : β => ℂ) 2 (e a) c := by
  refine lp.ext (funext fun b => ?_)
  rw [lpReindex_apply, lp.single_apply, lp.single_apply]
  by_cases h : b = e a
  · subst h
    simp
  · have h' : e.symm b ≠ a := fun h'' => h (by rw [← h'']; simp)
    simp [h, h']

open scoped Classical in
/-- Reindexing along a bijection that exchanges `a` and `b` reverses the difference of the
functions concentrated at `a` and at `b`. -/
theorem lpReindex_single_sub_single {α : Type u} (e : α ≃ α) {a b : α} (hab : e a = b)
    (hba : e b = a) (c : ℂ) :
    lpReindex e (lp.single (E := fun _ : α => ℂ) 2 a c - lp.single (E := fun _ : α => ℂ) 2 b c) =
      -(lp.single (E := fun _ : α => ℂ) 2 a c - lp.single (E := fun _ : α => ℂ) 2 b c) := by
  rw [map_sub, lpReindex_single, lpReindex_single, hab, hba, neg_sub]

variable {S : ExtraStructure.{u} I}

/-- The theory of point states: the state space of a closed *-manifold is the space of the
square-summable complex functions on its set of points, and an isomorphism carries the functions
along. -/
noncomputable def pointTheory (S : ExtraStructure.{u} I) : SegalStateSpaces.{u, u} S where
  hilbertSpace X := Hil.mk (lp (fun _ : X.carrier => ℂ) 2)
  transport f := lpReindex f.toDiffeomorph.toEquiv
  transport_refl _ := by ext; rfl
  transport_trans f g := by ext; rfl

/-- In the theory of point states an isomorphism acts by reindexing along its map of points. -/
theorem pointTheory_transport {X Y : ClosedStarManifold S}
    (f : StarManifold.Iso X.toStarManifold Y.toStarManifold) :
    (pointTheory S).transport f = lpReindex f.toDiffeomorph.toEquiv :=
  rfl

open scoped Classical in
/-- The action of isomorphisms on states depends on the isomorphism: in the theory of point
states an automorphism that moves a point does not act as the identity. -/
theorem pointTheory_transport_ne_refl {X : ClosedStarManifold S}
    (f : StarManifold.Iso X.toStarManifold X.toStarManifold) (x : X.carrier)
    (hx : f.toDiffeomorph x ≠ x) :
    (pointTheory S).transport f ≠ LinearIsometryEquiv.refl ℂ _ := fun h => by
  have h1 : lpReindex f.toDiffeomorph.toEquiv (lp.single (E := fun _ : X.carrier => ℂ) 2 x 1) =
      lp.single (E := fun _ : X.carrier => ℂ) 2 x 1 := by
    rw [← pointTheory_transport, h]; rfl
  rw [lpReindex_single] at h1
  have h2 := congrArg (fun v : lp (fun _ : X.carrier => ℂ) 2 => v x) h1
  have h3 := lp.single_apply_ne (E := fun _ : X.carrier => ℂ) 2 (f.toDiffeomorph.toEquiv x)
    (1 : ℂ) (j := x) (Ne.symm hx)
  simp only [lp.single_apply_self] at h2
  exact zero_ne_one (h3.symm.trans h2)

/-- In every theory of oriented curves the half turn of the circle acts by an involution. -/
theorem transport_halfTurn_halfTurn
    (T : SegalStateSpaces.{0, w} (ExtraStructure.orientation.{0} (𝓡 1) 1
      finrank_euclideanSpace_fin))
    (v : T.hilbertSpace orientedCircle) : T.transport halfTurn (T.transport halfTurn v) = v := by
  have h := T.transport_trans halfTurn halfTurn
  rw [halfTurn_trans_halfTurn, T.transport_refl] at h
  exact (congrArg (fun e => e v) h).symm

/-- The half turn of the oriented circle moves the points, so it does not act as the identity on
the point states, although it acts as the identity in the trivial theory. -/
theorem pointTheory_halfTurn_ne_refl :
    (pointTheory (ExtraStructure.orientation.{0} (𝓡 1) 1
      finrank_euclideanSpace_fin)).transport halfTurn ≠
      LinearIsometryEquiv.refl ℂ _ :=
  pointTheory_transport_ne_refl halfTurn (1 : Circle) fun h =>
    Circle.neg_ne_self 1 ((halfTurn_apply 1).symm.trans h)

open scoped Classical in
/-- On the point states of the oriented circle the half turn has the eigenvalue `-1`: it reverses
the difference of the states concentrated at `1` and at `-1`. -/
theorem pointTheory_halfTurn_sub :
    (pointTheory (ExtraStructure.orientation.{0} (𝓡 1) 1
      finrank_euclideanSpace_fin)).transport halfTurn
        (lp.single (E := fun _ : Circle => ℂ) 2 1 1 -
          lp.single (E := fun _ : Circle => ℂ) 2 (-1) 1) =
      -(lp.single (E := fun _ : Circle => ℂ) 2 1 1 -
        lp.single (E := fun _ : Circle => ℂ) 2 (-1) 1) := by
  exact lpReindex_single_sub_single halfTurn.toDiffeomorph.toEquiv (halfTurn_apply 1)
    ((halfTurn_apply (-1)).trans (neg_neg (1 : Circle))) 1

/-- Automorphisms need not act trivially on states: there are a closed oriented curve, an
isomorphism of it with itself and a theory in which this isomorphism does not act as the
identity. -/
theorem exists_transport_ne_refl :
    ∃ (X : ClosedStarManifold (ExtraStructure.orientation.{0} (𝓡 1) 1 finrank_euclideanSpace_fin))
      (f : StarManifold.Iso X.toStarManifold X.toStarManifold)
      (T : SegalStateSpaces.{0, 0} (ExtraStructure.orientation.{0} (𝓡 1) 1
      finrank_euclideanSpace_fin)),
      T.transport f ≠ LinearIsometryEquiv.refl ℂ _ :=
  ⟨orientedCircle, halfTurn, pointTheory _, pointTheory_halfTurn_ne_refl⟩

end PointStates

section Oriented

/-- A closed *-manifold for the orientation structure in dimension `n`, read as a closed oriented
`n`-manifold. -/
noncomputable def toClosedOrientedManifold {n : ℕ}
    (X : ClosedStarManifold (ExtraStructure.orientation.{u} (𝓡 n) n finrank_euclideanSpace_fin)) :
    ClosedOrientedManifold.{u} n :=
  letI := X.compactSpace
  letI := X.t2Space
  { carrier := X.carrier, orientation := X.str }

/-- Closed oriented manifolds are the closed *-manifolds for the orientation structure: the two
passages are inverse to each other. -/
theorem toClosedStarManifold_toClosedOrientedManifold {n : ℕ}
    (X : ClosedStarManifold (ExtraStructure.orientation.{u} (𝓡 n) n finrank_euclideanSpace_fin)) :
    (toClosedOrientedManifold X).toClosedStarManifold = X :=
  rfl

/-- Passing from a closed oriented manifold to a closed *-manifold and back gives it again. -/
theorem toClosedOrientedManifold_toClosedStarManifold {n : ℕ} (Y : ClosedOrientedManifold.{u} n) :
    toClosedOrientedManifold Y.toClosedStarManifold = Y :=
  rfl

end Oriented

section Cobordisms

variable {d : ℕ} {B : BordismStructure.{u} d} {Y₀ Y₁ : ClosedStarManifold B.slice}

/-- No point of a *-cobordism is both incoming and outgoing. -/
theorem starCobordism_inclIn_ne_inclOut (M : StarCobordism B Y₀ Y₁) (y₀ : Y₀.carrier)
    (y₁ : Y₁.carrier) : M.inclIn y₀ ≠ M.inclOut y₁ := fun h =>
  Set.disjoint_left.1 M.disjoint_range ⟨y₀, rfl⟩ ⟨y₁, h.symm⟩

/-- The boundary of a *-cobordism is the disjoint union of the incoming and the outgoing
manifold: every point of the boundary is the image of exactly one point of one of the two. -/
theorem starCobordism_bijOn_boundary (M : StarCobordism B Y₀ Y₁) :
    BijOn (Sum.elim M.inclIn M.inclOut) univ
      ((ModelWithCorners.prod (𝓡 d) (𝓡∂ 1)).boundary M.W) := by
  refine ⟨fun x _ => ?_, fun x _ y _ h => ?_, fun x hx => ?_⟩
  · rw [← M.range_union]
    cases x with
    | inl y => exact Or.inl ⟨y, rfl⟩
    | inr y => exact Or.inr ⟨y, rfl⟩
  · cases x with
    | inl a =>
      cases y with
      | inl b => exact congrArg Sum.inl (M.isSmoothEmbedding_inclIn.isEmbedding.injective h)
      | inr b => exact absurd h (starCobordism_inclIn_ne_inclOut M a b)
    | inr a =>
      cases y with
      | inl b => exact absurd h.symm (starCobordism_inclIn_ne_inclOut M b a)
      | inr b => exact congrArg Sum.inr (M.isSmoothEmbedding_inclOut.isEmbedding.injective h)
  · rw [← M.range_union] at hx
    rcases hx with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨Sum.inl y, mem_univ _, rfl⟩
    · exact ⟨Sum.inr y, mem_univ _, rfl⟩

/-- A *-cobordism is a closed manifold exactly when both of its ends are empty. -/
theorem starCobordism_boundary_eq_empty_iff (M : StarCobordism B Y₀ Y₁) :
    (ModelWithCorners.prod (𝓡 d) (𝓡∂ 1)).boundary M.W = ∅ ↔
      IsEmpty Y₀.carrier ∧ IsEmpty Y₁.carrier := by
  rw [← M.range_union, union_empty_iff, range_eq_empty_iff, range_eq_empty_iff]

/-- Something that fails it: a *-cobordism is compact, so the half-space `ℝᵈ × [0, ∞)` is the
manifold of no *-cobordism, whatever the structure and the ends. -/
theorem starCobordism_isEmpty_homeomorph_modelHalfSpace (M : StarCobordism B Y₀ Y₁) :
    IsEmpty (M.W ≃ₜ ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) :=
  ⟨fun e => EuclideanHalfSpace.not_compactSpace_modelProd d e.compactSpace⟩

/-- Every *-cobordism is diffeomorphic to itself. -/
theorem starCobordism_diffeomorphic_refl (M : StarCobordism B Y₀ Y₁) : M.Diffeomorphic M :=
  ⟨Diffeomorph.refl _ _ _, B.bulk.preserves_refl M.str, rfl, rfl⟩

/-- Being diffeomorphic is symmetric. -/
theorem starCobordism_diffeomorphic_symm {M M' : StarCobordism B Y₀ Y₁}
    (h : M.Diffeomorphic M') : M'.Diffeomorphic M := by
  obtain ⟨φ, hφ, hin, hout⟩ := h
  refine ⟨φ.symm, B.bulk.preserves_symm hφ, ?_, ?_⟩
  · rw [← hin]
    exact funext fun y => φ.symm_apply_apply _
  · rw [← hout]
    exact funext fun y => φ.symm_apply_apply _

/-- Being diffeomorphic is transitive. -/
theorem starCobordism_diffeomorphic_trans {M M' M'' : StarCobordism B Y₀ Y₁}
    (h : M.Diffeomorphic M') (h' : M'.Diffeomorphic M'') : M.Diffeomorphic M'' := by
  obtain ⟨φ, hφ, hin, hout⟩ := h
  obtain ⟨ψ, hψ, hin', hout'⟩ := h'
  refine ⟨φ.trans ψ, B.bulk.preserves_trans hφ hψ, ?_, ?_⟩
  · rw [← hin', ← hin]
    rfl
  · rw [← hout', ← hout]
    rfl

end Cobordisms

section OrientedCobordisms

open ClosedOrientedManifold

variable {n : ℕ} {Z₀ Z₁ : ClosedOrientedManifold.{u} n}

/-- A *-cobordism for the orientation structure, read as a cobordism of closed oriented
manifolds. -/
noncomputable def ofStarCobordism
    (M : StarCobordism (BordismStructure.orientation.{u} n) Z₀.toClosedStarManifold
      Z₁.toClosedStarManifold) : Z₀.Cobordism Z₁ where
  W := M.W
  orientation := M.str
  inclIn := M.inclIn
  inclOut := M.inclOut
  isSmoothEmbedding_inclIn := M.isSmoothEmbedding_inclIn
  isSmoothEmbedding_inclOut := M.isSmoothEmbedding_inclOut
  disjoint_range := M.disjoint_range
  range_union := M.range_union
  isBoundaryOrientation_in := M.induces_in
  isBoundaryOrientation_out := M.induces_out

/-- The *-cobordisms for the orientation structure are the cobordisms of closed oriented
manifolds: the two passages are inverse to each other. -/
theorem toStarCobordism_bijective :
    Function.Bijective (Cobordism.toStarCobordism : Z₀.Cobordism Z₁ →
      StarCobordism (BordismStructure.orientation.{u} n) Z₀.toClosedStarManifold
        Z₁.toClosedStarManifold) :=
  ⟨fun W W' h => by
    have := congrArg ofStarCobordism h
    exact this, fun M => ⟨ofStarCobordism M, rfl⟩⟩

/-- Two cobordisms of closed oriented manifolds are diffeomorphic as *-cobordisms exactly when
an orientation-preserving diffeomorphism carries the ends of one to the ends of the other. -/
theorem toStarCobordism_diffeomorphic_iff (W W' : Z₀.Cobordism Z₁) :
    W.toStarCobordism.Diffeomorphic W'.toStarCobordism ↔ W.Diffeomorphic W' :=
  Iff.rfl

/-- Example: the oriented unit interval over the positive point, as a *-cobordism, is entered at
the end `0`. -/
theorem toStarCobordism_interval_inclIn (y : ptPlus) :
    Cobordism.interval.toStarCobordism.inclIn y = (y, ⊥) :=
  rfl

/-- Example: the oriented unit interval over the positive point, as a *-cobordism, is left at
the end `1`. -/
theorem toStarCobordism_interval_inclOut (y : ptPlus) :
    Cobordism.interval.toStarCobordism.inclOut y = (y, ⊤) :=
  rfl

/-- The boundary of the interval consists of its two ends. -/
theorem toStarCobordism_interval_boundary :
    (ModelWithCorners.prod (𝓡 0) (𝓡∂ 1)).boundary Cobordism.interval.toStarCobordism.W =
      {x | x.2 = ⊥ ∨ x.2 = ⊤} :=
  Cobordism.interval_boundary

/-- Example (a closed manifold as a *-cobordism). In every dimension the empty manifold is an
oriented *-cobordism from the empty manifold to the empty manifold: both ends may be empty. -/
theorem exists_starCobordism_isEmpty (n : ℕ) :
    ∃ (Y : ClosedStarManifold (BordismStructure.orientation.{0} n).slice)
      (M : StarCobordism (BordismStructure.orientation.{0} n) Y Y),
      IsEmpty Y.carrier ∧ IsEmpty M.W := by
  let _ : TopologicalSpace Empty := ⊥
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) Empty := ChartedSpace.empty _ _
  let _ : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) Empty :=
    ChartedSpace.empty _ _
  exact ⟨{ carrier := Empty, str := ⟨fun x => x.elim, fun x => x.elim⟩ },
    { W := Empty
      str := ⟨fun x => x.elim, fun x => x.elim⟩
      inclIn := id
      inclOut := id
      isSmoothEmbedding_inclIn := IntervalOverPoint.isSmoothEmbedding_of_isEmpty _
      isSmoothEmbedding_inclOut := IntervalOverPoint.isSmoothEmbedding_of_isEmpty _
      disjoint_range := Set.disjoint_left.2 fun x => x.elim
      range_union := Set.eq_of_subset_of_subset (fun x => x.elim) fun x => x.elim
      induces_in := fun x => x.elim
      induces_out := fun x => x.elim },
    (inferInstance : IsEmpty Empty), (inferInstance : IsEmpty Empty)⟩

/-- The interval run backwards with the opposite orientation is diffeomorphic, as a
*-cobordism, to the interval. -/
theorem toStarCobordism_interval_dual_diffeomorphic :
    Cobordism.interval.dual.toStarCobordism.Diffeomorphic Cobordism.interval.toStarCobordism :=
  Cobordism.interval_dual_diffeomorphic

/-- Something that fails it: two straight strands and two crossing strands are not
diffeomorphic *-cobordisms, because a diffeomorphism of *-cobordisms keeps the ends. -/
theorem not_diffeomorphic_toStarCobordism_strands :
    ¬ (Cobordism.strands (Homeomorph.refl twoPoints)).toStarCobordism.Diffeomorphic
      (Cobordism.strands swapPoints).toStarCobordism :=
  Cobordism.not_diffeomorphic_strands_swapPoints

/-- The structure of the incoming end is induced with the opposite sign: in dimension one, at an
incoming point of positive sign no tangent vector that points out of an oriented *-cobordism is
positive. -/
theorem starCobordism_str_ne_of_inclIn_of_pos {Z₀ Z₁ : ClosedOrientedManifold.{u} 0}
    (M : StarCobordism (BordismStructure.orientation.{u} 0) Z₀.toClosedStarManifold
      Z₁.toClosedStarManifold) (y : Z₀) (hy : Z₀.orientation.toFun y = positiveOrientation)
    (c : Basis (Fin 1) ℝ (TangentSpace (ModelWithCorners.prod (𝓡 0) (𝓡∂ 1)) (M.inclIn y)))
    (hc : WithLp.ofLp (c 0).2 0 < 0) :
    c.orientation ≠ TangentOrientation.toFun M.str (M.inclIn y) :=
  (ofStarCobordism M).orientation_ne_of_inclIn_of_pos y hy c hc

/-- The structure of the outgoing end is induced with its own sign: in dimension one, at an
outgoing point of positive sign every tangent vector that points out of an oriented
*-cobordism is positive. -/
theorem starCobordism_str_eq_of_inclOut_of_pos {Z₀ Z₁ : ClosedOrientedManifold.{u} 0}
    (M : StarCobordism (BordismStructure.orientation.{u} 0) Z₀.toClosedStarManifold
      Z₁.toClosedStarManifold) (y : Z₁) (hy : Z₁.orientation.toFun y = positiveOrientation)
    (c : Basis (Fin 1) ℝ (TangentSpace (ModelWithCorners.prod (𝓡 0) (𝓡∂ 1)) (M.inclOut y)))
    (hc : WithLp.ofLp (c 0).2 0 < 0) :
    c.orientation = TangentOrientation.toFun M.str (M.inclOut y) :=
  (ofStarCobordism M).orientation_eq_of_inclOut_of_pos y hy c hc

end OrientedCobordisms

section Cylinders

open ClosedOrientedManifold

variable {n : ℕ}

/-- Example (the cylinder). The product `Y × [0, 1]` of a closed oriented manifold `Y` with the
unit interval, with the product orientation, as an oriented *-cobordism from `Y` to `Y`: it is
entered at `Y × {0}` and left at `Y × {1}`. -/
noncomputable def cylinderStar (Y : ClosedOrientedManifold.{u} n) :
    StarCobordism (BordismStructure.orientation.{u} n) Y.toClosedStarManifold
      Y.toClosedStarManifold :=
  (BordismConstruction.cyl_cyl Y (BordismConstruction.cylOr_orient Y)
    (BordismConstruction.cylOr_hi Y) (BordismConstruction.cylOr_ho Y)).toStarCobordism

/-- The cylinder over `Y` is entered at the bottom. -/
theorem cylinderStar_inclIn (Y : ClosedOrientedManifold.{u} n) (y : Y) :
    (cylinderStar Y).inclIn y = (y, ⊥) :=
  rfl

/-- The cylinder over `Y` is left at the top. -/
theorem cylinderStar_inclOut (Y : ClosedOrientedManifold.{u} n) (y : Y) :
    (cylinderStar Y).inclOut y = (y, ⊤) :=
  rfl

/-- The boundary of the cylinder over `Y` consists of its bottom and its top. -/
theorem cylinderStar_boundary (Y : ClosedOrientedManifold.{u} n) :
    (ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)).boundary (cylinderStar Y).W =
      {x : Y × Icc (0 : ℝ) 1 | x.2 = ⊥ ∨ x.2 = ⊤} := by
  rw [← (cylinderStar Y).range_union]
  ext x
  constructor
  · rintro (⟨y, rfl⟩ | ⟨y, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (h | h)
    · exact Or.inl ⟨x.1, Prod.ext rfl h.symm⟩
    · exact Or.inr ⟨x.1, Prod.ext rfl h.symm⟩

/-- Example (the cylinder `S¹ × [0, 1]` from the circle to the circle): an oriented surface
between oriented curves. It is entered along the circle at height `0` and left along the circle
at height `1`, so each of its two ends is a circle. -/
theorem cylinderStar_orientedCircle_inclIn (z : orientedCircle.carrier) :
    (cylinderStar (toClosedOrientedManifold orientedCircle)).inclIn z = (z, ⊥) :=
  rfl

/-- The cylinder over the circle is not closed: its boundary has the two circles as its two
parts, and neither is empty. -/
theorem cylinderStar_orientedCircle_boundary_nonempty :
    ((ModelWithCorners.prod (𝓡 1) (𝓡∂ 1)).boundary
      (cylinderStar (toClosedOrientedManifold orientedCircle)).W).Nonempty := by
  rw [Set.nonempty_iff_ne_empty, Ne, starCobordism_boundary_eq_empty_iff]
  rintro ⟨h, -⟩
  exact h.false (1 : Circle)

end Cylinders

section Amplitudes

open ClosedOrientedManifold

variable {d : ℕ}

/-- Two points. -/
abbrev BarePair : Type := EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)

/-- Two points form a compact space. -/
theorem compactSpace_barePair : CompactSpace BarePair :=
  have := IntervalOverPoint.subsingleton_euclidean_zero
  Finite.compactSpace

/-- Bordisms of manifolds without additional structure in dimension one. -/
noncomputable def bareBordism : BordismStructure.{0} 0 where
  bulk := bare _
  slice := bare _
  Induces _ := fun _ _ _ => True
  exists_induces := fun _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨PUnit.unit, trivial⟩
  preserves_of_induces := fun _ _ _ _ _ _ _ _ _ _ => trivial

/-- Two points as a closed manifold without additional structure. -/
noncomputable def barePair : ClosedStarManifold bareBordism.slice where
  carrier := BarePair
  compactSpace := compactSpace_barePair
  str := PUnit.unit

/-- The exchange of the two points. -/
noncomputable def barePairSwap : StarManifold.Iso barePair.toStarManifold barePair.toStarManifold :=
  ⟨Diffeomorph.sumComm (𝓡 0) (EuclideanSpace ℝ (Fin 0)) ∞ (EuclideanSpace ℝ (Fin 0)), trivial⟩

/-- Two intervals, entered at `y` and left at `σ y` by the point `y`. -/
noncomputable def bareStrands (σ : BarePair ≃ₜ BarePair) :
    StarCobordism bareBordism barePair barePair where
  W := BarePair × Icc (0 : ℝ) 1
  compactSpace := have := compactSpace_barePair; inferInstance
  str := PUnit.unit
  inclIn y := (y, ⊥)
  inclOut y := (σ y, ⊤)
  isSmoothEmbedding_inclIn := IntervalsOverPoints.isSmoothEmbedding_prodMk_bot .id
  isSmoothEmbedding_inclOut := IntervalsOverPoints.isSmoothEmbedding_prodMk_top σ.isEmbedding
  disjoint_range := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨y, rfl⟩ ⟨y', h⟩
    exact one_ne_zero (congrArg (fun p : BarePair × Icc (0 : ℝ) 1 => (p.2 : ℝ)) h)
  range_union := by
    rw [IntervalsOverPoints.boundary_eq]
    ext x
    constructor
    · rintro (⟨y, rfl⟩ | ⟨y, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (h | h)
      · exact Or.inl ⟨x.1, Prod.ext rfl h.symm⟩
      · exact Or.inr ⟨σ.symm x.1, Prod.ext (σ.apply_symm_apply x.1) h.symm⟩
  induces_in := trivial
  induces_out := trivial

/-- Without a twist the two intervals are a cylinder. -/
theorem bareStrands_refl_isCylinder : (bareStrands (Homeomorph.refl BarePair)).IsCylinder := by
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  exact ⟨Diffeomorph.refl _ _ ∞, fun _ => rfl, fun _ => rfl, fun _ _ => trivial⟩

/-- The cylinder acts by the identity, the time evolution of a topological theory. -/
theorem amplitude_bareStrands_refl (T : SegalAmplitudes.{0, w} bareBordism) :
    T.amplitude (bareStrands (Homeomorph.refl BarePair)) =
      ContinuousLinearMap.id ℂ (T.hilbertSpace barePair) :=
  T.amplitude_cylinder _ bareStrands_refl_isCylinder

/-- Naturality: two intervals which cross act on states as the exchange of the two points does.
A diffeomorphism which is the identity on the intervals covers the exchange at the outgoing
end, so it ties the amplitude to the action of isomorphisms on the state spaces. -/
theorem amplitude_bareStrands_swap (T : SegalAmplitudes.{0, w} bareBordism)
    (v : T.hilbertSpace barePair) :
    T.amplitude (bareStrands (Homeomorph.sumComm _ _)) v = T.transport barePairSwap v := by
  have h := T.amplitude_natural (bareStrands (Homeomorph.refl BarePair))
    (bareStrands (Homeomorph.sumComm _ _)) (StarManifold.Iso.refl _) barePairSwap
    (Diffeomorph.refl _ _ ∞) trivial rfl
    (funext fun y => by cases y <;> rfl) v
  rw [T.transport_refl, amplitude_bareStrands_refl] at h
  exact h

/-- The map of two points onto the two ends of one interval. -/
noncomputable def capEnds : BarePair → EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1 :=
  Sum.elim (fun y => (y, ⊥)) fun y => (y, ⊤)

/-- The two ends of an interval form a smoothly embedded pair of points. -/
theorem isSmoothEmbedding_capEnds :
    IsSmoothEmbedding (𝓡 0) (ModelWithCorners.prod (𝓡 0) (𝓡∂ 1)) ∞ capEnds := by
  have := IntervalOverPoint.subsingleton_euclidean_zero
  have := compactSpace_barePair
  have hc : Continuous capEnds :=
    Continuous.sumElim (continuous_id.prodMk continuous_const)
      (continuous_id.prodMk continuous_const)
  have hi : Function.Injective capEnds := by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (congrArg Prod.fst h)
    · exact absurd (congrArg (fun p => ((p.2 : Icc (0 : ℝ) 1) : ℝ)) h) zero_ne_one
    · exact absurd (congrArg (fun p => ((p.2 : Icc (0 : ℝ) 1) : ℝ)) h) one_ne_zero
    · exact congrArg Sum.inr (congrArg Prod.fst h)
  refine ⟨IsImmersionOfComplement.isImmersion (F := EuclideanSpace ℝ (Fin 1)) fun y =>
    IsImmersionAtOfComplement.mk_of_continuousAt hc.continuousAt
      (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1)))
      (chartAt _ y) (chartAt _ (capEnds y)) (mem_chart_source _ _) (mem_chart_source _ _)
      (IsManifold.chart_mem_maximalAtlas _) (IsManifold.chart_mem_maximalAtlas _)
      fun v hv => Prod.ext (Subsingleton.elim _ _) ?_, (hc.isClosedEmbedding hi).isEmbedding⟩
  have hv' : ((chartAt _ y).extend (𝓡 0)).symm v = y := by
    have h0 : v = (chartAt (EuclideanSpace ℝ (Fin 0)) y).extend (𝓡 0) y := Subsingleton.elim _ _
    rw [h0]
    exact (chartAt _ y).extend_left_inv (mem_chart_source _ _)
  show ((chartAt _ (capEnds y)).extend (ModelWithCorners.prod (𝓡 0) (𝓡∂ 1))
    (capEnds (((chartAt _ y).extend (𝓡 0)).symm v))).2 = 0
  rw [hv']
  rcases y with a | a
  · show (chartAt (EuclideanHalfSpace 1) (⊥ : Icc (0 : ℝ) 1)).extend (𝓡∂ 1) ⊥ = 0
    rw [Icc_chartedSpaceChartAt_of_le_top (show ((⊥ : Icc (0 : ℝ) 1) : ℝ) < 1 from zero_lt_one)]
    exact IccLeftChart_extend_bot
  · show (chartAt (EuclideanHalfSpace 1) (⊤ : Icc (0 : ℝ) 1)).extend (𝓡∂ 1) ⊤ = 0
    rw [Icc_chartedSpaceChartAt_of_top_le le_rfl]
    exact IccRightChart_extend_top

/-- No points, as a closed manifold without additional structure. -/
noncomputable def bareNone : ClosedStarManifold bareBordism.slice :=
  let _ : TopologicalSpace Empty := ⊥
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 0)) Empty := ChartedSpace.empty _ _
  { carrier := Empty, str := PUnit.unit }

/-- An interval with both of its ends incoming: a change of topology, from two points to none. -/
noncomputable def bareCap : StarCobordism bareBordism barePair bareNone where
  W := EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1
  compactSpace :=
    have := IntervalOverPoint.subsingleton_euclidean_zero
    have : CompactSpace (EuclideanSpace ℝ (Fin 0)) := Finite.compactSpace
    inferInstance
  str := PUnit.unit
  inclIn := capEnds
  inclOut y := Empty.elim y
  isSmoothEmbedding_inclIn := isSmoothEmbedding_capEnds
  isSmoothEmbedding_inclOut :=
    have : IsEmpty bareNone.carrier := inferInstanceAs (IsEmpty Empty)
    IntervalOverPoint.isSmoothEmbedding_of_isEmpty _
  disjoint_range := Set.disjoint_left.2 fun _ _ ⟨y, _⟩ => Empty.elim y
  range_union := by
    rw [IntervalOverPoint.boundary_eq]
    ext x
    constructor
    · rintro (⟨y | y, rfl⟩ | ⟨y, _⟩)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Empty.elim y
    · rintro (h | h)
      · exact Or.inl ⟨Sum.inl x.1, Prod.ext rfl h.symm⟩
      · exact Or.inl ⟨Sum.inr x.1, Prod.ext rfl h.symm⟩
  induces_in := trivial
  induces_out := trivial

/-- Example (the trivial theory). Every state space is `ℂ` and the amplitude of every
*-cobordism is the identity of `ℂ`. -/
noncomputable def trivialAmplitudes (B : BordismStructure.{u} d) : SegalAmplitudes.{u, 0} B where
  toSegalStateSpaces := trivialTheory B.slice
  amplitude _ := ContinuousLinearMap.id ℂ ℂ
  amplitude_natural _ _ _ _ _ _ _ _ _ := rfl
  amplitude_cylinder _ _ := rfl

/-- In the trivial theory the amplitude of every *-cobordism sends `1` to `1`. -/
theorem trivialAmplitudes_amplitude (B : BordismStructure.{u} d)
    {Y₀ Y₁ : ClosedStarManifold B.slice} (M : StarCobordism B Y₀ Y₁) :
    (trivialAmplitudes B).amplitude M (1 : ℂ) = (1 : ℂ) :=
  rfl

/-- Example (the trivial theory in dimension two). For oriented surfaces between oriented curves
the trivial theory gives `ℂ` to every curve and the identity to every surface; for the cylinder
over the circle this is the time evolution of the trivial theory. -/
theorem trivialAmplitudes_cylinderStar_orientedCircle :
    (trivialAmplitudes (BordismStructure.orientation.{0} 1)).amplitude
      (cylinderStar (toClosedOrientedManifold orientedCircle)) = ContinuousLinearMap.id ℂ ℂ :=
  rfl

open scoped Classical in
/-- A theory whose amplitudes depend on the *-cobordism: every state space is `ℂ`, and the
amplitude is the identity when the two ends are both empty or both nonempty and zero otherwise.
A cylinder has equal ends, and isomorphisms of the ends keep emptiness. -/
noncomputable def endsAmplitudes (B : BordismStructure.{u} d) : SegalAmplitudes.{u, 0} B where
  toSegalStateSpaces := trivialTheory B.slice
  amplitude {Y₀ Y₁} _ :=
    if IsEmpty Y₀.carrier ↔ IsEmpty Y₁.carrier then ContinuousLinearMap.id ℂ ℂ else 0
  amplitude_natural {Y₀ Y₁ Z₀ Z₁} _ _ a b _ _ _ _ v := by
    change (if IsEmpty Z₀.carrier ↔ IsEmpty Z₁.carrier then ContinuousLinearMap.id ℂ ℂ else 0) v =
      (if IsEmpty Y₀.carrier ↔ IsEmpty Y₁.carrier then ContinuousLinearMap.id ℂ ℂ else 0) v
    rw [Equiv.isEmpty_congr a.toDiffeomorph.toEquiv, Equiv.isEmpty_congr b.toDiffeomorph.toEquiv]
  amplitude_cylinder _ _ := if_pos Iff.rfl

open scoped Classical in
/-- The amplitude is a datum that depends on the *-cobordism: in this theory the interval from
two points to none has amplitude zero, while the cylinder over two points has the identity. -/
theorem endsAmplitudes_bareCap (v : ℂ) :
    (endsAmplitudes bareBordism).amplitude bareCap v = (0 : ℂ) := by
  have h : ¬ (IsEmpty barePair.carrier ↔ IsEmpty bareNone.carrier) := fun h =>
    (h.2 (inferInstanceAs (IsEmpty Empty))).false (Sum.inl (0 : EuclideanSpace ℝ (Fin 0)))
  change (if IsEmpty barePair.carrier ↔ IsEmpty bareNone.carrier then ContinuousLinearMap.id ℂ ℂ
    else 0) v = 0
  rw [if_neg h]
  rfl

/-- The amplitude is the same for diffeomorphic *-cobordisms: in every theory of oriented
intervals the interval run backwards with the opposite orientation has the amplitude of the
interval. -/
theorem amplitude_interval_dual
    (T : SegalAmplitudes.{0, u} (BordismStructure.orientation.{0} 0)) :
    T.amplitude Cobordism.interval.dual.toStarCobordism =
      T.amplitude Cobordism.interval.toStarCobordism :=
  T.amplitude_congr toStarCobordism_interval_dual_diffeomorphic

end Amplitudes

section CylinderLaw

open ClosedOrientedManifold BordismConstruction

variable {n : ℕ}

/-- A diffeomorphism of `[0, 1]` fixing `0` has positive derivative at `0`: it is at least `0`
everywhere and takes the value `0` there. -/
theorem exists_pos_mfderiv_bot
    (h : Diffeomorph (𝓡∂ 1) (𝓡∂ 1) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) ∞) (h0 : h ⊥ = ⊥) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : EuclideanSpace ℝ (Fin 1), mfderiv (𝓡∂ 1) (𝓡∂ 1) h ⊥ v = c • v := by
  set D : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    mfderiv (𝓡∂ 1) (𝓡∂ 1) h ⊥
  set e : EuclideanSpace ℝ (Fin 1) := (1 : TangentSpace (𝓡∂ 1) (⊥ : Icc (0 : ℝ) 1)) with he
  have hspan : ∀ v : EuclideanSpace ℝ (Fin 1), v = v 0 • e := by
    intro v; ext i; fin_cases i
    have := cylOr_one_bot
    simp only [he]
    erw [WithLp.ofLp_smul]
    simp [this]
  refine ⟨D e 0, ?_, fun v => ?_⟩
  swap
  · conv_lhs => rw [hspan v]
    show D (v 0 • e) = _
    rw [map_smul, hspan (D e)]
    conv_rhs => rw [hspan v]
    rw [smul_smul, smul_smul, mul_comm]
    congr 2
    exact congrArg (fun w : EuclideanSpace ℝ (Fin 1) => w 0) (hspan (D e))
  have hne : D e 0 ≠ 0 := fun hc => by
    have : D e = 0 := by rw [hspan (D e), hc, zero_smul]
    have inj : Function.Injective D := (h.mfderivToContinuousLinearEquiv (by simp) ⊥).injective
    exact cylOr_one_ne ⊥ (inj (this.trans (map_zero D).symm))
  refine lt_of_le_of_ne ?_ hne.symm
  let f : ℝ → ℝ := fun t => ((h (projIcc 0 1 zero_le_one t) : Icc (0:ℝ) 1) : ℝ)
  have hp : projIcc 0 1 zero_le_one (0:ℝ) = (⊥ : Icc (0:ℝ) 1) := projIcc_left _
  have hmem : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hd2 : HasMFDerivWithinAt 𝓘(ℝ) (𝓡∂ 1) (projIcc 0 1 zero_le_one) (Icc 0 1) (0:ℝ)
      (mfderivWithin 𝓘(ℝ) (𝓡∂ 1) (projIcc 0 1 zero_le_one) (Icc 0 1) (0:ℝ)) :=
    ((contMDiffOn_projIcc (x := (0:ℝ)) (y := 1) (n := 1)).mdifferentiableOn one_ne_zero 0
      hmem).hasMFDerivWithinAt
  have hv : MDifferentiable (𝓡∂ 1) 𝓘(ℝ) (fun s : Icc (0:ℝ) 1 => ((h s : Icc (0:ℝ) 1) : ℝ)) :=
    ((contMDiff_subtypeVal_Icc (n := ∞)).comp h.contMDiff).mdifferentiable (by simp)
  have hf : HasFDerivWithinAt f _ (Icc 0 1) (0:ℝ) :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.1
      ((hv _).hasMFDerivAt.comp_hasMFDerivWithinAt (0:ℝ) hd2)
  have hmin : IsLocalMinOn f (Icc 0 1) 0 :=
    Filter.eventually_of_mem self_mem_nhdsWithin fun t _ => by
      show f 0 ≤ f t
      simp only [f, hp, h0]
      exact (h (projIcc 0 1 zero_le_one t)).2.1
  have := hmin.hasFDerivWithinAt_nonneg hf
    (y := (1:ℝ)) (mem_posTangentConeAt_of_segment_subset (by simp))
  change (0:ℝ) ≤ mfderiv (𝓡∂ 1) 𝓘(ℝ) (fun s : Icc (0:ℝ) 1 => ((h s : Icc (0:ℝ) 1) : ℝ)) _
    (mfderivWithin 𝓘(ℝ) (𝓡∂ 1) (projIcc 0 1 zero_le_one) (Icc 0 1) (0:ℝ)
      (1 : TangentSpace 𝓘(ℝ) (0:ℝ))) at this
  rw [mfderivWithin_projIcc_one hmem] at this
  rw [hp] at this
  have hcomp := mfderiv_comp (⊥ : Icc (0:ℝ) 1)
    ((contMDiff_subtypeVal_Icc (n := 1)).mdifferentiableAt one_ne_zero (x := h ⊥))
    (h.mdifferentiable (by simp) ⊥)
  erw [hcomp, h0] at this
  have key : ∀ v : EuclideanSpace ℝ (Fin 1),
      (mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (0:ℝ) 1 → ℝ) ⊥ v : ℝ) = v 0 := fun v => by
    conv_lhs => rw [hspan v]
    erw [map_smul, mfderiv_subtypeVal_Icc_one]
    exact mul_one (v 0)
  erw [ContinuousLinearMap.comp_apply, key] at this
  exact this

/-- The oriented cylinder over any closed oriented manifold is a cylinder: a change of the time
coordinate that fixes the incoming end preserves the product orientation. -/
theorem cylinderStar_isCylinder (Y : ClosedOrientedManifold.{u} n) :
    (cylinderStar Y).IsCylinder := by
  refine ⟨Diffeomorph.refl _ _ ∞, fun _ => rfl, fun _ => rfl, fun h h0 => ?_⟩
  change TangentOrientation.IsPreservedBy (cylOr_orient Y) (cylOr_orient Y)
    (fun x : Y × Icc (0:ℝ) 1 => (x.1, h x.2))
  let g : Diffeomorph ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) (Y × Icc (0:ℝ) 1)
      (Y × Icc (0:ℝ) 1) ∞ :=
    (Diffeomorph.refl (𝓡 n) Y ∞).prodCongr h
  refine cyl_isPreservedBy_of_lines _ _ _ g.contMDiff
    (fun x => (g.mfderivToContinuousLinearEquiv (by simp) x).injective) ⊥ fun y => ?_
  obtain ⟨c, hc, hcv⟩ := exists_pos_mfderiv_bot h h0
  let L : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) ≃ₗ[ℝ] _ :=
    (LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))).prodCongr
      (LinearEquiv.smulOfUnit (R := ℝ) (M := EuclideanSpace ℝ (Fin 1)) (Units.mk0 c hc.ne'))
  rw [cyl_presAt_iff _ _ _ _ L fun v => ?_]
  swap
  · let p : Y × Icc (0:ℝ) 1 := (y, ⊥)
    have hd := ((hasMFDerivAt_id (I := 𝓡 n) y).comp p (hasMFDerivAt_fst p)).prodMk
      ((h.mdifferentiable (by simp) ⊥).hasMFDerivAt.comp p (hasMFDerivAt_snd p))
    erw [hd.mfderiv]
    refine Prod.ext rfl ?_
    exact (hcv _).symm
  have hpt : ∀ z : Y × Icc (0:ℝ) 1, z = (y, ⊥) → (cylOr_orient Y).toFun (y, ⊥) =
      (cylOr_orient Y).toFun z := by rintro z rfl; rfl
  refine Eq.trans ?_ (hpt _ (Prod.ext rfl h0))
  have hcard : Fintype.card (Fin (n + 1)) =
      finrank ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) := by simp
  refine (Orientation.map_eq_iff_det_pos _ L hcard).2 ?_
  change 0 < LinearMap.det (LinearMap.prodMap (LinearMap.id : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _)
    (c • (LinearMap.id : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] _)))
  rw [LinearMap.det_prodMap, LinearMap.det_smul]
  simpa using hc

/-- In every oriented theory, trivial or not, the cylinder over a closed oriented manifold, in
particular `S¹ × [0, 1]`, acts as the identity. -/
theorem amplitude_cylinderStar
    (T : SegalAmplitudes.{u, w} (BordismStructure.orientation.{u} n))
    (Y : ClosedOrientedManifold.{u} n) :
    T.amplitude (cylinderStar Y) = ContinuousLinearMap.id ℂ _ :=
  T.amplitude_cylinder _ (cylinderStar_isCylinder Y)

end CylinderLaw

section ComponentTheory

open scoped Classical

variable {B : BordismStructure.{u} 0}

/-- A compact manifold of dimension zero is finite. -/
theorem finite_carrier {S : ExtraStructure.{u} (𝓡 0)} (Y : ClosedStarManifold S) :
    Finite Y.carrier := by
  have := IntervalOverPoint.subsingleton_euclidean_zero
  have := Y.compactSpace
  have := ChartedSpace.discreteTopology (EuclideanSpace ℝ (Fin 0)) Y.carrier
  exact finite_of_compact_of_discrete

/-- The points of a compact manifold of dimension zero, counted. -/
noncomputable local instance fintypeCarrier {S : ExtraStructure.{u} (𝓡 0)}
    (Y : ClosedStarManifold S) : Fintype Y.carrier :=
  @Fintype.ofFinite _ (finite_carrier Y)

/-- An incoming and an outgoing point are linked when they lie on the same component. -/
def IsLinked {Y₀ Y₁ : ClosedStarManifold B.slice} (M : StarCobordism B Y₀ Y₁) (y : Y₀.carrier)
    (y' : Y₁.carrier) : Prop :=
  ConnectedComponents.mk (M.inclIn y) = ConnectedComponents.mk (M.inclOut y')

/-- In a cylinder over points each point is linked to itself alone. -/
theorem isLinked_iff_of_isCylinder {Y : ClosedStarManifold B.slice} {M : StarCobordism B Y Y}
    (h : M.IsCylinder) (y y' : Y.carrier) : IsLinked M y y' ↔ y = y' := by
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  obtain ⟨φ, h0, h1, -⟩ := h
  have := IntervalOverPoint.subsingleton_euclidean_zero
  have := ChartedSpace.discreteTopology (EuclideanSpace ℝ (Fin 0)) Y.carrier
  rw [IsLinked, ← h0, ← h1]
  constructor
  · intro e
    have hc : Continuous fun x : M.W => (φ.symm x).1 := continuous_fst.comp φ.symm.continuous
    simpa using congrArg hc.connectedComponentsLift e
  · rintro rfl
    have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
    have hc : Continuous fun t : Icc (0 : ℝ) 1 => φ (y, t) :=
      φ.continuous.comp (continuous_const.prodMk continuous_id)
    exact congrArg hc.connectedComponentsMap (ConnectedComponents.coe_eq_coe'.2
      (by simp [PreconnectedSpace.connectedComponent_eq_univ]) :
      ConnectedComponents.mk (⟨0, left_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1) =
        ConnectedComponents.mk ⟨1, right_mem_Icc.2 zero_le_one⟩)

/-- A *-cobordism adds up, at each outgoing point, the values at the incoming points linked to
it. -/
noncomputable def linkMap {Y₀ Y₁ : ClosedStarManifold B.slice} (M : StarCobordism B Y₀ Y₁) :
    EuclideanSpace ℂ Y₀.carrier →L[ℂ] EuclideanSpace ℂ Y₁.carrier :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 fun y' => ∑ y, if IsLinked M y y' then v y else 0
      map_add' := fun v w => by ext y'; simp [← Finset.sum_add_distrib, ← ite_add_zero]
      map_smul' := fun c v => by ext y'; simp [Finset.mul_sum] }

/-- The value of the image at an outgoing point. -/
theorem linkMap_apply {Y₀ Y₁ : ClosedStarManifold B.slice} (M : StarCobordism B Y₀ Y₁)
    (v : EuclideanSpace ℂ Y₀.carrier) (y' : Y₁.carrier) :
    linkMap M v y' = ∑ y, if IsLinked M y y' then v y else 0 :=
  rfl

/-- A diffeomorphism over isomorphisms of the ends carries linked points to linked points. -/
theorem linkMap_natural {Y₀ Y₁ Z₀ Z₁ : ClosedStarManifold B.slice} (M : StarCobordism B Y₀ Y₁)
    (M' : StarCobordism B Z₀ Z₁) (a : StarManifold.Iso Y₀.toStarManifold Z₀.toStarManifold)
    (b : StarManifold.Iso Y₁.toStarManifold Z₁.toStarManifold)
    (φ : Diffeomorph ((𝓡 0).prod (𝓡∂ 1)) ((𝓡 0).prod (𝓡∂ 1)) M.W M'.W ∞)
    (hin : φ ∘ M.inclIn = M'.inclIn ∘ a.toDiffeomorph)
    (hout : φ ∘ M.inclOut = M'.inclOut ∘ b.toDiffeomorph) (v : EuclideanSpace ℂ Y₀.carrier)
    (y' : Y₁.carrier) :
    linkMap M' (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ a.toDiffeomorph.toEquiv v)
      (b.toDiffeomorph y') = linkMap M v y' := by
  rw [linkMap_apply, linkMap_apply, ← a.toDiffeomorph.toEquiv.sum_comp]
  refine Finset.sum_congr rfl fun y _ => if_congr ?_ ?_ rfl
  · rw [IsLinked, IsLinked, Diffeomorph.coe_toEquiv]
    simp only [← show _ = M'.inclIn (a.toDiffeomorph y) from congrFun hin y,
      ← show _ = M'.inclOut (b.toDiffeomorph y') from congrFun hout y', Function.comp_apply]
    refine ⟨fun e => ?_, fun e => congrArg φ.continuous.connectedComponentsMap e⟩
    have e' := congrArg φ.symm.continuous.connectedComponentsMap e
    change ConnectedComponents.mk (φ.symm (φ _)) = ConnectedComponents.mk (φ.symm (φ _)) at e'
    simpa using e'
  · simp

/-- The theory which follows the components: states are functions on the points, and the
amplitude moves them along the components of the *-cobordism. -/
noncomputable def componentTheory (B : BordismStructure.{u} 0) : SegalAmplitudes.{u, u} B where
  hilbertSpace Y := Hil.mk (EuclideanSpace ℂ Y.carrier)
  transport f := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ f.toDiffeomorph.toEquiv
  transport_refl _ := LinearIsometryEquiv.ext fun _ => rfl
  transport_trans _ _ := LinearIsometryEquiv.ext fun _ => rfl
  amplitude M := linkMap M
  amplitude_natural {Y₀ Y₁ Z₀ Z₁} M M' a b φ _ hin hout v := by
    refine PiLp.ext fun z' => ?_
    obtain ⟨y', rfl⟩ := b.toDiffeomorph.toEquiv.surjective z'
    refine (linkMap_natural M M' a b φ hin hout v y').trans ?_
    simp [LinearIsometryEquiv.piLpCongrLeft_apply]
  amplitude_cylinder M h := by
    refine ContinuousLinearMap.ext fun v => PiLp.ext fun y' => ?_
    show linkMap M v y' = _
    simp [linkMap_apply, isLinked_iff_of_isCylinder h]

/-- Two crossing intervals are not a cylinder: their ends are linked crosswise. -/
theorem not_isCylinder_bareStrands_swap :
    ¬ (bareStrands (Homeomorph.sumComm _ _)).IsCylinder := by
  intro h
  have hc : Continuous fun t : Icc (0 : ℝ) 1 => ((Sum.inr 0 : BarePair), t) :=
    continuous_const.prodMk continuous_id
  have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  have h' := (isLinked_iff_of_isCylinder h (Sum.inr 0) (Sum.inl 0)).1
    (congrArg hc.connectedComponentsMap (ConnectedComponents.coe_eq_coe'.2
      (by simp [PreconnectedSpace.connectedComponent_eq_univ]) :
      ConnectedComponents.mk (⊥ : Icc (0 : ℝ) 1) = ConnectedComponents.mk ⊤))
  exact Sum.inr_ne_inl h'

/-- In the theory which follows the components, crossing intervals do not act as the identity:
that cylinders act trivially does not force every evolution from two points to themselves to be
trivial. -/
theorem componentTheory_bareStrands_swap_ne_id :
    (componentTheory bareBordism).amplitude (bareStrands (Homeomorph.sumComm _ _)) ≠
      ContinuousLinearMap.id ℂ _ := by
  intro h
  let v : EuclideanSpace ℂ barePair.carrier :=
    WithLp.toLp 2 (Sum.elim (fun _ => 1) fun _ => 0 : BarePair → ℂ)
  have e := amplitude_bareStrands_swap (componentTheory bareBordism) v
  rw [h] at e
  exact one_ne_zero
    (congrArg (fun w : EuclideanSpace ℂ barePair.carrier => w (Sum.inl 0 : BarePair)) e :
      (1 : ℂ) = 0)

end ComponentTheory

section InducedEnds

/-- A structure of a bordism puts structures on its ends: in every dimension-one bordism
structure each structure on two intervals makes them a *-cobordism between pairs of points. -/
theorem exists_starCobordism_of_str (B : BordismStructure.{0} 0)
    (s : B.bulk.Str (BarePair × Icc (0 : ℝ) 1)) :
    ∃ (Y₀ Y₁ : ClosedStarManifold B.slice) (M : StarCobordism B Y₀ Y₁),
      Nonempty Y₀.carrier ∧ Nonempty Y₁.carrier ∧ Nonempty M.W := by
  have := compactSpace_barePair
  let bot : BarePair → BarePair × Icc (0 : ℝ) 1 := fun y => (id y, ⊥)
  let top : BarePair → BarePair × Icc (0 : ℝ) 1 := fun y => (id y, ⊤)
  have h0 : IsSmoothEmbedding (𝓡 0) (ModelWithCorners.prod (𝓡 0) (𝓡∂ 1)) ∞ bot :=
    IntervalsOverPoints.isSmoothEmbedding_prodMk_bot .id
  have h1 : IsSmoothEmbedding (𝓡 0) (ModelWithCorners.prod (𝓡 0) (𝓡∂ 1)) ∞ top :=
    IntervalsOverPoints.isSmoothEmbedding_prodMk_top .id
  have hb : range bot ∪ range top =
      (ModelWithCorners.prod (𝓡 0) (𝓡∂ 1)).boundary (BarePair × Icc (0 : ℝ) 1) := by
    rw [IntervalsOverPoints.boundary_eq]
    ext x
    constructor
    · rintro (⟨y, rfl⟩ | ⟨y, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (h | h)
      · exact Or.inl ⟨x.1, Prod.ext rfl h.symm⟩
      · exact Or.inr ⟨x.1, Prod.ext rfl h.symm⟩
  obtain ⟨σ₀, h₀⟩ := B.exists_induces false s h0 (hb ▸ subset_union_left)
  obtain ⟨σ₁, h₁⟩ := B.exists_induces true s h1 (hb ▸ subset_union_right)
  refine ⟨{ carrier := BarePair, str := σ₀ }, { carrier := BarePair, str := σ₁ },
    { W := BarePair × Icc (0 : ℝ) 1, str := s, inclIn := bot, inclOut := top,
      isSmoothEmbedding_inclIn := h0, isSmoothEmbedding_inclOut := h1,
      disjoint_range := ?_, range_union := hb, induces_in := h₀, induces_out := h₁ },
    ⟨Sum.inl 0⟩, ⟨Sum.inl 0⟩, ⟨(Sum.inl 0, ⊥)⟩⟩
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨y, rfl⟩ ⟨y', h⟩
  exact one_ne_zero (congrArg (fun p : BarePair × Icc (0 : ℝ) 1 => (p.2 : ℝ)) h)

/-- The ends of a *-cobordism are *-manifolds determined by it: a structure-preserving
diffeomorphism of *-cobordisms restricts to an isomorphism of their incoming ends. -/
theorem exists_iso_inclIn {d : ℕ} {B : BordismStructure.{u} d}
    {Y₀ Y₁ Z₀ Z₁ : ClosedStarManifold B.slice} (M : StarCobordism B Y₀ Y₁)
    (M' : StarCobordism B Z₀ Z₁)
    (φ : Diffeomorph (ModelWithCorners.prod (𝓡 d) (𝓡∂ 1)) (ModelWithCorners.prod (𝓡 d) (𝓡∂ 1))
      M.W M'.W ∞)
    (hφ : B.bulk.Preserves M.str M'.str φ)
    (a : Diffeomorph (𝓡 d) (𝓡 d) Y₀.carrier Z₀.carrier ∞)
    (h : φ ∘ M.inclIn = M'.inclIn ∘ a) :
    ∃ f : StarManifold.Iso Y₀.toStarManifold Z₀.toStarManifold, f.toDiffeomorph = a :=
  ⟨⟨a, B.preserves_of_induces φ a M.isSmoothEmbedding_inclIn M'.isSmoothEmbedding_inclIn
    (subset_union_left.trans M.range_union.subset) (subset_union_left.trans M'.range_union.subset)
    h hφ M.induces_in M'.induces_in⟩, rfl⟩

end InducedEnds

section Evolution

open Fact.Manifold ClosedOrientedManifold

noncomputable section

/-- The diffeomorphism `t ↦ 2 t / (1 + t)` of the unit interval, which moves every interior point
towards `1`. -/
def intervalPush : Diffeomorph (𝓡∂ 1) (𝓡∂ 1) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) ∞ :=
  letI : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  { toFun := fun t => ⟨2 * (t : ℝ) / (1 + t), div_nonneg (by linarith [t.2.1])
      (by linarith [t.2.1]),
      (div_le_one (by linarith [t.2.1])).2 (by linarith [t.2.2])⟩
    invFun := fun t => ⟨(t : ℝ) / (2 - t), div_nonneg t.2.1 (by linarith [t.2.2]),
      (div_le_one (by linarith [t.2.2])).2 (by linarith [t.2.2])⟩
    left_inv := fun t => Subtype.ext (by
      have h : (1 : ℝ) + t ≠ 0 := by linarith [t.2.1]
      show (2 * (t : ℝ) / (1 + t)) / (2 - 2 * t / (1 + t)) = t
      field_simp
      ring)
    right_inv := fun t => Subtype.ext (by
      have h : (2 : ℝ) - t ≠ 0 := by linarith [t.2.2]
      show 2 * ((t : ℝ) / (2 - t)) / (1 + t / (2 - t)) = t
      field_simp
      ring)
    contMDiff_toFun := contMDiff_iff_comp_subtypeVal_Icc.2 ⟨Continuous.subtype_mk
      ((continuous_const.mul continuous_subtype_val).div
        (continuous_const.add continuous_subtype_val)
        fun t h => by simp only [Pi.add_apply] at h; linarith [t.2.1]) _,
      (ContDiffOn.contMDiffOn ((contDiff_const.mul contDiff_id).contDiffOn.div
        (contDiff_const.add contDiff_id).contDiffOn fun x (hx : x ∈ Icc (0 : ℝ) 1) => by
          simp only [id_eq]; linarith [hx.1])).comp_contMDiff contMDiff_subtypeVal_Icc fun t => t.2⟩
    contMDiff_invFun := contMDiff_iff_comp_subtypeVal_Icc.2 ⟨Continuous.subtype_mk
      (continuous_subtype_val.div (continuous_const.sub continuous_subtype_val)
        fun t h => by simp only [Pi.sub_apply] at h; linarith [t.2.2]) _,
      (ContDiffOn.contMDiffOn (contDiff_id.contDiffOn.div
        (contDiff_const.sub contDiff_id).contDiffOn fun x (hx : x ∈ Icc (0 : ℝ) 1) => by
          simp only [id_eq]; linarith [hx.2])).comp_contMDiff contMDiff_subtypeVal_Icc
        fun t => t.2⟩ }

/-- Bordisms of dimension one with finitely many marked points in the interior; a
diffeomorphism preserves the marks when it carries one set onto the other. -/
def markedBordism : BordismStructure.{0} 0 where
  bulk :=
    { Str := fun M _ _ _ =>
        {s : Finset M // ∀ x ∈ s, x ∉ (ModelWithCorners.prod (𝓡 0) (𝓡∂ 1)).boundary M}
      Preserves := fun s s' φ => s.1.map φ.toEquiv.toEmbedding = s'.1
      preserves_refl := fun s => Finset.map_refl
      preserves_trans := fun {_ _ _ _ _ _ _ _ _ _ _ _ s s' s'' φ ψ} h h' => by
        rw [← h', ← h, Finset.map_map]; rfl
      exists_preserves := fun {_ _ _ _ _ _ _ _} s φ =>
        ⟨⟨s.1.map φ.toEquiv.toEmbedding, fun x hx hb => by
          obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
          exact s.2 y hy (by rw [← φ.preimage_boundary (by simp)]; exact hb)⟩, rfl⟩
      eq_of_preserves_refl := fun {_ _ _ _ s s'} h => Subtype.ext (Finset.map_refl.symm.trans h) }
  slice := bare _
  Induces _ := fun _ _ _ => True
  exists_induces := fun _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨PUnit.unit, trivial⟩
  preserves_of_induces := fun _ _ _ _ _ _ _ _ _ _ => trivial

/-- Two points as a closed manifold between marked intervals. -/
def markedPair : ClosedStarManifold markedBordism.slice where
  carrier := BarePair
  compactSpace := compactSpace_barePair
  str := PUnit.unit

/-- Two intervals, entered at `y` and left at `σ y`, with the marks `s`. -/
def markedStrands (σ : BarePair ≃ₜ BarePair) (s : Finset (BarePair × Icc (0 : ℝ) 1))
    (hs : ∀ x ∈ s, x ∉ (ModelWithCorners.prod (𝓡 0) (𝓡∂ 1)).boundary (BarePair × Icc (0 : ℝ) 1)) :
    StarCobordism markedBordism markedPair markedPair where
  W := BarePair × Icc (0 : ℝ) 1
  compactSpace := (bareStrands σ).compactSpace
  t2Space := (bareStrands σ).t2Space
  topologicalSpace := (bareStrands σ).topologicalSpace
  chartedSpace := (bareStrands σ).chartedSpace
  isManifold := (bareStrands σ).isManifold
  str := ⟨s, hs⟩
  inclIn y := (y, ⊥)
  inclOut y := (σ y, ⊤)
  isSmoothEmbedding_inclIn := (bareStrands σ).isSmoothEmbedding_inclIn
  isSmoothEmbedding_inclOut := (bareStrands σ).isSmoothEmbedding_inclOut
  disjoint_range := (bareStrands σ).disjoint_range
  range_union := (bareStrands σ).range_union
  induces_in := trivial
  induces_out := trivial

/-- The marked points of a bordism. -/
def marks {Y₀ Y₁ : ClosedStarManifold markedBordism.slice}
    (M : StarCobordism markedBordism Y₀ Y₁) : Finset M.W :=
  M.str.1

/-- A cylinder has no marks: a push of the interval would move the highest one. -/
theorem marks_eq_empty_of_isCylinder {Y : ClosedStarManifold markedBordism.slice}
    {M : StarCobordism markedBordism Y Y} (hM : M.IsCylinder) : marks M = ∅ := by
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  obtain ⟨φ, h0, h1, hinv⟩ := hM
  have key := hinv intervalPush (Subtype.ext (by show 2 * (0 : ℝ) / (1 + 0) = 0; norm_num))
  by_contra hne
  obtain ⟨x, hx, hmax⟩ := (marks M).exists_max_image (fun x => ((φ.symm x).2 : ℝ))
    (Finset.nonempty_iff_ne_empty.2 hne)
  rcases hp : φ.symm x with ⟨y, t⟩
  have hx' : φ (y, t) = x := by rw [← hp, φ.apply_symm_apply]
  have ht0 : (t : ℝ) ≠ 0 := fun h => M.str.2 x hx (M.range_union ▸ Or.inl ⟨y, by
    rw [← h0, show (⟨0, left_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1) = t from Subtype.ext h.symm,
      hx']⟩)
  have ht1 : (t : ℝ) ≠ 1 := fun h => M.str.2 x hx (M.range_union ▸ Or.inr ⟨y, by
    rw [← h1, show (⟨1, right_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1) = t from Subtype.ext h.symm,
      hx']⟩)
  have hmem : φ (y, intervalPush t) ∈ marks M := by
    change (marks M).map _ = marks M at key
    rw [← key, Finset.mem_map]
    exact ⟨x, hx, by show φ ((φ.symm x).1, intervalPush (φ.symm x).2) = _; rw [hp]⟩
  have hle := hmax _ hmem
  simp only [φ.symm_apply_apply, hp] at hle
  have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
  have htlt : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 ht1
  have : (t : ℝ) < 2 * t / (1 + t) := by
    rw [lt_div_iff₀ (by linarith)]; nlinarith
  exact absurd hle (not_le.2 this)

/-- A product whose extra structure is not invariant under moving along the interval is no
cylinder. -/
theorem not_isCylinder_markedStrands (σ : BarePair ≃ₜ BarePair)
    (s : Finset (BarePair × Icc (0 : ℝ) 1))
    (hs : ∀ x ∈ s, x ∉ (ModelWithCorners.prod (𝓡 0) (𝓡∂ 1)).boundary (BarePair × Icc (0 : ℝ) 1))
    (hne : s.Nonempty) :
    ¬ (markedStrands σ s hs).IsCylinder := fun h =>
  have h' : s = (∅ : Finset (BarePair × Icc (0 : ℝ) 1)) := by
    convert marks_eq_empty_of_isCylinder h <;> rfl
  hne.ne_empty h'

/-- The mark at the middle of the first interval. -/
def oneMark : Finset (BarePair × Icc (0 : ℝ) 1) :=
  {(Sum.inl 0, ⟨1 / 2, by norm_num, by norm_num⟩)}

/-- The mark is in the interior. -/
theorem oneMark_avoids : ∀ x ∈ oneMark,
    x ∉ (ModelWithCorners.prod (𝓡 0) (𝓡∂ 1)).boundary (BarePair × Icc (0 : ℝ) 1) := by
  intro x hx h
  rw [Finset.mem_singleton.1 hx, IntervalsOverPoints.boundary_eq] at h
  rcases h with h | h <;>
    have h' := congrArg (fun t : Icc (0 : ℝ) 1 => (t : ℝ)) h <;> norm_num at h'

/-- A theory in which every mark doubles the states. -/
def doublingTheory : SegalAmplitudes.{0, 0} markedBordism where
  toSegalStateSpaces := trivialTheory markedBordism.slice
  amplitude M := (2 : ℂ) ^ (marks M).card • ContinuousLinearMap.id ℂ ℂ
  amplitude_natural M M' a b φ hs _ _ v := by
    change (marks M).map φ.toEquiv.toEmbedding = marks M' at hs
    rw [← hs, Finset.card_map]
    rfl
  amplitude_cylinder M hM := by
    rw [marks_eq_empty_of_isCylinder hM, Finset.card_empty, pow_zero, one_smul]
    rfl

/-- Evolution need not be the identity: the marked straight strands double the state. -/
theorem doublingTheory_markedStrands (v : ℂ) :
    doublingTheory.amplitude (markedStrands (Homeomorph.refl _) oneMark oneMark_avoids) v =
      2 * v := by
  show (2 : ℂ) ^ (marks (markedStrands (Homeomorph.refl _) oneMark oneMark_avoids)).card * v = 2 * v
  rw [show (marks (markedStrands (Homeomorph.refl _) oneMark oneMark_avoids)).card = 1 from
    Finset.card_singleton _, pow_one]

end

end Evolution

section PathIntegral

open MeasureTheory Real
open scoped ENNReal

variable {V : Type*} [MeasurableSpace V]

/-- With zero action the partition function is the total mass of the measure on fields. -/
theorem euclideanPathIntegral_zero (μ : Measure (EuclideanSpace ℝ (Fin 2) → V)) :
    euclideanPathIntegral μ (fun _ => 0) = μ Set.univ := by
  simp [euclideanPathIntegral]

/-- A theory with the single configuration `φ` has the weight `exp (-S φ)`. -/
theorem euclideanPathIntegral_dirac (φ : EuclideanSpace ℝ (Fin 2) → V)
    {S : (EuclideanSpace ℝ (Fin 2) → V) → ℝ} (hS : Measurable S) :
    euclideanPathIntegral (Measure.dirac φ) S = ENNReal.ofReal (exp (-S φ)) :=
  lintegral_dirac' φ (by fun_prop)

/-- A constant added to the action multiplies the partition function by `exp (-c)`. -/
theorem euclideanPathIntegral_add_const (μ : Measure (EuclideanSpace ℝ (Fin 2) → V))
    (S : (EuclideanSpace ℝ (Fin 2) → V) → ℝ) (c : ℝ) :
    euclideanPathIntegral μ (fun φ => S φ + c) =
      ENNReal.ofReal (exp (-c)) * euclideanPathIntegral μ S := by
  rw [euclideanPathIntegral, euclideanPathIntegral,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun φ => ?_
  rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, neg_add, add_comm]

/-- A larger action gives a smaller partition function. -/
theorem euclideanPathIntegral_antitone (μ : Measure (EuclideanSpace ℝ (Fin 2) → V))
    {S S' : (EuclideanSpace ℝ (Fin 2) → V) → ℝ} (h : ∀ φ, S φ ≤ S' φ) :
    euclideanPathIntegral μ S' ≤ euclideanPathIntegral μ S :=
  lintegral_mono fun φ => ENNReal.ofReal_le_ofReal (exp_le_exp.2 (neg_le_neg (h φ)))

/-- The measure on real fields that sums over the constant fields `φ ≡ a`. -/
noncomputable def constantFields : Measure (EuclideanSpace ℝ (Fin 2) → ℝ) :=
  Measure.map (fun a _ => a) volume

/-- The Gaussian action `φ(0)² / 2` on constant fields gives `√(2π)`. -/
theorem euclideanPathIntegral_gaussian :
    euclideanPathIntegral constantFields (fun φ => φ 0 ^ 2 / 2) =
      ENNReal.ofReal √(2 * π) := by
  have hm : Measurable fun a : ℝ => (fun _ => a : EuclideanSpace ℝ (Fin 2) → ℝ) :=
    measurable_pi_lambda _ fun _ => measurable_id
  rw [euclideanPathIntegral, constantFields, lintegral_map (by fun_prop) hm,
    ← ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ fun a => (exp_pos _).le)]
  · congr 1
    rw [show (fun a : ℝ => exp (-(a ^ 2 / 2))) = fun a => exp (-(1 / 2) * a ^ 2) from
      funext fun a => congrArg exp (by ring), integral_gaussian]
    exact congrArg sqrt (by ring)
  · rw [show (fun a : ℝ => exp (-(a ^ 2 / 2))) = fun a => exp (-(1 / 2) * a ^ 2) from
      funext fun a => congrArg exp (by ring)]
    exact integrable_exp_neg_mul_sq (by norm_num)

/-- Without an action the sum over constant fields diverges. -/
theorem euclideanPathIntegral_constantFields_zero :
    euclideanPathIntegral constantFields (fun _ => 0) = ⊤ := by
  have hm : Measurable fun a : ℝ => (fun _ => a : EuclideanSpace ℝ (Fin 2) → ℝ) :=
    measurable_pi_lambda _ fun _ => measurable_id
  rw [euclideanPathIntegral_zero, constantFields, Measure.map_apply hm MeasurableSet.univ,
    Set.preimage_univ, Real.volume_univ]

/-- A field that takes the value `v.1` left of the line `x₀ = 1/2` and `v.2` right of it: the
fields of a lattice with the two sites `(0, 0)` and `(1, 0)`. -/
noncomputable def twoSiteField (v : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun x => if x 0 < 1 / 2 then v.1 else v.2

/-- The flat measure on the fields of the two-site lattice. -/
noncomputable def twoSiteFields : Measure (EuclideanSpace ℝ (Fin 2) → ℝ) :=
  Measure.map twoSiteField volume

/-- The action of a free field of mass `m` on the two-site lattice: half the squared difference
along the edge, plus `m² / 2` times the squares at the sites. -/
noncomputable def freeAction (m : ℝ) (φ : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  ((φ (EuclideanSpace.single 0 1) - φ 0) ^ 2 +
    m ^ 2 * (φ 0 ^ 2 + φ (EuclideanSpace.single 0 1) ^ 2)) / 2

theorem measurable_twoSiteField : Measurable twoSiteField := by
  refine measurable_pi_lambda _ fun x => ?_
  unfold twoSiteField
  by_cases h : x 0 < 1 / 2 <;> simp only [h, if_true, if_false] <;> fun_prop

theorem measurable_freeAction (m : ℝ) : Measurable (freeAction m) := by
  unfold freeAction; fun_prop

theorem freeAction_twoSiteField (m : ℝ) (v : ℝ × ℝ) :
    freeAction m (twoSiteField v) =
      ((v.2 - v.1) ^ 2 + m ^ 2 * (v.1 ^ 2 + v.2 ^ 2)) / 2 := by
  norm_num [freeAction, twoSiteField]

theorem lintegral_exp_neg_mul_sub_sq {c : ℝ} (hc : 0 < c) (d : ℝ) :
    ∫⁻ a : ℝ, ENNReal.ofReal (exp (-c * (a - d) ^ 2)) = ENNReal.ofReal √(π / c) := by
  rw [lintegral_sub_right_eq_self (fun a : ℝ => ENNReal.ofReal (exp (-c * a ^ 2))) d,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq hc)
      (ae_of_all _ fun a => (exp_pos _).le), integral_gaussian]

theorem euclideanPathIntegral_twoSiteFields {S : (EuclideanSpace ℝ (Fin 2) → ℝ) → ℝ}
    (hS : Measurable S) :
    euclideanPathIntegral twoSiteFields S =
      ∫⁻ v : ℝ × ℝ, ENNReal.ofReal (exp (-S (twoSiteField v))) := by
  rw [euclideanPathIntegral, twoSiteFields,
    lintegral_map (by fun_prop) measurable_twoSiteField]

/-- The partition function of the free field of mass `m ≠ 0` on two sites is
`2π / √det(-Δ + m²)`, the lattice operator having the eigenvalues `m²` and `m² + 2`. -/
theorem euclideanPathIntegral_freeField {m : ℝ} (hm : m ≠ 0) :
    euclideanPathIntegral twoSiteFields (freeAction m) =
      ENNReal.ofReal (2 * π / √(m ^ 2 * (m ^ 2 + 2))) := by
  have hm2 : 0 < m ^ 2 := by positivity
  set c : ℝ := (1 + m ^ 2) / 2 with hc
  set e : ℝ := m ^ 2 * (m ^ 2 + 2) / (2 * (1 + m ^ 2)) with he
  have hc0 : 0 < c := by positivity
  have he0 : 0 < e := by positivity
  have key : ∀ a b : ℝ, ENNReal.ofReal (exp (-(((a - b) ^ 2 + m ^ 2 * (b ^ 2 + a ^ 2)) / 2))) =
      ENNReal.ofReal (exp (-c * (a - b / (1 + m ^ 2)) ^ 2)) *
        ENNReal.ofReal (exp (-e * b ^ 2)) := by
    intro a b
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
    congr 2
    rw [hc, he]; field_simp; ring
  have h0 : ∫⁻ b : ℝ, ENNReal.ofReal (exp (-e * b ^ 2)) = ENNReal.ofReal √(π / e) := by
    simpa using lintegral_exp_neg_mul_sub_sq he0 0
  rw [euclideanPathIntegral_twoSiteFields (measurable_freeAction m)]
  simp only [freeAction_twoSiteField]
  rw [Measure.volume_eq_prod, lintegral_prod _ (by fun_prop)]
  simp only [key]
  conv_lhs =>
    enter [2, b]
    rw [lintegral_mul_const _ (by fun_prop), lintegral_exp_neg_mul_sub_sq hc0]
  rw [lintegral_const_mul _ (by fun_prop), h0, ← ENNReal.ofReal_mul (sqrt_nonneg _),
    ← sqrt_mul (by positivity)]
  congr 1
  rw [show π / c * (π / e) = (2 * π) ^ 2 / (m ^ 2 * (m ^ 2 + 2)) by
    rw [hc, he]; field_simp, sqrt_div (by positivity), sqrt_sq (by positivity)]

/-- The massless free field has a zero mode, the constant fields, and its partition function
diverges. -/
theorem euclideanPathIntegral_freeField_zero_mass :
    euclideanPathIntegral twoSiteFields (freeAction 0) = ⊤ := by
  rw [euclideanPathIntegral_twoSiteFields (measurable_freeAction 0)]
  simp only [freeAction_twoSiteField]
  rw [Measure.volume_eq_prod, lintegral_prod _ (by fun_prop)]
  have key : ∀ b : ℝ, ∫⁻ a : ℝ,
      ENNReal.ofReal (exp (-(((a - b) ^ 2 + (0 : ℝ) ^ 2 * (b ^ 2 + a ^ 2)) / 2))) =
        ENNReal.ofReal √(2 * π) := fun b => by
    rw [show 2 * π = π / (1 / 2 : ℝ) by ring, ← lintegral_exp_neg_mul_sub_sq (c := 1 / 2) (by norm_num) b]
    refine lintegral_congr fun a => ?_
    congr 2; ring
  simp only [key, lintegral_const, Real.volume_univ]
  exact ENNReal.mul_top (by positivity)

/-- A quartic interaction lowers the partition function of the free field, which stays finite. -/
theorem euclideanPathIntegral_quartic_lt_top {m g : ℝ} (hm : m ≠ 0) (hg : 0 ≤ g) :
    euclideanPathIntegral twoSiteFields (fun φ => freeAction m φ + g * φ 0 ^ 4) ≤
        euclideanPathIntegral twoSiteFields (freeAction m) ∧
      euclideanPathIntegral twoSiteFields (fun φ => freeAction m φ + g * φ 0 ^ 4) < ⊤ := by
  have h := euclideanPathIntegral_antitone twoSiteFields (S := freeAction m)
    (S' := fun φ => freeAction m φ + g * φ 0 ^ 4) fun φ => le_add_of_nonneg_right (by positivity)
  exact ⟨h, h.trans_lt (by rw [euclideanPathIntegral_freeField hm]; exact ENNReal.ofReal_lt_top)⟩

/-- The partition function is linear in the measure on the fields. -/
theorem euclideanPathIntegral_smul_add
    (μ ν : Measure (EuclideanSpace ℝ (Fin 2) → V)) (S : (EuclideanSpace ℝ (Fin 2) → V) → ℝ)
    (c : ℝ≥0∞) :
    euclideanPathIntegral (c • μ + ν) S =
      c * euclideanPathIntegral μ S + euclideanPathIntegral ν S := by
  simp [euclideanPathIntegral, lintegral_add_measure, lintegral_smul_measure]

end PathIntegral

end StarManifoldSanity
