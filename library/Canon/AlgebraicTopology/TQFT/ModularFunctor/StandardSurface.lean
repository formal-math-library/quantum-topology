import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic
import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Model
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Topology.Homotopy.Path


open Set Topology
open Complex ComplexConjugate
open ExtendedSurface ModularFunctor.LabelSet
open scoped TensorProduct Real

noncomputable section

namespace ModularFunctor

namespace StandardSurface

/-- A choice of two mapping classes of a standard annulus, one twisting along a boundary circle
and one flipping the annulus. -/
structure AnnulusGenerators
    {T : StandardSurface 2} (arcs : T.Seams) where
  twist :
    MappingClass
      T.toExtendedSurface T.toExtendedSurface
  isTwist : T.IsTwist 0 twist
  flip :
    MappingClass
      T.toExtendedSurface T.toExtendedSurface
  isFlip : arcs.IsRotation flip

/-- A choice of mapping classes of a standard pair of pants: a twist along each boundary circle, a
rotation, and for each circle a braiding that exchanges the other two, subject to relations. -/
structure PantsGenerators
    {P : StandardSurface 3} (S : P.Seams) where
  twist (k : Fin 3) :
    MappingClass P.toExtendedSurface P.toExtendedSurface
  isTwist (k : Fin 3) : P.IsTwist k (twist k)
  rotation :
    MappingClass
      P.toExtendedSurface P.toExtendedSurface
  isRotation :
    S.IsRotation rotation
  braid (k : Fin 3) :
    MappingClass P.toExtendedSurface P.toExtendedSurface
  braid_perm (k : Fin 3) :
    ∃ h, (Quot.mk _ h : MappingClass _ _) = braid k ∧
      P.PermutesBoundary (Equiv.swap (k + 1) (k + 2)) h
  braid_sq (k : Fin 3) :
    (twist k).trans ((braid k).trans (braid k)) = (twist (k + 1)).trans (twist (k + 2))
  isHalfTwist :
    P.IsHalfTwist <| braid 0
  braid_rotation (k : Fin 3) :
    rotation.trans (braid (k + 1)) = (braid k).trans rotation

end StandardSurface

variable {K : Type}
  [ModularFunctor.LabelSet K] [Finite K]

/-- Given a morphism `rev` from the disk labeled by `one` to its reverse, this says that `rev` has
framing zero and that the pairing of `v` with its image under `rev` equals `1`. -/
def IsDistinguishedVector
    (F : ModularFunctor.WithDuality K)
    (disk : StandardSurface 1)
    (rev : (disk.labeled fun _ ↦ (one : K)).Hom
      (disk.labeled fun _ ↦ (one : K)).reverse)
    (v : F.space (disk.labeled fun _ ↦ one)) : Prop :=
  rev.toExtendedMorphism.framing = 0 ∧
    F.duality.pairing (disk.labeled fun _ ↦ one) v (F.map rev v) = 1

open scoped Classical in
/-- Data exhibiting `S n` as `S (n + 1)` with its last boundary circle closed off by the disk
`S 0`, in such a way that the numbering of the other circles is unchanged. -/
structure StandardSurface.Capping
    (K : Type) [ModularFunctor.LabelSet K]
    (S : ∀ i : ℕ, StandardSurface (i + 1))
    (n : ℕ) where
  surface : ExtendedSurface
  disjointUnion :
    surface.carrier ≃ₜ ((S (n + 1)).carrier ⊕ (S 0).carrier)
  isDisjointUnionVia :
    LabeledExtendedSurface.IsDisjointUnionVia
      ((S (n + 1)).labeled fun _ ↦ (one : K)) ((S 0).labeled fun _ ↦ one)
      ⟨surface, fun _ ↦ one⟩ disjointUnion
  last : surface.boundaryIndex
  disjointUnion_last : ∀ w, disjointUnion (surface.param last w) =
    .inl ((S (n + 1)).param ((S (n + 1)).numbering (Fin.last (n + 1))) w)
  cap : surface.boundaryIndex
  disjointUnion_cap : ∀ w,
    disjointUnion (surface.param cap w) =
      .inr ((S 0).param ((S 0).numbering 0) w)
  gluing :
    (S n).carrier ≃ₜ
      surface.GluedSpace (Equiv.swap last cap)
  isGluingVia :
    surface.IsGluingVia (Equiv.swap last cap)
      (S n).toExtendedSurface gluing
  gluing_param : ∀ i : Fin (n + 1), ∃ c,
    (∀ w, gluing ((S n).param ((S n).numbering i) w) =
        surface.gluingMap _ (surface.param c w)) ∧
      ∀ w, disjointUnion (surface.param c w) =
        .inl ((S (n + 1)).param ((S (n + 1)).numbering i.castSucc) w)

variable {S : ∀ i : ℕ, StandardSurface (i + 1)} {m : ℕ}

open scoped Classical in
/-- The labeling of the cut surface that is constantly `one`. -/
def StandardSurface.Capping.oneLabeling
    (P : StandardSurface.Capping K S m) :
    P.surface.GluingLabelings (Equiv.swap P.last P.cap)
      ((S m).labeled fun _ ↦ (one : K)) P.gluing :=
  ⟨fun _ ↦ one, fun _ _ ↦ dual_one.symm, fun _ _ _ _ ↦ rfl⟩

open scoped Classical in
/-- The map obtained by cutting `S m` along the capping circle, keeping only the summand in which
this circle carries the label `one`, and then separating the two pieces into tensor factors. -/
def StandardSurface.Capping.capMap
    (F : ModularFunctor K)
    (P : StandardSurface.Capping K S m) :
    F.space ((S m).labeled fun _ ↦ one) →ₗ[ℂ]
      F.space ((S (m + 1)).labeled fun _ ↦ one) ⊗[ℂ]
        F.space ((S 0).labeled fun _ ↦ one) :=
  let whole : LabeledExtendedSurface K := (S m).labeled fun _ ↦ one
  let pieces : LabeledExtendedSurface K := ⟨P.surface, fun _ ↦ one⟩
  let project : F.space whole →ₗ[ℂ] F.space pieces :=
    DirectSum.component ℂ _
      (fun t : P.surface.GluingLabelings (Equiv.swap P.last P.cap) whole P.gluing ↦
        F.space ⟨P.surface, t.1⟩)
      P.oneLabeling ∘ₗ
        (F.gluing.iso (Z := whole) P.gluing P.isGluingVia).toLinearMap
  (F.disjointUnion.iso
    (Y₁ := (S (m + 1)).labeled fun _ ↦ one) (Y₂ := (S 0).labeled fun _ ↦ one)
    (Z := pieces) P.disjointUnion P.isDisjointUnionVia).toLinearMap ∘ₗ project

/-- The vectors `v i` of the surfaces `X i` form a preferred family when `v 0` is a distinguished
vector of the disk and each capping map sends `v i` to `v (i + 1) ⊗ₜ v 0`. -/
def IsPreferredFamily
    (F : ModularFunctor.WithDuality K)
    (X : ∀ i : ℕ, StandardSurface (i + 1))
    (rev : ((X 0).labeled fun _ ↦ (one : K)).Hom
      ((X 0).labeled fun _ ↦ (one : K)).reverse)
    (P : ∀ i, StandardSurface.Capping K X i)
    (v : ∀ i, F.space ((X i).labeled fun _ ↦ one)) :
    Prop :=
  IsDistinguishedVector F (X 0) rev (v 0) ∧
    ∀ i, (P i).capMap F.toModularFunctor (v i) = v (i + 1) ⊗ₜ v 0

end ModularFunctor
