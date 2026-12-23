/-
Connections on torsors.
-/
import Canon.ClassicalLanglands.DiagonalNeighbourhood
import Canon.ClassicalLanglands.Torsor

/-!
# Connections on torsors

Let `G` be a group scheme over `B` and `X` a separated scheme over `B`. A connection on a
`G`-torsor `P` on `X` is an identification of the fibres of `P` at infinitesimally close points:
an isomorphism of its two inverse images on the first neighbourhood of the diagonal that
restricts to the identity on the diagonal. On a smooth curve over a field every connection is
flat, so these are the `G`-bundles with connection.

## Main definitions

* `AlgebraicGeometry.SchemeTorsor.Connection P`: connections on a torsor.
* `AlgebraicGeometry.TorsorWithConnection G X`: the category of torsors with connection.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open scoped MonObj

namespace AlgebraicGeometry

variable {B : Scheme.{u}}

namespace Scheme.diagonalNeighbourhood

variable (X : Over B) [IsSeparated X.hom]

/-- The first neighbourhood of the diagonal of `X`, as a scheme over `B`. -/
def firstOver : Over B :=
  Over.mk (fst X.hom 1 ≫ X.hom)

/-- The first projection, as a map over `B`. -/
def firstFst : firstOver X ⟶ X :=
  Over.homMk (fst X.hom 1)

/-- The second projection, as a map over `B`. -/
def firstSnd : firstOver X ⟶ X :=
  Over.homMk (snd X.hom 1) (condition X.hom 1).symm

/-- The diagonal, as a map over `B`. -/
def firstDiag : X ⟶ firstOver X :=
  Over.homMk (diag X.hom 1) (diag_fst_assoc X.hom 1 X.hom)

@[reassoc (attr := simp)]
lemma firstDiag_firstFst : firstDiag X ≫ firstFst X = 𝟙 X :=
  Over.OverMorphism.ext (diag_fst X.hom 1)

@[reassoc (attr := simp)]
lemma firstDiag_firstSnd : firstDiag X ≫ firstSnd X = 𝟙 X :=
  Over.OverMorphism.ext (diag_snd X.hom 1)

end Scheme.diagonalNeighbourhood

open Scheme.diagonalNeighbourhood

namespace SchemeTorsor

variable {G : Over B} [GrpObj G] {X N : Over B}

theorem pullbackMap_id (f : N ⟶ X) (P : SchemeTorsor G X) : pullbackMap f (𝟙 P) = 𝟙 _ :=
  (pullbackFunctor f).map_id P

theorem pullbackMap_comp (f : N ⟶ X) {P Q R : SchemeTorsor G X} (φ : P ⟶ Q) (ψ : Q ⟶ R) :
    pullbackMap f (φ ≫ ψ) = pullbackMap f φ ≫ pullbackMap f ψ :=
  (pullbackFunctor f).map_comp φ ψ

/-- For a section `d` of `p : N ⟶ X`, the inclusion of `P` in its inverse image on `N` over the
image of `d`. -/
def sectionLift (P : SchemeTorsor G X) (d : X ⟶ N) (p : N ⟶ X) (h : d ≫ p = 𝟙 X) :
    P.tot ⟶ (P.pullback p).tot :=
  (P.isPullback_pullbackFst p).lift (𝟙 P.tot) (P.proj ≫ d) (by simp [h])

@[reassoc (attr := simp)]
lemma sectionLift_fst (P : SchemeTorsor G X) (d : X ⟶ N) (p : N ⟶ X) (h : d ≫ p = 𝟙 X) :
    P.sectionLift d p h ≫ P.pullbackFst p = 𝟙 P.tot :=
  IsPullback.lift_fst _ _ _ _

@[reassoc (attr := simp)]
lemma sectionLift_proj (P : SchemeTorsor G X) (d : X ⟶ N) (p : N ⟶ X) (h : d ≫ p = 𝟙 X) :
    P.sectionLift d p h ≫ (P.pullback p).proj = P.proj ≫ d :=
  IsPullback.lift_snd _ _ _ _

/-- A **connection** on a torsor `P` on `X` over `B`: an isomorphism of torsors from the inverse
image of `P` along the second projection of the first neighbourhood of the diagonal to that along
the first, which is the identity over the diagonal.

See more: standard textbooks
Convention: flatness is not part of the notion; it holds automatically when `X` is a smooth curve over a field. -/
@[ext]
structure Connection [IsSeparated X.hom] (P : SchemeTorsor G X) where
  /-- The identification of the fibres at infinitesimally close points. -/
  iso : P.pullback (firstSnd X) ≅ P.pullback (firstFst X)
  /-- It is the identity on the diagonal. -/
  iso_diag : P.sectionLift (firstDiag X) (firstSnd X) (firstDiag_firstSnd X) ≫ iso.hom.hom =
    P.sectionLift (firstDiag X) (firstFst X) (firstDiag_firstFst X)

end SchemeTorsor

/-- A **torsor with connection** on a separated scheme `X` over `B`. A map is a map of torsors
that carries the one connection to the other.

See more: standard textbooks -/
structure TorsorWithConnection (G : Over B) [GrpObj G] (X : Over B) [IsSeparated X.hom] where
  /-- The torsor. -/
  torsor : SchemeTorsor G X
  /-- The connection on it. -/
  connection : torsor.Connection

namespace TorsorWithConnection

variable {G : Over B} [GrpObj G] {X : Over B} [IsSeparated X.hom]

/-- A map of torsors with connection: a map of torsors that commutes with the connections. -/
@[ext]
structure Hom (P Q : TorsorWithConnection G X) where
  /-- The map of torsors. -/
  toTorsorHom : P.torsor ⟶ Q.torsor
  /-- It commutes with the connections. -/
  comm : SchemeTorsor.pullbackMap (firstSnd X) toTorsorHom ≫ Q.connection.iso.hom =
    P.connection.iso.hom ≫ SchemeTorsor.pullbackMap (firstFst X) toTorsorHom

/-- The identity of a torsor commutes with its connection. -/
theorem comm_id (P : TorsorWithConnection G X) :
    SchemeTorsor.pullbackMap (firstSnd X) (𝟙 P.torsor) ≫ P.connection.iso.hom =
      P.connection.iso.hom ≫ SchemeTorsor.pullbackMap (firstFst X) (𝟙 P.torsor) := by
  rw [SchemeTorsor.pullbackMap_id, SchemeTorsor.pullbackMap_id, Category.id_comp, Category.comp_id]

/-- Composites of maps that commute with the connections commute with them. -/
theorem comm_comp {P Q R : TorsorWithConnection G X} (φ : Hom P Q) (ψ : Hom Q R) :
    SchemeTorsor.pullbackMap (firstSnd X) (φ.toTorsorHom ≫ ψ.toTorsorHom) ≫
        R.connection.iso.hom =
      P.connection.iso.hom ≫
        SchemeTorsor.pullbackMap (firstFst X) (φ.toTorsorHom ≫ ψ.toTorsorHom) := by
  rw [SchemeTorsor.pullbackMap_comp, SchemeTorsor.pullbackMap_comp, Category.assoc, ψ.comm,
    ← Category.assoc, φ.comm, Category.assoc]

instance : Category (TorsorWithConnection G X) where
  Hom := Hom
  id P := { toTorsorHom := 𝟙 _, comm := comm_id P }
  comp φ ψ := { toTorsorHom := φ.toTorsorHom ≫ ψ.toTorsorHom, comm := comm_comp φ ψ }
  id_comp φ := Hom.ext (Category.id_comp _)
  comp_id φ := Hom.ext (Category.comp_id _)
  assoc φ ψ χ := Hom.ext (Category.assoc _ _ _)

/-- Forgetting the connection. -/
def forget : TorsorWithConnection G X ⥤ SchemeTorsor G X where
  obj P := P.torsor
  map φ := φ.toTorsorHom

end TorsorWithConnection

end AlgebraicGeometry
