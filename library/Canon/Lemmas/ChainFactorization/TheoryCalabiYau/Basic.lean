/-
Sequences of intervals as objects of the category of open surfaces.
-/
import Canon.ChainFactorization.OpenCategory.Discs
import Canon.Lemmas.ChainFactorization.OpenPresentation.DiscCells

/-!
# Sequences of intervals in `O^d_Λ`

A sequence of intervals is an object of `O^d_Λ`, a permutation of intervals the surface of strips
of its identification, and a generating disc beside intervals the class of its cell.

* `relabelHom`, `permHom`, `appendHom`: these morphisms.
-/

universe u

noncomputable section

namespace ChainFactorization.TheoryCalabiYau

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u}

/-- The surface of strips of an identification, between open objects. -/
def relabelHom {X Y : Open K d L} (e : BoundaryIso X.obj.boundary Y.obj.boundary) : X ⟶ Y :=
  ObjectProperty.homMk (surfaceRelabel K d e)

/-- The strips of the identity identification are the identity. -/
theorem relabelHom_refl (X : Open K d L) : relabelHom (BoundaryIso.refl X.obj.boundary) = 𝟙 X :=
  InducedCategory.hom_ext surfaceRelabel_refl

/-- Composing strips composes the identifications. -/
theorem relabelHom_comp {X Y Z : Open K d L} (e : BoundaryIso X.obj.boundary Y.obj.boundary)
    (f : BoundaryIso Y.obj.boundary Z.obj.boundary) :
    relabelHom e ≫ relabelHom f = relabelHom (e.trans f) :=
  InducedCategory.hom_ext (glueChain_surfaceRelabel e f)

/-- The strips of an identification form a closed morphism of degree zero. -/
theorem closedDegZero_relabelHom {X Y : Open K d L}
    (e : BoundaryIso X.obj.boundary Y.obj.boundary) :
    closedDegZero (Open K d L) (relabelHom e) :=
  ⟨surfaceRelabel_mem e, InducedCategory.hom_ext (boundaryChain_surfaceRelabel e)⟩

/-- Strips beside strips are the strips of the union. -/
theorem tensorHom_relabelHom {X X' Y Y' : Open K d L}
    (e : BoundaryIso X.obj.boundary X'.obj.boundary)
    (f : BoundaryIso Y.obj.boundary Y'.obj.boundary) :
    tensorHom (relabelHom e) (relabelHom f) =
      relabelHom (X := tensorObj X Y) (Y := tensorObj X' Y') (e.union f) :=
  InducedCategory.hom_ext (unionChains_surfaceRelabel e f)

/-- Identifications of boundary objects without circles agree when they agree on intervals. -/
theorem boundaryIso_ext {α β : OpenClosedBoundary L} (hα : α.numClosed = 0) {e f : BoundaryIso α β}
    (h : ∀ o, (e.intervals o).val = (f.intervals o).val) : e = f :=
  BoundaryIso.ext_apply (fun c => absurd c.isLt (by omega)) h

/-- A permutation of intervals as a morphism. -/
def permHom {α β : List (L × L)} (σ : IntervalPerm α β) :
    (openObject α : Open K d L) ⟶ openObject β :=
  relabelHom σ.boundaryIso

/-- The identification of a union of sequences with their concatenation. -/
def appendHom (α β : List (L × L)) :
    tensorObj (openObject α : Open K d L) (openObject β) ⟶ openObject (α ++ β) :=
  relabelHom (X := tensorObj (openObject α : Open K d L) (openObject β)) (appendIso α β)

/-- A disc beside intervals has the degree of the disc. -/
theorem discHom_mem (g : Disc L) (α : List (L × L)) :
    (discHom g α : (openObject (α ++ g.source) : Open K d L) ⟶ _) ∈
      homDeg (openObject (α ++ g.source)) (openObject (α ++ g.target)) (g.deg d) := by
  have h := chainClass_mem (K := K) (d := d) (g.cellBeside α)
  rwa [g.degree_cellBeside] at h

end ChainFactorization.TheoryCalabiYau
