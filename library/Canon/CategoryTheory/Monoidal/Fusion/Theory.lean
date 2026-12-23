import Canon.CategoryTheory.Monoidal.Fusion.Anyon.Basic
import Canon.AlgebraicTopology.TQFT.Invertible.HermitianLine
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.CategoryTheory.GradedObject
import Mathlib.GroupTheory.GroupExtension.Defs
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic

noncomputable section

universe w v u
open CategoryTheory MonoidalCategory

namespace CategoryTheory

abbrev FusionTheoryCategory (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [Limits.HasZeroMorphisms C] :=
  InducedCategory C fun l : List (SimpleClass C) => tensorList (l.map fun a => a.1.out)

structure Functor.IsUnitary {C D : Type*} [Category C] [Preadditive C] [CategoryTheory.Linear ℂ C]
    [DaggerCategory C] [Category D] [Preadditive D] [CategoryTheory.Linear ℂ D] [DaggerCategory D]
    (F : C ⥤ D) : Prop where
  map_add {X Y : C} (f g : X ⟶ Y) : F.map (f + g) = F.map f + F.map g
  map_smul {X Y : C} (c : ℂ) (f : X ⟶ Y) : F.map (c • f) = c • F.map f
  map_dagger {X Y : C} (f : X ⟶ Y) : F.map f† = (F.map f)†

/-- The action of a group `G` of symmetries on the set `M` of superselection sectors of a
two-dimensional many-body system. The symmetries permute the sectors. The operators that realise on a
sector `a` the symmetries fixing it are known up to phases, which lie in the abelian group `Γ`: they
form a central extension by `Γ` of the stabiliser of `a`. A symmetry that carries `a` to another
sector carries the operators on `a` to the operators on that one.

See more: standard textbooks
Convention: where no sector is moved, the source has a central extension of `G` at each sector; elsewhere it is one of the stabiliser of the sector, and exchanged sectors have matching ones. The phases lie in a given `Γ`, the circle or a part of it; extensions split over `Γ`. -/
structure SectorSymmetry (G M Γ : Type u) [Group G] [CommGroup Γ] where
  /-- The permutation of the sectors by each symmetry. -/
  perm : G →* Equiv.Perm M
  /-- The operators on the sector `a` that realise a symmetry fixing `a`. -/
  SectorGroup : M → Type u
  [group : ∀ a, Group (SectorGroup a)]
  /-- Each symmetry fixing `a` is realised on `a`, uniquely up to a phase. -/
  extension : ∀ a, GroupExtension Γ (SectorGroup a)
    ((MulAction.stabilizer (Equiv.Perm M) a).comap perm)
  /-- Phases commute with all operators. -/
  central (a : M) (n : Γ) (e : SectorGroup a) :
    (extension a).inl n * e = e * (extension a).inl n
  /-- Conjugation by a symmetry `g` carries the operators on `a` to those on the sector `perm g a`,
  and changes no phase. -/
  exists_conj (g : G) (a : M) : ∃ c : SectorGroup a ≃* SectorGroup (perm g a),
    (∀ n, c ((extension a).inl n) = (extension (perm g a)).inl n) ∧
      ∀ e, ((extension (perm g a)).rightHom (c e) : G) = g * (extension a).rightHom e * g⁻¹
attribute [instance] SectorSymmetry.group

/-- A symmetry is weakly broken if its action on the superselection sectors is not trivial: it moves
a sector, or on some sector its operators cannot be chosen to multiply as the symmetries do. -/
def SectorSymmetry.IsWeaklyBroken {G M Γ : Type u} [Group G] [CommGroup Γ]
    (S : SectorSymmetry G M Γ) : Prop :=
  S.perm ≠ 1 ∨ ∃ a, IsEmpty (S.extension a).Splitting

end CategoryTheory
