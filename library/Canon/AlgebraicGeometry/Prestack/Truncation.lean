import Canon.AlgebraicGeometry.Prestack.Scheme
import Canon.AlgebraicGeometry.Prestack.QuasiCoherent
import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
import Mathlib.CategoryTheory.Localization.Bousfield
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Homotopy.HomotopyGroup


universe w u

open CategoryTheory Opposite Topology

namespace AlgebraicGeometry

namespace ConnectiveCommAlgebraModel

variable {k : Type u} [Field k] (M : ConnectiveCommAlgebraModel k)

abbrev CoconnectivePrestack (n : ℕ) : Type (u + 1) := M.Coconn n ⥤ Type u

def restrictCoconnective (n : ℕ) : (M.Alg ⥤ Type u) ⥤ M.CoconnectivePrestack n :=
  (Functor.whiskeringLeft _ _ _).obj (M.ι n)

noncomputable def truncation (n : ℕ) (Y : M.Alg ⥤ Type u)
    [(M.ι n).HasPointwiseLeftKanExtension (M.ι n ⋙ Y)] : M.Alg ⥤ Type u :=
  (M.ι n).leftKanExtension (M.ι n ⋙ Y)

noncomputable def truncationCounit (n : ℕ) (Y : M.Alg ⥤ Type u)
    [(M.ι n).HasPointwiseLeftKanExtension (M.ι n ⋙ Y)] : M.truncation n Y ⟶ Y :=
  ((M.ι n).leftKanExtension _).descOfIsLeftKanExtension ((M.ι n).leftKanExtensionUnit _) Y (𝟙 _)

def IsCoconnectiveStack (n : ℕ) (Y : M.Alg ⥤ Type u) : Prop :=
  M.IsStack Y ∧ ∀ Z : M.Alg ⥤ Type u, M.IsStack Z →
    Function.Bijective fun f : Y ⟶ Z => (M.restrictCoconnective n).map f

abbrev IsClassicalStack (Y : M.Alg ⥤ Type u) : Prop := M.IsCoconnectiveStack 0 Y

def IsCoconnectiveStackLocallyFiniteType (n : ℕ) (Y : M.Alg ⥤ Type u) : Prop :=
  M.IsCoconnectiveStack n Y ∧ M.IsLocallyFiniteTypeTruncation n Y

def IsTruncatedPrestack (n k : ℕ) (Y : M.Coconn n ⥤ TopCat.{u}) : Prop :=
  ∀ (B : M.Coconn n) (m : ℕ), k < m → ∀ y : Y.obj B, Subsingleton (π_ m (Y.obj B) y)

abbrev etaleEquivalence : MorphismProperty (M.Alg ⥤ Type u) :=
  ObjectProperty.isLocal M.IsStack

end ConnectiveCommAlgebraModel

end AlgebraicGeometry
