/-
The open disks in a finitary manifold as a diagram of manifolds.
-/
import Canon.HomologyTheories.Proofs.Descent.OpensDiagram
import Canon.HomologyTheories.Proofs.Line.Disks

/-!
# The open disks in a manifold

The open subsets of a finitary manifold that are homeomorphic to disjoint unions of finitely many
Euclidean spaces form an ordered set.  With the manifold added as greatest element, they make a
strict diagram of manifolds and inclusions: the restriction to them of the diagram of all
finitary open subsets.

## Main definitions and results

* `HomologyTheories.DiscOpens`
* `HomologyTheories.discsFunctor`, `HomologyTheories.discsFunctor_map_top`
* `HomologyTheories.discArrow`, `HomologyTheories.discsFunctor_map_comp_discArrow`
-/

universe u

open CategoryTheory TopologicalSpace Topology FactorizationHomology

noncomputable section

namespace HomologyTheories

variable {n : ℕ}

/-- The open subsets of a manifold that are disjoint unions of finitely many Euclidean spaces. -/
abbrev DiscOpens (M : Mfld.{u} n) : Type (u + 1) :=
  ULift.{u + 1} {V : Opens M // IsDiskOpen V}

variable (M : Mfld.{u} n)

/-- An open disk among the finitary open subsets. -/
def discsToFinitary : DiscOpens M →o ULift.{u + 1} (FinitaryOpens M) where
  toFun V := ⟨⟨V.down.1, V.down.2.elim fun _ hm =>
    hm.elim fun e => isFinitaryManifold_of_homeomorph_fin_prod e⟩⟩
  monotone' _ _ h := h

/-- The open disks followed by the manifold, among the finitary open subsets followed by it. -/
abbrev discsToOver : WithTop (DiscOpens M) ⥤ OpensOver M :=
  (discsToFinitary M).monotone.withTop_map.functor

/-- The open disks followed by the manifold as a diagram of manifolds and inclusions. -/
def discsFunctor : WithTop (DiscOpens M) ⥤ Mfld.{u} n :=
  discsToOver M ⋙ opensFunctor M

variable {M}

/-- An open disk of a manifold, as a manifold: the open subspace. -/
abbrev discMfld (V : DiscOpens M) : Mfld.{u} n :=
  (discsFunctor M).obj V

/-- An open disk is homeomorphic to a disjoint union of finitely many Euclidean spaces. -/
theorem exists_homeomorph_discMfld (V : DiscOpens M) :
    ∃ m : ℕ, Nonempty (discMfld V ≃ₜ Fin m × EuclideanSpace ℝ (Fin n)) :=
  V.down.2

variable (M) in
/-- The embedding in the manifold of the manifold at an open disk or at the greatest element. -/
def discArrow (a : WithTop (DiscOpens M)) : (discsFunctor M).obj a ⟶ M :=
  opensHom (le_top : (discsToOver M).obj a ≤ ⊤)

/-- The inclusion of an open disk. -/
abbrev discHom (V : DiscOpens M) : discMfld V ⟶ M :=
  discArrow M V

/-- The image of the inclusion of an open disk is the open disk. -/
theorem range_discHom (V : DiscOpens M) : Set.range (discHom V).1 = (V.down.1 : Set M) :=
  Subtype.range_val

variable (M)

/-- The maps of the diagram commute with the embeddings in the manifold. -/
theorem discsFunctor_map_comp_discArrow {a b : WithTop (DiscOpens M)} (f : a ⟶ b) :
    (discsFunctor M).map f ≫ discArrow M b = discArrow M a :=
  opensHom_comp _ _

/-- The maps of the diagram to the manifold are the inclusions. -/
theorem discsFunctor_map_top (a : WithTop (DiscOpens M)) :
    (discsFunctor M).map (homOfLE le_top : a ⟶ ⊤) = discArrow M a :=
  rfl

end HomologyTheories

end
