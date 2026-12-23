/-
Homotopies between maps into a nerve that come from natural transformations.
-/
import Canon.AlgebraicTopology.Quasicategory.Operad.Commutativity
import Canon.Lemmas.SSet.HomotopyEdge

/-!
# Homotopies of natural transformations

A natural transformation between functors into `D` gives a homotopy between maps into the nerve of
`D`.  Its component at a vertex is the edge of the transformation at the corresponding object.

## Main definitions and results

* `ComplementaryLemmas.NerveMonoidal.natHomotopy`: the homotopy.
* `ComplementaryLemmas.NerveMonoidal.natHomotopy_component`: its components.
* `ComplementaryLemmas.NerveMonoidal.natHomotopy_componentwiseInvertible`: they are invertible for a
  natural isomorphism.
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

namespace ComplementaryLemmas.NerveMonoidal

variable {J D : Type u} [Category.{v} J] [Category.{v} D] {F G : J ⥤ D}
  {X : SSet.{max u v}} {f g : X ⟶ nerve D}

/-- The homotopy of a natural transformation `α : F ⟶ G`, for maps `f`, `g` to the nerve that are
`F` and `G` along a map `p` to the nerve of the source. -/
noncomputable def natHomotopy (p : X ⟶ nerve J) (α : F ⟶ G) (hf : p ≫ nerveMap F = f)
    (hg : p ≫ nerveMap G = g) : Homotopy f g where
  h := p ▷ Δ[1] ≫ HigherCat.nerveHomotopyMap α
  h₀ := by
    rw [← hf, ← HigherCat.nerveHomotopyMap_ι₀ α]
    rfl
  h₁ := by
    rw [← hg, ← HigherCat.nerveHomotopyMap_ι₁ α]
    rfl
  rel := by
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

/-- The component of the homotopy of a natural transformation is its edge. -/
theorem natHomotopy_component (p : X ⟶ nerve J) (α : F ⟶ G) (hf : p ≫ nerveMap F = f)
    (hg : p ≫ nerveMap G = g) (x : X _⦋0⦌) :
    ((natHomotopy p α hf hg).component x).edge =
      ComposableArrows.mk₁ (α.app (nerveEquiv (p.app _ x))) := by
  refine Eq.trans ?_ (HigherCat.nerveHomotopy_h_zero α (p.app _ x))
  refine (Homotopy.h_zero_apply (natHomotopy p α hf hg) x).trans
    (Eq.trans ?_ (Homotopy.h_zero_apply (HigherCat.nerveHomotopy α) (p.app _ x)).symm)
  change (HigherCat.nerveHomotopyMap α).app (op ⦋1⦌) (p.app _ (X.σ 0 x), stdSimplex.objMk₁ 1) = _
  rw [← σ_naturality_apply p 0 x]
  rfl

/-- The homotopy of a natural isomorphism is invertible. -/
theorem natHomotopy_componentwiseInvertible (p : X ⟶ nerve J) (α : F ≅ G)
    (hf : p ≫ nerveMap F = f) (hg : p ≫ nerveMap G = g) :
    (natHomotopy p α.hom hf hg).ComponentwiseInvertible := fun x => by
  refine (nerve.nonempty_invStruct_iff _).2 ?_
  rw [natHomotopy_component]
  exact inferInstanceAs (IsIso (α.hom.app _))

end ComplementaryLemmas.NerveMonoidal
