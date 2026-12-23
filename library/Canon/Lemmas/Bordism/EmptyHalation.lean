import Canon.Geometry.Manifold.Bordism.Haloed
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The empty haloed manifold
-/

open CategoryTheory Set Topology Manifold Module TopologicalSpace SmoothManifoldCat
open scoped ContDiff

noncomputable section

namespace HaloedBordism.EmptyBordism

/-- A map out of an empty manifold is a smooth embedding. -/
theorem isSmoothEmbedding_of_isEmpty {X Y : SmoothManifoldCat} [IsEmpty X.M] (f : X.M → Y.M) :
    IsSmoothEmbedding X.I Y.I ∞ f :=
  ⟨⟨PUnit, inferInstance, inferInstance, isEmptyElim⟩,
    ⟨⟨Subsingleton.elim _ _⟩, Function.injective_of_subsingleton f⟩⟩

/-- The empty manifold modelled on `ℝᵈ`. -/
abbrev emptyCat (d : ℕ) : SmoothManifoldCat where
  E := EuclideanSpace ℝ (Fin d)
  H := EuclideanSpace ℝ (Fin d)
  I := 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
  M := Empty
  chartedSpace := ChartedSpace.empty _ _

/-- The empty embedding. -/
def emptyEmb (X Y : SmoothManifoldCat) [IsEmpty X.M] : InteriorEmbedding X Y :=
  ⟨isEmptyElim, isSmoothEmbedding_of_isEmpty _, fun _ ⟨x, _⟩ => isEmptyElim x⟩

/-- The empty cooriented halation of dimension `k`, in `ℝᵏ`. -/
def emptyHalation (X : SmoothManifoldCat) [IsEmpty X.M] (k : ℕ) : X.CoorientedHalation k where
  Y :=
    { E := EuclideanSpace ℝ (Fin k)
      H := EuclideanSpace ℝ (Fin k)
      I := 𝓘(ℝ, EuclideanSpace ℝ (Fin k))
      M := EuclideanSpace ℝ (Fin k) }
  emb := emptyEmb _ _
  dim_eq := finrank_euclideanSpace_fin
  coorientation := ⟨isEmptyElim, isEmptyElim⟩

/-- The germ of a halation of an empty manifold on the empty neighbourhood. -/
def emptyGerm {X : SmoothManifoldCat} [IsEmpty X.M] {k : ℕ} (h : X.CoorientedHalation k)
    (Y : SmoothManifoldCat) (f : X.M → Y.M) : h.Germ Y f where
  nbhd := ⟨⊥, fun _ ⟨x, _⟩ => isEmptyElim x, fun _ hy => hy.elim⟩
  toEmb :=
    have : IsEmpty (⊥ : Opens h.Y.M) := ⟨fun y => y.2.elim⟩
    @emptyEmb (h.Y.ofOpens ⊥) Y this
  apply_emb := isEmptyElim

/-- The empty halo. -/
def emptyHaloPair (X : SmoothManifoldCat) [IsEmpty X.M] (n : ℕ) : X.HaloPair n :=
  ⟨emptyHalation X (n + 1), emptyHalation X (n + 2), emptyGerm _ _ _⟩

/-- The empty haloed manifold of dimension `n`. -/
def emptyHaloed (n : ℕ) : HaloedObject n where
  X := emptyCat n
  finrank_eq := finrank_euclideanSpace_fin
  compactSpace := inferInstanceAs (CompactSpace Empty)
  boundaryless := inferInstance
  halo := emptyHaloPair (emptyCat n) n

end HaloedBordism.EmptyBordism
