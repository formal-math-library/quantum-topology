/-
The topological category of finitary manifolds with its underlying sets.
-/
import Canon.FactorizationHomology.DiskOperad
import Canon.FactorizationHomology.SurfaceOperad
import Canon.HomologyTheories.Proofs.Model.Openness
import Canon.Other.Proofs.HigherCategory.Quasicategory.OverVertex

/-!
# The topological category of finitary manifolds

Finitary `n`-manifolds and their embeddings, with the compact-open topology on the sets of
embeddings and with the functor of underlying sets: the data from which an operadic nerve is
formed.

## Main definitions and results

* `HomologyTheories.MfldCat n`: the finitary `n`-manifolds, as objects of a topological category.
* `HomologyTheories.MfldCat.forget n`: the functor of underlying sets.
* `HomologyTheories.MfldCat.continuous_comp`: composition is continuous.
* `HomologyTheories.MfldCat.IsDiskUnion`: being homeomorphic to `Fin m × ℝ^n` for some `m`.
* `HomologyTheories.IsDiskVertex`: the vertices of `MfldOp n` all of whose members are disjoint
  unions of copies of `ℝ^n`.
* `HomologyTheories.fullSubcomplex_isDiskVertex`: these vertices span `DiskOp n`.
-/

universe u

open CategoryTheory Topology Simplicial FactorizationHomology

noncomputable section

namespace HomologyTheories

/-- The finitary manifolds of dimension `n`, as the objects of a category with a topology on
every set of morphisms. -/
def MfldCat (n : ℕ) : Type (u + 1) :=
  Mfld.{u} n

namespace MfldCat

variable {n : ℕ}

instance instCoeSort : CoeSort (MfldCat.{u} n) (Type u) :=
  ⟨fun M => M.1⟩

/-- The set of embeddings of a finitary manifold in another. -/
protected def Hom (M N : MfldCat.{u} n) : Type u :=
  {f : C(M, N) // IsEmbedding f}

/-- The category of finitary manifolds and embeddings. -/
instance instCategory : Category.{u} (MfldCat.{u} n) where
  Hom := MfldCat.Hom
  id M := ⟨ContinuousMap.id M, IsEmbedding.id⟩
  comp f g := ⟨g.1.comp f.1, g.2.comp f.2⟩

/-- The compact-open topology on the embeddings of one manifold in another. -/
instance instTopologicalSpaceHom (M N : MfldCat.{u} n) : TopologicalSpace (M ⟶ N) :=
  TopologicalSpace.induced Subtype.val ContinuousMap.compactOpen

/-- Two embeddings with the same values are equal. -/
@[ext]
theorem Hom.ext {M N : MfldCat.{u} n} {f g : M ⟶ N} (h : ∀ x, f.1 x = g.1 x) : f = g :=
  Subtype.ext (ContinuousMap.ext h)

/-- A composite of embeddings is computed pointwise. -/
@[simp]
theorem comp_apply {M N P : MfldCat.{u} n} (f : M ⟶ N) (g : N ⟶ P) (x : M) :
    (f ≫ g).1 x = g.1 (f.1 x) :=
  rfl

/-- The continuous map underlying an embedding depends continuously on the embedding. -/
theorem continuous_val (M N : MfldCat.{u} n) : Continuous fun f : M ⟶ N => f.1 :=
  continuous_induced_dom

/-- A family of embeddings is continuous exactly when its maps form a continuous family for the
compact-open topology. -/
theorem continuous_iff {T : Type*} [TopologicalSpace T] {M N : MfldCat.{u} n}
    {F : T → (M ⟶ N)} : Continuous F ↔ Continuous fun t => (F t).1 :=
  continuous_induced_rng

/-- A finitary manifold is locally compact. -/
instance locallyCompactSpace (M : MfldCat.{u} n) : LocallyCompactSpace M :=
  M.2.locallyCompactSpace

/-- A finitary manifold is Hausdorff. -/
instance t2Space (M : MfldCat.{u} n) : T2Space M :=
  M.2.1

/-- Composition of embeddings is continuous. -/
theorem continuous_comp (M N P : MfldCat.{u} n) :
    Continuous fun p : (M ⟶ N) × (N ⟶ P) => p.1 ≫ p.2 :=
  continuous_iff.2 (ContinuousMap.continuous_comp'.comp
    (((continuous_val M N).comp continuous_fst).prodMk ((continuous_val N P).comp continuous_snd)))

/-- The functor that sends a finitary manifold to its set of points. -/
def forget (n : ℕ) : MfldCat.{u} n ⥤ Type u where
  obj M := M
  map f := TypeCat.ofHom f.1

/-- The underlying map of an embedding is injective. -/
theorem injective_forget_map {M N : MfldCat.{u} n} (f : M ⟶ N) :
    Function.Injective ((forget n).map f) :=
  f.2.injective

/-- An embedding of finitary manifolds of the same dimension is an open embedding. -/
theorem Hom.isOpenEmbedding {M N : MfldCat.{u} n} (f : M ⟶ N) : IsOpenEmbedding f.1 :=
  isOpenEmbedding_of_isEmbedding M.2 N.2 f.2

/-- A continuous injection between finitary manifolds of the same dimension, as an embedding. -/
def homOfInjective {M N : MfldCat.{u} n} (f : C(M, N)) (hf : Function.Injective f) : M ⟶ N :=
  ⟨f, (HomologyTheories.isOpenEmbedding_of_injective M.2 N.2 f.continuous hf).isEmbedding⟩

/-- An embedding with image in that of another factors through it. -/
theorem exists_comp_eq_of_range_subset {D N M : MfldCat.{u} n} (g : N ⟶ M) (f : D ⟶ M)
    (h : Set.range f.1 ⊆ Set.range g.1) : ∃ j : D ⟶ N, j ≫ g = f := by
  choose j hj using fun x => h ⟨x, rfl⟩
  have hc : Continuous j := (g.2.isInducing.continuous_iff).2
    (f.1.continuous.congr fun x => (hj x).symm)
  refine ⟨homOfInjective ⟨j, hc⟩ fun x y e => f.2.injective ?_, Hom.ext hj⟩
  rw [← hj x, ← hj y]
  exact congrArg g.1 e

/-- The identity on objects from the category of finitary manifolds and embeddings of the
library to this one. -/
def ofMfld (n : ℕ) : Mfld.{u} n ⥤ MfldCat.{u} n where
  obj M := M
  map f := ⟨f.1, f.2⟩

/-- A finitary manifold is a disjoint union of disks when it is homeomorphic to `Fin m × ℝ^n`
for some `m`. -/
def IsDiskUnion (M : MfldCat.{u} n) : Prop :=
  ∃ m : ℕ, Nonempty ((M : Type u) ≃ₜ Fin m × EuclideanSpace ℝ (Fin n))

end MfldCat

/-- A vertex of `MfldOp n` all of whose members are disjoint unions of disks. -/
def IsDiskVertex (n : ℕ) (v : (MfldOp.{u} n) _⦋0⦌) : Prop :=
  ∀ i, MfldCat.IsDiskUnion ((MfldOp.family v).2 i)

/-- The part of `MfldOp n` on the vertices of disks is `DiskOp n`. -/
theorem fullSubcomplex_isDiskVertex (n : ℕ) :
    (MfldOp.{u} n).fullSubcomplex_o (IsDiskVertex n) = DiskOp n := by
  refine Subfunctor.ext (funext fun m => Set.ext fun σ => ⟨fun h v => ?_, fun h i => h _⟩)
  have e : v = SimplexCategory.const ⦋0⦌ m.unop (v.toOrderHom 0) := by
    ext k : 3
    exact congrArg v.toOrderHom (Subsingleton.elim (α := Fin 1) _ _)
  exact e ▸ h _

end HomologyTheories
