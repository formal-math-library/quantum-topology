/-
Finitary topological manifolds: the manifolds glued from disks.
-/
import Canon.FactorizationHomology.CollarGluing
import Canon.FactorizationHomology.Manifold
import Canon.FactorizationHomology.SurfaceOperad
import Canon.InfinityCat.FullSubcomplex

/-!
# Manifolds glued from disks

A topological manifold of dimension `n` is finitary when finitely many collar-gluings build it
from disjoint unions of finitely many copies of `ℝ^n`.  The finitary manifolds and their
embeddings form a symmetric monoidal ∞-category under disjoint union, in which the disjoint
unions of finitely many copies of `ℝ^n` span a full subcategory.

## Main definitions

* `FurtherTheory.IsGluedManifold n M`: the space `M` is a finitary manifold of dimension `n`, one
  that is glued from disks.
* `FurtherTheory.GluedMfldOp n`: the symmetric monoidal ∞-category of finitary manifolds of
  dimension `n`.
* `FurtherTheory.GluedDiskOp n`: its full subcategory of disks.

The first of the two ∞-categories is made from the following topological category.

* `FurtherTheory.GluedMfld n`: the type of finitary manifolds of dimension `n`, with the category
  structure whose morphisms are the embeddings, and with the compact-open topology on the sets
  of embeddings.
-/

universe u

open CategoryTheory Topology FactorizationHomology

namespace FurtherTheory

/-- The space `M` is a *finitary* topological manifold of dimension `n`, that is, one that is
glued from disks: it can be obtained from disjoint unions of finitely many copies of `ℝ^n` by
finitely many collar-gluings.

* `disks`: a space homeomorphic to the disjoint union of `k` copies of `ℝ^n` is finitary, for
  every natural number `k`; for `k = 0` this is the empty space.
* `glue`: let `f : M → [-1, 1]` be a collar-gluing of an `n`-manifold `M`.  If the two pieces
  `f ⁻¹' [-1, 1)` and `f ⁻¹' (-1, 1]` are finitary, and so is the collar in which they overlap,
  the product of the level set `f ⁻¹' {0}` with the line, then `M` is finitary.

A finitary manifold is one that these two rules produce.

See more: ayala-francis-tanaka-stratified p.10
Convention: the basics are the spaces ℝ^n, the manifolds topological and without stratification or tangential structure; finite disjoint unions of basics, the empty one among them, are given from the start; a level set belongs when its product with the line does, which is an n-manifold. -/
inductive IsGluedManifold (n : ℕ) : (M : Type u) → [TopologicalSpace M] → Prop
  | disks {M : Type u} [TopologicalSpace M] (k : ℕ)
      (e : M ≃ₜ Fin k × EuclideanSpace ℝ (Fin n)) : IsGluedManifold n M
  | glue {M : Type u} [TopologicalSpace M] (f : C(M, ℝ)) (hf : IsCollarGluing n f)
      (left : IsGluedManifold n (f ⁻¹' Set.Ico (-1 : ℝ) 1))
      (right : IsGluedManifold n (f ⁻¹' Set.Ioc (-1 : ℝ) 1))
      (collar : IsGluedManifold n ((f ⁻¹' {(0 : ℝ)}) × ℝ)) : IsGluedManifold n M

/-- A finitary manifold is locally compact. -/
theorem IsGluedManifold.locallyCompactSpace {n : ℕ} {M : Type u} [TopologicalSpace M]
    (h : IsGluedManifold n M) : LocallyCompactSpace M := by
  cases h with
  | disks k e => exact e.isClosedEmbedding.locallyCompactSpace
  | glue f hf =>
    obtain ⟨-, -, ⟨_⟩⟩ := hf.1
    exact ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M

/-- The type of finitary manifolds of dimension `n`: the topological spaces of the universe `u`
that are finitary manifolds of dimension `n`. -/
def GluedMfld (n : ℕ) : Type (u + 1) :=
  {M : TopCat.{u} // IsGluedManifold n M}

namespace GluedMfld

variable {n : ℕ}

instance instCoeSort : CoeSort (GluedMfld.{u} n) (Type u) :=
  ⟨fun M => M.1⟩

/-- The category of finitary manifolds of dimension `n` and topological embeddings. -/
instance instCategory : Category.{u} (GluedMfld.{u} n) where
  Hom M N := Emb M N
  id M := Emb.id M
  comp f g := Emb.comp g f

/-- The set of embeddings of a finitary manifold in another carries the topology of the space of
embeddings, the compact-open topology. -/
instance instTopologicalSpaceHom (M N : GluedMfld.{u} n) : TopologicalSpace (M ⟶ N) :=
  (Emb M N).str

theorem continuous_val (M N : GluedMfld.{u} n) : Continuous fun f : M ⟶ N => f.1 :=
  continuous_induced_dom

/-- Composition of embeddings is continuous. -/
theorem continuous_comp (M N P : GluedMfld.{u} n) :
    Continuous fun p : (M ⟶ N) × (N ⟶ P) => p.1 ≫ p.2 :=
  have : LocallyCompactSpace N := N.2.locallyCompactSpace
  continuous_induced_rng.2 (ContinuousMap.continuous_comp'.comp
    (((continuous_val M N).comp continuous_fst).prodMk ((continuous_val N P).comp continuous_snd)))

/-- The functor that sends a finitary manifold to its set of points and an embedding to its
underlying map. -/
def forget (n : ℕ) : GluedMfld.{u} n ⥤ Type u where
  obj M := M
  map f := TypeCat.ofHom f.1

theorem injective_forget_map ⦃M N : GluedMfld.{u} n⦄ (f : M ⟶ N) :
    Function.Injective ((forget n).map f) :=
  f.2.injective

end GluedMfld

open Simplicial

noncomputable section

/-- The symmetric monoidal ∞-category `Mfld_n` of finitary topological manifolds of dimension `n`,
with disjoint union as tensor product: a simplicial set together with its map to the nerve of
pointed finite sets.

The simplicial set is the homotopy coherent nerve of the topological category of finite families
of finitary manifolds.  A vertex is a finite family `(M_i)_{i < k}`, which the map sends to the
pointed set `⟨k⟩`.  An edge from `(M_i)_{i < k}` to `(N_j)_{j < l}` is a map of pointed finite sets
`α : ⟨k⟩ → ⟨l⟩` together with an embedding `M_i → N_j` for every `i` with `α i = j`, such that the
embeddings in the same `N_j` have disjoint images; since embeddings of `n`-manifolds in
`n`-manifolds are open, this is an embedding of the disjoint union of the `M_i` with `α i = j` in
`N_j`.  The map sends the edge to `α`.  The spaces of embeddings carry the compact-open topology,
and the simplices of higher dimension record isotopies of embeddings, homotopies between
isotopies, and so on.

So the objects over `⟨1⟩` are the finitary manifolds, and the edges between them over the identity
are the embeddings.

See more: ayala-francis-tanaka-stratified p.10 ; ayala-francis-factorization-homology p.6 ; lurie-ha p.165
Convention: finitary manifolds are those built from disks by finitely many collar-gluings, as on the first page cited, not those with a finite good cover, as in Definition 2.1 on the second; no further structure on them; the ∞-category is the coherent nerve of the topological category of operators. -/
def GluedMfldOp (n : ℕ) : Σ X : SSet.{u + 1}, (X ⟶ InfinityCat.NFin.{u + 1}) :=
  ⟨InfinityCat.OperadicNerve (GluedMfld.forget.{u} n) GluedMfld.continuous_comp,
    InfinityCat.OperadicNerve.proj (GluedMfld.forget.{u} n) GluedMfld.continuous_comp⟩

/-- The symmetric monoidal ∞-category `Disk_n` of `n`-disks, as a simplicial subset of the
∞-category `Mfld_n` of finitary manifolds: the full simplicial subset spanned by the finite
families of manifolds each of whose members is homeomorphic to a disjoint union of finitely many
copies of `ℝ^n`, that is, to `Fin k × ℝ^n` for some natural number `k`, possibly `0`.  Its map to
the nerve of pointed finite sets is the restriction of that of `Mfld_n`.

See more: ayala-francis-factorization-homology p.9 ; ayala-francis-factorization-homology p.12
Convention: disks without further structure, B = BTop(n) in Definition 2.9; ℝ^n is `EuclideanSpace ℝ (Fin n)`. -/
def GluedDiskOp (n : ℕ) : (GluedMfldOp.{u} n).1.Subcomplex :=
  InfinityCat.fullSubcomplex (GluedMfldOp.{u} n).1
    {S | ∀ i, ∃ k : ℕ, Nonempty
      ((InfinityCat.OperadicNerve.family S).2 i ≃ₜ Fin k × EuclideanSpace ℝ (Fin n))}

end

end FurtherTheory
