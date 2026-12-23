import Canon.Lemmas.Manifold.SmoothCompactOpen
import Canon.FactorizationHomology.SurfaceOperad
import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.FactorizationHomology.SurfaceHomology

/-!
# Framed `E_n`-algebras and their factorization homology

The oriented `n`-manifolds, the spaces `Emb^or(M, N)` of their orientation-preserving embeddings
and disjoint union form a symmetric monoidal ∞-category. It is presented, as in Lurie's *Higher
Algebra*, by a map to the nerve of pointed finite sets: the operadic nerve of the topological
category of oriented manifolds.

* `OrientedMfld.mfldOp n`: the symmetric monoidal ∞-category of oriented `n`-manifolds.
* `OrientedMfld.discOp n`: its full symmetric monoidal subcategory of the disjoint unions of
  finitely many copies of `ℝⁿ`.
* `OrientedMfld.IsFramedEnAlgebra n q A`: `A` is a framed `E_n`-algebra in `q`.
* `OrientedMfld.IsFramedEnAlgebra.underlying`: the value `E = A(ℝⁿ)` of such an algebra.
* `OrientedMfld.IsFactorizationHomology n q A F`: the functor `F` on oriented `n`-manifolds is
  `Σ ↦ ∫_Σ E`, a left Kan extension of `A` along the inclusion of discs.
-/

open CategoryTheory Simplicial

noncomputable section

namespace OrientedMfld

variable (n : ℕ)

/-- The symmetric monoidal ∞-category `Mfld_n^{or,t}` of oriented `n`-manifolds, with the disjoint
union as its product: a simplicial set with its map to the nerve of pointed finite sets. A
vertex is a finite family of oriented manifolds, an edge sends members to members by
orientation-preserving embeddings with disjoint images, and the higher simplices carry the
isotopies and their homotopies. The fibre over `⟨1⟩` is the ∞-category whose mapping spaces are
the spaces `Emb^or(M, N)` with the smooth compact-open topology.

See more: cooke-excision-skein-categories p.22; cooke-excision-skein-categories p.22
Convention: a symmetric monoidal ∞-category is a coCartesian fibration over the nerve of pointed finite sets; here it is the operadic nerve of the topological category of oriented manifolds, and its fibre over ⟨1⟩ is the ∞-category itself. -/
def mfldOp : Σ X : SSet.{1}, X ⟶ InfinityCat.NFin.{1} :=
  ⟨InfinityCat.OperadicNerve (points n) continuous_comp,
    InfinityCat.OperadicNerve.proj (points n) continuous_comp⟩

variable {n} in
/-- The object of `mfldOp n` over `⟨1⟩` that an oriented manifold is: its one-member family. -/
def mfldVertex (M : OrientedMfld n) :
    (InfinityCat.underlying (mfldOp n).2 : SSet.{1}) _⦋0⦌ :=
  ⟨InfinityCat.OperadicNerve.pt (points n) continuous_comp M,
    (InfinityCat.vertex_mem_fibre_iff _ _ _).2 (InfinityCat.OperadicNerve.proj_pt _ _ M)⟩

/-- The category of discs `Disc_n^{or}` with the disjoint union, as a symmetric monoidal
∞-category: the full simplicial subset of `mfldOp n` on the families each member of which is a
disjoint union of finitely many, possibly zero, copies of the oriented `ℝⁿ`.

See more: cooke-excision-skein-categories p.22 -/
def discOp : (mfldOp n).1.Subcomplex :=
  InfinityCat.fullSubcomplex (mfldOp n).1
    {S | ∀ i, IsDiscUnion ((InfinityCat.OperadicNerve.family S).2 i)}

theorem mfldVertex_euclidean_mem :
    (mfldVertex (euclidean n)).1 ∈ (discOp n).obj (Opposite.op ⦋0⦌) :=
  (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 fun _ =>
    ⟨1, fun _ => 𝟙 (euclidean n), fun i j h => (h (Subsingleton.elim i j)).elim,
      Set.eq_univ_of_forall fun y => Set.mem_iUnion.2 ⟨0, y, rfl⟩⟩

variable {V : SSet.{1}} (q : V ⟶ InfinityCat.NFin.{1})

/-- The map `A` from the discs to `V` is a *framed `E_n`-algebra* in `q : V ⟶ N(Fin_*)`: the map
`q` is a symmetric monoidal ∞-category and `A` is a symmetric monoidal functor from the category
of oriented discs to it.

See more: cooke-excision-skein-categories p.22; entries p.8048 ; cooke-excision-skein-categories p.22
Convention: C^⊗ is presented by its map to N(Fin_*), as a coCartesian fibration, and a symmetric monoidal functor is a map over N(Fin_*) that keeps coCartesian edges; the relation is false when q is not symmetric monoidal. -/
def IsFramedEnAlgebra (A : (discOp n : SSet.{1}) ⟶ V) : Prop :=
  InfinityCat.IsSymmetricMonoidal q ∧
    InfinityCat.IsSymMonFunctor ((discOp n).ι ≫ (mfldOp n).2) q A

variable {n q} in
/-- The object `E = A(ℝⁿ)` of the underlying ∞-category of `q` that a framed `E_n`-algebra `A`
has as its value at one disc, and by whose name the algebra itself goes. -/
def IsFramedEnAlgebra.underlying {A : (discOp n : SSet.{1}) ⟶ V}
    (h : IsFramedEnAlgebra n q A) : (InfinityCat.underlying q : SSet.{1}) _⦋0⦌ :=
  ⟨A.app _ ⟨(mfldVertex (euclidean n)).1, mfldVertex_euclidean_mem n⟩,
    (InfinityCat.vertex_mem_fibre_iff _ _ _).2 ((congrArg
      (fun φ : (discOp n : SSet.{1}) ⟶ InfinityCat.NFin.{1} =>
        φ.app (Opposite.op ⦋0⦌) ⟨(mfldVertex (euclidean n)).1, mfldVertex_euclidean_mem n⟩)
      h.2.1).trans ((InfinityCat.vertex_mem_fibre_iff _ _ _).1 (mfldVertex (euclidean n)).2))⟩

/-- The functor `F` from oriented `n`-manifolds to the underlying ∞-category of `q` is the
*factorization homology* `Σ ↦ ∫_Σ E` of the framed `E_n`-algebra `A`: it is a left Kan extension
of `A` along the inclusion `I` of discs in manifolds. So `F` is `A` on discs, and for every
oriented manifold `Σ` the maps that `F` gives to the embeddings of discs in `Σ` make `F(Σ)` a
colimit of the diagram that sends such a disc to its value under `A`.

See more: cooke-excision-skein-categories p.22; cooke-excision-skein-categories p.22
Convention: a left Kan extension is unique only up to equivalence, so factorization homology is a relation between A and F, false unless A is a framed E_n-algebra; it is stated for every symmetric monoidal target, ⊗-presentability being what makes such an F exist. -/
def IsFactorizationHomology (A : (discOp n : SSet.{1}) ⟶ V)
    (F : (InfinityCat.underlying (mfldOp n).2 : SSet.{1}) ⟶
      (InfinityCat.underlying q : SSet.{1})) : Prop :=
  IsFramedEnAlgebra n q A ∧
    ((discOp n).preimage (InfinityCat.underlying (mfldOp n).2).ι).ι ≫ F ≫
        (InfinityCat.underlying q).ι = (discOp n).fromPreimage _ ≫ A ∧
    ∀ M : OrientedMfld n,
      InfinityCat.IsColimitCocone
        (InfinityCat.subcomplexOverCocone (mfldOp n).2 (discOp n) (mfldVertex M) ≫ F)
        (F.app _ (mfldVertex M))

end OrientedMfld
