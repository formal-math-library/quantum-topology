import Canon.FactorizationHomology.FramedOperad

/-!
# Families of disjoint unions of cubes

Under disjoint union the disjoint unions of cubes and rectilinear embeddings form a symmetric
monoidal ∞-category, a part of `FrOp n`.  Symmetric monoidal functors out of it are the
algebras over the little cubes.

## Main definitions

* `FactorizationHomology.cubeFamilies n`, with `cubeFamilies.proj n`: this ∞-category.
* `FactorizationHomology.cubeEnvelope n`: the two together, the envelope of the little cubes.
-/

universe w

open CategoryTheory Simplicial InfinityCat

noncomputable section

namespace FactorizationHomology

variable {n : ℕ}

/-- The families of disjoint unions of cubes, with rectilinear embeddings: a simplicial set, the
rectilinear part of `FrOp n`, which is the homotopy coherent nerve of their category of
operators under disjoint union.  An object is a finite family of unions of cubes, since the
identity of a framed manifold is not rectilinear; an edge over a map of pointed sets `α`
consists, for every `j`, of rectilinear embeddings with disjoint images in the member `j` of the
unions that `α` sends to `j`, each with the path of diagonal matrices that it determines, and a
member that `α` sends to the base point is discarded.  With `cubeFamilies.proj n` it is the
symmetric monoidal envelope of the little cubes, `cubeEnvelope n`: over pointed finite sets it is
equivalent to the fibre product of Construction 2.2.4.1,
`FactorizationHomology.exists_isEquivalenceOver_cubeFamilies`.

See more: lurie-ha p.211
See more: lurie-ha p.759
Convention: the simplicial set Env(C)^⊗ of Construction 2.2.4.1 for the little cubes C, in the standard equivalent form of the category of operators of disjoint union on cubes: a family of m unions stands for (⟨l⟩, active ⟨l⟩ → ⟨m⟩), and each embedding carries the one path it determines; its map to N(Fin∗) is cubeFamilies.proj. -/
abbrev cubeFamilies (n : ℕ) : (FrOp.{w} n).Subcomplex :=
  FrOp.rectilinearPart n

/-- The structure map of the families of unions of cubes to the nerve of pointed finite sets,
which makes them a symmetric monoidal ∞-category: it sends a family to the pointed set that
indexes it and forgets the cubes.  It is the structure map of a symmetric monoidal ∞-category in the
sense of the source (`FactorizationHomology.isSymmetricMonoidal_cubeFamilies`).  By
`FactorizationHomology.exists_isEquivalenceOver_cubeFamilies` the envelope of the little cubes, with
evaluation at the end of an active map, is equivalent to it.

See more: lurie-ha p.212
Convention: the map of the symmetric monoidal envelope to pointed sets for the little cubes alone, their envelope being `cubeFamilies n`: there evaluation at the end of an active map is the index set of a family of unions. -/
abbrev cubeFamilies.proj (n : ℕ) : (cubeFamilies.{w} n : SSet.{w}) ⟶ NFin.{w} :=
  (cubeFamilies n).ι ≫ FrOp.proj n

/-- The symmetric monoidal envelope of the little `n`-cubes: the simplicial set of families of
unions of cubes with its map to the nerve of pointed finite sets.  A family over `⟨m⟩` stands
for an object `⟨l⟩` of the little cubes with an active map to `⟨m⟩`, the member `j` being the
union of the cubes over `j`; the tensor product is the disjoint union, and the underlying
∞-category, the part over `⟨1⟩`, is `CubeUnions n`.  Over pointed finite sets it is equivalent to
the fibre product that defines the envelope in the source,
`FactorizationHomology.exists_isEquivalenceOver_cubeFamilies`.

See more: standard textbooks
See more: lurie-ha p.759
See more: lurie-ha p.211
Convention: Env(E_n)^⊗ in the standard equivalent form of the category of operators of disjoint union on cubes: a family of m unions stands for (⟨l⟩, active ⟨l⟩ → ⟨m⟩), discards lie over non-active maps, and each embedding carries the one path it determines. -/
def cubeEnvelope (n : ℕ) : Σ X : SSet.{w}, (X ⟶ NFin.{w}) :=
  ⟨(cubeFamilies n : SSet.{w}), cubeFamilies.proj n⟩

/-- The unions of cubes are families of unions of cubes, with one member. -/
theorem cubeUnions_le_cubeFamilies : CubeUnions.{w} n ≤ cubeFamilies n :=
  inf_le_right

end FactorizationHomology
