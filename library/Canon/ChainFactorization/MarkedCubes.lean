/-
Framed disks with a framed linear subspace in the middle.
-/
import Canon.ChainFactorization.CubeNerve
import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.ChainFactorization.OperadicNerveFunctor
import Canon.Lemmas.ChainFactorization.SliceExtension
import Canon.Lemmas.FactorizationHomology.CubeFamiliesMonoidal

/-!
# Framed disks and pairs `ℝ^d ⊂ ℝ^n`

The open cube `(-1, 1)^n` stands for the framed disk `ℝ^n`.  A marked cube is the cube together
with its slice by the subspace of the first `d` coordinates, and stands for the pair `ℝ^d ⊂ ℝ^n`.
The symmetric monoidal ∞-category `Disk^fr_{d⊂n}` has as objects the finite disjoint unions of
cubes, some of them marked, and as morphisms the smooth open embeddings that carry the slices
into the slices and the rest into the rest, with homotopies of framings that stay compatible with
the subspace along the slices.

## Main definitions

* `ChainFactorization.MarkedCubes d n`: the objects, with their category and topology.
* `ChainFactorization.markedDiskOp d n`, `markedDiskOp.proj d n`: `Disk^fr_{d⊂n}` as a simplicial
  set over the nerve of pointed finite sets.
* `ChainFactorization.plainCubes d n`, `ChainFactorization.markedSlices h`: the maps to it from
  the unions of `n`-cubes and from the unions of `d`-cubes, whose algebras are the `E_n`- and
  the `E_d`-algebras.
-/

open CategoryTheory Topology Simplicial InfinityCat FactorizationHomology
open scoped unitInterval

noncomputable section

namespace ChainFactorization

/-- The subspace of `ℝ^n` spanned by the first `d` coordinates. -/
def axis (d n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∀ i : Fin n, d ≤ (i : ℕ) → x i = 0}

/-- A finite disjoint union of basic pieces of two kinds: the framed disk `ℝ^n`, presented by
the open cube with its standard framing, and the pair `ℝ^d ⊂ ℝ^n`, presented by the cube with
its slice by the first `d` coordinates.  It is given by the number of pieces and the kind of
each.  With the embeddings whose framings split along the submanifold, as in the source, these
unions give the same symmetric monoidal ∞-category
(`Supplements.SplitFramings.exists_isEquivalenceOver_splitFramings`).

See more: ayala-francis-tanaka-stratified p.44
Convention: the open cube stands for ℝ^n, with the same standard framing; the pieces are numbered, and a piece is marked exactly when it carries the submanifold. -/
structure MarkedCubes (d n : ℕ) : Type 1 where
  /-- The number of pieces. -/
  card : ℕ
  /-- Which pieces carry the subspace. -/
  marked : Fin card → Bool

namespace MarkedCubes

variable {d n : ℕ}

/-- The points of a union of pieces. -/
abbrev pts (a : MarkedCubes d n) : Type := Fin a.card × Cube n

/-- The distinguished submanifold: the slices of the marked pieces. -/
def submanifold (a : MarkedCubes d n) : Set a.pts :=
  {p | a.marked p.1 = true ∧ (p.2 : Fin n → ℝ) ∈ axis d n}

/-- A framed embedding of unions of cubes respects the submanifolds: exactly the points of the
submanifold of the source go to that of the target, and along it every stage of the homotopy of
framings carries the subspace `ℝ^d` into itself. -/
def IsMarkedEmbedding (a b : MarkedCubes d n)
    (e : Emb1 (Sum.inl a.card : Piece n) (Sum.inl b.card)) : Prop :=
  (∀ p : a.pts, e.map p ∈ b.submanifold ↔ p ∈ a.submanifold) ∧
    ∀ p ∈ a.submanifold, ∀ t : I,
      Set.MapsTo ((e.path (p, t) : GLn n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (axis d n) (axis d n)

theorem isMarkedEmbedding_id (a : MarkedCubes d n) : IsMarkedEmbedding a a (Emb1.id _) :=
  ⟨fun _ => Iff.rfl, fun _ _ _ _ h => h⟩

theorem IsMarkedEmbedding.comp {a b c : MarkedCubes d n}
    {e : Emb1 (Sum.inl a.card : Piece n) (Sum.inl b.card)}
    {e' : Emb1 (Sum.inl b.card : Piece n) (Sum.inl c.card)}
    (h : IsMarkedEmbedding a b e) (h' : IsMarkedEmbedding b c e') :
    IsMarkedEmbedding a c (e'.comp e) := by
  refine ⟨fun p => (h'.1 (e.map p)).trans (h.1 p), fun p hp t v hv => ?_⟩
  rw [Emb1.comp_path_apply]
  exact h'.2 (e.map p) ((h.1 p).2 hp) t (h.2 p hp t hv)

instance instCategory : Category.{0} (MarkedCubes d n) where
  Hom a b := {e : Emb1 (Sum.inl a.card : Piece n) (Sum.inl b.card) // IsMarkedEmbedding a b e}
  id a := ⟨Emb1.id _, isMarkedEmbedding_id a⟩
  comp f g := ⟨g.1.comp f.1, f.2.comp g.2⟩
  id_comp f := Subtype.ext (Emb1.comp_id f.1)
  comp_id f := Subtype.ext (Emb1.id_comp f.1)
  assoc f g h := Subtype.ext (Emb1.comp_assoc h.1 g.1 f.1).symm

instance instTopologicalSpaceHom (a b : MarkedCubes d n) : TopologicalSpace (a ⟶ b) :=
  inferInstanceAs (TopologicalSpace
    {e : Emb1 (Sum.inl a.card : Piece n) (Sum.inl b.card) // IsMarkedEmbedding a b e})

theorem continuous_comp (a b c : MarkedCubes d n) :
    Continuous fun p : (a ⟶ b) × (b ⟶ c) => p.1 ≫ p.2 :=
  Continuous.subtype_mk ((Emb1.continuous_comp _ _ _).comp
    ((continuous_subtype_val.comp continuous_snd).prodMk
      (continuous_subtype_val.comp continuous_fst))) _

variable (d n) in
/-- The underlying sets and maps. -/
def points : MarkedCubes d n ⥤ Type where
  obj a := a.pts
  map f := ↾fun p => f.1.map p
  map_id _ := rfl
  map_comp _ _ := rfl

end MarkedCubes

/-- The symmetric monoidal ∞-category `Disk^fr_{d⊂n}` under disjoint union, as its ∞-category of
operators.  An object over `⟨m⟩` is a family of `m` finite disjoint unions of disks `ℝ^n` and
pairs `ℝ^d ⊂ ℝ^n`; a morphism embeds the members sent to the same index disjointly, each by an
open embedding carrying submanifold into submanifold and complement into complement together
with a homotopy of framings compatible along the submanifold; the higher simplices carry
homotopies in these spaces of embeddings.  Asking the homotopies of framings to split along the
submanifold, so that they preserve `ℝ^(n-d)` too, gives an equivalent ∞-category
(`Supplements.SplitFramings.exists_isEquivalenceOver_splitFramings`).

See more: ayala-francis-tanaka-stratified p.44
See more: ayala-francis-tanaka-stratified p.16
Convention: embeddings are smooth, with a path of framings from the source's to the pulled-back one, composed pointwise; along ℝ^d it preserves ℝ^d ⊕ 0, the normal framing being the induced one on the quotient, homotopy equivalent to asking for a splitting; for d ≥ n marked pieces are wholly submanifold. -/
def markedDiskOp (d n : ℕ) : SSet.{1} :=
  OperadicNerve (MarkedCubes.points d n) MarkedCubes.continuous_comp

/-- The structure map of `Disk^fr_{d⊂n}` to the nerve of pointed finite sets: a family goes to
the pointed set that indexes it, so that disjoint union is the tensor product. It makes
`Disk^fr_{d⊂n}` a symmetric monoidal ∞-category:
`ChainFactorization.isSymmetricMonoidal_markedDiskOp`. The tensor product is the disjoint union, as
in the source: `ChainFactorization.isCoCartesianEdge_markedDiskOp`.

See more: ayala-francis-tanaka-stratified p.16
Convention: the objects and morphisms are those of `markedDiskOp`: finite families of unions of cubes, plain or marked, and smooth embeddings with paths of framings compatible along the submanifold. -/
def markedDiskOp.proj (d n : ℕ) : markedDiskOp d n ⟶ NFin.{1} :=
  OperadicNerve.proj _ _

/-! ### The unmarked pieces -/

variable (d n : ℕ)

/-- Unions of cubes as unions of unmarked pieces. -/
def plainFunctor : CubeObj n ⥤ MarkedCubes d n where
  obj a := ⟨a.down, fun _ => false⟩
  map f := ⟨f.1, fun _ => by simp [MarkedCubes.submanifold],
    fun _ hp => absurd hp.1 Bool.false_ne_true⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem keepsDisjoint_plainFunctor :
    KeepsDisjoint (CubeObj.points n) (MarkedCubes.points d n) (plainFunctor d n) :=
  ⟨fun _ h => h, fun _ _ h => h⟩

theorem continuous_plainFunctor_map (a b : CubeObj n) :
    Continuous fun f : a ⟶ b => (plainFunctor d n).map f :=
  continuous_subtype_val.subtype_mk _

/-- The map to `Disk^fr_{d⊂n}` from the unions of `n`-cubes and rectilinear embeddings, whose
symmetric monoidal functors to `V` are the `E_n`-algebras in `V`: a cube is the basic piece `ℝ^n`
and a rectilinear embedding keeps its path of diagonal matrices.  The map is an equivalence onto
`Disk^fr_n`, which is the full part of `Disk^fr_{d⊂n}` on the unions without a pair, with all framed
embeddings, and its algebras restrict to the `E_n`-algebras by an equivalence:
`Supplements.PlainDisks.exists_isEquivalenceOver_plainCubes`.

See more: ayala-francis-tanaka-stratified p.45
Convention: an E_n-algebra is a symmetric monoidal functor on unions of cubes and rectilinear embeddings. -/
def plainCubes : (cubeFamilies.{1} n : SSet.{1}) ⟶ markedDiskOp d n :=
  (cubesAsNerve n).hom ≫
    operadicNerveMap (keepsDisjoint_plainFunctor d n) (continuous_plainFunctor_map d n)

/-! ### The marked pieces -/

variable {d n}

open SliceExtension in
theorem mem_axis_cubeJoin_iff (z : Cube d) (y : Cube n) :
    (cubeJoin z y : Fin n → ℝ) ∈ axis d n ↔ (y : Fin n → ℝ) ∈ axis d n :=
  forall₂_congr fun i hi => by
    simp [cubeJoin, pad_apply, rest_apply, not_lt.2 hi]

open SliceExtension in
theorem isMarkedEmbedding_extendEmb (h : d ≤ n) {a b : CubeObj d} (f : a ⟶ b) :
    MarkedCubes.IsMarkedEmbedding (d := d) ⟨a.down, fun _ => true⟩ ⟨b.down, fun _ => true⟩
      (extendEmb h f) := by
  refine ⟨fun p => ?_, fun p _ t v hv i hi => ?_⟩
  · exact and_congr Iff.rfl (mem_axis_cubeJoin_iff _ p.2)
  · change (extendCLM h _ v : Fin n → ℝ) i = 0
    simp [extendCLM_apply, pad_apply, rest_apply, not_lt.2 hi, hv i hi]

/-- The functor from unions of `d`-cubes and rectilinear embeddings to unions of marked pieces:
a `d`-cube becomes the slice of an `n`-cube, and an embedding is extended by the identity in the
other coordinates, with the path of matrices extended by the identity.  It is continuous on each
space of maps (`ChainFactorization.continuous_sliceEmbedding_map`), and a homotopy equivalence to
the space of all framed embeddings of the marked pieces
(`FieldTheoryResults.DefectTriple.exists_homotopyEquiv_sliceEmbedding`).

See more: ayala-francis-tanaka-stratified p.45
Convention: the self-embeddings of the pair ℝ^d ⊂ ℝ^n that the E_d-structure of its value uses are represented by the product ones. -/
def sliceEmbedding (h : d ≤ n) : CubeObj d ⥤ MarkedCubes d n where
  obj a := ⟨a.down, fun _ => true⟩
  map f := ⟨SliceExtension.extendEmb h f, isMarkedEmbedding_extendEmb h f⟩
  map_id a := Subtype.ext (SliceExtension.extendEmb_id h a)
  map_comp f g := Subtype.ext (SliceExtension.extendEmb_comp h f g)

open SliceExtension in
theorem keepsDisjoint_sliceEmbedding (h : d ≤ n) :
    KeepsDisjoint (CubeObj.points d) (MarkedCubes.points d n) (sliceEmbedding h) := by
  refine ⟨fun f _ => (extendEmb h f).injective_map, fun {X X' Y} f g hfg => ?_⟩
  change Disjoint (Set.range (extendEmb h f).map) (Set.range (extendEmb h g).map)
  change Disjoint (Set.range f.1.map) (Set.range g.1.map) at hfg
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  refine Set.disjoint_left.1 hfg ⟨(p.1, cubeRestrict h p.2), rfl⟩
    ⟨(q.1, cubeRestrict h q.2), ?_⟩
  rw [extendEmb_map_apply, extendEmb_map_apply] at hq
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj hq
  have h₃ := congrArg (cubeRestrict h) h₂
  rw [cubeRestrict_cubeJoin, cubeRestrict_cubeJoin] at h₃
  exact Prod.ext h₁ h₃

theorem continuous_sliceEmbedding_map (h : d ≤ n) (a b : CubeObj d) :
    Continuous fun f : a ⟶ b => (sliceEmbedding h).map f :=
  (SliceExtension.continuous_extendEmb h a b).subtype_mk _

/-- The map to `Disk^fr_{d⊂n}` from the unions of `d`-cubes and rectilinear embeddings, whose
symmetric monoidal functors to `V` are the `E_d`-algebras in `V`: a `d`-cube is the slice of the
basic piece `ℝ^d ⊂ ℝ^n`, and a rectilinear embedding is extended by the identity of the other
coordinates, its path by the identity matrix.  Up to an equivalence of the algebras it is the
functor on the framed disks `ℝ^d`, with all framed embeddings, that takes products with `ℝ^(n-d)`
(`Supplements.SliceDisks.exists_isEquivalence_markedSlices`); it is an equivalence onto the full
part on the unions of pairs `ℝ^d ⊂ ℝ^n`
(`Supplements.MarkedSlices.exists_isEquivalenceOver_markedSlices`).

See more: ayala-francis-tanaka-stratified p.45
Convention: an E_d-algebra is a symmetric monoidal functor on unions of cubes and rectilinear embeddings. -/
def markedSlices (h : d ≤ n) : (cubeFamilies.{1} d : SSet.{1}) ⟶ markedDiskOp d n :=
  (cubesAsNerve d).hom ≫
    operadicNerveMap (keepsDisjoint_sliceEmbedding h) (continuous_sliceEmbedding_map h)

end ChainFactorization
