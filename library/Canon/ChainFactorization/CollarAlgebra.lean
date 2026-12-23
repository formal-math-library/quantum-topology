/-
The framed manifold ℝ^n ∖ ℝ^d as an E_{d+1}-algebra, and factorization homology as a functor.
-/
import Canon.ChainFactorization.CubeNerve
import Canon.FactorizationHomology.FramedOperad
import Canon.FurtherTheory.OverLink
import Canon.InfinityCat.Adjunction
import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.ChainFactorization.CollarUnion
import Canon.Lemmas.ChainFactorization.CubeUnions
import Canon.Lemmas.ChainFactorization.CubesAsNerve
import Canon.Lemmas.ChainFactorization.FramedDisks
import Canon.Lemmas.FurtherTheory.LinkManifold.Monoidal
import Canon.Lemmas.InfinityCat.CoherentAdjunction

/-!
# Collars of `ℝ^d` and factorization homology as a functor of the algebra

The framed manifold `ℝ^n ∖ ℝ^d ≅ S^(k-1) × ℝ^(d+1)`, `k = n - d`, carries embeddings of disks
in the factor `ℝ^(d+1)`, over the link `S^(k-1)`.  They give a symmetric monoidal functor from the
unions of `(d + 1)`-cubes to the framed `n`-manifolds over the link, along which the factorization
homology of an `E_n`-algebra restricts to an `E_(d+1)`-algebra.

## Main definitions

* `ChainFactorization.collarCubesOverLink h`: this symmetric monoidal functor.
* `ChainFactorization.collarCubes h`: the same functor without the maps to the link.
* `ChainFactorization.IsRestrictionAlong`: restriction of symmetric monoidal functors along a map.
* `ChainFactorization.IsFactorizationHomology q G`: the functor `G` from `E_n`-algebras to
  symmetric monoidal functors of framed manifolds is left adjoint to restriction to framed disks.
-/

open CategoryTheory Simplicial MonoidalCategory InfinityCat FactorizationHomology
open FurtherTheory RefinedNotions

noncomputable section

namespace ChainFactorization

variable {d n : ℕ}

/-- The collar over `k` cubes as a framed manifold over the link: its map to the link is the
direction from `ℝ^d`. -/
def collarOverLink (h : d ≤ n) (k : ℕ) : LinkManifold d n :=
  .of (Sum.inr (collar h k)) ⟨fun p => ⟨Collar.direction d (Collar.val h k p), fun i hi => by
    rw [← Collar.rest_direction, SliceExtension.rest_apply, if_pos hi], by
      simpa only [Collar.normalInner, Collar.rest_direction, ← sq] using
        Collar.normalInner_direction (Collar.rest_val_ne_zero p)⟩,
    ((Real.continuous_exp.comp Collar.continuous_logRadius_val.neg).smul
      ((SliceExtension.rest d n).continuous.comp Collar.continuous_val)).subtype_mk _⟩

/-- The embeddings that cubes induce on collars commute with the maps to the link. -/
theorem toLink_collarEmbedding (h : d ≤ n) {k l : ℕ}
    (e : Emb1 (Sum.inl k : Piece (d + 1)) (Sum.inl l)) (p : (collar h k).support) :
    (collarOverLink h l).toLink ((collarEmbedding h e).map p) = (collarOverLink h k).toLink p :=
  Subtype.ext (Collar.direction_place _ (Collar.rest_val_ne_zero p))

/-- The passage from unions of cubes to their collars over the link.  The homotopies of maps to the
link are constant. -/
def collarFunctor (h : d ≤ n) : CubeObj (d + 1) ⥤ LinkManifold d n where
  obj c := collarOverLink h c.down
  map f := .ofStrict (collarEmbedding h f.1) (toLink_collarEmbedding h f.1)
  map_id c := LinkManifold.Hom.ext (Collar.emb_id _) rfl rfl
  map_comp {a b c} f g := by
    refine Eq.trans ?_ (LinkManifold.Hom.ofStrict_comp (M := collarOverLink h a.down)
      (N := collarOverLink h b.down) (P := collarOverLink h c.down) _ _ _ _).symm
    exact LinkManifold.Hom.ext (Collar.emb_comp g.1 f.1) rfl rfl

/-- The passage to collars keeps disjointness. -/
theorem keepsDisjoint_collarFunctor (h : d ≤ n) :
    KeepsDisjoint (CubeObj.points (d + 1)) (LinkManifold.points d n) (collarFunctor h) :=
  ⟨fun f _ => (collarEmbedding h f.1).injective_map, fun _ _ => Collar.disjoint_range_emb⟩

/-- The passage to collars is continuous on embeddings. -/
theorem continuous_collarFunctor_map (h : d ≤ n) (a b : CubeObj (d + 1)) :
    Continuous fun f : a ⟶ b => (collarFunctor h).map f :=
  ((Collar.continuous_emb_val h a b).prodMk continuous_const).subtype_mk _

/-- The collars over the members of a family of unions of cubes. -/
def collarFamily (h : d ≤ n) (X : CubeObj.Families (d + 1)) : LinkManifold.Families d n :=
  ⟨X.1, fun i => (collarFunctor h).obj (X.2 i)⟩

/-- The action of a morphism of families on the collars. -/
def collarFamilyMap (h : d ≤ n) {X Y : CubeObj.Families (d + 1)} (F : X ⟶ Y) :
    collarFamily h X ⟶ collarFamily h Y :=
  ⟨fun i => Sum.map id (Sigma.map id fun _ => (collarFunctor h).map) (F.1 i),
    ((familyFunctor (keepsDisjoint_collarFunctor h)).map F).2⟩

/-- The simplicial functor from families of unions of cubes to families of collars over the link. -/
def collarFamilies (h : d ≤ n) :
    EnrichedFunctor SSet.{0} (CubeObj.Families (d + 1)) (LinkManifold.Families d n) where
  obj := collarFamily h
  map X Y := TopCat.toSSet.map (TopCat.ofHom ⟨collarFamilyMap h, continuous_familyFunctor_map
    (keepsDisjoint_collarFunctor h) (continuous_collarFunctor_map h) X Y⟩)
  map_id := (familyEnrichedFunctor (keepsDisjoint_collarFunctor h)
    (continuous_collarFunctor_map h)).map_id
  map_comp := (familyEnrichedFunctor (keepsDisjoint_collarFunctor h)
    (continuous_collarFunctor_map h)).map_comp

/-- The passage to collars takes disjoint unions of cubes to disjoint unions over the link. -/
theorem isSymMonFunctor_collarFamilies (h : d ≤ n) :
    IsSymMonFunctor (cubeUnionsEnvelope (d + 1)).2 (overLink.proj d n)
      (CoherentNerve.mapOfEnriched (collarFamilies h)) := by
  have e : collarFamilies h = familyEnrichedFunctor (keepsDisjoint_collarFunctor h)
    (continuous_collarFunctor_map h) := rfl
  rw [LinkManifold.proj_eq, e]
  exact isSymMonFunctor_operadicNerveMap (keepsDisjoint_collarFunctor h)
    (continuous_collarFunctor_map h) fun _ _ M =>
      ⟨⟨Nat.card (Σ i, Fin (M i).down)⟩, _, isDisjointUnion_cubeObj M _ (Finite.equivFin _),
        LinkManifold.isDisjointUnion_ofStrict (M := fun i => collarOverLink h (M i).down)
          (S := collarOverLink h _) (Collar.isUnion_emb_inclCubes h (Finite.equivFin _))
            fun _ => toLink_collarEmbedding h _⟩

/-- The symmetric monoidal functor `- × L` from the unions of `(d + 1)`-cubes and rectilinear
embeddings to the framed `n`-manifolds over the link `L = S^(k-1)` of `ℝ^d`, `k = n - d`.  A cube
goes to `S^(k-1) × ℝ^(d+1)`, placed in `ℝ^n` around `ℝ^d`: the points for which minus the logarithm
of the distance from `ℝ^d`, followed by the first `d` coordinates, lies in the cube, with the
framing restricted from `ℝ^n`.  Its map to the link is the direction from `ℝ^d`.  Embeddings of
cubes act on these `d + 1` coordinates and keep the direction.

See more: ayala-francis-primer p.45
Convention: L = S^(n-d-1); a structure over it is a framing, here that of ℝ^n, and a map to L, here the direction from ℝ^d; the cube stands for ℝ^(d+1), first coordinate increasing towards ℝ^d, cube c moved up by 4c; framing homotopies act on the span of ℝ^d and the direction, conjugated by the normal scalings. -/
def collarCubesOverLink (h : d ≤ n) :
    {f : (cubeFamilies.{1} (d + 1) : SSet.{1}) ⟶ (overLink d n).left //
      IsSymMonFunctor (cubeFamilies.proj (d + 1)) (overLink.proj d n) f} :=
  ⟨(cubesAsNerve (d + 1)).hom ≫ CoherentNerve.mapOfEnriched (collarFamilies h),
    isSymMonFunctor_trans (isSymMonFunctor_cubesAsNerve _) (isSymMonFunctor_collarFamilies h)⟩

/-- The symmetric monoidal functor from the unions of `(d + 1)`-cubes and rectilinear embeddings to
the framed `n`-manifolds that makes the framed manifold `S^(k-1) × ℝ^(d+1)`, `k = n - d`, an
`E_(d+1)`-algebra.  It is `collarCubesOverLink` without the maps to the link.

See more: lurie-classification-tft-cobordism-hypothesis p.91
See more: ayala-francis-tanaka-stratified p.5
See more: ayala-francis-tanaka-stratified p.44
Convention: for the maps ∫_Y of framed algebras, Y = S^(n-d-1): only the framing, that of ℝ^n, is kept, not the map to Y; the cube stands for ℝ^(d+1), first coordinate increasing towards ℝ^d, cube c moved up by 4c; framing homotopies act on the span of ℝ^d and the direction, conjugated by the normal scalings. -/
def collarCubes (h : d ≤ n) :
    {f : (cubeFamilies.{1} (d + 1) : SSet.{1}) ⟶ FrOp.{1} n //
      IsSymMonFunctor (cubeFamilies.proj (d + 1)) (FrOp.proj.{1} n) f} :=
  ⟨(collarCubesOverLink h).1 ≫ (overLink d n).hom,
    isSymMonFunctor_trans (collarCubesOverLink h).2 (LinkManifold.isSymMonFunctor_forget d n)⟩

variable {V : SSet.{1}}

/-- The functor `R` between ∞-categories of symmetric monoidal functors to `V` is restriction
along `f`: it sends a functor to its composite with `f`.

See more: ayala-francis-tanaka-stratified p.18
See more: lurie-ha p.185
Convention: f need not be symmetric monoidal; a relation, which holds of at most one R. -/
def IsRestrictionAlong {C D : SSet.{1}} (p : C ⟶ NFin.{1}) (p' : D ⟶ NFin.{1})
    (q : V ⟶ NFin.{1}) (f : C ⟶ D)
    (R : (FunTensor p' q : SSet.{1}) ⟶ (FunTensor p q : SSet.{1})) : Prop :=
  R ≫ (FunTensor p q).ι = (FunTensor p' q).ι ≫ (MonoidalClosed.pre f).app V

/-- The functor `G` from `E_n`-algebras in `V` to symmetric monoidal functors on framed
`n`-manifolds is factorization homology: it gives a left adjoint of restriction to framed disks,
when algebras over framed disks are read as `E_n`-algebras by restriction to the unions of cubes.

See more: ayala-francis-tanaka-stratified p.17
See more: ayala-francis-tanaka-stratified p.18
Convention: framed manifolds; G starts from the algebras over unions of cubes, to which those over framed disks are equivalent (Proposition 2.12); only the left adjoint is asked: full faithfulness and the colimit over disks (Theorem 2.15, good targets) are no part of it; a relation: left adjoints are unique. -/
def IsFactorizationHomology (q : V ⟶ NFin.{1})
    (G : (FunTensor (cubeFamilies.proj.{1} n) q : SSet.{1}) ⟶
      (FunTensor (FrOp.proj.{1} n) q : SSet.{1})) : Prop :=
  ∃ (toCubes : (FunTensor (framedDisks.proj n) q : SSet.{1}) ⟶
      (FunTensor (cubeFamilies.proj.{1} n) q : SSet.{1}))
    (res : (FunTensor (FrOp.proj.{1} n) q : SSet.{1}) ⟶
      (FunTensor (framedDisks.proj n) q : SSet.{1}))
    (hC : SSet.Quasicategory (FunTensor (framedDisks.proj n) q : SSet.{1}))
    (hD : SSet.Quasicategory (FunTensor (FrOp.proj.{1} n) q : SSet.{1})),
    IsRestrictionAlong (cubeFamilies.proj n) (framedDisks.proj n) q
        (SSet.Subcomplex.homOfLE (cubeFamilies_le_framedDisks n)) toCubes ∧
      IsRestrictionAlong (framedDisks.proj n) (FrOp.proj n) q (framedDisks n).ι res ∧
        Nonempty (Adjunction (C := ⟨_, hC⟩) (D := ⟨_, hD⟩) (ObjectProperty.homMk (toCubes ≫ G))
          (ObjectProperty.homMk res))

end ChainFactorization
