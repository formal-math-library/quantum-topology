/-
The little cubes and the unions of cubes as operadic nerves.
-/
import Canon.InfinityCat.LittleCubesAlgebras
import Canon.Lemmas.FactorizationHomology.CubeFamiliesMonoidal
import Canon.Lemmas.FurtherNotions.LittleCubes.CubeCategory
import Mathlib.Tactic.Eqns

/-!
# The little cubes and the unions of cubes as operadic nerves

The ∞-operad of little `n`-cubes is the nerve of a topological category with the objects `⟨m⟩`.
It is also the operadic nerve of the one colour `(-1, 1)^n`, whose operations are the rectilinear
embeddings of several copies of the cube in one.  The two are isomorphic over pointed finite sets.

An object of the symmetric monoidal envelope of the little cubes is a number of cubes distributed
over a finite set.  So the envelope is equivalent to the ∞-category of finite families of unions of
cubes and rectilinear embeddings.  This arises in two ways: inside the ∞-operad of framed manifolds,
and as the operadic nerve of the topological category of unions of cubes and disjoint union.  Maps
out of it are built on the second form.

## Main definitions

* `ChainFactorization.cubeNerveProj n`: the map of the little cubes to pointed finite sets, on the
  operadic nerve of the cube.
* `ChainFactorization.cubesAsCoherentNerve n`: the nerve of the topological category of little
  cubes is the operadic nerve of the cube.
* `ChainFactorization.cubeUnionsEnvelope n`: the symmetric monoidal envelope, as the operadic nerve
  of the unions of cubes with its map to pointed finite sets.
* `ChainFactorization.IsoOver p q`: isomorphisms of simplicial sets over a third one.
* `ChainFactorization.cubesAsNerve n`: the isomorphism of the two forms over pointed finite sets.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat FactorizationHomology

noncomputable section

open FurtherNotions

namespace ChainFactorization

/-- The functor from the ∞-operad of little `n`-cubes to pointed finite sets, on the operadic nerve
of the cube.  The objects of its topological category are the families of `m` copies of the cube,
one for every pointed set `⟨m⟩`.  A morphism is a map of pointed sets `α` together with, for every
`j`, a rectilinear embedding in the copy `j` of the copies that `α` sends to `j`; the functor keeps
`α` and forgets the embeddings.  Through the isomorphism of Proposition 5.1.0.3 it is the functor of
the ∞-operad of little cubes itself (`FurtherNotions.SingleCube.iso_hom_comp_proj`).

See more: lurie-ha p.212
See more: lurie-ha p.759
Convention: E_n^⊗ is taken as the operadic nerve of one colour, as in Proposition 5.1.0.3, so on families of single cubes it is the functor from E_n^⊗ to N(Fin_*) itself; the one for Env(E_n)^⊗ (Remark 5.1.0.5), generalised to families of finite unions of cubes, is not used in place of E_n^⊗. -/
def cubeNerveProj (n : ℕ) :
    OperadicNerve (SingleCube.points n) SingleCube.continuous_comp ⟶ NFin.{1} :=
  OperadicNerve.proj _ _

/-- The ∞-operad of little `n`-cubes, the nerve of the topological category of little cubes with the
objects `⟨m⟩`, is isomorphic to the operadic nerve of the topological coloured operad whose only
colour is the cube `(-1, 1)^n` and whose operations are the rectilinear embeddings of several copies
of the cube in one.  The object `⟨m⟩` goes to the family of `m` copies of the cube, and a morphism
to the same map of pointed sets and the same embeddings.  It is the canonical isomorphism in the
proof of Proposition 5.1.0.3 and lies over the nerve of pointed finite sets
(`FurtherNotions.SingleCube.iso_hom_comp_proj`).

See more: lurie-ha p.759
See more: lurie-ha p.211
Convention: E_n^⊗ = nerve of tE_n^⊗; this is the canonical isomorphism with that nerve, as in Proposition 5.1.0.3, and is not generalised to finite unions of cubes here. For these, Env(E_n)^⊗ (Remark 5.1.0.5) is realised as `cubeFamilies`, and an embedding carries the path of diagonal matrices it determines. -/
def cubesAsCoherentNerve (n : ℕ) :
    LittleCubesOperad.lift.{1} n ≅
      OperadicNerve (SingleCube.points n) SingleCube.continuous_comp where
  hom := {
    app := fun _ => ↾fun S => EnrichedFunctor.comp SSet S.down (SingleCube.ofLittle n)
    naturality := fun _ _ _ => rfl }
  inv := {
    app := fun _ => ↾fun S => ⟨EnrichedFunctor.comp SSet S (SingleCube.toLittle n)⟩
    naturality := fun _ _ _ => rfl }
  hom_inv_id := by
    ext d S
    refine congrArg ULift.up (EnrichedFunctor.ext _ (fun _ => rfl) fun i j => ?_)
    refine (Category.comp_id _).trans ((Category.assoc _ _ _).trans ?_)
    exact (congrArg (S.down.map i j ≫ ·)
      (TopCat.toSSet.mapIso (SingleCube.homIso _ _)).inv_hom_id).trans (Category.comp_id _)
  inv_hom_id := by
    ext d S
    refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => ?_
    refine (Category.comp_id _).trans ((Category.assoc _ _ _).trans ?_)
    exact (congrArg (S.map i j ≫ ·)
      (TopCat.toSSet.mapIso (SingleCube.homIso _ _)).hom_inv_id).trans (Category.comp_id _)

end ChainFactorization

namespace FurtherNotions

open ChainFactorization

/-- The isomorphism of the little cubes with the operadic nerve of the cube lies over pointed finite
sets. -/
theorem SingleCube.iso_hom_comp_proj (n : ℕ) :
    (cubesAsCoherentNerve n).hom ≫ cubeNerveProj n = LittleCubesOperad.liftProj.{1} n := by
  ext d S
  rfl

theorem SingleCube.iso_hom_app {n : ℕ} {d : SimplexCategoryᵒᵖ}
    (S : (LittleCubesOperad.lift.{1} n).obj d) :
    (cubesAsCoherentNerve n).hom.app d S = EnrichedFunctor.comp SSet S.down (ofLittle n) :=
  rfl

attribute [eqns SingleCube.iso_hom_app] cubesAsCoherentNerve

namespace CubeUnions

variable {n : ℕ}

/-- The unions of cubes and their rectilinear embeddings among the framed manifolds. -/
def functor (n : ℕ) : EnrichedFunctor SSet.{0} (CubeObj.Families n) (FrFam.{1} n) where
  obj X := FrFam.of fun i => Sum.inl (X.2 i).down
  map X Y := TopCat.toSSet.map (TopCat.ofHom {
    toFun F := ⟨fun i => (F.1 i).map id fun p => ⟨p.1, p.2.1⟩, by exact (CubeObj.toRectHom F).1.2⟩
    continuous_toFun := by
      exact continuous_subtype_val.comp (CubeObj.homHomeomorph X Y).continuous })
  map_id := (EnrichedFunctor.comp SSet (CubeObj.functor n) RectFam.functor).map_id
  map_comp := (EnrichedFunctor.comp SSet (CubeObj.functor n) RectFam.functor).map_comp

/-- The operadic nerve of unions of cubes inside the ∞-operad of framed manifolds. -/
def nerveMap (n : ℕ) :
    OperadicNerve (CubeObj.points n) CubeObj.continuous_comp ⟶ (cubeEnvelope n).1 where
  app d := ↾fun S => ⟨EnrichedFunctor.comp SSet S (functor n),
    RectFam.nerveMap_app_mem d ((CubeObj.nerveMap n).app d S)⟩
  naturality _ _ _ := rfl

theorem isIso_nerveMap (n : ℕ) : IsIso (nerveMap n) :=
  inferInstanceAs (IsIso ((CubeObj.nerveIso n).hom ≫ RectFam.nerveIso.hom))

/-- Unions of cubes inside the framed manifolds lie over the same pointed finite sets. -/
theorem nerveMap_comp_proj (n : ℕ) : nerveMap n ≫ cubeFamilies.proj n =
    OperadicNerve.proj (CubeObj.points n) CubeObj.continuous_comp :=
  (Category.assoc (CubeObj.nerveIso n).hom RectFam.nerveIso.hom _).trans
    ((congrArg ((CubeObj.nerveIso n).hom ≫ ·) RectFam.nerveIso_hom_comp_proj).trans
      CubeObj.nerveIso_hom_comp_proj)

end CubeUnions

end FurtherNotions

open FurtherNotions

namespace ChainFactorization

/-- The symmetric monoidal envelope of the little `n`-cubes, as the operadic nerve of the
topological category of finite unions of cubes with its map to the nerve of pointed finite sets.
The objects over `⟨m⟩` are the families of `m` unions of cubes.  A morphism is a map of pointed sets
`α` together with an embedding, rectilinear on each cube, of every member in the one that `α`
assigns to it, those in the same member having disjoint images.  So the tensor product is disjoint
union; the map to pointed finite sets keeps `α` and forgets the embeddings.  Over pointed finite
sets this is equivalent to the fibre product of Construction 2.2.4.1:
`ChainFactorization.exists_isEquivalenceOver_cubeUnionsEnvelope`.

See more: standard textbooks
See more: lurie-ha p.759
See more: lurie-ha p.211
See more: lurie-ha p.212
Convention: Env(E_n)^⊗ as in Remark 5.1.0.5, equivalent over N(Fin_*) to the fibre product of Construction 2.2.4.1: an object ⟨l⟩ with an active map to ⟨m⟩ becomes a family of m unions of cubes, which lies over ⟨m⟩. An embedding carries the path of diagonal matrices it determines. -/
def cubeUnionsEnvelope (n : ℕ) : Σ X : SSet.{1}, X ⟶ NFin.{1} :=
  ⟨OperadicNerve (CubeObj.points n) CubeObj.continuous_comp, OperadicNerve.proj _ _⟩

/-- An isomorphism over `S` of simplicial sets with maps `p` and `q` to `S`. These are the
isomorphisms in the category of simplicial sets over `S` (theorem
`ChainFactorization.IsoOver.bijective_isoMk`). -/
structure IsoOver {X Y S : SSet.{u}} (p : X ⟶ S) (q : Y ⟶ S) extends X ≅ Y where
  /-- The isomorphism commutes with the maps to `S`. -/
  hom_comp : hom ≫ q = p

/-- The symmetric monoidal envelope of the little `n`-cubes as Remark 5.1.0.5 describes it: the
isomorphism, over pointed finite sets, of `cubeEnvelope n` with the operadic nerve of the unions of
cubes and the embeddings rectilinear on each cube, in which the tensor product is disjoint union. A
family goes to the family of the same numbers of cubes, and an embedding to itself; the path of
diagonal matrices is determined by the embedding. On the little cubes themselves, the families of
single cubes, it is their isomorphism `cubesAsCoherentNerve` with the operadic nerve of one colour,
as in Proposition 5.1.0.3. This operadic nerve is the fibre product that defines the envelope
(`ChainFactorization.exists_isEquivalenceOver_cubesAsNerve`).

See more: lurie-ha p.759
See more: lurie-ha p.211
Convention: Remark 5.1.0.5's description of Env(E_n)^⊗, as an equivalence over N(Fin_*), so it keeps the disjoint union, and an isomorphism of two forms of it. An embedding carries the path of diagonal matrices it determines. On families of single cubes it is `cubesAsCoherentNerve`, as in Proposition 5.1.0.3. -/
def cubesAsNerve (n : ℕ) :
    IsoOver (X := cubeFamilies.{1} n) (Y := OperadicNerve (CubeObj.points n) CubeObj.continuous_comp)
      (cubeEnvelope n).2 (cubeUnionsEnvelope n).2 where
  toIso := (@asIso _ _ _ _ _ (CubeUnions.isIso_nerveMap n)).symm
  hom_comp := (Iso.inv_comp_eq _).2 (CubeUnions.nerveMap_comp_proj n).symm

theorem cubesAsNerve_eq (n : ℕ) :
    (cubesAsNerve n).toIso = RectFam.nerveIso.symm ≪≫ (CubeObj.nerveIso n).symm :=
  congrArg Iso.symm (Iso.ext rfl :
    (cubesAsNerve n).symm = CubeObj.nerveIso n ≪≫ RectFam.nerveIso)

attribute [eqns cubesAsNerve_eq] cubesAsNerve

end ChainFactorization

namespace FurtherNotions

open ChainFactorization

/-- The isomorphism of the envelope with the operadic nerve of unions of cubes lies over pointed
finite sets. -/
theorem CubeUnions.iso_inv_comp_proj (n : ℕ) : (cubesAsNerve n).inv ≫ cubeFamilies.proj n =
    OperadicNerve.proj (CubeObj.points n) CubeObj.continuous_comp :=
  (Iso.inv_comp_eq _).2 (cubesAsNerve n).hom_comp.symm

end FurtherNotions
