import Canon.ClassicalLanglands.BorelTorus
import Canon.ClassicalLanglands.TrivialisedTorsor
import Canon.LanglandsStatement.Hecke.Local
import Canon.LanglandsStatement.SatakeFunctor.DiscSections

/-!
# The Beilinson–Drinfeld Grassmannian on discs

A point of the Beilinson–Drinfeld Grassmannian is a tuple of points of a curve and a bundle that is
trivialised away from them.  The bundle is taken on the disc around the points, which by gluing is
the same as on the curve.  At a point with values in an algebraically closed field the bundle and
the trivial one have a relative position, which is a cocharacter.

## Main definitions

* `LanglandsStatement.GrassmannianPoint X G ι R`: the points over `R`, for `ι`-tuples.
* `LanglandsStatement.GrassmannianPoint.map`: their inverse images along maps of algebras.
* `LanglandsStatement.GrassmannianPoint.HasPosition`: the relative position at a geometric point.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands CartesianMonoidalCategory
open scoped LaurentPolynomial

namespace LanglandsStatement

section Points

variable {k : Type u} [CommRing k] (X G : Over (Spec (CommRingCat.of k))) [IsProper X.hom]
  [GrpObj G] (ι : Type) [Finite ι]

set_option genInjectivity false in
/-- An `R`-point of the Beilinson–Drinfeld Grassmannian: a tuple of `R`-points of `X` and an
isomorphism class of `G`-bundles on the disc around them with a trivialisation off their graphs.
The ring `k` and the finite set `ι` are arbitrary; the source has a field and a non-empty set.
Restriction to the disc is a bijection from the isomorphism classes of triples `(x, E, β)` with `E`
on the curve: `LanglandsStatement.GrassmannianPoint.ofCurve_bijective`.

See more: zhu-intro-affine-grassmannians p.38 ; zhu-intro-affine-grassmannians p.39 ; glc-i-construction-functor p.9 ; glc-ii-kac-moody-fle p.16
Convention: the triples `(x, E, β)` up to isomorphism; a bundle on the affine disc around the points, trivialised off the graphs, stands for one on `X_R` (the same for a smooth curve); the points are labelled by any finite type `ι`, which may be empty, the source's by a finite non-empty set; `G` is constant; any proper `X` over any commutative ring and any group, the source's being a smooth projective curve over a field and reductive (Zhu's curve may also be open, which is left out). -/
structure GrassmannianPoint (R : CommAlgCat.{u} k) where
  /-- The points of the curve. -/
  points : ι → (testScheme R ⟶ X)
  /-- The class of the bundle on the disc, trivialised on the punctured disc. -/
  bundle : TrivialisedTorsor.Class G (tuplePuncture points)

variable {X G ι} {R S T : CommAlgCat.{u} k}

namespace GrassmannianPoint

/-- The inverse image of a point along a map of algebras. -/
def map (f : R ⟶ S) (A : GrassmannianPoint X G ι R) : GrassmannianPoint X G ι S where
  points i := testHom f ≫ A.points i
  bundle := A.bundle.pullback (tupleDiscMap f (fun _ => rfl) ∅)
    (tupleDiscMap f (fun _ => rfl) Set.univ) (tupleDiscMap_puncture f fun _ => rfl)

theorem eq_map {A : GrassmannianPoint X G ι R} {B : GrassmannianPoint X G ι S} (f : R ⟶ S)
    (h : ∀ i, B.points i = testHom f ≫ A.points i)
    (hb : B.bundle = A.bundle.pullback (tupleDiscMap f h ∅) (tupleDiscMap f h Set.univ)
      (tupleDiscMap_puncture f h)) : B = A.map f := by
  obtain ⟨y, F⟩ := B
  dsimp only at h hb
  obtain rfl : y = fun i => testHom f ≫ A.points i := funext h
  rw [hb]
  rfl

theorem map_id (A : GrassmannianPoint X G ι R) : A.map (𝟙 R) = A := by
  have h : ∀ i, A.points i = testHom (𝟙 R) ≫ A.points i := fun i => by
    rw [PuncturedDiscData.testHom_id, Category.id_comp]
  refine (eq_map (𝟙 R) h ?_).symm
  rw [A.bundle.pullback_congr (tupleDiscMap_id h ∅) (tupleDiscMap_id h Set.univ),
    A.bundle.pullback_id]

theorem map_map (f : R ⟶ S) (g : S ⟶ T) (A : GrassmannianPoint X G ι R) :
    (A.map f).map g = A.map (f ≫ g) := by
  have h : ∀ i, ((A.map f).map g).points i = testHom (f ≫ g) ≫ A.points i := fun i => by
    rw [PuncturedDiscData.testHom_comp, Category.assoc]
    rfl
  have hs := tupleDiscMap_comp (x'' := ((A.map f).map g).points) f g rfl (fun _ => rfl)
    (fun _ => rfl) h
  have key {U Y U' Y' U'' Y'' : Over (Spec (CommRingCat.of k))} {j : U ⟶ Y} {j' : U' ⟶ Y'}
      {j'' : U'' ⟶ Y''} (c : TrivialisedTorsor.Class G j) {a b w a' b' w' a'' b''}
      (ha : a' ≫ a = a'') (hb : b' ≫ b = b'') (w'' : b'' ≫ j = j'' ≫ a'') :
      (c.pullback (j' := j') a b w).pullback a' b' w' = c.pullback a'' b'' w'' := by
    subst ha hb
    exact c.pullback_pullback a b w a' b' w'
  exact eq_map (f ≫ g) h (key A.bundle (hs ∅) (hs Set.univ) _)

end GrassmannianPoint

/-- The restriction of functions from the disc around a tuple of points to the punctured disc. -/
abbrev tupleRestriction (x : ι → (testScheme R ⟶ X)) :
    PuncturedDiscData.functionsFunctor.obj (tupleDisc x ∅) ⟶
      PuncturedDiscData.functionsFunctor.obj (tupleDisc x Set.univ) :=
  PuncturedDiscData.functionsFunctor.map (tupleDiscHom (x := x) (x' := x) (𝟙 R)
    (fun i => by rw [PuncturedDiscData.testHom_id, Category.id_comp]) (Set.subset_univ ∅))

end Points

namespace GrassmannianPoint

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {ι : Type} [Unique ι]
  {R : CommAlgCat.{u} k} {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

/-- The value of a cocharacter at a unit, as a point of the group. -/
def cocharacterPoint (P : HopfAlgebra.BorelTorus k H Λ) (l : Λ →+ ℤ) {R : CommAlgCat.{u} k}
    (v : (R : Type u)ˣ) : testScheme R ⟶ hopfGroup k H :=
  testHom (CommAlgCat.ofHom ((AddMonoidAlgebra.lift k R ℤ
    ((Units.coeHom R).comp (zpowersHom (R : Type u)ˣ v))).comp
      (P.cocharacterHom l : H →ₐ[k] k[T;T⁻¹])) : CommAlgCat.of k H ⟶ R)

/-- At a geometric point `f` of `Spec R` the trivialisation has relative position `l`: over the
field, the bundle has a section on the disc which on the punctured disc is the trivialisation moved
by `a · l(ϖ)`, for a point `a` of the group on the disc and a uniformiser `ϖ`.  Here `X` is any
proper scheme and the group any affine one; the source has a smooth curve and a reductive group.

See more: zhu-intro-affine-grassmannians p.23 ; zhu-intro-affine-grassmannians p.24 ; zhu-intro-affine-grassmannians p.25
Convention: `Inv_x(β) = l` for the image `x` of `f`, with `E₂` trivial; every cocharacter `l` is allowed and means its double coset, the source names the dominant one; `ϖ` generates a maximal ideal, a uniformiser at a smooth point, so no position if that ideal is not principal. -/
def HasPosition (A : GrassmannianPoint X (hopfGroup k H) ι R) {K : Type u} [Field K]
    [IsAlgClosed K] [Algebra k K] (f : R ⟶ CommAlgCat.of k K) (P : HopfAlgebra.BorelTorus k H Λ)
    (l : Λ →+ ℤ) : Prop :=
  let B := A.map f
  ∃ (E : TrivialisedTorsor (hopfGroup k H) (tuplePuncture B.points))
    (s : tupleDiscScheme B.points ∅ ⟶ E.torsor.tot) (a : tupleDiscScheme B.points ∅ ⟶ hopfGroup k H)
    (ϖ : PuncturedDiscData.functionsFunctor.obj (tupleDisc B.points ∅))
    (v : (PuncturedDiscData.functionsFunctor.obj (tupleDisc B.points Set.univ) : Type u)ˣ),
    E.toClass = B.bundle ∧ s ≫ E.torsor.proj = 𝟙 _ ∧ (Ideal.span {ϖ}).IsMaximal ∧
      v.val = (tupleRestriction B.points).hom ϖ ∧ tuplePuncture B.points ≫ s =
        lift (lift E.triv (tuplePuncture B.points ≫ a) ≫ E.torsor.act) (cocharacterPoint P l v) ≫
          E.torsor.act

end GrassmannianPoint

end LanglandsStatement
