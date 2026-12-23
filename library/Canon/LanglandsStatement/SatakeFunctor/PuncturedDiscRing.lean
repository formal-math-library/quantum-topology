import Canon.DerivedGeometry.SchemePoints
import Canon.Lemmas.ClassicalLanglands.DiscSubtuple

/-!
# Functions on a disc around moving points, punctured at some of them

For a proper curve `X`, an algebra `R`, a finite set of `R`-points of `X` and some of them, we take
the functions on the affine disc around all the points away from the graphs of the chosen ones.
With none chosen this is the disc and with all it is the punctured disc.  These functions are
covariant in the algebra, restrict when points are left out and when more points are punctured.
The sources have a smooth curve over a field.  Here `X` is any scheme over any commutative ring,
asked to be proper for the functions, and the set of points may be empty.

## Main definitions

* `LanglandsStatement.PuncturedDiscData X`: an algebra, points and punctured points, as a category.
* `LanglandsStatement.PuncturedDiscData.functionsFunctor`: the algebras of functions.
* `LanglandsStatement.PuncturedDiscData.baseHom`: the algebra to the functions on the disc.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite ClassicalLanglands

namespace LanglandsStatement

variable {k : Type u} [CommRing k]

/-- The spectrum of an algebra as a test scheme. -/
abbrev testScheme (R : CommAlgCat.{u} k) : Over (Spec (CommRingCat.of k)) :=
  (algSpec (CommRingCat.of k)).obj (op R)

/-- The map of test schemes of a map of algebras. -/
abbrev testHom {R R' : CommAlgCat.{u} k} (f : R ⟶ R') : testScheme R' ⟶ testScheme R :=
  (algSpec (CommRingCat.of k)).map f.op

instance (R : CommAlgCat.{u} k) : IsAffine (testScheme R).left :=
  inferInstanceAs (IsAffine (Spec _))

/-- A finite set of points of `X` over an algebra `R`, standing for a tuple `x` up to repetition,
with some of them punctured: the disc around all of `x` less the graphs of those points.  With all
punctured this is the punctured disc around the union of the graphs, with none the disc.  Here `X`
is any scheme over any commutative ring, where the sources have a smooth curve over a field, and
the set of points may be empty.

See more: zhu-intro-affine-grassmannians p.39 ; glc-ii-kac-moody-fle p.403
Convention: the points form a set, so equal points are one point; the source's disc and punctured disc are the cases that none and all points are punctured, and a part of the points is punctured where a modification happens off the graphs of that part alone. -/
structure PuncturedDiscData (X : Over (Spec (CommRingCat.of k))) : Type (u + 1) where
  /-- The algebra. -/
  algebra : CommAlgCat.{u} k
  /-- The points around which the disc is taken. -/
  points : Finset (testScheme algebra ⟶ X)
  /-- The punctured points. -/
  punctured : Finset (testScheme algebra ⟶ X)
  punctured_subset : punctured ⊆ points

namespace PuncturedDiscData

section Base

variable {B : Scheme.{u}} {X S : Over B} {ι : Type u} [Fintype ι]

/-- The maps of the neighbourhoods to the test scheme. -/
abbrev neighbourhoodToTest (x : ι → (S ⟶ X)) (n : ℕ) :
    (graphsNeighbourhood x).obj n ⟶ S.left :=
  (graphsIdeal x ^ (n + 1)).subschemeι ≫ pullback.snd X.hom S.hom

/-- The maps of the neighbourhoods to the test scheme are compatible. -/
theorem map_neighbourhoodToTest (x : ι → (S ⟶ X)) {m n : ℕ} (h : m ⟶ n) :
    (graphsNeighbourhood x).map h ≫ neighbourhoodToTest x n = neighbourhoodToTest x m :=
  Scheme.IdealSheafData.inclusion_subschemeι_assoc _ _

/-- The functions on the test scheme in the neighbourhoods of the graphs. -/
def discTestMap (x : ι → (S ⟶ X)) : Γ(S.left, ⊤) ⟶ discRing x :=
  limit.lift ((graphsNeighbourhood x).op ⋙ Scheme.Γ)
    { pt := Γ(S.left, ⊤)
      π :=
        { app := fun n => (neighbourhoodToTest x n.unop).appTop
          naturality := fun n m f => by
            refine (Category.id_comp _).trans ?_
            refine (congrArg Scheme.Hom.appTop (map_neighbourhoodToTest x f.unop).symm).trans ?_
            exact Scheme.Hom.comp_appTop ((graphsNeighbourhood x).map f.unop)
              (neighbourhoodToTest x n.unop) } }

end Base

variable {X : Over (Spec (CommRingCat.of k))}

/-- A map of punctured discs: a change of algebra `R ⟶ R'` followed by an inclusion of discs over
`R'`.  Each point over `R'` is the base change of one over `R`, and each punctured point over `R`
stays punctured or misses the smaller disc, so that functions restrict.  There is one map at most
over each map of algebras; these are base change, leaving out points, and puncturing more points,
composed.  Over a field they are all the inclusions of punctured discs.  As for the objects, `X` is
any scheme over any commutative ring.

This is a building block without a passage of its own.  It makes one functor of the base change of
discs and of the restrictions along `D_x − x ⟶ D_x' − x ⟵ D_x' − x'`, for `x ⊆ x'`, which the cited
pages use one by one.

See more: zhu-intro-affine-grassmannians p.39 ; glc-ii-kac-moody-fle p.403
Convention: an auxiliary category, for base change and for the inclusions of the cited pages; the maps point from the functions on the larger, less punctured disc to those on the smaller, more punctured one; a puncture that misses the smaller disc may be forgotten. -/
@[ext]
structure Hom (D D' : PuncturedDiscData X) where
  /-- The map of algebras. -/
  map : D.algebra ⟶ D'.algebra
  exists_eq : ∀ q ∈ D'.points, ∃ p ∈ D.points, testHom map ≫ p = q
  mem_punctured : ∀ p ∈ D.punctured, testHom map ≫ p ∈ D'.punctured ∨
    LiesOffGraphs (fun q : {q // q ∈ D'.points} => q.1.left) (𝟙 _) (testHom map ≫ p).left

/-- A point that is off all the graphs stays off them after a change of algebras. -/
lemma off_comp {R' R'' : CommAlgCat.{u} k} {ι κ : Type*} {y : testScheme R' ⟶ X}
    {x' : ι → (testScheme R' ⟶ X)} {x'' : κ → (testScheme R'' ⟶ X)} (g : R' ⟶ R'')
    (hg : ∀ j, ∃ i, testHom g ≫ x' i = x'' j)
    (h : LiesOffGraphs (fun i => (x' i).left) (𝟙 _) y.left) :
    LiesOffGraphs (fun j => (x'' j).left) (𝟙 _) (testHom g ≫ y).left := by
  intro t j e
  obtain ⟨i, hi⟩ := hg j
  refine h ((testHom g).left t) i ?_
  rw [Category.id_comp] at e ⊢
  dsimp only at e ⊢
  rw [← hi] at e
  let ρ := (testHom g).left.residueFieldMap t
  have : Surjective (Spec.map ρ) :=
    ⟨fun s => ⟨IsLocalRing.closedPoint ((testScheme R'').left.residueField t),
      Subsingleton.elim _ _⟩⟩
  have : Flat (Spec.map ρ) := (HasRingHomProperty.Spec_iff (P := @Flat)).2 (by
    algebraize [ρ.hom]
    exact Module.Flat.of_free)
  have : Epi (Spec.map ρ) := Flat.epi_of_flat_of_surjective _
  have key : ∀ z : testScheme R' ⟶ X, Spec.map ((testHom g).left.residueFieldMap t) ≫
      (testScheme R').left.fromSpecResidueField ((testHom g).left t) ≫ z.left =
        (testScheme R'').left.fromSpecResidueField t ≫ (testHom g ≫ z).left := fun z => by
    rw [Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField_assoc, Over.comp_left]
  exact (cancel_epi (Spec.map ρ)).1 ((key y).trans (e.trans (key (x' i)).symm))

instance category : Category (PuncturedDiscData X) where
  Hom := Hom
  id D := ⟨𝟙 _, fun q hq => ⟨q, hq, by simp [testHom]⟩, fun p hp =>
    Or.inl (by simpa [testHom] using hp)⟩
  comp f g := ⟨f.map ≫ g.map, fun q hq => by
      obtain ⟨p, hp, rfl⟩ := g.exists_eq q hq
      obtain ⟨r, hr, rfl⟩ := f.exists_eq p hp
      exact ⟨r, hr, by simp [testHom]⟩,
    fun p hp => by
      rcases f.mem_punctured p hp with h | h
      · simpa [testHom] using g.mem_punctured _ h
      · refine Or.inr ?_
        have := off_comp g.map (x' := fun q : {q // q ∈ _} => q.1)
          (x'' := fun q : {q // q ∈ _} => q.1) (fun q => by
            obtain ⟨r, hr, e⟩ := g.exists_eq q.1 q.2
            exact ⟨⟨r, hr⟩, e⟩) h
        simpa [testHom] using this⟩
  id_comp f := Hom.ext (Category.id_comp _)
  comp_id f := Hom.ext (Category.comp_id _)
  assoc f g h := Hom.ext (Category.assoc _ _ _)

variable (D : PuncturedDiscData X)

/-- The points as a tuple. -/
abbrev tuple : {p // p ∈ D.points} → (testScheme D.algebra ⟶ X) :=
  Subtype.val

variable {D} {D' D'' : PuncturedDiscData X}

/-- The points over the target form a subtuple of those over the source. -/
lemma isSubtuple (f : D ⟶ D') : IsSubtuple (testHom f.map) D.tuple D'.tuple :=
  ⟨Subtype.val_injective, fun q => by
    obtain ⟨p, hp, h⟩ := f.exists_eq q.1 q.2
    exact ⟨⟨p, hp⟩, h⟩⟩

variable [IsProper X.hom]

variable (D) in
/-- The labels of the punctured points. -/
abbrev puncturedLabels : Set {p // p ∈ D.points} :=
  {p | p.1 ∈ D.punctured}

/-- A map of punctured discs takes the punctured disc into the punctured disc. -/
lemma puncturedAt_le (f : D ⟶ D') :
    puncturedAt D'.tuple D'.puncturedLabels ≤
      Spec.map (isSubtuple f).discMap ⁻¹ᵁ puncturedAt D.tuple D.puncturedLabels :=
  (isSubtuple f).puncturedAt_le fun p hp => (f.mem_punctured p.1 hp).imp
    (fun h => ⟨⟨_, D'.punctured_subset h⟩, h, rfl⟩) id

/-- The map of test schemes of an identity. -/
lemma testHom_id (R : CommAlgCat.{u} k) : testHom (𝟙 R) = 𝟙 (testScheme R) :=
  (algSpec _).map_id _

/-- The map of test schemes of a composite. -/
lemma testHom_comp {R R' R'' : CommAlgCat.{u} k} (f : R ⟶ R') (g : R' ⟶ R'') :
    testHom (f ≫ g) = testHom g ≫ testHom f :=
  (algSpec _).map_comp _ _

/-- The restriction of functions along a map of punctured discs. -/
def functionsMap (f : D ⟶ D') :
    puncturedAtFunctions D.tuple D.puncturedLabels ⟶
      puncturedAtFunctions D'.tuple D'.puncturedLabels :=
  (Spec.map (isSubtuple f).discMap).appLE _ _ (puncturedAt_le f)

/-- Restriction along an identity. -/
lemma functionsMap_id : functionsMap (𝟙 D) = 𝟙 _ := by
  have h : Spec.map (isSubtuple (𝟙 D)).discMap = 𝟙 _ := by
    rw [(isSubtuple (𝟙 D)).discMap_id (testHom_id D.algebra), Spec.map_id]
  rw [functionsMap, Scheme.Hom.appLE, Scheme.Hom.congr_app h]
  simp only [Category.assoc, ← Functor.map_comp]
  exact (congrArg (_ ≫ ·) ((congrArg ((Spec (discRing D.tuple)).presheaf.map)
    (Subsingleton.elim _ (𝟙 _))).trans ((Spec (discRing D.tuple)).presheaf.map_id _))).trans
      (Category.id_comp _)

/-- Restrictions compose. -/
lemma functionsMap_comp (f : D ⟶ D') (g : D' ⟶ D'') :
    functionsMap (f ≫ g) = functionsMap f ≫ functionsMap g := by
  have h : Spec.map (isSubtuple (f ≫ g)).discMap =
      Spec.map (isSubtuple g).discMap ≫ Spec.map (isSubtuple f).discMap := by
    rw [← Spec.map_comp]
    exact congrArg Spec.map ((isSubtuple (f ≫ g)).discMap_comp (isSubtuple f) (isSubtuple g)
      (testHom_comp f.map g.map))
  exact appLE_eq_comp h (puncturedAt_le f) (puncturedAt_le g) (puncturedAt_le (f ≫ g))

variable (D) in
/-- The structure map of the functions on the punctured disc. -/
def functionsStructureMap :
    CommRingCat.of k ⟶ puncturedAtFunctions D.tuple D.puncturedLabels :=
  (Scheme.ΓSpecIso _).inv ≫ discBaseMap D.tuple ≫ toPuncturedAt D.tuple D.puncturedLabels

/-- Restriction respects the structure maps. -/
lemma functionsStructureMap_map (f : D ⟶ D') :
    D.functionsStructureMap ≫ functionsMap f = D'.functionsStructureMap := by
  refine (Category.assoc _ _ _).trans (congrArg ((Scheme.ΓSpecIso _).inv ≫ ·) ?_)
  rw [← (isSubtuple f).discBaseMap_discMap, Category.assoc, Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  exact ΓSpecIso_inv_appLE (isSubtuple f).discMap (puncturedAt_le f)

variable (D) in
/-- The algebra structure on the functions on the punctured disc. -/
@[reducible] def functionsAlgebra :
    Algebra k (puncturedAtFunctions D.tuple D.puncturedLabels) :=
  D.functionsStructureMap.hom.toAlgebra

variable (D) in
/-- The functions on the punctured disc as an algebra. -/
def functions : CommAlgCat.{u} k :=
  letI := D.functionsAlgebra
  CommAlgCat.of k (puncturedAtFunctions D.tuple D.puncturedLabels)

/-- Restriction as a map of algebras. -/
def functionsHom (f : D ⟶ D') : D.functions ⟶ D'.functions :=
  letI := D.functionsAlgebra
  letI := D'.functionsAlgebra
  CommAlgCat.ofHom (AlgHom.mk (functionsMap f).hom fun r =>
    congrArg (fun φ => φ.hom r) (functionsStructureMap_map f))

/-- **The functions on the disc around points, away from the graphs of the punctured ones**, with
their restrictions along maps of punctured discs.  Here `X` is any proper scheme over any
commutative ring, where the sources have a smooth curve over a field; the disc around the empty set
of points is empty.

See more: zhu-intro-affine-grassmannians p.39 ; glc-ii-kac-moody-fle p.403 ; glc-ii-kac-moody-fle p.260
Convention: the functions on the open subscheme of the affine disc; for a smooth curve it is affine, so bundles on it are those over this algebra. -/
def functionsFunctor : PuncturedDiscData X ⥤ CommAlgCat.{u} k where
  obj D := D.functions
  map f := functionsHom f
  map_id D := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro r
    exact congrArg (fun φ => φ.hom r) (functionsMap_id (D := D))
  map_comp f g := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro r
    exact congrArg (fun φ => φ.hom r) (functionsMap_comp f g)

/-- The algebra of the test scheme as functions on a punctured disc. -/
def baseMap (D : PuncturedDiscData X) :
    CommRingCat.of D.algebra ⟶ puncturedAtFunctions D.tuple D.puncturedLabels :=
  (Scheme.ΓSpecIso _).inv ≫ discTestMap D.tuple ≫ toPuncturedAt D.tuple D.puncturedLabels

/-- The algebra of the test scheme as functions on a punctured disc: restriction of functions
along the maps of the neighbourhoods of the graphs to the test scheme.

See more: zhu-intro-affine-grassmannians p.39 -/
def baseHom (D : PuncturedDiscData X) : D.algebra →+* functionsFunctor.obj D :=
  D.baseMap.hom

end PuncturedDiscData

end LanglandsStatement
