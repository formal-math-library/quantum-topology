/-
Tests for the map of complexes that a movie of link diagrams induces under an additive functor.
-/
import Canon.BarNatan.MovieComplexMap
import Canon.BarNatan.MovieHomology.Sanity
import Canon.Lemmas.BarNatan.KobLiftAdditive
import Mathlib.Algebra.Homology.QuasiIso

/-!
# Tests for the map of complexes of a movie

The map of complexes of a movie is, degree by degree, what the functor makes of the matrices of
the chain map of the movie.  The movie without steps induces the identity, a movie followed by a
step the composite with the chain map of the step, and movies played one after the other the
composite of their maps; the map on homology of the movie is the map that the map of complexes
induces.  Under every functor the sphere induces zero and the torus twice the identity, both
being movies from the empty diagram to itself; a Reidemeister move induces a
quasi-isomorphism.  Under Khovanov's topological field theory the birth of a circle induces the
map given by the unit of his Frobenius algebra and its death the map given by the counit; both
are not zero, and neither is the map of the movie without steps of a diagram without crossings;
the maps of the torus, of the sphere and of the movie without steps of the empty diagram are
three different maps.
-/

namespace BarNatan.MovieComplexMapSanity

open CategoryTheory
open MovieSanity MovieEntrySanity MovieMapSanity KhovanovHomologySanity MovieHomologySanity

attribute [local instance] Abelian.hasFiniteBiproducts

variable {A : Type 1} [Category.{0} A] [Abelian A] (F : Cob3l 0 ⥤ A) [F.Additive]
  (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))

/-! ### The construction -/

/-- **The map of complexes, degree by degree**: in the degree `r` it is what the functor `F`,
extended to formal direct sums by Mathlib's `Mat_.lift`, makes of the matrix of cobordisms that
the chain map of the movie is in that degree. -/
theorem complexMap_hom_f {X Y : OrientedTangleDiagram []} (m : Movie X Y) (r : ℤ) :
    (Movie.complexMap F so m).hom.f r = (Mat_.lift F).map ((m.map so).hom.f r) :=
  rfl

/-- **The movie without steps induces the identity**: the empty composite. -/
theorem complexMap_nil (X : OrientedTangleDiagram []) :
    Movie.complexMap F so (Movie.nil X) = 𝟙 _ :=
  (kobLift F).map_id _

/-- The movie with one step induces what the functor makes of the chain map of the step. -/
theorem complexMap_single {X Y : OrientedTangleDiagram []} (σ : MovieStep X Y) :
    Movie.complexMap F so (single σ) = (kobLift F).map (σ.map (so X) (so Y)) :=
  congrArg (kobLift F).map (Category.id_comp _)

/-- The matrix of the entries of a step in degree `j`: the morphism of formal direct sums, from
the chain object of degree `j` of the bracket of the first diagram to that of the bracket of the
second one, whose entry from a state of the first diagram to a state of the second one, both of
degree `j`, is the entry of the step between these states. -/
noncomputable def entryMatrix {X Y : OrientedTangleDiagram []} (σ : MovieStep X Y) (j : ℤ) :
    ((toKob 0).obj (khovanovBracket X Fin.instLinearOrder (so X))).obj.X j ⟶
      ((toKob 0).obj (khovanovBracket Y Fin.instLinearOrder (so Y))).obj.X j :=
  eqToHom (congrArg (fun K : CochainComplex (Mat_ (Cob3l 0)) ℤ => K.X j)
      (toKob_obj_khovanovBracket_obj X inferInstance (so X))) ≫
    cubeMatrix σ.entry (so X) X.numNegative j (so Y) Y.numNegative j ≫
    eqToHom (congrArg (fun K : CochainComplex (Mat_ (Cob3l 0)) ℤ => K.X j)
      (toKob_obj_khovanovBracket_obj Y inferInstance (so Y))).symm

/-- **The map of complexes of one step, degree by degree**: for every step, a Reidemeister move
inside a diagram with crossings too, the movie made of this step alone induces in every degree
`j` what the functor makes of the matrix of the entries of the step in degree `j`. -/
theorem complexMap_single_hom_f {X Y : OrientedTangleDiagram []} (σ : MovieStep X Y) (j : ℤ) :
    (Movie.complexMap F so (single σ)).hom.f j = (Mat_.lift F).map (entryMatrix so σ j) := by
  obtain ⟨h, h', e⟩ := map_single_hom_f so σ j
  exact (complexMap_hom_f F so (single σ) j).trans (congrArg (Mat_.lift F).map e)

/-- **The composite in the order of the movie**: a movie followed by a step induces the map of
the movie followed by the map of the step. -/
theorem complexMap_snoc {X Y Z : OrientedTangleDiagram []} (m : Movie X Y) (σ : MovieStep Y Z) :
    Movie.complexMap F so (m.snoc σ) =
      Movie.complexMap F so m ≫ Movie.complexMap F so (single σ) :=
  ((kobLift F).map_comp _ _).trans
    (congrArg (Movie.complexMap F so m ≫ ·) (complexMap_single F so σ).symm)

attribute [local instance] movieQuiver in
/-- **Movies played one after the other induce the composite** of their maps of complexes. -/
theorem complexMap_comp {X Y Z : OrientedTangleDiagram []} (m : Movie X Y) (n : Movie Y Z) :
    Movie.complexMap F so (m.comp n) = Movie.complexMap F so m ≫ Movie.complexMap F so n :=
  (congrArg (kobLift F).map (map_comp so m n)).trans ((kobLift F).map_comp _ _)

/-- **The map on homology of a movie is induced by its map of complexes**, in every degree. -/
theorem homologyMap_complexMap {X Y : OrientedTangleDiagram []} (m : Movie X Y) (r : ℤ) :
    HomologicalComplex.homologyMap (Movie.complexMap F so m).hom r =
      Movie.homologyMap F so m r :=
  rfl

/-! ### Closed surfaces -/

/-- **The sphere induces zero**, under every functor: a circle is born and dies, a movie from
the empty diagram to itself. -/
theorem complexMap_sphere (b : Bool) : Movie.complexMap F so (sphere b) = 0 :=
  (congrArg (kobLift F).map (map_sphere so b)).trans ((kobLift F).map_zero _ _)

/-- **The torus induces twice the identity**, under every functor: a circle is born, splits
into two circles which merge again, and dies, a movie from the empty diagram to itself. -/
theorem complexMap_torus (a : Bool) : Movie.complexMap F so (torus a) = (2 : ℤ) • 𝟙 _ :=
  (congrArg (kobLift F).map (map_torus so a)).trans
    (((kobLift F).map_zsmul).trans (congrArg ((2 : ℤ) • ·) ((kobLift F).map_id _)))

/-! ### Homology -/

/-- A movie whose map of complexes is zero induces zero on homology, in every degree. -/
theorem homologyMap_eq_zero_of_complexMap {X Y : OrientedTangleDiagram []} (m : Movie X Y)
    (h : Movie.complexMap F so m = 0) (r : ℤ) : Movie.homologyMap F so m r = 0 :=
  (homologyMap_complexMap F so m r).symm.trans
    ((congrArg (fun f => HomologicalComplex.homologyMap f.hom r) h).trans
      (HomologicalComplex.homologyMap_zero _ _ r))

/-- Movies with the same map of complexes induce the same map on homology. -/
theorem homologyMap_eq_of_complexMap {X Y : OrientedTangleDiagram []} (m m' : Movie X Y)
    (h : Movie.complexMap F so m = Movie.complexMap F so m') (r : ℤ) :
    Movie.homologyMap F so m r = Movie.homologyMap F so m' r :=
  (homologyMap_complexMap F so m r).symm.trans
    ((congrArg (fun f => HomologicalComplex.homologyMap f.hom r) h).trans
      (homologyMap_complexMap F so m' r))

/-! ### Khovanov's topological field theory -/

/-- Under Khovanov's topological field theory the movie without steps of a link diagram without
crossings induces a map of complexes that is not zero. -/
theorem complexMap_nil_ne_zero {X : OrientedTangleDiagram []} (hX : X.numCrossings = 0) :
    Movie.complexMap tqft so (Movie.nil X) ≠ 0 := fun h =>
  homologyMap_nil_ne_zero so hX (homologyMap_eq_zero_of_complexMap tqft so _ h 0)

set_option maxRecDepth 100000 in
/-- **Khovanov's map of a birth.**  Under Khovanov's topological field theory the birth of a
circle in the empty diagram induces in degree `0` what the field theory makes of the matrix of
the entries of the step, and every entry is a cobordism that the field theory sends to the unit
`ι : 1 ↦ v₊` of his Frobenius algebra: the empty diagram has no circle, the diagram after the
birth has one, and the generator `1` of the group of the empty smoothing goes to the vector
`v₊` of the circle. -/
theorem complexMap_birth (b : Bool) :
    (Movie.complexMap tqft so (single (birthStep b))).hom.f 0 =
        (Mat_.lift tqft).map (entryMatrix so (birthStep b) 0) ∧
      ∀ x x', (∃ C, (birthStep b).entry x x' = Cob3l.homMk C ∧
          tqftMap C (Pi.single ∅ 1) = Pi.single ∅ 1) ∧
        Fintype.card (islandEmpty.frame.smoothing x).Loop = 0 ∧
        Fintype.card ((islandCircle b).frame.smoothing x').Loop = 1 := by
  have hc : ∀ (b : Bool) x x', Fintype.card (islandEmpty.frame.smoothing x).Loop = 0 ∧
      Fintype.card ((islandCircle b).frame.smoothing x').Loop = 1 := by
    decide +kernel
  have hι : ∀ (b : Bool) x x',
      tqftMap (PlanarCompositionSanity.whole (islandEmpty.frame.smoothing x)
        ((islandCircle b).frame.smoothing x') 0) (Pi.single ∅ 1) = Pi.single ∅ 1 := by
    intro b x x'
    funext S'
    rw [tqftMap_apply]
    revert S' x x' b
    decide +kernel
  exact ⟨complexMap_single_hom_f tqft so (birthStep b) 0, fun x x' =>
    ⟨⟨_, (entry_birthStep_deathStep b).1 x x', hι b x x'⟩, hc b x x'⟩⟩

set_option maxRecDepth 100000 in
/-- **Khovanov's map of a death.**  Under Khovanov's topological field theory the death of the
circle induces in degree `0` what the field theory makes of the matrix of the entries of the
step, and every entry is a cobordism that the field theory sends to the counit
`ε : v₊ ↦ 0, v₋ ↦ 1` of his Frobenius algebra. -/
theorem complexMap_death (b : Bool) :
    (Movie.complexMap tqft so (single (deathStep b))).hom.f 0 =
        (Mat_.lift tqft).map (entryMatrix so (deathStep b) 0) ∧
      ∀ x x', ∃ C, (deathStep b).entry x x' = Cob3l.homMk C ∧
        tqftMap C (Pi.single ∅ 1) = 0 ∧ tqftMap C (Pi.single Finset.univ 1) = Pi.single ∅ 1 := by
  have hε : ∀ (b : Bool) x x',
      tqftMap (PlanarCompositionSanity.whole ((islandCircle b).frame.smoothing x)
        (islandEmpty.frame.smoothing x') 0) (Pi.single ∅ 1) = 0 ∧
      tqftMap (PlanarCompositionSanity.whole ((islandCircle b).frame.smoothing x)
        (islandEmpty.frame.smoothing x') 0) (Pi.single Finset.univ 1) = Pi.single ∅ 1 := by
    intro b x x'
    constructor <;>
    · funext S'
      rw [tqftMap_apply]
      revert S' x x' b
      decide +kernel
  exact ⟨complexMap_single_hom_f tqft so (deathStep b) 0, fun x x' =>
    ⟨_, (entry_birthStep_deathStep b).2 x x', hε b x x'⟩⟩

/-- Under Khovanov's topological field theory the birth of a circle and the death of a circle
induce maps of complexes that are not zero, although the birth followed by the death, the
sphere, induces zero. -/
theorem complexMap_birth_death_ne_zero (b : Bool) :
    Movie.complexMap tqft so (single (birthStep b)) ≠ 0 ∧
    Movie.complexMap tqft so (single (deathStep b)) ≠ 0 :=
  ⟨fun h => (homologyMap_birth_death_ne_zero so b).1
      (homologyMap_eq_zero_of_complexMap tqft so _ h 0),
    fun h => (homologyMap_birth_death_ne_zero so b).2
      (homologyMap_eq_zero_of_complexMap tqft so _ h 0)⟩

/-- Under Khovanov's topological field theory the torus, the sphere and the movie without steps
induce three different maps of the complex of the empty diagram: the map of complexes of a
movie is not determined by its first and its last diagram. -/
theorem complexMap_ne (a b : Bool) :
    Movie.complexMap tqft so (torus a) ≠ Movie.complexMap tqft so (sphere b) ∧
    Movie.complexMap tqft so (torus a) ≠ Movie.complexMap tqft so (Movie.nil _) ∧
    Movie.complexMap tqft so (sphere b) ≠ Movie.complexMap tqft so (Movie.nil _) := by
  obtain ⟨h1, h2, h3⟩ := homologyMap_ne so a b
  exact ⟨fun h => h1 (homologyMap_eq_of_complexMap tqft so (torus a) (sphere b) h 0),
    fun h => h2 (homologyMap_eq_of_complexMap tqft so (torus a) (Movie.nil _) h 0),
    fun h => h3 (homologyMap_eq_of_complexMap tqft so (sphere b) (Movie.nil _) h 0)⟩

/-! ### Reidemeister moves -/

/-- **A Reidemeister move induces a quasi-isomorphism.**  An elementary string interaction with
a crossing on one of its two sides is a first, second or third Reidemeister move or the inverse
of one; placed into any outer diagram, the movie of this one step induces a map of complexes
that is an isomorphism on the homology in every degree, under every functor. -/
theorem quasiIso_complexMap_reidemeister {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
    {L L' : OrientedTangleDiagram s₀} (σ : LocalStep L L')
    (hσ : L.numCrossings ≠ 0 ∨ L'.numCrossings ≠ 0) (T : ∀ j, OrientedTangleDiagram (ss j))
    {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
    (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
    (hJ : D.IsRegionGluing (withActive L T) J)
    {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
    (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
    (hJ' : D.IsRegionGluing (withActive L' T) J') :
    QuasiIso (Movie.complexMap F so (single (MovieStep.act D σ T J ν hJ J' ν' hJ'))).hom :=
  (quasiIso_iff _).2 fun r => (quasiIsoAt_iff_isIso_homologyMap _ r).2
    (isIso_homologyMap_reidemeister F so D σ hσ T J ν hJ J' ν' hJ' r)

/-- **The curl closed up to a circle.**  The first Reidemeister move that removes the curl, a
diagram with one crossing, and leaves a circle induces a quasi-isomorphism under every functor,
and a map of complexes that is not zero under Khovanov's topological field theory. -/
theorem complexMap_uncurl (b a : Bool) :
    QuasiIso (Movie.complexMap F so (single (uncurlStep b a))).hom ∧
      Movie.complexMap tqft so (single (uncurlStep b a)) ≠ 0 :=
  ⟨(quasiIso_iff _).2 fun r => (quasiIsoAt_iff_isIso_homologyMap _ r).2
      ((homologyMap_uncurl F so b a).1 r),
    fun h => (homologyMap_uncurl tqft so b a).2
      (homologyMap_eq_zero_of_complexMap tqft so _ h 0)⟩

end BarNatan.MovieComplexMapSanity
