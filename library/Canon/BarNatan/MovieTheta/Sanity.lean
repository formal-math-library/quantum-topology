/-
Tests of the map of a movie on the bigraded Khovanov homology over a ring.
-/
import Canon.BarNatan.MovieTheta
import Canon.BarNatan.GradedHomology
import Canon.BarNatan.MovieHomology.Sanity
import Canon.Lemmas.BarNatan.BracketMapDegree
import Canon.Lemmas.BarNatan.GradedHomologyOver
import Canon.Lemmas.BarNatan.HomologyPartDegree
import Canon.Lemmas.BarNatan.MovieDegree
import Canon.Lemmas.BarNatan.MovieLocalChainMap
import Canon.Lemmas.BarNatan.MovieRelabelDegree

/-!
# Tests of the map of a movie on the bigraded Khovanov homology

The Euler characteristic of a movie is computed on the sphere, the torus, the disk and the
annulus, and adds up when movies are played one after the other.  Over every commutative ring
`R` the induced homomorphism on `Hⁱ` sends the classes of degree `j` to classes of degree
`j + χ`, so the map `θ` is its restriction; the maps `θ` for all `j` determine the induced
homomorphism, and no other shift of the degree is possible for a map `θ` that is not zero.

The movie without steps gives the identity, movies played one after the other give the
composite, the sphere gives zero and the torus the multiplication by `2`: on the homology of the
empty diagram, which lies in the bidegree `(0, 0)`, the torus gives zero exactly when `2 = 0` in
`R`.  Where `2 ≠ 0`, the birth of a circle is not zero from `H^{0,0}` of the empty diagram to
`H^{0,1}` of the circle, and the death of a circle is not zero from `H^{0,-1}` of the circle to
`H^{0,0}` of the empty diagram; the death is zero from every other degree.  A Reidemeister move
inside any diagram gives isomorphisms between the groups of the same bidegree.

Over the integers the groups `H^{i,j}` are the groups `BarNatan.khovanovHomologyPart` and `θ` is
the restriction of the map that the movie induces under `BarNatan.khovanovTQFT`.
-/

namespace BarNatan.MovieThetaSanity

open CategoryTheory
open MovieSanity MovieMapSanity KhovanovHomologySanity MovieHomologySanity

attribute [local instance] movieQuiver

variable (R : Type) [CommRing R]
  (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))

/-- Khovanov's topological field theory over `R` with the degrees forgotten, a functor from
`Cob³/l(∅)` to `R`-modules: the Khovanov complex `C(D)` over `R` of a diagram `D` is the complex
that it makes of the formal Khovanov complex of `D`. -/
noncomputable abbrev tqftOver : Cob3l 0 ⥤ ModuleCat.{0} R :=
  khovanovTQFTOver R ⋙ inducedFunctor GradedModuleCatB.carrier

/-! ### The Euler characteristic -/

/-- The Euler characteristic of a movie is the count used in the tests of movies. -/
theorem eulerChar_eq {X Y : OrientedTangleDiagram []} (m : Movie X Y) :
    m.eulerChar = MovieSanity.eulerChar m := by
  induction m with
  | nil => rfl
  | cons m σ ih =>
    change Movie.eulerChar m + σ.eulerChar = MovieSanity.eulerChar m + eulerStep σ
    rw [ih]
    cases σ with
    | act D σ T J ν hJ J' ν' hJ' => cases σ <;> rfl
    | relabel e r f h => rfl

/-- The movie without steps sweeps out a product, of Euler characteristic `0`, and a further
step adds its contribution. -/
theorem eulerChar_nil_snoc {X Y Z : OrientedTangleDiagram []} (m : Movie X Y)
    (σ : MovieStep Y Z) :
    (Movie.nil X).eulerChar = 0 ∧ (m.snoc σ).eulerChar = m.eulerChar + σ.eulerChar :=
  ⟨rfl, rfl⟩

/-- The second degree `j'` of the target of a family of homomorphisms, one for every
commutative ring `R` and all orders `so` of the states, from the group `H^{i,j}` of `X` over
`R` to the group `H^{i,j'}` of `Y` over `R`. -/
def thetaTarget {X Y : OrientedTangleDiagram []} {i j j' : ℤ}
    (_ : ∀ (R : Type) [CommRing R]
      (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool)),
      khovanovHomologyPartOver R X Fin.instLinearOrder (so X) i j →ₗ[R]
        khovanovHomologyPartOver R Y Fin.instLinearOrder (so Y) i j') : ℤ :=
  j'

/-- **The map `θ` raises the second degree by the Euler characteristic**: over every ring and
for all orders of the states, the map `θ` of a movie from the group `H^{i,j}` leads to the
group `H^{i,j+χ}`. -/
theorem thetaTarget_theta {X Y : OrientedTangleDiagram []} (m : Movie X Y) (i j : ℤ) :
    thetaTarget (fun R _ so => Movie.theta R so m i j) = j + m.eulerChar :=
  rfl

/-- **The degrees of the targets on the sphere, the torus and the disk.**  From the group
`H^{0,0}` the map `θ` leads to the second degree `2` for the sphere and `0` for the torus, and
to the degree `1` for the birth and for the death of a circle, a disk. -/
theorem thetaTarget_examples (a b : Bool) :
    thetaTarget (fun R _ so => Movie.theta R so (sphere b) 0 0) = 2 ∧
    thetaTarget (fun R _ so => Movie.theta R so (torus a) 0 0) = 0 ∧
    thetaTarget (fun R _ so => Movie.theta R so (single (birthStep b)) 0 0) = 1 ∧
    thetaTarget (fun R _ so => Movie.theta R so (single (deathStep b)) 0 0) = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **The degrees of the targets on the annulus and on products.**  From the group `H^{0,0}`
the map `θ` leads to the second degree `-1` for the saddle that splits a circle and for the
saddle that merges two circles, and to the degree `0` for a first Reidemeister move and for a
relabelling. -/
theorem thetaTarget_step_examples (a b : Bool) :
    thetaTarget (fun R _ so => Movie.theta R so (single (splitStep a)) 0 0) = -1 ∧
    thetaTarget (fun R _ so => Movie.theta R so (single (mergeStep a)) 0 0) = -1 ∧
    thetaTarget (fun R _ so => Movie.theta R so (single (uncurlStep b a)) 0 0) = 0 ∧
    thetaTarget (fun R _ so => Movie.theta R so (single (circleToRing a)) 0 0) = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **A sphere beside any diagram.**  A circle that is born and dies in a hole without marked
points of any planar arc diagram, whatever the other holes contain, sweeps out a sphere beside
the product surface: the Euler characteristic of the movie is `2`, and its map `θ` leads from
the group `H^{i,j}` to the group `H^{i,j+2}`. -/
theorem thetaTarget_birth_death {d : ℕ} {ss : Fin d → List Bool}
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [] ss) []) (b : Bool)
    (T : ∀ j, OrientedTangleDiagram (ss j))
    {m : ℕ} (J : D.PieceRegion (withActive empty T) → Fin m)
    (ν : Fin (Fintype.card (D.SeamLoop (withActive empty T))) ≃ D.SeamLoop (withActive empty T))
    (hJ : D.IsRegionGluing (withActive empty T) J)
    {m' : ℕ} (J' : D.PieceRegion (withActive (circle b) T) → Fin m')
    (ν' : Fin (Fintype.card (D.SeamLoop (withActive (circle b) T))) ≃
      D.SeamLoop (withActive (circle b) T))
    (hJ' : D.IsRegionGluing (withActive (circle b) T) J') (i j : ℤ) :
    thetaTarget (fun R _ so => Movie.theta R so (((Movie.nil _).snoc
      (MovieStep.act D (.birth b) T J ν hJ J' ν' hJ')).snoc
      (MovieStep.act D (.death b) T J' ν' hJ' J ν hJ)) i j) = j + 2 :=
  rfl

/-- **A saddle inside any diagram** sweeps out a band beside the product surface: the Euler
characteristic of the movie of a single saddle, in a hole with four marked points of any planar
arc diagram and whatever the other holes contain, is `-1`, and its map `θ` leads from the group
`H^{i,j}` to the group `H^{i,j-1}`. -/
theorem thetaTarget_saddle {d : ℕ} {ss : Fin d → List Bool} (a : Bool)
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, !a, a, !a] ss) [])
    (T : ∀ j, OrientedTangleDiagram (ss j))
    {m : ℕ} (J : D.PieceRegion (withActive (OrientedTangleDiagram.flat a) T) → Fin m)
    (ν : Fin (Fintype.card (D.SeamLoop (withActive (OrientedTangleDiagram.flat a) T))) ≃
      D.SeamLoop (withActive (OrientedTangleDiagram.flat a) T))
    (hJ : D.IsRegionGluing (withActive (OrientedTangleDiagram.flat a) T) J)
    {m' : ℕ} (J' : D.PieceRegion (withActive (OrientedTangleDiagram.turnback a) T) → Fin m')
    (ν' : Fin (Fintype.card (D.SeamLoop (withActive (OrientedTangleDiagram.turnback a) T))) ≃
      D.SeamLoop (withActive (OrientedTangleDiagram.turnback a) T))
    (hJ' : D.IsRegionGluing (withActive (OrientedTangleDiagram.turnback a) T) J') (i j : ℤ) :
    thetaTarget (fun R _ so => Movie.theta R so ((Movie.nil _).snoc
      (MovieStep.act D (.saddle a) T J ν hJ J' ν' hJ')) i j) = j + -1 :=
  rfl

/-- **The Euler characteristic adds up** when movies are played one after the other. -/
theorem eulerChar_comp {X Y Z : OrientedTangleDiagram []} (m : Movie X Y) (n : Movie Y Z) :
    Movie.eulerChar (m.comp n) = m.eulerChar + n.eulerChar := by
  rw [eulerChar_eq, eulerChar_eq, eulerChar_eq]
  exact (comp_count m n).2

/-! ### The degree -/

/-- **The degree of the entries of an elementary string interaction.**  Every entry, from the
smoothing in a state `t` to the smoothing in a state `u`, is homogeneous; its degree is the
difference of the degree shifts of the two smoothings plus the Euler characteristic of the
interaction: `0` for a Reidemeister move, `1` for the birth and for the death of a circle and
`-1` for a saddle. -/
theorem entry_mem_homogeneous {s : List Bool} {L L' : OrientedTangleDiagram s}
    (σ : LocalStep L L') (t : L.State) (u : L'.State) :
    σ.entry t u ∈ Cob3l.homogeneous (L.smoothing t) (L'.smoothing u)
      (LocalEquiv.grade L t - LocalEquiv.grade L' u + σ.eulerChar) :=
  LocalStep.entry_mem_homogeneous σ t u

/-- **The degree of the entries of a step of a movie.**  Every entry of the chain map of a step,
from the smoothing in a state `a` of the diagram before the step to the smoothing in a state
`a'` of the diagram after it, is homogeneous; its degree is the difference of the degree shifts
of the two smoothings plus the Euler characteristic of the step. -/
theorem stepEntry_mem_homogeneous : ∀ {X Y : OrientedTangleDiagram []} (σ : MovieStep X Y)
    (a : X.State) (a' : Y.State),
    σ.entry a a' ∈ Cob3l.homogeneous (X.smoothing a) (Y.smoothing a')
      (LocalEquiv.grade X a - LocalEquiv.grade Y a' + σ.eulerChar)
  | _, _, .act D σ T J ν hJ J' ν' hJ', a, a' =>
    D.actEntry_mem_homogeneous σ.entry T J ν hJ J' ν' hJ' σ.eulerChar
      (entry_mem_homogeneous σ) a a'
  | _, _, .relabel e r π h, a, a' =>
    (add_zero (LocalEquiv.grade _ a - LocalEquiv.grade _ a')).symm ▸
      relabelEntry_mem_homogeneous e r π h a a'

/-- **The chain map of a movie is homogeneous.**  The matrix entries of the chain map of a movie
from `X` to `Y` are homogeneous of degree `(n₊(X) - n₋(X)) - (n₊(Y) - n₋(Y))` plus the Euler
characteristic of the surface that the movie sweeps out. -/
theorem map_f_mem_homogeneous {X Y : OrientedTangleDiagram []} (m : Movie X Y) (i : ℤ)
    (p : (((toKob 0).obj (khovanovBracket X Fin.instLinearOrder (so X))).obj.X i).ι)
    (p' : (((toKob 0).obj (khovanovBracket Y Fin.instLinearOrder (so Y))).obj.X i).ι) :
    ((m.map so).hom.f i) p p' ∈ Cob3l.homogeneous _ _
      ((X.numPositive : ℤ) - X.numNegative - ((Y.numPositive : ℤ) - Y.numNegative) +
        m.eulerChar) := 
  Movie.map_f_mem_homogeneous_of_steps so (fun _ _ σ => σ.eulerChar)
    (fun _ _ m => Movie.eulerChar m) (fun _ => rfl) (fun _ _ _ _ _ => rfl)
    (fun _ _ σ a a' => stepEntry_mem_homogeneous σ a a') m i p p'

/-- **The induced map shifts the second degree by the Euler characteristic**, over every
commutative ring `R`: the homomorphism that a movie from `X` to `Y` induces on `Hⁱ` under
Khovanov's topological field theory over `R` sends the classes of `H^{i,j}(X)`, those of the
cycles of degree `j`, to classes of `H^{i,j+χ}(Y)`, where `χ` is the Euler characteristic of the
surface that the movie sweeps out. -/
theorem homologyMap_mem {X Y : OrientedTangleDiagram []} (m : Movie X Y) (i j : ℤ)
    (x : (homology (tqftOver R) i).obj
      ⟨(toKob 0).obj (khovanovBracket X Fin.instLinearOrder (so X))⟩)
    (hx : x ∈ khovanovHomologyPartOver R X Fin.instLinearOrder (so X) i j) :
    (Movie.homologyMap (tqftOver R) so m i).hom x ∈
      khovanovHomologyPartOver R Y Fin.instLinearOrder (so Y) i (j + m.eulerChar) := 
  Movie.homologyMap_mem R so m i j x hx

/-! ### The restriction of the induced map -/

/-- **The map `θ` is the restriction of the induced map**, over every commutative ring `R`: on
a class of degree `j` its value is the value of the homomorphism that the chain map of the movie
induces on `Hⁱ` under Khovanov's topological field theory over `R`. -/
theorem coe_theta {X Y : OrientedTangleDiagram []} (m : Movie X Y) (i j : ℤ)
    (x : khovanovHomologyPartOver R X Fin.instLinearOrder (so X) i j) :
    (Movie.theta R so m i j x : (homology (tqftOver R) i).obj
        ⟨(toKob 0).obj (khovanovBracket Y Fin.instLinearOrder (so Y))⟩) =
      (Movie.homologyMap (tqftOver R) so m i).hom x := by
  rfl

/-! ### Movies played one after the other -/

/-- **The movie without steps gives the identity** of every group `H^{i,j}`. -/
theorem theta_nil (X : OrientedTangleDiagram []) (i j : ℤ)
    (x : khovanovHomologyPartOver R X Fin.instLinearOrder (so X) i j) :
    (Movie.theta R so (Movie.nil X) i j x : (homology (tqftOver R) i).obj
        ⟨(toKob 0).obj (khovanovBracket X Fin.instLinearOrder (so X))⟩) = x :=
  (coe_theta R so _ i j x).trans
    (congrArg (fun f => f.hom (x : (homology (tqftOver R) i).obj
      ⟨(toKob 0).obj (khovanovBracket X Fin.instLinearOrder (so X))⟩))
      (homologyMap_nil (tqftOver R) so X i))

/-- **Movies played one after the other give the composite**: `θ` of the first movie, from the
degree `j` to the degree `j + χ`, is followed by `θ` of the second movie from the degree
`j + χ`. -/
theorem theta_comp {X Y Z : OrientedTangleDiagram []} (m : Movie X Y) (n : Movie Y Z) (i j : ℤ)
    (x : khovanovHomologyPartOver R X Fin.instLinearOrder (so X) i j) :
    (Movie.theta R so (m.comp n) i j x : (homology (tqftOver R) i).obj
        ⟨(toKob 0).obj (khovanovBracket Z Fin.instLinearOrder (so Z))⟩) =
      Movie.theta R so n i (j + m.eulerChar) (Movie.theta R so m i j x) := by
  rw [coe_theta, coe_theta, coe_theta, homologyMap_comp]
  rfl

/-! ### The sphere and the torus -/

/-- **The sphere gives zero** in every bidegree, over every ring: a circle is born and dies.
The Euler characteristic of the movie is `2`, so the zero map leads from the degree `j` to the
degree `j + 2`. -/
theorem theta_sphere (b : Bool) (i j : ℤ) :
    (sphere b).eulerChar = 2 ∧ Movie.theta R so (sphere b) i j = 0 := by
  refine ⟨rfl, LinearMap.ext fun x => Subtype.ext ?_⟩
  rw [coe_theta, homologyMap_sphere]
  rfl

/-- **The torus gives the multiplication by `2`** in every bidegree, over every ring; its Euler
characteristic is `0`, and the second degree is kept. -/
theorem theta_torus (a : Bool) (i j : ℤ)
    (x : khovanovHomologyPartOver R islandEmpty.frame Fin.instLinearOrder (so _) i j) :
    (torus a).eulerChar = 0 ∧
    (Movie.theta R so (torus a) i j x : (homology (tqftOver R) i).obj
        ⟨(toKob 0).obj (khovanovBracket islandEmpty.frame Fin.instLinearOrder (so _))⟩) =
      (2 : R) • (x : (homology (tqftOver R) i).obj
        ⟨(toKob 0).obj (khovanovBracket islandEmpty.frame Fin.instLinearOrder (so _))⟩) := by
  refine ⟨rfl, ?_⟩
  rw [coe_theta, homologyMap_torus, ModuleCat.hom_zsmul, LinearMap.smul_apply,
    ← Int.cast_smul_eq_zsmul R]
  exact congrArg (· • _) (Int.cast_ofNat 2)

/-! ### The empty diagram -/

/-- The homology over `R` of the empty diagram lies in the bidegree `(0, 0)`: every class of
`H⁰` has the degree `0`, and in another degree `j` only zero. -/
theorem khovanovHomologyPartOver_islandEmpty :
    khovanovHomologyPartOver R islandEmpty.frame Fin.instLinearOrder (so _) 0 0 = ⊤ ∧
    ∀ j : ℤ, j ≠ 0 →
      khovanovHomologyPartOver R islandEmpty.frame Fin.instLinearOrder (so _) 0 j = ⊥ :=
  khovanovHomologyPartOver_of_crossingless R _ (numCrossings_examples true true).1
    (Prod.mk.inj ((counts_frame _).trans (count_examples true true).1)).2 _ _

/-- A movie that begins with the empty diagram and whose map `θ` from the bidegree `(0, 0)`
vanishes induces zero on `H⁰`, which lies in that bidegree. -/
theorem homologyMap_eq_zero_of_theta_eq_zero {Y : OrientedTangleDiagram []}
    (m : Movie islandEmpty.frame Y) (h : Movie.theta R so m 0 0 = 0) :
    Movie.homologyMap (tqftOver R) so m 0 = 0 :=
  ModuleCat.hom_ext (LinearMap.ext fun x =>
    (coe_theta R so m 0 0
      ⟨x, (khovanovHomologyPartOver_islandEmpty R so).1 ▸ Submodule.mem_top⟩).symm.trans
      (congrArg (fun f : _ →ₗ[R] _ => ((f ⟨x, (khovanovHomologyPartOver_islandEmpty R so).1 ▸
        Submodule.mem_top⟩ : khovanovHomologyPartOver R Y Fin.instLinearOrder (so Y) 0
          (0 + m.eulerChar)) : (homology (tqftOver R) 0).obj
        ⟨(toKob 0).obj (khovanovBracket Y Fin.instLinearOrder (so Y))⟩)) h))

/-- **The torus sees the ground ring.**  On the group `H^{0,0}` of the empty diagram, which is
all of its homology, the torus gives zero exactly when `2 = 0` in `R`. -/
theorem theta_torus_eq_zero_iff (a : Bool) :
    Movie.theta R so (torus a) 0 0 = 0 ↔ (2 : R) = 0 := by
  refine ⟨fun h => ?_, fun h => LinearMap.ext fun x => Subtype.ext ?_⟩
  · have h1 := homologyMap_eq_zero_of_theta_eq_zero R so (torus a) h
    rw [homologyMap_torus] at h1
    exact (Int.cast_ofNat 2).symm.trans (intCast_eq_zero_of_zsmul_id_homology_eq_zero R
      (numCrossings_examples true true).1 Fin.instLinearOrder (so _) h1)
  · rw [(theta_torus R so a 0 0 x).2, h, zero_smul]
    rfl

/-- Over the integers modulo `2` the torus gives zero in every bidegree, and over a ring in
which `2 ≠ 0`, such as the integers and the rational numbers, it does not. -/
theorem theta_torus_examples (a : Bool) (i j : ℤ) :
    Movie.theta (ZMod 2) so (torus a) i j = 0 ∧ Movie.theta ℤ so (torus a) 0 0 ≠ 0 ∧
      Movie.theta ℚ so (torus a) 0 0 ≠ 0 := by
  refine ⟨LinearMap.ext fun x => Subtype.ext ?_,
    fun h => two_ne_zero ((theta_torus_eq_zero_iff ℤ so a).1 h),
    fun h => two_ne_zero ((theta_torus_eq_zero_iff ℚ so a).1 h)⟩
  rw [(theta_torus (ZMod 2) so a i j x).2, show (2 : ZMod 2) = 0 from rfl, zero_smul]
  rfl

/-- **The empty diagram.**  Its homology over `R` lies in the bidegree `(0, 0)`: the group
`H^{0,0}` is all of `H⁰`, and the groups `H^{0,j}` with `j ≠ 0` are zero.  Over every ring other
than the zero ring the movie without steps is not zero on `H^{0,0}`: this group is not zero. -/
theorem theta_nil_ne_zero [Nontrivial R] :
    khovanovHomologyPartOver R islandEmpty.frame Fin.instLinearOrder (so _) 0 0 = ⊤ ∧
    (∀ j : ℤ, j ≠ 0 →
      khovanovHomologyPartOver R islandEmpty.frame Fin.instLinearOrder (so _) 0 j = ⊥) ∧
    Movie.theta R so (Movie.nil islandEmpty.frame) 0 0 ≠ 0 := by
  refine ⟨(khovanovHomologyPartOver_islandEmpty R so).1,
    (khovanovHomologyPartOver_islandEmpty R so).2, fun h => ?_⟩
  have h1 := homologyMap_eq_zero_of_theta_eq_zero R so _ h
  rw [homologyMap_nil] at h1
  have h2 := intCast_eq_zero_of_zsmul_id_homology_eq_zero R (n := 1)
    (numCrossings_examples true true).1 Fin.instLinearOrder (so _) ((one_smul ℤ _).trans h1)
  exact one_ne_zero (Int.cast_one.symm.trans h2)

/-! ### The birth and the death of a circle -/

/-- The torus after the birth of its circle: the circle splits into two circles, which merge
again, and the circle dies. -/
def torusAfterBirth (a : Bool) : Movie (islandCircle (!a)).frame islandEmpty.frame :=
  (((((single (circleToRing a)).snoc (splitStep a)).snoc (ringToBand a)).snoc
    (mergeStep (!a))).snoc (bandToCircle (!a))).snoc (deathStep (!a))

/-- The torus before the death of its circle: a circle is born and splits into two circles,
which merge again. -/
def torusBeforeDeath (a : Bool) : Movie islandEmpty.frame (islandCircle (!a)).frame :=
  (((((single (birthStep (!a))).snoc (circleToRing a)).snoc (splitStep a)).snoc
    (ringToBand a)).snoc (mergeStep (!a))).snoc (bandToCircle (!a))

/-- The torus is the birth of a circle followed by a movie of Euler characteristic `-1`, and a
movie of Euler characteristic `-1` followed by the death of a circle. -/
theorem torus_eq_comp (a : Bool) :
    torus a = (single (birthStep (!a))).comp (torusAfterBirth a) ∧
    (torusAfterBirth a).eulerChar = -1 ∧
    torus a = (torusBeforeDeath a).comp (single (deathStep (!a))) ∧
    (torusBeforeDeath a).eulerChar = -1 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A map `θ` that vanishes from the degree `j'` vanishes on the classes of every degree equal
to `j'`. -/
theorem coe_theta_eq_zero {X Y : OrientedTangleDiagram []} (m : Movie X Y) (i : ℤ) {j j' : ℤ}
    (hj : j = j') (h : Movie.theta R so m i j' = 0)
    (x : khovanovHomologyPartOver R X Fin.instLinearOrder (so X) i j) :
    (Movie.theta R so m i j x : (homology (tqftOver R) i).obj
        ⟨(toKob 0).obj (khovanovBracket Y Fin.instLinearOrder (so Y))⟩) = 0 := by
  subst hj
  rw [h]
  rfl

/-- **The birth of a circle** has the Euler characteristic `1`, that of a disk, and over a ring
in which `2 ≠ 0` it is not zero from the bidegree `(0, 0)` of the empty diagram to the bidegree
`(0, 1)` of the circle: the torus begins with the birth of a circle and is not zero. -/
theorem theta_birth_ne_zero (h2 : (2 : R) ≠ 0) (b : Bool) :
    (single (birthStep b)).eulerChar = 1 ∧ Movie.theta R so (single (birthStep b)) 0 0 ≠ 0 := by
  have key : ∀ a : Bool, Movie.theta R so (single (birthStep (!a))) 0 0 ≠ 0 := fun a h => by
    refine h2 ((theta_torus_eq_zero_iff R so a).1 (LinearMap.ext fun x => Subtype.ext ?_))
    have h3 := theta_comp R so (single (birthStep (!a))) (torusAfterBirth a) 0 0 x
    rw [h, LinearMap.zero_apply, map_zero] at h3
    exact (torus_eq_comp a).1 ▸ h3
  refine ⟨rfl, ?_⟩
  cases b
  · exact key true
  · exact key false

/-- **The death of a circle** has the Euler characteristic `1`; over a ring in which `2 ≠ 0` it
is not zero from the bidegree `(0, -1)` of the circle to the bidegree `(0, 0)` of the empty
diagram, since the torus ends with the death of a circle and is not zero; and over every ring
it is zero from every other degree `j`, since it leads to the degree `j + 1` of the empty
diagram. -/
theorem theta_death (b : Bool) :
    (single (deathStep b)).eulerChar = 1 ∧
    ((2 : R) ≠ 0 → Movie.theta R so (single (deathStep b)) 0 (-1) ≠ 0) ∧
    ∀ j : ℤ, j ≠ -1 → Movie.theta R so (single (deathStep b)) 0 j = 0 := by
  have key : ∀ a : Bool, (2 : R) ≠ 0 →
      Movie.theta R so (single (deathStep (!a))) 0 (-1) ≠ 0 := fun a h2 h =>
    h2 ((theta_torus_eq_zero_iff R so a).1 (LinearMap.ext fun x => Subtype.ext
      (((torus_eq_comp a).2.2.1 ▸ theta_comp R so (torusBeforeDeath a)
        (single (deathStep (!a))) 0 0 x).trans
        (coe_theta_eq_zero R so _ 0 ((zero_add _).trans (torus_eq_comp a).2.2.2) h _))))
  refine ⟨rfl, ?_, fun j hj => LinearMap.ext fun x => Subtype.ext ((Submodule.mem_bot R).1
    ((khovanovHomologyPartOver_islandEmpty R so).2 (j + (single (deathStep b)).eulerChar)
      (fun h => hj (eq_neg_of_add_eq_zero_left h)) ▸
      (Movie.theta R so (single (deathStep b)) 0 j x).2))⟩
  cases b
  · exact key true
  · exact key false

/-! ### The direct sum of the groups of each degree -/

/-- **`Hⁱ` is the direct sum of the groups `H^{i,j}`, and the maps `θ` determine the induced
map.**  Over every ring the homology in degree `i` of the Khovanov complex of a diagram is the
internal direct sum of its submodules `H^{i,j}`, so the homomorphism that a movie induces on
`Hⁱ` is the only homomorphism that agrees with `θ` on the classes of every degree `j`. -/
theorem eq_homologyMap_of_forall_theta {X Y : OrientedTangleDiagram []} (m : Movie X Y) (i : ℤ) :
    DirectSum.IsInternal
      (fun j : ℤ => khovanovHomologyPartOver R X Fin.instLinearOrder (so X) i j) ∧
    ∀ f : (homology (tqftOver R) i).obj
          ⟨(toKob 0).obj (khovanovBracket X Fin.instLinearOrder (so X))⟩ →ₗ[R]
        (homology (tqftOver R) i).obj
          ⟨(toKob 0).obj (khovanovBracket Y Fin.instLinearOrder (so Y))⟩,
      (∀ (j : ℤ) (x : khovanovHomologyPartOver R X Fin.instLinearOrder (so X) i j),
        f x = Movie.theta R so m i j x) →
      f = (Movie.homologyMap (tqftOver R) so m i).hom := by
  have hI := isInternal_khovanovHomologyPartOver R X Fin.instLinearOrder (so X) i
  refine ⟨hI, fun f hf => LinearMap.ext fun x => ?_⟩
  have hx : x ∈ ⨆ j, khovanovHomologyPartOver R X Fin.instLinearOrder (so X) i j :=
    hI.submodule_iSup_eq_top ▸ Submodule.mem_top
  refine Submodule.iSup_induction _
    (motive := fun x => f x = (Movie.homologyMap (tqftOver R) so m i).hom x) hx
    (fun j y hy => ?_) ?_ ?_
  · exact (hf j ⟨y, hy⟩).trans (coe_theta R so m i j ⟨y, hy⟩)
  · exact (f.map_zero).trans (Movie.homologyMap (tqftOver R) so m i).hom.map_zero.symm
  · intro a b ha hb
    exact (f.map_add a b).trans ((congrArg₂ (· + ·) ha hb).trans
      ((Movie.homologyMap (tqftOver R) so m i).hom.map_add a b).symm)

/-- A class that has two different degrees is zero. -/
theorem eq_zero_of_mem_of_mem (D : OrientedTangleDiagram []) (lo : LinearOrder D.Crossing)
    (so : LinearOrder D.State) (i : ℤ) {j j' : ℤ} (h : j ≠ j')
    {y : (homology (tqftOver R) i).obj ⟨(toKob 0).obj (khovanovBracket D lo so)⟩}
    (hy : y ∈ khovanovHomologyPartOver R D lo so i j)
    (hy' : y ∈ khovanovHomologyPartOver R D lo so i j') : y = 0 :=
  Submodule.disjoint_def.1
    ((isInternal_khovanovHomologyPartOver R D lo so i).submodule_iSupIndep.pairwiseDisjoint h)
    y hy hy'

/-- A movie whose maps `θ` all vanish in the homological degree `i` induces zero on `Hⁱ`. -/
theorem homologyMap_eq_zero_of_forall_theta {X Y : OrientedTangleDiagram []} (m : Movie X Y)
    (i : ℤ) (h : ∀ j : ℤ, Movie.theta R so m i j = 0) :
    Movie.homologyMap (tqftOver R) so m i = 0 :=
  ModuleCat.hom_ext ((eq_homologyMap_of_forall_theta R so m i).2 0 fun j x =>
    (congrArg (fun f : _ →ₗ[R] _ => ((f x :
      khovanovHomologyPartOver R Y Fin.instLinearOrder (so Y) i (j + m.eulerChar)) :
      (homology (tqftOver R) i).obj
        ⟨(toKob 0).obj (khovanovBracket Y Fin.instLinearOrder (so Y))⟩)) (h j)).symm).symm

/-- **The shift of the degree is forced.**  If some map `θ` of a movie in the homological degree
`i` is not zero and, for an integer `d`, the homomorphism that the movie induces on `Hⁱ` sends
the classes of every degree `j` to classes of degree `j + d`, then `d` is the Euler
characteristic of the movie. -/
theorem eq_eulerChar_of_forall_mem {X Y : OrientedTangleDiagram []} (m : Movie X Y) (i j₀ : ℤ)
    (h0 : Movie.theta R so m i j₀ ≠ 0) (d : ℤ)
    (hd : ∀ (j : ℤ), ∀ x ∈ khovanovHomologyPartOver R X Fin.instLinearOrder (so X) i j,
      (Movie.homologyMap (tqftOver R) so m i).hom x ∈
        khovanovHomologyPartOver R Y Fin.instLinearOrder (so Y) i (j + d)) :
    d = m.eulerChar := by
  by_contra hne
  refine h0 (LinearMap.ext fun x => Subtype.ext ?_)
  rw [coe_theta]
  exact eq_zero_of_mem_of_mem R Y Fin.instLinearOrder (so Y) i
    (fun h => hne (add_left_cancel h)) (hd j₀ x x.2) (homologyMap_mem R so m i j₀ x x.2)

/-- The homomorphism that the birth of a circle induces on `H⁰` over a ring in which `2 ≠ 0`
does not send the classes of degree `0` to classes of degree `0`: without the shift by the Euler
characteristic the map `θ` of the birth, which is not zero, would not be defined. -/
theorem not_forall_homologyMap_birth_mem (h2 : (2 : R) ≠ 0) (b : Bool) :
    Movie.theta R so (single (birthStep b)) 0 0 ≠ 0 ∧
    ¬ ∀ x ∈ khovanovHomologyPartOver R islandEmpty.frame Fin.instLinearOrder (so _) 0 0,
      (Movie.homologyMap (tqftOver R) so (single (birthStep b)) 0).hom x ∈
        khovanovHomologyPartOver R (islandCircle b).frame Fin.instLinearOrder (so _) 0 0 :=
  ⟨(theta_birth_ne_zero R so h2 b).2, fun h => (theta_birth_ne_zero R so h2 b).2
    (LinearMap.ext fun x => Subtype.ext ((coe_theta R so _ 0 0 x).trans
      (eq_zero_of_mem_of_mem R _ Fin.instLinearOrder (so _) 0 (j := 0) (j' := 0 + 1) (by decide)
        (h x x.2) (homologyMap_mem R so (single (birthStep b)) 0 0 x x.2))))⟩

/-! ### Reidemeister moves -/

/-- A movie that induces an injective homomorphism on `Hⁱ` gives injective maps `θ`. -/
theorem theta_injective {X Y : OrientedTangleDiagram []} (m : Movie X Y) (i j : ℤ)
    (h : Function.Injective (Movie.homologyMap (tqftOver R) so m i).hom) :
    Function.Injective (Movie.theta R so m i j) := fun x y hxy =>
  Subtype.ext (h (((coe_theta R so m i j x).symm.trans
    (congrArg Subtype.val hxy)).trans (coe_theta R so m i j y)))

/-- **A movie that induces an isomorphism on `Hⁱ` gives isomorphisms of the groups `H^{i,j}`**:
every map `θ` is bijective, from the classes of degree `j` onto the classes of degree `j + χ`,
since `Hⁱ` of either diagram is the direct sum of the submodules of its classes of each
degree. -/
theorem theta_bijective {X Y : OrientedTangleDiagram []} (m : Movie X Y) (i j : ℤ)
    (h : Function.Bijective (Movie.homologyMap (tqftOver R) so m i).hom) :
    Function.Bijective (Movie.theta R so m i j) := by
  refine ⟨theta_injective R so m i j h.1, fun y => ?_⟩
  obtain ⟨x, hx⟩ := h.2 y.1
  have hX := (isInternal_khovanovHomologyPartOver R X Fin.instLinearOrder (so X)
    i).submodule_iSup_eq_top
  have hY := (isInternal_khovanovHomologyPartOver R Y Fin.instLinearOrder (so Y)
    i).submodule_iSupIndep (j + m.eulerChar)
  have hx' : x ∈ khovanovHomologyPartOver R X Fin.instLinearOrder (so X) i j ⊔
      ⨆ (k) (_ : k ≠ j), khovanovHomologyPartOver R X Fin.instLinearOrder (so X) i k := by
    rw [← iSup_split_single, hX]
    exact Submodule.mem_top
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx'
  have hle : (⨆ (k) (_ : k ≠ j), khovanovHomologyPartOver R X Fin.instLinearOrder (so X) i k) ≤
      (⨆ (k) (_ : k ≠ j + m.eulerChar),
        khovanovHomologyPartOver R Y Fin.instLinearOrder (so Y) i k).comap
        (Movie.homologyMap (tqftOver R) so m i).hom :=
    iSup₂_le fun k hk z hz => Submodule.mem_iSup_of_mem (k + m.eulerChar)
      (Submodule.mem_iSup_of_mem (fun e => hk (add_right_cancel e))
        (homologyMap_mem R so m i k z hz))
  have hsum : (Movie.homologyMap (tqftOver R) so m i).hom a +
      (Movie.homologyMap (tqftOver R) so m i).hom b = y.1 :=
    ((Movie.homologyMap (tqftOver R) so m i).hom.map_add a b).symm.trans hx
  have hzero : (Movie.homologyMap (tqftOver R) so m i).hom b = 0 := by
    refine Submodule.disjoint_def.1 hY _ ?_ (hle hb)
    rw [eq_sub_of_add_eq' hsum]
    exact Submodule.sub_mem _ y.2 (homologyMap_mem R so m i j a ha)
  refine ⟨⟨a, ha⟩, Subtype.ext ?_⟩
  rw [coe_theta]
  rw [hzero, add_zero] at hsum
  exact hsum

/-- **Reidemeister moves keep the bigraded groups.**  An elementary string interaction with a
crossing on one of its sides is the removal or the addition of a curl with either crossing, a
tangency move or a triple point move.  Inside any outer diagram it has the Euler characteristic
`0` and gives, over every ring, an isomorphism from the group `H^{i,j}` of the diagram before
the move onto the group `H^{i,j}` of the diagram after it, for all `i` and `j`. -/
theorem theta_reidemeister_bijective {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
    {L L' : OrientedTangleDiagram s₀} (σ : LocalStep L L')
    (hσ : L.numCrossings ≠ 0 ∨ L'.numCrossings ≠ 0) (T : ∀ j, OrientedTangleDiagram (ss j))
    {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
    (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
    (hJ : D.IsRegionGluing (withActive L T) J)
    {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
    (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
    (hJ' : D.IsRegionGluing (withActive L' T) J') (i j : ℤ) :
    (single (MovieStep.act D σ T J ν hJ J' ν' hJ')).eulerChar = 0 ∧
      Function.Bijective
        (Movie.theta R so (single (MovieStep.act D σ T J ν hJ J' ν' hJ')) i j) := by
  have := isIso_homologyMap_reidemeister (tqftOver R) so D σ hσ T J ν hJ J' ν' hJ' i
  refine ⟨?_, theta_bijective R so _ i j (ConcreteCategory.bijective_of_isIso _)⟩
  cases σ with
  | birth b => exact (hσ.elim (fun h => h rfl) fun h => h rfl).elim
  | death b => exact (hσ.elim (fun h => h rfl) fun h => h rfl).elim
  | saddle a => exact (hσ.elim (fun h => h rfl) fun h => h rfl).elim
  | _ => rfl

/-- **The removal of a curl keeps the bidegree**: for either crossing of the curl, the move that
removes the curl of the closed curl gives, over every ring and for all `i` and `j`, an
isomorphism from `H^{i,j}` of the closed curl onto `H^{i,j}` of the closed strand, a circle. -/
theorem theta_uncurl_bijective (b a : Bool) (i j : ℤ) :
    (single (uncurlStep b a)).eulerChar = 0 ∧
      Function.Bijective (Movie.theta R so (single (uncurlStep b a)) i j) :=
  have := (homologyMap_uncurl (tqftOver R) so b a).1 i
  ⟨rfl, theta_bijective R so _ i j (ConcreteCategory.bijective_of_isIso _)⟩

/-! ### The integers -/

/-- The classes of the homogeneous cycles of degree `q` in the homology in degree `i` of the
complex that a functor `G` from `Cob³/l(∅)` to graded `R`-modules, additive once the degrees are
forgotten, makes of a formal complex `Ω`. -/
noncomputable def partOf (G : Cob3l 0 ⥤ InducedCategory (ModuleCat.{0} R)
      (GradedModuleCatB.carrier (R := R)))
    [(G ⋙ inducedFunctor GradedModuleCatB.carrier).Additive] (Ω : Kom (Mat_ (Cob3l 0)))
    (i q : ℤ) :
    Submodule R ((homology (G ⋙ inducedFunctor GradedModuleCatB.carrier) i).obj ⟨Ω⟩) :=
  ((⨅ p : (Ω.obj.X i).ι, Submodule.comap
      (Limits.biproduct.π (fun p => (G ⋙ GradedModuleCatB.forget).obj ((Ω.obj.X i).X p)) p).hom
      ((G.obj ((Ω.obj.X i).X p)).part q)).comap
    ((((Mat_.lift (G ⋙ GradedModuleCatB.forget)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj Ω.obj).iCycles i).hom).map
    ((((Mat_.lift (G ⋙ GradedModuleCatB.forget)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj Ω.obj).homologyπ i).hom

/-- For Khovanov's topological field theory over `R` these are the classes of which the groups
`H^{i,j}` over `R` are made, and for Khovanov's topological field theory those of which the
groups `BarNatan.khovanovHomologyPart` are made. -/
theorem partOf_eq (Ω : Kom (Mat_ (Cob3l 0))) (i q : ℤ) :
    partOf R (khovanovTQFTOver R) Ω i q = homologyPartOver R Ω i q ∧
      partOf ℤ khovanovTQFT Ω i q = homologyPart Ω i q :=
  ⟨rfl, rfl⟩

/-- Equal functors give the same classes of homogeneous cycles. -/
theorem partOf_heq {G G' : Cob3l 0 ⥤ InducedCategory (ModuleCat.{0} R)
      (GradedModuleCatB.carrier (R := R))} (hG : G = G')
    [(G ⋙ inducedFunctor GradedModuleCatB.carrier).Additive]
    [(G' ⋙ inducedFunctor GradedModuleCatB.carrier).Additive] (Ω : Kom (Mat_ (Cob3l 0)))
    (i q : ℤ) : HEq (partOf R G Ω i q) (partOf R G' Ω i q) := by
  subst hG
  rfl

/-- Equal functors give the same restrictions of the map of a movie on homology to the classes
of the homogeneous cycles. -/
theorem restrict_heq {G G' : Cob3l 0 ⥤ InducedCategory (ModuleCat.{0} R)
      (GradedModuleCatB.carrier (R := R))} (hG : G = G')
    [(G ⋙ inducedFunctor GradedModuleCatB.carrier).Additive]
    [(G' ⋙ inducedFunctor GradedModuleCatB.carrier).Additive]
    {X Y : OrientedTangleDiagram []} (m : Movie X Y) (i q q' : ℤ)
    (h : ∀ x ∈ partOf R G ((toKob 0).obj (khovanovBracket X Fin.instLinearOrder (so X))) i q,
      (Movie.homologyMap (G ⋙ inducedFunctor GradedModuleCatB.carrier) so m i).hom x ∈
        partOf R G ((toKob 0).obj (khovanovBracket Y Fin.instLinearOrder (so Y))) i q')
    (h' : ∀ x ∈ partOf R G' ((toKob 0).obj (khovanovBracket X Fin.instLinearOrder (so X))) i q,
      (Movie.homologyMap (G' ⋙ inducedFunctor GradedModuleCatB.carrier) so m i).hom x ∈
        partOf R G' ((toKob 0).obj (khovanovBracket Y Fin.instLinearOrder (so Y))) i q') :
    HEq ((Movie.homologyMap (G ⋙ inducedFunctor GradedModuleCatB.carrier) so m i).hom.restrict h)
      ((Movie.homologyMap (G' ⋙ inducedFunctor GradedModuleCatB.carrier) so m i).hom.restrict
        h') := by
  subst hG
  rfl

/-- Under Khovanov's topological field theory `BarNatan.khovanovTQFT`, over the integers, the
homomorphism that a movie from `X` to `Y` induces on `Hⁱ` sends the classes of the group
`BarNatan.khovanovHomologyPart` of `X` of degree `j` to classes of the group of `Y` of degree
`j + χ`. -/
theorem homologyMap_int_mem {X Y : OrientedTangleDiagram []} (m : Movie X Y) (i j : ℤ) :
    ∀ x ∈ khovanovHomologyPart X Fin.instLinearOrder (so X) i j,
      (Movie.homologyMap tqft so m i).hom x ∈
        khovanovHomologyPart Y Fin.instLinearOrder (so Y) i (j + m.eulerChar) := fun x hx => by
  have h := homologyPart_map_le_of_homogeneous (m.map so) _
    (fun i p p' => map_f_mem_homogeneous so m i p p') i
    (j - (i + X.numPositive - X.numNegative))
  have h2 := h (Submodule.mem_map_of_mem hx)
  have e : j - (i + X.numPositive - X.numNegative) +
      ((X.numPositive : ℤ) - X.numNegative - ((Y.numPositive : ℤ) - Y.numNegative) +
        m.eulerChar) = j + m.eulerChar - (i + Y.numPositive - Y.numNegative) := by
    ring
  rw [e] at h2
  exact h2

/-- **Over the integers `θ` is the map on the integral Khovanov homology.**  Khovanov's
topological field theory over `ℤ` is `BarNatan.khovanovTQFT`, so the group `H^{i,j}` over `ℤ` is
the group `BarNatan.khovanovHomologyPart`, and `θ` is the restriction to these groups of the
homomorphism that the movie induces under `BarNatan.khovanovTQFT`. -/
theorem theta_int_heq {X Y : OrientedTangleDiagram []} (m : Movie X Y) (i j : ℤ) :
    khovanovTQFTOver ℤ = khovanovTQFT ∧
    HEq (khovanovHomologyPartOver ℤ X Fin.instLinearOrder (so X) i j)
      (khovanovHomologyPart X Fin.instLinearOrder (so X) i j) ∧
    HEq (Movie.theta ℤ so m i j)
      ((Movie.homologyMap tqft so m i).hom.restrict (homologyMap_int_mem so m i j)) := by
  have e : Movie.theta ℤ so m i j =
      (Movie.homologyMap (tqftOver ℤ) so m i).hom.restrict (homologyMap_mem ℤ so m i j) := by
    rfl
  refine ⟨khovanovTQFTOver_int, partOf_heq ℤ khovanovTQFTOver_int _ i _, ?_⟩
  rw [e]
  exact restrict_heq ℤ so khovanovTQFTOver_int m i _ _ (homologyMap_mem ℤ so m i j)
    (homologyMap_int_mem so m i j)

end BarNatan.MovieThetaSanity
