/-
Tests for the chain maps that the Khovanov bracket attaches to movies.
-/
import Canon.BarNatan.MovieMap
import Canon.BarNatan.MovieEntry.Sanity
import Canon.Lemmas.BarNatan.ActEntryEquiv
import Canon.Lemmas.BarNatan.BracketMap
import Canon.Lemmas.BarNatan.BracketReorder
import Canon.Lemmas.BarNatan.MovieLocalInverse

/-!
# Tests for the Khovanov bracket on movies

The chain maps of movies are chain maps, not classes modulo homotopy: in every degree the chain
map of a step is the matrix of the entries of the step.  The movie without steps induces the
identity, and movies played one after the other induce the composite; the sphere induces zero
and the torus twice the identity, as chain maps, and the chain map of the torus is not even
null-homotopic; the step that relabels nothing induces the identity; a movie with one step, a
Reidemeister move too, induces in every degree the matrix of the entries of the step, and the
movie that removes the curl of a closed curl induces a homotopy equivalence.  A Reidemeister
move inside any diagram induces an isomorphism modulo homotopy, and a move followed by its
inverse in the same small disk induces the identity modulo homotopy.  The chain map of a movie
depends on the orders of the states only up to the reordering isomorphisms.
-/

namespace BarNatan.MovieMapSanity

open CategoryTheory
open PlanarCompositionSanity (whole)
open MovieSanity MovieEntrySanity

/-! ### Steps -/

/-- **The chain map of a step is the chain map with the entries of the step.**  In every degree
`j` it is the matrix whose entry from a state of the first diagram to a state of the second one,
both of degree `j`, is the entry of the step between these states, between the identifications
of the chain objects of the two brackets with the formal direct sums of the smoothings of degree
`j`. -/
theorem map_hom_f {X Y : OrientedTangleDiagram []} (σ : MovieStep X Y) (so : LinearOrder X.State)
    (so' : LinearOrder Y.State) (j : ℤ) :
    ∃ (h : ((toKob 0).obj (khovanovBracket X Fin.instLinearOrder so)).obj.X j =
        cubeObj (fun a => Cob3l.of (X.smoothing a)) so X.numNegative j)
      (h' : ((toKob 0).obj (khovanovBracket Y Fin.instLinearOrder so')).obj.X j =
        cubeObj (fun a => Cob3l.of (Y.smoothing a)) so' Y.numNegative j),
      (σ.map so so').hom.f j =
        eqToHom h ≫ cubeMatrix σ.entry so X.numNegative j so' Y.numNegative j ≫
          eqToHom h'.symm :=
  ⟨congrArg (fun K : CochainComplex (Mat_ (Cob3l 0)) ℤ => K.X j)
      (toKob_obj_khovanovBracket_obj X inferInstance so),
    congrArg (fun K : CochainComplex (Mat_ (Cob3l 0)) ℤ => K.X j)
      (toKob_obj_khovanovBracket_obj Y inferInstance so'),
    bracketMap_hom_f X Y so so' σ.entry σ.isChainMap_entry j⟩

/-- The entries of every step commute with the differentials of the two brackets: the chain map
of a step is built from them without a default. -/
theorem isChainMap_entry {X Y : OrientedTangleDiagram []} (σ : MovieStep X Y) :
    IsChainMap X Y σ.entry :=
  σ.isChainMap_entry

/-- The class modulo homotopy of the chain map of a step is the class of the chain map
`bracketHom` with the entries of the step. -/
theorem quotient_map_map {X Y : OrientedTangleDiagram []} (σ : MovieStep X Y)
    (so : LinearOrder X.State) (so' : LinearOrder Y.State) :
    (KomH.quotient (Mat_ (Cob3l 0))).map (σ.map so so') =
      (KomH.quotient (Mat_ (Cob3l 0))).map (bracketHom X Y so so' σ.entry) :=
  congrArg _ (σ.map_eq_bracketHom so so')

/-- A chain map between the brackets of diagrams without crossings that is the chain map with
given entries, followed by such a chain map, is the chain map with the composed entries. -/
theorem comp_bracketHom {X Y Z : OrientedTangleDiagram []} (hX : X.numCrossings = 0)
    (hY : Y.numCrossings = 0) (hZ : Z.numCrossings = 0) {so : LinearOrder X.State}
    {so' : LinearOrder Y.State} {so'' : LinearOrder Z.State} {m : Entries X Y} {m' : Entries Y Z}
    {f : (toKob 0).obj (khovanovBracket X Fin.instLinearOrder so) ⟶
      (toKob 0).obj (khovanovBracket Y Fin.instLinearOrder so')}
    (hf : f = bracketHom X Y so so' m) :
    f ≫ bracketHom Y Z so' so'' m' =
      bracketHom X Z so so'' fun a c =>
        m a (crossinglessState hY) ≫ m' (crossinglessState hY) c := by
  subst hf
  exact bracketHom_comp hX hY hZ so so' so'' m m'

/-! ### Movies -/

/-- The movie without steps induces the identity. -/
theorem map_nil (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
    (X : OrientedTangleDiagram []) : Movie.map so (Movie.nil X) = 𝟙 _ :=
  rfl

/-- A movie followed by a step induces the chain map of the movie followed by the chain map of
the step. -/
theorem map_snoc (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
    {X Y Z : OrientedTangleDiagram []} (M : Movie X Y) (σ : MovieStep Y Z) :
    Movie.map so (M.snoc σ) = Movie.map so M ≫ σ.map (so Y) (so Z) :=
  rfl

attribute [local instance] movieQuiver in
/-- Movies played one after the other induce the composite of their chain maps. -/
theorem map_comp (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
    {X Y Z : OrientedTangleDiagram []} (M : Movie X Y) (N : Movie Y Z) :
    Movie.map so (M.comp N) = Movie.map so M ≫ Movie.map so N := by
  induction N with
  | nil => exact ((congrArg (Movie.map so M ≫ ·) (map_nil so Y)).trans (Category.comp_id _)).symm
  | cons N σ ih =>
    rw [Quiver.Path.comp_cons]
    exact (map_snoc so (M.comp N) σ).trans ((congrArg (· ≫ σ.map (so _) (so _)) ih).trans
      ((Category.assoc _ _ _).trans (congrArg (Movie.map so M ≫ ·) (map_snoc so N σ).symm)))

/-- **The chain map of a movie with one step, degree by degree.**  For every step, a
Reidemeister move inside a diagram with crossings too, the movie made of this step alone induces
in every degree `j` the matrix whose entry from a state of the first diagram to a state of the
second one, both of degree `j`, is the entry of the step between these states, between the
identifications of the chain objects of the two brackets with the formal direct sums of the
smoothings of degree `j`. -/
theorem map_single_hom_f
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
    {X Y : OrientedTangleDiagram []} (σ : MovieStep X Y) (j : ℤ) :
    ∃ (h : ((toKob 0).obj (khovanovBracket X Fin.instLinearOrder (so X))).obj.X j =
        cubeObj (fun a => Cob3l.of (X.smoothing a)) (so X) X.numNegative j)
      (h' : ((toKob 0).obj (khovanovBracket Y Fin.instLinearOrder (so Y))).obj.X j =
        cubeObj (fun a => Cob3l.of (Y.smoothing a)) (so Y) Y.numNegative j),
      (Movie.map so (single σ)).hom.f j =
        eqToHom h ≫ cubeMatrix σ.entry (so X) X.numNegative j (so Y) Y.numNegative j ≫
          eqToHom h'.symm := by
  obtain ⟨h, h', e⟩ := map_hom_f σ (so X) (so Y) j
  exact ⟨h, h', (congrArg (fun f => f.hom.f j) ((map_snoc so (Movie.nil X) σ).trans
    ((congrArg (· ≫ σ.map (so X) (so Y)) (map_nil so X)).trans (Category.id_comp _)))).trans e⟩

/-! ### The sphere and the torus -/

/-- The records of the examples have no crossings. -/
theorem numCrossings_examples (a b : Bool) :
    islandEmpty.frame.numCrossings = 0 ∧ (islandCircle b).frame.numCrossings = 0 ∧
    (ringFlat a).frame.numCrossings = 0 ∧ (ringTurnback a).frame.numCrossings = 0 ∧
    (bandFlat a).frame.numCrossings = 0 ∧ (bandTurnback a).frame.numCrossings = 0 :=
  ⟨(Prod.mk.inj ((counts_frame _).trans (count_examples a b).1)).1,
    (Prod.mk.inj ((counts_frame _).trans (count_examples a b).2.1)).1,
    (Prod.mk.inj ((counts_frame _).trans (count_examples a b).2.2.1)).1,
    (Prod.mk.inj ((counts_frame _).trans (count_examples a b).2.2.2.1)).1,
    (Prod.mk.inj ((counts_frame _).trans (count_examples a b).2.2.2.2.1)).1,
    (Prod.mk.inj ((counts_frame _).trans (count_examples a b).2.2.2.2.2.1)).1⟩

/-- **The sphere induces the zero chain map**: a circle is born and dies. -/
theorem map_sphere (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
    (b : Bool) : Movie.map so (sphere b) = 0 := by
  obtain ⟨h1, h2, -⟩ := numCrossings_examples true b
  unfold sphere
  rw [map_snoc, map_snoc, map_nil, Category.id_comp]
  simp only [MovieStep.map_eq_bracketHom]
  refine (comp_bracketHom h1 h2 h1 rfl).trans ?_
  refine (congrArg (fun m => bracketHom islandEmpty.frame islandEmpty.frame (so _) (so _) m)
    (funext fun a => funext fun c => ?_)).trans (bracketHom_zero h1 h1 (so _) (so _))
  exact entry_birth_comp_entry_death_act b islandEmpty (islandCircle b) a _ c

/-- The entry of a relabelling step between two records without crossings is a product
cobordism to the smoothing with renamed closed curves. -/
theorem entry_relabelCrossingless {X Y : OrientedTangleDiagram []} (h : X.numCrossings = 0)
    (h' : Y.numCrossings = 0) (π : Fin X.arcs.loops ≃ Fin Y.arcs.loops)
    (eR : Fin X.regions ≃ Fin Y.regions) (hb : Y.base none = eR (X.base none))
    (hs : ∀ l, Y.sides (π l) = (X.sides l).map eR) (hl : ∀ l, Y.left (π l) = eR (X.left l))
    (a : X.State) (a' : Y.State) :
    ∃ b : (X.smoothing a).Iso (Y.smoothing a'),
      MovieStep.entry (relabelCrossingless h h' π eR hb hs hl) a a' =
        Cob3l.homMk (Cobordism.ofIso b) :=
  (relabelEntry_of_crossingless _ _ _ h h' a a').imp fun _ hb => hb.1

/-- The product cobordism to a renamed copy after a connected cobordism of genus `g`. -/
theorem whole_comp_ofIso' {O₁ O₂ O₂' : Smoothing 0} (b : O₂.Iso O₂') (g : ℕ) :
    Cob3l.homMk (whole O₁ O₂ g) ≫ Cob3l.homMk (Cobordism.ofIso b) =
      Cob3l.homMk (whole O₁ O₂' g) :=
  whole_comp_ofIso b g 0

set_option maxRecDepth 100000 in
/-- The surfaces of the torus movie, glued step by step from the empty diagram: the disk and
the pair of pants that splits its boundary give an annulus; the annulus and the pair of pants
that merges its two boundary circles give a surface of genus `1` with one boundary circle;
closing that circle by a disk gives a closed surface of genus `1`. -/
theorem whole_comp_whole (a : Bool) :
    (∀ (x : islandEmpty.frame.State) (s : (ringFlat a).frame.State)
      (s' : (ringTurnback a).frame.State),
      (whole (islandEmpty.frame.smoothing x) ((ringFlat a).frame.smoothing s) 0).comp
        (whole _ ((ringTurnback a).frame.smoothing s') 0) = whole _ _ 0) ∧
    (∀ (x : islandEmpty.frame.State) (s : (bandFlat a).frame.State)
      (s' : (bandTurnback a).frame.State),
      (whole (islandEmpty.frame.smoothing x) ((bandFlat a).frame.smoothing s) 0).comp
        (whole _ ((bandTurnback a).frame.smoothing s') 0) = whole _ _ 1) ∧
    (∀ (x : islandEmpty.frame.State) (s : (islandCircle a).frame.State)
      (x' : islandEmpty.frame.State),
      (whole (islandEmpty.frame.smoothing x) ((islandCircle a).frame.smoothing s) 1).comp
        (whole _ (islandEmpty.frame.smoothing x') 0) = (whole _ _ 0).addClosed 1) ∧
    ∀ x : islandEmpty.frame.State,
      whole (islandEmpty.frame.smoothing x) (islandEmpty.frame.smoothing x) 0 =
        Cobordism.id _ := by
  cases a <;> decide +kernel

/-- The entries of the seven steps of the torus movie compose to twice the identity of the
empty smoothing: a closed surface of genus `1`. -/
theorem torus_entry (a : Bool) (x x' : islandEmpty.frame.State)
    (s₁ s₆ : (islandCircle (!a)).frame.State) (s₂ : (ringFlat a).frame.State)
    (s₃ : (ringTurnback a).frame.State) (s₄ : (bandFlat (!a)).frame.State)
    (s₅ : (bandTurnback (!a)).frame.State) :
    ((((((MovieStep.entry (birthStep (!a)) x s₁ ≫ MovieStep.entry (circleToRing a) s₁ s₂) ≫
      MovieStep.entry (splitStep a) s₂ s₃) ≫ MovieStep.entry (ringToBand a) s₃ s₄) ≫
      MovieStep.entry (mergeStep (!a)) s₄ s₅) ≫ MovieStep.entry (bandToCircle (!a)) s₅ s₆) ≫
      MovieStep.entry (deathStep (!a)) s₆ x') =
      (2 : ℤ) • cubeDelta (fun u => Cob3l.of (islandEmpty.frame.smoothing u)) x x' := by
  obtain ⟨b₁, h₁⟩ := entry_relabelCrossingless _ _ _ _ _ _ _ s₁ s₂
  obtain ⟨b₂, h₂⟩ := entry_relabelCrossingless _ _ _ _ _ _ _ s₃ s₄
  obtain ⟨b₃, h₃⟩ := entry_relabelCrossingless _ _ _ _ _ _ _ s₅ s₆
  rw [(entry_birthStep_deathStep (!a)).1, show MovieStep.entry (circleToRing a) s₁ s₂ = _ from h₁,
    (entry_splitStep_mergeStep a).1, show MovieStep.entry (ringToBand a) s₃ s₄ = _ from h₂,
    (entry_splitStep_mergeStep (!a)).2, show MovieStep.entry (bandToCircle (!a)) s₅ s₆ = _ from h₃,
    (entry_birthStep_deathStep (!a)).2,
    whole_comp_ofIso', Cob3l.homMk_comp, (whole_comp_whole a).1,
    whole_comp_ofIso', Cob3l.homMk_comp, (whole_comp_whole (!a)).2.1, whole_comp_ofIso',
    Cob3l.homMk_comp, (whole_comp_whole (!a)).2.2.1, Cob3l.homMk_addClosed_one]
  obtain rfl := state_eq_of_crossingless (numCrossings_examples a a).1 x x'
  rw [cubeDelta_self, two_smul, (whole_comp_whole a).2.2.2, Cob3l.homMk_id]

/-- **The torus induces twice the identity chain map**: a circle is born, splits into two
circles which merge again, and dies. -/
theorem map_torus (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
    (a : Bool) : Movie.map so (torus a) = (2 : ℤ) • 𝟙 _ := by
  obtain ⟨h1, h2, h3, h4, -, -⟩ := numCrossings_examples a (!a)
  obtain ⟨-, -, -, -, h5, h6⟩ := numCrossings_examples (!a) (!a)
  unfold torus
  rw [map_snoc, map_snoc, map_snoc, map_snoc, map_snoc, map_snoc, map_snoc, map_nil,
    Category.id_comp]
  simp only [MovieStep.map_eq_bracketHom]
  refine (comp_bracketHom h1 h2 h1 (comp_bracketHom h1 h6 h2 (comp_bracketHom h1 h5 h6
    (comp_bracketHom h1 h4 h5 (comp_bracketHom h1 h3 h4
      (comp_bracketHom h1 h2 h3 rfl)))))).trans ?_
  refine (congrArg (fun m => bracketHom islandEmpty.frame islandEmpty.frame (so _) (so _) m)
    (funext fun x => funext fun x' => torus_entry a x x' _ _ _ _ _ _)).trans ?_
  exact bracketHom_zsmul_cubeDelta h1 (so _) 2

/-- The chain map of the torus is not zero, and not even null-homotopic. -/
theorem map_torus_ne_zero
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool)) (a : Bool) :
    Movie.map so (torus a) ≠ 0 ∧
      (KomH.quotient (Mat_ (Cob3l 0))).map (Movie.map so (torus a)) ≠ 0 := by
  have key : (KomH.quotient (Mat_ (Cob3l 0))).map (Movie.map so (torus a)) ≠ 0 := fun h =>
    quotient_map_zsmul_id_ne_zero (X := islandEmpty.frame) (numCrossings_examples a a).1 (so _)
      (n := 2) (by decide)
      ((congrArg (KomH.quotient (Mat_ (Cob3l 0))).map (map_torus so a).symm).trans
        (h.trans ((KomH.quotient (Mat_ (Cob3l 0))).map_zero _ _).symm))
  exact ⟨fun h => key ((congrArg (KomH.quotient (Mat_ (Cob3l 0))).map h).trans
    ((KomH.quotient (Mat_ (Cob3l 0))).map_zero _ _)), key⟩

/-- **A movie that returns to its first diagram need not induce the identity.**  The sphere is
a movie from the empty diagram to itself, and its chain map is zero, which is not the identity
of the bracket of the empty diagram, not even modulo homotopy: closed surfaces are told apart
by their chain maps. -/
theorem exists_quotient_map_map_ne_id
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool)) :
    ∃ (X : OrientedTangleDiagram []) (m : Movie X X),
      (KomH.quotient (Mat_ (Cob3l 0))).map (Movie.map so m) ≠ 𝟙 _ := by
  refine ⟨_, sphere true, fun h => ?_⟩
  rw [map_sphere so true] at h
  exact quotient_map_zsmul_id_ne_zero (X := islandEmpty.frame) (numCrossings_examples true true).1
    (so _) one_ne_zero ((congrArg (KomH.quotient (Mat_ (Cob3l 0))).map (one_smul ℤ _)).trans
      (((KomH.quotient (Mat_ (Cob3l 0))).map_id _).trans h.symm))

/-! ### A movie with a Reidemeister move -/

/-- **A movie with a Reidemeister move.**  The movie whose only step removes the curl of the
closed curl, a first Reidemeister move inside the arc that closes the curl up, induces a
homotopy equivalence from the bracket of the closed curl, a diagram with one crossing, to the
bracket of the circle: an isomorphism modulo homotopy. -/
theorem isIso_map_single_uncurlStep
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool)) (b a : Bool) :
    IsIso ((KomH.quotient (Mat_ (Cob3l 0))).map (Movie.map so (single (uncurlStep b a)))) := by
  obtain ⟨E, hE⟩ := (exists_localEquiv_entry_eq b a a 1).1
  let so₀ : LinearOrder (OrientedTangleDiagram.kink b a).State :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  let so₀' : LinearOrder (OrientedTangleDiagram.strand a).State :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have h := E.isIso_bracketHom so₀ so₀'
  rw [hE] at h
  have key := (loop a).isIso_quotient_map_bracketMap_actEntry noPieces (loopKink b a).region
    (loopKink b a).seam (loopKink b a).isRegionGluing (loopStrand a).region (loopStrand a).seam
    (loopStrand a).isRegionGluing (LocalStep.r1 b a).entry (LocalStep.r1 b a).isChainMap_entry
    so₀ so₀' h (so _) (so _)
  rw [map_snoc, map_nil, Category.id_comp]
  exact key

/-! ### A relabelling that changes nothing -/

section RelabelRefl

variable {X : OrientedTangleDiagram []}
  (h : X.IsRelabelling X (Equiv.refl _) 0 (Equiv.refl _))

/-- The chain map of the step that relabels nothing is the identity when the states are ordered
in the same way before and after it, and an isomorphism modulo homotopy for any two orders of
the states. -/
theorem map_relabel_refl (so so' : LinearOrder X.State) :
    MovieStep.map (relabelStep h) so so = 𝟙 _ ∧
    IsIso ((KomH.quotient (Mat_ (Cob3l 0))).map (MovieStep.map (relabelStep h) so so')) := by
  have e : MovieStep.entry (relabelStep h) = cubeDelta fun u => Cob3l.of (X.smoothing u) :=
    funext fun a => funext fun a' => entry_relabel_refl h a a'
  have hX : IsCommCube X.cubeFreeMap := TangleDiagram.isCommCube_cubeFreeMap_of_isDrawable _
  rw [MovieStep.map_eq_bracketHom, MovieStep.map_eq_bracketHom, e]
  exact ⟨bracketHom_cubeDelta X hX so, (idEquiv X hX).isIso_bracketHom so so'⟩

/-- The movie whose only step relabels nothing induces the identity. -/
theorem map_single_relabel_refl
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool)) :
    Movie.map so (single (relabelStep h)) = 𝟙 _ :=
  (congrArg (𝟙 _ ≫ ·) (map_relabel_refl h (so X) (so X)).1).trans (Category.id_comp _)

end RelabelRefl

/-! ### Reidemeister moves inside a diagram -/

/-- The Khovanov bracket of a diagram, formed with the order `so X` of its states, as an object
of the category of formal complexes modulo homotopy. -/
noncomputable abbrev bracketObj
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
    (X : OrientedTangleDiagram []) : KomH (Mat_ (Cob3l 0)) :=
  (KomH.quotient (Mat_ (Cob3l 0))).obj
    ((toKob 0).obj (khovanovBracket X Fin.instLinearOrder (so X)))

/-- The class modulo homotopy of the chain map of a movie. -/
noncomputable abbrev mapClass
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
    {X Y : OrientedTangleDiagram []} (m : Movie X Y) : bracketObj so X ⟶ bracketObj so Y :=
  (KomH.quotient (Mat_ (Cob3l 0))).map (Movie.map so m)

section Reidemeister

variable (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
  {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  {L L' : OrientedTangleDiagram s₀} (T : ∀ j, OrientedTangleDiagram (ss j))
  (N : Numbering D (withActive L T)) (N' : Numbering D (withActive L' T))

/-- The chain map of the movie whose only step is an interaction in the hole `0` of `D` is the
chain map with the entries that `D` induces from the entries of the interaction. -/
theorem map_single_actStep (σ : LocalStep L L') :
    Movie.map so (single (actStep D σ T N N')) =
      bracketMap _ _ (so _) (so _) (D.actEntry σ.entry T N.region N.seam N.isRegionGluing
        N'.region N'.seam N'.isRegionGluing)
        (D.isChainMap_actEntry σ.entry T N.region N.seam N.isRegionGluing N'.region N'.seam
          N'.isRegionGluing σ.isChainMap_entry) :=
  Category.id_comp _

/-- **A move and the move back induce the identity modulo homotopy.**  When the entries of two
interactions in opposite directions are the two chain maps of one homotopy equivalence between
the brackets of their local pictures, the movie that performs the first in a small disk of any
diagram and then the second in the same disk induces the identity modulo homotopy. -/
theorem quotient_map_map_actStep_actStep (σ : LocalStep L L') (σ' : LocalStep L' L)
    (h : ∃ E : CubeEquivData L.cubeEdgeMap inferInstance L.numNegative L'.cubeEdgeMap
      inferInstance L'.numNegative, E.hom = σ.entry ∧ E.inv = σ'.entry) :
    (KomH.quotient (Mat_ (Cob3l 0))).map
        (Movie.map so ((single (actStep D σ T N N')).snoc (actStep D σ' T N' N))) = 𝟙 _ := by
  obtain ⟨E, hE, hE'⟩ := h
  rw [map_snoc, map_single_actStep, Functor.map_comp]
  exact D.quotient_map_bracketMap_actEntry_comp_of_eq T N.region N.seam N.isRegionGluing
    N'.region N'.seam N'.isRegionGluing E σ.entry σ'.entry σ.isChainMap_entry
    σ'.isChainMap_entry hE hE' (so _) (so _)

end Reidemeister

section Moves

variable (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
  {d : ℕ} {ss : Fin d → List Bool}

/-- **The first Reidemeister move and its inverse.**  In any diagram, the movie that removes a
curl and creates it again in the same small disk induces the identity modulo homotopy, and so
does the movie that creates a curl and removes it again. -/
theorem quotient_map_map_r1_r1Inv (b a : Bool)
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, !a] ss) [])
    (T : ∀ j, OrientedTangleDiagram (ss j))
    (N : Numbering D (withActive (OrientedTangleDiagram.kink b a) T))
    (N' : Numbering D (withActive (OrientedTangleDiagram.strand a) T)) :
    mapClass so ((single (actStep D (.r1 b a) T N N')).snoc (actStep D (.r1Inv b a) T N' N)) =
        𝟙 (bracketObj so N.frame) ∧
      mapClass so ((single (actStep D (.r1Inv b a) T N' N)).snoc (actStep D (.r1 b a) T N N')) =
        𝟙 (bracketObj so N'.frame) := by
  obtain ⟨E, hE, hE'⟩ := LocalStep.exists_cubeEquivData_r1 b a
  exact ⟨quotient_map_map_actStep_actStep so D T N N' _ _ ⟨E, hE, hE'⟩,
    quotient_map_map_actStep_actStep so D T N' N _ _ ⟨E.symm, hE', hE⟩⟩

/-- **The second Reidemeister move and its inverse.**  In any diagram, the movie that separates
two strands and passes one over the other again in the same small disk induces the identity
modulo homotopy, and so does the movie with the two steps in the other order. -/
theorem quotient_map_map_r2_r2Inv (a c : Bool)
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, c, !c, !a] ss) [])
    (T : ∀ j, OrientedTangleDiagram (ss j))
    (N : Numbering D (withActive (OrientedTangleDiagram.bigon a c) T))
    (N' : Numbering D (withActive (OrientedTangleDiagram.parallel a c) T)) :
    mapClass so ((single (actStep D (.r2 a c) T N N')).snoc (actStep D (.r2Inv a c) T N' N)) =
        𝟙 (bracketObj so N.frame) ∧
      mapClass so ((single (actStep D (.r2Inv a c) T N' N)).snoc (actStep D (.r2 a c) T N N')) =
        𝟙 (bracketObj so N'.frame) := by
  obtain ⟨E, hE, hE'⟩ := LocalStep.exists_cubeEquivData_r2 a c
  exact ⟨quotient_map_map_actStep_actStep so D T N N' _ _ ⟨E, hE, hE'⟩,
    quotient_map_map_actStep_actStep so D T N' N _ _ ⟨E.symm, hE', hE⟩⟩

/-- **The third Reidemeister move and its inverse.**  In any diagram, the movie that moves a
strand across the crossing of two other strands and back in the same small disk induces the
identity modulo homotopy, and so does the movie with the two steps in the other order. -/
theorem quotient_map_map_r3_r3Inv (h : Equiv.Perm (Fin 3)) (a b c : Bool)
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, b, c, !a, !b, !c] ss) [])
    (T : ∀ j, OrientedTangleDiagram (ss j))
    (N : Numbering D (withActive (OrientedTangleDiagram.triangle h a b c) T))
    (N' : Numbering D (withActive (OrientedTangleDiagram.triangle' h a b c) T)) :
    mapClass so
        ((single (actStep D (.r3 h a b c) T N N')).snoc (actStep D (.r3Inv h a b c) T N' N)) =
          𝟙 (bracketObj so N.frame) ∧
      mapClass so
        ((single (actStep D (.r3Inv h a b c) T N' N)).snoc (actStep D (.r3 h a b c) T N N')) =
          𝟙 (bracketObj so N'.frame) := by
  obtain ⟨E, hE, hE'⟩ := LocalStep.exists_cubeEquivData_r3 h a b c
  exact ⟨quotient_map_map_actStep_actStep so D T N N' _ _ ⟨E, hE, hE'⟩,
    quotient_map_map_actStep_actStep so D T N' N _ _ ⟨E.symm, hE', hE⟩⟩

/-- **A Reidemeister move inside a diagram induces a homotopy equivalence**: the chain map of
the movie whose only step is a first, second or third move, or the inverse of one, in a small
disk of any diagram is an isomorphism modulo homotopy. -/
theorem isIso_quotient_map_map_reidemeister {s₀ : List Bool}
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
    {L L' : OrientedTangleDiagram s₀} (σ : LocalStep L L')
    (hσ : L.numCrossings ≠ 0 ∨ L'.numCrossings ≠ 0) (T : ∀ j, OrientedTangleDiagram (ss j))
    (N : Numbering D (withActive L T)) (N' : Numbering D (withActive L' T)) :
    IsIso ((KomH.quotient (Mat_ (Cob3l 0))).map
      (Movie.map so (single (actStep D σ T N N')))) := by
  obtain ⟨E, hE⟩ : ∃ E : LocalEquiv L L', E.entry = σ.entry := by
    rcases σ.exists_localEquiv_or_numCrossings_eq_zero with h | ⟨h, h'⟩
    · exact h
    · exact hσ.elim (fun h₁ => (h₁ h).elim) fun h₁ => (h₁ h').elim
  obtain ⟨so₀, so₀'⟩ : Nonempty (LinearOrder L.State × LinearOrder L'.State) :=
    ⟨LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective,
      LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective⟩
  rw [map_single_actStep]
  exact D.isIso_quotient_map_bracketMap_actEntry T N.region N.seam N.isRegionGluing N'.region
    N'.seam N'.isRegionGluing σ.entry σ.isChainMap_entry so₀ so₀'
    (hE ▸ E.isIso_bracketHom so₀ so₀') (so _) (so _)

/-- **The closed curl.**  The class modulo homotopy of the chain map of the movie that removes
the curl of the closed curl, which leaves a circle, is not zero, and it is not its own
negative: the chain map is not null-homotopic, and not homotopic to its negative. -/
theorem quotient_map_map_uncurl_ne (b a : Bool) :
    (KomH.quotient (Mat_ (Cob3l 0))).map (Movie.map so (single (uncurlStep b a))) ≠ 0 ∧
      (KomH.quotient (Mat_ (Cob3l 0))).map (Movie.map so (single (uncurlStep b a))) ≠
        -(KomH.quotient (Mat_ (Cob3l 0))).map (Movie.map so (single (uncurlStep b a))) := by
  have hc : (loopStrand a).frame.numCrossings = 0 :=
    (numCrossings_withActive (loop a) (OrientedTangleDiagram.strand a) noPieces _ _ _).trans rfl
  obtain ⟨E, hE⟩ := LocalStep.exists_localEquiv_r1 b a
  obtain ⟨so₀, so₀'⟩ : Nonempty (LinearOrder (OrientedTangleDiagram.kink b a).State ×
      LinearOrder (OrientedTangleDiagram.strand a).State) :=
    ⟨LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective,
      LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective⟩
  have key : ∀ {n : ℤ}, n ≠ 0 →
      n • (KomH.quotient (Mat_ (Cob3l 0))).map (Movie.map so (single (uncurlStep b a))) ≠
        0 := by
    intro n hn
    rw [show uncurlStep b a = actStep (loop a) (.r1 b a) noPieces (loopKink b a) (loopStrand a)
      from rfl, map_single_actStep]
    exact (loop a).zsmul_quotient_map_bracketMap_actEntry_ne_zero noPieces (loopKink b a).region
      (loopKink b a).seam (loopKink b a).isRegionGluing (loopStrand a).region
      (loopStrand a).seam (loopStrand a).isRegionGluing (LocalStep.r1 b a).entry
      (LocalStep.r1 b a).isChainMap_entry so₀ so₀' (hE ▸ E.isIso_bracketHom so₀ so₀') hc
      (so _) (so _) hn
  refine ⟨fun h0 => key one_ne_zero ((one_smul ℤ _).trans h0), fun h0 => key two_ne_zero ?_⟩
  rw [two_smul]
  nth_rewrite 1 [h0]
  exact neg_add_cancel _

end Moves

/-! ### The orders of the states -/

/-- **The chain map of a movie depends on the orders of the states only up to the reordering
isomorphisms.**  For two choices `so`, `so'` of the orders of the states of all diagrams, the
brackets of every diagram `Z` formed with the two orders are isomorphic by the chain map that
is, in every degree, the matrix of the identity entries between the two listings of the states
of that degree; and the chain map of every movie formed with `so'` is the chain map formed with
`so`, between these isomorphisms of the brackets of its first and of its last diagram. -/
theorem map_reorder
    (so so' : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool)) :
    ∃ R : ∀ Z : OrientedTangleDiagram [],
        (toKob 0).obj (khovanovBracket Z Fin.instLinearOrder (so Z)) ≅
          (toKob 0).obj (khovanovBracket Z Fin.instLinearOrder (so' Z)),
      (∀ (Z : OrientedTangleDiagram []) (j : ℤ), (R Z).hom.hom.f j =
        eqToHom (congrArg (fun K : CochainComplex (Mat_ (Cob3l 0)) ℤ => K.X j)
            (toKob_obj_khovanovBracket_obj Z inferInstance (so Z))) ≫
          cubeMatrix (cubeDelta fun a => Cob3l.of (Z.smoothing a)) (so Z) Z.numNegative j
            (so' Z) Z.numNegative j ≫
          eqToHom (congrArg (fun K : CochainComplex (Mat_ (Cob3l 0)) ℤ => K.X j)
            (toKob_obj_khovanovBracket_obj Z inferInstance (so' Z))).symm) ∧
      ∀ {X Y : OrientedTangleDiagram []} (m : Movie X Y),
        Movie.map so' m = (R X).inv ≫ Movie.map so m ≫ (R Y).hom :=
  ⟨fun Z => bracketMapReorderIso Z (so Z) (so' Z),
    fun Z j => bracketMap_hom_f Z Z (so Z) (so' Z) _ _ j, fun m => Movie.map_reorder so so' m⟩

end BarNatan.MovieMapSanity
