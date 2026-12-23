/-
Tests of the Khovanov functor on movies.
-/
import Canon.BarNatan.MovieFunctor
import Canon.BarNatan.MovieMap.Sanity
import Canon.Lemmas.BarNatan.ActEntryEquiv
import Canon.Lemmas.BarNatan.MovieLocalInverse

/-!
# Tests of the Khovanov functor on movies

The functor `BarNatan.movieFunctor` is tested against what the source says about `Kh`.

* On objects and generators: a diagram goes to its bracket; a movie goes to the composite of the
  chain maps of its steps, the chain map of the movie; a single step goes, in every degree, to
  the matrix of the entries of the step; and the functor is the only one with these values on
  the diagrams and on the steps.
* Reidemeister moves go to homotopy equivalences, whatever the diagram around the small disk:
  the movie of a move and of its inverse in the same disk goes to the identity modulo homotopy.
* Births, deaths and saddles: the sphere goes to zero and the torus to twice the identity, which
  is not null-homotopic; the step that relabels nothing goes to the identity; and some birth,
  some death and some saddle go to chain maps that are not null-homotopic.
* The orders of the states: the functors formed with two choices of these orders are naturally
  isomorphic, by the isomorphisms of the brackets that match the two listings of the states.
-/

namespace BarNatan.MovieFunctorSanity

open CategoryTheory MovieSanity MovieEntrySanity MovieMapSanity

attribute [local instance] movieQuiver

variable (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))

/-! ### Objects, generators and composites -/

/-- A diagram goes to its Khovanov bracket, regarded within `Kob(∅)`. -/
theorem movieFunctor_obj (X : OrientedTangleDiagram []) :
    (movieFunctor so).obj X = (toKob 0).obj (khovanovBracket X Fin.instLinearOrder (so X)) :=
  rfl

/-- **A movie goes to its chain map**: the composite of the chain maps of its steps. -/
theorem movieFunctor_map {X Y : OrientedTangleDiagram []} (m : Movie X Y) :
    (movieFunctor so).map m = Movie.map so m := by
  induction m with
  | nil => rfl
  | cons m σ ih => exact (Paths.lift_cons _ m σ).trans (congrArg (· ≫ σ.map (so _) (so _)) ih)

/-- The movie without steps goes to the identity, and movies played one after the other go to
the composite. -/
theorem movieFunctor_map_comp {X Y Z : OrientedTangleDiagram []} (m : Movie X Y)
    (m' : Movie Y Z) :
    (movieFunctor so).map (Movie.nil X) = 𝟙 _ ∧
      (movieFunctor so).map (m.comp m') = (movieFunctor so).map m ≫ (movieFunctor so).map m' :=
  ⟨(movieFunctor so).map_id X, (movieFunctor so).map_comp m m'⟩

/-- **The value on a generator, degree by degree.**  The movie with the single step `σ` goes in
the degree `j` to the matrix whose entry from a state of the first diagram to a state of the
second one, both of degree `j`, is the entry of the step between these states, between the
identifications of the chain objects of the two brackets with the formal direct sums of the
smoothings of degree `j`. -/
theorem movieFunctor_map_single_hom_f {X Y : OrientedTangleDiagram []} (σ : MovieStep X Y)
    (j : ℤ) :
    ((movieFunctor so).map (single σ)).hom.f j =
      eqToHom (congrArg (fun K : CochainComplex (Mat_ (Cob3l 0)) ℤ => K.X j)
          (toKob_obj_khovanovBracket_obj X inferInstance (so X))) ≫
        cubeMatrix σ.entry (so X) X.numNegative j (so Y) Y.numNegative j ≫
        eqToHom (congrArg (fun K : CochainComplex (Mat_ (Cob3l 0)) ℤ => K.X j)
          (toKob_obj_khovanovBracket_obj Y inferInstance (so Y))).symm := by
  obtain ⟨_, _, e⟩ := map_single_hom_f so σ j
  exact (congrArg (fun f => f.hom.f j) (movieFunctor_map so (single σ))).trans e

/-- **The functor is determined by its values on the diagrams and on the steps**: a functor on
the category of movies that agrees with it on the diagrams and on the movies with a single step
is equal to it. -/
theorem eq_movieFunctor (Φ : Paths (OrientedTangleDiagram []) ⥤ Kom (Mat_ (Cob3l 0)))
    (h : Paths.of (OrientedTangleDiagram []) ⋙q Φ.toPrefunctor =
      Paths.of (OrientedTangleDiagram []) ⋙q (movieFunctor so).toPrefunctor) :
    Φ = movieFunctor so :=
  (Paths.lift_unique _ Φ h).trans (Paths.lift_unique _ (movieFunctor so) rfl).symm

/-! ### The orders of the states -/

/-- **The functor depends on the orders of the states only up to a natural isomorphism.**  For
two choices `so`, `so'` of the orders of the states of all diagrams the two functors are
naturally isomorphic: the component at a diagram `Z` is the isomorphism between the brackets of
`Z` formed with the two orders that is, in every degree, the matrix of the identity entries
between the two listings of the states of that degree. -/
theorem exists_natIso_reorder
    (so' : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool)) :
    ∃ φ : movieFunctor so ≅ movieFunctor so',
      ∀ (Z : OrientedTangleDiagram []) (j : ℤ), (φ.hom.app Z).hom.f j =
        eqToHom (congrArg (fun K : CochainComplex (Mat_ (Cob3l 0)) ℤ => K.X j)
            (toKob_obj_khovanovBracket_obj Z inferInstance (so Z))) ≫
          cubeMatrix (cubeDelta fun a => Cob3l.of (Z.smoothing a)) (so Z) Z.numNegative j
            (so' Z) Z.numNegative j ≫
          eqToHom (congrArg (fun K : CochainComplex (Mat_ (Cob3l 0)) ℤ => K.X j)
            (toKob_obj_khovanovBracket_obj Z inferInstance (so' Z))).symm := by
  obtain ⟨R, hR, hmap⟩ := map_reorder so so'
  refine ⟨NatIso.ofComponents (fun Z => R Z) (fun {X Y} m => ?_), fun Z j => hR Z j⟩
  exact ((congrArg (· ≫ (R Y).hom) (movieFunctor_map so m)).trans
    ((Iso.hom_inv_id_assoc (R X) _).symm.trans
      (congrArg ((R X).hom ≫ ·) (hmap m).symm))).trans
    (congrArg ((R X).hom ≫ ·) (movieFunctor_map so' m)).symm

/-! ### Births, deaths, saddles and relabellings -/

/-- **The sphere goes to zero**: a circle is born and dies. -/
theorem movieFunctor_map_sphere (b : Bool) : (movieFunctor so).map (sphere b) = 0 :=
  (movieFunctor_map so _).trans (map_sphere so b)

/-- **The torus goes to twice the identity**, which is not null-homotopic: a circle is born,
splits into two circles which merge again, and dies. -/
theorem movieFunctor_map_torus (a : Bool) :
    (movieFunctor so).map (torus a) = (2 : ℤ) • 𝟙 _ ∧
      (KomH.quotient (Mat_ (Cob3l 0))).map ((movieFunctor so).map (torus a)) ≠ 0 :=
  ⟨(movieFunctor_map so _).trans (map_torus so a),
    fun h => (map_torus_ne_zero so a).2
      ((congrArg (KomH.quotient (Mat_ (Cob3l 0))).map (movieFunctor_map so _).symm).trans h)⟩

/-- **The step that relabels nothing goes to the identity.** -/
theorem movieFunctor_map_relabel_refl {X : OrientedTangleDiagram []}
    (h : X.IsRelabelling X (Equiv.refl _) 0 (Equiv.refl _)) :
    (movieFunctor so).map
        ((Movie.nil X).snoc (MovieStep.relabel (Equiv.refl _) 0 (Equiv.refl _) h)) = 𝟙 _ :=
  (movieFunctor_map so _).trans (map_single_relabel_refl h so)

/-! ### Reidemeister moves -/

/-- The class modulo homotopy of the value of the Khovanov functor on a movie. -/
noncomputable abbrev mapClass {X Y : OrientedTangleDiagram []} (m : Movie X Y) :
    (KomH.quotient (Mat_ (Cob3l 0))).obj ((movieFunctor so).obj X) ⟶
      (KomH.quotient (Mat_ (Cob3l 0))).obj ((movieFunctor so).obj Y) :=
  (KomH.quotient (Mat_ (Cob3l 0))).map ((movieFunctor so).map m)

section Reidemeister

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  {L L' : OrientedTangleDiagram s₀} (T : ∀ j, OrientedTangleDiagram (ss j))
  (N : Numbering D (withActive L T)) (N' : Numbering D (withActive L' T))

/-- The value on the movie whose only step is an interaction in the hole `0` of `D` is the
chain map with the entries that `D` induces from the entries of the interaction. -/
theorem movieFunctor_map_single_actStep (σ : LocalStep L L') :
    (movieFunctor so).map (single (actStep D σ T N N')) =
      bracketMap _ _ (so _) (so _) (D.actEntry σ.entry T N.region N.seam N.isRegionGluing
        N'.region N'.seam N'.isRegionGluing)
        (D.isChainMap_actEntry σ.entry T N.region N.seam N.isRegionGluing N'.region N'.seam
          N'.isRegionGluing σ.isChainMap_entry) :=
  (movieFunctor_map so _).trans (Category.id_comp _)

/-- A move and the move back go to the identity modulo homotopy, when the entries of the two
interactions are the two chain maps of one homotopy equivalence between the brackets of their
local pictures. -/
theorem mapClass_actStep_actStep (σ : LocalStep L L') (σ' : LocalStep L' L)
    (h : ∃ E : CubeEquivData L.cubeEdgeMap inferInstance L.numNegative L'.cubeEdgeMap
      inferInstance L'.numNegative, E.hom = σ.entry ∧ E.inv = σ'.entry) :
    mapClass so ((single (actStep D σ T N N')).snoc (actStep D σ' T N' N)) = 𝟙 _ := by
  obtain ⟨E, hE, hE'⟩ := h
  have e : (movieFunctor so).map ((single (actStep D σ T N N')).snoc (actStep D σ' T N' N)) =
      bracketMap _ _ (so _) (so _) (D.actEntry σ.entry T N.region N.seam N.isRegionGluing
          N'.region N'.seam N'.isRegionGluing)
          (D.isChainMap_actEntry σ.entry T N.region N.seam N.isRegionGluing N'.region N'.seam
            N'.isRegionGluing σ.isChainMap_entry) ≫
        bracketMap _ _ (so _) (so _) (D.actEntry σ'.entry T N'.region N'.seam N'.isRegionGluing
          N.region N.seam N.isRegionGluing)
          (D.isChainMap_actEntry σ'.entry T N'.region N'.seam N'.isRegionGluing N.region N.seam
            N.isRegionGluing σ'.isChainMap_entry) :=
    (movieFunctor_map so _).trans
      (congrArg (· ≫ (actStep D σ' T N' N).map (so _) (so _)) (Category.id_comp _))
  exact (congrArg (KomH.quotient (Mat_ (Cob3l 0))).map e).trans
    (((KomH.quotient (Mat_ (Cob3l 0))).map_comp _ _).trans
      (D.quotient_map_bracketMap_actEntry_comp_of_eq T N.region N.seam N.isRegionGluing
        N'.region N'.seam N'.isRegionGluing E σ.entry σ'.entry σ.isChainMap_entry
        σ'.isChainMap_entry hE hE' (so _) (so _)))

/-- **A Reidemeister move inside a diagram goes to a homotopy equivalence**: the value on the
movie whose only step is a first, second or third move, or the inverse of one, in a small disk
of any diagram is an isomorphism modulo homotopy.  The interactions with a crossing are the
Reidemeister moves. -/
theorem isIso_mapClass_reidemeister (σ : LocalStep L L')
    (hσ : L.numCrossings ≠ 0 ∨ L'.numCrossings ≠ 0) :
    IsIso (mapClass so (single (actStep D σ T N N'))) := by
  obtain ⟨E, hE⟩ : ∃ E : LocalEquiv L L', E.entry = σ.entry := by
    rcases σ.exists_localEquiv_or_numCrossings_eq_zero with h | ⟨h, h'⟩
    · exact h
    · exact hσ.elim (fun h₁ => (h₁ h).elim) fun h₁ => (h₁ h').elim
  obtain ⟨so₀, so₀'⟩ : Nonempty (LinearOrder L.State × LinearOrder L'.State) :=
    ⟨LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective,
      LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective⟩
  unfold mapClass
  rw [movieFunctor_map_single_actStep]
  exact D.isIso_quotient_map_bracketMap_actEntry T N.region N.seam N.isRegionGluing N'.region
    N'.seam N'.isRegionGluing σ.entry σ.isChainMap_entry so₀ so₀' (hE ▸ E.isIso_bracketHom so₀ so₀')
    (so _) (so _)

end Reidemeister

section Moves

variable {d : ℕ} {ss : Fin d → List Bool}

/-- **The first Reidemeister move and its inverse.**  In any diagram, the movie that removes a
curl and creates it again in the same small disk goes to the identity modulo homotopy, and so
does the movie that creates a curl and removes it again. -/
theorem mapClass_r1_r1Inv (b a : Bool)
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, !a] ss) [])
    (T : ∀ j, OrientedTangleDiagram (ss j))
    (N : Numbering D (withActive (OrientedTangleDiagram.kink b a) T))
    (N' : Numbering D (withActive (OrientedTangleDiagram.strand a) T)) :
    mapClass so ((single (actStep D (.r1 b a) T N N')).snoc (actStep D (.r1Inv b a) T N' N)) =
        𝟙 _ ∧
      mapClass so ((single (actStep D (.r1Inv b a) T N' N)).snoc (actStep D (.r1 b a) T N N')) =
        𝟙 _ := by
  obtain ⟨E, hE, hE'⟩ := LocalStep.exists_cubeEquivData_r1 b a
  exact ⟨mapClass_actStep_actStep so D T N N' _ _ ⟨E, hE, hE'⟩,
    mapClass_actStep_actStep so D T N' N _ _ ⟨E.symm, hE', hE⟩⟩

/-- **The second Reidemeister move and its inverse.**  In any diagram, the movie that separates
two strands and passes one over the other again in the same small disk goes to the identity
modulo homotopy, and so does the movie with the two steps in the other order. -/
theorem mapClass_r2_r2Inv (a c : Bool)
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, c, !c, !a] ss) [])
    (T : ∀ j, OrientedTangleDiagram (ss j))
    (N : Numbering D (withActive (OrientedTangleDiagram.bigon a c) T))
    (N' : Numbering D (withActive (OrientedTangleDiagram.parallel a c) T)) :
    mapClass so ((single (actStep D (.r2 a c) T N N')).snoc (actStep D (.r2Inv a c) T N' N)) =
        𝟙 _ ∧
      mapClass so ((single (actStep D (.r2Inv a c) T N' N)).snoc (actStep D (.r2 a c) T N N')) =
        𝟙 _ := by
  obtain ⟨E, hE, hE'⟩ := LocalStep.exists_cubeEquivData_r2 a c
  exact ⟨mapClass_actStep_actStep so D T N N' _ _ ⟨E, hE, hE'⟩,
    mapClass_actStep_actStep so D T N' N _ _ ⟨E.symm, hE', hE⟩⟩

/-- **The third Reidemeister move and its inverse.**  In any diagram, the movie that moves a
strand across the crossing of two other strands and back in the same small disk goes to the
identity modulo homotopy, and so does the movie with the two steps in the other order. -/
theorem mapClass_r3_r3Inv (h : Equiv.Perm (Fin 3)) (a b c : Bool)
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, b, c, !a, !b, !c] ss) [])
    (T : ∀ j, OrientedTangleDiagram (ss j))
    (N : Numbering D (withActive (OrientedTangleDiagram.triangle h a b c) T))
    (N' : Numbering D (withActive (OrientedTangleDiagram.triangle' h a b c) T)) :
    mapClass so
        ((single (actStep D (.r3 h a b c) T N N')).snoc (actStep D (.r3Inv h a b c) T N' N)) =
          𝟙 _ ∧
      mapClass so
        ((single (actStep D (.r3Inv h a b c) T N' N)).snoc (actStep D (.r3 h a b c) T N N')) =
          𝟙 _ := by
  obtain ⟨E, hE, hE'⟩ := LocalStep.exists_cubeEquivData_r3 h a b c
  exact ⟨mapClass_actStep_actStep so D T N N' _ _ ⟨E, hE, hE'⟩,
    mapClass_actStep_actStep so D T N' N _ _ ⟨E.symm, hE', hE⟩⟩

/-- **The closed curl.**  The movie that removes the curl of the closed curl, which leaves a
circle, goes to an isomorphism modulo homotopy; its value is not null-homotopic, and not
homotopic to its negative. -/
theorem mapClass_uncurl (b a : Bool) :
    IsIso (mapClass so (single (uncurlStep b a))) ∧
      mapClass so (single (uncurlStep b a)) ≠ 0 ∧
      mapClass so (single (uncurlStep b a)) ≠ -mapClass so (single (uncurlStep b a)) := by
  have hc : (loopStrand a).frame.numCrossings = 0 :=
    (numCrossings_withActive (loop a) (OrientedTangleDiagram.strand a) noPieces _ _ _).trans rfl
  obtain ⟨E, hE⟩ := LocalStep.exists_localEquiv_r1 b a
  obtain ⟨so₀, so₀'⟩ : Nonempty (LinearOrder (OrientedTangleDiagram.kink b a).State ×
      LinearOrder (OrientedTangleDiagram.strand a).State) :=
    ⟨LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective,
      LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective⟩
  have key : ∀ {n : ℤ}, n ≠ 0 → n • mapClass so (single (uncurlStep b a)) ≠ 0 := by
    intro n hn
    unfold mapClass
    rw [show uncurlStep b a = actStep (loop a) (.r1 b a) noPieces (loopKink b a) (loopStrand a)
      from rfl, movieFunctor_map_single_actStep]
    exact (loop a).zsmul_quotient_map_bracketMap_actEntry_ne_zero noPieces (loopKink b a).region
      (loopKink b a).seam (loopKink b a).isRegionGluing (loopStrand a).region
      (loopStrand a).seam (loopStrand a).isRegionGluing (LocalStep.r1 b a).entry
      (LocalStep.r1 b a).isChainMap_entry so₀ so₀' (hE ▸ E.isIso_bracketHom so₀ so₀') hc (so _) (so _) hn
  refine ⟨isIso_mapClass_reidemeister so (loop a) noPieces (loopKink b a) (loopStrand a)
    (.r1 b a) (Or.inl Nat.one_ne_zero), fun h0 => ?_, fun h0 => ?_⟩
  · exact key one_ne_zero ((one_smul ℤ _).trans h0)
  · refine key two_ne_zero ?_
    rw [two_smul]
    nth_rewrite 1 [h0]
    exact neg_add_cancel _

end Moves

/-! ### No generator goes to zero -/

/-- The class of the value on a movie with a marked step is the composite of the classes of the
values on the part before the step, on the step and on the part after it. -/
theorem mapClass_snoc_comp {W X Y Z : OrientedTangleDiagram []} (m : Movie W X)
    (σ : MovieStep X Y) (m' : Movie Y Z) :
    mapClass so ((m.snoc σ).comp m') =
      mapClass so m ≫ mapClass so (single σ) ≫ mapClass so m' := by
  have e : (m.snoc σ).comp m' = m.comp ((single σ).comp m') :=
    (congrArg (fun p : Movie W Y => p.comp m') (Quiver.Path.comp_cons m (Movie.nil X) σ).symm).trans
      (Quiver.Path.comp_assoc m (single σ) m')
  unfold mapClass
  rw [e, (movieFunctor_map_comp so m ((single σ).comp m')).2,
    (movieFunctor_map_comp so (single σ) m').2, Functor.map_comp, Functor.map_comp]

/-- **The death of a circle does not go to zero**: in some diagram, the value on the movie whose
only step is the death of a circle is not null-homotopic.  The torus ends with such a death, and
it goes to twice the identity. -/
theorem exists_mapClass_death_ne_zero :
    ∃ (d : ℕ) (ss : Fin d → List Bool) (b : Bool)
      (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [] ss) [])
      (T : ∀ j, OrientedTangleDiagram (ss j))
      (N : Numbering D (withActive (OrientedTangleDiagram.circles 1 fun _ => b) T))
      (N' : Numbering D (withActive (OrientedTangleDiagram.circles 0 Fin.elim0) T)),
      mapClass so (single (actStep D (.death b) T N N')) ≠ 0 := by
  refine ⟨0, _, !true, island, noPieces, islandCircle (!true), islandEmpty, fun h => ?_⟩
  refine (movieFunctor_map_torus so true).2 ?_
  have e := mapClass_snoc_comp so
    ((((((single (birthStep (!true))).snoc (circleToRing true)).snoc (splitStep true)).snoc
      (ringToBand true)).snoc (mergeStep (!true))).snoc (bandToCircle (!true)))
    (deathStep (!true)) (Movie.nil _)
  exact e.trans ((congrArg (fun f => _ ≫ f ≫ _) h).trans
    ((congrArg (_ ≫ ·) Limits.zero_comp).trans Limits.comp_zero))

/-- **A saddle does not go to zero**: in some diagram, the value on the movie whose only step is
a saddle is not null-homotopic.  The torus contains the saddle that splits a circle into two,
and it goes to twice the identity. -/
theorem exists_mapClass_saddle_ne_zero :
    ∃ (d : ℕ) (ss : Fin d → List Bool) (a : Bool)
      (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, !a, a, !a] ss) [])
      (T : ∀ j, OrientedTangleDiagram (ss j))
      (N : Numbering D (withActive (OrientedTangleDiagram.flat a) T))
      (N' : Numbering D (withActive (OrientedTangleDiagram.turnback a) T)),
      mapClass so (single (actStep D (.saddle a) T N N')) ≠ 0 := by
  refine ⟨0, _, true, ring true, noPieces, ringFlat true, ringTurnback true, fun h => ?_⟩
  refine (movieFunctor_map_torus so true).2 ?_
  have e := mapClass_snoc_comp so
    ((single (birthStep (!true))).snoc (circleToRing true)) (splitStep true)
    ((((single (ringToBand true)).snoc (mergeStep (!true))).snoc (bandToCircle (!true))).snoc
      (deathStep (!true)))
  exact e.trans ((congrArg (fun f => _ ≫ f ≫ _) h).trans
    ((congrArg (_ ≫ ·) Limits.zero_comp).trans Limits.comp_zero))

/-- **The birth of a circle does not go to zero**: in some diagram, the value on the movie whose
only step is the birth of a circle is not null-homotopic.  The torus begins with such a birth,
and it goes to twice the identity. -/
theorem exists_mapClass_birth_ne_zero :
    ∃ (d : ℕ) (ss : Fin d → List Bool) (b : Bool)
      (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [] ss) [])
      (T : ∀ j, OrientedTangleDiagram (ss j))
      (N : Numbering D (withActive (OrientedTangleDiagram.circles 0 Fin.elim0) T))
      (N' : Numbering D (withActive (OrientedTangleDiagram.circles 1 fun _ => b) T)),
      mapClass so (single (actStep D (.birth b) T N N')) ≠ 0 := by
  refine ⟨0, _, !true, island, noPieces, islandEmpty, islandCircle (!true), fun h => ?_⟩
  refine (movieFunctor_map_torus so true).2 ?_
  have e := mapClass_snoc_comp so (Movie.nil _) (birthStep (!true))
    ((((((single (circleToRing true)).snoc (splitStep true)).snoc (ringToBand true)).snoc
      (mergeStep (!true))).snoc (bandToCircle (!true))).snoc (deathStep (!true)))
  exact e.trans ((congrArg (fun f => _ ≫ f ≫ _) h).trans
    ((congrArg (_ ≫ ·) Limits.zero_comp).trans Limits.comp_zero))

end BarNatan.MovieFunctorSanity
