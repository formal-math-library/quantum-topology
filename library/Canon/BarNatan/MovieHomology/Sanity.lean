/-
Tests for the map that a movie of link diagrams induces on homology.
-/
import Canon.BarNatan.MovieHomology
import Canon.BarNatan.KobLift
import Canon.BarNatan.Projectivization.Sanity
import Canon.BarNatan.MovieMap.Sanity
import Canon.BarNatan.KhovanovHomology.Sanity
import Canon.BarNatan.GradedHomology.Sanity
import Canon.Lemmas.BarNatan.ActEntryEquiv
import Canon.Lemmas.BarNatan.BracketReorder
import Canon.Lemmas.BarNatan.CrossinglessHomology

/-!
# Tests for the map of a movie on homology

The map on homology is the homology of the chain map that the functor makes of the chain map of
the movie.  The movie without steps induces the identity and movies played one after the other
induce the composite.  Under every functor the sphere induces zero and the torus twice the
identity; under Khovanov's topological field theory the homology of the empty diagram is the
integers in degree `0`, where these are the multiplications by `0` and by `2`, different from
the identity of the movie without steps, and the birth and the death of a circle induce maps
that are not zero; in the other degrees every movie from the empty diagram induces zero, while for the Hopf
links the movie without steps is not zero in the degrees `2` and `-2`.
Movies with homotopic chain maps induce the same map, and movies whose chain maps agree up to
sign and homotopy induce maps that agree up to sign.  A Reidemeister move, placed anywhere in a
link diagram, induces an isomorphism in every degree; for the curl closed up to a circle, a
diagram with a crossing, it is not zero in degree `0` under Khovanov's theory.  Another choice of
the orders of the states changes the map by the isomorphisms that the reordering of the two
complexes induces, and by nothing else.
-/

namespace BarNatan.MovieHomologySanity

open CategoryTheory
open MovieSanity MovieMapSanity KhovanovHomologySanity

attribute [local instance] Abelian.hasFiniteBiproducts

variable {A : Type 1} [Category.{0} A] [Abelian A] (F : Cob3l 0 ⥤ A) [F.Additive]
  (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))

/-! ### Zero and multiples -/

/-- The map on homology of the zero chain map is zero. -/
theorem homology_map_zero {Ω Ω' : Kom (Mat_ (Cob3l 0))} (r : ℤ) :
    (homology F r).map ((KomH.quotient (Mat_ (Cob3l 0))).map (0 : Ω ⟶ Ω')) = 0 :=
  ((finiteLength (Mat_ (Cob3l 0))).ι ⋙
    (Mat_.lift F).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
    HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) r).map_zero _ _

/-- The map on homology of a multiple of a chain map is the multiple of its map. -/
theorem homology_map_zsmul {Ω Ω' : Kom (Mat_ (Cob3l 0))} (f : Ω ⟶ Ω') (n : ℤ) (r : ℤ) :
    (homology F r).map ((KomH.quotient (Mat_ (Cob3l 0))).map (n • f)) =
      n • (homology F r).map ((KomH.quotient (Mat_ (Cob3l 0))).map f) :=
  ((finiteLength (Mat_ (Cob3l 0))).ι ⋙
    (Mat_.lift F).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
    HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) r).map_zsmul

/-! ### The orders of the states -/

/-- **The orders of the states do not matter**: for two choices `so`, `so'` of the orders of the
states of all diagrams, the map that a movie induces for `so'` is the map that it induces for
`so`, between the isomorphisms on homology of the reordering isomorphisms of the formal complexes
of its first and of its last diagram. -/
theorem homologyMap_reorder
    (so' : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
    {X Y : OrientedTangleDiagram []} (m : Movie X Y) (r : ℤ) :
    Movie.homologyMap F so' m r =
      ((homology F r).mapIso ((KomH.quotient (Mat_ (Cob3l 0))).mapIso
          (bracketMapReorderIso X (so X) (so' X)))).inv ≫
        Movie.homologyMap F so m r ≫
        ((homology F r).mapIso ((KomH.quotient (Mat_ (Cob3l 0))).mapIso
          (bracketMapReorderIso Y (so Y) (so' Y)))).hom :=
  (congrArg (homology F r).map
      ((congrArg (KomH.quotient (Mat_ (Cob3l 0))).map (Movie.map_reorder so so' m)).trans
        (((KomH.quotient (Mat_ (Cob3l 0))).map_comp _ _).trans
          (congrArg (_ ≫ ·) ((KomH.quotient (Mat_ (Cob3l 0))).map_comp _ _))))).trans
    (((homology F r).map_comp _ _).trans (congrArg (_ ≫ ·) ((homology F r).map_comp _ _)))

/-! ### Movies played one after the other -/

/-- **The movie without steps induces the identity**, under every functor and in every
degree. -/
theorem homologyMap_nil (X : OrientedTangleDiagram []) (r : ℤ) :
    Movie.homologyMap F so (Movie.nil X) r =
      𝟙 ((homology F r).obj ⟨(toKob 0).obj (khovanovBracket X Fin.instLinearOrder (so X))⟩) :=
  (congrArg (homology F r).map ((KomH.quotient (Mat_ (Cob3l 0))).map_id _)).trans
    ((homology F r).map_id _)

/-- A movie followed by a step induces the map of the movie followed by the map of the step. -/
theorem homologyMap_snoc {X Y Z : OrientedTangleDiagram []} (m : Movie X Y) (σ : MovieStep Y Z)
    (r : ℤ) :
    Movie.homologyMap F so (m.snoc σ) r =
      Movie.homologyMap F so m r ≫ Movie.homologyMap F so (single σ) r :=
  (congrArg (homology F r).map ((congrArg (KomH.quotient (Mat_ (Cob3l 0))).map
    ((map_snoc so m σ).trans (congrArg (Movie.map so m ≫ ·)
      ((Category.id_comp _).symm.trans (map_snoc so (Movie.nil Y) σ).symm)))).trans
    ((KomH.quotient (Mat_ (Cob3l 0))).map_comp _ _))).trans ((homology F r).map_comp _ _)

attribute [local instance] movieQuiver in
/-- **Movies played one after the other induce the composite** of their maps on homology. -/
theorem homologyMap_comp {X Y Z : OrientedTangleDiagram []} (m : Movie X Y) (n : Movie Y Z)
    (r : ℤ) :
    Movie.homologyMap F so (m.comp n) r =
      Movie.homologyMap F so m r ≫ Movie.homologyMap F so n r :=
  (congrArg (homology F r).map ((congrArg (KomH.quotient (Mat_ (Cob3l 0))).map
    (map_comp so m n)).trans ((KomH.quotient (Mat_ (Cob3l 0))).map_comp _ _))).trans
    ((homology F r).map_comp _ _)

/-- The movie whose only step relabels nothing induces the identity. -/
theorem homologyMap_single_relabel_refl {X : OrientedTangleDiagram []}
    (h : X.IsRelabelling X (Equiv.refl _) 0 (Equiv.refl _)) (r : ℤ) :
    Movie.homologyMap F so (single (MovieEntrySanity.relabelStep h)) r =
      𝟙 ((homology F r).obj ⟨(toKob 0).obj (khovanovBracket X Fin.instLinearOrder (so X))⟩) :=
  (congrArg (homology F r).map ((congrArg (KomH.quotient (Mat_ (Cob3l 0))).map
    (map_single_relabel_refl h so)).trans ((KomH.quotient (Mat_ (Cob3l 0))).map_id _))).trans
    ((homology F r).map_id _)

/-! ### The sphere and the torus -/

/-- **The sphere induces zero**, under every functor and in every degree: a circle is born and
dies. -/
theorem homologyMap_sphere (b : Bool) (r : ℤ) : Movie.homologyMap F so (sphere b) r = 0 :=
  (congrArg (fun f => (homology F r).map ((KomH.quotient (Mat_ (Cob3l 0))).map f))
    (map_sphere so b)).trans (homology_map_zero F r)

/-- **The torus induces twice the identity**, under every functor and in every degree: a circle
is born, splits into two circles which merge again, and dies. -/
theorem homologyMap_torus (a : Bool) (r : ℤ) :
    Movie.homologyMap F so (torus a) r =
      (2 : ℤ) • 𝟙 ((homology F r).obj ⟨(toKob 0).obj
        (khovanovBracket islandEmpty.frame Fin.instLinearOrder (so islandEmpty.frame))⟩) :=
  (congrArg (fun f => (homology F r).map ((KomH.quotient (Mat_ (Cob3l 0))).map f))
    (map_torus so a)).trans ((homology_map_zsmul F _ 2 r).trans
      (congrArg ((2 : ℤ) • ·) ((congrArg (homology F r).map
        ((KomH.quotient (Mat_ (Cob3l 0))).map_id _)).trans ((homology F r).map_id _))))

/-! ### The map in Mathlib's terms -/

/-- **The map of a movie on homology is the homology of a chain map**: the functor `F`, extended
to formal direct sums by Mathlib's `Mat_.lift`, is applied to every component of the chain map
of the movie, and the value is the map that the resulting chain map of complexes in `A` induces
on the homology in degree `r`. -/
theorem homologyMap_eq_homologyMap {X Y : OrientedTangleDiagram []} (m : Movie X Y) (r : ℤ) :
    Movie.homologyMap F so m r =
      HomologicalComplex.homologyMap
        (((Mat_.lift F).mapHomologicalComplex (ComplexShape.up ℤ)).map (m.map so).hom) r :=
  rfl

/-- The map of a movie on homology is the homology of the chain map that the extension
`BarNatan.kobLift F` of `F` to formal complexes makes of the chain map of the movie. -/
theorem homologyMap_eq_homologyMap_kobLift {X Y : OrientedTangleDiagram []} (m : Movie X Y)
    (r : ℤ) :
    Movie.homologyMap F so m r =
      HomologicalComplex.homologyMap ((kobLift F).map (m.map so)).hom r :=
  rfl

/-! ### Khovanov's topological field theory -/

/-- **The values on the sphere and on the torus.**  Under Khovanov's topological field theory
the homology of the empty diagram in degree `0` is the integers, and there the movie without
steps, the sphere and the torus induce the multiplications by `1`, by `0` and by `2`. -/
theorem exists_iso_int_homologyMap (a b : Bool) :
    ∃ e : (homology tqft 0).obj ⟨(toKob 0).obj
        (khovanovBracket islandEmpty.frame Fin.instLinearOrder (so _))⟩ ≅ ModuleCat.of ℤ ℤ,
      (∀ x : ℤ, e.hom (Movie.homologyMap tqft so (Movie.nil _) 0 (e.inv x)) = x) ∧
      (∀ x : ℤ, e.hom (Movie.homologyMap tqft so (sphere b) 0 (e.inv x)) = 0) ∧
      ∀ x : ℤ, e.hom (Movie.homologyMap tqft so (torus a) 0 (e.inv x)) = 2 * x := by
  obtain ⟨h1, -⟩ := numCrossings_examples true true
  have hl : islandEmpty.frame.arcs.loops = 0 :=
    (Prod.mk.inj ((counts_frame _).trans (count_examples true true).1)).2
  obtain ⟨-, ⟨e₀⟩⟩ := diagramHomology_of_crossingless islandEmpty.frame h1 Fin.instLinearOrder
    (so _)
  have : IsEmpty (Fin islandEmpty.frame.arcs.loops) := by
    rw [hl]
    infer_instance
  let e : (homology tqft 0).obj ⟨(toKob 0).obj
      (khovanovBracket islandEmpty.frame Fin.instLinearOrder (so _))⟩ ≅ ModuleCat.of ℤ ℤ :=
    eqToIso (congrArg (fun K => (homology tqft 0).obj ⟨K⟩)
      (toKob_obj_khovanovBracket islandEmpty.frame Fin.instLinearOrder (so _))) ≪≫ e₀ ≪≫
      (LinearEquiv.funUnique (Finset (Fin islandEmpty.frame.arcs.loops)) ℤ ℤ).toModuleIso
  refine ⟨e, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · rw [homologyMap_nil]
    simp
  · rw [homologyMap_sphere]
    simp
  · rw [homologyMap_torus]
    simp

/-- Under Khovanov's topological field theory the torus, the sphere and the movie without steps
induce three different maps on the homology of the empty diagram in degree `0`: the map of a
movie is not determined by its first and its last diagram. -/
theorem homologyMap_ne (a b : Bool) :
    Movie.homologyMap tqft so (torus a) 0 ≠ Movie.homologyMap tqft so (sphere b) 0 ∧
    Movie.homologyMap tqft so (torus a) 0 ≠ Movie.homologyMap tqft so (Movie.nil _) 0 ∧
    Movie.homologyMap tqft so (sphere b) 0 ≠ Movie.homologyMap tqft so (Movie.nil _) 0 := by
  obtain ⟨e, h1, h2, h3⟩ := exists_iso_int_homologyMap so a b
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h' : (2 : ℤ) * 1 = 0 :=
      (h3 1).symm.trans ((congrArg (fun f => e.hom (f (e.inv 1))) h).trans (h2 1))
    omega
  · have h' : (2 : ℤ) * 1 = 1 :=
      (h3 1).symm.trans ((congrArg (fun f => e.hom (f (e.inv 1))) h).trans (h1 1))
    omega
  · have h' : (0 : ℤ) = 1 :=
      (h2 1).symm.trans ((congrArg (fun f => e.hom (f (e.inv 1))) h).trans (h1 1))
    omega

/-- Under Khovanov's topological field theory the birth of a circle and the death of a circle
induce maps that are not zero, although the birth followed by the death induces zero: the torus
begins with a birth and ends with a death, and does not induce zero. -/
theorem homologyMap_birth_death_ne_zero (b : Bool) :
    Movie.homologyMap tqft so (single (birthStep b)) 0 ≠ 0 ∧
    Movie.homologyMap tqft so (single (deathStep b)) 0 ≠ 0 := by
  have key : ∀ a : Bool, Movie.homologyMap tqft so (single (birthStep (!a))) 0 ≠ 0 ∧
      Movie.homologyMap tqft so (single (deathStep (!a))) 0 ≠ 0 := by
    intro a
    have h0 : Movie.homologyMap tqft so (torus a) 0 ≠ 0 := fun h =>
      (homologyMap_ne so a true).1 (h.trans (homologyMap_sphere tqft so true 0).symm)
    refine ⟨fun h => h0 ?_, fun h => h0 ?_⟩
    · unfold torus
      rw [homologyMap_snoc, homologyMap_snoc, homologyMap_snoc, homologyMap_snoc,
        homologyMap_snoc, homologyMap_snoc, h]
      simp only [Limits.zero_comp]
    · unfold torus
      rw [homologyMap_snoc, h, Limits.comp_zero]
  cases b
  · exact key true
  · exact key false

/-! ### The degree -/

/-- Under Khovanov's topological field theory the movie without steps of a link diagram without
crossings induces a map that is not zero in degree `0`. -/
theorem homologyMap_nil_ne_zero {X : OrientedTangleDiagram []} (hX : X.numCrossings = 0) :
    Movie.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so
      (Movie.nil X) 0 ≠ 0 := fun h =>
  zsmul_id_homology_khovanovTQFT_ne_zero hX Fin.instLinearOrder (so X) one_ne_zero
    ((one_smul ℤ _).trans ((homologyMap_nil _ so X 0).symm.trans h))

/-- In a degree other than `0` every movie that begins with a link diagram without crossings
induces zero, under every functor: the homology of such a diagram is concentrated in
degree `0`. -/
theorem homologyMap_eq_zero_of_crossingless {X Y : OrientedTangleDiagram []}
    (hX : X.numCrossings = 0) (m : Movie X Y) (r : ℤ) (hr : r ≠ 0) :
    Movie.homologyMap F so m r = 0 :=
  (isZero_homology_of_crossingless F hX Fin.instLinearOrder (so X) r hr).eq_of_src _ _

/-- **A movie acts in every homological degree.**  For the Hopf links, whose homology reaches
the degrees `2` and `-2`, the movie without steps induces a map that is not zero in those
degrees. -/
theorem homologyMap_nil_hopfLink_ne_zero :
    Movie.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so
        (Movie.nil (hopfLink true)) 2 ≠ 0 ∧
      Movie.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so
        (Movie.nil (hopfLink false)) (-2) ≠ 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine (GradedHomologySanity.khovanovHomologyPart_hopfLink_true_top
      Fin.instLinearOrder (so _)).1 (eq_bot_iff.2 fun x _ => (Submodule.mem_bot ℤ).2 ?_)
    exact congrArg (fun g => g.hom x) ((homologyMap_nil _ so _ 2).symm.trans h)
  · refine (GradedHomologySanity.khovanovHomologyPart_hopfLink_false_bottom
      Fin.instLinearOrder (so _)).1 (eq_bot_iff.2 fun x _ => (Submodule.mem_bot ℤ).2 ?_)
    exact congrArg (fun g => g.hom x) ((homologyMap_nil _ so _ (-2)).symm.trans h)

/-! ### Homotopy and sign -/

/-- Movies whose chain maps are homotopic induce the same map on homology. -/
theorem homologyMap_eq_of_homotopic {X Y : OrientedTangleDiagram []} (m m' : Movie X Y)
    (h : Kom.homotopic (Mat_ (Cob3l 0)) (m.map so) (m'.map so)) (r : ℤ) :
    Movie.homologyMap F so m r = Movie.homologyMap F so m' r :=
  map_eq_of_homotopic F _ _ h r

/-- **Movies whose chain maps agree up to sign and homotopy induce maps that agree up to
sign.**  The hypothesis is the equality in the projectivization of `Kob/h` that the
functoriality theorem asserts of two movies presenting isotopic cobordisms. -/
theorem homologyMap_eq_or_eq_neg {X Y : OrientedTangleDiagram []} (m m' : Movie X Y)
    (h : (Projectivization.functor (KomH (Mat_ (Cob3l 0)))).map
        ((Quotient.functor (Kom.homotopic (Mat_ (Cob3l 0)))).map (m.map so)) =
      (Projectivization.functor (KomH (Mat_ (Cob3l 0)))).map
        ((Quotient.functor (Kom.homotopic (Mat_ (Cob3l 0)))).map (m'.map so))) (r : ℤ) :
    Movie.homologyMap F so m r = Movie.homologyMap F so m' r ∨
      Movie.homologyMap F so m r = -Movie.homologyMap F so m' r := by
  rcases (Projectivization.functor_map_eq_iff _ _).1 h with h' | h'
  · exact Or.inl (congrArg (homology F r).map h')
  · exact Or.inr ((congrArg (homology F r).map (h'.trans
      ((KomH.quotient (Mat_ (Cob3l 0))).map_neg (f := m'.map so)).symm)).trans (map_neg F _ r))

/-- A movie whose chain map is an isomorphism modulo homotopy induces an isomorphism on
homology. -/
theorem isIso_homologyMap {X Y : OrientedTangleDiagram []} (m : Movie X Y)
    (h : IsIso ((KomH.quotient (Mat_ (Cob3l 0))).map (m.map so))) (r : ℤ) :
    IsIso (Movie.homologyMap F so m r) :=
  have := h
  (homology F r).map_isIso ((KomH.quotient (Mat_ (Cob3l 0))).map (m.map so))

/-! ### Reidemeister moves -/

/-- **A Reidemeister move induces an isomorphism on homology.**  An elementary string
interaction with a crossing on one of its two sides is a first, second or third Reidemeister
move or the inverse of one; placed into any outer diagram, the movie of this one step induces
an isomorphism in every degree, under every functor. -/
theorem isIso_homologyMap_reidemeister {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
    {L L' : OrientedTangleDiagram s₀} (σ : LocalStep L L')
    (hσ : L.numCrossings ≠ 0 ∨ L'.numCrossings ≠ 0) (T : ∀ j, OrientedTangleDiagram (ss j))
    {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
    (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
    (hJ : D.IsRegionGluing (withActive L T) J)
    {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
    (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
    (hJ' : D.IsRegionGluing (withActive L' T) J') (r : ℤ) :
    IsIso (Movie.homologyMap F so (single (MovieStep.act D σ T J ν hJ J' ν' hJ')) r) := by
  obtain ⟨E, hE⟩ : ∃ E : LocalEquiv L L', E.entry = σ.entry := by
    rcases σ.exists_localEquiv_or_numCrossings_eq_zero with h | ⟨h, h'⟩
    · exact h
    · exact hσ.elim (fun h₁ => (h₁ h).elim) fun h₁ => (h₁ h').elim
  obtain ⟨so₀, so₀'⟩ : Nonempty (LinearOrder L.State × LinearOrder L'.State) :=
    ⟨LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective,
      LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective⟩
  refine isIso_homologyMap F so _ ?_ r
  have key := D.isIso_quotient_map_bracketMap_actEntry T J ν hJ J' ν' hJ' σ.entry
    σ.isChainMap_entry so₀ so₀' (hE ▸ E.isIso_bracketHom so₀ so₀') (so _) (so _)
  have e : Movie.map so (single (MovieStep.act D σ T J ν hJ J' ν' hJ')) =
      bracketMap _ _ (so _) (so _) (D.actEntry σ.entry T J ν hJ J' ν' hJ')
        (D.isChainMap_actEntry σ.entry T J ν hJ J' ν' hJ' σ.isChainMap_entry) :=
    Category.id_comp _
  rw [e]
  exact key

/-- **The curl closed up to a circle.**  The first Reidemeister move that removes the curl, a
diagram with one crossing, and leaves a circle induces an isomorphism on homology in every
degree; under Khovanov's topological field theory the isomorphism in degree `0` is not zero. -/
theorem homologyMap_uncurl (b a : Bool) :
    (∀ r : ℤ, IsIso (Movie.homologyMap F so (single (uncurlStep b a)) r)) ∧
      Movie.homologyMap tqft so (single (uncurlStep b a)) 0 ≠ 0 := by
  have hc : (loopStrand a).frame.numCrossings = 0 :=
    (numCrossings_withActive (loop a) (OrientedTangleDiagram.strand a) noPieces _ _ _).trans rfl
  have hk : (OrientedTangleDiagram.kink b a).numCrossings ≠ 0 ∨
      (OrientedTangleDiagram.strand a).numCrossings ≠ 0 :=
    Or.inl (by cases a <;> cases b <;> decide)
  refine ⟨fun r =>
    isIso_homologyMap_reidemeister F so (loop a) (.r1 b a) hk noPieces _ _ _ _ _ _ r,
    fun h0 => ?_⟩
  have : IsIso (Movie.homologyMap tqft so (single (uncurlStep b a)) 0) :=
    isIso_homologyMap_reidemeister _ so (loop a) (.r1 b a) hk noPieces _ _ _ _ _ _ 0
  refine zsmul_id_homology_khovanovTQFT_ne_zero hc Fin.instLinearOrder (so _) one_ne_zero
    ((one_smul ℤ _).trans ?_)
  exact (IsIso.inv_hom_id (Movie.homologyMap tqft so (single (uncurlStep b a)) 0)).symm.trans
    ((congrArg (inv (Movie.homologyMap tqft so (single (uncurlStep b a)) 0) ≫ ·) h0).trans
      Limits.comp_zero)

end BarNatan.MovieHomologySanity
