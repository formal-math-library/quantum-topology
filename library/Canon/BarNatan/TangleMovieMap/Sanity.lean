/-
Tests for the chain maps of movies of tangle diagrams.
-/
import Canon.BarNatan.MovieMap.Sanity
import Canon.BarNatan.TangleMovieEntry.Sanity
import Canon.BarNatan.TangleMovieMap
import Canon.Lemmas.BarNatan.Assembly.PlacedMovie
import Canon.Lemmas.BarNatan.BirthDeathSign
import Canon.Lemmas.BarNatan.Ends.EntryLinear
import Canon.Lemmas.BarNatan.Ends.Homotopy
import Canon.Lemmas.BarNatan.Ends.MovieMap

/-!
# Tests for the chain maps of movies of tangle diagrams

* For movies of link diagrams they are the chain maps of `BarNatan.Movie.map`.
* The movie without steps has the identity, and a movie played after another has the composite.
* A relabelling that changes nothing has the identity.
* The chain maps are homogeneous of the degree of the cobordism.
* They respect the operations of the canopolies: a movie that is placed into the free hole of a
  planar arc diagram `D` has the chain map `D(Ψ, I, …, I)`.
* Anywhere inside a tangle diagram, a circle that is born and dies has the chain map `0`, because of
  the relation for spheres, and a torus, which takes two saddles, has twice the identity; a curl
  that is added and removed has the identity, and so has a strand that is passed over another one
  and back.
* Every Reidemeister move has a homotopy equivalence, and the move back has its inverse.
-/

namespace BarNatan.TangleMovieMapSanity

open CategoryTheory TangleMovieEntrySanity
open OrientedTangleDiagram (strand kink circles parallel bigon)

/-- **The chain map of a movie of link diagrams** is that of `BarNatan.Movie.map`. -/
theorem map_toTangle
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
    {X Y : OrientedTangleDiagram []} (M : Movie X Y) : M.toTangle.map so = M.map so :=
  M.map_toTangle so

variable {s : List Bool}
  (so : ∀ Z : OrientedTangleDiagram s, LinearOrder (Fin Z.numCrossings → Bool))

/-- The chain map of a movie with the entries of the identity is the identity. -/
theorem map_eq_id {X : OrientedTangleDiagram s} {m : TangleMovie X X}
    (h : m.entry = fun a a' => cubeDelta (fun u => Cob3l.of (X.smoothing u)) a a') :
    m.map so = 𝟙 _ := by
  refine Eq.trans ?_ (bracketMap_cubeDelta (so X) (isChainMap_cubeDelta_self _))
  rw [TangleMovie.map]
  congr 1

/-- The chain map of a movie with the entries `0` is `0`. -/
theorem map_eq_zero {X Y : OrientedTangleDiagram s} {m : TangleMovie X Y}
    (h : m.entry = fun _ _ => 0) : m.map so = 0 := by
  refine ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun j => ?_)
  refine (bracketMap_hom_f _ _ _ _ _ _ j).trans ?_
  rw [h]
  exact (congrArg (_ ≫ ·) Limits.zero_comp).trans Limits.comp_zero

/-- The movie without steps has the identity. -/
theorem map_nil (X : OrientedTangleDiagram s) : (TangleMovie.nil X).map so = 𝟙 _ :=
  map_eq_id so rfl

/-- The chain map of a movie followed by a step. -/
theorem map_snoc {X Y Z : OrientedTangleDiagram s} (m : TangleMovie X Y) (σ : TangleStep Y Z) :
    (m.snoc σ).map so = m.map so ≫ bracketMap Y Z (so Y) (so Z) σ.entry σ.isChainMap_entry := by
  rw [TangleMovie.map, TangleMovie.map, bracketMap_comp]
  congr 1
  exact m.entry_snoc σ

attribute [local instance] tangleMovieQuiver in
/-- **A movie played after another has the composite of the chain maps.** -/
theorem map_comp {X Y Z : OrientedTangleDiagram s} (m : TangleMovie X Y) (m' : TangleMovie Y Z) :
    TangleMovie.map so (m.comp m') = m.map so ≫ m'.map so := by
  induction m' with
  | nil => exact ((map_nil so Y).symm ▸ (Category.comp_id (m.map so)).symm :)
  | cons m' σ ih =>
    refine (map_snoc so (m.comp m') σ).trans ?_
    rw [ih, Category.assoc]
    exact congrArg (m.map so ≫ ·) (map_snoc so m' σ).symm

/-- **The relabelling that changes nothing** has the identity. -/
theorem map_relabel_refl {X : OrientedTangleDiagram s}
    (h : X.IsRelabelling X (Equiv.refl _) 0 (Equiv.refl _)) :
    ((TangleMovie.nil X).snoc (.relabel (Equiv.refl _) 0 (Equiv.refl _) h)).map so = 𝟙 _ := by
  rw [map_snoc, map_nil, Category.id_comp]
  refine Eq.trans ?_ (bracketMap_cubeDelta (so X) (isChainMap_cubeDelta_self _))
  congr 1
  funext a a'
  by_cases ha : a' = a
  · subst ha
    exact (tangleRelabelEntry_refl _).trans
      (cubeDelta_self (fun u => Cob3l.of (X.smoothing u)) a').symm
  · exact (tangleRelabelEntry_eq_zero _ _ _ ha).trans
      (cubeDelta_of_ne (fun u => Cob3l.of (X.smoothing u)) (Ne.symm ha)).symm

/-- **The degree.**  The chain map of a movie from `X` to `Y` is homogeneous, for every matrix entry
between two smoothings: of the degree of the cobordism, plus the difference of the numbers `n₊ - n₋`
of `X` and of `Y`, by which the brackets are shifted. -/
theorem map_f_mem_homogeneous {X Y : OrientedTangleDiagram s} (m : TangleMovie X Y) (i : ℤ)
    (p : (((toKob s.length).obj (khovanovBracket X Fin.instLinearOrder (so X))).obj.X i).ι)
    (p' : (((toKob s.length).obj (khovanovBracket Y Fin.instLinearOrder (so Y))).obj.X i).ι) :
    ((m.map so).hom.f i) p p' ∈ Cob3l.homogeneous _ _
      (m.degree + (X.numPositive - X.numNegative) - (Y.numPositive - Y.numNegative)) := by
  have e : m.degree + ((X.numPositive : ℤ) - X.numNegative) - (Y.numPositive - Y.numNegative) =
      X.numPositive - X.numNegative - (Y.numPositive - Y.numNegative) + m.degree := by ring
  rw [e]
  exact m.map_f_mem_homogeneous so i p p'

/-! ### The canopolies -/

section Canopoly

variable {s' : List Bool} (E : TangleContext s' s)

/-- **The chain maps form a morphism of canopolies.**  Every movie `m` of tangle diagrams can be
placed into the free hole of a planar arc diagram `D` with tangle diagrams in the other holes, and
there it has the chain map `D(Ψ, I, …, I)`, where `Ψ` is the chain map of `m`. -/
theorem exists_isPlaced_map {X Y : OrientedTangleDiagram s'} (m : TangleMovie X Y) :
    ∃ M, E.IsPlaced m M ∧ M.map so = bracketMap (E.fill X) (E.fill Y) (so _) (so _)
      (E.fillEntry m.entry) (E.arcs.isChainMap_tangleActEntry m.entry E.piece (E.region X)
        (E.seam X) (E.isRegionGluing X) (E.region Y) (E.seam Y) (E.isRegionGluing Y)
        m.isChainMap_entry) := by
  obtain ⟨M, hM, h⟩ := E.exists_isPlaced m
  refine ⟨M, hM, ?_⟩
  rw [TangleMovie.map]
  congr 1

end Canopoly

/-! ### The torus -/

section Torus

open MovieSanity (islandEmpty torus)

/-- The entries of the torus are twice those of the identity. -/
theorem entry_torus (a : Bool) (x x' : islandEmpty.frame.State) : (torus a).toTangle.entry x x' =
    (2 : ℤ) • cubeDelta (fun u => Cob3l.of (islandEmpty.frame.smoothing u)) x x' := by
  have hX : islandEmpty.frame.numCrossings = 0 := (MovieMapSanity.numCrossings_examples a a).1
  let so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool) :=
    fun Z => LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have h := MovieMapSanity.map_torus so a
  rw [Movie.map_eq_bracketMap so, bracketMap_eq_bracketHom,
    bracketHom_eq_crossinglessHom_of_crossingless hX hX] at h
  rw [Movie.entry_toTangle]
  exact eq_of_quotient_map_crossinglessHom_eq hX hX _ _
    (congrArg _ (h.trans (crossinglessHom_zsmul_cubeDelta hX (so _) 2).symm)) x x'

/-- **The torus** has twice the identity, because of the relation for tori: a circle is born, a
saddle splits it into two circles, a saddle merges them again, and the circle dies. -/
theorem map_torus (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
    (a : Bool) : (torus a).toTangle.map so = (2 : ℤ) • 𝟙 _ :=
  ((torus a).map_toTangle so).trans (MovieMapSanity.map_torus so a)

/-- **A torus anywhere inside a tangle diagram** has twice the identity, too. -/
theorem exists_isPlaced_map_torus (E : TangleContext [] s) (a : Bool) :
    ∃ M, E.IsPlaced (torus a).toTangle M ∧ M.map so = (2 : ℤ) • 𝟙 _ := by
  obtain ⟨M, hM, h⟩ := E.exists_isPlaced (torus a).toTangle
  have h' : ∀ x x', M.entry x x' =
      (2 : ℤ) • cubeDelta (fun u => Cob3l.of ((E.fill islandEmpty.frame).smoothing u)) x x' := by
    intro x x'
    rw [h, show (torus a).toTangle.entry = fun y y' =>
      (2 : ℤ) • cubeDelta (fun u => Cob3l.of (islandEmpty.frame.smoothing u)) y y' from
        funext₂ (entry_torus a)]
    exact (E.arcs.tangleActEntry_zsmul 2 _ E.piece _ _ _ _ _ _ x x').trans (congrArg _
      (E.arcs.tangleActEntry_cubeDelta E.piece _ _ (E.isRegionGluing _) x x'))
  refine ⟨M, hM, (bracketMap_zsmul_of_ends _ _ 2 h' (isChainMap_cubeDelta_self _) _).trans ?_⟩
  rw [bracketMap_cubeDelta]

end Torus

/-! ### Interactions -/

section Places

variable {d : ℕ} {ss : Fin d → List Bool} (T : ∀ j, OrientedTangleDiagram (ss j))

/-- **A circle that is born and dies** anywhere inside a tangle diagram has the chain map `0`: its
surface has a sphere as a component. -/
theorem map_birth_death (b : Bool)
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [] ss) s)
    {m : ℕ} (J : D.PieceRegion (withActive (circles 0 Fin.elim0) T) → Fin m)
    (ν : Fin (Fintype.card (D.SeamLoop (withActive (circles 0 Fin.elim0) T))) ≃
      D.SeamLoop (withActive (circles 0 Fin.elim0) T))
    (hJ : D.IsRegionGluing (withActive (circles 0 Fin.elim0) T) J)
    {m' : ℕ} (J' : D.PieceRegion (withActive (circles 1 fun _ => b) T) → Fin m')
    (ν' : Fin (Fintype.card (D.SeamLoop (withActive (circles 1 fun _ => b) T))) ≃
      D.SeamLoop (withActive (circles 1 fun _ => b) T))
    (hJ' : D.IsRegionGluing (withActive (circles 1 fun _ => b) T) J') :
    (twice D T J ν hJ J' ν' hJ' (.birth b) (.death b)).map so = 0 :=
  map_eq_zero so (entry_birth_death T b D J ν hJ J' ν' hJ')

/-- **A curl that is added and removed** anywhere inside a tangle diagram has the identity. -/
theorem map_r1Inv_r1 (b a : Bool)
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, !a] ss) s)
    {m : ℕ} (J : D.PieceRegion (withActive (strand a) T) → Fin m)
    (ν : Fin (Fintype.card (D.SeamLoop (withActive (strand a) T))) ≃
      D.SeamLoop (withActive (strand a) T))
    (hJ : D.IsRegionGluing (withActive (strand a) T) J)
    {m' : ℕ} (J' : D.PieceRegion (withActive (kink b a) T) → Fin m')
    (ν' : Fin (Fintype.card (D.SeamLoop (withActive (kink b a) T))) ≃
      D.SeamLoop (withActive (kink b a) T))
    (hJ' : D.IsRegionGluing (withActive (kink b a) T) J') :
    (twice D T J ν hJ J' ν' hJ' (.r1Inv b a) (.r1 b a)).map so = 𝟙 _ :=
  map_eq_id so (entry_r1Inv_r1 T b a D J ν hJ J' ν' hJ')

/-- **A strand that is passed over another one and back**, anywhere inside a tangle diagram, has the
identity. -/
theorem map_r2Inv_r2 (a b : Bool)
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, b, !b, !a] ss) s)
    {m : ℕ} (J : D.PieceRegion (withActive (parallel a b) T) → Fin m)
    (ν : Fin (Fintype.card (D.SeamLoop (withActive (parallel a b) T))) ≃
      D.SeamLoop (withActive (parallel a b) T))
    (hJ : D.IsRegionGluing (withActive (parallel a b) T) J)
    {m' : ℕ} (J' : D.PieceRegion (withActive (bigon a b) T) → Fin m')
    (ν' : Fin (Fintype.card (D.SeamLoop (withActive (bigon a b) T))) ≃
      D.SeamLoop (withActive (bigon a b) T))
    (hJ' : D.IsRegionGluing (withActive (bigon a b) T) J') :
    (twice D T J ν hJ J' ν' hJ' (.r2Inv a b) (.r2 a b)).map so = 𝟙 _ :=
  map_eq_id so (entry_r2Inv_r2 T a b D J ν hJ J' ν' hJ')

end Places

/-! ### Reidemeister moves -/

section Reidemeister

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) s)
  {L L' : OrientedTangleDiagram s₀} (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
  (hJ' : D.IsRegionGluing (withActive L' T) J')

/-- The chain map of one interaction `σ` in the hole `0` of `D` is `D(Ψ, I, …, I)`, where `Ψ` is the
chain map of `σ`. -/
theorem map_act (σ : LocalStep L L') :
    ((TangleMovie.nil _).snoc (.act D σ T J ν hJ J' ν' hJ')).map so =
      bracketMap _ _ (so _) (so _) (D.tangleActEntry σ.entry T J ν hJ J' ν' hJ')
        (D.isChainMap_tangleActEntry σ.entry T J ν hJ J' ν' hJ' σ.isChainMap_entry) := by
  rw [map_snoc, map_nil, Category.id_comp]
  rfl

/-- If the chain maps of two interactions in opposite directions are inverse to each other modulo
homotopy, then one after the other, anywhere inside a tangle diagram, they have the identity modulo
homotopy. -/
theorem quotient_map_twice (σ : LocalStep L L') (τ : LocalStep L' L)
    (h : ∃ E : CubeEquivData L.cubeEdgeMap inferInstance L.numNegative L'.cubeEdgeMap
      inferInstance L'.numNegative, E.hom = σ.entry ∧ E.inv = τ.entry) :
    (KomH.quotient (Mat_ (Cob3l s.length))).map
      ((twice D T J ν hJ J' ν' hJ' σ τ).map so) = 𝟙 _ := by
  obtain ⟨E, hE, hE'⟩ := h
  rw [map_snoc, map_act, Functor.map_comp]
  exact D.quotient_map_bracketMap_tangleActEntry_comp_of_eq T J ν hJ J' ν' hJ' E σ.entry τ.entry
    σ.isChainMap_entry τ.isChainMap_entry hE hE' (so _) (so _)

/-- **Every Reidemeister move** anywhere inside a tangle diagram has a homotopy equivalence. -/
theorem isIso_quotient_map_act (σ : LocalStep L L')
    (hσ : L.numCrossings ≠ 0 ∨ L'.numCrossings ≠ 0) :
    IsIso ((KomH.quotient (Mat_ (Cob3l s.length))).map
      (((TangleMovie.nil _).snoc (.act D σ T J ν hJ J' ν' hJ')).map so)) := by
  obtain ⟨E, hE⟩ : ∃ E : LocalEquiv L L', E.entry = σ.entry := by
    rcases σ.exists_localEquiv_or_numCrossings_eq_zero with h | ⟨h, h'⟩
    · exact h
    · exact hσ.elim (fun h₁ => (h₁ h).elim) fun h₁ => (h₁ h').elim
  obtain ⟨so₀, so₀'⟩ : Nonempty (LinearOrder L.State × LinearOrder L'.State) :=
    ⟨LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective,
      LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective⟩
  rw [map_act]
  exact D.isIso_quotient_map_bracketMap_tangleActEntry T J ν hJ J' ν' hJ' σ.entry
    σ.isChainMap_entry so₀ so₀' (hE ▸ E.isIso_bracketHom so₀ so₀') (so _) (so _)

end Reidemeister

section Moves

open OrientedTangleDiagram (triangle triangle')

variable {d : ℕ} {ss : Fin d → List Bool} (T : ∀ j, OrientedTangleDiagram (ss j))

/-- **The third Reidemeister move**: a strand that is moved across the crossing of two other strands
and back, anywhere inside a tangle diagram, has the identity modulo homotopy. -/
theorem quotient_map_r3_r3Inv (h : Equiv.Perm (Fin 3)) (a b c : Bool)
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, b, c, !a, !b, !c] ss) s)
    {m : ℕ} (J : D.PieceRegion (withActive (triangle h a b c) T) → Fin m)
    (ν : Fin (Fintype.card (D.SeamLoop (withActive (triangle h a b c) T))) ≃
      D.SeamLoop (withActive (triangle h a b c) T))
    (hJ : D.IsRegionGluing (withActive (triangle h a b c) T) J)
    {m' : ℕ} (J' : D.PieceRegion (withActive (triangle' h a b c) T) → Fin m')
    (ν' : Fin (Fintype.card (D.SeamLoop (withActive (triangle' h a b c) T))) ≃
      D.SeamLoop (withActive (triangle' h a b c) T))
    (hJ' : D.IsRegionGluing (withActive (triangle' h a b c) T) J') :
    (KomH.quotient (Mat_ (Cob3l s.length))).map
        ((twice D T J ν hJ J' ν' hJ' (.r3 h a b c) (.r3Inv h a b c)).map so) = 𝟙 _ ∧
      (KomH.quotient (Mat_ (Cob3l s.length))).map
        ((twice D T J' ν' hJ' J ν hJ (.r3Inv h a b c) (.r3 h a b c)).map so) = 𝟙 _ := by
  obtain ⟨E, hE, hE'⟩ := LocalStep.exists_cubeEquivData_r3 h a b c
  exact ⟨quotient_map_twice so D T J ν hJ J' ν' hJ' _ _ ⟨E, hE, hE'⟩,
    quotient_map_twice so D T J' ν' hJ' J ν hJ _ _ ⟨E.symm, hE', hE⟩⟩

end Moves

end BarNatan.TangleMovieMapSanity
