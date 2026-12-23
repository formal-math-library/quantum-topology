/-
The chain maps of movies of tangle diagrams over embedded cobordisms.
-/
import Canon.BarNatan.TangleMovieMap
import Canon.Lemmas.BarNatan.DiskCob3l.BracketForget
import Canon.Lemmas.BarNatan.DiskCob3l.StepSurface
import Canon.Lemmas.BarNatan.Proofs.EmbeddedEquivalence

/-!
# The chain maps of movies over embedded cobordisms

The Khovanov bracket of a drawn tangle diagram is a complex over the cobordisms embedded in the
cylinder, modulo the local relations.  A movie of tangle diagrams has a chain map between such
complexes.  It consists of the surfaces that one sees in the steps of the movie.

## Main definitions

* `BarNatan.diskComplex so P`: the Khovanov bracket of a drawn tangle diagram.
* `BarNatan.IsDiskMovieMap so K`: the chain maps `K` of movies consist of the surfaces that one sees
  in the steps of the movies.

## Main results

* `BarNatan.exists_diskTangleMovieMap`: movies of tangle diagrams have such chain maps, and they
  become those of the library when the embedding is forgotten.
* `BarNatan.LocalStep.underlying_disc`: the surface of a birth, a death or a saddle is any embedded
  disc.
-/

open CategoryTheory Set

noncomputable section

namespace BarNatan

open DiskCob3l (underlying proj)
open OrientedPlanarArcCode (IsDrawnIn activeDrawing diskActEntry)

variable {s : List Bool}
  (so : ∀ Z : OrientedTangleDiagram s, LinearOrder (Fin Z.numCrossings → Bool))

/-- The Khovanov bracket of a drawn tangle diagram, a complex over the cobordisms embedded in the
cylinder, modulo the local relations. -/
abbrev diskComplex {X : OrientedTangleDiagram s} (P : X.NumberedDrawing) : DiskKob s.length :=
  (toDiskKob s.length).obj (diskBracket X P.toDrawing Fin.instLinearOrder (so X))

/-- **The chain maps of movies, over embedded cobordisms.**  The chain map `K P P' m` of a movie `m`
from a tangle diagram, drawn as `P`, to a tangle diagram, drawn as `P'`, consists of the surfaces
that one sees in the steps of the movie.

* `comp`: movies played one after the other have the composite of their chain maps.
* `nil`: a movie without steps has the surfaces that an isotopy `g` sweeps out if it carries a
  drawing of the diagram to another one.
* `act`: let an elementary string interaction `σ` take place in a small disc, and let the diagrams
  before and after it be drawn so that they agree outside this disc.  Let `Ψ` be combinations of
  surfaces in the cylinder over the small disc whose underlying abstract cobordisms are the entries
  of `σ`; for a birth, a death or a saddle, this is any embedded disc
  (`BarNatan.LocalStep.underlying_disc`).  The chain map has these surfaces in the cylinder over the
  small disc, together with the curtain over the rest of the diagram.
* `relabel`: if only the numbers in the record of the diagram change, the chain map has the curtains
  over the smoothings, with the signs of the new order of the crossings. -/
structure IsDiskMovieMap (K : ∀ {X Y : OrientedTangleDiagram s} (P : X.NumberedDrawing)
    (P' : Y.NumberedDrawing), TangleMovie X Y → (diskComplex so P ⟶ diskComplex so P')) : Prop where
  comp {X Y Z : OrientedTangleDiagram s} (P : X.NumberedDrawing) (P' : Y.NumberedDrawing)
    (P'' : Z.NumberedDrawing) (m : TangleMovie X Y) (m' : TangleMovie Y Z) :
      K P P'' (@Quiver.Path.comp _ (tangleMovieQuiver s) _ _ _ m m') = K P P' m ≫ K P' P'' m'
  nil {X : OrientedTangleDiagram s} {P P' : X.NumberedDrawing} {g : ℂ ≃ₜ ℂ}
    (h : P.Carries P'.toArcPicture g) (hl : ∀ l, g '' P.loop l = P'.loop l) (j : ℤ) :
      (K P P' (.nil X)).hom.f j = cubeObjMap (fun a => (proj (circlePoints s.length)).map
        (DiskCob3.traceIso (TangleDiagram.carries_smoothingIn h a)).hom) (so X) X.numNegative j
  act {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
    {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) s}
    {L L' : OrientedTangleDiagram s₀} (σ : LocalStep L L') {T : ∀ j, OrientedTangleDiagram (ss j)}
    {m : ℕ} {J : D.PieceRegion (withActive L T) → Fin m}
    {ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T)}
    {hJ : D.IsRegionGluing (withActive L T) J}
    {m' : ℕ} {J' : D.PieceRegion (withActive L' T) → Fin m'}
    {ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T)}
    {hJ' : D.IsRegionGluing (withActive L' T) J'}
    {p : L.NumberedDrawing} {p' : L'.NumberedDrawing} {q : ∀ j, (T j).NumberedDrawing}
    {Q : D.toPlanarArcCode.Drawing} {W : (D.composite (withActive L T) J ν hJ).NumberedDrawing}
    {W' : (D.composite (withActive L' T) J' ν' hJ').NumberedDrawing}
    (h : IsDrawnIn Q (activeDrawing p q) W) (h' : IsDrawnIn Q (activeDrawing p' q) W')
    {Ψ : ∀ b b', (proj (circlePoints s₀.length)).obj (L.smoothingIn p b) ⟶
      (proj (circlePoints s₀.length)).obj (L'.smoothingIn p' b')}
    (hΨ : ∀ b b', underlying (L.isReading_smoothingIn p b) (L'.isReading_smoothingIn p' b')
      (Ψ b b') = σ.entry b b') (j : ℤ) :
      (K W W' (.snoc (.nil _) (.act D σ T J ν hJ J' ν' hJ'))).hom.f j =
        cubeMatrix (diskActEntry h h' Ψ) (so _) (D.composite (withActive L T) J ν hJ).numNegative j
          (so _) (D.composite (withActive L' T) J' ν' hJ').numNegative j
  relabel {X Y : OrientedTangleDiagram s} {e : Fin X.numCrossings ≃ Fin Y.numCrossings}
    {r : Fin X.numCrossings → Fin 4} {π : Fin X.arcs.loops ≃ Fin Y.arcs.loops}
    (h : X.IsRelabelling Y e r π) {P : X.NumberedDrawing} {P' : Y.NumberedDrawing}
    (hP : IsRelabelledIn e r π P P') (j : ℤ) :
      (K P P' (.snoc (.nil X) (.relabel e r π h))).hom.f j =
        cubeMatrix (diskRelabelEntry hP h) (so X) X.numNegative j (so Y) Y.numNegative j

variable {so}

namespace TangleMovie

/-- The last step of a movie contributes the last factor of the chain map. -/
theorem map_snoc {X Y Z : OrientedTangleDiagram s} (m : TangleMovie X Y) (σ : TangleStep Y Z) :
    TangleMovie.map so (m.snoc σ) =
      m.map so ≫ bracketMap Y Z (so Y) (so Z) σ.entry σ.isChainMap_entry := by
  refine Eq.trans ?_ (bracketMap_comp m.isChainMap_entry σ.isChainMap_entry _ _ _).symm
  unfold TangleMovie.map
  congr 1
  exact m.entry_snoc σ

/-- Movies played one after the other have the composite of their chain maps. -/
theorem map_comp {X Y : OrientedTangleDiagram s} (m : TangleMovie X Y) :
    ∀ {Z : OrientedTangleDiagram s} (m' : TangleMovie Y Z),
      TangleMovie.map so (@Quiver.Path.comp _ (tangleMovieQuiver s) _ _ _ m m') =
        m.map so ≫ m'.map so
  | _, @Quiver.Path.nil _ (tangleMovieQuiver _) _ =>
    (Category.comp_id _).symm.trans (congrArg (m.map so ≫ ·) (bracketMap_cubeDelta (so Y) _).symm)
  | _, @Quiver.Path.cons _ (tangleMovieQuiver _) _ _ _ m' σ =>
    (map_snoc _ σ).trans ((congrArg (· ≫ _) (map_comp m m')).trans
      ((Category.assoc _ _ _).trans (congrArg (m.map so ≫ ·) (map_snoc m' σ).symm)))

/-- A movie with one step has the entries of the step. -/
theorem map_snoc_nil {X Y : OrientedTangleDiagram s} (σ : TangleStep X Y) :
    TangleMovie.map so (.snoc (.nil X) σ) =
      bracketMap X Y (so X) (so Y) σ.entry σ.isChainMap_entry :=
  (map_snoc _ σ).trans ((congrArg (· ≫ _) (bracketMap_cubeDelta (so X) _)).trans
    (Category.id_comp _))

end TangleMovie

/-- Chain maps that become those of the movies, when the embedding is forgotten, consist of the
surfaces that one sees in the steps. -/
theorem isDiskMovieMap_of_forget {K : ∀ {X Y : OrientedTangleDiagram s} (P : X.NumberedDrawing)
    (P' : Y.NumberedDrawing), TangleMovie X Y → (diskComplex so P ⟶ diskComplex so P')}
    (hK : ∀ {X Y : OrientedTangleDiagram s} (P : X.NumberedDrawing) (P' : Y.NumberedDrawing)
      (m : TangleMovie X Y), (mapKom (DiskCob3l.forget s.length).mapMat_).map (K P P' m) ≫
        (forgetBracketIso Y P' Fin.instLinearOrder (so Y)).hom =
          (forgetBracketIso X P Fin.instLinearOrder (so X)).hom ≫ m.map so) :
    IsDiskMovieMap so K where
  comp {X Y Z} P P' P'' m m' := by
    refine (mapKom (DiskCob3l.forget s.length).mapMat_).map_injective
      ((cancel_mono (forgetBracketIso Z P'' Fin.instLinearOrder (so Z)).hom).1 ?_)
    rw [hK, TangleMovie.map_comp, Functor.map_comp, Category.assoc, hK, reassoc_of% hK]
  nil {X P P' g} h hl j := by
    have hT := TangleDiagram.carries_smoothingIn h
    refine (hom_f_eq_cubeMatrix (hK P P' (.nil X)) (E := fun a a' =>
        (proj (circlePoints s.length)).map (DiskCob3.traceIso (hT a)).hom ≫
          cubeDelta (fun u => (proj (circlePoints s.length)).obj (X.smoothingIn P' u)) a a')
        (fun a a' => ?_) j).trans ?_
    · have hl' := TangleDiagram.image_curveIn h a hl
      exact (DiskCob3l.underlying_comp _ (X.isReading_smoothingIn P' a) _ _ _).trans
        ((congrArg₂ (· ≫ ·) (DiskCob3l.underlying_traceIso_hom _ _ _ hl')
          (X.toTangleDiagram.underlying_cubeDelta P' a a')).trans (Category.id_comp _))
    · refine (cubeObjMap_comp_cubeMatrix _ _ _ _ _ _ _ _).symm.trans ?_
      rw [cubeMatrix_cubeDelta]
      exact Category.comp_id _
  act {d s₀ ss D L L'} σ {T m J ν hJ m' J' ν' hJ' p p' q Q W W'} h h' Ψ hΨ j := by
    refine hom_f_eq_cubeMatrix ((hK W W' _).trans (congrArg (_ ≫ ·) (TangleMovie.map_snoc_nil _)))
      (fun a a' => ?_) j
    refine (OrientedPlanarArcCode.underlying_diskActEntry h h' Ψ a a').trans ?_
    exact congrArg (fun f => D.tangleActEntry f T J ν hJ J' ν' hJ' a a')
      (funext fun b => funext fun b' => hΨ b b')
  relabel {X Y e r π} h {P P'} hP j := by
    refine hom_f_eq_cubeMatrix ((hK P P' _).trans (congrArg (_ ≫ ·) (TangleMovie.map_snoc_nil _)))
      (fun a a' => ?_) j
    exact underlying_diskRelabelEntry hP h a a'

/-- **The surface of a birth, a death or a saddle** is any embedded disc between the two pictures of
this interaction. -/
theorem LocalStep.underlying_disc {L L' : OrientedTangleDiagram s} {σ : LocalStep L L'}
    (hσ : σ.kind ≠ .reidemeister) {p : L.NumberedDrawing} {p' : L'.NumberedDrawing} {b b'}
    {C : Set (ℂ × ℝ)} (hC : DiskCob3.IsCobordism (L.smoothingIn p b) (L'.smoothingIn p' b') C)
    [ContractibleSpace C] :
    underlying (L.isReading_smoothingIn p b) (L'.isReading_smoothingIn p' b')
      (DiskCob3l.homMk C hC) = σ.entry b b' := by
  refine (DiskCob3l.underlying_homMk _ _ hC).trans ?_
  cases σ with
  | birth c => exact congrArg Cob3l.homMk (DiskCob3.underlying_eq_ofLabel _ _ hC
      (Sum.inr (Sum.inr (Sum.inl (0 : Fin 1)))))
  | death c => exact congrArg Cob3l.homMk (DiskCob3.underlying_eq_ofLabel _ _ hC
      (Sum.inr (Sum.inl (Sum.inl (0 : Fin 1)))))
  | saddle a => exact congrArg Cob3l.homMk (DiskCob3.underlying_eq_ofLabel _ _ hC
      (Sum.inl (0 : Fin 4)))
  | _ => exact absurd rfl hσ

variable (so)

/-- **The chain maps of movies of tangle diagrams, with embedded cobordisms.**  Every movie `m` from
a tangle diagram `X`, drawn as `P`, to a tangle diagram `Y`, drawn as `P'`, has a chain map
`K P P' m` between the brackets of the drawings, complexes over the cobordisms embedded in the
cylinder, modulo the local relations.  It consists of the surfaces that one sees in the steps of the
movie, and it becomes the chain map `m.map so` when the embedding is forgotten. -/
theorem exists_diskTangleMovieMap : ∃ K : ∀ {X Y : OrientedTangleDiagram s}
      (P : X.NumberedDrawing) (P' : Y.NumberedDrawing), TangleMovie X Y →
        (diskComplex so P ⟶ diskComplex so P'), IsDiskMovieMap so K ∧
    ∀ {X Y : OrientedTangleDiagram s} (P : X.NumberedDrawing) (P' : Y.NumberedDrawing)
      (m : TangleMovie X Y), (mapKom (DiskCob3l.forget s.length).mapMat_).map (K P P' m) ≫
        (forgetBracketIso Y P' Fin.instLinearOrder (so Y)).hom =
          (forgetBracketIso X P Fin.instLinearOrder (so X)).hom ≫ m.map so := by
  let F := mapKom (DiskCob3l.forget s.length).mapMat_
  let θ {X : OrientedTangleDiagram s} (P : X.NumberedDrawing) :
      F.obj (diskComplex so P) ≅
        (toKob s.length).obj (khovanovBracket X Fin.instLinearOrder (so X)) :=
    forgetBracketIso X P Fin.instLinearOrder (so X)
  let K {X Y : OrientedTangleDiagram s} (P : X.NumberedDrawing) (P' : Y.NumberedDrawing)
      (m : TangleMovie X Y) : diskComplex so P ⟶ diskComplex so P' :=
    F.preimage ((θ P).hom ≫ m.map so ≫ (θ P').inv)
  have hK {X Y : OrientedTangleDiagram s} (P : X.NumberedDrawing) (P' : Y.NumberedDrawing)
      (m : TangleMovie X Y) : F.map (K P P' m) ≫ (θ P').hom = (θ P).hom ≫ m.map so := by
    rw [F.map_preimage, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact ⟨K, isDiskMovieMap_of_forget hK, hK⟩

end BarNatan
