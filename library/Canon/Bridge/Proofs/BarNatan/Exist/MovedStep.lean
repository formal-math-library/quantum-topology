/-
Reidemeister steps between frames moved along relabellings of their records.
-/
import Canon.Bridge.Proofs.BarNatan.Exist.Presented
import Canon.Bridge.Proofs.BarNatan.Exist.RelabelledFrame

/-!
# Reidemeister steps between moved frames

When two frames are moved along relabellings of their records, a family of links carries a dart
to a dart exactly when it does so with the names changed.  So the step that relates the renamed
darts and free loops is realised by the cobordism of the original step.  With the two relabellings
around it the step is a movie that presents that cobordism.

## Main results

* `BarNatan.OrientedTangleDiagram.IsRelabelling.carriesDart_frame_iff`,
  `BarNatan.OrientedTangleDiagram.IsRelabelling.isReidemeisterStep_frame`.
* `BarNatan.OrientedTangleDiagram.exists_movie_of_three`.
-/

noncomputable section

open scoped Manifold ContDiff
open Diagram (PD)

namespace BarNatan.OrientedTangleDiagram.IsRelabelling

variable {X X' Y Y' : OrientedTangleDiagram []} {eX : Fin X.numCrossings ≃ Fin X'.numCrossings}
  {rX : Fin X.numCrossings → Fin 4} {πX : Fin X.arcs.loops ≃ Fin X'.arcs.loops}
  {eY : Fin Y.numCrossings ≃ Fin Y'.numCrossings} {rY : Fin Y.numCrossings → Fin 4}
  {πY : Fin Y.arcs.loops ≃ Fin Y'.arcs.loops} (hX : X.IsRelabelling X' eX rX πX)
  (hY : Y.IsRelabelling Y' eY rY πY) {F : Knot.Frame X.toCode} {G : Knot.Frame Y.toCode}

/-- Renamed darts are carried to one another exactly when the darts are. -/
theorem carriesDart_frame_iff
    (Φ : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.n)
    (e : Fin F.n ≃ Fin G.n) (d : X.toCode.1.Dart) (d' : Y.toCode.1.Dart) :
    Knot.CarriesDart (hX.frame F) (hY.frame G) Φ e (hX.mapDart d) (hY.mapDart d') ↔
      Knot.CarriesDart F G Φ e d d' := by
  unfold Knot.CarriesDart
  rw [← hX.mapDart_rot, ← hY.mapDart_rot, hX.out_mapDart, hY.out_mapDart, hX.frame_comp,
    hX.frame_comp, hY.frame_comp, hY.frame_comp, hX.frame_par, hX.frame_par, hY.frame_par,
    hY.frame_par]
  exact Iff.rfl

/-- **A Reidemeister step between moved frames**: it is realised by the cobordism of the original
step when it relates the renamed darts and free loops. -/
theorem isReidemeisterStep_frame {E : Knot.LinkCobordism F.link G.link}
    {s : Knot.MovieStep X.toCode Y.toCode} (hs : Knot.IsReidemeisterStep F G E s)
    (t : Knot.MovieStep X'.toCode Y'.toCode)
    (hd : ∀ d d', t.dart (hX.mapDart d) (hY.mapDart d') ↔ s.dart d d')
    (hl : ∀ j j', t.loop (πX j) (πY j') ↔ s.loop j j')
    (hld : ∀ j d', t.loopDart (πX j) (hY.mapDart d') ↔ s.loopDart j d')
    (hdl : ∀ d j', t.dartLoop (hX.mapDart d) (πY j') ↔ s.dartLoop d j') :
    Knot.IsReidemeisterStep (hX.frame F) (hY.frame G) E t := by
  obtain ⟨Φ, e, D, c, r, t₀, htr, hD, h0, h1, hreg, hfix, hmove, hsd, hsl, hsld, hsdl⟩ := hs
  refine ⟨Φ, e, D, c, r, t₀, htr, hD, h0, h1, hreg, hfix, hmove, fun d d' => ?_, fun j j' => ?_,
    fun j d' => ?_, fun d j' => ?_⟩
  · obtain ⟨d, rfl⟩ := hX.mapDart_surjective d
    obtain ⟨d', rfl⟩ := hY.mapDart_surjective d'
    exact (hd d d').trans ((hsd d d').trans (hX.carriesDart_frame_iff hY Φ e d d').symm)
  · obtain ⟨j, rfl⟩ := πX.surjective j
    obtain ⟨j', rfl⟩ := πY.surjective j'
    rw [hX.frame_loop, hY.frame_loop]
    exact (hl j j').trans (hsl j j')
  · obtain ⟨j, rfl⟩ := πX.surjective j
    obtain ⟨d', rfl⟩ := hY.mapDart_surjective d'
    rw [hX.frame_loop, hY.frame_comp]
    exact (hld j d').trans (hsld j d')
  · obtain ⟨d, rfl⟩ := hX.mapDart_surjective d
    obtain ⟨j', rfl⟩ := πY.surjective j'
    rw [hX.frame_comp, hY.frame_loop]
    exact (hdl d j').trans (hsdl d j')

end BarNatan.OrientedTangleDiagram.IsRelabelling

namespace BarNatan.OrientedTangleDiagram

namespace IsRelabelling

variable {X Y : OrientedTangleDiagram []} {e : Fin X.numCrossings ≃ Fin Y.numCrossings}
  {r : Fin X.numCrossings → Fin 4} {π : Fin X.arcs.loops ≃ Fin Y.arcs.loops}

/-- The product cobordism realises a relabelling, from the frame with the darts renamed back. -/
theorem isRealizedBy_symm_frame (h : X.IsRelabelling Y e r π) (F : Knot.Frame Y.toCode) :
    (MovieStep.relabel e r π h).toKnot.IsRealizedBy (h.symm.frame F) F
      (Knot.LinkCobordism.cylinder F.link) := by
  refine h.isRealizedBy_cylinder (fun d => ?_) (fun d => ?_) fun l => ?_
  · conv_rhs => rw [← h.mapDart_symm d]
    exact (h.symm.frame_comp _ _).symm
  · conv_rhs => rw [← h.mapDart_symm d]
    exact (h.symm.frame_par _ _).symm
  · conv_rhs => rw [← π.symm_apply_apply l]
    exact (h.symm.frame_loop F _).symm

end IsRelabelling

variable {T U : OrientedTangleDiagram []} {F : Knot.Frame T.toCode} {G : Knot.Frame U.toCode}
  {E : Knot.LinkCobordism F.link G.link}

/-- Three steps of which the outer two are realised by products present the middle cobordism; no
death is among them unless the middle one is. -/
theorem exists_movie_of_three {A B : OrientedTangleDiagram []}
    {eA : Fin A.numCrossings ≃ Fin (T.ofFrame F).numCrossings} {rA : Fin A.numCrossings → Fin 4}
    {πA : Fin A.arcs.loops ≃ Fin (T.ofFrame F).arcs.loops}
    (hA : A.IsRelabelling (T.ofFrame F) eA rA πA)
    {eB : Fin B.numCrossings ≃ Fin (U.ofFrame G).numCrossings} {rB : Fin B.numCrossings → Fin 4}
    {πB : Fin B.arcs.loops ≃ Fin (U.ofFrame G).arcs.loops}
    (hB : B.IsRelabelling (U.ofFrame G) eB rB πB) (σ : MovieStep A B)
    (hσ : σ.toKnot.IsRealizedBy (hA.symm.frame (T.frameOfFrame F))
      (hB.symm.frame (U.frameOfFrame G)) E) :
    ∃ (m : Movie (T.ofFrame F) (U.ofFrame G))
      (J : List (Σ Z : Σ P : PD, P.Orientation, Knot.Frame Z)),
      Knot.Movie.Represents m.toKnot (T.frameOfFrame F) J (U.frameOfFrame G) E ∧
        m.HasPlaneFrames J ∧ (σ.toKnot.kind ≠ .death → m.IsDeathFree) := by
  set F₀ := hA.symm.frame (T.frameOfFrame F)
  set G₁ := hB.symm.frame (U.frameOfFrame G)
  refine ⟨@Quiver.Path.cons _ movieQuiver _ _ _ (@Quiver.Path.cons _ movieQuiver _ _ _
      (@Quiver.Path.cons _ movieQuiver _ _ _ (Movie.nil _) (MovieStep.relabel _ _ _ hA.symm)) σ)
      (MovieStep.relabel _ _ _ hB),
    [⟨_, F₀⟩, ⟨_, G₁⟩], ?_⟩
  refine ⟨?_, (Movie.hasPlaneFrames_snoc_snoc _ _ _).2
    ⟨[⟨_, F₀⟩], G₁, rfl, hB.symm.isPlaneRecord_frame (U.isPlaneRecord_ofFrame G),
      (Movie.hasPlaneFrames_snoc_snoc _ _ _).2
        ⟨[], F₀, rfl, hA.symm.isPlaneRecord_frame (T.isPlaneRecord_ofFrame F),
          (Movie.hasPlaneFrames_single _).2 rfl⟩⟩,
      fun hk => ⟨⟨⟨trivial, fun h => nomatch h⟩, hk⟩, fun h => nomatch h⟩⟩
  refine (Knot.Movie.represents_snoc_snoc _ _ _ _ _ _ _).2
    ⟨[⟨_, F₀⟩], G₁, (Knot.LinkCobordism.cylinder F.link).stack E,
      Knot.LinkCobordism.cylinder G.link, rfl, ?_,
      Knot.MovieStep.isShownBy_of_isRealizedBy (hB.isRealizedBy_symm_frame (U.frameOfFrame G)),
      (Knot.LinkCobordism.isotopic_cylinder_stack E).comp
        (Knot.LinkCobordism.isotopic_stack_cylinder _)⟩
  exact (Knot.Movie.represents_snoc_snoc _ _ _ _ _ _ _).2
    ⟨[], F₀, Knot.LinkCobordism.cylinder F.link, E, rfl,
      (Knot.Movie.represents_single _ _ _ _ _).2 ⟨rfl, Knot.MovieStep.isShownBy_of_isRealizedBy
        (hA.symm.isRealizedBy_frame (T.frameOfFrame F))⟩,
      Knot.MovieStep.isShownBy_of_isRealizedBy hσ,
      (Knot.LinkCobordism.isotopic_cylinder_stack _).comp
        (Knot.LinkCobordism.isotopic_cylinder_stack _).symm⟩

end BarNatan.OrientedTangleDiagram

end
