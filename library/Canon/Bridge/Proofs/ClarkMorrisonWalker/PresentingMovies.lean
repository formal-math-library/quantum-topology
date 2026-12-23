/-
Presenting movies between records that show the regions of their frames.
-/
import Canon.Bridge.Proofs.BarNatan.Exist.RelabelledFrame
import Canon.Bridge.Proofs.BarNatan.Exist.ThirdPresented
import Canon.Bridge.Proofs.Knot.Movie.Exist.Existence
import Canon.Bridge.Proofs.Knot.Movie.PlanarRefl
import Canon.Lemmas.BarNatan.FrameRecord

/-!
# Presenting movies between records

Every cobordism between frames is presented by a movie between records that show the regions of
those frames, with frames in between that show theirs, up to the numbering of the regions: relabel
into the records of the frames, take a movie between these, and relabel back.

## Main results

* `BarNatan.isPresentedByRecords`: every cobordism is presented by movies of records.
* `BarNatan.IsPresentedByRecords.exists_movie_represents`: between any records with the regions of
  the frames, without deaths if the cobordism is presented without deaths.
* `BarNatan.exists_movie_represents`: between any records with the regions of the frames.
-/

noncomputable section

open Function

namespace BarNatan

open OrientedTangleDiagram

/-- Every cobordism is presented by movies of records. -/
theorem isPresentedByRecords {X Y : Σ P : Diagram.PD, P.Orientation} (F : Knot.Frame X)
    (G : Knot.Frame Y) (S : Knot.LinkCobordism F.link G.link) : IsPresentedByRecords F G S :=
  have hP : Knot.IsMovieClosed fun F G S => IsPresentedByRecords F G S :=
    { isotopic := fun hS h => h.of_isotopicB hS
      step := fun h hdeath htot => IsPresentedByRecords.of_step h hdeath htot
      stack := fun h h' => h.stack h' }
  hP.all F G S

/-- A cobordism that is presented by movies of records is presented by a movie between any records
that show the regions of the frames of its ends, without deaths if it is presented without. -/
theorem IsPresentedByRecords.exists_movie_represents {X Y : OrientedTangleDiagram []}
    {F : Knot.Frame X.toCode} {G : Knot.Frame Y.toCode}
    {S : Knot.LinkCobordism F.link G.link} {deaths : Prop}
    (h : IsPresentedByRecords F G S deaths)
    (hX : X.IsRelabelling (X.ofFrame F) (Equiv.refl _) (fun _ => 0) (Equiv.refl _))
    (hY : Y.IsRelabelling (Y.ofFrame G) (Equiv.refl _) (fun _ => 0) (Equiv.refl _)) :
    ∃ (m : Movie X Y) (J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)),
      m.toKnot.Represents F J G S ∧ m.HasPlaneFrames J ∧ (deaths ∨ m.IsDeathFree) := by
  obtain ⟨m, J, hm, hp, hd⟩ :
      ∃ (m : Movie (X.ofFrame F) (Y.ofFrame G))
        (J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)),
        m.toKnot.Represents (X.frameOfFrame F) J (Y.frameOfFrame G) S ∧ m.HasPlaneFrames J ∧
          (deaths ∨ m.IsDeathFree) := h X Y rfl rfl
  let s : MovieStep X (X.ofFrame F) := .relabel _ _ _ hX
  let t : MovieStep (Y.ofFrame G) Y := .relabel _ _ _ hY.symm
  have hs : s.toKnot.IsShownBy F (X.frameOfFrame F) (Knot.LinkCobordism.cylinder F.link) :=
    Knot.MovieStep.isShownBy_of_isRealizedBy <| hX.isRealizedBy_cylinder
      (fun d => congrArg F.comp (Prod.ext rfl (add_zero d.2)))
      (fun d => congrArg F.par (Prod.ext rfl (add_zero d.2))) fun _ => rfl
  have ht : t.toKnot.IsShownBy (Y.frameOfFrame G) G (Knot.LinkCobordism.cylinder G.link) :=
    Knot.MovieStep.isShownBy_of_isRealizedBy <| hY.symm.isRealizedBy_cylinder
      (fun d => congrArg G.comp (Prod.ext rfl (add_zero d.2)))
      (fun d => congrArg G.par (Prod.ext rfl (add_zero d.2)))
      fun _ => rfl
  have hs' : ((Movie.nil X).snoc s).toKnot.Represents F [] (X.frameOfFrame F)
      (Knot.LinkCobordism.cylinder F.link) :=
    (Knot.Movie.represents_single _ F [] _ _).2 ⟨rfl, hs⟩
  have ht' : ((Movie.nil (Y.ofFrame G)).snoc t).toKnot.Represents (Y.frameOfFrame G) [] G
      (Knot.LinkCobordism.cylinder G.link) :=
    (Knot.Movie.represents_single _ _ [] G _).2 ⟨rfl, ht⟩
  obtain ⟨J₁, hJ₁, hp₁⟩ := Movie.exists_comp_hasPlaneFrames hs'
    ((Movie.hasPlaneFrames_single s).2 rfl) (X.isPlaneRecord_ofFrame F) m hm hp
  obtain ⟨J₂, hJ₂, hp₂⟩ := Movie.exists_comp_hasPlaneFrames hJ₁ hp₁ (Y.isPlaneRecord_ofFrame G)
    ((Movie.nil _).snoc t) ht' ((Movie.hasPlaneFrames_single t).2 rfl)
  have hall := hJ₂.of_isotopicB
    ((Knot.LinkCobordism.isotopic_cylinder_stack S).comp
      (Knot.LinkCobordism.isotopic_stack_cylinder _)).symm
  refine ⟨@Quiver.Path.comp _ movieQuiver _ _ _ (@Quiver.Path.comp _ movieQuiver _ _ _
    ((Movie.nil X).snoc s) m) ((Movie.nil (Y.ofFrame G)).snoc t),
    J₂, hall, hp₂, hd.imp_right fun hd => (Movie.IsDeathFree.comp (m := (Movie.nil X).snoc s)
      ⟨trivial, fun h => nomatch h⟩ hd).comp
        (m' := (Movie.nil (Y.ofFrame G)).snoc t) ⟨trivial, fun h => nomatch h⟩⟩

/-- Every cobordism is presented by a movie between any records that show the regions of the
frames of its ends. -/
theorem exists_movie_represents {X Y : OrientedTangleDiagram []}
    (F : Knot.Frame X.toCode) (G : Knot.Frame Y.toCode)
    (hX : X.IsRelabelling (X.ofFrame F) (Equiv.refl _) (fun _ => 0) (Equiv.refl _))
    (hY : Y.IsRelabelling (Y.ofFrame G) (Equiv.refl _) (fun _ => 0) (Equiv.refl _))
    (S : Knot.LinkCobordism F.link G.link) :
    ∃ (m : Movie X Y) (J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)),
      m.toKnot.Represents F J G S ∧ m.HasPlaneFrames J :=
  let ⟨m, J, hm, hp, _⟩ := (isPresentedByRecords F G S).exists_movie_represents hX hY
  ⟨m, J, hm, hp⟩

end BarNatan

end
