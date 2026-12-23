/-
The functor on link cobordisms of the disoriented complexes of chosen diagrams.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.Families
import Canon.Bridge.Proofs.ClarkMorrisonWalker.Grading
import Canon.Bridge.Proofs.ClarkMorrisonWalker.PresentingMovies
import Canon.Bridge.Proofs.ClarkMorrisonWalker.StepReadings
import Canon.Bridge.Proofs.ClarkMorrisonWalker.TrackEnds
import Canon.Lemmas.BarNatan.PlaneRecord

/-!
# The functor on link cobordisms from chosen diagrams

For chosen diagrams the track into general position carries a cobordism to one between the links
of the frames, and a movie presents that.  The maps of complexes of codes with fixed slots, read
between the records, give the functor; its value on a cobordism is the value of every movie that
presents it, provided every step has a reading.

## Main results

* `ClarkMorrisonWalker.DiagramChoice.exists_isPresentedBy`: every cobordism is presented.
* `ClarkMorrisonWalker.isHomogeneousClass_readClass`: read classes keep their degree.
* `ClarkMorrisonWalker.exists_linkKh`: the functor.
-/

noncomputable section

open CategoryTheory
open BarNatan (OrientedTangleDiagram Movie MovieStep)
open scoped Manifold

namespace ClarkMorrisonWalker

variable {n n' : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n'}

/-- The track of a chosen diagram is a track. -/
theorem DiagramChoice.track_isTrack (D : DiagramChoice L) : D.track.IsTrack :=
  ⟨_, D.isotopy, Knot.Link.Isotopy.isTrackOf_track _ _ _⟩

/-- Every cobordism is presented by a movie between chosen diagrams. -/
theorem DiagramChoice.exists_isPresentedBy (D : DiagramChoice L) (D' : DiagramChoice L')
    (S : Knot.LinkCobordism L L') : ∃ m, IsPresentedBy D D' S m := by
  obtain ⟨S', hS'⟩ := D.track_isTrack.exists_stack_isotopicB (S.stack D'.track)
  obtain ⟨m, J, hm, hp⟩ :=
    BarNatan.exists_movie_represents D.frame D'.frame
      ((OrientedTangleDiagram.isPlaneRecord_iff _ _).1 D.showsFrame)
      ((OrientedTangleDiagram.isPlaneRecord_iff _ _).1 D'.showsFrame) S'
  exact ⟨m, J, S', hp, hm, hS'⟩

/-- The drawn link of a chosen diagram, of period one. -/
abbrev DiagramChoice.drawnDiagram (D : DiagramChoice L) : Canon.DrawnDiagram :=
  ⟨D.frame.link.toPeriodOne, D.diagram.toCode.1.toLinkDiagram D.diagram.toCode.2,
    D.frame.toDrawing⟩

/-- A homogeneous class is read as one of its degree. -/
theorem isHomogeneousClass_readClass {X Y : OrientedTangleDiagram []} {d : ℤ}
    {ψ : Canon.ClarkMorrisonWalker.disorientedComplex (X.toCode.1.toLinkDiagram X.toCode.2)
        (Canon.ClarkMorrisonWalker.isSquareZero GaussianInt
          Canon.ClarkMorrisonWalker.gaussianUnitI _) ⟶
      Canon.ClarkMorrisonWalker.disorientedComplex (Y.toCode.1.toLinkDiagram Y.toCode.2)
        (Canon.ClarkMorrisonWalker.isSquareZero _ _ _)}
    (hψ : Canon.ClarkMorrisonWalker.IsHomogeneous ψ d) :
    IsHomogeneousClass
      (Diagram.PD.readClass (ω := gaussianI)
        (o := X.toCode.2) (o' := Y.toCode.2) ((HomotopyCategory.quotient _ _).map ψ))
      (recordShifts GaussianInt gaussianI X) (recordShifts GaussianInt gaussianI Y) d :=
  ⟨_, (Diagram.PD.readClass_quotient_map ψ).symm, Diagram.PD.isHomogeneous_readChainMap hψ⟩

/-- An isomorphism is read as one. -/
theorem isIso_readClass {X Y : OrientedTangleDiagram []} (Φ : codeClass X ⟶ codeClass Y)
    [IsIso Φ] : IsIso (Diagram.PD.readClass (ω := gaussianI)
      (o := X.toCode.2) (o' := Y.toCode.2) Φ) :=
  let ⟨Ψ, h, h'⟩ := IsIso.out (f := Φ)
  ⟨⟨Diagram.PD.readClass (ω := gaussianI) (o := Y.toCode.2) (o' := X.toCode.2) Ψ,
    (Diagram.PD.readClass_comp Φ Ψ).symm.trans
      ((congrArg _ h).trans Diagram.PD.readClass_id),
    (Diagram.PD.readClass_comp Ψ Φ).symm.trans
      ((congrArg _ h').trans Diagram.PD.readClass_id)⟩⟩

/-- **The functor on link cobordisms of chosen diagrams.** -/
theorem exists_linkKh
    (hread : ∀ {X Y : OrientedTangleDiagram []} (σ : MovieStep X Y), HasStepReading σ)
    (D : ∀ L : Knot.LinkCob, DiagramChoice L.2) :
    let C := fun X => recordComplex GaussianInt gaussianI X
    let s := recordShifts GaussianInt gaussianI
    let K := fun X => (HomotopyCategory.quotient _ _).obj (C X)
    let P := khHomologyFunctor GaussianInt gaussianI
    let X := fun L => (D L).diagram
    ∃ Kh : ∀ L M : Knot.LinkCob, (L ⟶ M) → (K (X L) ⟶ K (X M)),
      (∀ L, Kh L L (𝟙 L) = 𝟙 _) ∧
      (∀ L M N f g, Kh L N (f ≫ g) = Kh L M f ≫ Kh M N g) ∧
      ∀ L M (S : Knot.LinkCobordism L.2 M.2),
        let F := Kh L M (Quot.mk _ S : L ⟶ M)
        let χ := AlgebraicTopology.eulerCharacteristic S.surface
        (∃ m, IsPresentedBy (D L) (D M) S m) ∧
        (∀ m, IsPresentedBy (D L) (D M) S m → IsMovieValue m F) ∧
        IsHomogeneousClass F (s (X L)) (s (X M)) χ ∧
        (∀ r j, (homologyPart (C (X L)) (s (X L)) r j).map ((P r).map F).hom ≤
          homologyPart (C (X M)) (s (X M)) r (j + χ)) ∧
        (S.IsTrack → IsIso F ∧ IsHomogeneousClass F (s (X L)) (s (X M)) 0) := by
  intro C s K P X
  obtain ⟨Kh, hid, hcomp, hval, hdeg⟩ := Knot.LinkCob.exists_disorientedKh
    (fun L => (D L).drawnDiagram) (fun L => (D L).track.toCollared)
    (fun L => (D L).track_isTrack.isTrack_toSlab)
  refine ⟨fun L M f => Diagram.PD.readClass (ω := gaussianI) (Kh L M f), fun L => ?_,
    fun L M N f g => ?_, fun L M S => ?_⟩
  · exact (congrArg _ (hid L)).trans Diagram.PD.readClass_id
  · exact (congrArg _ (hcomp L M N f g)).trans (Diagram.PD.readClass_comp _ _)
  intro F χ
  obtain ⟨⟨ψ, hψ, hψe⟩, htrack⟩ := hdeg L M S
  have hhom : IsHomogeneousClass F (s (X L)) (s (X M)) χ := by
    show IsHomogeneousClass (Diagram.PD.readClass (ω := gaussianI) (Kh L M (Knot.LinkCob.homMk S)))
      _ _ _
    rw [hψe]
    exact isHomogeneousClass_readClass hψ
  refine ⟨(D L).exists_isPresentedBy (D M) S, ?_, hhom, hhom.map_homologyPart_le, fun hS => ?_⟩
  · rintro m ⟨J, S', -, hm, hiso⟩
    let V := stepValues_of_hasStepReading hread
    obtain ⟨hex, hclass⟩ := V.movie m (D L).frame J (D M).frame S' hm
    refine ⟨hex, fun φ hφ => ?_⟩
    obtain ⟨Φ, hΦ, e⟩ := hclass φ hφ
    refine e.trans (congrArg (Diagram.PD.readClass (ω := gaussianI))
      (hval L M (Knot.LinkCob.homMk S) S'.toCollared Φ ?_ hΦ).symm)
    exact (Knot.LinkCobordism.toHom_toCollared_stack (D L).track S').symm.trans
      ((Knot.LinkCobordism.toHom_toCollared_eq hiso).trans
        (Knot.LinkCobordism.toHom_toCollared_stack S (D M).track))
  · obtain ⟨hi, ψ₀, hψ₀, hψ₀e⟩ := htrack hS.isTrack_toSlab
    refine ⟨@isIso_readClass _ _ _ hi, ?_⟩
    show IsHomogeneousClass (Diagram.PD.readClass (ω := gaussianI) (Kh L M (Knot.LinkCob.homMk S)))
      _ _ _
    rw [hψ₀e]
    exact isHomogeneousClass_readClass hψ₀

end ClarkMorrisonWalker

end
