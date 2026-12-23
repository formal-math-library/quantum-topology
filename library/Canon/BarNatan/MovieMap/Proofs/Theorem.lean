/-
Functoriality of the Khovanov bracket under link cobordisms, up to sign, proved.
-/
import Canon.BarNatan.MovieMap.Proofs.Presented
import Canon.BarNatan.MovieMap.Statements
import Canon.Bridge.Proofs.BarNatan.Exist.ThirdPresented
import Canon.Bridge.Proofs.BarNatan.TriangleReadings

/-!
# Functoriality of the Khovanov bracket up to sign: proof

`BarNatan.movie_map_eq_of_represents_proved` proves `BarNatan.movie_map_eq_of_represents`.
-/

open CategoryTheory

noncomputable section

namespace BarNatan

/-- The bracket descends to a functor on link cobordisms, up to sign.

Route: Theorem 1, with the degree in Theorem 3, is
`Canon.VirtualTangleDiagram.MoveEquiv.bracketEquivalentBySigns`, and the maps of the moves are those
of `Canon.LinkHomology.ReidemeisterMove.exists_isFormalMoveMap`; Theorem 2 is
`Canon.BarNatan.exists_bracket_fill_iso`; Lemma 8.6 is `Canon.BarNatan.isDegreeGenerator_of_single`,
Lemma 8.7 is `Canon.VirtualTangleDiagram.HasGenerator.moveEquiv`, Lemmas 8.8 and 8.9 are
`Canon.VirtualTangleDiagram.HasGenerator.stripStep` with
`Canon.VirtualTangleDiagram.isCancellableStrip_blockCrossing`.  Departures: neither the movie moves
of Carter and Saito nor Theorem 5, the version for canopolies, is used; a surface is cut into small
columns over discs, on each of which those lemmas leave one map up to sign.  Every cobordism has a
movie by `BarNatan.exists_presenting_records`, and each step of a movie of records is read as a move
between codes by `BarNatan.HasReadings`; a colour that a frame does not fix twists both ends of a
step alike, which cancels. -/
theorem movie_map_eq_of_represents_proved
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool)) :
    let Kh := fun {X Y : OrientedTangleDiagram []} (m : Movie X Y) =>
      (Projectivization.functor (KomH (Mat_ (Cob3l 0)))).map
        ((Quotient.functor (Kom.homotopic (Mat_ (Cob3l 0)))).map (m.map so))
    (∃ (R : ∀ X : OrientedTangleDiagram [], Knot.Frame X.toCode → OrientedTangleDiagram [])
        (Φ : ∀ (X : OrientedTangleDiagram []) (F : Knot.Frame X.toCode),
          Knot.Frame (R X F).toCode),
      (∀ (X : OrientedTangleDiagram []) (F : Knot.Frame X.toCode),
        (⟨(R X F).toCode, Φ X F⟩ : Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z) =
          ⟨X.toCode, F⟩) ∧
      ∀ (X Y : OrientedTangleDiagram []) (F₀ : Knot.Frame X.toCode) (F₁ : Knot.Frame Y.toCode)
        (S : Knot.LinkCobordism (Φ X F₀).link (Φ Y F₁).link),
        ∃ (m : Movie (R X F₀) (R Y F₁))
          (J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)),
          m.toKnot.Represents (Φ X F₀) J (Φ Y F₁) S) ∧
    (∀ (X Y : OrientedTangleDiagram []) (F₀ : Knot.Frame X.toCode) (F₁ : Knot.Frame Y.toCode)
        (S S' : Knot.LinkCobordism F₀.link F₁.link) (m m' : Movie X Y)
        (J J' : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)),
      S.IsotopicB S' → m.toKnot.Represents F₀ J F₁ S → m'.toKnot.Represents F₀ J' F₁ S' →
        Kh m = Kh m') ∧
    (∀ (X : OrientedTangleDiagram []) (F : Knot.Frame X.toCode)
        (S : Knot.LinkCobordism F.link F.link) (m : Movie X X)
        (J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)),
      m.toKnot.Represents F J F S →
        Quot.mk _ S = @CategoryStruct.id Knot.LinkCob _ ⟨F.n, F.link⟩ → Kh m = 𝟙 _) ∧
    ∀ (X Y Z : OrientedTangleDiagram []) (F₀ : Knot.Frame X.toCode) (F₁ : Knot.Frame Y.toCode)
        (F₂ : Knot.Frame Z.toCode) (S : Knot.LinkCobordism F₀.link F₁.link)
        (S' : Knot.LinkCobordism F₁.link F₂.link) (S'' : Knot.LinkCobordism F₀.link F₂.link)
        (m : Movie X Y) (m' : Movie Y Z) (m'' : Movie X Z)
        (J J' J'' : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)),
      m.toKnot.Represents F₀ J F₁ S → m'.toKnot.Represents F₁ J' F₂ S' →
        m''.toKnot.Represents F₀ J'' F₂ S'' →
        Quot.mk _ S'' = @CategoryStruct.comp Knot.LinkCob _ ⟨F₀.n, F₀.link⟩ ⟨F₁.n, F₁.link⟩
          ⟨F₂.n, F₂.link⟩ (Quot.mk _ S) (Quot.mk _ S') →
        Kh m'' = Kh m ≫ Kh m' :=
  ⟨exists_presenting_records fun h => IsPresentedByRecords.of_step h fun _ => trivial,
    functorialClauses_of_readings hasReadings so⟩

end BarNatan

end
