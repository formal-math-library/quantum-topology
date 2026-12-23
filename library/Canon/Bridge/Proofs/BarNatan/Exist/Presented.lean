/-
Cobordisms presented by movies of records of frames: composition and isotopy.
-/
import Canon.BarNatan.MovieCode
import Canon.Bridge.Proofs.Knot.Movie.Exist.Holds
import Canon.Bridge.Proofs.Knot.Movie.RepresentsComp
import Canon.Lemmas.BarNatan.CodeRecord
import Canon.Lemmas.BarNatan.FrameRecord
import Canon.Lemmas.BarNatan.PlaneFrames
import Canon.Lemmas.BarNatan.PlaneRecord
import Canon.Lemmas.Knot.Cobordism.Isotopy

/-!
# Cobordisms presented by movies of records of frames

A cobordism between frames is presented by records when, for any records of the codes of its two
ends, a movie of records between those with the regions of the two frames presents it.  This
property passes along isotopies and to stacks, so it holds of every cobordism once it holds of
the elementary ones.  The frames between the ends of these movies show the plane diagrams of their
records.  A variant keeps the deaths out of the movies.

## Main definitions and results

* `BarNatan.IsPresentedByRecords`, with `BarNatan.IsPresentedByRecords.of_isotopicB` and
  `BarNatan.IsPresentedByRecords.stack`.
* `BarNatan.Movie.IsDeathFree`: no step of the movie is a death.
* `BarNatan.Movie.exists_comp_hasPlaneFrames`: movies with plane frames compose.
-/

noncomputable section

open scoped Manifold ContDiff

namespace BarNatan

/-- The code with all free curves directed `false`. -/
def normCode (X : Σ P : Diagram.PD, P.Orientation) : Σ P : Diagram.PD, P.Orientation :=
  ⟨X.1, X.2.out, X.2.out_edge, X.2.out_opp, fun _ => false⟩

/-- A frame, showing the code with all free curves directed `false`. -/
def normFrame {X : Σ P : Diagram.PD, P.Orientation} (F : Knot.Frame X) :
    Knot.Frame (normCode X) where
  n := F.n
  link := F.link
  diagram := F.diagram
  isProjectionOf := F.isProjectionOf
  comp := F.comp
  par := F.par
  isMarking := F.isMarking
  loop := F.loop

/-- The record with the regions of a frame, for a record of the code of the frame. -/
def recordOf {X : Σ P : Diagram.PD, P.Orientation} (F : Knot.Frame X)
    (T : OrientedTangleDiagram []) (hT : T.toCode = normCode X) : OrientedTangleDiagram [] :=
  T.ofFrame (hT ▸ normFrame F)

/-- No step of the movie is the death of a circle. -/
def Movie.IsDeathFree {X : OrientedTangleDiagram []} :
    ∀ {Y : OrientedTangleDiagram []}, Movie X Y → Prop
  | _, @Quiver.Path.nil _ movieQuiver _ => True
  | _, @Quiver.Path.cons _ movieQuiver _ _ _ m σ => Movie.IsDeathFree m ∧ σ.toKnot.kind ≠ .death

/-- Composites of movies without deaths have no death. -/
theorem Movie.IsDeathFree.comp {X Y : OrientedTangleDiagram []} {m : Movie X Y}
    (hm : m.IsDeathFree) : ∀ {Z : OrientedTangleDiagram []} {m' : Movie Y Z}, m'.IsDeathFree →
      Movie.IsDeathFree (@Quiver.Path.comp _ movieQuiver _ _ _ m m')
  | _, @Quiver.Path.nil _ movieQuiver _, _ => hm
  | _, @Quiver.Path.cons _ movieQuiver _ _ _ _ _, h => ⟨Movie.IsDeathFree.comp hm h.1, h.2⟩

/-- A cobordism between frames is presented by movies of records with the regions of the
frames, and by ones without deaths unless `deaths` holds. -/
def IsPresentedByRecords {X Y : Σ P : Diagram.PD, P.Orientation} (F : Knot.Frame X)
    (G : Knot.Frame Y) (S : Knot.LinkCobordism F.link G.link) (deaths : Prop := True) : Prop :=
  ∀ (T U : OrientedTangleDiagram []) (hT : T.toCode = normCode X) (hU : U.toCode = normCode Y),
    ∃ (m : Movie (recordOf F T hT) (recordOf G U hU))
      (J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)),
      Knot.Movie.Represents (@Quiver.Path.cast _ Knot.movieQuiver _ _ _ _ hT hU m.toKnot)
        (normFrame F) J (normFrame G) S ∧ m.HasPlaneFrames J ∧ (deaths ∨ m.IsDeathFree)

/-- The movie of codes of a composite movie. -/
theorem Movie.toKnot_comp {X Y : OrientedTangleDiagram []} (m : Movie X Y) :
    ∀ {Z : OrientedTangleDiagram []} (m' : Movie Y Z),
      Movie.toKnot (@Quiver.Path.comp _ movieQuiver _ _ _ m m') =
        @Quiver.Path.comp _ Knot.movieQuiver _ _ _ m.toKnot m'.toKnot
  | _, @Quiver.Path.nil _ movieQuiver _ => rfl
  | _, @Quiver.Path.cons _ movieQuiver _ _ _ m' s => by
    show (Movie.toKnot (@Quiver.Path.comp _ movieQuiver _ _ _ m m')).snoc s.toKnot = _
    rw [Movie.toKnot_comp m m']
    rfl

/-- Movies that present cobordisms, with frames between their ends that show the plane diagrams of
their records, compose to such a movie if the record where they meet shows that of its frame. -/
theorem Movie.exists_comp_hasPlaneFrames {X Y Z : OrientedTangleDiagram []} {m : Movie X Y}
    {F : Knot.Frame X.toCode} {G : Knot.Frame Y.toCode}
    {J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)}
    {S : Knot.LinkCobordism F.link G.link} (h : m.toKnot.Represents F J G S)
    (hJ : m.HasPlaneFrames J) (hG : Y.IsPlaneRecord G) (m' : Movie Y Z) :
    ∀ {J' : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)} {H : Knot.Frame Z.toCode}
      {S' : Knot.LinkCobordism G.link H.link}, m'.toKnot.Represents G J' H S' →
      m'.HasPlaneFrames J' →
      ∃ J'', (Movie.toKnot (@Quiver.Path.comp _ movieQuiver _ _ _ m m')).Represents F J'' H
          (S.stack S') ∧
        Movie.HasPlaneFrames (@Quiver.Path.comp _ movieQuiver _ _ _ m m') J'' := by
  induction m' with
  | nil =>
    intro J' H S' h' _
    obtain ⟨-, rfl, hiso⟩ := (Knot.Movie.represents_nil _ _ _ _).1 h'
    exact ⟨J, h.of_isotopicB ((Knot.LinkCobordism.IsotopicB.stack_right S hiso).comp
      (Knot.LinkCobordism.isotopic_stack_cylinder S).symm).symm, hJ⟩
  | @cons W V m' s ih =>
    intro J' H S' h' hJ'
    -- the cobordism is cut at the last frame but one
    obtain ⟨K, J'', S₁, E, h₁, hp₁, hK, h₂, hiso⟩ :
        ∃ (K : Knot.Frame W.toCode) (J'' : _) (S₁ : Knot.LinkCobordism G.link K.link)
          (E : Knot.LinkCobordism K.link H.link), (Movie.toKnot m').Represents G J'' K S₁ ∧
          Movie.HasPlaneFrames m' J'' ∧ W.IsPlaneRecord K ∧ s.toKnot.IsShownBy K H E ∧
          S'.IsotopicB (S₁.stack E) := by
      rcases m' with _ | ⟨m'', s''⟩
      · obtain ⟨rfl, hs⟩ := (Knot.Movie.represents_single s.toKnot G J' H S').1 h'
        exact ⟨G, [], Knot.LinkCobordism.cylinder G.link, S',
          (Knot.Movie.represents_nil G G [] _).2 ⟨rfl, rfl,
            (Knot.LinkCobordism.isotopic_stack_cylinder _).comp
              (Knot.LinkCobordism.isotopic_stack_cylinder _).symm⟩,
          hasPlaneFrames_nil.2 rfl, hG, hs, Knot.LinkCobordism.isotopic_cylinder_stack S'⟩
      · obtain ⟨J'', K, S₁, E, rfl, h₁, h₂, hiso⟩ :=
          (Knot.Movie.represents_snoc_snoc (Movie.toKnot m'') s''.toKnot s.toKnot G J' H S').1 h'
        obtain ⟨J₀, K', he, hK, hp⟩ := (hasPlaneFrames_snoc_snoc m'' s'' s).1 hJ'
        obtain ⟨rfl, he₁⟩ := List.append_inj' he rfl
        obtain rfl : K = K' := eq_of_heq (Sigma.mk.inj_iff.1 (List.singleton_inj.1 he₁)).2
        exact ⟨K, J'', S₁, E, h₁, hp, hK, h₂, hiso⟩
    obtain ⟨I, hI, hpI⟩ := ih h₁ hp₁
    have hS : (S.stack S').IsotopicB ((S.stack S₁).stack E) :=
      (Knot.LinkCobordism.IsotopicB.stack_right S hiso).comp
        (Knot.LinkCobordism.isotopic_stack_assoc S S₁ E).symm
    rcases hm : @Quiver.Path.comp _ movieQuiver _ _ _ m m' with _ | ⟨m₀, s₀⟩ <;>
      rw [hm] at hI hpI
    · obtain ⟨-, rfl, hiso'⟩ := (Knot.Movie.represents_nil _ _ _ _).1 hI
      refine ⟨[], ?_⟩
      rw [@Quiver.Path.comp_cons _ movieQuiver, hm]
      obtain ⟨F', G', A, B, C, hA, hB, hC, hE⟩ := h₂
      exact ⟨(Knot.Movie.represents_single s.toKnot F [] H _).2 ⟨rfl, F', G', A, B, C, hA, hB, hC,
        (hS.comp ((Knot.LinkCobordism.IsotopicB.stack_left hiso' E).comp
          (Knot.LinkCobordism.isotopic_cylinder_stack E).symm)).comp hE⟩,
        (hasPlaneFrames_single s).2 rfl⟩
    · refine ⟨I ++ [⟨W.toCode, K⟩], ?_⟩
      rw [@Quiver.Path.comp_cons _ movieQuiver, hm]
      exact ⟨(Knot.Movie.represents_snoc_snoc (Movie.toKnot m₀) s₀.toKnot s.toKnot F _ H _).2
        ⟨I, K, S.stack S₁, E, rfl, hI, h₂, hS⟩,
        (hasPlaneFrames_snoc_snoc m₀ s₀ s).2 ⟨I, K, rfl, hK, hpI⟩⟩

namespace IsPresentedByRecords

variable {X Y Z : Σ P : Diagram.PD, P.Orientation} {F : Knot.Frame X} {G : Knot.Frame Y}
  {H : Knot.Frame Z} {deaths : Prop}

/-- The property passes along isotopies. -/
theorem of_isotopicB {S S' : Knot.LinkCobordism F.link G.link} (hS : S.IsotopicB S')
    (h : IsPresentedByRecords F G S deaths) : IsPresentedByRecords F G S' deaths := fun T U hT hU =>
  let ⟨m, J, hm, hp⟩ := h T U hT hU
  ⟨m, J, hm.of_isotopicB hS, hp⟩

/-- The property passes to stacks. -/
theorem stack {S : Knot.LinkCobordism F.link G.link} {S' : Knot.LinkCobordism G.link H.link}
    (h : IsPresentedByRecords F G S deaths) (h' : IsPresentedByRecords G H S' deaths) :
    IsPresentedByRecords F H (S.stack S') deaths := by
  intro T U hT hU
  obtain ⟨V, hV⟩ := OrientedTangleDiagram.exists_toCode_eq Y.1 Y.2
  obtain ⟨m, J, hm, hp, hd⟩ := h T V hT hV
  obtain ⟨m', J', hm', hp', hd'⟩ := h' V U hV hU
  have key : ∀ {A B C : Σ P : Diagram.PD, P.Orientation} (a : T.toCode = A) (b : V.toCode = B)
      (c : U.toCode = C) (F₁ : Knot.Frame A) (G₁ : Knot.Frame B) (H₁ : Knot.Frame C)
      (S₁ : Knot.LinkCobordism F₁.link G₁.link) (S₂ : Knot.LinkCobordism G₁.link H₁.link)
      (p : Movie (T.ofFrame (a ▸ F₁)) (V.ofFrame (b ▸ G₁)))
      (q : Movie (V.ofFrame (b ▸ G₁)) (U.ofFrame (c ▸ H₁))),
      Knot.Movie.Represents (@Quiver.Path.cast _ Knot.movieQuiver _ _ _ _ a b p.toKnot)
        F₁ J G₁ S₁ → p.HasPlaneFrames J →
      Knot.Movie.Represents (@Quiver.Path.cast _ Knot.movieQuiver _ _ _ _ b c q.toKnot)
        G₁ J' H₁ S₂ → q.HasPlaneFrames J' →
      (deaths ∨ p.IsDeathFree) → (deaths ∨ q.IsDeathFree) →
      ∃ (r : Movie (T.ofFrame (a ▸ F₁)) (U.ofFrame (c ▸ H₁))) (J'' : _),
        Knot.Movie.Represents (@Quiver.Path.cast _ Knot.movieQuiver _ _ _ _ a c r.toKnot)
          F₁ J'' H₁ (S₁.stack S₂) ∧ r.HasPlaneFrames J'' ∧ (deaths ∨ r.IsDeathFree) := by
    intro A B C a b c F₁ G₁ H₁ S₁ S₂ p q hp₁ hp₂ hq₁ hq₂ hd₁ hd₂
    subst a b c
    obtain ⟨J'', hJ''⟩ := Movie.exists_comp_hasPlaneFrames (F := T.frameOfFrame F₁)
      (G := V.frameOfFrame G₁) hp₁ hp₂ (V.isPlaneRecord_ofFrame G₁) q hq₁ hq₂
    exact ⟨_, J'', hJ''.1, hJ''.2,
      hd₁.elim Or.inl fun h₁ => hd₂.imp_right fun h₂ => h₁.comp h₂⟩
  exact key hT hV hU _ _ _ _ _ m m' hm hp hm' hp' hd hd'

end IsPresentedByRecords

end BarNatan

end
