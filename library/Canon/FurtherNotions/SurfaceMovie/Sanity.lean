/-
Tests for the movie of a link cobordism.
-/
import Canon.Knot.Movie.Sanity
import Canon.Lemmas.Knot.Beside.Translate
import Canon.Lemmas.FurtherNotions.SurfaceMovie
import Canon.FurtherNotions.SurfaceMovie

/-!
# Tests for the movie of a link cobordism

* Examples: the product of a link with the times, a sphere, a saddle, each of the three Reidemeister
  moves, and a saddle after an isotopy of the plane.
* A surface that is isotopic to a product but is not one does not have the movie without steps, and a
  surface that is isotopic to an elementary cobordism need not have the movie of this one step.
* The surface shows the steps that the movie names: a birth adds a circle, a death removes one, the
  others than saddles keep their number.
* The frames are levels of the surface, at increasing times.
* A movie presents the cobordisms that are isotopic to one whose movie it is.
* One more step adds a piece on top.
-/

namespace FurtherNotions.SurfaceMovieSanity

open Diagram Knot

variable {X Y Z : Σ P : PD, P.Orientation}

/-- **The movie without steps** is the movie of the product of a link with the times. -/
theorem isMovieOf_nil (F : Frame X) :
    IsMovieOf (Movie.nil X) F [] F (LinkCobordism.cylinder F.link) :=
  (FurtherNotions.isMovieOf_nil F F [] _).2 ⟨rfl, rfl, rfl⟩

/-- **A sphere.**  The movie of a birth and a death is the movie of a sphere, whose level at the time
`1 / 2` is the round circle of the frame between the two. -/
theorem exists_isMovieOf_sphere (o₀ : (Example.unlink 0).Orientation)
    (o₁ : (Example.unlink 1).Orientation) :
    ∃ (F₀ : Frame ⟨Example.unlink 0, o₀⟩) (F₁ : Frame ⟨Example.unlink 1, o₁⟩)
      (b : MovieStep ⟨Example.unlink 0, o₀⟩ ⟨Example.unlink 1, o₁⟩)
      (d : MovieStep ⟨Example.unlink 1, o₁⟩ ⟨Example.unlink 0, o₀⟩)
      (S : LinkCobordism F₀.link F₀.link),
      F₀.n = 0 ∧ HEq F₁.link Knot.unknot ∧ b.kind = MoveKind.birth ∧ d.kind = MoveKind.death ∧
        IsMovieOf (((Movie.nil _).snoc b).snoc d) F₀ [⟨_, F₁⟩] F₀ S ∧
        ∀ x, (x, (1 / 2 : ℝ)) ∈ S.carrier ↔ x ∈ F₁.link.carrier := by
  obtain ⟨F₀, F₁, b, d, S, h0, h1, hb, hd, hS, hl, -⟩ := exists_isCutExactly_birth_death o₀ o₁
  exact ⟨F₀, F₁, b, d, S, h0, h1, hb, hd, hS, hl⟩

/-- **Every elementary cobordism** is, between two products, the surface of a movie of one step. -/
theorem isMovieOf_of_isRealizedBy {s : MovieStep X Y} {F : Frame X} {G : Frame Y}
    {E : LinkCobordism F.link G.link} (h : s.IsRealizedBy F G E) :
    IsMovieOf ((Movie.nil X).snoc s) F [] G
      (((LinkCobordism.cylinder F.link).stack E).stack (LinkCobordism.cylinder G.link)) :=
  (isMovieOf_single s F [] G _).2 ⟨rfl, F, G, _, E, _, isPlanarIsotopy_cylinder F, h,
    isPlanarIsotopy_cylinder G, rfl⟩

/-- **The first Reidemeister move.**  A circle gets a kink: its diagram has no crossing in the first
frame and one crossing in the last one. -/
theorem exists_isMovieOf_reidemeister (o : (Example.unlink 1).Orientation) :
    ∃ (Y : Σ P : PD, P.Orientation) (F : Frame ⟨Example.unlink 1, o⟩) (G : Frame Y)
      (s : MovieStep ⟨Example.unlink 1, o⟩ Y) (S : LinkCobordism F.link G.link),
      (∀ i θ, F.link i θ = !₂[Real.cos θ, Real.sin θ, Real.cos θ]) ∧ F.diagram.crossings = ∅ ∧
        G.diagram.crossings = {!₂[0, 1 / 2]} ∧ s.kind = MoveKind.reidemeister ∧
        IsMovieOf ((Movie.nil _).snoc s) F [] G S := by
  obtain ⟨Y, F, G, E, s, hF, h0, h1, hs, hE, -⟩ := exists_isRealizedBy_reidemeister o
  exact ⟨Y, F, G, s, _, hF, h0, h1, hs, isMovieOf_of_isRealizedBy hE⟩

/-- **The second Reidemeister move.**  One of two circles is pushed over the other one: there is no
crossing in the first frame, and there are two in the last one. -/
theorem exists_isMovieOf_bigon (o : (Example.unlink 2).Orientation) :
    ∃ (Y : Σ P : PD, P.Orientation) (F : Frame ⟨Example.unlink 2, o⟩) (G : Frame Y)
      (s : MovieStep ⟨Example.unlink 2, o⟩ Y) (S : LinkCobordism F.link G.link),
      F.diagram.crossings = ∅ ∧
        G.diagram.crossings = {!₂[1 / 2, √3 / 2], !₂[1 / 2, -(√3 / 2)]} ∧
        s.kind = MoveKind.reidemeister ∧ IsMovieOf ((Movie.nil _).snoc s) F [] G S := by
  obtain ⟨Y, F, G, E, s, D, D', -, -, h, -, h1, -, hs, hE, -⟩ := exists_isRealizedBy_bigon o
  have h0 : F.diagram.crossings = ∅ := by
    rw [← F.isMarking.2.2.2.2.1.image_eq]
    exact Set.eq_empty_of_forall_notMem fun _ ⟨c, _⟩ => c.elim0
  have hF : Fin 2 ≃ Fin F.n := F.loop.trans
    (Equiv.subtypeUnivEquiv fun _ _ => by rw [h0]; exact Set.notMem_empty _)
  have hG : G.n = 2 := by
    unfold MovieStep.IsRealizedBy at hE
    rw [hs] at hE
    obtain ⟨-, e, -⟩ := hE
    exact (Fin.equiv_iff_eq.1 ⟨hF.trans e⟩).symm
  have key : ∀ {n : ℕ} (_ : n = 2) {A : PlaneDiagram n},
      HEq A D' → A.crossings = D'.crossings := by
    rintro _ rfl A hA
    rw [eq_of_heq hA]
  exact ⟨Y, F, G, s, _, h0, (key hG h).trans h1, hs, isMovieOf_of_isRealizedBy hE⟩

/-- **The third Reidemeister move.**  A strand is moved across a crossing of two other ones. -/
theorem exists_isMovieOf_triangle :
    ∃ (X Y : Σ P : PD, P.Orientation) (F : Frame X) (G : Frame Y) (s : MovieStep X Y)
      (D D' : PlaneDiagram 3) (S : LinkCobordism F.link G.link),
      HEq F.diagram D ∧ HEq G.diagram D' ∧
        (∃ c r a b a' b' a'' b'' x y z x' y' z',
          D.SlidesTriangle D' c r 2 1 0 a b a' b' a'' b'' x y z x' y' z') ∧
        s.kind = MoveKind.reidemeister ∧ IsMovieOf ((Movie.nil _).snoc s) F [] G S := by
  obtain ⟨X, Y, F, G, E, s, D, D', -, h, h', h1, hs, hE, -⟩ := exists_isRealizedBy_triangle
  exact ⟨X, Y, F, G, s, D, D', _, h, h', h1, hs, isMovieOf_of_isRealizedBy hE⟩

/-- **No other change of the crossings**: the codes of the frames before and after a Reidemeister
step differ by one of the three moves.  So a clasp is no such step. -/
theorem isReidemeisterMove_of_isMovieOf {s : MovieStep X Y} {F : Frame X}
    {J : List (Σ Y : Σ P : PD, P.Orientation, Frame Y)} {G : Frame Y}
    {S : LinkCobordism F.link G.link} (h : IsMovieOf ((Movie.nil X).snoc s) F J G S)
    (hs : s.kind = MoveKind.reidemeister) : X.1.IsReidemeisterMove Y.1 := by
  obtain ⟨-, F', G', I, E, I', -, hE, -⟩ := (isMovieOf_single s F J G S).1 h
  unfold MovieStep.IsRealizedBy at hE
  rw [hs] at hE
  exact IsReidemeisterStep.isReidemeisterMove hE

/-- **A saddle** leads from one circle to two. -/
theorem exists_isMovieOf_saddle (o₁ : (Example.unlink 1).Orientation)
    (o₂ : (Example.unlink 2).Orientation) :
    ∃ (F : Frame ⟨Example.unlink 1, o₁⟩) (G : Frame ⟨Example.unlink 2, o₂⟩)
      (s : MovieStep ⟨Example.unlink 1, o₁⟩ ⟨Example.unlink 2, o₂⟩)
      (S : LinkCobordism F.link G.link), F.n = 1 ∧ G.n = 2 ∧ s.kind = MoveKind.saddle ∧
        IsMovieOf ((Movie.nil _).snoc s) F [] G S := by
  obtain ⟨F, G, E, s, hF, hG, -, -, hs, hE, -⟩ := exists_isRealizedBy_saddle o₁ o₂
  exact ⟨F, G, s, _, hF, hG, hs, isMovieOf_of_isRealizedBy hE⟩

/-- **An isotopy of the plane may precede the event.**  A circle sinks from the height `1` to the height `0`
and then a saddle makes two circles of it.  Seen from above, only the saddle changes anything. -/
theorem exists_isMovieOf_sinking (o₁ : (Example.unlink 1).Orientation)
    (o₂ : (Example.unlink 2).Orientation) :
    ∃ (F : Frame ⟨Example.unlink 1, o₁⟩) (G : Frame ⟨Example.unlink 2, o₂⟩)
      (s : MovieStep ⟨Example.unlink 1, o₁⟩ ⟨Example.unlink 2, o₂⟩)
      (S : LinkCobordism F.link G.link), s.kind = MoveKind.saddle ∧ (∀ x ∈ F.link.carrier, x 2 = 1) ∧
        (∀ x ∈ G.link.carrier, x 2 = 0) ∧ IsMovieOf ((Movie.nil _).snoc s) F [] G S := by
  obtain ⟨F, G, E, s, -, -, hF, hG, hs, hE, -⟩ := exists_isRealizedBy_saddle o₁ o₂
  obtain ⟨I, -, hI⟩ := F.exists_isPlanarIsotopy_translate !₂[0, 0, 1]
  refine ⟨F.move 0 !₂[0, 0, 1], G, s, _, hs, fun x hx => ?_, fun x hx => ((hG x).1 hx).1,
    (isMovieOf_single s _ [] G _).2 ⟨rfl, F, G, _, E, _, hI.reverse, hE,
      isPlanarIsotopy_cylinder G, rfl⟩⟩
  obtain ⟨y, hy, rfl⟩ := (F.link.carrier_move 0 !₂[0, 0, 1]).subset hx
  rw [spaceMove_zero_eq]
  simp [((hF y).1 hy).1]

/-- **The surface shows the step that is named.**  The surface of a movie of one step has one circle more
at its end than at its start if the step is a birth, one less if it is a death, and as many if it is a
Reidemeister move or an isotopy of the plane. -/
theorem n_of_isMovieOf_single {s : MovieStep X Y} {F : Frame X}
    {J : List (Σ Y : Σ P : PD, P.Orientation, Frame Y)} {G : Frame Y}
    {S : LinkCobordism F.link G.link} (h : IsMovieOf ((Movie.nil X).snoc s) F J G S) :
    (s.kind = MoveKind.birth → G.n = F.n + 1) ∧ (s.kind = MoveKind.death → F.n = G.n + 1) ∧
      (s.kind = MoveKind.reidemeister ∨ s.kind = MoveKind.isotopy → G.n = F.n) := by
  obtain ⟨-, F', G', I, E, I', hI, hE, hI', -⟩ := (isMovieOf_single s F J G S).1 h
  have h1 := hI.range_loop_eq.1
  have h2 := hI'.range_loop_eq.1
  refine ⟨fun hk => ?_, fun hk => ?_, fun hk => ?_⟩
  · have := hE.n_eq_add_one.1 hk
    omega
  · have := hE.n_eq_add_one.2 hk
    omega
  · have : F'.n = G'.n := by
      unfold MovieStep.IsRealizedBy at hE
      rcases hk with hk | hk <;> rw [hk] at hE
      · obtain ⟨-, e, -⟩ := hE
        exact Fin.equiv_iff_eq.1 ⟨e⟩
      · obtain ⟨-, e, -⟩ := hE
        exact Fin.equiv_iff_eq.1 ⟨e⟩
    omega

/-- **The frames are levels of the surface**, at increasing times. -/
theorem exists_levels {m : Movie X Z} {F₀ : Frame X}
    {J : List (Σ Y : Σ P : PD, P.Orientation, Frame Y)} {F₁ : Frame Z}
    {S : LinkCobordism F₀.link F₁.link} (h : IsMovieOf m F₀ J F₁ S) :
    ∃ ts : List ℝ, (∀ t ∈ ts, 0 < t ∧ t < 1) ∧ ts.Pairwise (· < ·) ∧
      List.Forall₂ (fun t H => {x | (x, t) ∈ S.carrier} = H.2.link.carrier) ts J :=
  Movie.IsCutExactly.exists_levels h

/-- **A surface in another position.**  There is a surface that is isotopic to the product of a link
with the times, relative to the boundary, and that does not have the movie without steps. -/
theorem exists_not_isMovieOf_nil {k : ℕ} (F : Frame X) (hF : F.n = k + 1) :
    ∃ S : LinkCobordism F.link F.link,
      S.IsotopicB (LinkCobordism.cylinder F.link) ∧ ¬ IsMovieOf (Movie.nil X) F [] F S := by
  obtain ⟨S, h, h'⟩ := exists_represents_not_isCutExactly F hF
  obtain ⟨-, _, hS⟩ := (Movie.represents_nil F F [] S).1 h
  exact ⟨S, hS, h'⟩

/-- **One event between two frames, and none that is undone.**  The round unknot is stood upright for a
while, which no diagram shows, and laid back.  This surface is isotopic to one on which only an isotopy of
the plane is seen, but it does not have the movie of this one step. -/
theorem exists_not_isMovieOf_single (o : (Example.unlink 1).Orientation) :
    ∃ (F : Frame ⟨Example.unlink 1, o⟩) (s : MovieStep ⟨Example.unlink 1, o⟩ ⟨Example.unlink 1, o⟩)
      (S : LinkCobordism F.link F.link), s.kind = MoveKind.isotopy ∧
        ((Movie.nil _).snoc s).Represents F [] F S ∧
        ¬ IsMovieOf ((Movie.nil _).snoc s) F [] F S :=
  exists_represents_single_not_isCutExactly o

/-- **No birth without a new circle**: a movie whose only step is a birth is the movie of no surface
from the empty link to itself. -/
theorem not_isMovieOf_birth (hc : X.1.numCrossings = 0) (hl : X.1.loops = 0) (F : Frame X)
    (s : MovieStep X X) (hs : s.kind = MoveKind.birth) (J) (S : LinkCobordism F.link F.link) :
    ¬ IsMovieOf ((Movie.nil X).snoc s) F J F S := fun h =>
  absurd (kind_eq_isotopy_of_represents_empty hc hl F s J S (Movie.IsCutExactly.represents h))
    (by rw [hs]; decide)

/-- **A movie presents** the cobordisms that are isotopic, relative to the boundary, to one whose movie
it is. -/
theorem represents_iff {m : Movie X Z} {F₀ : Frame X}
    {J : List (Σ Y : Σ P : PD, P.Orientation, Frame Y)} {F₁ : Frame Z}
    {S : LinkCobordism F₀.link F₁.link} : m.Represents F₀ J F₁ S ↔
      ∃ S' : LinkCobordism F₀.link F₁.link, S.IsotopicB S' ∧ IsMovieOf m F₀ J F₁ S' :=
  represents_iff_isMovieOf

end FurtherNotions.SurfaceMovieSanity
