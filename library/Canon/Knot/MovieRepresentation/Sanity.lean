import Canon.Knot.MovieRepresentation
import Canon.Knot.Movie.Sanity
import Canon.Diagram.Reidemeister.Sanity

/-!
# Tests for movie representations of link cobordisms

* A movie all of whose steps are events is one whose list of kinds does not contain the isotopy
  of the plane.  With the frames of a representation some movie presents the same cobordism.
* Two frames with no frame between them are a representation of the cobordisms that show one
  step from the first to the second which is an event.  A longer list of frames can be cut at
  its last frame between the ends, or at its first: the piece that is cut off shows one step
  which is an event, and the rest of the list is a representation of the rest of the cobordism.
* A cobordism isotopic to one that a list of frames represents is represented by the same list;
  two representations joined at a common frame represent the stack; a representation read
  backwards is a representation of the cobordism seen backwards.
* Each elementary string interaction is a representation with two frames: the three
  Reidemeister moves, the saddle, the cup and the cap.  The sphere made of a cup and a cap is
  represented by three frames, the empty link, the round circle and the empty link.
* A piece is an event apart from planar isotopies: a flat saddle followed by a rise of the
  link to another height is a representation with two frames.
* With the frame of the empty link repeated a movie presents the product cobordism of the empty
  link, but the list is a representation of no cobordism at all: between two consecutive frames
  of a representation there is an event.  For the same reason no list of frames that begins with
  the frame of the empty link twice is a representation, whatever follows: a still frame before
  a cup is not allowed.  Nor is one in the middle, between a cap and a cup.
* A representation is one of a given cobordism.  The frames of the empty link, of the round
  circle and of the empty link are a representation of the sphere, and not of the empty surface
  between the same links: a represented cobordism contains a copy of the link of each frame
  between the ends.
* Between two consecutive frames the surface makes one event, and not two.  The sphere is a
  representation with its three frames and not with the two frames of the empty link alone.
  An event that leads out of the empty link is the birth of one circle, so that two circles and
  the Hopf link neither come out of nothing nor vanish in one event.  One event changes the
  number of crossings by at most two: the crossings of a frame are read off its link, a flat
  birth, death or saddle keeps them, and a Reidemeister move adds or removes at most two.  So
  the round circle and the trefoil curve with its three crossings, neither of them empty, are a
  representation of nothing when no frame is put between them.
-/

namespace Knot

open Diagram

section Eventful

variable {X Y Z : Σ P : PD, P.Orientation}

/-- Value. The movie without a step has only events; a movie followed by a step has only events
exactly when the movie has only events and the step is not an isotopy of the plane. -/
theorem Movie.isEventful_snoc (m : Movie X Y) (s : MovieStep Y Z) :
    (Movie.nil X).IsEventful ∧
      ((m.snoc s).IsEventful ↔ m.IsEventful ∧ s.kind ≠ MoveKind.isotopy) :=
  ⟨by rw [Movie.IsEventful]; trivial, by rw [Movie.IsEventful]⟩

/-- Value. A movie has only events exactly when the isotopy of the plane is not in the list of
the kinds of its steps. -/
theorem Movie.isEventful_iff_kinds (m : Movie X Z) :
    m.IsEventful ↔ MoveKind.isotopy ∉ m.kinds := by
  induction m with
  | nil => simp [(Movie.isEventful_snoc (Movie.nil X) (Z := X)
      (MoveKind.isotopy, fun _ _ => False, fun _ _ => False, fun _ _ => False,
        fun _ _ => False)).1, (Movie.kinds_snoc (Movie.nil X) (Z := X)
      (MoveKind.isotopy, fun _ _ => False, fun _ _ => False, fun _ _ => False,
        fun _ _ => False)).1]
  | cons m s ih =>
    rw [(Movie.isEventful_snoc m s).2, (Movie.kinds_snoc m s).2, ih, List.mem_append,
      List.mem_singleton, not_or]
    exact and_congr_right fun _ => ⟨fun h h' => h h'.symm, fun h h' => h h'.symm⟩

/-- Value. A movie of one step has only events exactly when its step is not an isotopy of the
plane. -/
theorem Movie.isEventful_single (s : MovieStep X Y) :
    ((Movie.nil X).snoc s).IsEventful ↔ s.kind ≠ MoveKind.isotopy := by
  rw [(Movie.isEventful_snoc (Movie.nil X) s).2]
  exact and_iff_right (Movie.isEventful_snoc (Movie.nil X) s).1

/-- Property. A movie followed by a second movie has only events when both have. -/
theorem Movie.IsEventful.comp {m : Movie X Y} {m' : Movie Y Z} (h : m.IsEventful)
    (h' : m'.IsEventful) : Movie.IsEventful (@Quiver.Path.comp _ movieQuiver _ _ _ m m') := by
  induction m' with
  | nil => exact h
  | cons m'' s ih =>
    have h2 := (Movie.isEventful_snoc m'' s).2.1 h'
    exact (Movie.isEventful_snoc _ s).2.2 ⟨ih h2.1, h2.2⟩

/-- Property. A movie read backwards has only events when the movie has: the reverse of a birth
is a death, the reverse of a death is a birth, and the reverse of a Reidemeister move or of a
saddle is one; none of them is an isotopy of the plane. -/
theorem Movie.IsEventful.reverse {m : Movie X Z} (h : m.IsEventful) : m.reverse.IsEventful := by
  induction m with
  | nil => rw [Movie.reverse_nil]; exact h
  | cons m s ih =>
    have h2 := (Movie.isEventful_snoc m s).2.1 h
    rw [Movie.reverse_snoc]
    refine Movie.IsEventful.comp ((Movie.isEventful_single s.reverse).2 ?_) (ih h2.1)
    rw [MovieStep.kind_reverse]
    intro hk
    apply h2.2
    cases hs : s.kind <;> rw [hs] at hk <;> first | rfl | exact absurd hk (by decide)

end Eventful

section General

variable {X Y Z : Σ P : PD, P.Orientation}

/-- Property. With the frames of a representation some movie presents the same cobordism: the
condition that every step is an event is forgotten. -/
theorem IsMovieRepresentation.exists_represents {F₀ : Frame X}
    {J : List (Σ Y : Σ P : PD, P.Orientation, Frame Y)} {F₁ : Frame Z}
    {S : LinkCobordism F₀.link F₁.link} (h : IsMovieRepresentation F₀ J F₁ S) :
    ∃ m : Movie X Z, 0 < @Quiver.Path.length _ movieQuiver _ _ m ∧ m.Represents F₀ J F₁ S := by
  obtain ⟨m, hp, -, hm⟩ := h
  exact ⟨m, hp, hm⟩

/-- Property. A list of frames that is a representation of a cobordism is a representation of
every cobordism isotopic to it, relative to the boundary. -/
theorem IsMovieRepresentation.of_isotopic {F₀ : Frame X}
    {J : List (Σ Y : Σ P : PD, P.Orientation, Frame Y)} {F₁ : Frame Z}
    {S S' : LinkCobordism F₀.link F₁.link} (h : IsMovieRepresentation F₀ J F₁ S)
    (hS : S'.IsotopicB S) : IsMovieRepresentation F₀ J F₁ S' := by
  obtain ⟨m, hp, he, hm⟩ := h
  exact ⟨m, hp, he, hm.of_isotopic hS⟩

/-- Value. Two frames with no frame between them are a representation of a cobordism exactly
when the cobordism shows one step from the first frame to the second which is not an isotopy of
the plane: the cobordism is, up to planar isotopies and up to isotopy, one Reidemeister move,
one birth, one death or one saddle. -/
theorem isMovieRepresentation_nil (F₀ : Frame X) (F₁ : Frame Z)
    (S : LinkCobordism F₀.link F₁.link) :
    IsMovieRepresentation F₀ [] F₁ S ↔
      ∃ s : MovieStep X Z, s.kind ≠ MoveKind.isotopy ∧ s.IsShownBy F₀ F₁ S := by
  constructor
  · rintro ⟨m, hp, he, hm⟩
    cases m with
    | nil => exact absurd hp (lt_irrefl 0)
    | cons m s =>
      cases m with
      | nil =>
        exact ⟨s, (Movie.isEventful_single s).1 he, ((Movie.represents_single s F₀ [] F₁ S).1 hm).2⟩
      | cons m s' =>
        obtain ⟨J', G, S₁, E, hJ, -⟩ := (Movie.represents_snoc_snoc m s' s F₀ [] F₁ S).1 hm
        exact absurd hJ (by simp)
  · rintro ⟨s, hk, hs⟩
    exact ⟨(Movie.nil X).snoc s, Nat.one_pos, (Movie.isEventful_single s).2 hk,
      Movie.represents_single_of_isShownBy hs⟩

/-- Value. A list of at least three frames may be cut at its last frame between the two ends:
the frames `F₀`, `J`, `G`, `F₁` are a representation of `S` exactly when `S` is isotopic to the
stack of a cobordism from `F₀` to `G` of which `F₀`, `J`, `G` is a representation and of a
cobordism from `G` to `F₁` that shows one step which is not an isotopy of the plane. -/
theorem isMovieRepresentation_concat_iff (F₀ : Frame X)
    (J : List (Σ Y : Σ P : PD, P.Orientation, Frame Y)) (G : Frame Y) (F₁ : Frame Z)
    (S : LinkCobordism F₀.link F₁.link) :
    IsMovieRepresentation F₀ (J ++ [⟨Y, G⟩]) F₁ S ↔
      ∃ (s : MovieStep Y Z) (S₁ : LinkCobordism F₀.link G.link)
        (E : LinkCobordism G.link F₁.link),
        IsMovieRepresentation F₀ J G S₁ ∧ s.kind ≠ MoveKind.isotopy ∧ s.IsShownBy G F₁ E ∧
          S.IsotopicB (S₁.stack E) := by
  constructor
  · rintro ⟨m, hp, he, hm⟩
    cases m with
    | nil => exact absurd hp (lt_irrefl 0)
    | cons m s =>
      cases m with
      | nil =>
        exact absurd ((Movie.represents_single s F₀ _ F₁ S).1 hm).1 (by simp)
      | cons m s' =>
        obtain ⟨J', G', S₁, E, hJ, hm', hs, hS⟩ :=
          (Movie.represents_snoc_snoc m s' s F₀ _ F₁ S).1 hm
        obtain ⟨rfl, h1⟩ := List.append_inj' hJ rfl
        obtain ⟨rfl, h2⟩ := Sigma.mk.inj (List.singleton_inj.1 h1)
        obtain rfl := eq_of_heq h2
        have he' := (Movie.isEventful_snoc (Movie.snoc m s') s).2.1 he
        exact ⟨s, S₁, E, ⟨Movie.snoc m s', Nat.succ_pos _, he'.1, hm'⟩, he'.2, hs, hS⟩
  · rintro ⟨s, S₁, E, ⟨m, hp, he, hm⟩, hk, hs, hS⟩
    exact ⟨m.snoc s, Nat.succ_pos _, (Movie.isEventful_snoc m s).2.2 ⟨he, hk⟩,
      (hm.snoc hp hs).of_isotopic hS⟩

/-- Value. A list of at least three frames may be cut at its second frame as well: the frames
`F₀`, `G`, `J`, `F₁` are a representation of `S` exactly when `S` is isotopic to the stack of a
cobordism from `F₀` to `G` that shows one step which is not an isotopy of the plane and of a
cobordism from `G` to `F₁` of which `G`, `J`, `F₁` is a representation. -/
theorem isMovieRepresentation_cons (F₀ : Frame X) (G : Frame Y)
    (J : List (Σ Y : Σ P : PD, P.Orientation, Frame Y)) (F₁ : Frame Z)
    (S : LinkCobordism F₀.link F₁.link) :
    IsMovieRepresentation F₀ (⟨Y, G⟩ :: J) F₁ S ↔
      ∃ (s : MovieStep X Y) (E : LinkCobordism F₀.link G.link)
        (S' : LinkCobordism G.link F₁.link),
        s.kind ≠ MoveKind.isotopy ∧ s.IsShownBy F₀ G E ∧ IsMovieRepresentation G J F₁ S' ∧
          S.IsotopicB (E.stack S') := by
  constructor
  · intro h
    induction J using List.reverseRecOn generalizing Z with
    | nil =>
      obtain ⟨s, S₁, E, h₁, hk, hs, hS⟩ :=
        (isMovieRepresentation_concat_iff F₀ [] G F₁ S).1 h
      obtain ⟨s₀, hk₀, hs₀⟩ := (isMovieRepresentation_nil F₀ G S₁).1 h₁
      exact ⟨s₀, S₁, E, hk₀, hs₀, (isMovieRepresentation_nil G F₁ E).2 ⟨s, hk, hs⟩, hS⟩
    | append_singleton J H ih =>
      obtain ⟨W, H⟩ := H
      obtain ⟨s, S₁, E, h₁, hk, hs, hS⟩ :=
        (isMovieRepresentation_concat_iff F₀ (⟨Y, G⟩ :: J) H F₁ S).1 h
      obtain ⟨s₀, E₀, S₀, hk₀, hs₀, h₀, hS₁⟩ := ih H S₁ h₁
      exact ⟨s₀, E₀, S₀.stack E, hk₀, hs₀,
        (isMovieRepresentation_concat_iff G J H F₁ _).2
          ⟨s, S₀, E, h₀, hk, hs, LinkCobordism.IsotopicB.refl _⟩,
        hS.trans ((hS₁.stack_left E).trans (LinkCobordism.isotopic_stack_assoc E₀ S₀ E))⟩
  · rintro ⟨s, E, S', hk, hs, ⟨m, hp, he, hm⟩, hS⟩
    exact ⟨_, by rw [@Quiver.Path.length_comp _ movieQuiver]; exact Nat.add_pos_right _ hp,
      ((Movie.isEventful_single s).2 hk).comp he,
      ((Movie.represents_single_of_isShownBy hs).comp hm Nat.one_pos hp).of_isotopic hS⟩

/-- Property. Representations compose as cobordisms do: if a list of frames from `F₀` to `F₁`
represents `S` and a list from `F₁` to `F₂` represents `S'`, then the two lists joined at the
frame `F₁` represent the stack of `S` and `S'`. -/
theorem IsMovieRepresentation.append {F₀ : Frame X} {F₁ : Frame Y} {F₂ : Frame Z}
    {J J' : List (Σ Y : Σ P : PD, P.Orientation, Frame Y)}
    {S : LinkCobordism F₀.link F₁.link} {S' : LinkCobordism F₁.link F₂.link}
    (h : IsMovieRepresentation F₀ J F₁ S) (h' : IsMovieRepresentation F₁ J' F₂ S') :
    IsMovieRepresentation F₀ (J ++ ⟨Y, F₁⟩ :: J') F₂ (S.stack S') := by
  obtain ⟨m, hp, he, hm⟩ := h
  obtain ⟨m', hp', he', hm'⟩ := h'
  exact ⟨_, by rw [@Quiver.Path.length_comp _ movieQuiver]; exact Nat.add_pos_right _ hp',
    he.comp he', hm.comp hm' hp hp'⟩

/-- Property. Representations are reversible: a representation read backwards is a
representation of the cobordism seen backwards in time.  A birth read backwards is a death, and
a Reidemeister move or a saddle read backwards is one. -/
theorem IsMovieRepresentation.reverse {F₀ : Frame X}
    {J : List (Σ Y : Σ P : PD, P.Orientation, Frame Y)} {F₁ : Frame Z}
    {S : LinkCobordism F₀.link F₁.link} (h : IsMovieRepresentation F₀ J F₁ S) :
    IsMovieRepresentation F₁ J.reverse F₀ S.reverse := by
  obtain ⟨m, hp, he, hm⟩ := h
  exact ⟨m.reverse, by rwa [Movie.length_reverse], he.reverse, hm.reverse⟩

end General

section Interactions

/-- Example. The first Reidemeister move as a representation with two frames.  The first frame
is the round circle `θ ↦ (cos θ, sin θ, cos θ)`, whose diagram has no crossing; the diagram of
the second frame has the one crossing `(0, 1 / 2)`; and the two frames are a representation of
the surface that the knots `Knot.kinkFamily t` sweep out. -/
theorem exists_isMovieRepresentation_kink (o : (Example.unlink 1).Orientation) :
    ∃ (Y : Σ P : PD, P.Orientation) (F : Frame ⟨Example.unlink 1, o⟩) (G : Frame Y)
      (E : LinkCobordism F.link G.link),
      (∀ i θ, F.link i θ = !₂[Real.cos θ, Real.sin θ, Real.cos θ]) ∧
        F.diagram.crossings = ∅ ∧ G.diagram.crossings = {!₂[0, 1 / 2]} ∧
        (∀ x t, (x, t) ∈ E.carrier ↔ x ∈ (kinkFamily t).carrier) ∧
        IsMovieRepresentation F [] G E := by
  obtain ⟨Y, F, G, E, s, hF, hF', hG, hk, hs, -, hE, -, -⟩ := exists_isRealizedBy_reidemeister o
  exact ⟨Y, F, G, E, hF, hF', hG, hE,
    (isMovieRepresentation_nil F G E).2 ⟨s, by rw [hk]; decide, hs.isShownBy⟩⟩

/-- Example. The second Reidemeister move as a representation with two frames.  The diagram of
the first frame, two circles, has no crossing; the diagram of the second frame is the first one
with a strand of one circle pushed over the other, and has two crossings; and the two frames
are a representation of the surface that the links `Knot.bigonFamily t` sweep out. -/
theorem exists_isMovieRepresentation_bigon (o : (Example.unlink 2).Orientation) :
    ∃ (Y : Σ P : PD, P.Orientation) (F : Frame ⟨Example.unlink 2, o⟩) (G : Frame Y)
      (E : LinkCobordism F.link G.link) (D D' : PlaneDiagram 2),
      HEq F.diagram D ∧ HEq G.diagram D' ∧ D.crossings = ∅ ∧
        D'.crossings = {!₂[1 / 2, Real.sqrt 3 / 2], !₂[1 / 2, -(Real.sqrt 3 / 2)]} ∧
        (∃ c r a b a' b' p q, D.AddsBigon D' c r 1 0 a b a' b' p q) ∧
        (∀ x t, (x, t) ∈ E.carrier ↔ x ∈ (bigonFamily t).carrier) ∧
        IsMovieRepresentation F [] G E := by
  obtain ⟨Y, F, G, E, s, D, D', -, hD, hD', hc, hc', hb, hk, hs, hE, -, -⟩ :=
    exists_isRealizedBy_bigon o
  exact ⟨Y, F, G, E, D, D', hD, hD', hc, hc', hb, hE,
    (isMovieRepresentation_nil F G E).2 ⟨s, by rw [hk]; decide, hs.isShownBy⟩⟩

/-- Example. The third Reidemeister move as a representation with two frames.  The diagram of
the second frame is the diagram of the first one with a strand moved across a crossing, and the
two frames are a representation of the surface that the links `Knot.triFamily t` sweep out. -/
theorem exists_isMovieRepresentation_triangle :
    ∃ (X Y : Σ P : PD, P.Orientation) (F : Frame X) (G : Frame Y)
      (E : LinkCobordism F.link G.link) (D D' : PlaneDiagram 3),
      HEq F.diagram D ∧ HEq G.diagram D' ∧
        (∃ c r a b a' b' a'' b'' x y z x' y' z',
          D.SlidesTriangle D' c r 2 1 0 a b a' b' a'' b'' x y z x' y' z') ∧
        (∀ x t, (x, t) ∈ E.carrier ↔ x ∈ (triFamily t).carrier) ∧
        IsMovieRepresentation F [] G E := by
  obtain ⟨X, Y, F, G, E, s, D, D', -, hD, hD', ht, hk, hs, hE, -, -⟩ :=
    exists_isRealizedBy_triangle
  exact ⟨X, Y, F, G, E, D, D', hD, hD', ht, hE,
    (isMovieRepresentation_nil F G E).2 ⟨s, by rw [hk]; decide, hs.isShownBy⟩⟩

/-- Example. A saddle as a representation with two frames.  The first frame is the ellipse
`16 x₀² + x₁² = 4` in the plane `x₂ = 0`, a knot; the second frame is a pair of ovals, a link
with two components; and the two frames are a representation of the surface `x₂ = 0`,
`x₀² = γ x₁ t`, with the profile `γ` of `Knot.saddleProfile`. -/
theorem exists_isMovieRepresentation_saddle (o₁ : (Example.unlink 1).Orientation)
    (o₂ : (Example.unlink 2).Orientation) :
    ∃ (F : Frame ⟨Example.unlink 1, o₁⟩) (G : Frame ⟨Example.unlink 2, o₂⟩)
      (E : LinkCobordism F.link G.link),
      F.n = 1 ∧ G.n = 2 ∧
        (∀ x, x ∈ F.link.carrier ↔ x 2 = 0 ∧ x 0 ^ 2 = (4 - x 1 ^ 2) / 16) ∧
        (∀ x t, (x, t) ∈ E.carrier ↔ x 2 = 0 ∧ x 0 ^ 2 = saddleProfile (x 1) t) ∧
        IsMovieRepresentation F [] G E := by
  obtain ⟨F, G, E, s, hF, hG, hF', -, hk, hs, hE, -⟩ := exists_isRealizedBy_saddle o₁ o₂
  exact ⟨F, G, E, hF, hG, hF', hE,
    (isMovieRepresentation_nil F G E).2 ⟨s, by rw [hk]; decide, hs.isShownBy⟩⟩

/-- Example. Apart from its event a piece may move by a planar isotopy: the saddle that cuts a
flat circle in the plane `x₂ = 0`, followed by a rise of the two ovals to the height `1`, is
still a representation with two frames.  No flat saddle alone joins these two frames, since it
keeps the height. -/
theorem exists_isMovieRepresentation_saddle_raise (o₁ : (Example.unlink 1).Orientation)
    (o₂ : (Example.unlink 2).Orientation) :
    ∃ (F : Frame ⟨Example.unlink 1, o₁⟩) (G : Frame ⟨Example.unlink 2, o₂⟩)
      (E : LinkCobordism F.link G.link),
      F.n = 1 ∧ G.n = 2 ∧ (∀ x ∈ F.link.carrier, x 2 = 0) ∧ (∀ x ∈ G.link.carrier, x 2 = 1) ∧
        IsMovieRepresentation F [] G E := by
  obtain ⟨F, G, E, s, hF, -, hF', hG', hk, hs, -, -⟩ := exists_isRealizedBy_saddle o₁ o₂
  obtain ⟨G', I, β, hcar, -, -, -, -, -, hI, -⟩ := exists_isPlanarIsotopy_raise G 1
  refine ⟨F, G', E.stack I, hF, ?_, fun x hx => ((hF' x).1 hx).1, fun x hx => ?_,
    (isMovieRepresentation_nil _ _ _).2 ⟨s, by rw [hk]; decide, hs.stack_isShownBy hI⟩⟩
  · rw [← G'.numComponents_eq]
    exact (show (Example.unlink 2).numComponentsB = 2 by decide)
  · have h := ((hG' _).1 ((hcar x).1 hx)).1
    simp at h
    linarith

/-- Example. A cup and a cap, each as a representation with two frames.  The frame of the empty
link and the frame of the round unknot are a representation of a flat disc on which the time
has a minimum, and, in the other order, of the same disc turned upside down. -/
theorem exists_isMovieRepresentation_cup_cap (o₀ : (Example.unlink 0).Orientation)
    (o₁ : (Example.unlink 1).Orientation) :
    ∃ (F₀ : Frame ⟨Example.unlink 0, o₀⟩) (F₁ : Frame ⟨Example.unlink 1, o₁⟩)
      (E : LinkCobordism F₀.link F₁.link) (E' : LinkCobordism F₁.link F₀.link),
      F₀.n = 0 ∧ HEq F₁.link Knot.unknot ∧
        (∀ x t, (x, t) ∈ E.carrier ↔ x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 = capProfile t) ∧
        (∀ x t, (x, t) ∈ E'.carrier ↔ x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 = capProfile (1 - t)) ∧
        IsMovieRepresentation F₀ [] F₁ E ∧ IsMovieRepresentation F₁ [] F₀ E' := by
  obtain ⟨F₀, F₁, E, E', b, d, h0, h1, hb, hd, hbE, hdE, hE, hE'⟩ :=
    exists_isRealizedBy_birth_death o₀ o₁
  exact ⟨F₀, F₁, E, E', h0, h1, hE, hE',
    (isMovieRepresentation_nil F₀ F₁ E).2 ⟨b, by rw [hb]; decide, hbE.isShownBy⟩,
    (isMovieRepresentation_nil F₁ F₀ E').2 ⟨d, by rw [hd]; decide, hdE.isShownBy⟩⟩

end Interactions

section Still

variable {X Z : Σ P : PD, P.Orientation}

/-- Property. A cobordism between two frames of the empty code shows isotopies of the plane
only: if the code `X` has no crossing and no free loop, a step from `X` to `X` that a cobordism
between frames of `X` shows is of the kind `MoveKind.isotopy`.  The empty code has one frame
only, and an event changes the frame. -/
theorem MovieStep.IsShownBy.kind_eq_isotopy_of_empty (hc : X.1.numCrossings = 0)
    (hl : X.1.loops = 0) {F G : Frame X} {s : MovieStep X X} {E : LinkCobordism F.link G.link}
    (h : s.IsShownBy F G E) : s.kind = MoveKind.isotopy := by
  obtain ⟨F', G', I, T, I', -, hT, -, -⟩ := h
  obtain rfl : F' = G' := Frame.eq_of_empty hc hl F' G'
  exact hT.kind_eq_isotopy

/-- Failing example. A still frame at the beginning is not allowed: a list of frames that begins
with the frame of the empty code twice is a representation of no cobordism, whatever frames
follow.  Between the first two frames of a representation there is an event, and no event leads
from the empty diagram to itself. -/
theorem not_isMovieRepresentation_cons_of_empty (hc : X.1.numCrossings = 0) (hl : X.1.loops = 0)
    (F : Frame X) (J : List (Σ Y : Σ P : PD, P.Orientation, Frame Y)) (F₁ : Frame Z)
    (S : LinkCobordism F.link F₁.link) : ¬ IsMovieRepresentation F (⟨X, F⟩ :: J) F₁ S := by
  intro h
  obtain ⟨s, E, S', hk, hs, -, -⟩ := (isMovieRepresentation_cons F F J F₁ S).1 h
  exact hk (hs.kind_eq_isotopy_of_empty hc hl)

/-- Example. A frame repeated: with the frame `F` listed `n` times between `F` and `F`, some
movie presents the product cobordism of the link of `F`.  Its steps are isotopies of the
plane. -/
theorem exists_represents_replicate_cylinder (F : Frame X) (n : ℕ) :
    ∃ m : Movie X X,
      0 < @Quiver.Path.length _ movieQuiver _ _ m ∧
        m.Represents F (List.replicate n ⟨X, F⟩) F (LinkCobordism.cylinder F.link) := by
  induction n with
  | zero =>
    exact ⟨(Movie.nil X).snoc (MoveKind.isotopy, Eq, Eq, fun _ _ => False, fun _ _ => False),
      Nat.one_pos, represents_isotopy_cylinder F⟩
  | succ n ih =>
    obtain ⟨m, hp, hm⟩ := ih
    rw [List.replicate_succ]
    exact ⟨_, by rw [@Quiver.Path.length_comp _ movieQuiver]; exact Nat.add_pos_right _ hp,
      ((represents_isotopy_cylinder F).comp hm Nat.one_pos hp).of_isotopic
        (LinkCobordism.isotopic_stack_cylinder _)⟩

/-- Failing example. The frame of the empty code repeated is a representation of no cobordism,
however often it is listed, though some movie presents the product cobordism of the empty link
with these frames: a movie may show the same diagram twice in succession, a representation may
not. -/
theorem not_isMovieRepresentation_replicate_of_empty (hc : X.1.numCrossings = 0)
    (hl : X.1.loops = 0) (F : Frame X) (n : ℕ) :
    (∃ m : Movie X X,
        m.Represents F (List.replicate n ⟨X, F⟩) F (LinkCobordism.cylinder F.link)) ∧
      ∀ S : LinkCobordism F.link F.link,
        ¬ IsMovieRepresentation F (List.replicate n ⟨X, F⟩) F S := by
  obtain ⟨m, -, hm⟩ := exists_represents_replicate_cylinder F n
  refine ⟨⟨m, hm⟩, fun S h => ?_⟩
  cases n with
  | zero =>
    obtain ⟨s, hk, hs⟩ := (isMovieRepresentation_nil F F S).1 h
    exact hk (hs.kind_eq_isotopy_of_empty hc hl)
  | succ n =>
    rw [List.replicate_succ] at h
    exact not_isMovieRepresentation_cons_of_empty hc hl F _ F S h

end Still

section Sphere

/-- Example and failing example. A closed surface made of two events: a cobordism `E` from the
empty link to the round unknot with a cobordism `E'` back to the empty link stacked on it, of
which the three frames of the empty link, of the round unknot and of the empty link are a
representation.  With the frame of the empty link put once more at the beginning, or at the
end, some movie still presents with the list the same surface with a product cobordism of the
empty link stacked below or above, but the list is a representation of nothing. -/
theorem exists_isMovieRepresentation_sphere (o₀ : (Example.unlink 0).Orientation)
    (o₁ : (Example.unlink 1).Orientation) :
    ∃ (F₀ : Frame ⟨Example.unlink 0, o₀⟩) (F₁ : Frame ⟨Example.unlink 1, o₁⟩)
      (E : LinkCobordism F₀.link F₁.link) (E' : LinkCobordism F₁.link F₀.link),
      IsMovieRepresentation F₀ [⟨_, F₁⟩] F₀ (E.stack E') ∧
        (∃ m : Movie _ _, m.Represents F₀ [⟨_, F₀⟩, ⟨_, F₁⟩] F₀
          ((LinkCobordism.cylinder F₀.link).stack (E.stack E'))) ∧
        (∀ S : LinkCobordism F₀.link F₀.link,
          ¬ IsMovieRepresentation F₀ [⟨_, F₀⟩, ⟨_, F₁⟩] F₀ S) ∧
        (∃ m : Movie _ _, m.Represents F₀ [⟨_, F₁⟩, ⟨_, F₀⟩] F₀
          ((E.stack E').stack (LinkCobordism.cylinder F₀.link))) ∧
        ∀ S : LinkCobordism F₀.link F₀.link,
          ¬ IsMovieRepresentation F₀ [⟨_, F₁⟩, ⟨_, F₀⟩] F₀ S := by
  obtain ⟨F₀, F₁, E, E', b, d, -, -, hb, hd, hbE, hdE, -, -⟩ :=
    exists_isRealizedBy_birth_death o₀ o₁
  have hrep : IsMovieRepresentation F₀ [⟨_, F₁⟩] F₀ (E.stack E') :=
    ((isMovieRepresentation_nil F₀ F₁ E).2 ⟨b, by rw [hb]; decide, hbE.isShownBy⟩).append
      ((isMovieRepresentation_nil F₁ F₀ E').2 ⟨d, by rw [hd]; decide, hdE.isShownBy⟩)
  obtain ⟨m, hp, hm⟩ := hrep.exists_represents
  have hstill := represents_isotopy_cylinder F₀
  refine ⟨F₀, F₁, E, E', hrep, ⟨_, hstill.comp hm Nat.one_pos hp⟩,
    fun S => not_isMovieRepresentation_cons_of_empty rfl rfl F₀ _ F₀ S,
    ⟨_, hm.comp hstill hp Nat.one_pos⟩, fun S h => ?_⟩
  obtain ⟨s, S₁, T, -, hk, hs, -⟩ :=
    (isMovieRepresentation_concat_iff F₀ [⟨_, F₁⟩] F₀ F₀ S).1 h
  exact hk (hs.kind_eq_isotopy_of_empty rfl rfl)

end Sphere

section Surface

variable {X Y Z : Σ P : PD, P.Orientation}

/-- Property. The cobordism counts: a cobordism of which a list of frames is a representation
is not empty as soon as the link of a frame between the two ends has a component.  Up to
isotopy the cobordism is cut at that frame, and so it contains a copy of the link of the
frame. -/
theorem IsMovieRepresentation.carrier_nonempty {F₀ : Frame X} {G : Frame Y}
    {J : List (Σ Y : Σ P : PD, P.Orientation, Frame Y)} {F₁ : Frame Z}
    {S : LinkCobordism F₀.link F₁.link} (h : IsMovieRepresentation F₀ (⟨Y, G⟩ :: J) F₁ S)
    (hG : 0 < G.n) : S.carrier.Nonempty := by
  obtain ⟨s, E, S', -, -, -, ψ, -, -, -, him, -⟩ :=
    (isMovieRepresentation_cons F₀ G J F₁ S).1 h
  obtain ⟨ε, hε, htop⟩ := E.top'
  have hx : G.link ⟨0, hG⟩ 0 ∈ G.link.carrier := Set.mem_iUnion.2 ⟨⟨0, hG⟩, 0, rfl⟩
  have hmem : (G.link ⟨0, hG⟩ 0, (1 / 2 : ℝ)) ∈ (E.stack S').carrier := by
    refine Or.inl ⟨le_rfl, ?_⟩
    have h1 := ((htop 1 (by linarith)).1 (G.link ⟨0, hG⟩ 0)).2 hx
    have h2 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
    simpa only [h2] using h1
  rw [← him] at hmem
  obtain ⟨p, hp, -⟩ := hmem
  exact ⟨p, hp⟩

/-- Example and failing example. The sphere and the empty surface.  The flat disc `E` from the
empty link to the round unknot, `x₂ = 0`, `x₀² + x₁² = ρ t` with the profile `ρ` of
`Knot.capProfile`, with the same disc turned upside down, `E'`, stacked on it, is a sphere.  The
three frames of the empty link, of the round unknot and of the empty link are a representation
of this sphere, with its two events; they are not a representation of the product cobordism of
the empty link, which is the empty surface, though it goes between the same two links.  So a
representation is one of a given cobordism: it is not enough that the frames are those of some
cobordism. -/
theorem exists_not_isMovieRepresentation_cylinder (o₀ : (Example.unlink 0).Orientation)
    (o₁ : (Example.unlink 1).Orientation) :
    ∃ (F₀ : Frame ⟨Example.unlink 0, o₀⟩) (F₁ : Frame ⟨Example.unlink 1, o₁⟩)
      (E : LinkCobordism F₀.link F₁.link) (E' : LinkCobordism F₁.link F₀.link),
      (∀ x t, (x, t) ∈ E.carrier ↔ x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 = capProfile t) ∧
        (∀ x t, (x, t) ∈ E'.carrier ↔ x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 = capProfile (1 - t)) ∧
        IsMovieRepresentation F₀ [⟨_, F₁⟩] F₀ (E.stack E') ∧
        (LinkCobordism.cylinder F₀.link).carrier = ∅ ∧
        ¬ IsMovieRepresentation F₀ [⟨_, F₁⟩] F₀ (LinkCobordism.cylinder F₀.link) := by
  obtain ⟨F₀, F₁, E, E', b, d, h0, -, hb, hd, hbE, hdE, hE, hE'⟩ :=
    exists_isRealizedBy_birth_death o₀ o₁
  have hrep : IsMovieRepresentation F₀ [⟨_, F₁⟩] F₀ (E.stack E') :=
    ((isMovieRepresentation_nil F₀ F₁ E).2 ⟨b, by rw [hb]; decide, hbE.isShownBy⟩).append
      ((isMovieRepresentation_nil F₁ F₀ E').2 ⟨d, by rw [hd]; decide, hdE.isShownBy⟩)
  have hempty : (LinkCobordism.cylinder F₀.link).carrier = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun p hp => ?_
    obtain ⟨i, -⟩ := Set.mem_iUnion.1 (show p.1 ∈ F₀.link.carrier from hp)
    have hi := i.2
    omega
  refine ⟨F₀, F₁, E, E', hE, hE', hrep, hempty, fun h => ?_⟩
  have hne := h.carrier_nonempty (F₁.loop ⟨0, Nat.one_pos⟩).1.pos
  rw [hempty] at hne
  exact Set.not_nonempty_empty hne

/-- Failing example. A still frame in the middle is not allowed either.  With the frames of the
round unknot, of the empty link twice and of the round unknot some movie presents a cap, a
product cobordism of the empty link and a cup, stacked; they are a representation of nothing,
for between the two frames of the empty link there is no event. -/
theorem exists_not_isMovieRepresentation_still_middle (o₀ : (Example.unlink 0).Orientation)
    (o₁ : (Example.unlink 1).Orientation) :
    ∃ (F₀ : Frame ⟨Example.unlink 0, o₀⟩) (F₁ : Frame ⟨Example.unlink 1, o₁⟩)
      (E : LinkCobordism F₀.link F₁.link) (E' : LinkCobordism F₁.link F₀.link),
      (∀ x t, (x, t) ∈ E.carrier ↔ x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 = capProfile t) ∧
        (∀ x t, (x, t) ∈ E'.carrier ↔ x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 = capProfile (1 - t)) ∧
        (∃ m : Movie _ _, m.Represents F₁ [⟨_, F₀⟩, ⟨_, F₀⟩] F₁
          (E'.stack ((LinkCobordism.cylinder F₀.link).stack E))) ∧
        ∀ S : LinkCobordism F₁.link F₁.link,
          ¬ IsMovieRepresentation F₁ [⟨_, F₀⟩, ⟨_, F₀⟩] F₁ S := by
  obtain ⟨F₀, F₁, E, E', b, d, -, -, hb, hd, hbE, hdE, hE, hE'⟩ :=
    exists_isRealizedBy_birth_death o₀ o₁
  have hcup : IsMovieRepresentation F₀ [] F₁ E :=
    (isMovieRepresentation_nil F₀ F₁ E).2 ⟨b, by rw [hb]; decide, hbE.isShownBy⟩
  have hcap : IsMovieRepresentation F₁ [] F₀ E' :=
    (isMovieRepresentation_nil F₁ F₀ E').2 ⟨d, by rw [hd]; decide, hdE.isShownBy⟩
  obtain ⟨m, hp, hm⟩ := hcup.exists_represents
  obtain ⟨m', hp', hm'⟩ := hcap.exists_represents
  refine ⟨F₀, F₁, E, E', hE, hE',
    ⟨_, hm'.comp ((represents_isotopy_cylinder F₀).comp hm Nat.one_pos hp) hp'
      (by rw [@Quiver.Path.length_comp _ movieQuiver]; exact Nat.add_pos_right _ hp)⟩,
    fun S h => ?_⟩
  obtain ⟨s, E₁, S', -, -, hrest, -⟩ :=
    (isMovieRepresentation_cons F₁ F₀ [⟨_, F₀⟩] F₁ S).1 h
  exact not_isMovieRepresentation_cons_of_empty rfl rfl F₀ [] F₁ S' hrest

end Surface

section OneEvent

open scoped Manifold ContDiff

variable {X Z : Σ P : PD, P.Orientation}

/-- Property. The image of a link of `ℝ³` with at least two components is not connected: it is
the union of the image of one component and of the images of the others, two closed sets without
a common point. -/
theorem Link.not_isPreconnected_carrier {n : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (hn : 2 ≤ n) :
    ¬ IsPreconnected L.carrier := by
  intro hconn
  have hcompact : ∀ i, IsCompact (Set.range (L i)) := fun i => by
    rw [← (L.periodic i).image_Icc Real.two_pi_pos 0]
    exact isCompact_Icc.image (L.contMDiff i).continuous
  have hA : IsClosed (Set.range (L ⟨0, by omega⟩)) := (hcompact _).isClosed
  have hB : IsClosed (⋃ i : {i : Fin n // i ≠ ⟨0, by omega⟩}, Set.range (L i)) :=
    isClosed_iUnion_of_finite fun i => (hcompact i).isClosed
  have hcover : L.carrier ⊆ Set.range (L ⟨0, by omega⟩) ∪
      ⋃ i : {i : Fin n // i ≠ ⟨0, by omega⟩}, Set.range (L i) := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
    by_cases h : i = ⟨0, by omega⟩
    · exact Or.inl (h ▸ hi)
    · exact Or.inr (Set.mem_iUnion.2 ⟨⟨i, h⟩, hi⟩)
  have h0 : (L.carrier ∩ Set.range (L ⟨0, by omega⟩)).Nonempty :=
    ⟨L ⟨0, by omega⟩ 0, Set.mem_iUnion.2 ⟨_, 0, rfl⟩, 0, rfl⟩
  have h1 : (L.carrier ∩ ⋃ i : {i : Fin n // i ≠ ⟨0, by omega⟩}, Set.range (L i)).Nonempty :=
    ⟨L ⟨1, by omega⟩ 0, Set.mem_iUnion.2 ⟨_, 0, rfl⟩,
      Set.mem_iUnion.2 ⟨⟨⟨1, by omega⟩, by simp [Fin.ext_iff]⟩, 0, rfl⟩⟩
  obtain ⟨x, -, ⟨s, hs⟩, hx⟩ := isPreconnected_closed_iff.1 hconn _ _ hA hB hcover h0 h1
  obtain ⟨⟨i, hi⟩, t, ht⟩ := Set.mem_iUnion.1 hx
  exact hi (L.injective (ht.trans hs.symm)).1

/-- Value. A round circle at a constant height is the image of a circle of the plane. -/
theorem flatCircle_eq_image (c : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    {x : EuclideanSpace ℝ (Fin 3) | x 2 = a ∧ ‖vertProj x - c‖ = b} =
      (fun y : EuclideanSpace ℝ (Fin 2) => (!₂[y 0, y 1, a] : EuclideanSpace ℝ (Fin 3))) ''
        Metric.sphere c b := by
  ext x
  constructor
  · rintro ⟨h2, hn⟩
    refine ⟨vertProj x, mem_sphere_iff_norm.2 hn, ?_⟩
    ext i
    fin_cases i <;> simp [vertProj, h2]
  · rintro ⟨y, hy, rfl⟩
    have hv : vertProj (!₂[y 0, y 1, a] : EuclideanSpace ℝ (Fin 3)) = y := by
      ext i
      fin_cases i <;> simp [vertProj]
    exact ⟨by simp, by rw [hv]; exact mem_sphere_iff_norm.1 hy⟩

/-- Property. A round circle at a constant height is connected, and it has a point. -/
theorem flatCircle_isPreconnected_nonempty (c : EuclideanSpace ℝ (Fin 2)) (a : ℝ) {b : ℝ}
    (hb : 0 ≤ b) :
    IsPreconnected {x : EuclideanSpace ℝ (Fin 3) | x 2 = a ∧ ‖vertProj x - c‖ = b} ∧
      {x : EuclideanSpace ℝ (Fin 3) | x 2 = a ∧ ‖vertProj x - c‖ = b}.Nonempty := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    apply Module.lt_rank_of_lt_finrank
    rw [finrank_euclideanSpace_fin]
    norm_num
  have hcont : Continuous fun y : EuclideanSpace ℝ (Fin 2) =>
      (!₂[y 0, y 1, a] : EuclideanSpace ℝ (Fin 3)) := by
    fun_prop
  rw [flatCircle_eq_image]
  exact ⟨(isPreconnected_sphere hrank c b).image _ hcont.continuousOn,
    (isConnected_sphere hrank c hb).nonempty.image _⟩

/-- Property. The only event that leads out of the empty link is the birth of a circle: if the
code `X` has no component and a cobordism from a frame of `X` to a frame of `Z` shows a step that
is not an isotopy of the plane, then the step is a birth and the code `Z` has one component.  A
Reidemeister move and a saddle need a strand, a death needs a circle, and a birth adds one
circle, not two. -/
theorem MovieStep.IsShownBy.birth_of_empty (hX : X.1.numComponentsB = 0) {F : Frame X}
    {G : Frame Z} {s : MovieStep X Z} {E : LinkCobordism F.link G.link} (hs : s.IsShownBy F G E)
    (hk : s.kind ≠ MoveKind.isotopy) : s.kind = MoveKind.birth ∧ Z.1.numComponentsB = 1 := by
  obtain ⟨F', G', I, T, I', -, hT, -, -⟩ := hs
  have hF : F'.n = 0 := by rw [← F'.numComponents_eq, hX]
  have hFempty : F'.link.carrier = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_
    obtain ⟨i, -⟩ := Set.mem_iUnion.1 hx
    exact absurd i.2 (by omega)
  obtain ⟨-, h2, h3, h4, h5⟩ := isRealizedBy_iff s F' G' T
  rcases moveKind_cases s.kind with hk' | hk' | hk' | hk' | hk'
  · exact absurd hk' hk
  · -- a Reidemeister move changes an arc of a component
    obtain ⟨Φ, e, D, c, r, t₀, -, -, -, -, -, -, hmove, -⟩ := (h2 hk').1 hT
    rcases hmove with ⟨i, -⟩ | ⟨i, -⟩ | ⟨i, -⟩ <;> exact absurd i.2 (by omega)
  · -- a birth adds one round circle
    obtain ⟨c, a, b, hb, hcar, -⟩ := ((h3 hk').1 hT).carrier_eq
    rw [hFempty, Set.empty_union] at hcar
    obtain ⟨hconn, x, hx⟩ := flatCircle_isPreconnected_nonempty c a hb.le
    refine ⟨hk', ?_⟩
    rw [G'.numComponents_eq]
    have h0 : G'.n ≠ 0 := by
      intro h0
      rw [← hcar] at hx
      obtain ⟨i, -⟩ := Set.mem_iUnion.1 hx
      exact absurd i.2 (by omega)
    have h2' : ¬ 2 ≤ G'.n := fun h => Link.not_isPreconnected_carrier G'.link h (hcar ▸ hconn)
    omega
  · -- a death removes a round circle
    obtain ⟨c, a, b, hb, hcar, -⟩ := ((h4 hk').1 hT).carrier_eq
    obtain ⟨-, x, hx⟩ := flatCircle_isPreconnected_nonempty c a hb.le
    have : x ∈ F'.link.carrier := by rw [hcar]; exact Or.inr hx
    rw [hFempty] at this
    exact this.elim
  · -- a saddle joins or cuts strands that are there before it
    obtain ⟨e, h, τ, γ, hτ0, hτ1, -, hin, hlt, hshape, -⟩ := (h5 hk').1 hT
    obtain ⟨ε₀, hε₀, hbot⟩ := T.bottom'
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hq0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
    -- a point of the square on the level at the time `0`
    have hz : ∃ z : EuclideanSpace ℝ (Fin 2), z ∈ unitSquare ∧ z 0 ^ 2 = γ (z 1) 0 := by
      have hthrough : IsThroughProfile (fun q => γ q 0) → ∃ z : EuclideanSpace ℝ (Fin 2),
          z ∈ unitSquare ∧ z 0 ^ 2 = γ (z 1) 0 := fun hp => by
        have hpos : 0 < γ 0 0 := hp 0 hq0
        have hlt1 : γ 0 0 < 1 := hlt 0 h0 0 hq0
        refine ⟨!₂[Real.sqrt (γ 0 0), 0], ⟨?_, by simp⟩, by simp [Real.sq_sqrt hpos.le]⟩
        have : Real.sqrt (γ 0 0) ≤ 1 := Real.sqrt_le_one.2 hlt1.le
        simpa [abs_of_nonneg (Real.sqrt_nonneg _)] using this
      have hcut : IsCutProfile (fun q => γ q 0) → ∃ z : EuclideanSpace ℝ (Fin 2),
          z ∈ unitSquare ∧ z 0 ^ 2 = γ (z 1) 0 := fun hp => by
        obtain ⟨q₁, q₂, hq1, hq, hq2, hγ⟩ := hp
        have hmem : q₁ ∈ Set.Icc (-1 : ℝ) 1 := ⟨hq1.le, by linarith⟩
        refine ⟨!₂[0, q₁], ⟨by simp, by simpa using abs_le.2 hmem⟩, ?_⟩
        have := (hγ q₁ hmem).2.2 (Or.inl rfl)
        simpa using this.symm
      rcases hshape with hA | hB
      · exact hthrough ((hA 0 h0).1 hτ0)
      · exact hcut ((hB 0 h0).1 hτ0)
    obtain ⟨z, hzsq, hzγ⟩ := hz
    set x : EuclideanSpace ℝ (Fin 3) := !₂[e z 0, e z 1, h] with hx
    have hvx : vertProj x = e z := by
      ext i
      fin_cases i <;> simp [vertProj, hx]
    have hxc : x ∈ vertCylinder (e '' unitSquare) := by
      show vertProj x ∈ e '' unitSquare
      rw [hvx]
      exact Set.mem_image_of_mem _ hzsq
    have hx0 : (x, (0 : ℝ)) ∈ T.carrier :=
      (hin 0 h0 x hxc).2 ⟨by simp [hx], z, hvx.symm, hzγ⟩
    have := ((hbot 0 hε₀).1 x).1 hx0
    rw [hFempty] at this
    exact this.elim

/-- Failing example. Two frames with no frame between them, the first of the empty link and the
second of a link that has not exactly one component, are a representation of no cobordism: one
event out of the empty link is the birth of one circle.  So the Hopf link and a pair of circles
do not arise from nothing in one event, whatever the surface. -/
theorem not_isMovieRepresentation_nil_of_numComponents (hX : X.1.numComponentsB = 0)
    (hZ : Z.1.numComponentsB ≠ 1) (F₀ : Frame X) (F₁ : Frame Z)
    (S : LinkCobordism F₀.link F₁.link) : ¬ IsMovieRepresentation F₀ [] F₁ S := by
  intro h
  obtain ⟨s, hk, hs⟩ := (isMovieRepresentation_nil F₀ F₁ S).1 h
  exact hZ (hs.birth_of_empty hX hk).2

/-- Failing example. Two circles and the Hopf link do not come out of nothing in one event, and
do not vanish in one.  A frame of the empty link and a frame of the code with two free loops, or
of the code of the Hopf link, with no frame between them, are a representation of no cobordism,
in either order. -/
theorem not_isMovieRepresentation_nil_two_components (o₀ : (Example.unlink 0).Orientation)
    (o₂ : (Example.unlink 2).Orientation) (o : Example.hopf.Orientation)
    (F₀ : Frame ⟨Example.unlink 0, o₀⟩) (G : Frame ⟨Example.unlink 2, o₂⟩)
    (H : Frame ⟨Example.hopf, o⟩) :
    (∀ S : LinkCobordism F₀.link G.link, ¬ IsMovieRepresentation F₀ [] G S) ∧
      (∀ S : LinkCobordism G.link F₀.link, ¬ IsMovieRepresentation G [] F₀ S) ∧
      (∀ S : LinkCobordism F₀.link H.link, ¬ IsMovieRepresentation F₀ [] H S) ∧
      ∀ S : LinkCobordism H.link F₀.link, ¬ IsMovieRepresentation H [] F₀ S := by
  have h0 : (Example.unlink 0).numComponentsB = 0 := by decide
  have h2 : (Example.unlink 2).numComponentsB ≠ 1 := by decide
  have hh : Example.hopf.numComponentsB ≠ 1 := by decide
  exact ⟨fun S => not_isMovieRepresentation_nil_of_numComponents (X := ⟨_, o₀⟩) (Z := ⟨_, o₂⟩)
      h0 h2 F₀ G S,
    fun S h => not_isMovieRepresentation_nil_of_numComponents (X := ⟨_, o₀⟩) (Z := ⟨_, o₂⟩)
      h0 h2 F₀ G _ h.reverse,
    fun S => not_isMovieRepresentation_nil_of_numComponents (X := ⟨_, o₀⟩) (Z := ⟨_, o⟩)
      h0 hh F₀ H S,
    fun S h => not_isMovieRepresentation_nil_of_numComponents (X := ⟨_, o₀⟩) (Z := ⟨_, o⟩)
      h0 hh F₀ H _ h.reverse⟩

/-- Example and failing example. The middle frame of the sphere cannot be left out.  The flat
disc `E` from the empty link to the round unknot, `x₂ = 0`, `x₀² + x₁² = ρ t` with the profile
`ρ` of `Knot.capProfile`, with the same disc turned upside down, `E'`, stacked on it, is a
sphere.  The three frames of the empty link, of the round unknot and of the empty link are a
representation of this sphere; the two frames of the empty link alone are not.  The sphere has
two events, a birth and a death, and the surface between two consecutive frames of a
representation makes one. -/
theorem exists_not_isMovieRepresentation_sphere_ends (o₀ : (Example.unlink 0).Orientation)
    (o₁ : (Example.unlink 1).Orientation) :
    ∃ (F₀ : Frame ⟨Example.unlink 0, o₀⟩) (F₁ : Frame ⟨Example.unlink 1, o₁⟩)
      (E : LinkCobordism F₀.link F₁.link) (E' : LinkCobordism F₁.link F₀.link),
      (∀ x t, (x, t) ∈ E.carrier ↔ x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 = capProfile t) ∧
        (∀ x t, (x, t) ∈ E'.carrier ↔ x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 = capProfile (1 - t)) ∧
        IsMovieRepresentation F₀ [⟨_, F₁⟩] F₀ (E.stack E') ∧
        ¬ IsMovieRepresentation F₀ [] F₀ (E.stack E') := by
  obtain ⟨F₀, F₁, E, E', b, d, -, -, hb, hd, hbE, hdE, hE, hE'⟩ :=
    exists_isRealizedBy_birth_death o₀ o₁
  have h0 : (Example.unlink 0).numComponentsB = 0 := by decide
  have h1 : (Example.unlink 0).numComponentsB ≠ 1 := by decide
  exact ⟨F₀, F₁, E, E', hE, hE',
    ((isMovieRepresentation_nil F₀ F₁ E).2 ⟨b, by rw [hb]; decide, hbE.isShownBy⟩).append
      ((isMovieRepresentation_nil F₁ F₀ E').2 ⟨d, by rw [hd]; decide, hdE.isShownBy⟩),
    not_isMovieRepresentation_nil_of_numComponents (X := ⟨_, o₀⟩) (Z := ⟨_, o₀⟩) h0 h1 F₀ F₀ _⟩

/-- Value. The crossings of the diagram of a frame are read off the link: they are the points of
the plane over which the link has two different points. -/
theorem Frame.mem_crossings_iff (F : Frame X) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ F.diagram.crossings ↔
      ∃ x ∈ F.link.carrier, ∃ y ∈ F.link.carrier, x ≠ y ∧ vertProj x = p ∧ vertProj y = p := by
  constructor
  · rintro ⟨i, j, s, t, hs, ht, hne⟩
    rw [F.isProjectionOf.1] at hs ht
    refine ⟨F.link i s, Set.mem_iUnion.2 ⟨i, s, rfl⟩, F.link j t, Set.mem_iUnion.2 ⟨j, t, rfl⟩,
      fun h => hne (F.link.injective h), hs, ht⟩
  · rintro ⟨x, hx, y, hy, hne, hxp, hyp⟩
    obtain ⟨i, s, rfl⟩ := Set.mem_iUnion.1 hx
    obtain ⟨j, t, rfl⟩ := Set.mem_iUnion.1 hy
    refine ⟨i, j, s, t, by rw [F.isProjectionOf.1]; exact hxp,
      by rw [F.isProjectionOf.1]; exact hyp, ?_⟩
    rintro ⟨rfl, k, hk⟩
    apply hne
    have : s = t + k * (2 * Real.pi) := by linarith
    rw [this]
    exact (F.link.periodic i).int_mul k t

/-- Property. A flat change of a link keeps the crossings of its diagram.  If a cobordism between
two frames is the product of the first link with the interval outside the vertical cylinder over
a set `U` of the plane, and lies at a constant height inside that cylinder, then the diagrams of
the two frames have the same crossings: over `U` neither link has two points on a vertical
line, and away from `U` the two links are the same. -/
theorem Frame.crossings_eq_of_flat {F : Frame X} {G : Frame Z} {E : LinkCobordism F.link G.link}
    (U : Set (EuclideanSpace ℝ (Fin 2))) (h : ℝ) (P : EuclideanSpace ℝ (Fin 3) → ℝ → Prop)
    (hout : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, x ∉ vertCylinder U →
      ((x, t) ∈ E.carrier ↔ x ∈ F.link.carrier))
    (hin : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, x ∈ vertCylinder U →
      ((x, t) ∈ E.carrier ↔ x 2 = h ∧ P x t)) :
    G.diagram.crossings = F.diagram.crossings := by
  obtain ⟨ε₀, hε₀, hbot⟩ := E.bottom'
  obtain ⟨ε₁, hε₁, htop⟩ := E.top'
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hF : ∀ x, (x, (0 : ℝ)) ∈ E.carrier ↔ x ∈ F.link.carrier := (hbot 0 hε₀).1
  have hG : ∀ x, (x, (1 : ℝ)) ∈ E.carrier ↔ x ∈ G.link.carrier := (htop 1 (by linarith)).1
  -- away from the cylinder the two links are the same
  have hsame : ∀ x, x ∉ vertCylinder U → (x ∈ G.link.carrier ↔ x ∈ F.link.carrier) := by
    intro x hx
    rw [← hG x, hout 1 h1 x hx]
  -- inside the cylinder both lie at the height `h`
  have hFh : ∀ x ∈ F.link.carrier, x ∈ vertCylinder U → x 2 = h := fun x hx hxc =>
    ((hin 0 h0 x hxc).1 ((hF x).2 hx)).1
  have hGh : ∀ x ∈ G.link.carrier, x ∈ vertCylinder U → x 2 = h := fun x hx hxc =>
    ((hin 1 h1 x hxc).1 ((hG x).2 hx)).1
  -- two points on a vertical line at the same height are equal
  have heq : ∀ x y : EuclideanSpace ℝ (Fin 3), vertProj x = vertProj y → x 2 = y 2 → x = y := by
    intro x y hv h2
    have h0' := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => (v : Fin 2 → ℝ)) hv) 0
    have h1' := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => (v : Fin 2 → ℝ)) hv) 1
    ext i
    fin_cases i
    · simpa [vertProj] using h0'
    · simpa [vertProj] using h1'
    · exact h2
  ext p
  rw [G.mem_crossings_iff, F.mem_crossings_iff]
  by_cases hp : p ∈ U
  · constructor
    · rintro ⟨x, hx, y, hy, hne, hxp, hyp⟩
      have hxc : x ∈ vertCylinder U := by show vertProj x ∈ U; rw [hxp]; exact hp
      have hyc : y ∈ vertCylinder U := by show vertProj y ∈ U; rw [hyp]; exact hp
      exact absurd (heq x y (hxp.trans hyp.symm) ((hGh x hx hxc).trans (hGh y hy hyc).symm)) hne
    · rintro ⟨x, hx, y, hy, hne, hxp, hyp⟩
      have hxc : x ∈ vertCylinder U := by show vertProj x ∈ U; rw [hxp]; exact hp
      have hyc : y ∈ vertCylinder U := by show vertProj y ∈ U; rw [hyp]; exact hp
      exact absurd (heq x y (hxp.trans hyp.symm) ((hFh x hx hxc).trans (hFh y hy hyc).symm)) hne
  · constructor
    · rintro ⟨x, hx, y, hy, hne, hxp, hyp⟩
      have hxc : x ∉ vertCylinder U := fun hc => hp (hxp ▸ hc)
      have hyc : y ∉ vertCylinder U := fun hc => hp (hyp ▸ hc)
      exact ⟨x, (hsame x hxc).1 hx, y, (hsame y hyc).1 hy, hne, hxp, hyp⟩
    · rintro ⟨x, hx, y, hy, hne, hxp, hyp⟩
      have hxc : x ∉ vertCylinder U := fun hc => hp (hxp ▸ hc)
      have hyc : y ∉ vertCylinder U := fun hc => hp (hyp ▸ hc)
      exact ⟨x, (hsame x hxc).2 hx, y, (hsame y hyc).2 hy, hne, hxp, hyp⟩

/-- Value. The code of a frame has as many crossings as the diagram of the frame. -/
theorem Frame.numCrossings_eq (F : Frame X) : X.1.numCrossings = F.diagram.crossingNumber :=
  PD.PresentsSanity.numCrossings_eq_crossingNumber X.1 X.2 F.diagram ⟨F.comp, F.par, F.isMarking⟩

/-- Property. One event changes the number of crossings by at most two.  If a cobordism from a
frame of the code `X` to a frame of the code `Z` shows a step that is not an isotopy of the
plane, then the numbers of crossings of `X` and of `Z` differ by at most two: a Reidemeister
move adds or removes one or two crossings or none, and a birth, a death and a saddle, which are
flat, keep the crossings. -/
theorem MovieStep.IsShownBy.numCrossings_le {F : Frame X} {G : Frame Z} {s : MovieStep X Z}
    {E : LinkCobordism F.link G.link} (hs : s.IsShownBy F G E)
    (hk : s.kind ≠ MoveKind.isotopy) :
    Z.1.numCrossings ≤ X.1.numCrossings + 2 ∧ X.1.numCrossings ≤ Z.1.numCrossings + 2 := by
  obtain ⟨F', G', I, T, I', -, hT, -, -⟩ := hs
  obtain ⟨-, h2, h3, h4, h5⟩ := isRealizedBy_iff s F' G' T
  have hflat : G'.diagram.crossings = F'.diagram.crossings →
      Z.1.numCrossings ≤ X.1.numCrossings + 2 ∧ X.1.numCrossings ≤ Z.1.numCrossings + 2 := by
    intro hc
    rw [F'.numCrossings_eq, G'.numCrossings_eq, PlaneDiagram.crossingNumber,
      PlaneDiagram.crossingNumber, hc]
    omega
  rcases moveKind_cases s.kind with hk' | hk' | hk' | hk' | hk'
  · exact absurd hk' hk
  · exact (PD.Reidemeister.isReidemeisterMove_counts ((h2 hk').1 hT).isReidemeisterMove).2
  · obtain ⟨c, r, h, τ, ρ, -, -, -, hout, hin, -⟩ := (h3 hk').1 hT
    exact hflat (Frame.crossings_eq_of_flat _ h _ hout hin)
  · obtain ⟨c, r, h, τ, ρ, -, -, -, hout, hin, -⟩ := (h4 hk').1 hT
    exact hflat (Frame.crossings_eq_of_flat _ h _ hout hin)
  · obtain ⟨e, h, τ, γ, -, -, hout, hin, -⟩ := (h5 hk').1 hT
    exact hflat (Frame.crossings_eq_of_flat _ h _ hout hin)

/-- Failing example. Two frames with no frame between them whose codes differ by three
crossings or more are a representation of no cobordism: one event changes the number of
crossings by at most two. -/
theorem not_isMovieRepresentation_nil_of_numCrossings
    (hXZ : X.1.numCrossings + 2 < Z.1.numCrossings ∨ Z.1.numCrossings + 2 < X.1.numCrossings)
    (F₀ : Frame X) (F₁ : Frame Z) (S : LinkCobordism F₀.link F₁.link) :
    ¬ IsMovieRepresentation F₀ [] F₁ S := by
  intro h
  obtain ⟨s, hk, hs⟩ := (isMovieRepresentation_nil F₀ F₁ S).1 h
  have := hs.numCrossings_le hk
  omega

/-- Failing example. The round circle and the trefoil.  The curve
`t ↦ ((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t)`, with three crossings, is the diagram of a
frame that shows the code of the left trefoil.  No frame of the code with one free loop, such as
the round circle, and that frame are a representation of a cobordism when no frame is put
between them, in either order: the surface between two consecutive frames makes one event, and
three crossings do not come or go in one event. -/
theorem exists_not_isMovieRepresentation_trefoil (o : (Example.unlink 1).Orientation) :
    ∃ (G : Frame ⟨Example.trefoilLeft, Example.trefoilLeftOrientation⟩) (D : PlaneDiagram 1),
      HEq G.diagram D ∧
        (∀ t, D 0 t = !₂[(2 + Real.cos (3 * t)) * Real.cos (2 * t),
          (2 + Real.cos (3 * t)) * Real.sin (2 * t)]) ∧
        D.crossingNumber = 3 ∧
        ∀ F : Frame ⟨Example.unlink 1, o⟩,
          (∀ S : LinkCobordism F.link G.link, ¬ IsMovieRepresentation F [] G S) ∧
            ∀ S : LinkCobordism G.link F.link, ¬ IsMovieRepresentation G [] F S := by
  obtain ⟨D, hD, -, hpres, -, hc, -⟩ := PD.PresentsSanity.presents_trefoilLeft_curve
  obtain ⟨G, -, hG⟩ := exists_frame_of_presents
    ⟨Example.trefoilLeft, Example.trefoilLeftOrientation⟩ D hpres
  have h3 : (Example.unlink 1).numCrossings + 2 < Example.trefoilLeft.numCrossings := by decide
  exact ⟨G, D, hG, hD, hc, fun F =>
    ⟨fun S => not_isMovieRepresentation_nil_of_numCrossings (Or.inl h3) F G S,
      fun S => not_isMovieRepresentation_nil_of_numCrossings (Or.inr h3) G F S⟩⟩

end OneEvent

end Knot
