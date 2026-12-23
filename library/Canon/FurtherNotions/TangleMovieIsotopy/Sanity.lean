/-
Tests for isotopic cobordisms between tangles.
-/
import Canon.BarNatan.TangleIsotopy.Sanity
import Canon.Lemmas.Knot.Cobordism.Examples
import Canon.Lemmas.FurtherNotions.TangleMovieIsotopy.DelayedSphere
import Canon.Lemmas.FurtherNotions.TangleMovieIsotopy.Relabelled

/-!
# Tests for isotopic cobordisms between tangles

* Isotopies over a region: over the whole plane they are the isotopies relative to the boundary, and
  they leave everything elsewhere at rest.
* Discs: there is one around every set of crossings, and it tells which ones these are, in the first
  diagram of a movie and in the last one.
* Movies of tangle diagrams: the movie without steps, and a record that gets other names and the old ones
  again.  A sphere may be turned over, so that its circle runs the other way round, and beside a strand it
  may wait until another circle is born.  Circles that change places, and a sphere, are not the same
  cobordism as the product.
* Movies that present isotopic cobordisms between tangles have the same degree, and they present isotopic
  link cobordisms inside every link diagram.
-/

namespace FurtherNotions.TangleMovieIsotopySanity

open BarNatan Knot Set
open scoped Manifold ContDiff

/-! ### Isotopies over a region -/

section Over

variable {n₀ n₁ n : ℕ} {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}

/-- **Over the whole plane** the isotopies are those relative to the boundary. -/
theorem isotopicOver_univ (S S' : LinkCobordism L₀ L₁) :
    IsotopicOver univ S S' ↔ S.IsotopicB S' := by
  refine ⟨IsotopicOver.isotopicB, ?_⟩
  rintro ⟨ψ, h₁, h₂, h₃, h₄⟩
  refine ⟨fun x hx => (hx trivial).elim, ψ, h₁, h₂, fun u p hp => h₃ u p ?_, h₄⟩
  by_contra h
  rw [not_or, not_le, not_le] at h
  exact hp ⟨trivial, h⟩

/-- **Nothing moves elsewhere**: both cobordisms are products outside the cylinder over the region. -/
theorem mem_iff_of_isotopicOver {D : Set (EuclideanSpace ℝ (Fin 2))} {S S' : LinkCobordism L₀ L₁}
    (h : IsotopicOver D S S') {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∉ vertCylinder D) (t : ℝ) :
    ((x, t) ∈ S.carrier ↔ x ∈ L₀.carrier) ∧ ((x, t) ∈ S'.carrier ↔ x ∈ L₀.carrier) :=
  ⟨h.1 x hx t, h.mem_iff hx t⟩

/-- **An isotopy that moves something elsewhere** is none over the region: the product of a link with the
times, pushed sideways at the middle times, is isotopic to the product, but not over the empty region. -/
theorem not_isotopicOver_shearedCylinder
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (n + 1))
    {e : EuclideanSpace ℝ (Fin 3)} (he : e ≠ 0) :
    (LinkCobordism.cylinder L).IsotopicB (shearedCylinder L e) ∧
      ¬ IsotopicOver ∅ (LinkCobordism.cylinder L) (shearedCylinder L e) := by
  refine ⟨isotopic_cylinder_shearedCylinder L e, fun h => shearedCylinder_carrier_ne L he ?_⟩
  ext ⟨x, t⟩
  exact (h.1 x (notMem_empty _) t).trans (h.mem_iff (notMem_empty _) t).symm

end Over

/-! ### Discs -/

section Disc

variable {X : OrientedTangleDiagram []} (F : Frame X.toCode) (P : Set (Fin X.numCrossings))

/-- **Every set of crossings** of a link diagram has a disc around it. -/
theorem exists_isDiscAround : ∃ D, IsDiscAround F P D :=
  FurtherNotions.exists_isDiscAround F P

variable {F P}

/-- **A disc tells which crossings it contains.** -/
theorem eq_of_isDiscAround {Q : Set (Fin X.numCrossings)} {D : Set (EuclideanSpace ℝ (Fin 2))}
    (h : IsDiscAround F P D) (h' : IsDiscAround F Q D) : P = Q :=
  Set.ext fun c => (h.2 c).symm.trans (h'.2 c)

/-- **A disc is neither empty nor the whole plane.** -/
theorem ne_of_isDiscAround {D : Set (EuclideanSpace ℝ (Fin 2))} (h : IsDiscAround F P D) :
    IsCompact D ∧ D.Nonempty ∧ D ≠ univ := by
  obtain ⟨⟨g, rfl⟩, -⟩ := h
  have hc : IsCompact (g '' Metric.closedBall 0 1) :=
    (isCompact_closedBall _ _).image g.continuous
  exact ⟨hc, (Metric.nonempty_closedBall.2 zero_le_one).image _,
    fun h => noncompact_univ (EuclideanSpace ℝ (Fin 2)) (h ▸ hc)⟩

end Disc

/-- **The disc contains the crossings that are named, before and after.**  Nothing moves in the movie
without steps, so it is isotopic to itself over a disc around the crossings in `P` of the first diagram
and those in `Q` of the last one exactly if these are the same crossings. -/
theorem areIsotopicOver_nil_iff {X : OrientedTangleDiagram []} {P Q : Set (Fin X.numCrossings)} :
    AreIsotopicOver P Q (.nil X) (.nil X) ↔ P = Q := by
  constructor
  · rintro ⟨N, -, D, F₀, F₁, S, -, J, -, hN, -, h₀, h₁, -, -, hS, -⟩
    rcases N with _ | ⟨N, σ⟩
    · obtain ⟨-, rfl, -⟩ := (isMovieOf_nil _ _ _ _).1 hS
      exact eq_of_isDiscAround h₀ h₁
    · exact nomatch hN
  · rintro rfl
    exact areIsotopicOver_nil .nil (fun _ => rfl) (fun _ => rfl) P

/-- **The inner crossings** of a composite diagram are those of the tangle diagram in the free hole. -/
theorem card_innerCrossings {s s' : List Bool} (E : TangleContext s s') (X : OrientedTangleDiagram s) :
    Nat.card (innerCrossings E X) = X.numCrossings := by
  let f : Fin X.numCrossings → Fin (E.fill X).numCrossings := fun c =>
    finSigmaFinEquiv (n := fun i => (withActive X E.piece i).numCrossings) ⟨0, c⟩
  have hf : Function.Injective f := fun c c' h =>
    eq_of_heq (Sigma.mk.inj (finSigmaFinEquiv.injective h)).2
  have hr : innerCrossings E X = range f := by
    ext c
    obtain ⟨⟨i, c⟩, rfl⟩ := finSigmaFinEquiv.surjective c
    refine ⟨fun h => ?_, ?_⟩
    · obtain rfl : i = 0 := (congrArg Sigma.fst (Equiv.symm_apply_apply _ _)).symm.trans h
      exact ⟨c, rfl⟩
    · rintro ⟨c', h⟩
      exact congrArg Sigma.fst ((Equiv.symm_apply_apply _ _).trans (finSigmaFinEquiv.injective h).symm)
  rw [hr, Nat.card_range_of_injective hf, Nat.card_fin]

/-! ### Movies of tangle diagrams -/

section Tangles

open TangleMovie (nil)

variable {s : List Bool} {X Y : OrientedTangleDiagram s}

/-- Isotopies can be run backwards. -/
theorem presentIsotopic_symm {m m' : TangleMovie X Y} (h : PresentIsotopic m m') :
    PresentIsotopic m' m := fun E M M' hM hM' => by
  obtain ⟨N, N', D, F₀, F₁, S, S', J, J', h₁, h₂, h₃, h₄, hX, hY, hN, hJ, hN', hJ', hS⟩ :=
    h E M' M hM' hM
  exact ⟨N', N, D, F₀, F₁, S', S, J', J, h₂, h₁, h₃, h₄, hX, hY, hN', hJ', hN, hJ, hS.symm⟩

/-- **A record that gets other names and then the old ones again** presents the same cobordism between
tangles as the movie without steps, the product, whatever the ends of the tangle diagram are. -/
theorem presentIsotopic_relabel_symm {e : Fin X.numCrossings ≃ Fin Y.numCrossings}
    {r : Fin X.numCrossings → Fin 4} {π : Fin X.arcs.loops ≃ Fin Y.arcs.loops}
    (h : X.IsRelabelling Y e r π) :
    PresentIsotopic (((nil X).snoc (.relabel e r π h)).snoc (.relabel _ _ _ h.symm)) (nil X) :=
  fun E M M' hM hM' => by
    cases hM'
    obtain ⟨f, π', hf, h₁, h₂⟩ := E.exists_renames_relabel_symm h hM
    exact areIsotopicOver_nil hf h₁ h₂ _

/-- The movie without steps presents the product of a tangle with the times. -/
theorem presentIsotopic_nil (X : OrientedTangleDiagram s) : PresentIsotopic (nil X) (nil X) :=
  fun E M M' hM hM' => by
    cases hM
    cases hM'
    exact areIsotopicOver_nil .nil (fun _ => rfl) (fun _ => rfl) _

/-- A circle that runs counterclockwise is not one that runs clockwise, whatever the names. -/
theorem not_iso_islandCircle :
    ¬ (MovieSanity.islandCircle true).frame.Iso (MovieSanity.islandCircle false).frame := by
  rintro ⟨e, r, π, eR, -, -, -, -, hb, -, hl⟩
  have h1 : ∀ l, (MovieSanity.islandCircle true).frame.left l ≠
    (MovieSanity.islandCircle true).frame.base none := by decide +kernel
  have h2 : ∀ l, (MovieSanity.islandCircle false).frame.left l =
    (MovieSanity.islandCircle false).frame.base none := by decide +kernel
  have l : Fin (MovieSanity.islandCircle true).frame.arcs.loops := ⟨0, by decide +kernel⟩
  exact h1 l (eR.injective ((hl l).symm.trans ((h2 _).trans hb)))

/-- **A sphere may be turned over.**  A circle that runs counterclockwise is born and dies in the first
movie, and one that runs clockwise in the second.  The two movies show different diagrams, but half a turn
of space takes the one sphere to the other, beside whatever else there is in the link diagram. -/
theorem presentIsotopic_sphere :
    PresentIsotopic (MovieSanity.sphere true).toTangle (MovieSanity.sphere false).toTangle :=
  presentIsotopic_of_interaction (X := MovieSanity.islandEmpty.frame)
    (X₁ := (MovieSanity.islandCircle true).frame) (X₂ := (MovieSanity.islandCircle false).frame)
    (by decide +kernel)
    (t₁ := (MovieSanity.birthStep true).toTangle) (t₁' := (MovieSanity.deathStep true).toTangle)
    (t₂ := (MovieSanity.birthStep false).toTangle) (t₂' := (MovieSanity.deathStep false).toTangle)
    rfl rfl rfl rfl

/-- **Inside every link diagram**, movies that present isotopic cobordisms between tangles present
isotopic link cobordisms. -/
theorem areIsotopic_of_presentIsotopic {m m' : TangleMovie X Y} (h : PresentIsotopic m m')
    (E : TangleContext s []) {M M' : TangleMovie (E.fill X) (E.fill Y)} (hM : E.IsPlaced m M)
    (hM' : E.IsPlaced m' M') : M.AreIsotopic M' := by
  obtain ⟨N, N', D, F₀, F₁, S, S', J, J', rfl, rfl, -, -, hX, hY, hN, hJ, hN', hJ', hS⟩ :=
    h E M M' hM hM'
  exact .mk (represents_iff_isMovieOf.2 ⟨S, FurtherTheory.isotopicB_self S, hN⟩)
    (represents_iff_isMovieOf.2 ⟨S', FurtherTheory.isotopicB_self S', hN'⟩) hS.isotopicB hX hY hJ hJ'

/-- **Circles that change places** in a tangle diagram do not present the same cobordism as the movie
without steps. -/
theorem not_presentIsotopic_swap {e : Fin X.numCrossings ≃ Fin X.numCrossings}
    {r : Fin X.numCrossings → Fin 4} {π : Fin X.arcs.loops ≃ Fin X.arcs.loops}
    (h : X.IsRelabelling X e r π) (hπ : π ≠ Equiv.refl _) :
    ¬ PresentIsotopic ((nil X).snoc (.relabel e r π h)) (nil X) := fun hi => by
  obtain ⟨E⟩ := TangleIsotopySanity.nonempty_context X
  obtain ⟨M, hM, -⟩ := TangleIsotopySanity.exists_isPlaced E ((nil X).snoc (.relabel e r π h))
  exact TangleIsotopySanity.not_areIsotopic_of_isPlaced E h hπ hM (.nil X)
    (areIsotopic_of_presentIsotopic hi E hM (.nil X))

/-- The movie `M` of link diagrams is the movie of a surface without points. -/
def IsMovieOfEmpty {X Y : OrientedTangleDiagram []} (M : TangleMovie X Y) : Prop :=
  ∃ (N : BarNatan.Movie X Y) (F₀ : Frame X.toCode) (J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Frame Z))
    (F₁ : Frame Y.toCode) (S : LinkCobordism F₀.link F₁.link),
    N.toTangle = M ∧ IsMovieOf N.toKnot F₀ J F₁ S ∧ S.carrier = ∅

/-- A surface without points begins at the empty link. -/
theorem eq_zero_of_carrier_eq_empty {n₀ n₁ : ℕ}
    {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
    {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
    {S : LinkCobordism L₀ L₁} (h : S.carrier = ∅) : n₀ = 0 := by
  by_contra hn
  obtain ⟨ε, hε, hbot⟩ := S.bottom'
  have h1 := ((hbot 0 hε).1 (L₀ ⟨0, Nat.pos_of_ne_zero hn⟩ 0)).2 (mem_iUnion.2 ⟨_, 0, rfl⟩)
  rw [h] at h1
  exact h1

/-- The frames of a surface without points are empty. -/
theorem IsMovieOfEmpty.of_snoc {X Y Z : OrientedTangleDiagram []} {M : TangleMovie X Y}
    {t : TangleStep Y Z} (h : IsMovieOfEmpty (M.snoc t)) :
    Y.arcs.loops = 0 ∧ IsMovieOfEmpty M := by
  obtain ⟨N, F₀, J, F₁, S, hN, hS, h0⟩ := h
  rcases N with _ | ⟨N, σ⟩
  · exact nomatch hN
  rcases N with _ | ⟨N, σ'⟩
  · obtain ⟨rfl, hN⟩ := Quiver.Path.cons.inj hN
    have hn := eq_zero_of_carrier_eq_empty h0
    refine ⟨(F₀.code_eq_zero hn).2, .nil _, F₀, [], F₀, .cylinder _, eq_of_heq hN.1,
      (isMovieOf_nil F₀ F₀ [] _).2 ⟨rfl, rfl, rfl⟩, eq_empty_of_forall_notMem fun p hp => ?_⟩
    obtain ⟨i, -⟩ := mem_iUnion.1 hp
    exact (Fin.cast hn i).elim0
  · obtain ⟨rfl, hN⟩ := Quiver.Path.cons.inj hN
    obtain ⟨J', G, S₁, E, -, h₁, -, rfl⟩ := (isMovieOf_snoc_snoc _ _ _ _ _ _ _).1 hS
    have hn : G.n = 0 := by
      by_contra hG
      obtain ⟨p, hp⟩ := S₁.nonempty_carrier_stack E hG
      rw [h0] at hp
      exact hp
    refine ⟨(G.code_eq_zero hn).2, _, F₀, J', G, S₁, eq_of_heq hN.1, h₁,
      eq_empty_of_forall_notMem fun ⟨x, t⟩ hp => ?_⟩
    rcases le_or_gt t 1 with ht | ht
    · have h2 : (x, t / 2) ∈ (S₁.stack E).carrier :=
        .inl ⟨by show t / 2 ≤ 1 / 2; linarith, by show (x, 2 * (t / 2)) ∈ _; rwa [mul_div_cancel₀ _ two_ne_zero]⟩
      rw [h0] at h2
      exact h2
    · obtain ⟨ε, hε, htop⟩ := S₁.top'
      obtain ⟨i, -⟩ := mem_iUnion.1 (((htop t (by linarith)).1 x).1 hp)
      exact (Fin.cast hn i).elim0

/-- **A sphere** is not the same cobordism as the product. -/
theorem not_presentIsotopic_sphere (b : Bool) :
    ¬ PresentIsotopic (MovieSanity.sphere b).toTangle (nil MovieSanity.islandEmpty.frame) := fun h => by
  obtain ⟨E, -, hE⟩ := TangleIsotopySanity.exists_iso_fill []
  obtain ⟨M, hM, -⟩ := TangleIsotopySanity.exists_isPlaced E (MovieSanity.sphere b).toTangle
  obtain ⟨N, N', D, F₀, F₁, S, S', J, J', h₁, h₂, -, -, -, -, hN, -, hN', -, hS⟩ := h E M _ hM (.nil _)
  have hloops : ∀ X : OrientedTangleDiagram [], (E.fill X).numCrossings = X.numCrossings ∧
      (E.fill X).arcs.loops = X.arcs.loops := fun X => by
    obtain ⟨e, -, l, -⟩ := hE X
    exact ⟨(Fin.equiv_iff_eq.1 ⟨e⟩).symm, (Fin.equiv_iff_eq.1 ⟨l⟩).symm⟩
  have hS' : S'.carrier = ∅ := by
    rcases N' with _ | ⟨N', σ⟩
    · obtain ⟨-, rfl, rfl⟩ := (isMovieOf_nil _ _ _ _).1 hN'
      refine eq_empty_of_forall_notMem fun p hp => ?_
      obtain ⟨i, -⟩ := mem_iUnion.1 hp
      exact (Fin.cast (F₀.n_eq_zero ((hloops _).1.trans (by decide +kernel))
        ((hloops _).2.trans (by decide +kernel))) i).elim0
    · exact nomatch h₂
  have hM0 : IsMovieOfEmpty M := by
    obtain ⟨ψ, -, -, -, hψ, -⟩ := hS.isotopicB
    exact ⟨N, F₀, J, F₁, S, h₁, hN, image_eq_empty.1 (hψ.trans hS')⟩
  cases hM with
  | snoc hM₁ t ρ τ ρ' hρ hτ hρ' hK =>
    have h1 := (hloops _).2.symm.trans hM0.of_snoc.2.of_snoc.2.of_snoc.1
    have h2 := congrArg (fun d => d.2.2.length) (MovieSanity.loopData_examples b).2.1
    exact one_ne_zero ((h2.symm.trans List.length_ofFn).trans h1)

end Tangles

/-! ### Circles beside a strand -/

section Strand

open MovieSanity (empty circle numberingOfList)

/-- Records without crossings are equal as soon as their numbers are. -/
theorem eq_of_numCrossings_eq_zero {s : List Bool} {X Y : OrientedTangleDiagram s}
    (hX : X.numCrossings = 0) (hY : Y.numCrossings = 0) (hl : X.arcs.loops = Y.arcs.loops)
    (hm : X.regions = Y.regions)
    (hp : ∀ q q', X.arcs.pair (.inl q) = .inl q' → Y.arcs.pair (.inl q) = .inl q')
    (hr : ∀ q, (X.region (.inl q) : ℕ) = Y.region (.inl q)) (hb : (X.base none : ℕ) = Y.base none)
    (h : ∀ (l : Fin X.arcs.loops) (l' : Fin Y.arcs.loops), (l : ℕ) = l' →
      (X.sides l).map Fin.val = (Y.sides l').map Fin.val ∧ (X.left l : ℕ) = Y.left l') : X = Y := by
  obtain ⟨⟨n, ⟨pair, _, _, k⟩, odd, m, region, base, sides, _⟩, start, _, _, hs, left, _⟩ := X
  obtain ⟨⟨n', ⟨pair', _, _, k'⟩, odd', m', region', base', sides', _⟩, start', _, _, hs', left',
    _⟩ := Y
  obtain rfl : n = 0 := hX
  obtain rfl : n' = 0 := hY
  obtain rfl : k = k' := hl
  obtain rfl : m = m' := hm
  obtain rfl : pair = pair' := by
    funext x
    rcases x with q | ⟨c, -⟩
    · rcases hq : pair (.inl q) with q' | ⟨c, -⟩
      · exact (hp q q' hq).symm
      · exact c.elim0
    · exact c.elim0
  obtain rfl : odd = odd' := funext fun c => c.elim0
  obtain rfl : region = region' := by
    funext x
    rcases x with q | ⟨c, -⟩
    · exact Fin.ext (hr q)
    · exact c.elim0
  obtain rfl : base = base' := by
    funext c
    rcases c with _ | c
    · exact Fin.ext hb
    · exact c.elim0
  obtain rfl : sides = sides' := funext fun l => Sym2.map.injective Fin.val_injective (h l l rfl).1
  obtain rfl : start = start' := by
    funext x
    rcases x with q | ⟨c, -⟩
    · exact (hs q).trans (hs' q).symm
    · exact c.elim0
  obtain rfl : left = left' := funext fun l => Fin.ext (h l l rfl).2
  rfl

/-- A strand with two free holes, which carry no marked points, on the side of the base point. -/
def strandIslands (a : Bool) :
    OrientedPlanarArcCode (Fin (1 + 1)) (withActiveString [] fun _ : Fin 1 => []) [a, !a] :=
  .mk (.mk { pair := Sum.elim (fun q => .inl q.rev) .inr
             pair_pair := by cases a <;> decide
             pair_ne := by cases a <;> decide
             loops := 0 } 2 (Sum.elim (fun q => if q = 0 then 0 else 1) fun _ => 1) (fun _ => 1)
    Fin.elim0) Fin.elim0 fun l => l.elim0

/-- The circle, which runs counterclockwise, or the empty diagram. -/
abbrev circleIf (x : Bool) : OrientedTangleDiagram [] := bif x then circle true else empty

set_option synthInstance.maxSize 1024

/-- The strand, with a circle in the first hole beside it if `x`, and one in the second hole if `y`.
The regions `0` and `1` are those of the strand, the others are the insides of the circles. -/
def besideStrand (a x y : Bool) : OrientedTangleDiagram [a, !a] :=
  (strandIslands a).composite (m := x.toNat + y.toNat + 2)
    (withActive (circleIf x) fun _ => circleIf y)
    (Sum.elim (Fin.castLE (Nat.le_add_left 2 _)) fun r =>
      if (r.2 : ℕ) = 0 then 1 else if r.1 = 0 then 2 else Fin.last _)
    (numberingOfList [] List.nodup_nil (by cases a <;> cases x <;> cases y <;> decide +kernel))
    (by
      unfold OrientedPlanarArcCode.IsRegionGluing
      cases a <;> cases x <;> cases y <;> decide +kernel)

/-- One circle beside the strand gives the same record in either hole. -/
theorem besideStrand_comm (a : Bool) : besideStrand a false true = besideStrand a true false := by
  cases a <;>
  apply eq_of_numCrossings_eq_zero <;> decide +kernel

/-- An interaction and the one that undoes it keep the same parts of the curves. -/
theorem keeps_act_comm {d : ℕ} {s₀ s : List Bool} {ss : Fin d → List Bool}
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) s)
    {L L' : OrientedTangleDiagram s₀} (σ : LocalStep L L') (σ' : LocalStep L' L)
    (T : ∀ j, OrientedTangleDiagram (ss j)) {m m' : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
    (ν) (hJ : D.IsRegionGluing (withActive L T) J) (J' : D.PieceRegion (withActive L' T) → Fin m')
    (ν') (hJ' : D.IsRegionGluing (withActive L' T) J') (v v') :
    (TangleStep.act D σ' T J' ν' hJ' J ν hJ).Keeps v' v ↔
      (TangleStep.act D σ T J ν hJ J' ν' hJ').Keeps v v' := by
  refine or_congr (exists_congr fun _ => and_comm) ⟨?_, ?_⟩
  all_goals
    rintro ⟨i, c, c', hc, h₁, h₂⟩
    refine ⟨i, c', c, ?_, h₂, h₁⟩
    induction i using Fin.cases with
    | zero => exact hc
    | succ i => exact hc.symm

/-- In the first hole beside the strand a circle can be born and die, whatever the second hole
contains. -/
theorem exists_birth_death (a y : Bool) :
    ∃ (t : TangleStep (besideStrand a false y) (besideStrand a true y))
      (t' : TangleStep (besideStrand a true y) (besideStrand a false y)),
      t.interaction = some ⟨[], _, _, .birth true⟩ ∧ t'.interaction = some ⟨[], _, _, .death true⟩ ∧
        ∀ v v', t'.Keeps v' v ↔ t.Keeps v v' :=
  ⟨.act (strandIslands a) (.birth true) (fun _ => circleIf y) _ _ _ _ _ _,
    .act (strandIslands a) (.death true) (fun _ => circleIf y) _ _ _ _ _ _, rfl, rfl,
    fun _ _ => keeps_act_comm ..⟩

/-- **A sphere may wait.**  Beside a strand a circle is born and dies again, and then one is born that
stays.  In the second movie the one that stays is born first, and then another one is born beside it and
dies again.  So only the second movie ever shows two circles, but both present the same cobordism between
tangles. -/
theorem exists_presentIsotopic_delayed (a : Bool) :
    ∃ (X X₁ X₂ : OrientedTangleDiagram [a, !a]) (t : TangleStep X X₁) (t' : TangleStep X₁ X)
      (u : TangleStep X₁ X₂) (u' : TangleStep X₂ X₁),
      (X.arcs.loops = 0 ∧ X₁.arcs.loops = 1 ∧ X₂.arcs.loops = 2) ∧
        PresentIsotopic ((((TangleMovie.nil X).snoc t).snoc t').snoc t)
          ((((TangleMovie.nil X).snoc t).snoc u).snoc u') := by
  obtain ⟨t, t', h₁, h₂, h₃⟩ := exists_birth_death a false
  obtain ⟨u, u', h₄, h₅, h₆⟩ := besideStrand_comm a ▸ exists_birth_death a true
  exact ⟨_, _, _, t, t', u, u', by cases a <;> decide +kernel, presentIsotopic_of_delayed
    (by cases a <;> decide +kernel) h₁ h₂ h₄ h₅ h₃ h₆ (by cases a <;> decide +kernel)⟩

end Strand

end FurtherNotions.TangleMovieIsotopySanity
