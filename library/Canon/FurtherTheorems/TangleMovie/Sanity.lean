import Canon.Lemmas.FurtherTheorems.TangleMovie.EmptyFrame
import Canon.Lemmas.Tangle.WordExamples
import Canon.FurtherTheorems.TangleMovie
import Canon.Models.FurtherTheorems.TangleMovie.BallIsotopy
import Canon.Models.FurtherTheorems.TangleMovie.BallNumbers
import Canon.Models.FurtherTheorems.TangleMovie.BigonMovie
import Canon.Models.FurtherTheorems.TangleMovie.ClosedTangle
import Canon.Models.FurtherTheorems.TangleMovie.DiscValues
import Canon.Models.FurtherTheorems.TangleMovie.FrameArcs
import Canon.Models.FurtherTheorems.TangleMovie.KinkMovie
import Canon.Models.FurtherTheorems.TangleMovie.SaddleDegree
import Canon.Models.FurtherTheorems.TangleMovie.TallStrand
import Canon.Models.FurtherTheorems.TangleMovie.TriangleMovie
import Canon.Models.FurtherTheorems.TangleMovie.TurnedProduct
import Canon.Models.FurtherTheorems.TangleMovie.UpStrand
import Canon.Tangle.PlanarDiagram.Sanity
import Canon.Tangle.Presents.Sanity

/-!
# Tests for movies of tangle cobordisms

* Cobordisms: products and smooth families of tangles are cobordisms, the two tangles of a cobordism
  have the same oriented end points, and the cobordisms are those of class `C¹` in a ball and, for
  tangles without end points, those of links.
* Numbers and isotopies: parity and degree of products, of a disc and of a saddle; isotopic
  cobordisms have the same numbers.
* Movies: each kind of step is seen in an example, namely an erased mark, an isotopy of the plane,
  the three Reidemeister moves, a birth, a death and a saddle.  In the disc of a move a mark may lie
  alone between two crossings.
-/

namespace FurtherTheorems.TangleMovie.Sanity

open Set KhovanovRozansky
open scoped Manifold ContDiff

variable {k l k' l' : ℕ}

/-! ### Tangles with straight ends -/

/-- The part of a prolonged tangle in the closed box is the tangle. -/
theorem longCarrier_inter_closure {T : TangleB k l} (hT : HasStraightEnds T) :
    longCarrier T ∩ closure (TangleB.openBox T.width T.height) = T.carrier :=
  Set.ext fun _ => hT.mem_carrier_iff.symm

/-- The product of a tangle with the interval is a cobordism exactly if the tangle has straight
ends. -/
theorem exists_product_iff (T : TangleB k l) :
    (∃ S : TangleCobordism T T, S.carrier = {p | p.1 ∈ longCarrier T}) ↔ HasStraightEnds T :=
  ⟨fun ⟨S, _⟩ => S.hasStraightEnds_bottom, fun h => ⟨TangleCobordism.product h, rfl⟩⟩

/-- Some frame has a strand that runs from the bottom to the top of a box of height `2`: it has unit
speed near its end points only. -/
theorem exists_frame_height_two : ∃ (F : Frame (Sum.isLeft : Fin 1 ⊕ Fin 1 → Bool))
    (i : Fin F.numArcs), F.tangle.arc i 0 = (1, 0, 0) ∧ F.tangle.arc i 1 = (1, 0, 2) := by
  refine ⟨tallFrame, (0 : Fin 1), ?_, ?_⟩
  · exact congrArg (fun z => ((1 : ℝ), (0 : ℝ), z)) (tallHeight_of_le (by norm_num))
  · exact congrArg (fun z => ((1 : ℝ), (0 : ℝ), z))
      ((tallHeight_of_ge (by norm_num)).trans (by norm_num))

/-! ### Cobordisms -/

/-- The two tangles of a cobordism have the same oriented end points: where an arc of the second one
starts, one of the first one starts, and where it ends, one of the first one ends. -/
theorem exists_same_ends {T₀ : TangleB k l} {T₁ : TangleB k' l'} (S : TangleCobordism T₀ T₁) :
    ∃ a b : Fin k' ≃ Fin k,
      (∀ i, T₁.arc i 0 = T₀.arc (a i) 0) ∧ ∀ i, T₁.arc i 1 = T₀.arc (b i) 1 := by
  obtain ⟨a, b, h⟩ := TangleMovieBall.exists_endsAgree S
  exact ⟨a, b, h.start, h.stop⟩

/-- There is no cobordism from a strand to a strand that runs in the opposite direction. -/
theorem isEmpty_of_reversed {T₀ : TangleB 1 l} {T₁ : TangleB 1 l'} (h : T₀.arc 0 0 = T₁.arc 0 1) :
    IsEmpty (TangleCobordism T₀ T₁) := by
  refine ⟨fun S => ?_⟩
  obtain ⟨-, b, -, hb⟩ := exists_same_ends S
  have h1 := hb 0
  rw [← h, Subsingleton.elim (b 0) 0] at h1
  exact zero_ne_one (T₀.arc_injective 0 0 0 (by simp) 1 (by simp) h1).2

/-- The surface of a cobordism is compact. -/
theorem isCompact_surface {T₀ : TangleB k l} {T₁ : TangleB k' l'} (S : TangleCobordism T₀ T₁) :
    IsCompact S.surface := by
  rw [TangleCobordism.surface, closure_openBox]
  exact ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).prod isCompact_Icc).inter_left
    S.isClosed'

/-- The boundary of a cobordism consists of the first tangle at the time `0`, the second one at the
time `1`, and the end points at all times between. -/
theorem mem_boundary_iff {T₀ : TangleB k l} {T₁ : TangleB k' l'} (S : TangleCobordism T₀ T₁)
    {p : (ℝ × ℝ × ℝ) × ℝ} : p ∈ S.boundary ↔ p.2 = 0 ∧ p.1 ∈ T₀.carrier ∨
      p.2 = 1 ∧ p.1 ∈ T₁.carrier ∨ p.2 ∈ Icc (0 : ℝ) 1 ∧ ∃ e, p.1 = T₀.endPoint e := by
  rw [S.mem_boundary_iff]
  simp [TangleB.endPoint, Prod.exists, Bool.exists_bool]

/-- The product of an upward strand with the interval is oriented by `dz ∧ dt`. -/
theorem exists_oriented_product : ∃ (T : TangleB 1 0) (S : TangleCobordism T T),
    (∀ s, T.arc 0 s = (1, 0, s)) ∧ ∀ p v, (S.coframe p).1 v = v.1.2.2 ∧ (S.coframe p).2 v = v.2 :=
  ⟨_, upProduct, strandTangle_arc 0, fun p v => by simp [upProduct, velocityCoframe]⟩

/-- A smooth family of tangles that rests near the ends of the arcs, before some positive time and
after some time below `1`, is the family of the levels of a cobordism, with vanishing parity and
degree. -/
theorem exists_cobordism_of_family {Φ : ℝ → TangleB k l} (hΦ : TangleB.IsSmoothFamily Φ)
    (h₀ : HasStraightEnds (Φ 0)) {δ : ℝ} (hδ : 0 < δ) (hb : ∀ t < δ, Φ t = Φ 0)
    (ha : ∀ t > 1 - δ, Φ t = Φ 1)
    (he : ∀ t i s, s < δ ∨ 1 - δ < s → (Φ t).arc i s = (Φ 0).arc i s) :
    ∃ S : TangleCobordism (Φ 0) (Φ 1), (∀ t, S.HasLevel (Φ t) t) ∧ S.parityShift = 0 ∧
      ∀ n, S.degreeShift n = 0 := by
  have h : IsMotion (Φ 0) (Φ 1) Φ δ := ⟨hδ, hΦ, h₀, hb, ha, he⟩
  exact ⟨TangleCobordism.ofMotion h, TangleCobordism.hasLevel_ofMotion h,
    TangleCobordism.parityShift_ofMotion h, TangleCobordism.degreeShift_ofMotion h⟩

/-! ### Relation to other notions of cobordisms -/

/-- A diffeomorphism of space takes tangles joined by a cobordism to tangles in the ball, all their
cobordisms to cobordisms of class `C¹` in the ball, and isotopic ones to isotopic ones.  Parity and
degree are those of the surfaces between the one-manifolds of the tangles. -/
theorem exists_ball_cobordisms {T₀ : TangleB k l} {T₁ : TangleB k' l'}
    (S₀ : TangleCobordism T₀ T₁) :
    ∃ (Ψ : (ℝ × ℝ × ℝ) ≃ₘ⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, (ℝ × ℝ) × ℝ)⟯ ((ℝ × ℝ) × ℝ))
      (p : Fin k ⊕ Fin k ↪ ℝ × ℝ) (s : Fin k ⊕ Fin k → ℤˣ) (hs : IsBalanced s)
      (L₀ L₁ : BallTangle p s hs)
      (F : TangleCobordism T₀ T₁ → KhovanovRozansky.TangleCobordism L₀ L₁),
      range L₀.emb = Ψ '' T₀.carrier ∧ range L₁.emb = Ψ '' T₁.carrier ∧
      (∀ S, (F S).carrier = Prod.map Ψ id '' S.surface) ∧
      (∀ S S', S.IsotopicB S' → (F S).IsIsotopic (F S')) ∧
      ∀ (S : TangleCobordism T₀ T₁) (N : TwoCobordism L₀.N L₁.N),
        KhovanovRozansky.parityShift N = S.parityShift ∧
        (eulerChar N = AlgebraicTopology.eulerCharacteristic S.surface →
          ∀ n, KhovanovRozansky.degreeShift n N = S.degreeShift n) := by
  obtain ⟨a, b, h⟩ := TangleMovieBall.exists_endsAgree S₀
  obtain ⟨h1, -, h2⟩ := TangleMovieBall.straight_top S₀
  have h0 := TangleMovieBall.straight_bottom S₀
  exact ⟨⟨(TangleMovieBall.ballMap T₀).toEquiv, TangleMovieBall.contDiff_toBall.contMDiff,
    TangleMovieBall.contDiff_toBall_symm.contMDiff⟩, _, _, _,
    TangleMovieBall.ballTangle h0 (TangleMovieBall.endsAgree_refl T₀) rfl,
    TangleMovieBall.ballTangle h2 h h1, fun S => TangleMovieBall.ballCobordism S h,
    TangleMovieBall.range_ballTangle _ _ _, TangleMovieBall.range_ballTangle _ _ _, fun S => rfl,
    fun S S' hS => TangleMovieBall.isIsotopic_ballCobordism hS h,
    fun S N => ⟨TangleMovieBall.parityShift_eq S h N, fun e => TangleMovieBall.degreeShift_eq S e⟩⟩

/-- Tangles without end points are links, their cobordisms are the cobordisms of links that stay in
the box, and isotopic ones are isotopic as cobordisms of links. -/
theorem exists_link_cobordisms (T₀ : TangleB 0 l) (T₁ : TangleB 0 l') (hw : T₁.width = T₀.width)
    (hh : T₁.height = T₀.height) :
    ∃ (A : (ℝ × ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3))
      (L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l)
      (L₁ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l')
      (F : TangleCobordism T₀ T₁ → Knot.LinkCobordism L₀ L₁),
      (∀ p, A p = !₂[p.1, p.2.2, -p.2.1]) ∧
      (∀ j s, L₀ j s = A (T₀.circle j (s / (2 * Real.pi)))) ∧
      (∀ j s, L₁ j s = A (T₁.circle j (s / (2 * Real.pi)))) ∧
      (∀ S, (F S).carrier = Prod.map A id '' S.carrier) ∧
      (∀ S S', S.IsotopicB S' → (F S).IsotopicB (F S')) ∧
      ∀ X : Knot.LinkCobordism L₀ L₁,
        X.carrier ⊆ Prod.map A id '' (TangleB.openBox T₀.width T₀.height ×ˢ univ) →
          ∃ S, (F S).carrier = X.carrier ∧ (F S).IsotopicB X := by
  choose F hF using TangleMovieClosed.exists_ofTangleCobordism (T₀ := T₀) (T₁ := T₁)
  refine ⟨TangleCobordism.diagramEquiv, _, _, F, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun S => Set.ext fun p => (hF S).mem_iff p (mem_univ p),
    fun S S' h => TangleMovieClosed.isotopicB h (hF S) (hF S'), fun X hX => ?_⟩
  obtain ⟨S, hS⟩ := TangleMovieClosed.exists_toTangleCobordism hw hh X fun p hp => by
    obtain ⟨q, hq, rfl⟩ := hX hp
    exact (TangleCobordism.diagramEquiv.symm_apply_apply q.1).symm ▸ hq.1
  have h := hF S
  rw [hS] at h
  exact ⟨S, Set.ext fun p => h.mem_iff p (mem_univ p), TangleMovieClosed.isotopicB_of_agreeOn h⟩

/-! ### Parity and degree -/

/-- The parity of a cobordism between two tangles whose arcs join the same end points is the number
of their circles. -/
theorem parityShift_eq {T₀ : TangleB k l} {T₁ : TangleB k l'} (S : TangleCobordism T₀ T₁)
    (h : ∀ i, T₁.arc i 0 = T₀.arc i 0 ∧ T₁.arc i 1 = T₀.arc i 1) : S.parityShift = l + l' :=
  S.parityShift_eq h

/-- The parity and the degree of a product with the interval vanish. -/
theorem shifts_of_product {T : TangleB k l} {S : TangleCobordism T T}
    (h : S.carrier = {p | p.1 ∈ longCarrier T}) :
    S.parityShift = 0 ∧ ∀ n, S.degreeShift n = 0 := by
  have hT := S.hasStraightEnds_bottom
  have hs : S.surface = (TangleCobordism.product hT).surface := by
    rw [TangleCobordism.surface_eq_of_product h, TangleCobordism.surface_eq_of_product rfl]
  refine ⟨by rw [S.parityShift_eq fun i => ⟨rfl, rfl⟩, CharTwo.add_self_eq_zero], fun n => ?_⟩
  rw [TangleCobordism.degreeShift, hs]
  exact TangleCobordism.degreeShift_ofMotion hT.isMotion n

/-- The product of a vertical strand with the interval, together with a disc whose boundary is a
circle at the time `1`, has the parity `1` and the degree `n - 1`. -/
theorem exists_disc : ∃ (T₀ : TangleB 1 0) (T₁ : TangleB 1 1) (S : TangleCobordism T₀ T₁),
    (∀ p ∈ longCarrier T₀, p.1 = 1) ∧ (13 / 4, 0, 1 / 2) ∈ longCarrier T₁ ∧ S.parityShift = 1 ∧
      ∀ n : ℕ, S.degreeShift n = n - 1 :=
  ⟨_, _, discCobordism, fun _ => fst_eq_one_of_mem, mem_longCarrier_strandTangle_one,
    parityShift_discCobordism, degreeShift_discCobordism⟩

/-- A saddle that turns two vertical strands into two arches, one above and one below the height
`1`, has the parity `1` and the degree `1 - n`. -/
theorem exists_saddle : ∃ (T₀ T₁ : TangleB 2 0) (S : TangleCobordism T₀ T₁),
    (∀ p, p ∈ longCarrier T₀ ↔ p.2.1 = 0 ∧ (p.1 = 1 / 2 ∨ p.1 = 3 / 2)) ∧
      (∀ p ∈ longCarrier T₁, p.2.2 ≠ 1) ∧ S.parityShift = 1 ∧
      ∀ n : ℕ, S.degreeShift n = 1 - n :=
  ⟨_, _, saddleCobordism, fun _ => mem_longCarrier_through, fun _ => snd_ne_one_of_mem_turn,
    parityShift_saddleCobordism, degreeShift_saddleCobordism⟩

/-! ### Isotopies -/

/-- Isotopy relative to the boundary is an equivalence relation. -/
theorem equivalence_isotopicB (T₀ : TangleB k l) (T₁ : TangleB k' l') :
    Equivalence (TangleCobordism.IsotopicB (T₀ := T₀) (T₁ := T₁)) :=
  ⟨.refl, .symm, .trans⟩

/-- Isotopic cobordisms have the same boundary, homeomorphic surfaces, and the same parity and
degree. -/
theorem isotopicB_invariants {T₀ : TangleB k l} {T₁ : TangleB k' l'} {S S' : TangleCobordism T₀ T₁}
    (h : S.IsotopicB S') : S.boundary = S'.boundary ∧ Nonempty (S.surface ≃ₜ S'.surface) ∧
      S.parityShift = S'.parityShift ∧ ∀ n, S.degreeShift n = S'.degreeShift n :=
  ⟨h.boundary_eq, h.nonempty_homeomorph, by
    rw [TangleCobordism.parityShift, h.boundary_eq, TangleCobordism.parityShift], fun n => by
    rw [TangleCobordism.degreeShift, h.eulerCharacteristic_eq, TangleCobordism.degreeShift]⟩

/-- The product of a strand with the interval is isotopic to a cobordism with another surface. -/
theorem exists_isotopicB_ne : ∃ (T : TangleB 1 0) (S S' : TangleCobordism T T),
    S.carrier = {p | p.1 ∈ longCarrier T} ∧ S.surface ≠ S'.surface ∧ S.IsotopicB S' :=
  ⟨_, _, _, rfl, surface_turnedProduct_ne, isotopicB_turnedProduct⟩

/-! ### Frames -/

section Frames

variable {a b : ℕ} {ε : Fin a ⊕ Fin b → Bool}

/-- The diagram of a frame is the diagram of its tangle. -/
theorem presents (F : Frame ε) : F.diagram.code.Presents F.diagram.orientation F.tangle :=
  have ⟨_, hg, _, comp, par, _, h, _⟩ := F.isPlaced
  ⟨hg, comp, par, h⟩

/-- The tangle of a frame has half as many arcs as end points. -/
theorem two_mul_numArcs (F : Frame ε) : 2 * F.numArcs = a + b := by
  obtain ⟨h1, h2⟩ := (presents F).length_botWord_topWord
  rw [← F.tangle.length_topWord_add_length_botWord, h1, h2, add_comm]

/-- Half of the end points of a marked diagram are starting points of its strands. -/
theorem two_mul_card (M : MarkedCode ε) :
    2 * (Finset.univ.filter fun p => ε p = true).card = a + b := by
  simp_rw [← M.out_eq]
  exact M.code.two_mul_card_out_endPoints M.orientation

/-- A diagram of two strands that cross twice needs a mark on each of the two segments between the
crossings, besides its four end points. -/
theorem isLeast_card_mark : IsLeast {m | ∃ M : MarkedCode (Sum.isLeft : Fin 2 ⊕ Fin 2 → Bool),
    M.code = TangleB.PD.Example.bigon ∧ Nat.card M.Mark = m} 6 := by
  constructor
  · refine ⟨⟨_, TangleB.PD.Example.bigonUp, .minimal _, by decide⟩, rfl, ?_⟩
    rw [Nat.card_eq_fintype_card]
    decide
  · rintro _ ⟨⟨C, o, m, -⟩, rfl, rfl⟩
    have key : ∀ x y, TangleB.PD.Example.bigon.edge (Sum.inl x) = Sum.inl y →
        ∃ e : Σ e : {d // o.out d = true}, Fin (m.marks e.1), e.1.1 = Sum.inl x ∨
          e.1.1 = Sum.inl y := by
      intro x y h
      have h1 := m.marks_pos x y h
      have h2 := o.out_edge (Sum.inl x)
      have h3 := m.marks_edge (Sum.inl x)
      rw [h] at h2 h3
      cases hx : o.out (Sum.inl x)
      · exact ⟨⟨⟨Sum.inl y, by rw [h2, hx]; rfl⟩, ⟨0, h3 ▸ h1⟩⟩, Or.inr rfl⟩
      · exact ⟨⟨⟨Sum.inl x, hx⟩, ⟨0, h1⟩⟩, Or.inl rfl⟩
    obtain ⟨e, he⟩ := key (0, 1) (1, 0) rfl
    obtain ⟨e', he'⟩ := key (0, 2) (1, 3) rfl
    have hne : e ≠ e' := by
      rintro rfl
      rcases he with h | h <;> rcases he' with h' | h' <;> exact absurd (h.symm.trans h') (by decide)
    have hf : Function.Injective (Sum.map id (fun b : Bool => Sum.inl (bif b then e else e')) :
        (Fin 2 ⊕ Fin 2) ⊕ Bool → m.Mark o) :=
      Function.injective_id.sumMap (Sum.inl_injective.comp (by
        rintro (_ | _) (_ | _) h
        · rfl
        · exact (hne h.symm).elim
        · exact (hne h).elim
        · rfl))
    simpa using Nat.card_le_card_of_injective _ hf

/-- The mark at an end point of the diagram of a frame lies at an end point of the tangle: an arc
starts there if `ε` is true, and ends there if `ε` is false. -/
theorem place_boundaryMark (F : Frame ε) (p : Fin a ⊕ Fin b) : ∃ i,
    F.place (F.diagram.marking.boundaryMark _ p) = F.tangle.endPoint (i, !ε p) := by
  obtain ⟨-, -, -, comp, par, -, hm, hp, -⟩ := F.isPlaced
  obtain ⟨-, -, -, -, -, -, hb, -, -, ht, -⟩ := hm
  rw [hp, ← F.diagram.out_eq p]
  rcases p with i | j
  · obtain ⟨e, h1, h2, h3, -⟩ := hb i
    exact ⟨e.1, by rw [h1, h2, h3, Bool.not_not]; rfl⟩
  · obtain ⟨e, h1, h2, h3, -⟩ := ht j
    exact ⟨e.1, by rw [h1, h2, h3, Bool.not_not]; rfl⟩

/-- Where the diagram of a frame has an arc from one mark to the next, the tangle runs from the
first mark to the second one without meeting a crossing. -/
theorem exists_curve_of_mem_arcs (F : Frame ε) {x y : F.diagram.Mark}
    (h : (x, y) ∈ F.diagram.arcs) : ∃ i s t, s < t ∧ F.tangle.curve i s = F.place x ∧
      F.tangle.curve i t = F.place y ∧
      ∀ u ∈ Ioo s t, TangleB.proj (F.tangle.curve i u) ∉ F.tangle.crossings :=
  F.exists_curve_of_mem_arcs h

/-- Some frame has a closed component without crossings. -/
theorem exists_frame_loop : ∃ F : Frame (Sum.isLeft : Fin 1 ⊕ Fin 1 → Bool),
    F.numCircles = 1 ∧ F.diagram.code.loops = 1 :=
  ⟨besideFrame 0, rfl, rfl⟩

/-- A round circle without crossings in a frame has the direction `true` in the diagram if it runs
counterclockwise, and `false` if it runs clockwise. -/
theorem loopDir_of_round (F : Frame ε) {j r i}
    (h : F.place (F.diagram.marking.loopMark _ j r) ∈ range (F.tangle.circle i)) {x z ρ : ℝ}
    (hρ : 0 < ρ) :
    (F.tangle.circle i = TangleB.Curve.circle x z ρ → F.diagram.orientation.loopDir j = true) ∧
      (F.tangle.circle i = (fun t => TangleB.Curve.circle x z ρ (-t)) →
        F.diagram.orientation.loopDir j = false) := by
  refine ⟨fun hc => (F.loopDir_iff j r i h).2 (hc ▸ isCounterclockwise_circle x z hρ), fun hc =>
    Bool.eq_false_iff.2 fun hj => ?_⟩
  obtain ⟨s, hs, hd⟩ := hc ▸ (F.loopDir_iff j r i h).1 hj
  have h1 := hs (-(3 / 4))
  have h2 : deriv (fun t => TangleB.Curve.circle x z ρ (-t)) s =
      -deriv (TangleB.Curve.circle x z ρ) (-s) := deriv_comp_neg _ _
  have h3 : Real.sin (2 * Real.pi * (3 / 4)) = -1 := by
    rw [show 2 * Real.pi * (3 / 4) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_two]
  beta_reduce at h1
  rw [neg_neg, TangleB.Curve.circle_snd_snd, TangleB.Curve.circle_snd_snd, h3] at h1
  rw [h2, TangleB.Curve.deriv_circle] at hd
  change 0 < - -(2 * Real.pi * ρ * Real.sin (2 * Real.pi * -s)) at hd
  nlinarith [mul_pos Real.pi_pos hρ]

end Frames

/-! ### Movies -/

/-- The open disc is the interior of the closed one. -/
theorem interior_disc (c : ℝ × ℝ) (r : ℝ) : interior (disc c r) = openDisc c r := by
  refine subset_antisymm (fun p hp => ?_) (interior_maximal (openDisc_subset_disc c r)
    (isOpen_lt (by fun_prop) continuous_const))
  obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 isOpen_interior p hp
  have key : ∀ x, |x - p.1| < ε → (x - c.1) ^ 2 + (p.2 - c.2) ^ 2 ≤ r ^ 2 := fun x hx =>
    interior_subset (s := disc c r) (h (a := (x, p.2)) (by
      rw [Metric.mem_ball, Prod.dist_eq, dist_self, Real.dist_eq]
      exact max_lt hx hε))
  show (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 < r ^ 2
  rcases le_total c.1 p.1 with h1 | h1
  · have := key (p.1 + ε / 2) (by rw [add_sub_cancel_left, abs_of_pos] <;> linarith)
    nlinarith
  · have := key (p.1 - ε / 2) (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos] <;> linarith)
    nlinarith

/-- Two crossings in a disc may be joined by two segments that carry one mark each: a mark that is
alone between two crossings is no end of an arc between consecutive marks. -/
theorem exists_hasFewMarks : ∃ (F : Frame (Sum.isLeft : Fin 2 ⊕ Fin 2 → Bool)) (c : ℝ × ℝ) (ρ : ℝ),
    F.tangle.crossings.ncard = 2 ∧ F.tangle.crossings ⊆ openDisc c ρ ∧
      F.HasFewMarks (openDisc c ρ) ∧ {x | TangleB.proj (F.place x) ∈ openDisc c ρ}.ncard = 2 := by
  refine ⟨bigonFrame, (1, 1 / 2), 5 / 16, ?_, fun p hp => ?_, fun e he => ?_, ?_⟩
  · obtain ⟨c, c', h, hc, hc'⟩ := exists_crossings_pushedTangle_one
    refine (congrArg ncard h).trans (ncard_pair ?_)
    rintro rfl
    exact hc' hc
  · obtain ⟨h1, h2⟩ := mem_crossings_pushedTangle_one.1 hp
    show (p.1 - 1) ^ 2 + (p.2 - 1 / 2) ^ 2 < (5 / 16 : ℝ) ^ 2
    rcases h2 with h2 | h2 <;> rw [h1, h2] <;> norm_num
  · exact (isOuter_of_mem_arcs e he).imp
      (fun h => proj_notMem_of_mem_upMarks (bigonPlace_of_isOuter h))
      fun h => proj_notMem_of_mem_upMarks (bigonPlace_of_isOuter h)
  · have h : ∀ x : bigonCode.Mark, TangleB.proj (bigonPlace x) ∈ openDisc (1, 1 / 2) (5 / 16) ↔
        isOuter x = false := fun x => ⟨fun hx => Bool.eq_false_iff.2 fun h' =>
      proj_notMem_of_mem_upMarks (bigonPlace_of_isOuter h') hx, proj_bigonPlace_mem⟩
    have h2 : Nat.card {x : bigonCode.Mark // isOuter x = false} = 2 := by
      rw [Nat.card_eq_fintype_card]
      decide
    exact (congrArg ncard (ext h)).trans ((Nat.card_coe_set_eq _).symm.trans h2)

/-- A mark on a strand without crossings is one too many: two arcs end in it. -/
theorem exists_not_hasFewMarks : ∃ (F : Frame (Sum.isLeft : Fin 1 ⊕ Fin 1 → Bool))
    (x : F.diagram.Mark), F.tangle.crossings = ∅ ∧
      ∀ V, TangleB.proj (F.place x) ∈ V → ¬ F.HasFewMarks V :=
  ⟨strandFrame 0 1 zero_le_one, middleMark 0,
    crossings_eq_empty (strandTangle_flat (hl := zero_le_one)), fun _ hx h =>
      (h _ (mem_arcs_strandCode 0)).2 hx⟩

section Movies

variable {a b : ℕ} {ε : Fin a ⊕ Fin b → Bool} {F G : Frame ε}

/-- A step changes neither the box nor the end points of the tangle. -/
theorem same_box (s : Step F G) :
    G.tangle.width = F.tangle.width ∧ G.tangle.height = F.tangle.height := by
  obtain ⟨F₀, F₁, S, r, t, -, h0, h1, -⟩ := s.exists_shows
  have h0 := h0.self_of_nhds
  have h1 := h1.self_of_nhds
  exact ⟨h1.1.trans h0.1.symm, h1.2.1.trans h0.2.1.symm⟩

/-- Between two frames without components no Reidemeister move takes place. -/
theorem kind_ne_reidemeister (s : Step emptyFrame emptyFrame) : s.kind ≠ some .reidemeister := by
  obtain ⟨κ, R, F₀, F₁, S, r, t, h⟩ := s
  rintro rfl
  exact not_shows_reidemeister R S r t h

/-- Isotopic cobordisms are presented by the same movies. -/
theorem presents_congr (z : Movie F G) {S S' : TangleCobordism F.tangle G.tangle}
    (h : S.IsotopicB S') : z.Presents S ↔ z.Presents S' :=
  ⟨fun ⟨S₁, h₁, hz⟩ => ⟨S₁, h.symm.trans h₁, hz⟩, fun ⟨S₁, h₁, hz⟩ => ⟨S₁, h.trans h₁, hz⟩⟩

/-- The movie without steps presents the cobordisms that are isotopic to the product of the tangle
with the interval, and no other ones. -/
theorem presents_nil_iff {S₀ S : TangleCobordism F.tangle F.tangle}
    (h₀ : S₀.carrier = {p | p.1 ∈ longCarrier F.tangle}) :
    Movie.Presents (@Quiver.Path.nil _ (movieQuiver ε) F) S ↔ S.IsotopicB S₀ :=
  TangleMovie.presents_nil_iff h₀

/-- In a movie of the product of a strand with the interval the mark in the middle of the strand is
erased. -/
theorem exists_presents_erasure : ∃ (F G : Frame (Sum.isLeft : Fin 1 ⊕ Fin 1 → Bool)) (s : Step F G)
    (S : TangleCobordism F.tangle G.tangle), s.kind = none ∧ F.tangle.carrier = G.tangle.carrier ∧
      (1, 0, 1 / 2) ∈ range F.place ∧ (1, 0, 1 / 2) ∉ range G.place ∧
      Movie.Presents (@Quiver.Hom.toPath _ (movieQuiver _) _ _ s) S := by
  have hT := hasStraightEnds_strandTangle (l := 0) (hl := zero_le_one)
  refine ⟨_, _, eraseStep 0 zero_le_one, TangleCobordism.product hT, rfl, rfl, ⟨middleMark 0, ?_⟩,
    ?_, presents_eraseStep 0 zero_le_one rfl⟩
  · show ((1 : ℝ), (0 : ℝ), (((0 : Fin 1) : ℕ) + 1 : ℝ) / ((1 : ℕ) + 1)) = (1, 0, 1 / 2)
    norm_num
  · rintro ⟨(_ | _) | ⟨_, r⟩ | ⟨j, _⟩, h⟩
    · have h' : (0 : ℝ) = 1 / 2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
      norm_num at h'
    · have h' : (1 : ℝ) = 1 / 2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
      norm_num at h'
    · exact r.elim0
    · exact j.elim0

/-- A cobordism shows an isotopy of the plane that moves a strand. -/
theorem exists_shows_isotopy : ∃ (F G : Frame (Sum.isLeft : Fin 1 ⊕ Fin 1 → Bool))
    (S : TangleCobordism F.tangle G.tangle) (R : _ → _ → Prop),
      F.tangle.carrier ≠ G.tangle.carrier ∧ S.Shows F G (some .isotopy) R 0 1 :=
  ⟨twistedFrame 0, twistedFrame 1, twistCobordism, _, carrier_twistTangle_ne, shows_twist⟩

/-- A cobordism of even parity and degree `0` shows the first Reidemeister move: a strand without
crossings gets one. -/
theorem exists_shows_kink : ∃ (F G : Frame (Sum.isLeft : Fin 1 ⊕ Fin 1 → Bool))
    (S : TangleCobordism F.tangle G.tangle) (R : _ → _ → Prop), F.tangle.crossings = ∅ ∧
      (∃ c, G.tangle.crossings = {c}) ∧ S.Shows F G (some .reidemeister) R 0 1 ∧
      S.parityShift = 0 ∧ ∀ n, S.degreeShift n = 0 :=
  ⟨bumpFrame, kinkFrame, kinkCobordism, _, crossings_kinkTangle_of_le zero_le_one,
    ⟨_, crossings_kinkEnd⟩, shows_kink, TangleCobordism.parityShift_ofMotion isMotion_kink,
    TangleCobordism.degreeShift_ofMotion isMotion_kink⟩

/-- A cobordism shows the second Reidemeister move: one of two upward strands is pushed over the
other one, and their diagram gets two crossings of opposite signs. -/
theorem exists_shows_bigon : ∃ (F G : Frame (Sum.isLeft : Fin 2 ⊕ Fin 2 → Bool))
    (S : TangleCobordism F.tangle G.tangle) (R : _ → _ → Prop), F.tangle.crossings = ∅ ∧
      (∃ c c', G.tangle.crossings = {c, c'} ∧ G.tangle.IsPositiveCrossing c ∧
        ¬ G.tangle.IsPositiveCrossing c') ∧ S.Shows F G (some .reidemeister) R 0 1 :=
  ⟨apartFrame, bigonFrame, bigonCobordism, _, crossings_pushedTangle_zero,
    exists_crossings_pushedTangle_one, shows_bigon⟩

/-- A cobordism shows the third Reidemeister move: of three upward strands, any two of which cross
once, one is moved across the crossing of the two others, from its left to its right. -/
theorem exists_shows_triangle : ∃ (F G : Frame (Sum.isLeft : Fin 3 ⊕ Fin 3 → Bool))
    (S : TangleCobordism F.tangle G.tangle) (R : _ → _ → Prop),
      F.tangle.crossings = {(29 / 32, 3 / 8), (1, 1 / 2), (29 / 32, 5 / 8)} ∧
      G.tangle.crossings = {(35 / 32, 5 / 8), (1, 1 / 2), (35 / 32, 3 / 8)} ∧
      S.Shows F G (some .reidemeister) R 0 1 := by
  refine ⟨triangleFrame false, triangleFrame true, triangleCobordism, _,
    (crossings_triangleTangle 0).trans ?_, (crossings_triangleTangle 1).trans ?_, shows_triangle⟩
  · rw [slide_of_le (by norm_num)]
    norm_num
  · rw [slide_of_ge (by norm_num)]
    norm_num

/-- In a movie a circle is born beside a strand.  The movie presents the product of the strand with
the interval together with a disc. -/
theorem exists_presents_birth : ∃ (F G : Frame (Sum.isLeft : Fin 1 ⊕ Fin 1 → Bool)) (s : Step F G)
    (S : TangleCobordism F.tangle G.tangle), s.kind = some .birth ∧
      (∀ p ∈ longCarrier F.tangle, p.1 = 1) ∧ (13 / 4, 0, 1 / 2) ∈ longCarrier G.tangle ∧
      Movie.Presents (@Quiver.Hom.toPath _ (movieQuiver _) _ _ s) S ∧
      S.parityShift = 1 ∧ ∀ n : ℕ, S.degreeShift n = n - 1 :=
  ⟨_, _, birthStep 0, discCobordism, rfl, fun _ => fst_eq_one_of_mem,
    mem_longCarrier_strandTangle_one, presents_birthStep 0, parityShift_discCobordism,
    degreeShift_discCobordism⟩

/-- A cobordism shows the birth of a circle beside a strand. -/
theorem exists_shows_birth : ∃ (F G : Frame (Sum.isLeft : Fin 1 ⊕ Fin 1 → Bool))
    (S : TangleCobordism F.tangle G.tangle) (R : _ → _ → Prop),
      (∀ p, p ∈ longCarrier F.tangle ↔ p.2.1 = 0 ∧ p.1 = 1) ∧
      (∀ p, p ∈ longCarrier G.tangle ↔ p.2.1 = 0 ∧
        (p.1 = 1 ∨ (p.1 - 3) ^ 2 + (p.2.2 - 1 / 2) ^ 2 = 1 / 16)) ∧
      S.Shows F G (some .birth) R 0 1 :=
  ⟨aloneFrame 0, besideFrame 0, discCobordism, _,
    fun p => (mem_longCarrier_strandTangle (hl := zero_le_one) p).trans (by simp),
    fun p => (mem_longCarrier_strandTangle (hl := le_rfl) p).trans (by simp), shows_birth 0⟩

/-- A cobordism of odd parity shows a saddle: two vertical strands of opposite directions turn into
two arches, one above and one below the height `1`. -/
theorem exists_shows_saddle : ∃ (F G : Frame (Sum.elim ![true, false] ![false, true]))
    (S : TangleCobordism F.tangle G.tangle) (R : _ → _ → Prop),
      (∀ p, p ∈ longCarrier F.tangle ↔ p.2.1 = 0 ∧ (p.1 = 1 / 2 ∨ p.1 = 3 / 2)) ∧
      (∀ p ∈ longCarrier G.tangle, p.2.2 ≠ 1) ∧ (1, 0, 1 / 2) ∈ longCarrier G.tangle ∧
      (1, 0, 3 / 2) ∈ longCarrier G.tangle ∧ S.Shows F G (some .saddle) R 0 1 ∧
      S.parityShift = 1 :=
  ⟨throughFrame, turnFrame, saddleCobordism, _, fun _ => mem_longCarrier_through,
    fun _ => snd_ne_one_of_mem_turn, mem_longCarrier_turn.1, mem_longCarrier_turn.2, shows_saddle,
    parityShift_saddleCobordism⟩

/-- In a movie a circle is born beside a strand and dies.  The movie presents a cobordism that the
movie without steps does not present. -/
theorem exists_presents_birth_death : ∃ (F G : Frame (Sum.isLeft : Fin 1 ⊕ Fin 1 → Bool))
    (s : Step F G) (s' : Step G F) (S : TangleCobordism F.tangle F.tangle), s.kind = some .birth ∧
      s'.kind = some .death ∧ Movie.Presents (@Quiver.Path.cons _ (movieQuiver _) _ _ _
        (@Quiver.Hom.toPath _ (movieQuiver _) _ _ s) s') S ∧
      ¬ Movie.Presents (@Quiver.Path.nil _ (movieQuiver _) F) S :=
  ⟨_, _, birthStep 0, deathStep 0, sphereCobordism, rfl, rfl, presents_sphereCobordism 0,
    not_presents_nil_sphereCobordism 0⟩

end Movies

end FurtherTheorems.TangleMovie.Sanity
