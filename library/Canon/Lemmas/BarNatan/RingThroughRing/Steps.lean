/-
The integer at the end of the rays of one component, along the steps of a movie.
-/
import Canon.Lemmas.BarNatan.RingThroughRing.Frames
import Canon.Lemmas.BarNatan.RingThroughRing.OutsideDisc
import Canon.Lemmas.BarNatan.RingThroughRing.Sweep

/-!
# Vertical rays along the steps of a movie

A surface is cut into the pieces of a movie whose steps are isotopies of the plane and Reidemeister
moves. A component of its first frame is followed through the frames.  As long as it is the highest
one in each frame, the integer at the end of its upward rays stays the same.

## Main definitions and results

* `AdditionalLemmas.IsPart`: a cobordism is the part of a surface between two heights.
* `AdditionalLemmas.Follows`: a step of a movie takes one mark of the codes to another one.
* `AdditionalLemmas.Angle.Holds`: the integer at the end of the rays of a component of a frame.
* `AdditionalLemmas.Angle.Holds.isotopyPiece`, `AdditionalLemmas.Angle.Holds.reidemeisterPiece`.
-/

open Set Diagram Knot
open scoped Manifold ContDiff

noncomputable section

namespace AdditionalLemmas

variable {C : Set (EuclideanSpace ℝ (Fin 3) × ℝ)} {s₀ s₁ : ℝ}

section Part

variable {n₀ n₁ n₂ : ℕ} {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {L₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₂}

/-- The part of the surface `C` between the heights `s₀` and `s₁` is the cobordism `E`, at another
scale. -/
def IsPart (E : LinkCobordism L₀ L₁) (C : Set (EuclideanSpace ℝ (Fin 3) × ℝ)) (s₀ s₁ : ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (x, s₀ + t * (s₁ - s₀)) ∈ C ↔ (x, t) ∈ E.carrier

theorem IsPart.left {S : LinkCobordism L₀ L₁} {S' : LinkCobordism L₁ L₂}
    (h : IsPart (S.stack S') C s₀ s₁) : IsPart S C s₀ ((s₀ + s₁) / 2) := by
  intro t ht x
  have h1 := h (t / 2) ⟨by linarith [ht.1], by linarith [ht.2]⟩ x
  rw [show s₀ + t / 2 * (s₁ - s₀) = s₀ + t * ((s₀ + s₁) / 2 - s₀) by ring] at h1
  refine h1.trans ?_
  show (t / 2 ≤ 1 / 2 ∧ (x, 2 * (t / 2)) ∈ S.carrier ∨
    1 / 2 ≤ t / 2 ∧ (x, 2 * (t / 2) - 1) ∈ S'.carrier) ↔ _
  rw [show 2 * (t / 2) = t by ring]
  refine ⟨?_, fun hx => .inl ⟨by linarith [ht.2], hx⟩⟩
  rintro (⟨-, hx⟩ | ⟨ht', hx⟩)
  · exact hx
  · obtain rfl : t = 1 := le_antisymm ht.2 (by linarith)
    obtain ⟨ε, hε, hb⟩ := S'.bottom'
    obtain ⟨ε', hε', hb'⟩ := S.top'
    rw [sub_self] at hx
    exact ((hb' 1 (by linarith)).1 x).2 (((hb 0 hε).1 x).1 hx)

theorem IsPart.right {S : LinkCobordism L₀ L₁} {S' : LinkCobordism L₁ L₂}
    (h : IsPart (S.stack S') C s₀ s₁) : IsPart S' C ((s₀ + s₁) / 2) s₁ := by
  intro t ht x
  have h1 := h ((t + 1) / 2) ⟨by linarith [ht.1], by linarith [ht.2]⟩ x
  rw [show s₀ + (t + 1) / 2 * (s₁ - s₀) = (s₀ + s₁) / 2 + t * (s₁ - (s₀ + s₁) / 2) by ring] at h1
  refine h1.trans ?_
  show ((t + 1) / 2 ≤ 1 / 2 ∧ (x, 2 * ((t + 1) / 2)) ∈ S.carrier ∨
    1 / 2 ≤ (t + 1) / 2 ∧ (x, 2 * ((t + 1) / 2) - 1) ∈ S'.carrier) ↔ _
  rw [show 2 * ((t + 1) / 2) - 1 = t by ring]
  refine ⟨?_, fun hx => .inr ⟨by linarith [ht.1], hx⟩⟩
  rintro (⟨ht', hx⟩ | ⟨-, hx⟩)
  · obtain rfl : t = 0 := le_antisymm (by linarith) ht.1
    obtain ⟨ε, hε, hb⟩ := S'.bottom'
    obtain ⟨ε', hε', hb'⟩ := S.top'
    rw [show (2 : ℝ) * ((0 + 1) / 2) = 1 by ring] at hx
    exact ((hb 0 hε).1 x).2 (((hb' 1 (by linarith)).1 x).1 hx)
  · exact hx

end Part

variable {X Y : Σ P : PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : LinkCobordism F.link G.link}

/-- The step `s` takes the dart or free loop `m` to the dart or free loop `m'`. -/
def Follows (s : MovieStep X Y) : Mark X → Mark Y → Prop
  | Sum.inl d, Sum.inl d' => s.dart d d'
  | Sum.inr l, Sum.inr l' => s.loop l l'
  | Sum.inr l, Sum.inl d' => s.loopDart l d'
  | Sum.inl d, Sum.inr l' => s.dartLoop d l'

/-- A step that follows a family of links takes marks to marks of the same component. -/
theorem component_eq {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.n}
    {e : Fin F.n ≃ Fin G.n} {s : MovieStep X Y} (h : TracksFamily F G Φ e s) {m : Mark X}
    {m' : Mark Y} (hm : Follows s m m') : component G m' = e (component F m) := by
  rcases m with d | l <;> rcases m' with d' | l'
  · exact ((h.1 d d').1 hm).1
  · exact (h.2.2.2 d l').1 hm
  · exact (h.2.2.1 l d').1 hm
  · exact (h.2.1 l l').1 hm

/-- The trace of a family of links is swept out by it. -/
theorem IsPart.isSwept (h : IsPart E C s₀ s₁)
    {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.n}
    {e : Fin F.n ≃ Fin G.n} (ht : IsTrace F G E Φ e) : IsSwept C s₀ s₁ Φ :=
  ⟨ht.1, fun t h' x => (h t h' x).trans (ht.2.2.2 t h' x)⟩

namespace Angle

variable (D : Angle C) (ε k : ℝ)

/-- The component of `F` at the mark `m` lies on the second part of the angle and the others on the
first, at the height `s`; it is the highest one, and the rays from its points end at the integer
`k`. -/
structure Holds (s : ℝ) (F : Frame X) (m : Mark X) : Prop where
  splits : D.Splits s F.link (component F m)
  isHighest : IsHighest ε F.link (component F m)
  endsAt : ∀ θ, D.EndsAt ε (F.link (component F m) θ, s) k

variable {D ε k}

/-- The conditions on the last link of a family are conditions on the frame where it ends. -/
theorem holds_of_trace {m : Mark X} {m' : Mark Y} (hE : IsPart E C s₀ s₁)
    {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.n}
    {e : Fin F.n ≃ Fin G.n} (ht : IsTrace F G E Φ e) (he : component G m' = e (component F m))
    (h : D.Holds ε k s₀ F m) (h1 : IsHighest ε (Φ 1) (component F m))
    (h2 : ∀ θ θ', D.EndsAt ε (Φ 0 (component F m) θ, s₀) k ↔
      D.EndsAt ε (Φ 1 (component F m) θ', s₁) k) : D.Holds ε k s₁ G m' := by
  have hG : ∀ j θ, G.link (e j) θ = Φ 1 j θ := fun j θ => (ht.2.2.1 j θ).symm
  have hs := (ht.2.1 ▸ h.splits : D.Splits s₀ (Φ 0) _).sweep (hE.isSwept ht)
    (right_mem_Icc.2 zero_le_one)
  rw [show s₀ + 1 * (s₁ - s₀) = s₁ by ring] at hs
  refine ⟨⟨fun θ => ?_, fun j hj θ => ?_⟩, fun j hj s t => ?_, fun θ => ?_⟩
  · rw [he, hG]
    exact hs.1 θ
  · obtain ⟨j, rfl⟩ := e.surjective j
    rw [hG]
    exact hs.2 j (fun h' => hj (by rw [he, h'])) θ
  · obtain ⟨j, rfl⟩ := e.surjective j
    rw [he, hG, hG]
    exact h1 j (fun h' => hj (by rw [he, h'])) s t
  · rw [he, hG]
    exact (h2 0 θ).1 (by rw [ht.2.1]; exact h.endsAt 0)

/-- **Along an isotopy of the plane the integer stays the same.** -/
theorem Holds.isotopy {m : Mark X} {m' : Mark Y} {s : MovieStep X Y} (h : D.Holds ε k s₀ F m)
    (hε : |ε| = 1) (hE : IsPart E C s₀ s₁) (hs : IsIsotopyStep F G E s) (hm : Follows s m m') :
    D.Holds ε k s₁ G m' := by
  obtain ⟨Φ, e, ht, hD, hT⟩ := hs
  have h0 : IsHighest ε (Φ 0) (component F m) := by rw [ht.2.1]; exact h.isHighest
  refine holds_of_trace hE ht (component_eq hT hm) h
    (h0.family ht.1 hD (fun h' => by simp [h'] at hε) (right_mem_Icc.2 zero_le_one)) fun θ θ' => ?_
  exact endsAt_iff_of_isotopy (by rw [ht.2.1]; exact h.splits) (hE.isSwept ht) hε hD h0 θ θ'

/-- A planar isotopy between frames of one code keeps all marks. -/
theorem Holds.planarIsotopy {F G : Frame X} {E : LinkCobordism F.link G.link} {m : Mark X}
    (h : D.Holds ε k s₀ F m) (hε : |ε| = 1) (hE : IsPart E C s₀ s₁) (hs : IsPlanarIsotopy F G E) :
    D.Holds ε k s₁ G m :=
  h.isotopy hε hE hs (by rcases m with d | l <;> rfl)

/-- **A Reidemeister move to or from a diagram without crossings does not change the integer**, if
the component is the highest one before and after it. -/
theorem Holds.reidemeister {m : Mark X} {m' : Mark Y} {s : MovieStep X Y} (h : D.Holds ε k s₀ F m)
    (hε : |ε| = 1) (hE : IsPart E C s₀ s₁) (hs : IsReidemeisterStep F G E s) (hm : Follows s m m')
    (h0 : X.1.numCrossings = 0 ∨ Y.1.numCrossings = 0) (h1 : IsHighest ε G.link (component G m')) :
    D.Holds ε k s₁ G m' := by
  obtain ⟨Φ, e, Q, c, r, t₀, ht, hQ, -, -, -, hU, hmove, hT⟩ := hs
  have he := component_eq hT hm
  have hG : ∀ j θ, G.link (e j) θ = Φ 1 j θ := fun j θ => (ht.2.2.1 j θ).symm
  have h1' : IsHighest ε (Φ 1) (component F m) := fun j hj s t hp => by
    have := h1 (e j) (fun h' => hj (e.injective (h'.trans he))) s t
    rw [he, hG, hG] at this
    exact this hp
  have hcr : F.diagram.crossings = ∅ ∨ Q.crossings = ∅ := by
    refine h0.imp (crossings_eq_empty F) fun h0 => ?_
    refine eq_empty_of_forall_notMem fun x ⟨i, j, s, t, hi, hj, hne⟩ => ?_
    refine eq_empty_iff_forall_notMem.1 (crossings_eq_empty G h0) x ⟨e i, e j, s, t, ?_, ?_,
      fun h' => hne ⟨e.injective h'.1, h'.2⟩⟩
    · rw [G.isProjectionOf.1, hG, ← hQ.1, hi]
    · rw [G.isProjectionOf.1, hG, ← hQ.1, hj]
  obtain ⟨θ₀, hθ₀⟩ := exists_notMem_disc hmove hcr (component F m)
  rw [F.isProjectionOf.1] at hθ₀
  refine holds_of_trace hE ht he h h1' fun θ θ' => ?_
  exact endsAt_iff_of_disc (U := Metric.closedBall c r) (θ₀ := θ₀) (by rw [ht.2.1]; exact h.splits)
    (hE.isSwept ht) hε (by rw [ht.2.1]; exact hU) (by rw [ht.2.1]; exact hθ₀)
    (by rw [ht.2.1]; exact h.isHighest) h1' θ θ'

/-- The integer along the piece of a step that is an isotopy of the plane. -/
theorem Holds.isotopyPiece {m : Mark X} {m' : Mark Y} {s : MovieStep X Y} (h : D.Holds ε k s₀ F m)
    (hε : |ε| = 1) (hE : IsPart E C s₀ s₁) (hs : s.IsPiece F G E) (hk : s.kind = .isotopy)
    (hm : Follows s m m') : D.Holds ε k s₁ G m' := by
  obtain ⟨F', G', I, E', I', h1, h2, h3, rfl⟩ := hs
  rw [MovieStep.IsRealizedBy, hk] at h2
  exact ((h.planarIsotopy hε hE.left.left h1).isotopy hε hE.left.right h2 hm).planarIsotopy hε
    hE.right h3

/-- The integer along the piece of a step that is a Reidemeister move. -/
theorem Holds.reidemeisterPiece {m : Mark X} {m' : Mark Y} {s : MovieStep X Y}
    (h : D.Holds ε k s₀ F m) (hε : |ε| = 1) (hE : IsPart E C s₀ s₁) (hs : s.IsPiece F G E)
    (hk : s.kind = .reidemeister) (hm : Follows s m m')
    (h0 : X.1.numCrossings = 0 ∨ Y.1.numCrossings = 0)
    (h1 : ∀ G : Frame Y, IsHighest ε G.link (component G m')) : D.Holds ε k s₁ G m' := by
  obtain ⟨F', G', I, E', I', h2, h3, h4, rfl⟩ := hs
  rw [MovieStep.IsRealizedBy, hk] at h3
  exact ((h.planarIsotopy hε hE.left.left h2).reidemeister hε hE.left.right h3 hm h0
    (h1 G')).planarIsotopy hε hE.right h4

end Angle

end AdditionalLemmas

end
