/-
The drawing of a link that is straightened about a move.
-/
import Canon.FoamCategories.Ball.Proofs.GluedDrawings
import Canon.FoamCategories.Ball.Proofs.RoundMoves.InnerPiece

/-!
# Straightened drawings

The straightened stubs and the segments in the disc of a move, on the chart followed by the
straightening, run along the part of the link over a round disc.  Glued to segments along the rest
they make a drawing of the link that has the segments of the move in the disc of the move.

## Main results

* `FloerLinks.RoundMoves.Straightened.exists_innerDiagram`: a diagram with the inner part.
* `FloerLinks.RoundMoves.Straightened.exists_drawn`: the drawing.
-/

open Set GlFoam FoamCat
open AffineMap (lineMap)
open FloerLinks.MovePlacement FloerLinks.MorseFlat FloerLinks.Adapted
open scoped Manifold ContDiff

noncomputable section

namespace FloerLinks.RoundMoves

/-- Where two segments of a drawn diagram meet off their crossing the link is at one point. -/
theorem eq_of_lineMap_eq {D : DrawnDiagram} {n : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {comp : Fin D.numEdges → Fin n} {u : Fin D.numEdges → ℝ → ℝ}
    (hnext : ∀ e e', D.tail e' = D.head e → L (comp e') (u e' 0) = L (comp e) (u e 1))
    {e e' : Fin D.numEdges}
    (hcross : ∀ x, ¬(D.overEdge x = e ∧ D.underEdge x = e') ∧
      ¬(D.overEdge x = e' ∧ D.underEdge x = e))
    {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (h : lineMap (D.tail e) (D.head e) s = lineMap (D.tail e') (D.head e') s') :
    L (comp e) (u e s) = L (comp e') (u e' s') := by
  rcases eq_or_ne e e' with rfl | hne
  · rw [AffineMap.lineMap_injective ℝ (D.tail_ne_head e) h]
  obtain ⟨h₁, h₂⟩ := D.meet e e' hne hcross
    (show lineMap (D.tail e) (D.head e) s ∈ _ from
      ⟨segment_eq_image_lineMap ℝ (D.tail e) (D.head e) ▸ mem_image_of_mem _ hs,
        h ▸ segment_eq_image_lineMap ℝ (D.tail e') (D.head e') ▸ mem_image_of_mem _ hs'⟩)
  have key : ∀ {a : Fin D.numEdges} {t : ℝ} {z : ℝ × ℝ}, lineMap (D.tail a) (D.head a) t = z →
      (z = D.tail a → t = 0) ∧ (z = D.head a → t = 1) := fun {a t z} hz =>
    ⟨fun e => AffineMap.lineMap_injective ℝ (D.tail_ne_head a)
        (by rw [hz, e, AffineMap.lineMap_apply_zero]),
      fun e => AffineMap.lineMap_injective ℝ (D.tail_ne_head a)
        (by rw [hz, e, AffineMap.lineMap_apply_one])⟩
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact absurd (D.tail_injective (h₁.symm.trans h₂)) hne
  · rw [(key rfl).1 h₁, (key h.symm).2 h₂]
    exact hnext e' e (h₁.symm.trans h₂)
  · rw [(key rfl).2 h₁, (key h.symm).1 h₂]
    exact (hnext e e' (h₂.symm.trans h₁)).symm
  · exact absurd (D.head_injective (h₁.symm.trans h₂)) hne

namespace Straightened

variable {X : DrawnDiagram} {m : ℕ} {U Q V : Set (ℝ × ℝ)} {o : ℝ × ℝ} {ρ : ℝ}
  {k : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hs : Straightened X m U Q V o ρ k)
  {n : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {c : ℝ × ℝ} {r : ℝ} (hX : Draws X L h) (hXA : CrossingsApart X)
  (hV : h '' V = roundDisc c r) (hL : CrossesRim L c r)
  {D : DrawnDiagram} {m₁ : ℕ} (hDA : CrossingsApart D) (hfit : FitsDisc D (roundDisc o ρ) m₁)
  (hhull : ∀ x : Fin D.numCrossings, (x : ℕ) < m₁ →
    Disjoint (convexHull ℝ (corners D x)) (roundDisc o ρ))
  {H : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
  (hHU : H '' roundDisc o ρ = roundDisc c r)
  (heq : EqOn (k.trans h) H (frontier (roundDisc o ρ))) {co : Fin D.numEdges → Fin n}
  {uo : Fin D.numEdges → ℝ → ℝ}
  (hout : RunsAlong D (fun e => ¬InDisc D (roundDisc o ρ) e) L H
    (interior (roundDisc c r))ᶜ co uo)
include hs hX hXA hV hL hDA hfit hhull hHU heq hout

/-- **The inner diagram.**  A diagram has in the round disc the segments along the straightened
stubs and those of the move, and these run along the link over the disc. -/
theorem exists_innerDiagram : ∃ E : DrawnDiagram, CrossingsApart E ∧
    FitsDisc E (roundDisc o ρ) m₁ ∧
    (∃ ci ui, RunsAlong E (InDisc E (roundDisc o ρ)) L (k.trans h) (roundDisc c r) ci ui) ∧
    SameInside X E U m m₁ ∧
    {x | ∃ e, InDisc E (roundDisc o ρ) e ∧ ¬InDisc E U e ∧ x = (E.tail e, E.head e)} =
      range hs.ends ∧
    (∀ e, InDisc E (roundDisc o ρ) e →
      InDisc E U e ∨ segment ℝ (E.tail e) (E.head e) ∩ interior U = ∅) ∧
    ∀ x : Fin E.numCrossings, m₁ ≤ (x : ℕ) →
      InDisc E U (E.overEdge x) ∧ InDisc E U (E.underEdge x) := by
  classical
  set P := hs.whole hX hV hL hfit hhull hHU heq hout
  obtain ⟨E, e₀, f₀, hn, hET, hEX, hval⟩ : ∃ (E : DrawnDiagram)
      (e₀ : {e // ¬InDisc D (roundDisc o ρ) e} ⊕ ((Stub X U × Bool) ⊕ {f // InDisc X U f}) ≃
        Fin E.numEdges)
      (f₀ : Fin m₁ ⊕ (Empty ⊕ Fin (X.numCrossings - m)) ≃ Fin E.numCrossings),
      E.numCrossings = m₁ + (X.numCrossings - m) ∧
      (∀ a, E.tail (e₀ a) = P.tail a ∧ E.head (e₀ a) = P.head a) ∧
      (∀ y, E.overEdge (f₀ y) = e₀ (P.overEdge y) ∧ E.underEdge (f₀ y) = e₀ (P.underEdge y)) ∧
      (∀ y, (f₀ (.inl y) : ℕ) = y) ∧ ∀ j, (f₀ (.inr (.inr j)) : ℕ) = m₁ + j := by
    let ei := Finite.equivFin ({e // ¬InDisc D (roundDisc o ρ) e} ⊕
      ((Stub X U × Bool) ⊕ {f // InDisc X U f}))
    let fi : Fin m₁ ⊕ (Empty ⊕ Fin (X.numCrossings - m)) ≃ Fin (m₁ + (X.numCrossings - m)) :=
      (Equiv.sumCongr (Equiv.refl _) (Equiv.emptySum Empty _)).trans finSumFinEquiv
    exact ⟨P.toDiagram (hs.whole_isClosed hX hV hL hfit hhull hHU heq hout) ei fi, ei, fi, rfl,
      fun a => ⟨congrArg P.tail (ei.symm_apply_apply a), congrArg P.head (ei.symm_apply_apply a)⟩,
      fun y => ⟨congrArg (fun z => ei (P.overEdge z)) (fi.symm_apply_apply y),
        congrArg (fun z => ei (P.underEdge z)) (fi.symm_apply_apply y)⟩,
      fun y => congrArg Fin.val (show fi (.inl y) = Fin.castAdd _ y from
        finSumFinEquiv_apply_left y),
      fun j => congrArg Fin.val (show fi (.inr (.inr j)) = Fin.natAdd _ j from
        finSumFinEquiv_apply_right j)⟩
  have hcases : ∀ x : Fin E.numCrossings, (∃ y : Fin m₁, x = f₀ (.inl y) ∧ (x : ℕ) = y) ∨
      ∃ j, x = f₀ (.inr (.inr j)) ∧ (x : ℕ) = m₁ + j := fun x => by
    obtain ⟨y | (⟨⟨⟩⟩ | j), rfl⟩ := f₀.surjective x
    exacts [.inl ⟨y, rfl, hval.1 y⟩, .inr ⟨j, rfl, hval.2 j⟩]
  have houter : ∀ d, ¬InDisc E (roundDisc o ρ) (e₀ (.inl d)) := fun d => by
    show ¬(E.tail _ ∈ _ ∧ E.head _ ∈ _)
    rw [(hET _).1, (hET _).2]
    exact d.2
  have hinner : ∀ a, InDisc E (roundDisc o ρ) (e₀ (.inr a)) := fun a => by
    show E.tail _ ∈ _ ∧ E.head _ ∈ _
    rw [(hET _).1, (hET _).2]
    exact hs.inner_inside a
  have hmove : ∀ g, InDisc E U (e₀ (.inr (.inr g))) := fun g => by
    show E.tail _ ∈ _ ∧ E.head _ ∈ _
    rw [(hET _).1, (hET _).2]
    exact g.2
  have hstub : ∀ p, ¬InDisc E U (e₀ (.inr (.inl p))) := fun p => by
    show ¬(E.tail _ ∈ _ ∧ E.head _ ∈ _)
    rw [(hET _).1, (hET _).2]
    rintro ⟨h₁, h₂⟩
    exact (hs.piece.tail_ne_head p) ((hs.eq_near_of_mem (left_mem_segment ℝ _ _) h₁).2.trans
      (hs.eq_near_of_mem (right_mem_segment ℝ _ _) h₂).2.symm)
  refine ⟨E, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · -- crossings are apart
    intro e e' hee
    obtain ⟨a, rfl⟩ := e₀.surjective e
    obtain ⟨b, rfl⟩ := e₀.surjective e'
    rw [(hET a).2, (hET b).1] at hee
    have hp : ∀ p, E.IsPlain (e₀ (.inr (.inl p))) := fun p x => by
      rcases hcases x with ⟨y, rfl, -⟩ | ⟨j, rfl, -⟩ <;>
        simp [hEX, P, whole, Piece.glue, inner, e₀.injective.eq_iff]
    rcases a with d | (p | g)
    · rcases b with d' | (p | g')
      · refine (hDA d.1 d'.1 hee).imp (fun hpl x => ?_) (fun hpl x => ?_) <;>
          rcases hcases x with ⟨y, rfl, -⟩ | ⟨j, rfl, -⟩ <;>
          simp [hEX, P, whole, Piece.glue, outerPiece, Piece.ofDiagram, e₀.injective.eq_iff,
            ← Subtype.val_inj, hpl _]
      · exact .inr (hp p)
      · have hd : X.tail g'.1 = D.head d.1 := hee
        exact absurd (hd ▸ hs.disc_subset g'.2.1)
          (notMem_interior_of_not_inDisc hfit d.2 (right_mem_segment ℝ _ _))
    · exact .inl (hp p)
    · rcases b with d' | (p | g')
      · have hd : D.tail d'.1 = X.head g.1 := hee
        exact absurd (hd ▸ hs.disc_subset g.2.2)
          (notMem_interior_of_not_inDisc hfit d'.2 (left_mem_segment ℝ _ _))
      · exact .inr (hp p)
      · refine (hXA g.1 g'.1 hee).imp (fun hpl x => ?_) (fun hpl x => ?_) <;>
          rcases hcases x with ⟨y, rfl, -⟩ | ⟨j, rfl, -⟩ <;>
          simp [hEX, P, whole, Piece.glue, inner, movePiece, Piece.ofDiagram,
            e₀.injective.eq_iff, ← Subtype.val_inj, hpl _]
  · omega
  · intro e
    obtain ⟨d | a, rfl⟩ := e₀.surjective e
    · refine .inr ?_
      rw [(hET _).1, (hET _).2]
      exact eq_empty_iff_forall_notMem.2 fun z hz =>
        notMem_interior_of_not_inDisc hfit d.2 hz.1 hz.2
    · exact .inl (hinner a)
  · intro x hx
    rcases hcases x with ⟨y, rfl, -⟩ | ⟨j, rfl, hv⟩
    · simp only [corners, hEX, hET]
      exact hfit.2.2.1 (Fin.castLE hfit.1 y) y.2
    · omega
  · intro x hx
    rcases hcases x with ⟨y, rfl, hv⟩ | ⟨j, rfl, -⟩
    · omega
    · rw [(hEX _).1, (hEX _).2]
      exact ⟨hinner _, hinner _⟩
  · -- the inner segments run along the link
    obtain ⟨-, -, comp, u, hu, hnext, hcov, hover⟩ := id hX
    choose φ hφc hφm hmaps hφ using hs.exists_param
    let ed : (Stub X U × Bool) ⊕ {f // InDisc X U f} → Fin X.numEdges :=
      Sum.elim (fun p => p.1.edge) fun g => g.1
    let par : (Stub X U × Bool) ⊕ {f // InDisc X U f} → ℝ → ℝ := Sum.elim φ fun _ => id
    have hpar : ∀ a, ContinuousOn (par a) (Icc 0 1) ∧ StrictMonoOn (par a) (Icc 0 1) ∧
        MapsTo (par a) (Icc 0 1) (Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1,
          k (lineMap (hs.inner.tail a) (hs.inner.head a) t) =
            lineMap (X.tail (ed a)) (X.head (ed a)) (par a t) := by
      rintro (p | g)
      · exact ⟨hφc p, hφm p, hmaps p, hφ p⟩
      · refine ⟨continuousOn_id, strictMonoOn_id, mapsTo_id _, fun t ht => hs.fixed ?_⟩
        exact interior_subset (hs.body.subset (hs.strictConvex.convex.segment_subset g.2.1 g.2.2
          (segment_eq_image_lineMap ℝ (X.tail g.1) (X.head g.1) ▸ mem_image_of_mem _ ht)))
    refine ⟨fun i => Sum.elim (fun d => co d.1) (fun a => comp (ed a)) (e₀.symm i),
      fun i => Sum.elim (fun d => uo d.1) (fun a t => u (ed a) (par a t)) (e₀.symm i),
      fun i hi => ?_, fun i i' hi hi' hii => ?_, fun i θ hθ => ?_,
      fun x hxo hxu s hs' s' hs'' hss => ?_⟩
    · obtain ⟨d | a, rfl⟩ := e₀.surjective i
      · exact absurd hi (houter d)
      obtain ⟨hc, hm, hmt, hk⟩ := hpar a
      obtain ⟨huc, hum, hup⟩ := hu (ed a)
      simp only [Equiv.symm_apply_apply, Sum.elim_inr]
      refine ⟨huc.comp hc hmt, hum.comp hm hmt, fun t ht => ?_⟩
      rw [hup _ (hmt ht), ← hk t ht, (hET _).1, (hET _).2]
      rfl
    · obtain ⟨d | a, rfl⟩ := e₀.surjective i
      · exact absurd hi (houter d)
      obtain ⟨d | b, rfl⟩ := e₀.surjective i'
      · exact absurd hi' (houter d)
      simp only [Equiv.symm_apply_apply, Sum.elim_inr]
      have h0 := left_mem_Icc.2 (zero_le_one' ℝ)
      have h1 := right_mem_Icc.2 (zero_le_one' ℝ)
      rw [(hET _).1, (hET _).2] at hii
      have hP : lineMap (X.tail (ed b)) (X.head (ed b)) (par b 0) =
          lineMap (X.tail (ed a)) (X.head (ed a)) (par a 1) := by
        rw [← (hpar b).2.2.2 0 h0, ← (hpar a).2.2.2 1 h1, AffineMap.lineMap_apply_zero,
          AffineMap.lineMap_apply_one]
        exact congrArg k hii
      by_cases hboth : InDisc X U (ed a) ∧ InDisc X U (ed b)
      · rcases a with p | g
        · exact absurd hboth.1 p.1.not_inDisc
        rcases b with p | g'
        · exact absurd hboth.2 p.1.not_inDisc
        exact hnext g.1 g'.1 hii
      refine eq_of_lineMap_eq hnext (fun x => ?_) ((hpar b).2.2.1 h0) ((hpar a).2.2.1 h1) hP
      -- no crossing of two segments in the disc is meant
      have hz : lineMap (X.tail (ed a)) (X.head (ed a)) (par a 1) ∈ V := by
        rw [← (hpar a).2.2.2 1 h1, AffineMap.lineMap_apply_one]
        exact hs.image_disc.subset (mem_image_of_mem k (hs.inner_inside a).2)
      have hcross : (X.overEdge x = ed b ∧ X.underEdge x = ed a) ∨
          (X.overEdge x = ed a ∧ X.underEdge x = ed b) → False := fun hx => by
        have hp : Placement.IsCrossPoint X x
            (lineMap (X.tail (ed a)) (X.head (ed a)) (par a 1)) := by
          have ha := mem_image_of_mem (lineMap (X.tail (ed a)) (X.head (ed a))) ((hpar a).2.2.1 h1)
          have hb := mem_image_of_mem (lineMap (X.tail (ed b)) (X.head (ed b))) ((hpar b).2.2.1 h0)
          rw [hP] at hb
          rw [← segment_eq_image_lineMap] at ha hb
          rcases hx with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
          exacts [⟨h₁.symm ▸ hb, h₂.symm ▸ ha⟩, ⟨h₁.symm ▸ ha, h₂.symm ▸ hb⟩]
        by_cases hU : lineMap (X.tail (ed a)) (X.head (ed a)) (par a 1) ∈ U
        · obtain ⟨h₁, h₂⟩ := hs.fit.2.2.2 x
            (EventValues.le_of_crossPoint_mem hs.strictConvex hs.interior_nonempty hs.fit hp hU)
          rcases hx with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
          exacts [hboth ⟨e₂ ▸ h₂, e₁ ▸ h₁⟩, hboth ⟨e₁ ▸ h₁, e₂ ▸ h₂⟩]
        · exact hs.avoids.crossing_notMem x _ hp hU hz
      exact ⟨fun hx => hcross (.inl hx), fun hx => hcross (.inr hx)⟩
    · obtain ⟨e, s, hs', he⟩ := hcov i θ
      have hp := congrArg planeProj he
      rw [(hu e).2.2 s hs'] at hp
      rw [hp, ← hV, h.injective.mem_set_image] at hθ
      have hseg : lineMap (X.tail e) (X.head e) s ∈ segment ℝ (X.tail e) (X.head e) :=
        segment_eq_image_lineMap ℝ (X.tail e) (X.head e) ▸ mem_image_of_mem _ hs'
      by_cases hin : InDisc X U e
      · refine ⟨e₀ (.inr (.inr ⟨e, hin⟩)), hinner _, s, hs', ?_⟩
        simpa [ed, par] using he
      obtain ⟨x, hxe, hx⟩ := hs.exists_stub_of_mem hin hseg hθ
      obtain ⟨b, y, hy, hyz⟩ := hs.exists_mem_image hx hθ
      rw [segment_eq_image_lineMap] at hy
      obtain ⟨t, ht, rfl⟩ := hy
      refine ⟨e₀ (.inr (.inl (x, b))), hinner _, t, ht, ?_⟩
      simp only [Equiv.symm_apply_apply, Sum.elim_inr, ed, par, Sum.elim_inl]
      rw [he]
      have hyz' := (hφ (x, b) t ht).symm.trans hyz
      subst hxe
      rw [AffineMap.lineMap_injective ℝ (X.tail_ne_head _) hyz']
    · rcases hcases x with ⟨y, rfl, -⟩ | ⟨j, rfl, -⟩
      · rw [(hEX _).1] at hxo
        exact absurd hxo (houter _)
      simp only [(hEX _).1, (hEX _).2, (hET _).1, (hET _).2] at hss ⊢
      simp only [P, whole, Piece.glue, inner, movePiece, Piece.ofDiagram, Sum.map_inr,
        Sum.elim_inr, Equiv.symm_apply_apply, ed, par, id] at hss ⊢
      exact hover (moveIndex j) s hs' s' hs'' hss
  · ext z
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact ⟨e₀ (.inr (.inr ⟨f, hf⟩)), hmove _, by rw [(hET _).1, (hET _).2]; rfl⟩
    · rintro ⟨e, he, rfl⟩
      obtain ⟨d | (p | g), rfl⟩ := e₀.surjective e
      · exact absurd ⟨interior_subset (hs.disc_subset he.1), interior_subset (hs.disc_subset he.2)⟩
          (houter d)
      · exact absurd he (hstub p)
      · exact ⟨g.1, g.2, by rw [(hET _).1, (hET _).2]; rfl⟩
  · show X.numCrossings + m₁ = E.numCrossings + m
    have := hs.fit.1
    omega
  · intro x x' hx hxx
    rcases hcases x' with ⟨y, rfl, hv⟩ | ⟨j, rfl, hv⟩
    · omega
    obtain rfl : x = moveIndex j := Fin.ext (show (x : ℕ) = m + j by omega)
    simp only [(hEX _).1, (hEX _).2, (hET _).1, (hET _).2]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · ext z
    constructor
    · rintro ⟨e, he, he', rfl⟩
      obtain ⟨d | (p | g), rfl⟩ := e₀.surjective e
      · exact absurd he (houter d)
      · exact ⟨p, by rw [(hET _).1, (hET _).2]; rfl⟩
      · exact absurd (hmove g) he'
    · rintro ⟨p, rfl⟩
      exact ⟨e₀ (.inr (.inl p)), hinner _, hstub p, by rw [(hET _).1, (hET _).2]; rfl⟩
  · intro e he
    obtain ⟨d | (p | g), rfl⟩ := e₀.surjective e
    · exact absurd he (houter d)
    · refine .inr ?_
      rw [(hET _).1, (hET _).2]
      exact eq_empty_iff_forall_notMem.2 fun z hz => hs.notMem_interior hz.1 hz.2
    · exact .inl (hmove g)
  · intro x hx
    rcases hcases x with ⟨y, rfl, hv⟩ | ⟨j, rfl, -⟩
    · omega
    · rw [(hEX _).1, (hEX _).2]
      exact ⟨hmove _, hmove _⟩

section Drawn

variable {L₀ : Canon.Link} (hL₀ : L₀.IsGeneric) (hDu : D.IsUncoloured)
include hL₀ hDu

omit hX hL hout in
/-- **The straightened drawing.**  Outer segments along a link and the straightened inner part
make a drawing that has outside the disc of the move the outer segments and those along stubs. -/
theorem exists_drawn (hX : Draws X (Knot.Link.ofPeriodOne L₀ (Equiv.refl _)) h)
    (hL : CrossesRim (Knot.Link.ofPeriodOne L₀ (Equiv.refl _)) c r)
    (hH : ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = H x)
    {co : Fin D.numEdges → Fin L₀.numComponents} {uo : Fin D.numEdges → ℝ → ℝ}
    (hout : RunsAlong D (fun e => ¬InDisc D (roundDisc o ρ) e)
      (Knot.Link.ofPeriodOne L₀ (Equiv.refl _)) H (interior (roundDisc c r))ᶜ co uo) :
    ∃ A : LocalMaps.Drawn L₀, AgreeOutside D A.diagram (roundDisc o ρ) m₁ ∧
      TouchesRimAtEnds A.diagram (roundDisc o ρ) ∧
      EqOn A.chart H (interior (roundDisc o ρ))ᶜ ∧ EqOn A.chart (k.trans h) (roundDisc o ρ) ∧
      A.chart '' roundDisc o ρ = roundDisc c r ∧ FitsDisc A.diagram U m₁ ∧
      SameInside X A.diagram U m m₁ ∧
      {x | ∃ e, ¬InDisc A.diagram U e ∧ x = (A.diagram.tail e, A.diagram.head e)} =
        {x | ∃ e, ¬InDisc D (roundDisc o ρ) e ∧ x = (D.tail e, D.head e)} ∪ range hs.ends := by
  obtain ⟨E, hEA, hEfit, ⟨ci, ui, hinn⟩, hXE, hstubs, hEseg, hEcr⟩ :=
    hs.exists_innerDiagram hX hXA hV hL hDA hfit hhull hHU heq hout
  have hr := hL.radius_pos.ne'
  obtain ⟨A, hag, hsame, hrim, heqH, heqg, himg⟩ := LocalMaps.exists_drawn_glued hL₀ hs.radius_pos
    hL hDu hDA hfit hEA hEfit
    (.inr fun x hx => (hhull x hx).mono_left (subset_convexHull ℝ _)) hH hHU
    (hs.chart_image_disc hV) heq (fun e _ => ⟨co e⟩) (fun f _ => ⟨ci f⟩)
    (fun _ => ⟨co, uo, by rwa [← LocalMaps.interior_roundDisc_eq hr]⟩)
    fun _ => ⟨ci, ui, hinn⟩
  have hsub : U ⊆ roundDisc o ρ := fun z hz => interior_subset (hs.disc_subset hz)
  have hnum : E.numCrossings = A.diagram.numCrossings := by
    have := hsame.2.1
    omega
  refine ⟨A, hag, hrim, heqH, heqg, himg, ⟨hag.2.2.2.2.2.2.1.1, fun e => ?_, fun x hx => ?_,
    fun x hx => ?_⟩, ⟨?_, ?_, fun x x' hx hxx => ?_⟩, ?_⟩
  · by_cases he : InDisc A.diagram (roundDisc o ρ) e
    · obtain ⟨e', he', hx⟩ := hsame.1.symm.subset ⟨e, he, rfl⟩
      obtain ⟨ht, hh⟩ : A.diagram.tail e = E.tail e' ∧ A.diagram.head e = E.head e' :=
        Prod.mk.inj hx
      unfold InDisc
      rw [ht, hh]
      exact hEseg e' he'
    · exact .inr (eq_empty_iff_forall_notMem.2 fun z hz => notMem_interior_of_not_inDisc
        hag.2.2.2.2.2.2.1 he hz.1 (interior_mono hsub hz.2))
  · exact eq_empty_iff_forall_notMem.2 fun z hz => eq_empty_iff_forall_notMem.1
      (hag.2.2.2.2.2.2.1.2.2.1 x hx) z ⟨hz.1, interior_mono hsub hz.2⟩
  · obtain ⟨e₁, e₂, e₃, e₄⟩ := hsame.2.2 (Fin.cast hnum.symm x) x hx rfl
    unfold InDisc
    rw [← e₁, ← e₂, ← e₃, ← e₄]
    exact hEcr _ hx
  · rw [hXE.1]
    ext z
    constructor
    · rintro ⟨e, he, rfl⟩
      obtain ⟨e', he', hx⟩ := hsame.1.subset ⟨e, ⟨hsub he.1, hsub he.2⟩, rfl⟩
      obtain ⟨ht, hh⟩ : E.tail e = A.diagram.tail e' ∧ E.head e = A.diagram.head e' :=
        Prod.mk.inj hx
      exact ⟨e', ⟨ht ▸ he.1, hh ▸ he.2⟩, hx⟩
    · rintro ⟨e, he, rfl⟩
      obtain ⟨e', he', hx⟩ := hsame.1.symm.subset ⟨e, ⟨hsub he.1, hsub he.2⟩, rfl⟩
      obtain ⟨ht, hh⟩ : A.diagram.tail e = E.tail e' ∧ A.diagram.head e = E.head e' :=
        Prod.mk.inj hx
      exact ⟨e', ⟨ht ▸ he.1, hh ▸ he.2⟩, hx⟩
  · have := hXE.2.1
    omega
  · obtain ⟨e₁, e₂, e₃, e₄⟩ := hXE.2.2 x (Fin.cast hnum.symm x') hx hxx
    obtain ⟨f₁, f₂, f₃, f₄⟩ := hsame.2.2 (Fin.cast hnum.symm x') x'
      (show m₁ ≤ (x' : ℕ) by omega) rfl
    exact ⟨e₁.trans f₁, e₂.trans f₂, e₃.trans f₃, e₄.trans f₄⟩
  · rw [← hstubs]
    ext z
    constructor
    · rintro ⟨e, he, rfl⟩
      by_cases hin : InDisc A.diagram (roundDisc o ρ) e
      · obtain ⟨e', he', hx⟩ := hsame.1.symm.subset ⟨e, hin, rfl⟩
        obtain ⟨ht, hh⟩ : A.diagram.tail e = E.tail e' ∧ A.diagram.head e = E.head e' :=
          Prod.mk.inj hx
        exact .inr ⟨e', he', fun h => he ⟨ht ▸ h.1, hh ▸ h.2⟩, hx⟩
      · exact .inl (hag.2.2.2.2.2.2.2.1.symm.subset ⟨e, hin, rfl⟩)
    · rintro (hz | ⟨e, he, he', rfl⟩)
      · obtain ⟨e, he, rfl⟩ := hag.2.2.2.2.2.2.2.1.subset hz
        exact ⟨e, fun h => he ⟨hsub h.1, hsub h.2⟩, rfl⟩
      · obtain ⟨e₁, he₁, hx⟩ := hsame.1.subset ⟨e, he, rfl⟩
        obtain ⟨ht, hh⟩ : E.tail e = A.diagram.tail e₁ ∧ E.head e = A.diagram.head e₁ :=
          Prod.mk.inj hx
        exact ⟨e₁, fun h => he' ⟨ht ▸ h.1, hh ▸ h.2⟩, hx⟩

end Drawn

end Straightened

end FloerLinks.RoundMoves

end
