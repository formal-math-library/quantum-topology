/-
A diagram of straightened stubs, the segments in the disc of a move and outer segments.
-/
import Canon.FoamCategories.Ball.Proofs.RoundMoves.OuterEnds

/-!
# The inner part of a straightened drawing

The segments of a diagram in the disc of a move and the segments along its straightened stubs make
a piece in the round disc, which is closed by segments that run along the link outside.

## Main definitions

* `FloerLinks.RoundMoves.Straightened.inner`: the piece in the round disc.
* `FloerLinks.RoundMoves.Straightened.whole`: with the segments outside.

## Main results

* `FloerLinks.RoundMoves.Straightened.whole_isClosed`: the whole piece is closed.
-/

open Set GlFoam FoamCat
open AffineMap (lineMap)
open FloerLinks.MovePlacement FloerLinks.MorseFlat FloerLinks.Adapted
open scoped Manifold ContDiff

noncomputable section

namespace FloerLinks.MovePlacement.Piece

/-- A piece of finitely many segments each of which is followed by one is closed. -/
theorem isClosed_of_forall_next {ι κ : Type} [Finite ι] (P : Piece ι κ)
    (h : ∀ e, ∃ e', P.tail e' = P.head e) : P.IsClosed := by
  choose f hf using h
  have hinj : Function.Injective f := fun a b e =>
    P.head_injective ((hf a).symm.trans (e ▸ hf b))
  refine ⟨fun e => ⟨f e, hf e⟩, fun e => ?_⟩
  obtain ⟨a, rfl⟩ := Finite.surjective_of_injective hinj e
  exact ⟨a, (hf a).symm⟩

end FloerLinks.MovePlacement.Piece

namespace FloerLinks.RoundMoves.Straightened

variable {X : DrawnDiagram} {m : ℕ} {U Q V : Set (ℝ × ℝ)} {o : ℝ × ℝ} {ρ : ℝ}
  {k : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hs : Straightened X m U Q V o ρ k)
include hs

/-- A crossing is of two segments in the disc exactly if it is numbered from `m` on. -/
theorem le_of_inDisc {c : Fin X.numCrossings} (h : InDisc X U (X.overEdge c)) : m ≤ (c : ℕ) := by
  by_contra hlt
  obtain ⟨y, hy⟩ : (openSegment ℝ (X.tail (X.overEdge c)) (X.head (X.overEdge c))).Nonempty :=
    ⟨_, 2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num, rfl⟩
  exact eq_empty_iff_forall_notMem.1 (hs.fit.2.2.1 c (not_le.1 hlt)) y
    ⟨convexHull_mono (s := {X.tail (X.overEdge c), X.head (X.overEdge c)})
      (by simp [corners, insert_subset_iff])
      (convexHull_pair (𝕜 := ℝ) (X.tail (X.overEdge c)) (X.head (X.overEdge c)) ▸
        openSegment_subset_segment ℝ _ _ hy),
    hs.strictConvex.openSegment_subset h.1 h.2 (X.tail_ne_head _) hy⟩

omit hs in
/-- The crossings of the move in their order. -/
def moveIndex (j : Fin (X.numCrossings - m)) : Fin X.numCrossings := ⟨m + j, by omega⟩

/-- The segments of the diagram in the disc with the crossings of the move. -/
def movePiece : Piece {f // InDisc X U f} (Fin (X.numCrossings - m)) :=
  Piece.ofDiagram X (InDisc X U) moveIndex
    (fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)))
    (fun j => (hs.fit.2.2.2 _ (Nat.le_add_right m j)).1)
    (fun j => (hs.fit.2.2.2 _ (Nat.le_add_right m j)).2) fun c ho _ => by
      have := hs.le_of_inDisc ho
      exact ⟨⟨c - m, by omega⟩, Fin.ext (show m + (c - m) = (c : ℕ) by omega)⟩

/-- Where a segment along a stub starts or ends in the disc of the diagram, the stub starts. -/
theorem eq_near_of_side (σ : Bool) {p : Stub X U × Bool} {z : ℝ × ℝ} (hzU : z ∈ U)
    (hz : (bif p.1.forwards == σ then (hs.pts p).1 else (hs.pts p).2) = z) :
    p.1.forwards = σ ∧ z = p.1.near := by
  obtain ⟨x, b⟩ := p
  have h1 : hs.body.exit x ≠ z := fun h => hs.body.exit_notMem_disc x (h ▸ hzU)
  have h2 : hs.rimPoint x ≠ z := fun h =>
    hs.rimPoint_notMem_body x (h ▸ interior_subset (hs.body.subset hzU))
  cases hx : x.forwards <;> cases σ <;> cases b <;>
    simp [pts, hx, h1, h2, eq_comm (a := z)] at hz ⊢ <;> exact hz

/-- The segments of the move and those along the stubs, in the round disc. -/
def inner : Piece ((Stub X U × Bool) ⊕ {f // InDisc X U f})
    (Empty ⊕ Fin (X.numCrossings - m)) :=
  hs.piece.glue hs.movePiece hs.strictConvex
    ⟨fun _ => eq_empty_iff_forall_notMem.2 fun _ hz => hs.notMem_interior hz.1 hz.2,
      fun c => c.elim⟩
    (fun f => f.2)
    (fun z hz _ => ⟨fun p hp => hs.mem_ends_of_mem hp (by
      rcases hz with ⟨f, rfl⟩ | ⟨f, rfl⟩
      exacts [f.2.1, f.2.2]), fun c => c.elim⟩)
    (fun p f e => by
      obtain ⟨hfw, hn⟩ := hs.eq_near_of_side true (p := p) f.2.1 (z := X.tail f.1) (by
        refine Eq.trans ?_ e
        cases hp : p.1.forwards <;> simp [piece, ends, hp])
      have hne : f.1 ≠ p.1.edge := fun h => p.1.not_inDisc (h ▸ f.2)
      have hmem := (Stub.near_mem_ends hs.strictConvex hs.fit hs.interior_nonempty hne
        (hn ▸ left_mem_segment ℝ _ _)).1
      rw [Stub.near_eq_end hmem, hfw, cond_true] at hn
      exact hne (X.tail_injective hn))
    (fun p f e => by
      obtain ⟨hfw, hn⟩ := hs.eq_near_of_side false (p := p) f.2.2 (z := X.head f.1) (by
        refine Eq.trans ?_ e
        cases hp : p.1.forwards <;> simp [piece, ends, hp])
      have hne : f.1 ≠ p.1.edge := fun h => p.1.not_inDisc (h ▸ f.2)
      have hmem := (Stub.near_mem_ends hs.strictConvex hs.fit hs.interior_nonempty hne
        (hn ▸ right_mem_segment ℝ _ _)).1
      rw [Stub.near_eq_end hmem, hfw, cond_false] at hn
      exact hne (X.head_injective hn))

theorem inner_inside : hs.inner.Inside (roundDisc o ρ) := by
  rintro (p | f)
  · exact ⟨hs.segment_subset_disc p (left_mem_segment ℝ _ _),
      hs.segment_subset_disc p (right_mem_segment ℝ _ _)⟩
  · exact ⟨interior_subset (hs.disc_subset f.2.1), interior_subset (hs.disc_subset f.2.2)⟩

/-- A segment in the round disc has an end on the rim only as the end of a radial segment. -/
theorem eq_rimPoint_of_side (σ : Bool) {p : Stub X U × Bool} {z : ℝ × ℝ}
    (hz : (bif p.1.forwards == σ then (hs.pts p).1 else (hs.pts p).2) = z)
    (hzi : z ∉ interior (roundDisc o ρ)) : p.1.forwards = !σ ∧ z = hs.rimPoint p.1 := by
  obtain ⟨x, b⟩ := p
  have h1 : x.near ≠ z := fun h => hzi (h ▸ hs.disc_subset x.near_mem)
  have h2 : hs.body.exit x ≠ z := fun h => hzi (h ▸ hs.exit_mem_interior x)
  cases hx : x.forwards <;> cases σ <;> cases b <;>
    simp [pts, hx, h1, h2, eq_comm (a := z)] at hz ⊢ <;> exact hz

/-- The vertices of the inner piece on the rim are the ends of the radial segments. -/
theorem inner_side_rim {e : (Stub X U × Bool) ⊕ {f // InDisc X U f}} {z : ℝ × ℝ}
    (hzi : z ∉ interior (roundDisc o ρ)) :
    (hs.inner.tail e = z → ∃ x : Stub X U, z = hs.rimPoint x ∧ x.forwards = false) ∧
      (hs.inner.head e = z → ∃ x : Stub X U, z = hs.rimPoint x ∧ x.forwards = true) := by
  rcases e with p | f
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨hf, hz⟩ := hs.eq_rimPoint_of_side true (p := p) (z := z) (by
        refine Eq.trans ?_ h
        cases hp : p.1.forwards <;> simp [inner, Piece.glue, piece, ends, hp]) hzi
      exact ⟨p.1, hz, by simpa using hf⟩
    · obtain ⟨hf, hz⟩ := hs.eq_rimPoint_of_side false (p := p) (z := z) (by
        refine Eq.trans ?_ h
        cases hp : p.1.forwards <;> simp [inner, Piece.glue, piece, ends, hp]) hzi
      exact ⟨p.1, hz, by simpa using hf⟩
  · exact ⟨fun h => absurd (h ▸ hs.disc_subset f.2.1) hzi,
      fun h => absurd (h ▸ hs.disc_subset f.2.2) hzi⟩

variable {n : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {c : ℝ × ℝ} {r : ℝ} (hX : Draws X L h)
  (hV : h '' V = roundDisc c r) (hL : CrossesRim L c r)
  {D : DrawnDiagram} {m₁ : ℕ} (hfit : FitsDisc D (roundDisc o ρ) m₁)
  (hhull : ∀ x : Fin D.numCrossings, (x : ℕ) < m₁ →
    Disjoint (convexHull ℝ (corners D x)) (roundDisc o ρ))
  {H : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
  (hHU : H '' roundDisc o ρ = roundDisc c r)
  (heq : EqOn (k.trans h) H (frontier (roundDisc o ρ))) {co : Fin D.numEdges → Fin n}
  {uo : Fin D.numEdges → ℝ → ℝ}
  (hout : RunsAlong D (fun e => ¬InDisc D (roundDisc o ρ) e) L H
    (interior (roundDisc c r))ᶜ co uo)

omit hs in
include hfit hhull in
/-- The outer segments with the crossings outside. -/
def outerPiece : Piece {e // ¬InDisc D (roundDisc o ρ) e} (Fin m₁) :=
  Piece.ofDiagram D (fun e => ¬InDisc D (roundDisc o ρ) e) (Fin.castLE hfit.1)
    (Fin.castLE_injective _)
    (fun x h => disjoint_left.1 (hhull (Fin.castLE hfit.1 x) x.2)
      (subset_convexHull ℝ _ (by simp [corners])) h.1)
    (fun x h => disjoint_left.1 (hhull (Fin.castLE hfit.1 x) x.2)
      (subset_convexHull ℝ _ (by simp [corners])) h.1)
    fun c h _ => ⟨⟨c, not_le.1 fun hle => h (hfit.2.2.2 c hle).1⟩, rfl⟩

include hX hV hL hfit hhull hHU heq hout

/-- The inner piece with the outer segments. -/
def whole : Piece ({e // ¬InDisc D (roundDisc o ρ) e} ⊕ ((Stub X U × Bool) ⊕ {f // InDisc X U f}))
    (Fin m₁ ⊕ (Empty ⊕ Fin (X.numCrossings - m))) :=
  (outerPiece hfit hhull).glue hs.inner (strictConvex_roundDisc o ρ)
    ⟨fun e => eq_empty_iff_forall_notMem.2 fun _ hz =>
        notMem_interior_of_not_inDisc hfit e.2 hz.1 hz.2,
      fun x => hfit.2.2.1 _ x.2⟩
    hs.inner_inside
    (fun z hz hzi => by
      have hzd : z ∈ roundDisc o ρ := by
        rcases hz with ⟨e, rfl⟩ | ⟨e, rfl⟩
        exacts [(hs.inner_inside e).1, (hs.inner_inside e).2]
      refine ⟨fun e he => ?_, fun x hx =>
        absurd hzd (disjoint_left.1 (hhull _ x.2) hx)⟩
      exact hout.mem_ends_of_rim hL (fun e he s hs' => outer_side hL hfit hHU he hs') one_ne_zero
        e.2 he (discFun_map_eq_zero hL.radius_pos.ne' hHU hzd hzi))
    (fun e e' h => by
      have hd : D.tail e.1 ∈ roundDisc o ρ :=
        (show D.tail e.1 = hs.inner.tail e' from h) ▸ (hs.inner_inside e').1
      obtain ⟨x, hx, hxf⟩ := hs.outer_tail_rim hX hV hL hfit hHU heq hout e.2 hd
      obtain ⟨y, hy, hyf⟩ := (hs.inner_side_rim (e := e')
        (notMem_interior_of_not_inDisc hfit e.2 (left_mem_segment ℝ _ _))).1 (Eq.symm h)
      rw [hs.rimPoint_injective (hx.symm.trans hy), hyf] at hxf
      exact Bool.false_ne_true hxf)
    (fun e e' h => by
      have hd : D.head e.1 ∈ roundDisc o ρ :=
        (show D.head e.1 = hs.inner.head e' from h) ▸ (hs.inner_inside e').2
      obtain ⟨x, hx, hxf⟩ := hs.outer_head_rim hX hV hL hfit hHU heq hout e.2 hd
      obtain ⟨y, hy, hyf⟩ := (hs.inner_side_rim (e := e')
        (notMem_interior_of_not_inDisc hfit e.2 (right_mem_segment ℝ _ _))).2 (Eq.symm h)
      rw [hs.rimPoint_injective (hx.symm.trans hy), hyf] at hxf
      exact Bool.false_ne_true hxf.symm)

/-- The whole piece is closed. -/
theorem whole_isClosed : (hs.whole hX hV hL hfit hhull hHU heq hout).IsClosed := by
  refine Piece.isClosed_of_forall_next _ ?_
  set P := hs.whole hX hV hL hfit hhull hHU heq hout
  -- a segment starts at each vertex in the disc of the move
  have hstart : ∀ e, X.tail e ∈ U → ∃ a, P.tail a = X.tail e := fun e ht => by
    by_cases he : InDisc X U e
    · exact ⟨.inr (.inr ⟨e, he⟩), rfl⟩
    let x : Stub X U := ⟨(e, true), he, ⟨_, left_mem_segment ℝ _ _, ht⟩, fun h => he ⟨ht, h⟩⟩
    refine ⟨.inr (.inl (x, false)), ?_⟩
    exact (Stub.eq_near (x := x) hs.strictConvex hs.fit (left_mem_segment ℝ _ _) ht).symm
  rintro (⟨d, hd⟩ | (⟨x, b⟩ | ⟨f, hf⟩))
  · by_cases hin : D.head d ∈ roundDisc o ρ
    · obtain ⟨x, hx, hxf⟩ := hs.outer_head_rim hX hV hL hfit hHU heq hout hd hin
      refine ⟨.inr (.inl (x, true)), ?_⟩
      show (hs.ends (x, true)).1 = D.head d
      simp [ends, pts, hxf, hx]
    · obtain ⟨d', hd'⟩ := (D.existsUnique_next d).exists
      exact ⟨.inl ⟨d', fun h => hin (hd' ▸ h.1)⟩, hd'⟩
  · show ∃ a, P.tail a = (hs.ends (x, b)).2
    cases b <;> cases hx : x.forwards <;> simp only [ends, pts, hx, cond_true, cond_false,
      Prod.snd_swap]
    · -- at the start of the stub
      by_cases hh : X.head x.edge ∈ U
      · obtain ⟨e', he'⟩ := (X.existsUnique_next x.edge).exists
        obtain ⟨a, ha⟩ := hstart e' (he' ▸ hh)
        exact ⟨a, ha.trans (he'.trans
          (Stub.eq_near (x := x) hs.strictConvex hs.fit (right_mem_segment ℝ _ _) hh))⟩
      · let x' : Stub X U := ⟨(x.edge, true), x.not_inDisc, x.2.2.1, hh⟩
        refine ⟨.inr (.inl (x', false)), ?_⟩
        exact Stub.eq_near (x := x) hs.strictConvex hs.fit x'.near_mem_segment x'.near_mem
    · refine ⟨.inr (.inl (x, true)), ?_⟩
      show (hs.ends (x, true)).1 = _
      simp [ends, pts, hx]
    · refine ⟨.inr (.inl (x, false)), ?_⟩
      show (hs.ends (x, false)).1 = _
      simp [ends, pts, hx]
    · obtain ⟨e, he, het⟩ := hs.exists_outer_tail hX hV hL hfit hHU heq hout hx
      exact ⟨.inl ⟨e, he⟩, het⟩
  · obtain ⟨e', he'⟩ := (X.existsUnique_next f).exists
    obtain ⟨a, ha⟩ := hstart e' (he' ▸ hf.2)
    exact ⟨a, ha.trans he'⟩

end FloerLinks.RoundMoves.Straightened

end
