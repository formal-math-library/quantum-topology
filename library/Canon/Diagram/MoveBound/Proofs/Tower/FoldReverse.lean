/-
Rounded polygons, moves and vertex events run through backwards.
-/
import Canon.Diagram.MoveBound.Proofs.Reduction
import Canon.Lemmas.Diagram.MoveReorient
import Canon.Lemmas.Diagram.PlaneNatural
import Canon.Lemmas.LowDimensionalTopology.Moves.RoundedPolygon
import Canon.Lemmas.Reidemeister.VertexIncidence

/-!
# Running backwards

When the numbering of the vertices of closed polygons is reversed, the rounded polygons are run
through backwards, their diagram is reversed, a Reidemeister sequence of the diagrams reverses
with it, and the two edges at the vertex of a vertex event change their roles.

## Main results

* `LowDimensionalTopology.roundedCurve_neg`, `LowDimensionalTopology.IsRoundingOf.reorient`.
* `LowDimensionalTopology.JoinedWithin.reorient`.
* `Reidemeister.IsVertexEvent.neg`.
-/

open Set Reidemeister Diagram
open scoped Manifold

noncomputable section

namespace LowDimensionalTopology

variable {κ : Type*} {m : ℕ}

/-- The edge from the vertex `-x` back to the vertex `-x - 1`, as an edge of the forward
numbering. -/
def backEdge (a : κ × ZMod m) : κ × ZMod m := (a.1, -a.2 - 1)

/-- Turning an edge backwards twice gives it back. -/
theorem backEdge_backEdge (a : κ × ZMod m) : backEdge (backEdge a) = a := by
  simp [backEdge]

end LowDimensionalTopology

namespace Reidemeister

open LowDimensionalTopology (backEdge backEdge_backEdge)

variable {κ : Type*} {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Embedded polygons stay embedded when their numbering is reversed. -/
theorem IsEmbedded.neg {v : κ × ZMod m → E} (h : IsEmbedded (cyclicNext κ m) v) :
    IsEmbedded (cyclicNext κ m) fun a => v (a.1, -a.2) := by
  rw [isEmbedded_iff (cyclicNext_injective κ m)] at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  have e1 : ∀ a : κ × ZMod m, (a.1, -a.2) = cyclicNext κ m (backEdge a) := fun a => by
    simp [cyclicNext, backEdge]
  have e2 : ∀ a : κ × ZMod m, ((cyclicNext κ m a).1, -(cyclicNext κ m a).2) = backEdge a :=
    fun a => Prod.ext rfl (neg_add' a.2 1)
  refine ⟨fun a => ?_, fun a b hab hnab hnba => ?_, fun a => ?_⟩
  · simp only [e2]
    rw [e1]
    exact (h1 _).symm
  · simp only [e2]
    rw [e1, e1, segment_symm ℝ _ (v (backEdge a)), segment_symm ℝ _ (v (backEdge b))]
    refine h2 _ _ (fun e => hab ?_) (fun e => hnba ?_) fun e => hnab ?_
    · simpa [backEdge_backEdge] using congrArg backEdge e
    · rw [← e1] at e
      rw [show b = backEdge (a.1, -a.2) by rw [e, backEdge_backEdge]]
      simp [backEdge, cyclicNext]
    · rw [← e1] at e
      rw [show a = backEdge (b.1, -b.2) by rw [e, backEdge_backEdge]]
      simp [backEdge, cyclicNext]
  · have e4 : cyclicNext κ m (backEdge (cyclicNext κ m a)) = backEdge a :=
      Prod.ext rfl (show -(a.2 + 1) - 1 + 1 = -a.2 - 1 by ring)
    have h := h3 (backEdge (cyclicNext κ m a))
    simp only [e4] at h
    simp only [e2]
    rw [e1 a]
    exact h.symm

/-- **A vertex event backwards**: reversing the numbering turns the edge `u` arriving at the
vertex into the leaving one. -/
theorem IsVertexEvent.neg {π : E →L[ℝ] EuclideanSpace ℝ (Fin 2)} {v : κ × ZMod m → E}
    {u : κ × ZMod m} (hev : IsVertexEvent π (cyclicNext κ m) v u (u.1, u.2 + 2)) :
    IsVertexEvent π (cyclicNext κ m) (fun a => v (a.1, -a.2)) (u.1, -u.2 - 2)
      (u.1, -u.2 - 3) := by
  have e1 : ∀ a : κ × ZMod m, (a.1, -a.2) = cyclicNext κ m (backEdge a) := fun a => by
    simp [cyclicNext, backEdge]
  have e2 : ∀ a : κ × ZMod m, ((cyclicNext κ m a).1, -(cyclicNext κ m a).2) = backEdge a :=
    fun a => Prod.ext rfl (neg_add' a.2 1)
  have eh : backEdge (u.1, -u.2 - 3) = (u.1, u.2 + 2) :=
    Prod.ext rfl (show -(-u.2 - 3) - 1 = u.2 + 2 by ring)
  have eu : ((cyclicNext κ m (u.1, -u.2 - 2)).1, -(cyclicNext κ m (u.1, -u.2 - 2)).2) =
      cyclicNext κ m u := Prod.ext rfl (show -(-u.2 - 2 + 1) = u.2 + 1 by ring)
  have hflip : ∀ a b : κ × ZMod m, (a.1, -a.2) = b → a = (b.1, -b.2) := by
    rintro a _ rfl
    simp
  have hvoe : ∀ c e, VertexOnEdge (cyclicNext κ m) (fun a => π (v (a.1, -a.2))) c e ↔
      VertexOnEdge (cyclicNext κ m) (fun a => π (v a)) (c.1, -c.2) (backEdge e) := by
    intro c e
    simp only [VertexOnEdge]
    rw [← e1 e, segment_symm ℝ (π (v (backEdge e))), ← e2 e]
    have : ∀ d : κ × ZMod m, ((c.1, -c.2) = (d.1, -d.2)) ↔ c = d := fun d => by
      simp [Prod.ext_iff]
    rw [and_left_comm]
    simp only [ne_eq, this]
  refine ⟨hev.emb.neg, (hvoe _ _).2 (by rw [eh, eu]; exact hev.inc), fun c e hce => ?_,
    fun a b d habd => ?_⟩
  · obtain ⟨hc, he⟩ := hev.uniq _ _ ((hvoe c e).1 hce)
    refine ⟨?_, by rw [← backEdge_backEdge e, he, ← eh, backEdge_backEdge]⟩
    rw [hflip _ _ hc, ← eu]
    exact Prod.ext rfl (neg_neg _)
  · obtain ⟨hab, had, hbd, p, ha, hb, hd⟩ := habd
    have hseg : ∀ a, p ∈ segment ℝ (π (v (a.1, -a.2)))
        (π (v ((cyclicNext κ m a).1, -(cyclicNext κ m a).2))) →
        p ∈ segment ℝ (π (v (backEdge a))) (π (v (cyclicNext κ m (backEdge a)))) := fun a h => by
      rw [← e1, segment_symm, ← e2]
      exact h
    have hinj : Function.Injective (backEdge (κ := κ) (m := m)) :=
      Function.LeftInverse.injective backEdge_backEdge
    obtain ⟨h1, h2⟩ := hev.triple (backEdge a) (backEdge b) (backEdge d)
      ⟨hinj.ne hab, hinj.ne had, hinj.ne hbd, p, hseg a ha, hseg b hb, hseg d hd⟩
    have t1 : ∀ a : κ × ZMod m, backEdge a = (u.1, u.2 + 2) → a = (u.1, -u.2 - 3) := fun a h => by
      rw [← backEdge_backEdge a, h, ← eh, backEdge_backEdge]
    have t2 : ∀ a : κ × ZMod m, backEdge a = cyclicNext κ m u →
        cyclicNext κ m a = cyclicNext κ m (u.1, -u.2 - 2) := fun a h => by
      rw [← backEdge_backEdge a, h]
      exact Prod.ext rfl (show -(u.2 + 1) - 1 + 1 = -u.2 - 2 + 1 by ring)
    have t3 : ∀ a : κ × ZMod m, cyclicNext κ m (backEdge a) = cyclicNext κ m u →
        a = cyclicNext κ m (u.1, -u.2 - 2) := fun a h => by
      rw [← e1] at h
      rw [hflip _ _ h]
      exact Prod.ext rfl (show -(u.2 + 1) = -u.2 - 2 + 1 by ring)
    refine ⟨h1.imp (t1 a) (Or.imp (t1 b) (t1 d)), ?_⟩
    rcases h2 with h | h | h | h | h | h
    · exact Or.inr (Or.inl (t2 a h))
    · exact Or.inl (t3 a h)
    · exact Or.inr (Or.inr (Or.inr (Or.inl (t2 b h))))
    · exact Or.inr (Or.inr (Or.inl (t3 b h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (t2 d h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (t3 d h)))))

end Reidemeister

namespace LowDimensionalTopology

variable {κ : Type*} {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A corner run through backwards. -/
theorem cornerArc_neg (ε : ℝ) (v e f : E) (x : ℝ) :
    cornerArc ε v (-f) (-e) (-x) = cornerArc ε v e f x := by
  have h : cornerRamp ε (-x) = cornerRamp ε x - x := by
    simp only [cornerRamp, HandleCalculus.softAbs_neg]
    ring
  simp only [cornerArc, h]
  module

/-- Reversing the numbering of the vertices runs the rounded polygons backwards. -/
theorem roundedCurve_neg (ε : ℝ) (v : κ × ZMod m → E) (hε : 0 < ε) (hε' : ε < 1 / 4) (i : κ)
    (x : ℝ) : roundedCurve ε (fun a => v (a.1, -a.2)) i x = roundedCurve ε v i (-x) := by
  set K := round x with hK
  have hlo : (K : ℝ) - 1 / 2 ≤ x ∧ x < K + 1 / 2 := by
    have := Int.floor_eq_iff.1 ((round_eq x).symm.trans hK.symm)
    constructor <;> linarith [this.1, this.2]
  rcases eq_or_lt_of_le hlo.1 with hx | hx
  · -- midway between two vertices
    have hr : round (-x) = -K + 1 := by
      rw [round_eq, Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    simp only [roundedCurve, ← hK, hr]
    push_cast
    rw [cornerArc_of_le hε (by linarith), cornerArc_of_le hε (by linarith),
      show x - (K : ℝ) = -(1 / 2) by linarith, show -x - (-(K : ℝ) + 1) = -(1 / 2) by linarith,
      show -((K : ZMod m) - 1) = -(K : ZMod m) + 1 by ring,
      show -(K : ZMod m) + 1 - 1 = -(K : ZMod m) by ring]
    module
  · have hr : round (-x) = -K := by
      rw [round_eq, Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    simp only [roundedCurve, ← hK, hr]
    push_cast
    rw [show -((K : ZMod m) - 1) = -(K : ZMod m) + 1 by ring,
      show -((K : ZMod m) + 1) = -(K : ZMod m) - 1 by ring,
      show -x - -(K : ℝ) = -(x - K) by ring, ← cornerArc_neg ε _ _ _ (-(x - K)), neg_neg,
      neg_sub, neg_sub]

variable {k : ℕ}

/-- Plane isotopic diagrams stay so when all components of both are reversed. -/
theorem planeIsotopic_reorient_const {D D' : PlaneDiagram k} (h : D.PlaneIsotopic D') (b : Bool) :
    (D.reorient fun _ => b).PlaneIsotopic (D'.reorient fun _ => b) := by
  obtain ⟨σ, h⟩ := h
  exact ⟨σ, h.reorient fun _ => b⟩

/-- The reversed rounding rounds the polygons numbered backwards. -/
theorem IsRoundingOf.reorient {v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)}
    {D : PlaneDiagram k} (h : IsRoundingOf D v) :
    IsRoundingOf (D.reorient fun _ => true) fun a => v (a.1, -a.2) := by
  obtain ⟨ε₀, hε₀, h⟩ := h
  refine ⟨min ε₀ (1 / 4), lt_min hε₀ (by norm_num), fun ε hε => ?_⟩
  obtain ⟨L, D', hL, hP, hiso⟩ := h ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  refine ⟨L.reorient fun _ => true, D'.reorient fun _ => true, fun i t => ?_, hP.reorient _,
    planeIsotopic_reorient_const hiso true⟩
  show L i (-t) = _
  rw [hL, roundedCurve_neg ε v hε.1 (hε.2.trans_le (min_le_right _ _)), neg_mul]

/-- A Reidemeister move stays one when components of both diagrams are reversed. -/
theorem isReidemeisterMove_reorient {D D' : PlaneDiagram k} (h : D.IsReidemeisterMove D')
    (ε : Fin k → Bool) : (D.reorient ε).IsReidemeisterMove (D'.reorient ε) := by
  rcases h with h | h | h
  · refine Or.inl (h.imp ?_ ?_) <;> rintro ⟨c, r, i, a, b, s, t, h⟩ <;>
      exact ⟨c, r, i, h.exists_reorient ε⟩
  · refine Or.inr (Or.inl (h.imp ?_ ?_)) <;> rintro ⟨c, r, i, j, a, b, a', b', p, q, h⟩ <;>
      exact ⟨c, r, i, j, h.exists_reorient ε⟩
  · obtain ⟨c, r, i, j, l, a, b, a', b', a'', b'', x, y, z, x', y', z', h⟩ := h
    exact Or.inr (Or.inr ⟨c, r, i, j, l, h.exists_reorient ε⟩)

/-- Joined diagrams stay joined when all their components are reversed.  As a plane isotopy may
permute the components, the same direction change is made on all of them. -/
theorem JoinedWithin.reorient {N : ℕ} {A B : PlaneDiagram k} (h : JoinedWithin N A B) (b : Bool) :
    JoinedWithin N (A.reorient fun _ => b) (B.reorient fun _ => b) := by
  obtain ⟨n, hn, F, h0, hs, hl⟩ := h
  refine ⟨n, hn, fun j => (F j).reorient fun _ => b,
    congrArg (fun D : PlaneDiagram k => D.reorient fun _ => b) h0,
    fun j => ?_,
    planeIsotopic_reorient_const hl b⟩
  obtain ⟨G, G', h1, h2, h3⟩ := hs j
  exact ⟨_, _, planeIsotopic_reorient_const h1 b, isReidemeisterMove_reorient h2 _,
    planeIsotopic_reorient_const h3 b⟩

end LowDimensionalTopology
