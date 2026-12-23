/-
A closed copy of the trace hollowed along flat discs.
-/
import Canon.Lemmas.Kirby.DottedBasic
import Canon.Lemmas.Kirby.TraceBoundary

/-!
# Closed copies of hollowed traces

A presentation by a link with dots puts a closed copy of a hollowed trace into the manifold, and
records the copy by its restrictions to the ball and to the handles.  This file says when two
points of these restrictions coincide and what they cover.

## Main definitions

* `Kirby.IsHollowCopy`: a closed copy of a hollowed trace with its two kinds of restrictions.
-/

open Set Metric Topology

noncomputable section

namespace Kirby

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {m : ℕ} {t : Fin m → Circle × closedBall (0 : ℂ) 1 → S3} {S : Set ℂ} {ε : ℝ}
  {W : Type*} [TopologicalSpace W]

/-- The map `φ` is a closed embedding of the trace of the attaching maps `t` hollowed along the
discs of `S` and `ε`, and `g`, `η j` are its restrictions to the ball and to the handles; the
attaching maps are continuous, jointly injective and take their values in the hollow ball. -/
structure IsHollowCopy (t : Fin m → Circle × closedBall (0 : ℂ) 1 → S3) (S : Set ℂ) (ε : ℝ)
    (φ : Trace.hollow t S ε → W) (g : E4 → W) (η : Fin m → ℂ × ℂ → W) : Prop where
  isClosedEmbedding : IsClosedEmbedding φ
  apply_ball : ∀ (p : closedBall (0 : E4) 1) (x : Trace.hollow t S ε),
    (x : Trace t) = Trace.ball t p → g p = φ x
  apply_handle : ∀ (j : Fin m) (q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1)
    (x : Trace.hollow t S ε), (x : Trace t) = Trace.handle t j q →
      η j ((q.1 : ℂ), (q.2 : ℂ)) = φ x
  continuous_attach : ∀ j, Continuous (t j)
  attach_injective : ∀ i j p q, t i p = t j q → i = j ∧ p = q
  attach_mem : ∀ j p, (t j p : E4) ∈ hollowBall S ε

namespace IsHollowCopy

variable {φ : Trace.hollow t S ε → W} {g : E4 → W} {η : Fin m → ℂ × ℂ → W}

/-- A point of the hollow ball is a point of the hollowed trace. -/
theorem ball_mem_hollow (x : hollowBall S ε) :
    Trace.ball t ⟨x.1, mem_closedBall_zero_iff.2 x.2.1⟩ ∈ Trace.hollow t S ε := fun p hp => by
  rw [Trace.ball_injective t hp]
  exact x.2

/-- A point of a handle is a point of the hollowed trace. -/
theorem handle_mem_hollow (h : IsHollowCopy t S ε φ g η) (j : Fin m)
    (q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1) :
    Trace.handle t j q ∈ Trace.hollow t S ε :=
  (Trace.hollow_eq_image t S ε h.attach_mem).symm.subset
    ⟨Sum.inr (j, q), Or.inr (mem_range_self _), rfl⟩

/-- The map of the ball at a point of the hollow ball. -/
theorem map_ball (h : IsHollowCopy t S ε φ g η) (x : hollowBall S ε) :
    g x = φ ⟨_, ball_mem_hollow x⟩ :=
  h.apply_ball ⟨x.1, mem_closedBall_zero_iff.2 x.2.1⟩ _ rfl

/-- The map of a handle at a point of the closed bidisc. -/
theorem map_handle (h : IsHollowCopy t S ε φ g η) (j : Fin m)
    (q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1) :
    η j ((q.1 : ℂ), (q.2 : ℂ)) = φ ⟨_, h.handle_mem_hollow j q⟩ :=
  h.apply_handle j q _ rfl

/-- The map of the ball is continuous on the hollow ball. -/
theorem continuousOn_ball (h : IsHollowCopy t S ε φ g η) : ContinuousOn g (hollowBall S ε) :=
  continuousOn_iff_continuous_domRestrict.2
    ((h.isClosedEmbedding.continuous.comp (((Trace.continuous_ball t).comp
      (continuous_subtype_val.subtype_mk fun x : hollowBall S ε =>
        mem_closedBall_zero_iff.2 x.2.1)).subtype_mk fun x => ball_mem_hollow x)).congr
      fun x => (h.map_ball x).symm)

/-- The map of a handle is continuous on the closed bidisc. -/
theorem continuousOn_handle (h : IsHollowCopy t S ε φ g η) (j : Fin m) :
    ContinuousOn (η j) (closedBall 0 1 ×ˢ closedBall 0 1) :=
  continuousOn_iff_continuous_domRestrict.2
    ((h.isClosedEmbedding.continuous.comp (((Trace.continuous_handle t j).comp
      ((continuous_subtype_val.fst.subtype_mk fun q => q.2.1).prodMk
        (continuous_subtype_val.snd.subtype_mk fun q => q.2.2))).subtype_mk fun _ =>
          h.handle_mem_hollow j _)).congr
      fun q => (h.map_handle j (⟨q.1.1, q.2.1⟩, ⟨q.1.2, q.2.2⟩)).symm)

/-- The map of the ball is injective on the hollow ball. -/
theorem injOn_ball (h : IsHollowCopy t S ε φ g η) : InjOn g (hollowBall S ε) := fun x hx y hy e =>
  congrArg Subtype.val (Trace.ball_injective t (congrArg Subtype.val
    (h.isClosedEmbedding.injective
      ((h.map_ball ⟨x, hx⟩).symm.trans (e.trans (h.map_ball ⟨y, hy⟩))))))

/-- The maps of the handles are jointly injective on the closed bidiscs. -/
theorem handle_eq (h : IsHollowCopy t S ε φ g η) {i j : Fin m} {p q : ℂ × ℂ}
    (hp : p ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1)
    (hq : q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) (e : η i p = η j q) :
    i = j ∧ p = q := by
  obtain ⟨h1, h2⟩ := Trace.handle_injective t h.attach_injective (congrArg Subtype.val
    (h.isClosedEmbedding.injective ((h.map_handle i (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩)).symm.trans
      (e.trans (h.map_handle j (⟨q.1, hq.1⟩, ⟨q.2, hq.2⟩))))))
  simp only [Prod.ext_iff, Subtype.ext_iff] at h2
  exact ⟨h1, Prod.ext h2.1 h2.2⟩

/-- A point of the hollow ball meets a handle exactly at the attaching region. -/
theorem ball_eq_handle (h : IsHollowCopy t S ε φ g η) {x : E4} (hx : x ∈ hollowBall S ε)
    {j : Fin m} {q : ℂ × ℂ} (hq : q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) :
    g x = η j q ↔ ∃ hn : ‖q.1‖ = 1,
      x = t j (⟨q.1, mem_sphere_zero_iff_norm.2 hn⟩, ⟨q.2, hq.2⟩) := by
  rw [h.map_ball ⟨x, hx⟩, h.map_handle j (⟨q.1, hq.1⟩, ⟨q.2, hq.2⟩),
    h.isClosedEmbedding.injective.eq_iff, Subtype.ext_iff]
  exact Trace.ball_eq_handle_iff_exists t

/-- The copy is covered by the hollow ball and by the handles. -/
theorem range_eq (h : IsHollowCopy t S ε φ g η) :
    range φ = g '' hollowBall S ε ∪ ⋃ j, η j '' (closedBall 0 1 ×ˢ closedBall 0 1) := by
  ext w
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨p, hp⟩ | ⟨⟨j, q⟩, hq⟩ : (∃ p, Trace.ball t p = x.1) ∨
        ∃ r : Fin m × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1,
          Trace.handle t r.1 r.2 = x.1 := by
      rcases Trace.surjective_mk t x.1 with ⟨p | r, hr⟩
      exacts [.inl ⟨p, hr⟩, .inr ⟨r, hr⟩]
    · exact .inl ⟨p, x.2 p hp, h.apply_ball p x hp.symm⟩
    · exact .inr (mem_iUnion.2 ⟨j, ((q.1 : ℂ), (q.2 : ℂ)), ⟨q.1.2, q.2.2⟩,
        h.apply_handle j q x hq.symm⟩)
  · rintro (⟨x, hx, rfl⟩ | hw)
    · exact ⟨_, (h.map_ball ⟨x, hx⟩).symm⟩
    · obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hw
      exact ⟨_, (h.map_handle j (⟨q.1, hq.1⟩, ⟨q.2, hq.2⟩)).symm⟩

end IsHollowCopy

end Kirby

end
