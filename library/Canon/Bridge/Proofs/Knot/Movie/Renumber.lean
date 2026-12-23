import Canon.Other.Proofs.Lemmas.Knot.Drawing.Reparam
import Canon.Other.Proofs.LinkHomology.Khovanov.Movie

/-!
# Drawings on a link with renumbered components

A drawing on a link is one on the same link with its components numbered otherwise; it puts every
crossing, edge and free circle at the same points, so that a Reidemeister move drawn over a set
stays drawn over it.

## Main definitions

* `Canon.LinkDiagram.Drawing.renumberLink`.

## Main results

* `Canon.LinkHomology.ReidemeisterMove.IsDrawnOver.renumberLink_left`,
  `Canon.LinkHomology.ReidemeisterMove.IsDrawnOver.renumberLink_right`.
-/

noncomputable section

open Set

namespace Canon

variable {D D' : LinkDiagram} {L L' M : Link}
  (e : Fin L.numComponents ≃ Fin M.numComponents)
  (H : ∀ i t, M.curve (e i) t = L.curve i t)

namespace Link

include H

/-- A link with renumbered components has the same points. -/
theorem image_eq_of_renumber : M.image = L.image := by
  rw [image, ← e.surjective.iUnion_comp]
  exact iUnion_congr fun i => congrArg range (funext (H i))

/-- A link with renumbered components has the same shadows. -/
theorem shadow_eq_of_renumber (i : Fin L.numComponents) (t : ℝ) :
    M.shadow (e i) t = L.shadow i t := by
  simp only [shadow, H]

/-- Renumbering the components keeps the double points. -/
theorem isDoublePoint_iff_of_renumber (i : Fin L.numComponents) (t : ℝ) :
    M.IsDoublePoint (e i, t) ↔ L.IsDoublePoint (i, t) :=
  isDoublePoint_moveParam (e := e) (h := fun _ => CircleReparam.id) H (i, t)

end Link

namespace LinkDiagram.Drawing

variable (V : D.Drawing L)

/-- The drawing on the link with renumbered components. -/
def renumberLink : D.Drawing M := V.reparam (e := e) (h := fun _ => CircleReparam.id) H

/-- The strands keep their parameters. -/
theorem renumberLink_strand (x : Fin D.numCrossings × Bool) :
    (V.renumberLink e H).strand x = (e (V.strand x).1, (V.strand x).2) :=
  Prod.ext rfl (Int.fract_eq_self.2 ((V.mem_range _).1 ⟨x, rfl⟩).1)

/-- The crossings stay at their points. -/
theorem crossingPoint_renumberLink (c : Fin D.numCrossings) :
    (V.renumberLink e H).crossingPoint c = V.crossingPoint c :=
  crossingPoint_reparam V (e := e) H c

/-- The parameters on an edge or free circle are the renumbered ones. -/
theorem liesOn_renumberLink (r : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles)
    (p : Fin L.numComponents × ℝ) :
    (V.renumberLink e H).LiesOn r (e p.1, p.2) ↔ V.LiesOn r p := by
  cases r with
  | inl x =>
    simp only [LiesOn, renumberLink_strand, e.injective.eq_iff,
      Link.isDoublePoint_iff_of_renumber e H]
  | inr k => exact e.injective.eq_iff

/-- An edge is drawn inside the same sets. -/
theorem edgeInside_renumberLink (x : Fin D.numCrossings × Fin 4) (U : Set (ℝ × ℝ)) :
    (V.renumberLink e H).EdgeInside x U ↔ V.EdgeInside x U := by
  refine ⟨fun h p hp => ?_, fun h p hp => ?_⟩
  · exact Link.shadow_eq_of_renumber e H p.1 p.2 ▸ h _ ((liesOn_renumberLink e H V _ p).2 hp)
  · obtain ⟨j, t⟩ := p
    obtain ⟨i, rfl⟩ := e.surjective j
    have := h (i, t) ((liesOn_renumberLink e H V _ (i, t)).1 hp)
    rwa [← Link.shadow_eq_of_renumber e H] at this

variable {V} {V' : D'.Drawing L'} {U : Set (ℝ × ℝ)} {s : Finset (Fin D.numCrossings)}
  {s' : Finset (Fin D'.numCrossings)}

/-- Agreement outside a set survives renumbering the first link. -/
theorem AgreesOutside.renumberLink_left {c' : Fin D.numCrossings → Fin D'.numCrossings}
    {f : Fin D.numFreeCircles → (Fin D'.numCrossings × Fin 4) ⊕ Fin D'.numFreeCircles}
    (h : V.AgreesOutside V' U s s' c' f) : (V.renumberLink e H).AgreesOutside V' U s s' c' f := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  refine ⟨fun c hc => ?_, fun c hc => ?_, h₃, fun k => ?_, ?_⟩
  · rw [crossingPoint_renumberLink]
    exact h₁ c hc
  · rw [crossingPoint_renumberLink]
    exact h₂ c hc
  · obtain ⟨p, p', hp, hp', hU, hpp⟩ := h₄ k
    exact ⟨(e p.1, p.2), p', (liesOn_renumberLink e H V _ p).2 hp, hp',
      (Link.shadow_eq_of_renumber e H p.1 p.2).symm ▸ hU, (H p.1 p.2).trans hpp⟩
  · rw [Link.image_eq_of_renumber e H]
    exact h₅

/-- Agreement outside a set survives renumbering the second link. -/
theorem AgreesOutside.renumberLink_right {c' : Fin D'.numCrossings → Fin D.numCrossings}
    {f : Fin D'.numFreeCircles → (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles}
    (h : V'.AgreesOutside V U s' s c' f) : V'.AgreesOutside (V.renumberLink e H) U s' s c' f := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  refine ⟨fun c hc => ?_, h₂, fun c hc => ?_, fun k => ?_, ?_⟩
  · rw [crossingPoint_renumberLink]
    exact h₁ c hc
  · rw [crossingPoint_renumberLink]
    exact h₃ c hc
  · obtain ⟨p, p', hp, hp', hU, hpp⟩ := h₄ k
    exact ⟨p, (e p'.1, p'.2), hp, (liesOn_renumberLink e H V _ p').2 hp', hU,
      hpp.trans (H p'.1 p'.2).symm⟩
  · rw [Link.image_eq_of_renumber e H]
    exact h₅

end LinkDiagram.Drawing

namespace LinkHomology.ReidemeisterMove.IsDrawnOver

open LinkDiagram

variable {m : ReidemeisterMove D D'} {U : Set (ℝ × ℝ)}

/-- A move drawn over a set stays drawn over it when the components of the first link are
renumbered. -/
theorem renumberLink_left {V : D.Drawing L} {V' : D'.Drawing L'} (h : m.IsDrawnOver V V' U) :
    m.IsDrawnOver (V.renumberLink e H) V' U := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  refine ⟨?_, fun x hx => (Drawing.edgeInside_renumberLink e H V x U).2 (h₂ x hx), h₃,
    fun x hx hin => h₄ x ?_ ((Drawing.edgeInside_renumberLink e H V x _).1 hin), h₅⟩
  · cases m <;> exact Drawing.AgreesOutside.renumberLink_left e H h₁
  · rwa [Drawing.crossingPoint_renumberLink] at hx

/-- A move drawn over a set stays drawn over it when the components of the second link are
renumbered. -/
theorem renumberLink_right {V : D.Drawing L'} {V' : D'.Drawing L} (h : m.IsDrawnOver V V' U) :
    m.IsDrawnOver V (V'.renumberLink e H) U := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  refine ⟨?_, h₂, fun x hx => (Drawing.edgeInside_renumberLink e H V' x U).2 (h₃ x hx), h₄,
    fun x hx hin => h₅ x ?_ ((Drawing.edgeInside_renumberLink e H V' x _).1 hin)⟩
  · cases m <;> exact Drawing.AgreesOutside.renumberLink_right e H h₁
  · rwa [Drawing.crossingPoint_renumberLink] at hx

end LinkHomology.ReidemeisterMove.IsDrawnOver

end Canon
