import Canon.RibbonGraph.Boundary

/-!
# Boundaries of ribbon diagrams are finite sets of marked points

An object of the category of ribbon diagrams is a finite set of framed points with a colour and a
direction for each of them.  The structure `RibbonGraphB.Boundary` records it as a set of
quadruples with distinct positions.  The two descriptions agree.

## Main results

* `Checks.RibbonGraph.bijective_toBoundary`: boundaries correspond to finite sets of points of the
  open square with a framing, a colour and a direction on each point.
-/

open Set RibbonGraphB

universe u

namespace Checks.RibbonGraph

variable {C : Type u}

/-- Finite sets of points of the open square with a framing, a colour and a direction on each of
them. -/
abbrev MarkedPoints (C : Type u) : Type u :=
  Σ S : {S : Set (ℝ × ℝ) // S.Finite ∧ S ⊆ openSquare}, S.1 → {v : ℝ × ℝ // v ≠ 0} × C × Bool

/-- The boundary of ribbon diagrams formed by finitely many framed, coloured and directed points. -/
def toBoundary (S : MarkedPoints C) : Boundary C where
  pts := range fun p : S.1.1 => (p.1, (S.2 p).1.1, (S.2 p).2)
  finite := by
    have := S.1.2.1.to_subtype
    exact finite_range _
  mem_openSquare := by
    rintro _ ⟨p, rfl⟩
    exact S.1.2.2 p.2
  framing_ne_zero := by
    rintro _ ⟨p, rfl⟩
    exact (S.2 p).1.2
  position_injective := by
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ h
    obtain rfl : p = q := Subtype.ext h
    rfl

/-- The boundaries of ribbon diagrams are the finite sets of points of the open square with a
framing, a colour and a direction on each point, and each boundary is such a set in one way. -/
theorem bijective_toBoundary : Function.Bijective (toBoundary : MarkedPoints C → Boundary C) := by
  constructor
  · rintro ⟨⟨S, hS⟩, f⟩ ⟨⟨S', hS'⟩, f'⟩ h
    have hp := congrArg Boundary.pts h
    obtain rfl : S = S' := by
      have h1 := congrArg (image Prod.fst) hp
      simpa only [toBoundary, ← range_comp, Function.comp_def, Subtype.range_coe] using h1
    have hf : f = f' := funext fun p => by
      have h1 : (p.1, (f p).1.1, (f p).2) ∈ (toBoundary ⟨⟨S, hS'⟩, f'⟩).pts := hp ▸ ⟨p, rfl⟩
      obtain ⟨q, hq⟩ := h1
      obtain rfl : q = p := Subtype.ext (congrArg Prod.fst hq)
      exact Prod.ext (Subtype.ext (congrArg (fun a => a.2.1) hq).symm)
        (congrArg (fun a => a.2.2) hq).symm
    rw [hf]
  · intro B
    choose g hg using fun p : Prod.fst '' B.pts => p.2
    refine ⟨⟨⟨Prod.fst '' B.pts, B.finite.image _, ?_⟩,
      fun p => (⟨(g p).2.1, B.framing_ne_zero _ (hg p).1⟩, (g p).2.2)⟩, ?_⟩
    · rintro _ ⟨a, ha, rfl⟩
      exact B.mem_openSquare a ha
    · have hpts : (range fun p : Prod.fst '' B.pts => (p.1, (g p).2.1, (g p).2.2)) = B.pts := by
        ext a
        constructor
        · rintro ⟨p, rfl⟩
          beta_reduce
          rw [← (hg p).2]
          exact (hg p).1
        · intro ha
          have h1 := hg ⟨a.1, mem_image_of_mem Prod.fst ha⟩
          refine ⟨⟨a.1, mem_image_of_mem Prod.fst ha⟩, ?_⟩
          beta_reduce
          rw [B.position_injective _ h1.1 a ha h1.2]
      obtain ⟨pts, h1, h2, h3, h4⟩ := B
      simpa only [toBoundary, Boundary.mk.injEq] using hpts

end Checks.RibbonGraph
