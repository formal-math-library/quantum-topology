import Canon.Bridge.Proofs.Knot.Movie.FlatSaddle
import Canon.Bridge.Proofs.Knot.Movie.SaddleStepShape
import Canon.BarNatan.MovieMap.Proofs.Euler
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.EulerChange

/-!
# The Euler characteristic of a saddle

A saddle has Euler characteristic minus one: up to an isotopy relative to the ends it has one
handle window of a saddle and pictures in general position at all other times.

## Main results

* `Canon.LinkCobordism.IsFlatSaddle.eulerCharacteristic_eq`;
* `Knot.IsSaddleStep.eulerCharacteristic_eq`.
-/

noncomputable section

open Set
open scoped Manifold

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {A : Set (ℝ × ℝ)} {h : ℝ} {M : SpaceTime}

/-- A flat saddle between drawn links has Euler characteristic minus one. -/
theorem IsFlatSaddle.eulerCharacteristic_eq (hT : T.IsFlatSaddle A h M) {D D' : LinkDiagram}
    (V : D.Drawing L₀) (V' : D'.Drawing L₁) : eulerCharacteristic T.carrier = -1 := by
  obtain ⟨-, T₂, -, -, ε, r, w, g, -, hiso, -, -, -, -, hwin, h0, h1, hgen, -⟩ :=
    hT.exists_window V V'
  obtain ⟨E, E', L, L', W, W', step, hdeg, -, -, hswept⟩ := hwin.exists_step_of_saddle
  have hreg : ∀ p ∈ T₂.carrier, p.2 ≠ M.2 → ¬ T₂.IsCriticalPoint p := fun p hp hne =>
    ((hgen p.2 (T₂.mem_slab p hp) hne).1 p ⟨hp, rfl, mem_univ _⟩).1
  have hε := hwin.eps_pos
  have h₁ := hasEulerChar_below_of_regular (T := T₂) (a := 0) (b := M.2 - ε) h0.le
    (fun x hx => ⟨hx.1, by linarith [hx.2]⟩)
    (fun p hp hpt => hreg p hp (by linarith [hpt.2] : p.2 < M.2).ne) T₂.hasEulerChar_below_zero
  have h₂ := step.hasEulerChar_below hswept h0.le (by linarith) h1.le h₁
  have h₃ := hasEulerChar_below_of_regular (T := T₂) (a := M.2 + ε) (b := 1) h1.le
    (fun x hx => ⟨by linarith [hx.1], hx.2⟩)
    (fun p hp hpt => hreg p hp (by linarith [hpt.1] : M.2 < p.2).ne') h₂
  have hbelow : T₂.below 1 = T₂.carrier :=
    Set.ext fun q => ⟨fun hq => hq.1, fun hq => ⟨hq, (T₂.mem_slab q hq).2⟩⟩
  rw [hbelow, hdeg] at h₃
  rw [eulerCharacteristic_eq_of_isotopic V V' hiso, h₃.eulerCharacteristic_eq]
  norm_num

end Canon.LinkCobordism

namespace Knot

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : LinkCobordism F.link G.link} {s : MovieStep X Y}

/-- A saddle step has Euler characteristic minus one. -/
theorem IsSaddleStep.eulerCharacteristic_eq (hs : IsSaddleStep F G E s) :
    AlgebraicTopology.eulerCharacteristic E.surface = -1 := by
  obtain ⟨e, h, τ, σ, γ, hS⟩ := hs.exists_isSaddleShape
  obtain ⟨T, M, hiso, hflat⟩ := hS.exists_regular E.isUprightNearEnds_toSlab
  rw [← LinkCobordism.eulerCharacteristic_toSlab,
    Canon.LinkCobordism.eulerCharacteristic_eq_of_isotopic F.toDrawing G.toDrawing hiso,
    hflat.eulerCharacteristic_eq F.toDrawing G.toDrawing]

end Knot

end
