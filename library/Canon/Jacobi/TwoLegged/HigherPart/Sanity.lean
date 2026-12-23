/-
Tests for the part of degree at least two of a two-legged series.
-/
import Canon.Jacobi.TwoLegged.HigherPart
import Canon.Jacobi.WheelDiagram.Sanity
import Canon.Lemmas.Jacobi.DegreeOnePart
import Canon.Lemmas.Jacobi.GlueStrut
import Canon.Lemmas.Jacobi.VertexFree
import Canon.Lemmas.StatementNotions.Jacobi.StrutBubble

/-!
# Tests for the higher part of a two-legged series

* a series `β` is `c s + β'` for its higher part `β'`, and the higher part of a series without
  terms below degree two is the series itself;
* series with the same terms of degree at least two have one higher part;
* the higher part of the strut and the bubble has no term of degree one, but one of degree two.
-/

noncomputable section

namespace StatementNotions.HigherPartSanity

open Jacobi Jacobi.TangleSpace Jacobi.TangleDiagram StrutBubble

variable (k : Type*) [Field k] [CharZero k]

/-- A two-legged series is `c s + β'`: a multiple of the strut and the higher part. -/
theorem exists_eq_smul_openStrut_add_higherPart
    {β : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))}
    (hβ : IsTwoLegged k β) : ∃ c : k, β = c • openStrut k + (higherPart k β hβ).1 := by
  refine ⟨vertexFree k (fun _ : Unit => SiteKind.asterisk) 2 (GradedCompletion.component _ 1 β),
    GradedCompletion.ext fun d => ?_⟩
  rw [map_add, map_smul, component_openStrut, component_higherPart]
  rcases lt_trichotomy d 1 with hd | rfl | hd
  · rw [if_neg (by omega), if_neg (by omega), smul_zero, add_zero, Nat.lt_one_iff.mp hd,
      hβ.component_zero]
  · rw [if_pos rfl, if_neg (by omega), add_zero]
    suffices key : ∀ x, x ∈ Submodule.span k {x | ∃ D : TangleDiagram Unit, D.graph.Connected ∧
        Fintype.card D.L = 2 ∧ D.degree = 1 ∧
          x = of k (fun _ : Unit => SiteKind.asterisk) D} →
        x = vertexFree k (fun _ : Unit => SiteKind.asterisk) 2 x •
          of k (fun _ : Unit => SiteKind.asterisk) SmallDiagram.strut from key _ (hβ 1)
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨D, -, hL, hD, rfl⟩ := hx
      have hV : Fintype.card D.V = 0 := by
        rcases D.card_of_degree_eq_one hD with h | h <;> omega
      rw [vertexFree_of, if_pos ⟨hV, hL⟩, one_smul]
      exact (of_iso (k := k) (SmallDiagram.iso_strut_of_card _ D hV hL))
    | zero => rw [map_zero, zero_smul]
    | add a b _ _ ha hb => rw [map_add, add_smul, ← ha, ← hb]
    | smul r a _ ha => rw [map_smul, smul_assoc, ← ha]
  · rw [if_neg (by omega), if_pos (by omega), smul_zero, zero_add]

/-- A series without terms below degree two is its own higher part. -/
theorem higherPart_self
    (γ : {γ : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk)) //
      IsTwoLegged k γ ∧ γ ∈ GradedCompletion.degreeGE _ 2}) :
    higherPart k γ.1 γ.2.1 = γ :=
  Subtype.ext <| GradedCompletion.ext fun i => by
    rw [component_higherPart]
    split_ifs with hi
    · rfl
    · exact (GradedCompletion.mem_degreeGE.mp γ.2.2 i (by omega)).symm

/-- Series with the same terms of degree at least two have one higher part. -/
theorem higherPart_congr
    {β γ : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))}
    (hβ : IsTwoLegged k β) (hγ : IsTwoLegged k γ)
    (h : ∀ i, 2 ≤ i → GradedCompletion.component _ i β = GradedCompletion.component _ i γ) :
    higherPart k β hβ = higherPart k γ hγ :=
  Subtype.ext <| GradedCompletion.ext fun i => by
    rw [component_higherPart, component_higherPart]
    split_ifs with hi
    · exact h i hi
    · rfl

/-- The strut and the bubble, of degrees one and two, have the bubble as their higher part. -/
theorem exists_component_higherPart_ne_zero :
    ∃ (β : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk)))
      (hβ : IsTwoLegged k β), GradedCompletion.component _ 1 β ≠ 0 ∧
        GradedCompletion.component _ 1 (higherPart k β hβ).1 = 0 ∧
          GradedCompletion.component _ 2 (higherPart k β hβ).1 ≠ 0 := by
  refine ⟨strutBubble k, isTwoLegged_strutBubble k, ?_, ?_, ?_⟩
  · rw [component_strutBubble, if_pos rfl, if_neg (by decide), add_zero]
    exact of_ne_zero_of_card_eq_zero k _ _ rfl
  · rw [component_higherPart, if_neg (by decide)]
  · rw [component_higherPart, if_pos le_rfl, component_strutBubble, if_neg (by decide), if_pos rfl,
      zero_add]
    exact WheelSanity.wheel_two_ne_zero k

end StatementNotions.HigherPartSanity

end
