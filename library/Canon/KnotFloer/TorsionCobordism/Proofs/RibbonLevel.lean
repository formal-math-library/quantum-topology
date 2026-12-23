/-
A property of labelled grid diagrams along a ribbon movie.
-/
import Canon.KnotFloer.Tau.Proofs.LevelFamily
import Canon.KnotFloer.Tau.Proofs.LevelSteps
import Canon.Lemmas.Diagram.RibbonInduction

/-!
# Labelled grid diagrams along a ribbon movie

Let a property of a labelled grid diagram with a marked column on each component, one
distinguished label and two numbers be carried by births and by joins between labelled braids.
If it holds with both numbers `0` for the presentations of the knot at the bottom of a ribbon
movie, it holds for the presentations of the knot at the top, with both numbers equal and at most
the number of saddle steps.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `KnotFloer.RibbonLevel`: the property for every presentation of the link of a level.

## Main results

* `KnotFloer.exists_of_ribbonMovie`: the property along a ribbon movie.
-/

open scoped Manifold
open Function

namespace KnotFloer

/-- Every presentation of the link of a level, labelled by the numbers of its components, has
the property `Q` for the component `r` and the numbers `b` and `s`. -/
def RibbonLevel
    (Q : ∀ ⦃n l : ℕ⦄, Grid.Diagram n → (Fin n → Fin (l + 1)) → (Fin (l + 1) → Fin n) →
      Fin (l + 1) → ℕ → ℕ → Prop) :
    (X : Diagram.PlaneLevel) → Fin X.1 → ℕ → ℕ → Prop
  | ⟨0, _⟩, r => r.elim0
  | ⟨l + 1, D⟩, r => fun b s =>
    ∀ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (l + 1),
      D.IsDiagramOf L → ∀ (n : ℕ) (G : Grid.Diagram n) (start : Fin (l + 1) → Fin n),
        G.PresentsAt start L.toSphere → ∀ e : G.Component ≃ Fin (l + 1),
          (∀ t, e (G.comp (start t)) = t) → Q G (fun c => e (G.comp c)) start r b s

variable {Q : ∀ ⦃n l : ℕ⦄, Grid.Diagram n → (Fin n → Fin (l + 1)) → (Fin (l + 1) → Fin n) →
  Fin (l + 1) → ℕ → ℕ → Prop}

/-- **A property along a ribbon movie.**  It holds at the top with equal numbers, at most the
number of saddle steps, if it holds at the bottom with both numbers `0`, a birth raises the
first number and a join the second. -/
theorem exists_of_ribbonMovie (M : Diagram.PlaneMovie) (hdeath : ∀ i a, ∃ b, (M.step i).Rel a b)
    (heuler : M.euler = 0) {D₀ D₁ : Diagram.PlaneDiagram 1} (h0 : M.level 0 = ⟨1, D₀⟩)
    (hN : M.level (Fin.last M.length) = ⟨1, D₁⟩)
    {k₀ k₁ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hD₀ : D₀.IsDiagramOf k₀) (hD₁ : D₁.IsDiagramOf k₁)
    (base : ∀ (n : ℕ) (G : Grid.Diagram n) (start : Fin 1 → Fin n),
      G.PresentsAt start k₀.toSphere → ∀ e : G.Component ≃ Fin 1,
        Q G (fun c => e (G.comp c)) start 0 0 0)
    (birth : ∀ {n n' l : ℕ} {G : Grid.Diagram n} {G' : Grid.Diagram n'}
      {lab : Fin n → Fin (l + 1)} {lab' : Fin n' → Fin (l + 2)} {j₀ : Fin (l + 2)},
      G.IsBraidBirth lab G' lab' j₀ →
      ∀ e : G.Component ≃ Fin (l + 1), (∀ c, e (G.comp c) = lab c) →
      ∀ e' : G'.Component ≃ Fin (l + 2), (∀ c, e' (G'.comp c) = lab' c) →
      ∀ {m : Fin (l + 1) → Fin n}, (∀ t, lab (m t) = t) →
      ∀ {m' : Fin (l + 2) → Fin n'}, (∀ t, lab' (m' t) = t) →
      ∀ (r : Fin (l + 1)) (b s : ℕ), Q G lab m r b s → Q G' lab' m' (j₀.succAbove r) (b + 1) s)
    (join : ∀ {n n' l : ℕ} {G : Grid.Diagram n} {G' : Grid.Diagram n'}
      {lab : Fin n → Fin (l + 2)} {lab' : Fin n' → Fin (l + 1)} {π : Fin (l + 2) → Fin (l + 1)},
      G.IsBraidSaddle lab G' lab' π → Surjective π →
      ∀ e : G.Component ≃ Fin (l + 2), (∀ c, e (G.comp c) = lab c) →
      ∀ e' : G'.Component ≃ Fin (l + 1), (∀ c, e' (G'.comp c) = lab' c) →
      ∀ {m : Fin (l + 2) → Fin n}, (∀ t, lab (m t) = t) →
      ∀ {m' : Fin (l + 1) → Fin n'}, (∀ t, lab' (m' t) = t) →
      ∀ (r p q : Fin (l + 2)) (b s : ℕ), p ≠ q → π p = π q → q ≠ r →
      Q G lab m r b s → Q G' lab' m' (π r) b (s + 1)) :
    ∃ s ≤ Nat.card {i // (M.step i).euler = -1}, ∀ (n : ℕ) (G : Grid.Diagram n) (start : Fin 1 → Fin n),
      G.PresentsAt start k₁.toSphere → ∀ e : G.Component ≃ Fin 1,
        Q G (fun c => e (G.comp c)) start 0 s s := by
  have hstart : RibbonLevel Q ⟨1, D₀⟩ 0 0 0 := fun L hL n G start hG e _ =>
    base n G start (hG.of_isotopic (Knot.Link.isotopic_toSphere_iff.2 (hL.isotopic hD₀))) e
  suffices h : ∃ s ≤ Nat.card {i // (M.step i).euler = -1},
      RibbonLevel Q ⟨1, D₁⟩ 0 s s by
    obtain ⟨s, hs, h⟩ := h
    exact ⟨s, hs, fun n G start hG e => h k₁ hD₁ n G start hG e fun t =>
      Subsingleton.elim (α := Fin 1) _ _⟩
  refine M.ribbon_induction hdeath heuler (RibbonLevel Q) ?_ ?_ ?_ h0 hN hstart
  · intro l D D' h r b s hP
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_one.2 r.pos
    exact fun L hL => hP L ((h.isDiagramOf_iff L).2 hL)
  · intro l D D' j₀ x ρ h r b s hP
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_one.2 r.pos
    intro L' hL' n' G' start' hG' e' he'
    obtain ⟨L, hL⟩ := D.exists_isDiagramOf
    obtain ⟨n, G, start, hG⟩ := Grid.Diagram.exists_presentsAt_of_smooth l.succ_pos L.toSphere
    obtain ⟨e, he⟩ := hG.exists_labelling
    exact birth (Grid.Diagram.isBraidBirth_of_isBirthIn h hL hL' hG hG'
      (fun c => by rw [G.comp_next]) he (fun c => by rw [G'.comp_next]) he') e (fun _ => rfl) e'
      (fun _ => rfl) he he' r b s (hP L hL n G start hG e he)
  · intro l D D' x ρ h π hπ hiff r p q b s hpq hpi hq hP
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_one.2 (π r).pos
    intro L' hL' n' G' start' hG' e' he'
    obtain ⟨L, hL⟩ := D.exists_isDiagramOf
    obtain ⟨n, G, start, hG⟩ := Grid.Diagram.exists_presentsAt_of_smooth (l + 1).succ_pos L.toSphere
    obtain ⟨e, he⟩ := hG.exists_labelling
    exact join (Grid.Diagram.isBraidSaddle_of_isSaddleIn h hL hL' hG hG'
      (fun c => by rw [G.comp_next]) he (fun c => by rw [G'.comp_next]) he'
      fun i j hij => (hiff i j).1 hij) hπ e (fun _ => rfl) e' (fun _ => rfl) he he' r p q b s hpq
      hpi hq (hP L hL n G start hG e he)

end KnotFloer
