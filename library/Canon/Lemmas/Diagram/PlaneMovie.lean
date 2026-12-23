/-
Movies of plane diagrams.
-/
import Canon.Lemmas.Diagram.NumberedMoves

/-!
# Movies of plane diagrams

A movie of plane diagrams is a finite sequence of plane diagrams in which consecutive diagrams
differ by Reidemeister moves, by the birth or the death of a small circle, or by a saddle in a
round disc.  The components of the diagrams are numbered, and every step relates the components
of its two diagrams.
-/

open scoped ContDiff
open Metric Set

namespace Diagram

namespace PlaneDiagram

variable {n n' : ℕ}

/-- The plane diagram `D'` is the plane diagram `D` together with one more component, the
component `j₀` of `D'`: an embedded closed curve inside the open disc of radius `r` about `x`,
while `D` stays outside the closed disc. -/
def IsBirthIn (D : PlaneDiagram n) (D' : PlaneDiagram (n + 1)) (j₀ : Fin (n + 1))
    (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ) : Prop :=
  (∀ i t, D' (j₀.succAbove i) t = D i t) ∧ (∀ i t, D'.IsOver (j₀.succAbove i) t ↔ D.IsOver i t) ∧
    (∀ t, D' j₀ t ∈ ball x r) ∧ (∀ i t, D i t ∉ closedBall x r) ∧
    ∀ s t, D' j₀ s = D' j₀ t → ∃ k : ℤ, s - t = k * (2 * Real.pi)

/-- The branch of `D` through the parameter `s` of its component `i` and the branch of `D'`
through the parameter `t` of its component `j` pass through the same point in the same
direction. -/
def SameBranch (D : PlaneDiagram n) (D' : PlaneDiagram n') (i : Fin n) (s : ℝ) (j : Fin n')
    (t : ℝ) : Prop :=
  D' j t = D i s ∧ ∃ c : ℝ, 0 < c ∧ deriv (D' j) t = c • deriv (D i) s

/-- The four points `a 0`, `a 1`, `a 2`, `a 3` lie on the circle of radius `r` about `x` in
counterclockwise order. -/
def IsCcwOn (a : Fin 4 → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    Prop :=
  ∃ α : Fin 4 → ℝ, StrictMono α ∧ α 3 < α 0 + 2 * Real.pi ∧
    ∀ k, a k = x + !₂[r * Real.cos (α k), r * Real.sin (α k)]

/-- The part of `D` in the closed disc of radius `r` about `x` consists of two arcs without
crossings: the arc of the component `i 0` from the parameter `s 0` to `s 0 + l 0`, which runs
from the point `p 0` to the point `q 0`, and the arc of the component `i 1` from `s 1` to
`s 1 + l 1`, which runs from `p 1` to `q 1`; the four end points are on the boundary circle and
the rest of the two arcs is in the open disc. -/
def HasArcsIn (D : PlaneDiagram n) (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (p q : Fin 2 → EuclideanSpace ℝ (Fin 2)) : Prop :=
  (∀ z ∈ D.crossings, z ∉ closedBall x r) ∧
    ∃ (i : Fin 2 → Fin n) (s l : Fin 2 → ℝ), (∀ k, 0 < l k) ∧
      (∀ k, D (i k) (s k) = p k ∧ D (i k) (s k + l k) = q k) ∧
      (∀ k, ∀ θ ∈ Ioo 0 (l k), D (i k) (s k + θ) ∈ ball x r) ∧
      ∀ j t, D j t ∈ closedBall x r → ∃ k, ∃ θ ∈ Icc 0 (l k), SameParam j (i k) t (s k + θ)

/-- The two arcs along which `D` runs into the open disc of radius `r` about `x` from the points
`p₀` and `p₁` are joined by a straight segment on their right.  The curve `i₀` is at `p₀` at the
parameter `s₀` and stays in the open disc up to the parameter `s₀ + θ₀`, where it is at the first
end of the segment; the curve `i₁` is at `p₁` at the parameter `s₁` and stays in the open disc up
to `s₁ + θ₁`, where it is at the second end.  No point of `D` lies on the segment strictly
between its ends, and at each end the segment leaves the curve to the right of its direction. -/
def HasRightBridgeIn (D : PlaneDiagram n) (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (p₀ p₁ : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ (i₀ i₁ : Fin n) (s₀ s₁ θ₀ θ₁ : ℝ), D i₀ s₀ = p₀ ∧ D i₁ s₁ = p₁ ∧ 0 < θ₀ ∧ 0 < θ₁ ∧
    (∀ θ ∈ Ioc 0 θ₀, D i₀ (s₀ + θ) ∈ ball x r) ∧ (∀ θ ∈ Ioc 0 θ₁, D i₁ (s₁ + θ) ∈ ball x r) ∧
    (∀ u ∈ Ioo (0 : ℝ) 1, ∀ j t,
      D j t ≠ D i₀ (s₀ + θ₀) + u • (D i₁ (s₁ + θ₁) - D i₀ (s₀ + θ₀))) ∧
    planeDet (deriv (D i₀) (s₀ + θ₀)) (D i₁ (s₁ + θ₁) - D i₀ (s₀ + θ₀)) < 0 ∧
    planeDet (deriv (D i₁) (s₁ + θ₁)) (D i₀ (s₀ + θ₀) - D i₁ (s₁ + θ₁)) < 0

/-- The plane diagrams `D` and `D'` differ by a **saddle** in the closed disc of radius `r`
about `x`.  Outside the open disc they have the same branches, with the same directions and the
same overcrossings.  Four points `a 0`, `a 1`, `a 2`, `a 3` lie in counterclockwise order on the
boundary circle; the curves enter the disc at `a 0` and `a 2` and leave it at `a 1` and `a 3`.
In the disc `D` consists of an arc from `a 0` to `a 3` and an arc from `a 2` to `a 1`, and `D'`
of an arc from `a 0` to `a 1` and an arc from `a 2` to `a 3`, all without crossings.  The two
arcs of `D` have the band of the saddle on their right: a straight segment joins them there and
meets `D` at its two ends only (`Diagram.PlaneDiagram.HasRightBridgeIn`). -/
def IsSaddleIn (D : PlaneDiagram n) (D' : PlaneDiagram n') (x : EuclideanSpace ℝ (Fin 2))
    (r : ℝ) : Prop :=
  0 < r ∧
    (∀ i s, D i s ∉ ball x r → ∃ j t, SameBranch D D' i s j t ∧ (D'.IsOver j t ↔ D.IsOver i s)) ∧
    (∀ j t, D' j t ∉ ball x r → ∃ i s, SameBranch D D' i s j t ∧ (D'.IsOver j t ↔ D.IsOver i s)) ∧
    ∃ a : Fin 4 → EuclideanSpace ℝ (Fin 2), IsCcwOn a x r ∧
      D.HasArcsIn x r ![a 0, a 2] ![a 3, a 1] ∧ D'.HasArcsIn x r ![a 0, a 2] ![a 1, a 3] ∧
      D.HasRightBridgeIn x r (a 0) (a 2)

/-- The component `i` of `D` and the component `j` of `D'` have a common branch outside the open
disc of radius `r` about `x`. -/
def SharesBranchOff (D : PlaneDiagram n) (D' : PlaneDiagram n') (x : EuclideanSpace ℝ (Fin 2))
    (r : ℝ) (i : Fin n) (j : Fin n') : Prop :=
  ∃ s t, D i s ∉ ball x r ∧ SameBranch D D' i s j t

theorem SameBranch.symm {D : PlaneDiagram n} {D' : PlaneDiagram n'} {i : Fin n} {s : ℝ}
    {j : Fin n'} {t : ℝ} (h : SameBranch D D' i s j t) : SameBranch D' D j t i s := by
  obtain ⟨h1, c, hc, h2⟩ := h
  refine ⟨h1.symm, c⁻¹, inv_pos.2 hc, ?_⟩
  rw [h2, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]

theorem SharesBranchOff.symm {D : PlaneDiagram n} {D' : PlaneDiagram n'}
    {x : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {i : Fin n} {j : Fin n'}
    (h : D.SharesBranchOff D' x r i j) : D'.SharesBranchOff D x r j i := by
  obtain ⟨s, t, hs, hb⟩ := h
  exact ⟨t, s, by rwa [hb.1], hb.symm⟩

theorem IsCcwOn.mem_sphere {a : Fin 4 → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}
    {r : ℝ} (hr : 0 ≤ r) (h : IsCcwOn a x r) (k : Fin 4) : a k ∈ sphere x r := by
  obtain ⟨α, -, -, hα⟩ := h
  rw [mem_sphere_iff_norm, hα k, add_sub_cancel_left, EuclideanSpace.norm_eq]
  have h1 : (r * Real.cos (α k)) ^ 2 + (r * Real.sin (α k)) ^ 2 = r ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq (α k)]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  simp [h1, Real.sqrt_sq hr]

/-- Every component of a diagram which has two arcs in a disc, with end points on the boundary
circle, has a point off the open disc. -/
theorem HasArcsIn.exists_notMem_ball {D : PlaneDiagram n} {x : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    {p q : Fin 2 → EuclideanSpace ℝ (Fin 2)} (h : D.HasArcsIn x r p q)
    (hp : ∀ k, p k ∈ sphere x r) (i : Fin n) : ∃ s, D i s ∉ ball x r := by
  by_cases h0 : D i 0 ∈ ball x r
  · obtain ⟨-, ι, s, l, -, hpq, -, hcov⟩ := h
    obtain ⟨k, θ, -, hsame⟩ := hcov i 0 (ball_subset_closedBall h0)
    refine ⟨s k, ?_⟩
    rw [hsame.1, (hpq k).1]
    intro hmem
    have h1 := hp k
    rw [mem_sphere] at h1
    rw [mem_ball] at hmem
    linarith
  · exact ⟨0, h0⟩

/-- At a saddle every component of the first diagram has a common branch off the disc with a
component of the second. -/
theorem IsSaddleIn.exists_sharesBranchOff_left {D : PlaneDiagram n} {D' : PlaneDiagram n'}
    {x : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (h : D.IsSaddleIn D' x r) (i : Fin n) :
    ∃ j, D.SharesBranchOff D' x r i j := by
  obtain ⟨hr, h1, -, a, ha, hD, -⟩ := h
  obtain ⟨s, hs⟩ := hD.exists_notMem_ball (fun k => by
    fin_cases k <;> exact ha.mem_sphere hr.le _) i
  obtain ⟨j, t, hb, -⟩ := h1 i s hs
  exact ⟨j, s, t, hs, hb⟩

/-- At a saddle every component of the second diagram has a common branch off the disc with a
component of the first. -/
theorem IsSaddleIn.exists_sharesBranchOff_right {D : PlaneDiagram n} {D' : PlaneDiagram n'}
    {x : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (h : D.IsSaddleIn D' x r) (j : Fin n') :
    ∃ i, D.SharesBranchOff D' x r i j := by
  obtain ⟨hr, -, h2, a, ha, -, hD', -⟩ := h
  obtain ⟨t, ht⟩ := hD'.exists_notMem_ball (fun k => by
    fin_cases k <;> exact ha.mem_sphere hr.le _) j
  obtain ⟨i, s, hb, -⟩ := h2 j t ht
  exact ⟨i, s, t, by rwa [← hb.1], hb⟩

end PlaneDiagram

/-- A level of a movie of plane diagrams: a plane diagram with its number of components. -/
abbrev PlaneLevel : Type := Σ n : ℕ, PlaneDiagram n

/-- A step of a movie of plane diagrams, from the first level to the second: a chain of plane
isotopies and oriented Reidemeister moves alone, or such a chain, then the birth of a circle, the
death of a circle or a saddle, then such a chain again.  The chains keep the numbering of the
components: their isotopies carry every curve onto the curve with the same number
(`Diagram.PlaneDiagram.NumberedEquivalentWithin`). -/
inductive PlaneStep : PlaneLevel → PlaneLevel → Type
  /-- Plane isotopies and oriented Reidemeister moves. -/
  | chain {n : ℕ} {D D' : PlaneDiagram n} (h : D.NumberedEquivalentWithin Set.univ D') :
      PlaneStep ⟨n, D⟩ ⟨n, D'⟩
  /-- A circle is born as the component `j₀`. -/
  | birth {n : ℕ} {D₀ D : PlaneDiagram n} {D' D₁ : PlaneDiagram (n + 1)} (j₀ : Fin (n + 1))
      (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (h₀ : D₀.NumberedEquivalentWithin Set.univ D)
      (h : D.IsBirthIn D' j₀ x r) (h₁ : D'.NumberedEquivalentWithin Set.univ D₁) :
      PlaneStep ⟨n, D₀⟩ ⟨n + 1, D₁⟩
  /-- The component `j₀`, a circle, dies. -/
  | death {n : ℕ} {D D₁ : PlaneDiagram n} {D₀ D' : PlaneDiagram (n + 1)} (j₀ : Fin (n + 1))
      (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (h₀ : D₀.NumberedEquivalentWithin Set.univ D')
      (h : D.IsBirthIn D' j₀ x r) (h₁ : D.NumberedEquivalentWithin Set.univ D₁) :
      PlaneStep ⟨n + 1, D₀⟩ ⟨n, D₁⟩
  /-- A saddle in a round disc, read in either direction. -/
  | saddle {n n' : ℕ} {D₀ D : PlaneDiagram n} {D' D₁ : PlaneDiagram n'}
      (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (h₀ : D₀.NumberedEquivalentWithin Set.univ D)
      (h : D.IsSaddleIn D' x r ∨ D'.IsSaddleIn D x r)
      (h₁ : D'.NumberedEquivalentWithin Set.univ D₁) : PlaneStep ⟨n, D₀⟩ ⟨n', D₁⟩

namespace PlaneStep

/-- The relation between the components of the two levels of a step: the component `i` of the
first level and the component `j` of the second are parts of one component of the piece of
surface swept by the step. -/
def Rel : {X Y : PlaneLevel} → PlaneStep X Y → Fin X.1 → Fin Y.1 → Prop
  | _, _, chain _, i, j => i = j
  | _, _, birth j₀ _ _ _ _ _, i, j => j = j₀.succAbove i
  | _, _, death j₀ _ _ _ _ _, i, j => i = j₀.succAbove j
  | _, _, saddle (D := D) (D' := D') x r _ _ _, i, j => D.SharesBranchOff D' x r i j

/-- The contribution of a step to the Euler characteristic of the surface of the movie. -/
def euler : {X Y : PlaneLevel} → PlaneStep X Y → ℤ
  | _, _, chain _ => 0
  | _, _, birth _ _ _ _ _ _ => 1
  | _, _, death _ _ _ _ _ _ => 1
  | _, _, saddle _ _ _ _ _ => -1

end PlaneStep

/-- A movie of plane diagrams: levels `0, …, N` and a step from each level to the next. -/
structure PlaneMovie where
  /-- The number of steps. -/
  length : ℕ
  /-- The levels. -/
  level : Fin (length + 1) → PlaneLevel
  /-- The steps. -/
  step : ∀ i : Fin length, PlaneStep (level i.castSucc) (level i.succ)

namespace PlaneMovie

/-- The Euler characteristic of the surface of a movie: births plus deaths minus saddles. -/
def euler (M : PlaneMovie) : ℤ := ∑ i, (M.step i).euler

/-- The surface of the movie is connected: some level has a component, and every choice of
components of the levels that all steps respect chooses all components of all levels or none. -/
def IsConnected (M : PlaneMovie) : Prop :=
  (∃ i, (M.level i).1 ≠ 0) ∧ ∀ S : ∀ i, Fin (M.level i).1 → Bool,
    (∀ (i : Fin M.length) a b, (M.step i).Rel a b → S i.castSucc a = S i.succ b) →
    ∀ i a j b, S i a = S j b

/-- A movie that begins with one component is connected if every choice of components that all
steps respect and that leaves out this component chooses none. -/
theorem isConnected_of_level_zero {M : PlaneMovie} (h1 : (M.level 0).1 = 1)
    (h : ∀ S : ∀ i, Fin (M.level i).1 → Bool,
      (∀ (i : Fin M.length) a b, (M.step i).Rel a b → S i.castSucc a = S i.succ b) →
      (∀ a, S 0 a = false) → ∀ i a, S i a = false) : M.IsConnected := by
  refine ⟨⟨0, by simp [h1]⟩, fun S hS => ?_⟩
  let a₀ : Fin (M.level 0).1 := ⟨0, by simp [h1]⟩
  have key := h (fun i a => S i a != S 0 a₀) (fun i a b hab => by rw [hS i a b hab]) fun a => by
    rw [show a = a₀ from Fin.ext (by omega), bne_self_eq_false]
  have hall : ∀ i a, S i a = S 0 a₀ := fun i a => by simpa using key i a
  exact fun i a j b => (hall i a).trans (hall j b).symm

end PlaneMovie

end Diagram
