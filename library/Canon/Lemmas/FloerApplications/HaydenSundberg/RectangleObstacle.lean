/-
Runs and triangle tests with a rectangle boundary as the obstacle.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.RectangleLoops
import Canon.Lemmas.FloerApplications.HaydenSundberg.SupportedRun

/-!
# A rectangle as an obstacle

A triangle with integer vertices misses the boundary of a rectangle with integer corners if it is
separated from each of the four sides and shares no end with them.  The class of links in an open
set passes to larger open sets and to the single components.

## Main definitions and results

* `FarFloer.HaydenSundberg.rectSides`, `FarFloer.HaydenSundberg.clearOf`: the test.
* `FarFloer.HaydenSundberg.triangle_subset_compl_rectBoundary`: the triangle misses the boundary.
* `FarFloer.HaydenSundberg.IsRoundedWithin.component`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.HaydenSundberg

open Knot Knot.PolygonChain PolyLink

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The four sides of a rectangle with integer corners. -/
def rectSides (a₀ a₁ c d₀ d₁ : ℤ) : List (Point × Point) :=
  [((a₀, c, d₀), (a₁, c, d₀)), ((a₁, c, d₀), (a₁, c, d₁)), ((a₀, c, d₁), (a₁, c, d₁)),
    ((a₀, c, d₀), (a₀, c, d₁))]

/-- The segments are apart from the triangle and share no end with its base. -/
def clearOf (Q : List (Point × Point)) (A B C : Point) : Bool :=
  Q.all fun e => decide (Apart A B C e.1 e.2) &&
    decide (e.1 ≠ A ∧ e.1 ≠ B ∧ e.2 ≠ A ∧ e.2 ≠ B)

variable {s : ℝ}

/-- A clear triangle misses the segments. -/
theorem disjoint_triangle_of_clearOf (hs : 0 < s) {Q : List (Point × Point)} {A B C : Point}
    (h : clearOf Q A B C) {e : Point × Point} (he : e ∈ Q) :
    Disjoint (triangle (point s A) (point s B) (point s C))
      (segment ℝ (point s e.1) (point s e.2)) := by
  have h' := List.all_eq_true.1 h e he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
  obtain ⟨ha, h₁, h₂, h₃, h₄⟩ := h'
  rw [Set.disjoint_left]
  intro x hx hx'
  rcases eq_base_or_endpoint_of_apart hs ha hx hx' with heq | ⟨hxT, hxS⟩
  · exact h₁ (Prod.mk.inj heq).1
  · rcases hxT with rfl | rfl <;> rcases hxS with hxS | hxS
    exacts [h₁ (point_injective hs hxS).symm, h₃ (point_injective hs hxS).symm,
      h₂ (point_injective hs hxS).symm, h₄ (point_injective hs hxS).symm]

/-- **A clear triangle misses the boundary of the rectangle.** -/
theorem triangle_subset_compl_rectBoundary (hs : 0 < s) {a₀ a₁ c d₀ d₁ : ℤ} {A B C : Point}
    (h : clearOf (rectSides a₀ a₁ c d₀ d₁) A B C) {x₀ x₁ y z₀ z₁ : ℝ} (e₀ : x₀ = s * a₀)
    (e₁ : x₁ = s * a₁) (e : y = s * c) (f₀ : z₀ = s * d₀) (f₁ : z₁ = s * d₁) :
    triangle (point s A) (point s B) (point s C) ⊆ (rectBoundary x₀ x₁ y z₀ z₁)ᶜ := by
  rintro p hp ⟨h₁, h₀, h₂, hside⟩
  have key : ∀ P ∈ rectSides a₀ a₁ c d₀ d₁, p ∉ segment ℝ (point s P.1) (point s P.2) :=
    fun P hP => Set.disjoint_left.1 (disjoint_triangle_of_clearOf hs h hP) hp
  simp only [rectSides, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true, point] at key
  subst e₀ e₁ e f₀ f₁
  obtain ⟨k₁, k₂, k₃, k₄⟩ := key
  rcases hside with h | h | h | h
  exacts [k₄ (mem_segment_z h h₁ h₂), k₂ (mem_segment_z h h₁ h₂), k₁ (mem_segment_x h₁ h h₀),
    k₃ (mem_segment_x h₁ h h₀)]

variable {n : ℕ} {U U' : Set E3} {P : PolyLink n} {L L' : Link 𝓘(ℝ, E3) E3 n}

/-- An isotopy stays in larger sets. -/
theorem IsotopicWithin.mono (h : IsotopicWithin U L L') (hU : U ⊆ U') :
    IsotopicWithin U' L L' := by
  obtain ⟨F, hF, h0, h1, hm⟩ := h
  exact ⟨F, hF, h0, h1, fun u i t => hU (hm u i t)⟩

/-- An isotopy of a link gives one of each component. -/
theorem IsotopicWithin.component (h : IsotopicWithin U L L') (i : Fin n) :
    IsotopicWithin U (L.component i) (L'.component i) := by
  obtain ⟨F, hF, rfl, rfl, hm⟩ := h
  exact ⟨fun u => (F u).component i, fun _ => hF i, rfl, rfl, fun u _ t => hm u i t⟩

/-- The class of an open set lies in that of a larger one. -/
theorem IsRoundedWithin.mono (h : IsRoundedWithin U P L) (hU : U ⊆ U') :
    IsRoundedWithin U' P L := by
  obtain ⟨B, γ, q, hR, ρ, hρ, ε, hε, H⟩ := h
  exact ⟨B, γ, q, hR, ρ, hρ, ε, hε, fun M hM => (H M hM).mono hU⟩

/-- **The class of a component is the component of the class.** -/
theorem IsRoundedWithin.component (hU : IsOpen U) (hP : P.Embedded) (hc : P.carrier ⊆ U)
    (h : IsRoundedWithin U P L) (i : Fin n) :
    IsRoundedWithin U (fun _ : Fin 1 => P i) (L.component i) := by
  obtain ⟨B, γ, q, hR, ρ, hρ, ε, hε, H⟩ := h
  have hR' : Realises (fun _ : Fin 1 => P i) (fun _ => B i) γ fun _ => q i :=
    ⟨hR.lt_pi, fun _ => hR.breaks i, fun _ => hR.pl i, fun _ => hR.periodic i,
      fun _ => hR.edge_mem i, fun _ => hR.mem_edge i, fun _ => hR.inj_breaks i⟩
  have hγ : 0 < γ := hR.pos i
  have hinj := hR.injective hP
  have hloc : ∀ j, LocDir (q j) (γ / 2) := fun j =>
    (hR.pl j).locDir hγ hR.lt_pi fun s t hst => (hinj j j s t hst).2
  obtain ⟨ρ₁, hρ₁, ε₁, hε₁, H₁⟩ := exists_isotopicWithin_of_isNear (n := 1) hU
    (fun _ => hR.continuous i) (fun _ => hR.periodic i) (half_pos hγ)
    (fun j k s t hst => ⟨Subsingleton.elim j k, (hinj i i s t hst).2⟩) (fun _ => hloc i)
    fun _ => realises_mem hR hc i
  obtain ⟨M, hM⟩ := Link.exists_isNear (fun j => hR.continuous j) hR.periodic (half_pos hγ) hinj
    hloc (lt_min hρ hρ₁) (lt_min hε hε₁)
  refine ⟨_, _, _, hR', ρ₁, hρ₁, ε₁, hε₁, fun L' hL' => (H₁ L' (M.component i) hL' ?_).trans
    ((H M (hM.mono (min_le_left _ _) (min_le_left _ _))).component i)⟩
  exact ⟨fun _ t => (hM.1 i t).trans (min_le_right _ _), fun _ x w m hm hmono =>
    hM.2 i x w m hm (hmono.mono (by linarith [min_le_right ρ ρ₁])
      (by linarith [min_le_right ρ ρ₁]))⟩

end FarFloer.HaydenSundberg

end
