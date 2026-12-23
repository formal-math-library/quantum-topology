/-
Two triangle charts joined into the chart of a rectangle with a long neck.
-/
import Canon.Lemmas.FloerAnalysis.TRI.GluedTriangleChart
import Canon.Lemmas.FloerAnalysis.TRI.RectangleModel
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRegular
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRegularity

/-!
# The chart of a rectangle with a long neck

In the coordinate of the strip in which the first left vertex is the origin a rectangle of
modulus `2T` is the strip without `0` and `(0, 2T)`.  The family of structures plumbed from two
triangle families is there the first up to `2T - R` and the second, moved on by `2T`, after `R`.
Two triangle charts that agree at their common vertex, glued at the time `T`, form a chart family
of the rectangle, and the equation in it is exactly that of the first triangle before `2T - R`
and that of the second after `R`: no error comes from the domain.

## Main definitions

* `FloerAnalysis.rectangleFamily`: the plumbed family in this coordinate.
* `FloerAnalysis.IsJoinedPair`: two joined triangle charts.

## Main results

* `FloerAnalysis.rectangleFamily_left`, `FloerAnalysis.rectangleFamily_right`.
* `FloerAnalysis.IsJoinedPair.lead_zero_left`, `FloerAnalysis.IsJoinedPair.lead_zero_right`: the
  coefficients of the equation.
-/

open scoped Manifold ContDiff Topology Real
open Set Metric HeegaardFloer

noncomputable section

namespace FloerAnalysis

/-! ### The plumbed family -/

/-- The two families plumbed at the neck `T`, in the coordinate in which the first left vertex is
`-1`: the second left vertex is at the height `2T`. -/
def rectangleFamily {α : Type*} (T : ℝ) (F₁ F₂ : ℂ → α) (z : ℂ) : α :=
  plumb T F₁ F₂ (stripShift (-T) z)

/-- A translation of the strip in the coordinate of the disc. -/
theorem stripShift_trianglePoint (τ : ℝ) {x : ℝ × ℝ} (hx : x ∈ strip) :
    stripShift τ (trianglePoint x) = trianglePoint (x + (0, τ)) := by
  have hre : ((x.1 : ℂ) + x.2 * Complex.I).re ∈ Icc (0 : ℝ) 1 := by simpa using hx.1
  have h : (((x + (0, τ)).1 : ℂ) + ((x + (0, τ)).2 : ℂ) * Complex.I) =
      (x.1 + x.2 * Complex.I) + τ * Complex.I := by
    simp only [Prod.fst_add, Prod.snd_add, add_zero]
    push_cast
    ring
  simp only [trianglePoint]
  rw [h, HeegaardFloer.stripMap_add_mul_I τ hre.1 hre.2]
  rfl

variable {α : Type*} {F₁ F₂ : ℂ → α} {P : ℝ → α} {R T : ℝ} {x : ℝ × ℝ}

/-- The plumbing sees both triangles off the two left vertices. -/
theorem stripShift_mem_plumbDomain (hx : x ∈ strip) (h₀ : x ≠ 0) (h₁ : x ≠ (0, 2 * T)) :
    stripShift (-T) (trianglePoint x) ∈ plumbDomain R T puncturedTriangle puncturedTriangle := by
  have hmem : ∀ y ∈ strip, trianglePoint y ∈ closedBall (0 : ℂ) 1 := fun y hy =>
    StripDisc.stripMap_mem_closedBall (by simpa using hy.1)
  have hy : x + (0, -T) ∈ strip := ⟨by simpa using hx.1, mem_univ _⟩
  rw [stripShift_trianglePoint _ hx]
  refine ⟨hmem _ hy, fun _ => ?_, fun _ => ?_⟩ <;> rw [stripShift_trianglePoint _ hy]
  · rw [show x + (0, -T) + (0, T) = x by ext <;> simp]
    exact trianglePoint_mem ⟨hx, by simpa using h₀⟩
  · refine trianglePoint_mem ⟨⟨by simpa using hx.1, mem_univ _⟩, fun h => h₁ ?_⟩
    have e₁ := congrArg Prod.fst h
    have e₂ := congrArg Prod.snd h
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero, add_zero] at e₁ e₂
    exact Prod.ext e₁ (by simp only; linarith)

/-- Before the time `2T - R` the plumbed family is the first. -/
theorem rectangleFamily_left (hRT : R < T)
    (hp : IsPlumbable R puncturedTriangle puncturedTriangle F₁ F₂ P) (hx : x ∈ strip) (h₀ : x ≠ 0)
    (h₁ : x ≠ (0, 2 * T)) (ht : x.2 < 2 * T - R) :
    rectangleFamily T F₁ F₂ (trianglePoint x) = F₁ (trianglePoint x) := by
  have hd := stripShift_mem_plumbDomain (R := R) hx h₀ h₁
  have hy : x + (0, -T) ∈ strip := ⟨by simpa using hx.1, mem_univ _⟩
  rw [rectangleFamily, plumb_eq_left hRT hp hd ?_, stripShift_trianglePoint _ hx,
    stripShift_trianglePoint _ hy, show x + (0, -T) + (0, T) = x by ext <;> simp]
  rw [stripShift_trianglePoint _ hx]
  exact (stripMap_mem_incomingEnd_iff (T := R - T) (by simpa using hy.1)).2
    (by simp; linarith)

/-- After the time `R` the plumbed family is the second, moved. -/
theorem rectangleFamily_right (hRT : R < T)
    (hp : IsPlumbable R puncturedTriangle puncturedTriangle F₁ F₂ P) (hx : x ∈ strip) (h₀ : x ≠ 0)
    (h₁ : x ≠ (0, 2 * T)) (ht : R < x.2) :
    rectangleFamily T F₁ F₂ (trianglePoint x) = F₂ (trianglePoint (x + (0, -(2 * T)))) := by
  have hd := stripShift_mem_plumbDomain (R := R) hx h₀ h₁
  have hy : x + (0, -T) ∈ strip := ⟨by simpa using hx.1, mem_univ _⟩
  rw [rectangleFamily, plumb_eq_right hRT hp hd ?_, stripShift_trianglePoint _ hx,
    stripShift_trianglePoint _ hy, show x + (0, -T) + (0, -T) = x + (0, -(2 * T)) by
      ext
      · simp
      · simp only [Prod.snd_add]; ring]
  rw [stripShift_trianglePoint _ hx]
  exact (stripMap_mem_outgoingEnd_iff (T := R - T) (by simpa using hy.1)).2
    (by simp; linarith)

/-! ### Two joined triangle charts -/

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Tα Tβ Tγ Tδ : Set X} {x₁ y₁ w y₂ v : X} {ρ : ℝ}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)}

/-- Chart families along triangles with vertices `x₁`, `y₁`, `w` and `w`, `y₂`, `v` are joined at
`w`: both have radius `ρ` and time `R`, and beyond that time they are the same. -/
structure IsJoinedPair (Tα Tβ Tγ Tδ : Set X) (x₁ y₁ w y₂ v : X)
    (Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X) (Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ)
    (V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))) (W₁ W₂ : Set ((ℝ × ℝ) × X)) (ρ R : ℝ) : Prop where
  /-- The chart family along the first triangle. -/
  fst : IsTriangleChart Tα Tβ Tγ x₁ y₁ w Φ₁ Ψ₁ V₁ W₁ ρ R
  /-- The chart family along the second triangle. -/
  snd : IsTriangleChart Tα Tγ Tδ w y₂ v Φ₂ Ψ₂ V₂ W₂ ρ R
  /-- The families agree at `w`. -/
  agree : GLUB.AgreeBeyond R Φ₁ Φ₂ V₁ V₂

namespace IsJoinedPair

variable (h : IsJoinedPair Tα Tβ Tγ Tδ x₁ y₁ w y₂ v Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R)
include h

/-- The inverses agree at `w`. -/
theorem agree_inverse : GLUB.AgreeBeyond R Ψ₁ Ψ₂ W₁ W₂ :=
  h.agree.inverse h.fst.left_inv h.snd.left_inv h.fst.right_inv h.snd.right_inv

variable {Q : Type*} {F₁ F₂ : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {J : ℝ → ∀ z : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) z →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) z}

/-- Before the time `2T - R` the coefficients of a family in the glued chart are those of any
family with the same value there in the first chart. -/
theorem lead_zero_left_of_eq (ht : x.2 < 2 * T - R) {ξ : Fin d → ℂ} (hm : (x, ξ) ∈ V₁)
    {P : Type*} {K : Q → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
    {G : P → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {c : Q} {c' : P}
    (he : K c (trianglePoint x) = G c' (trianglePoint x)) :
    triangleLead (glueTop T Φ₁ Φ₂) K x (c, ξ) = triangleLead Φ₁ G x (c', ξ) ∧
      triangleZero (glueTop T Φ₁ Φ₂) K x (c, ξ) = triangleZero Φ₁ G x (c', ξ) := by
  have h0 : ∀ p : ℝ × ℝ, p + (0, 0) = p := fun p => by ext <;> simp
  have hev : glueTop T Φ₁ Φ₂ =ᶠ[𝓝 (x, ξ)] fun q => Φ₁ (q.1 + (0, 0), q.2) := by
    simpa only [h0, Prod.mk.eta] using glueTop_eventuallyEq_left h.agree h.fst.isOpen_source ht hm
  have hd : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ₁
      (x + (0, 0), ξ) := by
    rw [h0]
    exact (h.fst.contMDiffOn.contMDiffAt
      (h.fst.isOpen_source.mem_nhds hm)).mdifferentiableAt (by simp)
  simp only [triangleLead, triangleZero, he]
  exact ⟨by simpa only [h0] using GLUB.chartA_congr_translate hd hev,
    by simpa only [h0] using GLUB.chartB_congr_translate hd hev⟩

/-- After the time `R` the coefficients of a family in the glued chart are those of any family
with the same value at the moved point in the second chart, moved. -/
theorem lead_zero_right_of_eq (ht : R < x.2) {ξ : Fin d → ℂ}
    (hm : (x + (0, -(2 * T)), ξ) ∈ V₂) {P : Type*}
    {K : Q → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
    {G : P → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {c : Q} {c' : P}
    (he : K c (trianglePoint x) = G c' (trianglePoint (x + (0, -(2 * T))))) :
    triangleLead (glueTop T Φ₁ Φ₂) K x (c, ξ) =
        triangleLead Φ₂ G (x + (0, -(2 * T))) (c', ξ) ∧
      triangleZero (glueTop T Φ₁ Φ₂) K x (c, ξ) =
        triangleZero Φ₂ G (x + (0, -(2 * T))) (c', ξ) := by
  have hev := glueTop_eventuallyEq_right (T := T) (q := (x, ξ)) h.agree h.snd.isOpen_source ht hm
  have hd := (h.snd.contMDiffOn.contMDiffAt
    (h.snd.isOpen_source.mem_nhds hm)).mdifferentiableAt (by simp)
  simp only [triangleLead, triangleZero, he]
  exact ⟨GLUB.chartA_congr_translate hd hev, GLUB.chartB_congr_translate hd hev⟩

/-- **The coefficients before `2T - R`** are those of the first triangle. -/
theorem lead_zero_left (hRT : R < T)
    (hp : IsPlumbable R puncturedTriangle puncturedTriangle F₁ F₂ J) (hx : x ∈ strip)
    (h₀ : x ≠ 0) (h₁ : x ≠ (0, 2 * T)) (ht : x.2 < 2 * T - R) {ξ : Fin d → ℂ}
    (hm : (x, ξ) ∈ V₁) (c : Q) :
    triangleLead (glueTop T Φ₁ Φ₂) (fun _ : Q => rectangleFamily T F₁ F₂) x (c, ξ) =
        triangleLead Φ₁ (fun _ : Q => F₁) x (c, ξ) ∧
      triangleZero (glueTop T Φ₁ Φ₂) (fun _ : Q => rectangleFamily T F₁ F₂) x (c, ξ) =
        triangleZero Φ₁ (fun _ : Q => F₁) x (c, ξ) :=
  h.lead_zero_left_of_eq ht hm (rectangleFamily_left hRT hp hx h₀ h₁ ht)

/-- **The coefficients after `R`** are those of the second triangle, moved. -/
theorem lead_zero_right (hRT : R < T)
    (hp : IsPlumbable R puncturedTriangle puncturedTriangle F₁ F₂ J) (hx : x ∈ strip)
    (h₀ : x ≠ 0) (h₁ : x ≠ (0, 2 * T)) (ht : R < x.2) {ξ : Fin d → ℂ}
    (hm : (x + (0, -(2 * T)), ξ) ∈ V₂) (c : Q) :
    triangleLead (glueTop T Φ₁ Φ₂) (fun _ : Q => rectangleFamily T F₁ F₂) x (c, ξ) =
        triangleLead Φ₂ (fun _ : Q => F₂) (x + (0, -(2 * T))) (c, ξ) ∧
      triangleZero (glueTop T Φ₁ Φ₂) (fun _ : Q => rectangleFamily T F₁ F₂) x (c, ξ) =
        triangleZero Φ₂ (fun _ : Q => F₂) (x + (0, -(2 * T))) (c, ξ) :=
  h.lead_zero_right_of_eq ht hm (rectangleFamily_right hRT hp hx h₀ h₁ ht)

/-- A point with values in the ball lies in one of the two sets on its side of the neck. -/
theorem mem_glueTopSet (hRT : R < T) (hx : x ∈ strip) (h₀ : x ≠ 0) (h₁ : x ≠ (0, 2 * T))
    {ξ : Fin d → ℂ} (hξ : ξ ∈ ball (0 : Fin d → ℂ) ρ) :
    (x, ξ) ∈ glueTopSet T R V₁ V₂ := by
  rw [mem_glueTopSet_iff]
  rcases le_or_gt x.2 T with ht | ht
  · exact Or.inl ⟨show x.2 < 2 * T - R by linarith,
      h.fst.subset_source ⟨⟨hx, by simpa using h₀⟩, hξ⟩⟩
  · refine Or.inr ⟨show R < x.2 by linarith,
      h.snd.subset_source ⟨⟨⟨by simpa using hx.1, mem_univ _⟩, fun he => h₁ ?_⟩, hξ⟩⟩
    have e₁ := congrArg Prod.fst he
    have e₂ := congrArg Prod.snd he
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero, add_zero] at e₁ e₂
    exact Prod.ext e₁ (by simp only; linarith)

end IsJoinedPair

end FloerAnalysis
