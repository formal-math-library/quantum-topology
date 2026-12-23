/-
Weighted inputs at a list of points with one value different from one.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Plus.WeightedRectangles

/-!
# One value different from one

When all values of a list of points are one but the value at one point, weights see that point
alone.  So the inputs of the weighted identities at that point alone are those at the whole list,
as soon as nothing is negative at the other points either.

## Main results

* `FloerAnalysis.Weighted.weight_eq_pow`: the weight.
* `FloerAnalysis.Weighted.discSum_eq_point`, `triangleSum_eq_point`: the sums.
* `FloerAnalysis.Weighted.TriangleEnds.of_point`, `RectangleEnds.of_point`: the inputs at the list.
-/

open scoped Manifold ContDiff
open Function HeegaardFloer HeegaardFloer.CurveFamily Set

noncomputable section

namespace FloerAnalysis.Weighted

open Degeneration (Gen Disc exponentOf)

variable {Λ : Type*} [CommRing Λ] {l : ℕ} {u : Fin l → Λ} {i₀ : Fin l} {U : Λ}
  (hu : ∀ i, i ≠ i₀ → u i = 1) (hU : u i₀ = U)

include hu hU in
/-- The weight is a power of the value at the point. -/
theorem weight_eq_pow (e : Fin l →₀ ℕ) : weight u e = U ^ e i₀ := by
  rw [weight, Finset.prod_eq_single i₀ (fun i _ hi => by rw [hu i hi, one_pow])
    fun h => absurd (Finset.mem_univ _) h, hU]

include hu hU in
/-- The weight of multiplicities is their weight at the point alone. -/
theorem weight_exponentOf_eq (P : Fin l → ℤ → Prop) :
    weight u (exponentOf P) = weight (fun _ : Fin 1 => U) (exponentOf fun _ => P i₀) := by
  rw [weight_eq_pow hu hU, weight, Fin.prod_univ_one]
  simp [exponentOf]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {α β γ δ : Fin d → Circle → S} {w : Fin l → S}
  {Jab Jbc Jcd Jac Jad : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {K K₁ K₂ K₃ K₄ : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {Jr : ℝ × ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

include hu hU in
/-- The disc sums at the list are those at the point alone. -/
theorem discSum_eq_point (x x' : Gen α β) :
    discSum u α β w Jab x x' = discSum (fun _ : Fin 1 => U) α β (fun _ => w i₀) Jab x x' :=
  finsum_congr fun _ => weight_exponentOf_eq hu hU _

include hu hU in
/-- The triangle sums at the list are those at the point alone. -/
theorem triangleSum_eq_point (x : Gen α β) (y : Gen β γ) (v : Gen α γ) :
    triangleSum u α β γ w K x y v =
      triangleSum (fun _ : Fin 1 => U) α β γ (fun _ => w i₀) K x y v :=
  finsum_congr fun _ => weight_exponentOf_eq hu hU _

include hu hU in
/-- **The inputs of the chain map identity at the list.** -/
theorem TriangleEnds.of_point
    (h : TriangleEnds (fun _ : Fin 1 => U) α β γ (fun _ => w i₀) Jab Jbc Jac K)
    (hoff : ∀ i k, w i ∉ range (α k) ∧ w i ∉ range (β k) ∧ w i ∉ range (γ k))
    (hab : ∀ (x x' : Gen α β) (t : Disc α β Jab x x') i n,
      IsClassMultiplicity (range ∘ α) (range ∘ β) (w i) t.1.1 n → 0 ≤ n)
    (hbc : ∀ (y y' : Gen β γ) (t : Disc β γ Jbc y y') i n,
      IsClassMultiplicity (range ∘ β) (range ∘ γ) (w i) t.1.1 n → 0 ≤ n)
    (hac : ∀ (v v' : Gen α γ) (t : Disc α γ Jac v v') i n,
      IsClassMultiplicity (range ∘ α) (range ∘ γ) (w i) t.1.1 n → 0 ≤ n)
    (hnn : ∀ x y v (t : Triangle α β γ K x y v) i n,
      IsTriangleMultiplicity (w i) t.1.1 n → 0 ≤ n) :
    TriangleEnds u α β γ w Jab Jbc Jac K where
  off := hoff
  finite_ab x x' := (h.finite_ab x x').subset fun t ht h0 => ht <| by
    exact (weight_exponentOf_eq hu hU _).trans h0
  finite_bc y y' := (h.finite_bc y y').subset fun t ht h0 => ht <| by
    exact (weight_exponentOf_eq hu hU _).trans h0
  finite_ac v v' := (h.finite_ac v v').subset fun t ht h0 => ht <| by
    exact (weight_exponentOf_eq hu hU _).trans h0
  finite x y v := (h.finite x y v).subset fun t ht h0 => ht <| by
    exact (weight_exponentOf_eq hu hU _).trans h0
  nonneg_ab := hab
  nonneg_bc := hbc
  nonneg_ac := hac
  nonneg := hnn
  even x y v ψ hψ hne := h.even x y v ψ hψ fun h0 =>
    hne ((weight_exponentOf_eq hu hU _).trans h0)

include hu hU in
/-- **The inputs of associativity at the list.** -/
theorem RectangleEnds.of_point
    (h : RectangleEnds (fun _ : Fin 1 => U) α β γ δ (fun _ => w i₀) Jab Jbc Jcd Jad K₁ K₂ K₃ K₄ Jr)
    (hoff : ∀ i k, w i ∉ range (α k) ∧ w i ∉ range (β k) ∧ w i ∉ range (γ k) ∧
      w i ∉ range (δ k))
    (hab : ∀ (x x' : Gen α β) (t : Disc α β Jab x x') i n,
      IsClassMultiplicity (range ∘ α) (range ∘ β) (w i) t.1.1 n → 0 ≤ n)
    (hbc : ∀ (y y' : Gen β γ) (t : Disc β γ Jbc y y') i n,
      IsClassMultiplicity (range ∘ β) (range ∘ γ) (w i) t.1.1 n → 0 ≤ n)
    (hcd : ∀ (z z' : Gen γ δ) (t : Disc γ δ Jcd z z') i n,
      IsClassMultiplicity (range ∘ γ) (range ∘ δ) (w i) t.1.1 n → 0 ≤ n)
    (had : ∀ (v v' : Gen α δ) (t : Disc α δ Jad v v') i n,
      IsClassMultiplicity (range ∘ α) (range ∘ δ) (w i) t.1.1 n → 0 ≤ n)
    (h₁ : ∀ x y p (t : Triangle α β γ K₁ x y p) i n,
      IsTriangleMultiplicity (w i) t.1.1 n → 0 ≤ n)
    (h₂ : ∀ x y p (t : Triangle α γ δ K₂ x y p) i n,
      IsTriangleMultiplicity (w i) t.1.1 n → 0 ≤ n)
    (h₃ : ∀ x y p (t : Triangle β γ δ K₃ x y p) i n,
      IsTriangleMultiplicity (w i) t.1.1 n → 0 ≤ n)
    (h₄ : ∀ x y p (t : Triangle α β δ K₄ x y p) i n,
      IsTriangleMultiplicity (w i) t.1.1 n → 0 ≤ n)
    (hr : ∀ x y z v (t : Rectangle α β γ δ Jr x y z v) i n,
      HasRectangleWinding (w i) t.1.1 n → 0 ≤ n) :
    RectangleEnds u α β γ δ w Jab Jbc Jcd Jad K₁ K₂ K₃ K₄ Jr := by
  have key : ∀ P : Fin l → ℤ → Prop,
      weight u (exponentOf P) = weight (fun _ : Fin 1 => U) (exponentOf fun _ => P i₀) :=
    weight_exponentOf_eq hu hU
  refine
    { off := hoff
      discs_ab := fun a b => ⟨(h.discs_ab a b).1.subset fun t ht h0 => ht ((key _).trans h0),
        hab a b⟩
      discs_bc := fun a b => ⟨(h.discs_bc a b).1.subset fun t ht h0 => ht ((key _).trans h0),
        hbc a b⟩
      discs_cd := fun a b => ⟨(h.discs_cd a b).1.subset fun t ht h0 => ht ((key _).trans h0),
        hcd a b⟩
      discs_ad := fun a b => ⟨(h.discs_ad a b).1.subset fun t ht h0 => ht ((key _).trans h0),
        had a b⟩
      triangles₁ := fun a b c => ⟨(h.triangles₁ a b c).1.subset fun t ht h0 =>
        ht ((key _).trans h0), h₁ a b c⟩
      triangles₂ := fun a b c => ⟨(h.triangles₂ a b c).1.subset fun t ht h0 =>
        ht ((key _).trans h0), h₂ a b c⟩
      triangles₃ := fun a b c => ⟨(h.triangles₃ a b c).1.subset fun t ht h0 =>
        ht ((key _).trans h0), h₃ a b c⟩
      triangles₄ := fun a b c => ⟨(h.triangles₄ a b c).1.subset fun t ht h0 =>
        ht ((key _).trans h0), h₄ a b c⟩
      rectangles := fun a b c e => ⟨(h.rectangles a b c e).1.subset fun t ht h0 =>
        ht ((key _).trans h0), hr a b c e⟩
      even := fun x y z v k hk hne => h.even x y z v k hk fun h0 => hne ((key _).trans h0) }

end FloerAnalysis.Weighted

end
