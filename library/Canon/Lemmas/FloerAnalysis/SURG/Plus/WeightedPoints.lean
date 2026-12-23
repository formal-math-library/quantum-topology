/-
Weighted inputs at more points.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Plus.WeightedRectangles

/-!
# Weighted inputs at more points

Points added to those of weighted sums only refine the weights.  When the discs, triangles and
rectangles are non-negative at the new points and a weight at the old points vanishes only where
the new one does, the inputs of the weighted identities at the old points are inputs at all of
them.  So with the value one at all points but the basepoint nothing more than positivity is
needed there, and labels may then be read at them.

## Main results

* `FloerAnalysis.Weighted.DiscEnds.add_points`, `FloerAnalysis.Weighted.TriangleEnds.add_points`,
  `FloerAnalysis.Weighted.RectangleEnds.add_points`: the inputs at more points.
-/

open scoped Manifold ContDiff
open Function HeegaardFloer HeegaardFloer.CurveFamily Set

noncomputable section

namespace FloerAnalysis.Weighted

open Degeneration (Gen Disc exponentOf)

variable {Λ Λ' : Type*} [CommRing Λ] [CommRing Λ'] {l l' : ℕ} {u : Fin l → Λ} {u' : Fin l' → Λ'}
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
  {α β γ δ : Fin d → Circle → S} {w : Fin l → S} {w' : Fin l' → S}
  {J Jab Jbc Jcd Jac Jad : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {K K₁ K₂ K₃ K₄ : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {Jr : ℝ × ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {f : Fin l → Fin l'} (hw : ∀ i, w' (f i) = w i)
  (hu : ∀ (e : Fin l' →₀ ℕ) (e₀ : Fin l →₀ ℕ), (∀ i, e (f i) = e₀ i) →
    weight u e₀ = 0 → weight u' e = 0)

/-- Exponents are read point by point. -/
theorem exponentOf_comp {P : Fin l → ℤ → Prop} {P' : Fin l' → ℤ → Prop}
    (h : ∀ i, P' (f i) = P i) (i : Fin l) : exponentOf P' (f i) = exponentOf P i := by
  simp [exponentOf, h i]

include hu in
/-- Fewer weights are non-zero at more points. -/
theorem finite_support_weight_add_points {T : Type*} {P : T → Fin l → ℤ → Prop}
    {P' : T → Fin l' → ℤ → Prop} (h : ∀ t i, P' t (f i) = P t i)
    (hfin : (support fun t => weight u (exponentOf (P t))).Finite) :
    (support fun t => weight u' (exponentOf (P' t))).Finite :=
  hfin.subset fun t ht h0 => ht (hu _ _ (exponentOf_comp (h t)) h0)

include hu hw

/-- **The inputs of the square of the disc sums at more points.** -/
theorem DiscEnds.add_points (h : DiscEnds u α β w J)
    (hoff : ∀ i, w' i ∈ offCurves (range ∘ α) (range ∘ β))
    (hpos : ∀ (x y : Gen α β) (t : Disc α β J x y) i n,
      IsClassMultiplicity (range ∘ α) (range ∘ β) (w' i) t.1.1 n → 0 ≤ n) :
    DiscEnds u' α β w' J where
  off := hoff
  finite x y := finite_support_weight_add_points hu (T := Disc α β J x y)
    (P := fun t i => IsClassMultiplicity (range ∘ α) (range ∘ β) (w i) t.1.1)
    (fun t i => by rw [hw i]) (h.finite x y)
  nonneg := hpos
  even x z χ h2 hχ := h.even x z χ h2 fun h0 =>
    hχ (hu _ _ (exponentOf_comp fun i => by rw [hw i]) h0)
  parity x hx := h.parity x fun h0 => hx (hu _ _ (fun i => by simp [Degeneration.ones]) h0)

/-- **The inputs of the chain map identity at more points.** -/
theorem TriangleEnds.add_points (h : TriangleEnds u α β γ w Jab Jbc Jac K)
    (hoff : ∀ i k, w' i ∉ range (α k) ∧ w' i ∉ range (β k) ∧ w' i ∉ range (γ k))
    (hab : ∀ (x x' : Gen α β) (t : Disc α β Jab x x') i n,
      IsClassMultiplicity (range ∘ α) (range ∘ β) (w' i) t.1.1 n → 0 ≤ n)
    (hbc : ∀ (y y' : Gen β γ) (t : Disc β γ Jbc y y') i n,
      IsClassMultiplicity (range ∘ β) (range ∘ γ) (w' i) t.1.1 n → 0 ≤ n)
    (hac : ∀ (v v' : Gen α γ) (t : Disc α γ Jac v v') i n,
      IsClassMultiplicity (range ∘ α) (range ∘ γ) (w' i) t.1.1 n → 0 ≤ n)
    (hpos : ∀ x y v (t : Triangle α β γ K x y v) i n,
      IsTriangleMultiplicity (w' i) t.1.1 n → 0 ≤ n) :
    TriangleEnds u' α β γ w' Jab Jbc Jac K where
  off := hoff
  finite_ab x x' := finite_support_weight_add_points hu (T := Disc α β Jab x x')
    (P := fun t i => IsClassMultiplicity (range ∘ α) (range ∘ β) (w i) t.1.1)
    (fun t i => by rw [hw i]) (h.finite_ab x x')
  finite_bc y y' := finite_support_weight_add_points hu (T := Disc β γ Jbc y y')
    (P := fun t i => IsClassMultiplicity (range ∘ β) (range ∘ γ) (w i) t.1.1)
    (fun t i => by rw [hw i]) (h.finite_bc y y')
  finite_ac v v' := finite_support_weight_add_points hu (T := Disc α γ Jac v v')
    (P := fun t i => IsClassMultiplicity (range ∘ α) (range ∘ γ) (w i) t.1.1)
    (fun t i => by rw [hw i]) (h.finite_ac v v')
  finite x y v := finite_support_weight_add_points hu (T := Triangle α β γ K x y v)
    (P := fun t i => IsTriangleMultiplicity (w i) t.1.1)
    (fun t i => by rw [hw i]) (h.finite x y v)
  nonneg_ab := hab
  nonneg_bc := hbc
  nonneg_ac := hac
  nonneg := hpos
  even x y v ψ h1 hψ := h.even x y v ψ h1 fun h0 =>
    hψ (hu _ _ (exponentOf_comp fun i => by rw [hw i]) h0)

/-- **The inputs of associativity at more points.** -/
theorem RectangleEnds.add_points
    (h : RectangleEnds u α β γ δ w Jab Jbc Jcd Jad K₁ K₂ K₃ K₄ Jr)
    (hoff : ∀ i k, w' i ∉ range (α k) ∧ w' i ∉ range (β k) ∧ w' i ∉ range (γ k) ∧
      w' i ∉ range (δ k))
    (hab : ∀ (x x' : Gen α β) (t : Disc α β Jab x x') i n,
      IsClassMultiplicity (range ∘ α) (range ∘ β) (w' i) t.1.1 n → 0 ≤ n)
    (hbc : ∀ (y y' : Gen β γ) (t : Disc β γ Jbc y y') i n,
      IsClassMultiplicity (range ∘ β) (range ∘ γ) (w' i) t.1.1 n → 0 ≤ n)
    (hcd : ∀ (z z' : Gen γ δ) (t : Disc γ δ Jcd z z') i n,
      IsClassMultiplicity (range ∘ γ) (range ∘ δ) (w' i) t.1.1 n → 0 ≤ n)
    (had : ∀ (v v' : Gen α δ) (t : Disc α δ Jad v v') i n,
      IsClassMultiplicity (range ∘ α) (range ∘ δ) (w' i) t.1.1 n → 0 ≤ n)
    (h₁ : ∀ x y v (t : Triangle α β γ K₁ x y v) i n,
      IsTriangleMultiplicity (w' i) t.1.1 n → 0 ≤ n)
    (h₂ : ∀ x y v (t : Triangle α γ δ K₂ x y v) i n,
      IsTriangleMultiplicity (w' i) t.1.1 n → 0 ≤ n)
    (h₃ : ∀ x y v (t : Triangle β γ δ K₃ x y v) i n,
      IsTriangleMultiplicity (w' i) t.1.1 n → 0 ≤ n)
    (h₄ : ∀ x y v (t : Triangle α β δ K₄ x y v) i n,
      IsTriangleMultiplicity (w' i) t.1.1 n → 0 ≤ n)
    (hpos : ∀ x y z v (t : Rectangle α β γ δ Jr x y z v) i n,
      HasRectangleWinding (w' i) t.1.1 n → 0 ≤ n) :
    RectangleEnds u' α β γ δ w' Jab Jbc Jcd Jad K₁ K₂ K₃ K₄ Jr where
  off := hoff
  discs_ab x x' := ⟨finite_support_weight_add_points hu (T := Disc α β Jab x x')
    (P := fun t i => IsClassMultiplicity (range ∘ α) (range ∘ β) (w i) t.1.1)
    (fun t i => by rw [hw i]) (h.discs_ab x x').1, hab x x'⟩
  discs_bc y y' := ⟨finite_support_weight_add_points hu (T := Disc β γ Jbc y y')
    (P := fun t i => IsClassMultiplicity (range ∘ β) (range ∘ γ) (w i) t.1.1)
    (fun t i => by rw [hw i]) (h.discs_bc y y').1, hbc y y'⟩
  discs_cd z z' := ⟨finite_support_weight_add_points hu (T := Disc γ δ Jcd z z')
    (P := fun t i => IsClassMultiplicity (range ∘ γ) (range ∘ δ) (w i) t.1.1)
    (fun t i => by rw [hw i]) (h.discs_cd z z').1, hcd z z'⟩
  discs_ad v v' := ⟨finite_support_weight_add_points hu (T := Disc α δ Jad v v')
    (P := fun t i => IsClassMultiplicity (range ∘ α) (range ∘ δ) (w i) t.1.1)
    (fun t i => by rw [hw i]) (h.discs_ad v v').1, had v v'⟩
  triangles₁ x y v := ⟨finite_support_weight_add_points hu (T := Triangle α β γ K₁ x y v)
    (P := fun t i => IsTriangleMultiplicity (w i) t.1.1)
    (fun t i => by rw [hw i]) (h.triangles₁ x y v).1, h₁ x y v⟩
  triangles₂ x y v := ⟨finite_support_weight_add_points hu (T := Triangle α γ δ K₂ x y v)
    (P := fun t i => IsTriangleMultiplicity (w i) t.1.1)
    (fun t i => by rw [hw i]) (h.triangles₂ x y v).1, h₂ x y v⟩
  triangles₃ x y v := ⟨finite_support_weight_add_points hu (T := Triangle β γ δ K₃ x y v)
    (P := fun t i => IsTriangleMultiplicity (w i) t.1.1)
    (fun t i => by rw [hw i]) (h.triangles₃ x y v).1, h₃ x y v⟩
  triangles₄ x y v := ⟨finite_support_weight_add_points hu (T := Triangle α β δ K₄ x y v)
    (P := fun t i => IsTriangleMultiplicity (w i) t.1.1)
    (fun t i => by rw [hw i]) (h.triangles₄ x y v).1, h₄ x y v⟩
  rectangles x y z v := ⟨finite_support_weight_add_points hu
    (T := Rectangle α β γ δ Jr x y z v)
    (P := fun t i => HasRectangleWinding (w i) t.1.1)
    (fun t i => by rw [hw i]) (h.rectangles x y z v).1, hpos x y z v⟩
  even x y z v k h0 hk := h.even x y z v k h0 fun e =>
    hk (hu _ _ (exponentOf_comp fun i => by rw [hw i]) e)

end FloerAnalysis.Weighted
