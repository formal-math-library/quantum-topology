/-
The parity of the index of a normal form on the triangle.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.GlueSign
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.TriangleSign
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.ZeroMapTransport
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.SignConstant

/-!
# The parity of the index of a normal form

The number of unknowns and equations of a framing of a normal form has a parity that depends on
the ends alone.  On the strip it is the sum of the parities of the two ends.

## Main results

* `FarFloer.Signs.stripParity_eq`: the parity on the strip.
* `FarFloer.Signs.exists_triangleParity`: the parity on the triangle.
-/

open Set HeegaardFloer SingularInstanton FloerAnalysis.Orientation

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {a b c : Fin d → ℝ}

/-- **The parity on the strip.** -/
theorem stripParity_eq (ha : IsGeneric a) (hb : IsGeneric b)
    {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hS : IsPotential a b S) {f : StripBorder d}
    (hf : IsModelFraming f S) :
    ((f.m + f.n : ℕ) : ZMod 2) = endParity a + endParity b := by
  have e := congrArg (fun n : ℤ => (n : ZMod 2))
    (FloerAnalysis.Orientation.IsModelFraming.index_eq ha hb hS hf)
  push_cast at e
  simp only [endParity, Int.cast_sum]
  push_cast
  have h2 : (2 : ZMod 2) = 0 := rfl
  linear_combination e + (f.m : ZMod 2) * h2 - (∑ k, ((⌊a k / Real.pi⌋ : ℤ) : ZMod 2)) * h2

/-- Two framed normal forms with the same ends have indices of one parity. -/
theorem triangleParity_unique (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c)
    {S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hS : IsTrianglePotential a b c S)
    (hS' : IsTrianglePotential a b c S') {f f' : StripBorder d} (hf : IsTriangleFraming f S)
    (hf' : IsTriangleFraming f' S') :
    ((f.m + f.n : ℕ) : ZMod 2) = ((f'.m + f'.n : ℕ) : ZMod 2) := by
  let γ : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun τ p => (1 - τ) • S p + τ • S' p
  have hγ : ∀ τ ∈ Icc (0 : ℝ) 1, IsTrianglePotential a b c (γ τ) := fun τ hτ =>
    convex_isTrianglePotential a b c hS hS' (sub_nonneg.2 hτ.2) hτ.1 (sub_add_cancel 1 τ)
  have hγc : IsTriangleSupContinuous γ (Icc 0 1) :=
    isTriangleSupContinuous_segment continuousOn_id hS hS'
  have e0 : γ 0 = S := funext fun p => by simp only [γ]; module
  have e1 : γ 1 = S' := funext fun p => by simp only [γ]; module
  have hR := fun τ hτ => realises_triangleModelMap ha hb hc (hγ τ hτ)
  have hL := fun τ hτ => isFredholm_triangleModelMap (hγ τ hτ) ha hb hc
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have e := (triangleSpaces d).index_eq_of_continuousOn hR hL
    (continuousOn_triangleModelMap hγ hγc) h0 h1
  rw [(triangleSpaces d).index_eq_of_isFraming (hR 0 h0) (hL 0 h0) (f := f) (by rwa [e0]),
    (triangleSpaces d).index_eq_of_isFraming (hR 1 h1) (hL 1 h1) (f := f') (by rwa [e1])] at e
  have h := congrArg (fun n : ℤ => (n : ZMod 2)) e
  push_cast at h ⊢
  have h2 : (2 : ZMod 2) = 0 := rfl
  linear_combination h + ((f.m : ZMod 2) - f'.m) * h2

/-- **The parity on the triangle.** -/
theorem exists_triangleParity :
    ∃ I : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → ZMod 2,
      ∀ a b c, IsGeneric a → IsGeneric b → IsGeneric c →
        ∀ S f, IsTrianglePotential a b c S → IsTriangleFraming f S →
          ((f.m + f.n : ℕ) : ZMod 2) = I a b c := by
  choose! I hI using fun a b c (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c) =>
    show ∃ i : ZMod 2, ∀ S (f : StripBorder d), IsTrianglePotential a b c S →
        IsTriangleFraming f S → ((f.m + f.n : ℕ) : ZMod 2) = i by
      obtain ⟨R, S₀, hS₀, -⟩ := exists_static_trianglePotential a b c
      obtain ⟨f₀, hf₀⟩ := exists_isTriangleFraming ha hb hc hS₀
      exact ⟨_, fun S f hS hf => triangleParity_unique ha hb hc hS hS₀ hf hf₀⟩
  exact ⟨I, hI⟩

end FarFloer.Signs
