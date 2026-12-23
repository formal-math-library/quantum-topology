/-
Filtered chain maps and homotopies from counts of triangles.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RestrictedCounts

/-!
# Filtered triangle counts

When the ends of the spaces of triangles of index one are evenly many in every class, and the
classes with points are non-negative at the marked points, the count of the triangles of index
zero is a filtered chain map.  With a parameter the ends of the spaces of index zero make the
counts of two structures filtered homotopic (Ozsváth and Szabó, Theorem 8.12, Proposition 8.13).

## Main results

* `FloerAnalysis.MultiAnalyticData.isFilteredChainMap_of_ends`: the chain map.
* `FloerAnalysis.MultiAnalyticData.areFilteredHomotopic_of_homotopyEnds`: the homotopy.
-/

noncomputable section

open scoped Manifold TensorProduct
open HeegaardFloer Set

namespace FloerAnalysis.MultiAnalyticData

variable {n : ℕ} {D : MultiDiagram n} (Δ : MultiAnalyticData D) {z : Finset D.Surface}
  {A : ∀ a b, D.Generator a b → ℚ} {i j l : Fin n}
  {Jij Jjl Jil : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  {S : ∀ x y v, D.TriClass (i := i) (j := j) (l := l) x y v → Prop}
  {M M₀ M₁ : ∀ x y v, D.TriClass (i := i) (j := j) (l := l) x y v → Type}
  [∀ x x', Finite (D.DiscPoints Jij (i := i) (j := j) x x')]
  [∀ y y', Finite (D.DiscPoints Jjl (i := j) (j := l) y y')]
  [∀ v' v, Finite (D.DiscPoints Jil (i := i) (j := l) v' v)]

/-- **A filtered chain map** from the ends of the spaces of index one. -/
theorem isFilteredChainMap_of_ends (hz : ∀ p ∈ z, p ∉ ⋃ a, ⋃ c, range (D.curve a c))
    (hA : D.IsLevelSystem z A) (hij : i < j) (hjl : j < l) (hS : D.IsSpliceInvariant S)
    [∀ x y v, Finite (D.TrianglePoints S 0 M x y v)]
    {f : (D.Generator i j →₀ ZMod 2) ⊗[ZMod 2] (D.Generator j l →₀ ZMod 2) →ₗ[ZMod 2]
      (D.Generator i l →₀ ZMod 2)}
    (hf : ∀ x y v, f (Finsupp.single x 1 ⊗ₜ Finsupp.single y 1) v =
      (Nat.card (D.TrianglePoints S 0 M x y v) : ZMod 2))
    (hpos : ∀ x y v (ψ : D.TriClass x y v), Nonempty (M x y v ψ) →
      ∀ q ∈ Δ.marked, ∀ m, IsTriangleMultiplicity q ψ m → 0 ≤ m)
    (h : ∀ x y v (k : D.TriClass x y v), IsWFreeTriangle D.w k →
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) k 1 →
      S x y v k →
      (Nat.card {t // D.breakingClass Jij Jjl Jil S 0 M t = k} : ZMod 2) = 0) :
    IsFilteredChainMap
      ((Finsupp.basisSingleOne :
          Module.Basis (D.Generator i j) (ZMod 2) (D.Generator i j →₀ ZMod 2)).tensorProduct
        (Finsupp.basisSingleOne :
          Module.Basis (D.Generator j l) (ZMod 2) (D.Generator j l →₀ ZMod 2)))
      (tensorLevel (A i j) (A j l)) (A i l)
      (tensorDifferential ((D.pair i j hij.ne).hatDifferential Jij)
        ((D.pair j l hjl.ne).hatDifferential Jjl))
      ((D.pair i l (hij.trans hjl).ne).hatDifferential Jil) f :=
  ⟨D.chainMap_of_ends hij.ne hjl.ne (hij.trans hjl).ne hS hf h,
    Δ.doesNotRaiseLevel_of_trianglePoints hz hA hij hjl hf hpos⟩

/-- **A filtered homotopy** from the ends of the spaces with a parameter. -/
theorem areFilteredHomotopic_of_homotopyEnds (hz : ∀ p ∈ z, p ∉ ⋃ a, ⋃ c, range (D.curve a c))
    (hA : D.IsLevelSystem z A) (hij : i < j) (hjl : j < l) (hS : D.IsSpliceInvariant S)
    [∀ x y v, Finite (D.TrianglePoints S 0 M₀ x y v)]
    [∀ x y v, Finite (D.TrianglePoints S 0 M₁ x y v)]
    [∀ x y v, Finite (D.TrianglePoints S (-1) M x y v)]
    {f₀ f₁ : (D.Generator i j →₀ ZMod 2) ⊗[ZMod 2] (D.Generator j l →₀ ZMod 2) →ₗ[ZMod 2]
      (D.Generator i l →₀ ZMod 2)}
    (h₀ : ∀ x y v, f₀ (Finsupp.single x 1 ⊗ₜ Finsupp.single y 1) v =
      (Nat.card (D.TrianglePoints S 0 M₀ x y v) : ZMod 2))
    (h₁ : ∀ x y v, f₁ (Finsupp.single x 1 ⊗ₜ Finsupp.single y 1) v =
      (Nat.card (D.TrianglePoints S 0 M₁ x y v) : ZMod 2))
    (hpos : ∀ x y v (ψ : D.TriClass x y v), Nonempty (M x y v ψ) →
      ∀ q ∈ Δ.marked, ∀ m, IsTriangleMultiplicity q ψ m → 0 ≤ m)
    (h : ∀ x y v (k : D.TriClass x y v), IsWFreeTriangle D.w k →
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) k 0 →
      S x y v k →
      (Nat.card {t : D.HomotopyEnds Jij Jjl Jil S M₀ M₁ M x y v //
        D.homotopyEndClass Jij Jjl Jil S t = k} : ZMod 2) = 0) :
    AreFilteredHomotopic
      ((Finsupp.basisSingleOne :
          Module.Basis (D.Generator i j) (ZMod 2) (D.Generator i j →₀ ZMod 2)).tensorProduct
        (Finsupp.basisSingleOne :
          Module.Basis (D.Generator j l) (ZMod 2) (D.Generator j l →₀ ZMod 2)))
      (tensorLevel (A i j) (A j l)) (A i l)
      (tensorDifferential ((D.pair i j hij.ne).hatDifferential Jij)
        ((D.pair j l hjl.ne).hatDifferential Jjl))
      ((D.pair i l (hij.trans hjl).ne).hatDifferential Jil) f₀ f₁ := by
  have : Finite (D.Generator i l) := (D.pair i l (hij.trans hjl).ne).finite_generator
  obtain ⟨H, hH⟩ := exists_linearMap_two fun x y v =>
    (Nat.card (D.TrianglePoints S (-1) M x y v) : ZMod 2)
  exact ⟨H, Δ.doesNotRaiseLevel_of_trianglePoints hz hA hij hjl hH hpos,
    D.homotopy_of_ends hij.ne hjl.ne (hij.trans hjl).ne hS h₀ h₁ hH h⟩

end FloerAnalysis.MultiAnalyticData
