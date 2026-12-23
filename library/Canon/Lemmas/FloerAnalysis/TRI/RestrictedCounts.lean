/-
The chain map and homotopy identities of triangle counts restricted to a selection of classes.
-/
import Canon.Lemmas.FloerAnalysis.TRI.Configurations
import Canon.Lemmas.FloerAnalysis.TRI.RestrictedPoints

/-!
# Identities of restricted counts

The ends of the spaces of triangles of a class of index one are the discs of index one broken off
at a vertex of a triangle of index zero, spliced to this class.  So when for every selected
`w`-free class of index one they are evenly many, the map that counts the selected triangles of
index zero is a chain map.  With a parameter the ends of the spaces of index zero are the
triangles of the two extreme structures and the discs broken off at a vertex of a triangle of
index minus one, which gives the homotopy (Ozsváth and Szabó, Theorem 8.12, Proposition 8.13).

## Main definitions

* `FloerAnalysis.MultiDiagram.TriangleBreakings`, `FloerAnalysis.MultiDiagram.breakingClass`: the
  broken configurations and their classes.

## Main results

* `FloerAnalysis.MultiDiagram.selected_breakingClass`: they splice to selected classes.
* `FloerAnalysis.MultiDiagram.chainMap_of_ends`: the chain map identity.
* `FloerAnalysis.MultiDiagram.homotopy_of_ends`: the homotopy identity.
-/

noncomputable section

open scoped Manifold TensorProduct
open HeegaardFloer Set

namespace FloerAnalysis.MultiDiagram

variable {n : ℕ} (D : MultiDiagram n) {i j l : Fin n}
  (Jij Jjl Jil : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x)
  (S : ∀ x y v, D.TriClass (i := i) (j := j) (l := l) x y v → Prop) (μ : ℤ)
  (M : ∀ x y v, D.TriClass (i := i) (j := j) (l := l) x y v → Type)

/-- The configurations of a counted disc broken off at a vertex of a counted triangle. -/
abbrev TriangleBreakings (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l) :
    Type :=
  ((Σ x', D.DiscPoints Jij x x' × D.TrianglePoints S μ M x' y v) ⊕
      (Σ y', D.DiscPoints Jjl y y' × D.TrianglePoints S μ M x y' v)) ⊕
    (Σ v', D.TrianglePoints S μ M x y v' × D.DiscPoints Jil v' v)

/-- The class to which a broken configuration splices. -/
def breakingClass {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} :
    D.TriangleBreakings Jij Jjl Jil S μ M x y v → D.TriClass x y v
  | .inl (.inl t) => spliceFirst t.2.1.1.1 t.2.2.1.1
  | .inl (.inr t) => spliceSecond t.2.1.1.1 t.2.2.1.1
  | .inr t => spliceThird t.2.1.1.1 t.2.2.1.1

variable {Jij Jjl Jil S μ M} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)

include hij hjl hil in
/-- A broken configuration splices to a selected `w`-free class whose index is one more. -/
theorem selected_breakingClass (hS : D.IsSpliceInvariant S) {x : D.Generator i j}
    {y : D.Generator j l} {v : D.Generator i l}
    (t : D.TriangleBreakings Jij Jjl Jil S μ M x y v) :
    IsWFreeTriangle D.w (D.breakingClass Jij Jjl Jil S μ M t) ∧
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
        (D.breakingClass Jij Jjl Jil S μ M t) (μ + 1) ∧
      S x y v (D.breakingClass Jij Jjl Jil S μ M t) := by
  have ha := D.isCurveFamily_curve i
  have hb := D.isCurveFamily_curve j
  have hc := D.isCurveFamily_curve l
  rcases t with ((⟨x', ⟨⟨φ, hφw, hφ⟩, _⟩, ⟨⟨ψ, hψw, hψ, hψS⟩, _⟩⟩ |
    ⟨y', ⟨⟨φ, hφw, hφ⟩, _⟩, ⟨⟨ψ, hψw, hψ, hψS⟩, _⟩⟩) |
    ⟨v', ⟨⟨ψ, hψw, hψ, hψS⟩, _⟩, ⟨⟨φ, hφw, hφ⟩, _⟩⟩)
  · refine ⟨D.isWFreeTriangle_spliceFirst hφw hψw, ?_, (hS.first x x' y v φ ψ hφw).2 hψS⟩
    rw [add_comm]
    exact Polygon.isTriangleIndex_spliceFirst ha hb hc (D.transverse i j hij)
      (D.transverse j l hjl) (D.transverse i l hil) hφ hψ
  · refine ⟨D.isWFreeTriangle_spliceSecond hφw hψw, ?_, (hS.second x y y' v φ ψ hφw).2 hψS⟩
    rw [add_comm]
    exact Polygon.isTriangleIndex_spliceSecond ha hb hc (D.transverse i j hij)
      (D.transverse j l hjl) (D.transverse i l hil) hφ hψ
  · exact ⟨D.isWFreeTriangle_spliceThird hψw hφw,
      Polygon.isTriangleIndex_spliceThird ha hb hc (D.transverse i j hij)
        (D.transverse j l hjl) (D.transverse i l hil) hψ hφ,
      (hS.third x y v' v ψ φ hφw).2 hψS⟩

/-- **The chain map identity.**  When for every selected `w`-free class of index one the broken
configurations that splice to it are evenly many, the map that counts the selected triangles of
index zero commutes with the differentials. -/
theorem chainMap_of_ends (hS : D.IsSpliceInvariant S)
    [∀ x x', Finite (D.DiscPoints Jij (i := i) (j := j) x x')]
    [∀ y y', Finite (D.DiscPoints Jjl (i := j) (j := l) y y')]
    [∀ v' v, Finite (D.DiscPoints Jil (i := i) (j := l) v' v)]
    [∀ x y v, Finite (D.TrianglePoints S 0 M x y v)]
    {f : (D.Generator i j →₀ ZMod 2) ⊗[ZMod 2] (D.Generator j l →₀ ZMod 2) →ₗ[ZMod 2]
      (D.Generator i l →₀ ZMod 2)}
    (hf : ∀ x y v, f (Finsupp.single x 1 ⊗ₜ Finsupp.single y 1) v =
      (Nat.card (D.TrianglePoints S 0 M x y v) : ZMod 2))
    (h : ∀ x y v (k : D.TriClass x y v), IsWFreeTriangle D.w k →
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) k 1 →
      S x y v k →
      (Nat.card {t // D.breakingClass Jij Jjl Jil S 0 M t = k} : ZMod 2) = 0) :
    (D.pair i l hil).hatDifferential Jil ∘ₗ f =
      f ∘ₗ tensorDifferential ((D.pair i j hij).hatDifferential Jij)
        ((D.pair j l hjl).hatDifferential Jjl) := by
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  have : Finite (D.Generator j l) := (D.pair j l hjl).finite_generator
  have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
  have := Fintype.ofFinite (D.Generator i j)
  have := Fintype.ofFinite (D.Generator j l)
  have := Fintype.ofFinite (D.Generator i l)
  refine chainMap_of_configurations
    (DA := D.DiscPoints Jij) (DB := D.DiscPoints Jjl) (DC := D.DiscPoints Jil)
    (N := D.TrianglePoints S 0 M) (fun x x' => D.hatDifferential_single_apply hij x x')
    (fun y y' => D.hatDifferential_single_apply hjl y y')
    (fun v v' => D.hatDifferential_single_apply hil v v') hf
    (K := fun x y v => D.TriClass x y v)
    (fun x y v => D.breakingClass Jij Jjl Jil S 0 M) fun x y v k => ?_
  by_cases hk : IsWFreeTriangle D.w k ∧
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) k 1 ∧
      S x y v k
  · exact h x y v k hk.1 hk.2.1 hk.2.2
  · have : IsEmpty {t // D.breakingClass Jij Jjl Jil S 0 M t = k} := ⟨fun t => hk (by
      rw [← t.2]
      simpa using D.selected_breakingClass hij hjl hil hS t.1)⟩
    simp

variable (Jij Jjl Jil S) in
/-- The ends of the spaces with a parameter: the triangles of index zero of the two extreme
structures and the breakings of the triangles of index minus one. -/
abbrev HomotopyEnds (M₀ M₁ M : ∀ x y v, D.TriClass (i := i) (j := j) (l := l) x y v → Type)
    (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l) : Type :=
  (((D.TrianglePoints S 0 M₀ x y v ⊕ D.TrianglePoints S 0 M₁ x y v) ⊕
      (Σ x', D.DiscPoints Jij x x' × D.TrianglePoints S (-1) M x' y v)) ⊕
      (Σ y', D.DiscPoints Jjl y y' × D.TrianglePoints S (-1) M x y' v)) ⊕
    (Σ v', D.TrianglePoints S (-1) M x y v' × D.DiscPoints Jil v' v)

variable (Jij Jjl Jil S) in
/-- The class of an end of the spaces with a parameter. -/
def homotopyEndClass {M₀ M₁ M : ∀ x y v, D.TriClass (i := i) (j := j) (l := l) x y v → Type}
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} :
    D.HomotopyEnds Jij Jjl Jil S M₀ M₁ M x y v → D.TriClass x y v
  | .inl (.inl (.inl (.inl t))) => t.1.1
  | .inl (.inl (.inl (.inr t))) => t.1.1
  | .inl (.inl (.inr t)) => D.breakingClass Jij Jjl Jil S (-1) M (.inl (.inl t))
  | .inl (.inr t) => D.breakingClass Jij Jjl Jil S (-1) M (.inl (.inr t))
  | .inr t => D.breakingClass Jij Jjl Jil S (-1) M (.inr t)

/-- **The homotopy identity.**  When for every selected `w`-free class of index zero the ends of
the spaces with a parameter that belong to it are evenly many, the map that counts the selected
triangles of index minus one is a homotopy between the two extreme counts. -/
theorem homotopy_of_ends (hS : D.IsSpliceInvariant S)
    {M₀ M₁ : ∀ x y v, D.TriClass (i := i) (j := j) (l := l) x y v → Type}
    [∀ x x', Finite (D.DiscPoints Jij (i := i) (j := j) x x')]
    [∀ y y', Finite (D.DiscPoints Jjl (i := j) (j := l) y y')]
    [∀ v' v, Finite (D.DiscPoints Jil (i := i) (j := l) v' v)]
    [∀ x y v, Finite (D.TrianglePoints S 0 M₀ x y v)]
    [∀ x y v, Finite (D.TrianglePoints S 0 M₁ x y v)]
    [∀ x y v, Finite (D.TrianglePoints S (-1) M x y v)]
    {f₀ f₁ H : (D.Generator i j →₀ ZMod 2) ⊗[ZMod 2] (D.Generator j l →₀ ZMod 2) →ₗ[ZMod 2]
      (D.Generator i l →₀ ZMod 2)}
    (h₀ : ∀ x y v, f₀ (Finsupp.single x 1 ⊗ₜ Finsupp.single y 1) v =
      (Nat.card (D.TrianglePoints S 0 M₀ x y v) : ZMod 2))
    (h₁ : ∀ x y v, f₁ (Finsupp.single x 1 ⊗ₜ Finsupp.single y 1) v =
      (Nat.card (D.TrianglePoints S 0 M₁ x y v) : ZMod 2))
    (hH : ∀ x y v, H (Finsupp.single x 1 ⊗ₜ Finsupp.single y 1) v =
      (Nat.card (D.TrianglePoints S (-1) M x y v) : ZMod 2))
    (h : ∀ x y v (k : D.TriClass x y v), IsWFreeTriangle D.w k →
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) k 0 →
      S x y v k →
      (Nat.card {t : D.HomotopyEnds Jij Jjl Jil S M₀ M₁ M x y v //
        D.homotopyEndClass Jij Jjl Jil S t = k} : ZMod 2) = 0) :
    f₀ - f₁ = (D.pair i l hil).hatDifferential Jil ∘ₗ H +
      H ∘ₗ tensorDifferential ((D.pair i j hij).hatDifferential Jij)
        ((D.pair j l hjl).hatDifferential Jjl) := by
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  have : Finite (D.Generator j l) := (D.pair j l hjl).finite_generator
  have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
  have := Fintype.ofFinite (D.Generator i j)
  have := Fintype.ofFinite (D.Generator j l)
  have := Fintype.ofFinite (D.Generator i l)
  refine (LinearMap.ext fun a => by
    rw [LinearMap.sub_apply, LinearMap.add_apply, ZModModule.sub_eq_add] :
      f₀ - f₁ = f₀ + f₁).trans ?_
  refine homotopy_of_configurations
    (DA := D.DiscPoints Jij) (DB := D.DiscPoints Jjl) (DC := D.DiscPoints Jil)
    (N₀ := D.TrianglePoints S 0 M₀) (N₁ := D.TrianglePoints S 0 M₁)
    (M := D.TrianglePoints S (-1) M) (fun x x' => D.hatDifferential_single_apply hij x x')
    (fun y y' => D.hatDifferential_single_apply hjl y y')
    (fun v v' => D.hatDifferential_single_apply hil v v') h₀ h₁ hH
    (K := fun x y v => D.TriClass x y v)
    (fun x y v => D.homotopyEndClass Jij Jjl Jil S) fun x y v k => ?_
  by_cases hk : IsWFreeTriangle D.w k ∧
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) k 0 ∧
      S x y v k
  · exact h x y v k hk.1 hk.2.1 hk.2.2
  · have : IsEmpty {t : D.HomotopyEnds Jij Jjl Jil S M₀ M₁ M x y v //
        D.homotopyEndClass Jij Jjl Jil S t = k} := ⟨fun t => hk (by
      obtain ⟨t, rfl⟩ := t
      rcases t with (((t | t) | t) | t) | t
      · exact t.1.2
      · exact t.1.2
      · simpa [homotopyEndClass] using D.selected_breakingClass (Jjl := Jjl) (Jil := Jil) hij hjl
          hil hS (.inl (.inl t))
      · simpa [homotopyEndClass] using D.selected_breakingClass (Jij := Jij) (Jil := Jil) hij hjl
          hil hS (.inl (.inr t))
      · simpa [homotopyEndClass] using D.selected_breakingClass (Jij := Jij) (Jjl := Jjl) hij hjl
          hil hS (.inr t))⟩
    simp

end FloerAnalysis.MultiDiagram
