/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.HAT.DiagramCurves
import Canon.Lemmas.FloerApplications.Based.HatComplex
import Canon.Lemmas.FloerApplications.Based.TRI.FiniteDomains
import Canon.Lemmas.FloerApplications.Based.TRI.TriangleEnergy
import Canon.Lemmas.FloerApplications.Based.MultiDiagram
import Canon.Lemmas.FloerAnalysis.TRI.RestrictedPoints

/-!
# Counted discs and triangles, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.TRI.RestrictedPoints`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

noncomputable section

open scoped Manifold TensorProduct
open HeegaardFloer Set

namespace FarFloer.Based

open FloerAnalysis

namespace MultiDiagram

variable {n : ℕ} (D : MultiDiagram n)

/-- The classes of discs between two generators of a pair of families. -/
abbrev DiscClass {i j : Fin n} (x y : D.Generator i j) : Type :=
  WhitneyClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) x.1 y.1

/-- The classes of triangles connecting three generators. -/
abbrev TriClass {i j l : Fin n} (x : D.Generator i j) (y : D.Generator j l)
    (v : D.Generator i l) : Type :=
  TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))
    x.1 y.1 v.1

/-- The discs up to translation counted by the hat differential from `x` to `y`: those of the
`w`-free classes of index one. -/
abbrev DiscPoints {i j : Fin n}
    (J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x)
    (x y : D.Generator i j) : Type :=
  Σ φ : {φ : D.DiscClass x y // IsWFree (range ∘ D.curve i) (range ∘ D.curve j) D.w φ ∧
      IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ 1},
    ↥(unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) x.1 y.1 φ.1)

variable {i j l : Fin n}

/-- The counted points of the spaces `M` of the selected `w`-free classes of index `μ`. -/
abbrev TrianglePoints (S : ∀ x y v, D.TriClass (i := i) (j := j) (l := l) x y v → Prop) (μ : ℤ)
    (M : ∀ x y v, D.TriClass (i := i) (j := j) (l := l) x y v → Type)
    (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l) : Type :=
  Σ ψ : {ψ : D.TriClass x y v // IsWFreeTriangle D.w ψ ∧
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ ∧
      S x y v ψ},
    M x y v ψ.1

/-- The selection `S` of classes of triangles is *invariant under splicing*: splicing a `w`-free
disc at any of the three vertices neither leaves nor enters it. -/
structure IsSpliceInvariant
    (S : ∀ x y v, D.TriClass (i := i) (j := j) (l := l) x y v → Prop) : Prop where
  /-- At the first vertex. -/
  first : ∀ x x' y v (φ : D.DiscClass x x') (ψ : D.TriClass x' y v),
    IsWFree (range ∘ D.curve i) (range ∘ D.curve j) D.w φ →
      (S x y v (spliceFirst φ ψ) ↔ S x' y v ψ)
  /-- At the second vertex. -/
  second : ∀ x y y' v (φ : D.DiscClass y y') (ψ : D.TriClass x y' v),
    IsWFree (range ∘ D.curve j) (range ∘ D.curve l) D.w φ →
      (S x y v (spliceSecond φ ψ) ↔ S x y' v ψ)
  /-- At the third vertex. -/
  third : ∀ x y v' v (ψ : D.TriClass x y v') (φ : D.DiscClass v' v),
    IsWFree (range ∘ D.curve i) (range ∘ D.curve l) D.w φ →
      (S x y v (spliceThird ψ φ) ↔ S x y v' ψ)

/-- All classes form an invariant selection. -/
theorem isSpliceInvariant_true :
    D.IsSpliceInvariant (i := i) (j := j) (l := l) fun _ _ _ _ => True :=
  ⟨fun _ _ _ _ _ _ _ => Iff.rfl, fun _ _ _ _ _ _ _ => Iff.rfl, fun _ _ _ _ _ _ _ => Iff.rfl⟩

/-- The basepoints are off each circle. -/
theorem w_notMem_circle' (m : Fin D.k) (a : Fin n) (c : Fin D.d) :
    D.w m ∉ (range ∘ D.curve a) c :=
  D.notMem_circle (D.w_notMem_familySet m) a c

variable {x x' : D.Generator i j} {y y' : D.Generator j l} {v v' : D.Generator i l}

/-- A class of triangles is `w`-free when it has multiplicity zero at every basepoint. -/
theorem isWFreeTriangle_of_zero {ψ : D.TriClass x y v}
    (h : ∀ m, IsTriangleMultiplicity (D.w m) ψ 0) : IsWFreeTriangle D.w ψ := fun m _ =>
  ⟨fun hn => (existsUnique_isTriangleMultiplicity (D.w_notMem_circle' m i)
      (D.w_notMem_circle' m j) (D.w_notMem_circle' m l) ψ).unique hn (h m),
    fun hn => hn ▸ h m⟩

/-- A `w`-free disc spliced at the first vertex of a `w`-free triangle. -/
theorem isWFreeTriangle_spliceFirst {φ : D.DiscClass x x'} {ψ : D.TriClass x' y v}
    (hφ : IsWFree (range ∘ D.curve i) (range ∘ D.curve j) D.w φ) (hψ : IsWFreeTriangle D.w ψ) :
    IsWFreeTriangle D.w (spliceFirst φ ψ) :=
  D.isWFreeTriangle_of_zero fun m => by
    simpa using isTriangleMultiplicity_spliceFirst (D.w_notMem_circle' m i)
      (D.w_notMem_circle' m j) (D.w_notMem_circle' m l) ((hφ m 0).2 rfl) ((hψ m 0).2 rfl)

/-- A `w`-free disc spliced at the second vertex of a `w`-free triangle. -/
theorem isWFreeTriangle_spliceSecond {φ : D.DiscClass y y'} {ψ : D.TriClass x y' v}
    (hφ : IsWFree (range ∘ D.curve j) (range ∘ D.curve l) D.w φ) (hψ : IsWFreeTriangle D.w ψ) :
    IsWFreeTriangle D.w (spliceSecond φ ψ) :=
  D.isWFreeTriangle_of_zero fun m => by
    simpa using isTriangleMultiplicity_spliceSecond (D.w_notMem_circle' m i)
      (D.w_notMem_circle' m j) (D.w_notMem_circle' m l) ((hφ m 0).2 rfl) ((hψ m 0).2 rfl)

/-- A `w`-free disc spliced at the third vertex of a `w`-free triangle. -/
theorem isWFreeTriangle_spliceThird {ψ : D.TriClass x y v'} {φ : D.DiscClass v' v}
    (hψ : IsWFreeTriangle D.w ψ) (hφ : IsWFree (range ∘ D.curve i) (range ∘ D.curve l) D.w φ) :
    IsWFreeTriangle D.w (spliceThird ψ φ) :=
  D.isWFreeTriangle_of_zero fun m => by
    simpa using isTriangleMultiplicity_spliceThird (D.w_notMem_circle' m i)
      (D.w_notMem_circle' m j) (D.w_notMem_circle' m l) ((hψ m 0).2 rfl) ((hφ m 0).2 rfl)

variable (K : ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
  TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x)

end MultiDiagram

namespace MultiAnalyticData

variable {n : ℕ} {D : MultiDiagram n} (Δ : MultiAnalyticData D) {z : Finset D.Surface}
  {i j l : Fin n} {μ : ℤ}
  {S : ∀ x y v, D.TriClass (i := i) (j := j) (l := l) x y v → Prop}
  {M : ∀ x y v, D.TriClass (i := i) (j := j) (l := l) x y v → Type}

/-- **The counted triangles are finitely many**, when the non-negative selected classes have
bounded multiplicities at the marked points, the classes with points are non-negative there,
finitely many of them lie under each bound, and each class has finitely many points. -/
theorem finite_trianglePoints (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l)
    (hbound : ∃ b : ℕ, ∀ ψ : D.TriClass x y v, IsWFreeTriangle D.w ψ → S x y v ψ →
      (∀ q ∈ Δ.marked, ∀ m, IsTriangleMultiplicity q ψ m → 0 ≤ m) →
      ∀ q ∈ Δ.marked, ∀ m, IsTriangleMultiplicity q ψ m → m ≤ (b : ℤ))
    (hpos : ∀ ψ : D.TriClass x y v, Nonempty (M x y v ψ) →
      ∀ q ∈ Δ.marked, ∀ m, IsTriangleMultiplicity q ψ m → 0 ≤ m)
    (hcls : ∀ b : ℕ, {ψ : D.TriClass x y v | IsWFreeTriangle D.w ψ ∧
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ ∧
      S x y v ψ ∧ Nonempty (M x y v ψ) ∧
      ∀ q ∈ Δ.marked, ∀ m, IsTriangleMultiplicity q ψ m → m ≤ (b : ℤ)}.Finite)
    (hfin : ∀ ψ : D.TriClass x y v, IsWFreeTriangle D.w ψ →
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ →
      S x y v ψ → Finite (M x y v ψ)) :
    Finite (D.TrianglePoints S μ M x y v) := by
  obtain ⟨b, hb⟩ := hbound
  have := (hcls b).to_subtype
  have (ψ : ↥{ψ : D.TriClass x y v | IsWFreeTriangle D.w ψ ∧
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ ∧
      S x y v ψ ∧ Nonempty (M x y v ψ) ∧
      ∀ q ∈ Δ.marked, ∀ m, IsTriangleMultiplicity q ψ m → m ≤ (b : ℤ)}) :
      Finite (M x y v ψ.1) := hfin ψ.1 ψ.2.1 ψ.2.2.1 ψ.2.2.2.1
  refine Finite.of_injective (β := Σ ψ : ↥{ψ : D.TriClass x y v | IsWFreeTriangle D.w ψ ∧
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ ∧
      S x y v ψ ∧ Nonempty (M x y v ψ) ∧
      ∀ q ∈ Δ.marked, ∀ m, IsTriangleMultiplicity q ψ m → m ≤ (b : ℤ)}, M x y v ψ.1)
    (fun t => ⟨⟨t.1.1, t.1.2.1, t.1.2.2.1, t.1.2.2.2, ⟨t.2⟩,
      hb t.1.1 t.1.2.1 t.1.2.2.2 (hpos t.1.1 ⟨t.2⟩)⟩, t.2⟩) ?_
  rintro ⟨⟨ψ, hψ⟩, u⟩ ⟨⟨ψ', hψ'⟩, u'⟩ h
  cases h
  rfl

end MultiAnalyticData

end FarFloer.Based
