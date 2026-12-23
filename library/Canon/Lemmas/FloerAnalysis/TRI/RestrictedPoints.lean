/-
The holomorphic discs and triangles counted for a selection of classes.
-/
import Canon.FloerAnalysis.HatComplex
import Canon.FloerAnalysis.TriangleLevels
import Canon.FloerAnalysis.TriangleMap
import Canon.Lemmas.FloerAnalysis.HAT.Differential
import Canon.Lemmas.FloerAnalysis.TRI.TriangleClassIndex
import Canon.Lemmas.FloerAnalysis.TRI.TriangleMapLevels

/-!
# Counted discs and triangles

In a multi-diagram the hat differential of a pair counts the discs of the classes that avoid the
basepoints and have index one, and the triangle map the triangles of those of index zero.  The
triangle counts may be restricted to a selection of classes, as long as splicing a disc that
avoids the basepoints at a vertex neither leaves nor enters it: for instance the classes whose
total at further marked points is a difference of levels.  The counted triangles are finitely
many when the non-negative selected classes have bounded multiplicities at the marked points, as
in an admissible diagram, and finitely many classes under each bound carry triangles (Ozsváth
and Szabó, Theorem 8.12).

## Main definitions

* `FloerAnalysis.MultiDiagram.DiscPoints`, `FloerAnalysis.MultiDiagram.TrianglePoints`: what is
  counted.
* `FloerAnalysis.MultiDiagram.IsSpliceInvariant`: the selections.

## Main results

* `FloerAnalysis.MultiDiagram.hatDifferential_single_apply`,
  `FloerAnalysis.MultiDiagram.triangleMap_eq_natCard`: the entries.
* `FloerAnalysis.MultiDiagram.isWFreeTriangle_spliceFirst` and its companions.
* `FloerAnalysis.MultiAnalyticData.finite_trianglePoints`,
  `FloerAnalysis.MultiAnalyticData.doesNotRaiseLevel_of_trianglePoints`.
-/

noncomputable section

open scoped Manifold TensorProduct
open HeegaardFloer Set

namespace FloerAnalysis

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

/-- **The entries of the hat differential of a pair.** -/
theorem hatDifferential_single_apply (hij : i ≠ j)
    {J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    (x y : D.Generator i j) [Finite (D.DiscPoints J x y)] :
    (D.pair i j hij).hatDifferential J (Finsupp.single x 1) y =
      (Nat.card (D.DiscPoints J x y) : ZMod 2) := by
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ D.curve i) ∩
      torus.model SymmetricProductSpace.mk (range ∘ D.curve j)) :=
    (D.pair i j hij).finite_generator
  have hiff : ∀ φ : D.DiscClass x y,
      (HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.curve i) (range ∘ D.curve j) φ 1 ∧
        (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.curve i)
            (range ∘ D.curve j) φ μ → μ = 1) ∧
          ∀ m k, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve i)
            (range ∘ D.curve j) (D.w m) φ k ↔ k = 0) ↔
      (IsWFree (range ∘ D.curve i) (range ∘ D.curve j) D.w φ ∧
        IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ 1) := fun φ =>
    ⟨fun h => ⟨h.2.2, h.1⟩, fun h => ⟨h.2, fun μ hμ =>
      (DiagramClasses.existsUnique_hasClassMaslovIndex (D.isCurveFamily_curve i)
        (D.isCurveFamily_curve j) (D.transverse i j hij) φ).unique hμ h.2, h.1⟩⟩
  let e : (Σ φ : {φ : D.DiscClass x y //
        HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.curve i) (range ∘ D.curve j) φ 1 ∧
          (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.curve i)
              (range ∘ D.curve j) φ μ → μ = 1) ∧
            ∀ m k, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve i)
              (range ∘ D.curve j) (D.w m) φ k ↔ k = 0},
      ↥(unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J
        (torus.model SymmetricProductSpace.mk (range ∘ D.curve i))
        (torus.model SymmetricProductSpace.mk (range ∘ D.curve j)) x.1 y.1 φ.1)) ≃
      D.DiscPoints J x y :=
    { toFun := fun t => ⟨⟨t.1.1, (hiff t.1.1).1 t.1.2⟩, t.2⟩
      invFun := fun t => ⟨⟨t.1.1, (hiff t.1.1).2 t.1.2⟩, t.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine Eq.trans (HatDifferential.single_apply x y) ?_
  rw [HatDifferential.diskCount_eq_natCard (Finite.of_equiv _ e.symm)]
  exact congrArg Nat.cast (Nat.card_congr e)

variable (K : ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
  TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x)

/-- **The entries of the triangle map as counted triangles.** -/
theorem triangleMap_eq_natCard (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (x : D.Generator i j)
    (y : D.Generator j l) (v : D.Generator i l) :
    triangleMap (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) D.w K
        (Finsupp.single x 1 ⊗ₜ Finsupp.single y 1) v =
      (Nat.card (D.TrianglePoints (fun _ _ _ _ => True) 0
        (fun _ _ _ ψ => ↥(triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ)) x y v) : ZMod 2) := by
  have : Finite ↥(torus (range ∘ D.curve i) ∩ torus (range ∘ D.curve l)) :=
    (D.pair i l hil).finite_generator
  rw [triangleMap_single_tmul_single_apply, ← Nat.card_coe_set_eq]
  refine congrArg Nat.cast (Nat.card_congr (Equiv.ofBijective (fun t => ⟨t.2.1, t.1.1, t.1.2.1,
    fun μ => ⟨fun hμ => (Polygon.existsUnique_isTriangleIndex (D.isCurveFamily_curve i)
        (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.transverse i j hij)
        (D.transverse j l hjl) (D.transverse i l hil) t.1.1).unique hμ t.1.2.2.1,
      fun hμ => hμ ▸ t.1.2.2.1⟩, t.2.2⟩) ⟨?_, ?_⟩).symm)
  · rintro ⟨⟨ψ, hψ⟩, u, hu⟩ ⟨⟨ψ', hψ'⟩, u', hu'⟩ h
    obtain rfl : u = u' := congrArg Subtype.val h
    obtain rfl : ψ = ψ' := by
      obtain ⟨_, e, -⟩ := hu
      obtain ⟨_, e', -⟩ := hu'
      exact e.symm.trans e'
    rfl
  · rintro ⟨u, ψ, hw, hμ, hu⟩
    exact ⟨⟨⟨ψ, hw, (hμ 0).2 rfl, trivial⟩, u, hu⟩, rfl⟩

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

/-- A map counting points of classes that are non-negative at the marked points does not raise
compatible levels, whatever the index and the selection. -/
theorem doesNotRaiseLevel_of_trianglePoints {A : ∀ a b, D.Generator a b → ℚ}
    (hz : ∀ p ∈ z, p ∉ ⋃ a, ⋃ c, range (D.curve a c)) (hA : D.IsLevelSystem z A) (hij : i < j)
    (hjl : j < l) {f : (D.Generator i j →₀ ZMod 2) ⊗[ZMod 2] (D.Generator j l →₀ ZMod 2) →ₗ[ZMod 2]
      (D.Generator i l →₀ ZMod 2)}
    (hf : ∀ x y v, f (Finsupp.single x 1 ⊗ₜ Finsupp.single y 1) v =
      (Nat.card (D.TrianglePoints S μ M x y v) : ZMod 2))
    (hpos : ∀ x y v (ψ : D.TriClass x y v), Nonempty (M x y v ψ) →
      ∀ q ∈ Δ.marked, ∀ m, IsTriangleMultiplicity q ψ m → 0 ≤ m) :
    DoesNotRaiseLevel
      ((Finsupp.basisSingleOne :
          Module.Basis (D.Generator i j) (ZMod 2) (D.Generator i j →₀ ZMod 2)).tensorProduct
        (Finsupp.basisSingleOne :
          Module.Basis (D.Generator j l) (ZMod 2) (D.Generator j l →₀ ZMod 2)))
      (tensorLevel (A i j) (A j l)) (A i l) f := by
  rintro ⟨x, y⟩ v hv
  rw [Finsupp.mem_support_iff, Module.Basis.tensorProduct_apply, Finsupp.coe_basisSingleOne,
    Finsupp.coe_basisSingleOne, hf] at hv
  obtain ⟨⟨⟨ψ, hψ⟩, u⟩⟩ : Nonempty (D.TrianglePoints S μ M x y v) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    exact hv (by simp)
  exact Δ.level_le_of_triangle hz hA hij hjl ψ hψ.1 (hpos x y v ψ ⟨u⟩)

end MultiAnalyticData

end FloerAnalysis
