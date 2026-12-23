/-
Spin^c structures on four-manifolds with boundary, their Chern classes, squares and restrictions.
-/
import Canon.AlgebraicTopology.CochainCup
import Canon.AlgebraicTopology.ComplexGenerator
import Canon.AlgebraicTopology.RelativePath
import Canon.EulerStructure.VectorFieldClass
import Canon.Manifold.FundamentalCycle
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.VectorBundle.Constructions

/-!
# `Spin^c` structures on four-manifolds

A `Spin^c` structure on an oriented four-manifold `X`, possibly with boundary, is given by an
almost complex structure `J` on the complement of finitely many interior points, up to isotopy
away from a compact one-manifold, which may end on the boundary.  Its Chern class is that of the
complex plane bundle `(TX, J)`,
and it restricts on a boundary component `Y` to the class of the field normal to the complex
tangencies.

The Chern class of a complex plane bundle is that of its determinant.  It is found here without
forming that bundle: among pairs of tangent vectors those that are complex linearly independent
have as complement the zero set of the determinant, so a class relative to the independent pairs
that is the pull-back of the generator by the determinant on every fibre pulls back along the
zero section to the Chern class.

## Main definitions

* `FloerAnalysis.AlmostComplexPair oX`: the pairs `(J, P)`.
* `FloerAnalysis.SpinCStructure oX`: their homology classes.
* `FloerAnalysis.RestrictsTo oY j s t`: the structure `s` restricts to `t` on the boundary piece
  `j : Y → X`.
* `FloerAnalysis.IsChernClass S c`: `c` is the integral first Chern class of a pair.
* `FloerAnalysis.IsCupSquare oX c q`: `q` is the square of a rational class of `X`.
* `FloerAnalysis.IsChernSquare oX s q`: `q = c₁(s)²`.
* `FloerAnalysis.IsNegativeDefinite oX`: the intersection form of `X` is negative definite.
-/

open scoped Manifold ContDiff Bundle
open Set Module AlgebraicTopology

noncomputable section

namespace FloerAnalysis

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X]

/-- The family `H` of endomorphisms of the tangent spaces is, for the parameters in `[0, 1]`, a
continuous family of almost complex structures over the set `U` that induce the orientation
`oX`: it is continuous, each has square `-1`, and `(a, J a, b, J b)` is positive whenever it is
a basis. -/
def IsAlmostComplexFamilyOn (oX : Manifold.Orientation (𝓡∂ 4) X) (U : Set X)
    (H : ℝ → ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x) : Prop :=
  ContinuousOn
      (fun p : ℝ × TangentBundle (𝓡∂ 4) X =>
        (⟨p.2.1, H p.1 p.2.1 p.2.2⟩ : TangentBundle (𝓡∂ 4) X))
      (Icc 0 1 ×ˢ (Bundle.TotalSpace.proj ⁻¹' U)) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U, (∀ v, H t x (H t x v) = -v) ∧
      ∀ b : Basis (Fin 4) ℝ (TangentSpace (𝓡∂ 4) x), b 1 = H t x (b 0) → b 3 = H t x (b 2) →
        (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = oX.toFun x

/-- A *pair `(J, P)`* on the oriented four-manifold `X`: a finite set `P` of interior points and a
continuous almost complex structure `J` on its complement that induces the orientation.

See more: ozsvath-szabo-holomorphic-disks p.62
Convention: `P` lies in the interior, the source's manifold with boundary; `J` is extended by zero at the points of `P`, so that a pair carries no other data; almost complex structures are continuous and induce the orientation of `X`. -/
structure AlmostComplexPair (oX : Manifold.Orientation (𝓡∂ 4) X) where
  /-- The finite set `P`. -/
  punctures : Finset X
  /-- The points of `P` are interior. -/
  isInterior : ∀ p ∈ punctures, (𝓡∂ 4).IsInteriorPoint p
  /-- The almost complex structure, zero at the points of `P`. -/
  J : ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x
  /-- `J` vanishes at the points of `P`. -/
  eq_zero : ∀ p ∈ punctures, J p = 0
  /-- `J` is an almost complex structure of `X` off `P`. -/
  isAlmostComplex : IsAlmostComplexFamilyOn oX (punctures : Set X)ᶜ fun _ => J

/-- The set `C` is a compact smooth one-manifold with boundary in `X`: the image of an embedding
of finitely many intervals and circles with nowhere zero velocities, of which only ends of
intervals lie on the boundary of `X`. -/
def IsEmbeddedOneManifold (C : Set X) : Prop :=
  ∃ (m n : ℕ) (a : Fin m → ℝ → X) (c : Fin n → Circle → X),
    (∀ i, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 4) ∞ (a i) (Icc 0 1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1,
        Function.Injective (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 4) (a i) (Icc 0 1) s)) ∧
    (∀ i, ContMDiff (𝓡 1) (𝓡∂ 4) ∞ (c i) ∧
      ∀ z, Function.Injective (mfderiv (𝓡 1) (𝓡∂ 4) (c i) z)) ∧
    (∀ i, ∀ s ∈ Ioo (0 : ℝ) 1, (𝓡∂ 4).IsInteriorPoint (a i s)) ∧
    (∀ i z, (𝓡∂ 4).IsInteriorPoint (c i z)) ∧
    Topology.IsEmbedding (Sum.elim (fun p : Fin m × Icc (0 : ℝ) 1 => a p.1 p.2)
      fun p : Fin n × Circle => c p.1 p.2) ∧
    C = range (Sum.elim (fun p : Fin m × Icc (0 : ℝ) 1 => a p.1 p.2)
      fun p : Fin n × Circle => c p.1 p.2)

variable {oX : Manifold.Orientation (𝓡∂ 4) X}

/-- Two pairs are *homologous*: off some compact one-manifold with boundary in `X` that contains
the points of both, their almost complex structures are isotopic.

See more: ozsvath-szabo-holomorphic-disks p.62
Convention: of the one-manifold only ends of intervals may lie on the boundary, so on a boundary component the fields are kept up to homotopy off finitely many points; isotopic means joined by a continuous family of almost complex structures there. -/
def AlmostComplexPair.Homologous (S S' : AlmostComplexPair oX) : Prop :=
  ∃ (C : Set X) (H : ℝ → ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x),
    IsEmbeddedOneManifold C ∧ (S.punctures : Set X) ∪ S'.punctures ⊆ C ∧
      IsAlmostComplexFamilyOn oX Cᶜ H ∧ ∀ x ∉ C, H 0 x = S.J x ∧ H 1 x = S'.J x

/-- A *`Spin^c` structure* on the oriented four-manifold `X`: a homology class of pairs `(J, P)`.

See more: ozsvath-szabo-holomorphic-disks p.62
Convention: classes of the equivalence relation generated by being homologous; the source treats being homologous as an equivalence relation, and its transitivity is not proved here. -/
def SpinCStructure (oX : Manifold.Orientation (𝓡∂ 4) X) : Type :=
  Quot (AlmostComplexPair.Homologous (oX := oX))

/-- The class of a pair `(J, P)`. -/
def AlmostComplexPair.spinC (S : AlmostComplexPair oX) : SpinCStructure oX :=
  Quot.mk _ S

section Restriction

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- The field `v` on the oriented three-manifold `Y`, mapped to the boundary of `X` by `j`, is a
positive normal of the complex tangencies `ξ = TY ∩ J TY`: it is transverse to `ξ`, and
`(v, e, J e)` is a positive basis for `e` in `ξ` not zero. -/
def IsPositiveNormal (oY : Manifold.Orientation (𝓡 3) Y) (j : Y → X)
    (J : ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x)
    (v : ∀ y : Y, TangentSpace (𝓡 3) y) : Prop :=
  ∀ y, (∀ w, J (j y) (mfderiv (𝓡 3) (𝓡∂ 4) j y (v y)) ≠ mfderiv (𝓡 3) (𝓡∂ 4) j y w) ∧
    ∀ b : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) y), b 0 = v y →
      J (j y) (mfderiv (𝓡 3) (𝓡∂ 4) j y (b 1)) = mfderiv (𝓡 3) (𝓡∂ 4) j y (b 2) →
        (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = oY.toFun y

/-- The map `j` embeds the three-manifold `Y` as a piece of the boundary of `X`: it is a smooth
closed embedding with injective differentials whose values are boundary points, so its image is
a union of components of the boundary. -/
def IsBoundaryPiece (j : Y → X) : Prop :=
  ContMDiff (𝓡 3) (𝓡∂ 4) ∞ j ∧ Topology.IsClosedEmbedding j ∧
    (∀ y, Function.Injective (mfderiv (𝓡 3) (𝓡∂ 4) j y)) ∧ ∀ y, j y ∈ (𝓡∂ 4).boundary X

/-- The `Spin^c` structure `s` of `X` *restricts to `t`* on the three-manifold `Y` with the
orientation `oY`, a piece of the boundary of `X` through `j`: for a pair of class `s` the positive
normal field of the oriented plane field of complex tangencies along `Y` is a field of class `t`.

See more: ozsvath-szabo-holomorphic-disks p.62 ; ozsvath-szabo-heegaard-floer-homologies p.21
Convention: `Y` is identified with a union of boundary components by the smooth embedding `j`; the plane field is oriented by `J` and its normal by `oY`, which may be the boundary orientation or its reverse; so the incoming end of a cobordism gets its class with its own orientation. -/
def RestrictsTo (oY : Manifold.Orientation (𝓡 3) Y) (j : Y → X) (s : SpinCStructure oX)
    (t : Manifold.VectorFieldClass (𝓡 3) Y) : Prop :=
  IsBoundaryPiece j ∧ ∃ S : AlmostComplexPair oX, S.spinC = s ∧
    ∃ (v : ∀ y : Y, TangentSpace (𝓡 3) y)
      (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v),
      IsPositiveNormal oY j S.J v ∧ Manifold.VectorFieldClass.mk v hv = t

end Restriction

namespace AlmostComplexPair

variable (S : AlmostComplexPair oX)

/-- The pairs of tangent vectors at one point off `P`. -/
abbrev Pairs : Type :=
  {p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))
    ((TangentSpace (𝓡∂ 4) : X → Type) ×ᵇ (TangentSpace (𝓡∂ 4) : X → Type)) //
      p.proj ∉ S.punctures}

/-- The pairs `(a, b)` that are linearly independent over `J`. -/
def independentPairs : Set S.Pairs :=
  {p | LinearIndependent ℝ ![p.1.2.1, S.J p.1.proj p.1.2.1, p.1.2.2, S.J p.1.proj p.1.2.2]}

/-- The inclusion of the pairs at one point. -/
def pairsAt (x : X) (hx : x ∉ S.punctures) :
    C(TangentSpace (𝓡∂ 4) x × TangentSpace (𝓡∂ 4) x, S.Pairs) :=
  ⟨fun p => ⟨⟨x, p⟩, hx⟩,
    (FiberBundle.totalSpaceMk_isInducing _
      ((TangentSpace (𝓡∂ 4) : X → Type) ×ᵇ (TangentSpace (𝓡∂ 4) : X → Type)) x).continuous
      |>.subtype_mk fun _ => hx⟩

/-- The zero section of the pairs. -/
def zeroPair : C(↥(S.punctures : Set X)ᶜ, S.Pairs) :=
  ⟨fun x => ⟨⟨x.1, 0⟩, x.2⟩,
    ((Bundle.Trivialization.continuous_zeroSection ℝ).comp continuous_subtype_val).subtype_mk
      fun x => x.2⟩

/-- The determinant of a pair of vectors in a complex linear frame, a vector of `ℂ^1`. -/
def determinant (x : X) (φ : TangentSpace (𝓡∂ 4) x ≃L[ℝ] ℂ × ℂ) :
    C(TangentSpace (𝓡∂ 4) x × TangentSpace (𝓡∂ 4) x, Fin 1 → ℂ) :=
  ⟨fun p _ => (φ p.1).1 * (φ p.2).2 - (φ p.1).2 * (φ p.2).1, by fun_prop⟩

/-- In a complex linear frame the determinant of an independent pair is not zero. -/
theorem mapsTo_determinant (x : X) (hx : x ∉ S.punctures)
    (φ : TangentSpace (𝓡∂ 4) x ≃L[ℝ] ℂ × ℂ)
    (hφ : ∀ v, φ (S.J x v) = Complex.I • φ v) :
    MapsTo (determinant x φ) (S.pairsAt x hx ⁻¹' S.independentPairs) {0}ᶜ := by
  intro p hp h0
  have hd : (φ p.1).1 * (φ p.2).2 - (φ p.1).2 * (φ p.2).1 = 0 :=
    congrFun (show determinant x φ p = 0 from h0) 0
  have hli : LinearIndependent ℝ ![p.1, S.J x p.1, p.2, S.J x p.2] := hp
  have ha : φ p.1 ≠ 0 := fun h => hli.ne_zero 0 (φ.map_eq_zero_iff.1 h)
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, φ p.2 = ζ • φ p.1 := by
    by_cases h1 : (φ p.1).1 = 0
    · have h2 : (φ p.1).2 ≠ 0 := fun h2 => ha (Prod.ext h1 h2)
      refine ⟨(φ p.2).2 / (φ p.1).2, Prod.ext ?_ ?_⟩
      · simp only [h1, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hd
        simp [h1, hd.resolve_left h2]
      · simp [h2]
    · refine ⟨(φ p.2).1 / (φ p.1).1, Prod.ext ?_ ?_⟩
      · simp [h1]
      · simp only [Prod.smul_snd, smul_eq_mul]
        field_simp
        linear_combination hd
  have hcomb : ζ.re • p.1 + ζ.im • S.J x p.1 + (-1 : ℝ) • p.2 = 0 := φ.injective <| by
    rw [map_add, map_add, map_smul, map_smul, map_smul, hφ, hζ, map_zero]
    have e : ∀ a : ℂ, ζ.re • a + ζ.im • (Complex.I • a) + (-1 : ℝ) • (ζ • a) = 0 := fun a => by
      apply Complex.ext
      all_goals simp
      all_goals ring
    exact Prod.ext (e _) (e _)
  have := Fintype.linearIndependent_iff.1 hli ![ζ.re, ζ.im, -1, 0]
    (by simpa [Fin.sum_univ_four] using hcomb) 2
  simp at this

/-- The class `c` of `H²(X; ℤ)` is the *first Chern class* `c₁(J, P)` of the pair: its restriction
to `X ∖ P` is the pull-back by the zero section of a class of pairs of tangent vectors relative to
the independent pairs which at each point is the pull-back of the generator of `H²(ℂ, ℂ ∖ 0)` by
the determinant in every complex linear frame.

See more: ozsvath-szabo-holomorphic-disks p.62
Convention: the generator is the one of the complex orientation, so this is `c₁` of the determinant line; a relation, existence and uniqueness being theorems. -/
def IsChernClass (c : relativeCohomology ℤ X ℤ (∅ : Set X) 2) : Prop :=
  ∃ τ : relativeCohomology ℤ S.Pairs ℤ S.independentPairs 2,
    (∀ (x : X) (hx : x ∉ S.punctures) (φ : TangentSpace (𝓡∂ 4) x ≃L[ℝ] ℂ × ℂ)
      (hφ : ∀ v, φ (S.J x v) = Complex.I • φ v),
      relativeCohomology.map ℤ ℤ 2 (S.pairsAt x hx) (mapsTo_preimage _ _) τ =
        relativeCohomology.map ℤ ℤ 2 (determinant x φ) (S.mapsTo_determinant x hx φ hφ)
          (relativeCohomology.complexGenerator 1)) ∧
      relativeCohomology.map ℤ ℤ 2
          (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(S.punctures : Set X)ᶜ, X))
          (mapsTo_empty _ _) c =
        relativeCohomology.map ℤ ℤ 2 S.zeroPair (mapsTo_empty _ _) τ

end AlmostComplexPair

/-- The rational number `q` is the *square `c²`* of the class `c` of `H²(X; ℚ)` of the compact
oriented four-manifold `X`: the value on the fundamental class `[X, ∂X]` of the cup square of a
relative class whose image in `H²(X; ℚ)` is `c`.

See more: ozsvath-szabo-heegaard-floer-homologies p.21 ; standard ; kmos-monopoles-lens-space-surgeries p.8
Convention: a class without a relative lift has no square; the value does not depend on the lift. -/
def IsCupSquare (oX : Manifold.Orientation (𝓡∂ 4) X)
    (c : relativeCohomology ℚ X ℚ (∅ : Set X) 2) (q : ℚ) : Prop :=
  ∃ (z : singularChain X (2 + 2)) (φ : relativeCocycles ℚ X ℚ ((𝓡∂ 4).boundary X) 2),
    Manifold.IsFundamentalCycle oX z ∧
      relativeCohomology.map ℚ ℚ 2 (ContinuousMap.id X) (mapsTo_empty _ _)
        (Submodule.Quotient.mk φ) = c ∧
      q = Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℚ ℚ) 2 2 φ.1 φ.1) z

/-- The rational class `c'` is the image of the integral class `c`: some integral cocycle of
class `c`, read with values in the rational numbers, is a cocycle of class `c'`. -/
def IsRationalImage (c : relativeCohomology ℤ X ℤ (∅ : Set X) 2)
    (c' : relativeCohomology ℚ X ℚ (∅ : Set X) 2) : Prop :=
  ∃ (φ : relativeCocycles ℤ X ℤ (∅ : Set X) 2) (ψ : relativeCocycles ℚ X ℚ (∅ : Set X) 2),
    (∀ σ, ψ.1 σ = φ.1 σ) ∧ Submodule.Quotient.mk φ = c ∧ Submodule.Quotient.mk ψ = c'

/-- The rational number `q` is `c₁(s)²` for the `Spin^c` structure `s` of the compact oriented
four-manifold `X`: the square of the image in `H²(X; ℚ)` of the first Chern class of a pair of
class `s`.

See more: ozsvath-szabo-absolutely-graded-floer p.56 ; ozsvath-szabo-holomorphic-disks p.62
Convention: it exists when `c₁(s)` has a relative rational lift, as for boundary with rational homology of spheres. -/
def IsChernSquare (oX : Manifold.Orientation (𝓡∂ 4) X) (s : SpinCStructure oX) (q : ℚ) : Prop :=
  ∃ (S : AlmostComplexPair oX) (c : relativeCohomology ℤ X ℤ (∅ : Set X) 2)
    (c' : relativeCohomology ℚ X ℚ (∅ : Set X) 2),
    S.spinC = s ∧ S.IsChernClass c ∧ IsRationalImage c c' ∧ IsCupSquare oX c' q

/-- The compact oriented four-manifold `X` is *negative definite*: its intersection form, which
sends a class `a` of `H²(X, ∂X; ℚ)` to the square of the image of `a` in `H²(X; ℚ)`, is negative
on every `a ≠ 0`; in particular no class other than zero is in its radical.

See more: ozsvath-szabo-absolutely-graded-floer p.56 ; standard ; kmos-monopoles-lens-space-surgeries p.8
Convention: the form is read on `H²(X, ∂X; ℚ)`, which duality identifies with `H₂(X; ℚ)`; when the boundary consists of rational homology spheres it is the form on `H²(X; ℚ)` of the sources. A fundamental cycle is asked to exist, as it does on a compact oriented manifold. -/
def IsNegativeDefinite (oX : Manifold.Orientation (𝓡∂ 4) X) : Prop :=
  (∃ z : singularChain X (2 + 2), Manifold.IsFundamentalCycle oX z) ∧
    ∀ a : relativeCohomology ℚ X ℚ ((𝓡∂ 4).boundary X) 2, a ≠ 0 →
      ∀ q, IsCupSquare oX
        (relativeCohomology.map ℚ ℚ 2 (ContinuousMap.id X) (mapsTo_empty _ _) a) q → q < 0

end FloerAnalysis
