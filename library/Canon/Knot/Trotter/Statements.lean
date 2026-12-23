/-
S-equivalence of the Seifert matrices of a knot, and Trotter's theorem: statements.
-/
import Canon.Knot.SphereSeifertMatrix
import Canon.LinearAlgebra.Matrix.SEquivalence
import Canon.LinearAlgebra.Matrix.SeifertForm

/-!
# Seifert matrices, S-equivalence and the Blanchfield form

The Seifert matrices of one knot are all S-equivalent, and two integer matrices `V` with
`det (V - Vᵀ) = ±1` are S-equivalent exactly when their Blanchfield forms are isometric.
-/

open scoped Manifold
open LaurentPolynomial Metric

namespace Knot

/-- **The S-equivalence class of a Seifert matrix is an invariant of the knot.**  If the
oriented knots `K` and `K'` of the oriented 3-sphere are isotopic as oriented knots, then every
Seifert matrix of `K` is S-equivalent to every Seifert matrix of `K'`.  With `K' = K`: any two
Seifert matrices of a knot, from any Seifert surfaces and any bases, are S-equivalent.

Catalogue: qt-thm-w-seifert-matrices-of-a-knot-are-s-equivalent
Convention: knots are smooth parametrized knots of the unit sphere of `ℝ⁴`, oriented by the parameter, standing for all tame knot types; `IsotopicB` is isotopy through them, the same as orientation-preserving ambient isotopy respecting orientations; Seifert matrices by `IsSphereSeifertMatrix`, `lk (aᵢ, aⱼ⁺)`.
First proved or stated (we believe): Murasugi (1965), On a certain numerical invariant of link types [first proof, matrices from diagrams]; Levine (1970), An algebraic classification of some knots of codimension two [arbitrary Seifert surfaces]; Trotter (1962), Homology of group systems with applications to knot theory [notion of S-equivalence]. -/
theorem sEquivalent_of_isSphereSeifertMatrix
    (K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (h : K.IsotopicB K')
    {n m : ℕ} (V : Matrix (Fin n) (Fin n) ℤ) (W : Matrix (Fin m) (Fin m) ℤ)
    (hV : IsSphereSeifertMatrix K V) (hW : IsSphereSeifertMatrix K' W) : V.IsSEquivalent W :=
  sorry

end Knot

namespace Matrix

/-- **Trotter's theorem: isometry of Blanchfield forms is S-equivalence.**  Let `V` and `W` be
square integer matrices, of sizes `n` and `m` that may differ, with `det (V - Vᵀ) = ±1` and
`det (W - Wᵀ) = ±1`, and put `Λ = ℤ[T;T⁻¹]`.  Then `n` is even, `V - T Vᵀ` is invertible over
`ℚ(T)`, and the class of `(1 - T) xᵀ (V - T Vᵀ)⁻¹ ȳ` in `ℚ(T) / Λ` only depends on the classes
of `x` and `y` in `Λⁿ / (T V - Vᵀ) Λⁿ`; and `V` and `W` are S-equivalent if and only if the forms
so defined are isometric.

Catalogue: qt-thm-w-trotter-s-theorem-blanchfield-isometry-detects-s
Convention: `Matrix.blanchfieldValue` has the factor `T - 1` of Borodzik–Zarzycki, so the form with factor `1 - T` is its negative; an isomorphism is an isometry for the one exactly when it is one for the other.
First proved or stated (we believe): Trotter (1973), On S-equivalence of Seifert matrices [algebraic proof]; Kearton (1973), Classification of simple knots by Blanchfield duality [announcement, independent geometric proof]; Kearton (1975), Blanchfield duality and simple knots [Thm 8.1, using Levine (1970)]. -/
theorem sEquivalent_iff_blanchfieldIsometric
    {n m : ℕ} (V : Matrix (Fin n) (Fin n) ℤ) (W : Matrix (Fin m) (Fin m) ℤ)
    (hV : IsUnit (V - V.transpose).det) (hW : IsUnit (W - W.transpose).det) :
    Even n ∧
      IsUnit ((V.map C - (T 1 : ℤ[T;T⁻¹]) • V.transpose.map C).map
        (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]))).det ∧
      (∀ x x' y y' : Fin n → ℤ[T;T⁻¹],
        (Submodule.Quotient.mk x : V.seifertModule) = Submodule.Quotient.mk x' →
        (Submodule.Quotient.mk y : V.seifertModule) = Submodule.Quotient.mk y' →
          -V.blanchfieldValue x y = -V.blanchfieldValue x' y') ∧
      (V.IsSEquivalent W ↔ V.BlanchfieldIsometric W) :=
  sorry

end Matrix
