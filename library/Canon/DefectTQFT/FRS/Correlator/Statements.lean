/-
The correlators of the construction of Fuchs, Runkel and Schweigert are well defined.
-/
import Canon.DefectTQFT.FRS.Correlator
import Canon.TensorCat.FRS.SpecialFrobenius
import Canon.TensorCat.ModularTensorCategory

/-!
# Well-definedness of correlators

Every choice in the construction of the ribbon graph of a world sheet gives the same vector in the
state space of the double.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj

namespace DefectTQFT.FRS

/-- **The correlator of a world sheet is well defined.** Let `C` be a modular tensor category over
`ℂ`, with a square root `D` of its dimension, and `A` a special symmetric Frobenius algebra in it
with `m ∘ Δ = id` and `ε ∘ η = dim A`, which is then non-zero.  Then the Reshetikhin–Turaev
theory exists and, in it, every oriented world sheet `X` has a double, and in the space of every
double there is exactly one correlator: some connecting manifold of weight `0` carries a ribbon
graph of the construction, and all of them, whatever the cell decomposition, the orientations of
the edges, the rotations at the vertices and the drawing, have the same vector.

Catalogue: qt-thm-w-frs-tft-construction-of-full-cft-correlators-wel
Convention: every decomposition dual to a triangulation is allowed, two-valent vertices at the marked points, edges along germs; any objects `U`, `V`; any double; with the surface on the left in the sheet's orientation, the source's reversed, `M` is before an insertion: after it in the source's `or(∂X)`.
First proved or stated (we believe): Fuchs, Runkel, Schweigert (2001), Conformal correlation functions, Frobenius algebras and triangulations [construction proposed, triangulation independence argued]; Fuchs, Runkel, Schweigert (2002), TFT construction of RCFT correlators I: Partition functions [argued again, with the local choices]; Fjelstad, Fuchs, Runkel, Schweigert (2005), TFT construction of RCFT correlators V: Proof of modular invariance and factorisation [detailed proof with field insertions]. -/
theorem existsUnique_correlator {C : Type 1} [Category.{0} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C]
    [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsModularTensorCategory ℂ θ) {D : ℂ}
    (hD : D ^ 2 = TensorCat.premodularDim ℂ θ) {A : C} [FrobeniusObj A]
    (hA : TensorCat.IsSpecialSymmetricFrobenius ℂ θ A) (hmΔ : Δ[A] ≫ μ[A] = 𝟙 A)
    (hεη : η[A] ≫ ε[A] = TensorCat.ribbonDim θ A) :
    Nonempty (RTTheory ℂ θ D) ∧
      ∀ (Z : RTTheory ℂ θ D) (X : WorldSheet ℂ A),
        Nonempty (Double X) ∧ ∀ Xd : Double X, ∃! x, IsCorrelator Z Xd x :=
  sorry

end DefectTQFT.FRS
