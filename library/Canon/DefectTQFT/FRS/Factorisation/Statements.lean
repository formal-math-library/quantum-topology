import Canon.DefectTQFT.FRS.CutDoubles
import Canon.DefectTQFT.FRS.Relabelling
import Canon.DefectTQFT.FRS.TwoPoint
import Canon.TensorCat.FRS.SpecialFrobenius
import Canon.TensorCat.ModularTensorCategory
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-!
# Factorisation of the correlators

The correlator of a world sheet is a sum, over the types and a basis of the fields on the cut, of
the glued correlators of the world sheet cut along a circle or along an interval.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj TensorCat

namespace DefectTQFT.FRS

/-- **Bulk and boundary factorisation of correlators.** Let `C` be a modular tensor category over
`ℂ`, with a square root `D` of its dimension, and `A` a special symmetric Frobenius algebra in it
with `m ∘ Δ = id` and `ε ∘ η = dim A`.  Then the Reshetikhin–Turaev theory exists and, for any
representatives `U_i` of the simple classes with `e : U_i ≅ (U_ī)ᘁ`, just one of them is isomorphic
to the unit, and in the theory:

* the state spaces are finite-dimensional;
* every world sheet has a double, and in each double the correlators of the sheets with other
  fields at the same insertions are exactly the values of one multilinear map;
* the two-point functions on sphere and disc are perfect pairings of `B_ij` with `B_īj̄` and of
  `B^MN_k` with `B^NM_k̄`, which are thus finite-dimensional; here `B_ij` is the space of
  bimodule morphisms `U_i ⊗⁺ A ⊗⁻ U_j ⟶ A`, with crossings `c_{U,A}⁻¹` and `c_{A,V}⁻¹`;
* for a circle in a world sheet `X` and a double of `X` there are bilinear maps `G i j`: the value
  at `(φ, φ')` is, for every choice of a sheet cut along the circle with these fields on the caps,
  a double, the gluing cobordism and the correlator, the glued correlator, and such choices exist;
  for bases `b`, `b'` dual for the two-point function
  `C(X) = ∑_ij dim U_i dim U_j ∑_α G i j (b_α, b'_α)`;
* the same for an interval between two points of the boundary on segments labelled `M` and `N`,
  with `C(X) = ∑_k dim U_k ∑_α G k (b_α, b'_α)`.

Catalogue: qt-thm-w-bulk-and-boundary-factorisation-of-frs-correlato
Convention: circles and intervals have smooth collars; `∑ b_α ⊗ b'_α`, `b_α` on the upper cap, is inserted through the bilinear `G`; all 2-orientations are opposite to the source's; the standard vectors have coupon `e`, the handles its inverse over the dimension, the source's normalisation for arbitrary `λ`.
First proved or stated (we believe): Fjelstad, Fuchs, Runkel, Schweigert (2005), TFT construction of RCFT correlators V: Proof of modular invariance and factorisation. -/
theorem factorisation_correlator {C : Type 1} [Category.{0} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C]
    [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsModularTensorCategory ℂ θ) {D : ℂ}
    (hD : D ^ 2 = premodularDim ℂ θ) {A : C} [FrobeniusObj A]
    (hA : IsSpecialSymmetricFrobenius ℂ θ A) (hmΔ : Δ[A] ≫ μ[A] = 𝟙 A)
    (hεη : η[A] ≫ ε[A] = ribbonDim θ A) :
    Nonempty (RTTheory ℂ θ D) ∧
    ∀ (I : Type) [Fintype I] (U : I → C) (bar : I → I) (e : ∀ i, U i ≅ (U (bar i))ᘁ),
    (∀ i, Simple (U i)) → (∀ S : C, Simple S → ∃! i, Nonempty (S ≅ U i)) →
    (∃! o, Nonempty (𝟙_ C ≅ U o)) ∧ ∀ Z : RTTheory ℂ θ D,
    (∀ S, FiniteDimensional ℂ (Z.obj S)) ∧
    (∀ X : WorldSheet ℂ A, Nonempty (Double X) ∧ ∀ Xd : Double X,
      ∃ L : MultilinearMap ℂ (fun c => bulkFields ℂ A (X.bulkLeft c) (X.bulkRight c))
          (MultilinearMap ℂ
            (fun c => boundaryFields ℂ (X.bdrySource c) (X.bdryTarget c) (X.bdryColour c))
            (Z.obj Xd.surface)),
        ∀ F F' x, IsCorrelator Z (Xd.withFields F F') x ↔ L F F' = x) ∧
    -- bulk
    (∃ P : ∀ i j, bulkFields ℂ A (U i) (U j) →ₗ[ℂ]
          bulkFields ℂ A (U (bar i)) (U (bar j)) →ₗ[ℂ] ℂ,
      (∀ i j, IsBulkPairing Z (e i) (e j) (P i j) ∧ (P i j).IsPerfPair) ∧
      ∀ (X : WorldSheet ℂ A) f r, IsCircleCollar X f r → ∀ Xd : Double X,
      ∃ G : ∀ i j, bulkFields ℂ A (U i) (U j) →ₗ[ℂ]
          bulkFields ℂ A (U (bar i)) (U (bar j)) →ₗ[ℂ] Z.obj Xd.surface,
        (∀ i j φ φ' w, w = G i j φ φ' ↔
          ∃ (Y : CircleCut X f r (U i) (U j) (U (bar i)) (U (bar j)) φ φ')
            (Yd : Double Y.sheet) (Pc : CapPairs Yd.surface) (glue : _)
            (N : DGGPR.DecoratedCobordism Yd.surface Xd.surface) (y : Z.obj Yd.surface),
            Y.IsHandleData θ (e i) (e j) Xd Yd Pc glue ∧ IsGluingCobordism Pc glue N ∧
              IsCorrelator Z Yd y ∧ Z.map N y = w) ∧
        ∀ (n : I → I → ℕ) (b : ∀ i j, Module.Basis (Fin (n i j)) ℂ (bulkFields ℂ A (U i) (U j)))
          (b' : ∀ i j, Module.Basis (Fin (n i j)) ℂ (bulkFields ℂ A (U (bar i)) (U (bar j)))),
          (∀ i j α β, P i j (b i j α) (b' i j β) = (Pi.single α 1 : _ → ℂ) β) →
          IsCorrelator Z Xd (∑ i, ∑ j,
            (ribbonScalarDim ℂ θ (U i) * ribbonScalarDim ℂ θ (U j)) •
              ∑ α, G i j (b i j α) (b' i j α))) ∧
    ∀ M N : Mod C A, ∃ P : ∀ k, boundaryFields ℂ M N (U k) →ₗ[ℂ]
          boundaryFields ℂ N M (U (bar k)) →ₗ[ℂ] ℂ,
      (∀ k, IsBoundaryPairing Z (e k) (P k) ∧ (P k).IsPerfPair) ∧
      ∀ (X : WorldSheet ℂ A) f r, IsIntervalCollar X f r M N → ∀ Xd : Double X,
      ∃ G : ∀ k, boundaryFields ℂ M N (U k) →ₗ[ℂ]
          boundaryFields ℂ N M (U (bar k)) →ₗ[ℂ] Z.obj Xd.surface,
        (∀ k ψ ψ' w, w = G k ψ ψ' ↔
          ∃ (Y : IntervalCut X f r M N (U k) (U (bar k)) ψ ψ')
            (Yd : Double Y.sheet) (Pc : CapPairs Yd.surface) (glue : _)
            (W : DGGPR.DecoratedCobordism Yd.surface Xd.surface) (y : Z.obj Yd.surface),
            Y.IsHandleData θ (e k) Xd Yd Pc glue ∧ IsGluingCobordism Pc glue W ∧
              IsCorrelator Z Yd y ∧ Z.map W y = w) ∧
        ∀ (n : I → ℕ) (b : ∀ k, Module.Basis (Fin (n k)) ℂ (boundaryFields ℂ M N (U k)))
          (b' : ∀ k, Module.Basis (Fin (n k)) ℂ (boundaryFields ℂ N M (U (bar k)))),
          (∀ k α β, P k (b k α) (b' k β) = (Pi.single α 1 : _ → ℂ) β) →
          IsCorrelator Z Xd
            (∑ k, ribbonScalarDim ℂ θ (U k) • ∑ α, G k (b k α) (b' k α)) :=
  sorry

end DefectTQFT.FRS
