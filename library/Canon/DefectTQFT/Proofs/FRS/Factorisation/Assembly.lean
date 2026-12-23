/-
Factorisation of the correlators from its pieces.
-/
import Canon.DefectTQFT.FRS.TwoPoint
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleGluing
import Canon.DefectTQFT.Proofs.FRS.Factorisation.IntervalGluing
import Canon.DefectTQFT.Proofs.RT.Finite
import Canon.Lemmas.FurtherNotions.Proofs.FRSGluing.GluedValue
import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-!
# Assembly of the factorisation

The factorisation follows from well-definedness of the correlators, perfect two-point
pairings and the two gluing identities: the gluing maps and the multilinear correlator follow from
these.  The gluing identities are about folded cylinders, whose glued values are those of the double
that is cut twice.

## Main results

* `DefectTQFT.FRS.factorisation_of_pieces`: the clauses for one theory.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj DGGPR
open FurtherNotions.SurfaceGluing
open scoped Manifold ContDiff

noncomputable section

universe v

namespace DefectTQFT.FRS

variable {k : Type v} [Field k] {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} {A : C} [FrobeniusObj A]

/-- **The clauses of factorisation for one theory**, from its pieces. -/
theorem factorisation_of_pieces [IsAlgClosed k] (hθ : TensorCat.IsModular k θ)
    (hd : d ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ d)
    (hW : ∀ W : WorldSheet k A, Nonempty (Double W) ∧ ∀ Wd : Double W, ∃! x, IsCorrelator Z Wd x)
    {I : Type} [Fintype I] (U : I → C) (bar : I → I) (e : ∀ i, U i ≅ (U (bar i))ᘁ)
    (hbulk : ∀ i j, ∃ P : bulkFields k A (U i) (U j) →ₗ[k]
        bulkFields k A (U (bar i)) (U (bar j)) →ₗ[k] k,
      IsBulkPairing Z (e i) (e j) P ∧ P.IsPerfPair)
    (hbdry : ∀ (M N : Mod C A) i, ∃ P : boundaryFields k M N (U i) →ₗ[k]
        boundaryFields k N M (U (bar i)) →ₗ[k] k,
      IsBoundaryPairing Z (e i) P ∧ P.IsPerfPair)
    (hcircle : ∀ (X : WorldSheet k A) f r, IsCircleCollar X f r → ∀ (Xd : Double X)
      (P : ∀ i j, bulkFields k A (U i) (U j) →ₗ[k]
        bulkFields k A (U (bar i)) (U (bar j)) →ₗ[k] k),
      (∀ i j, IsBulkPairing Z (e i) (e j) (P i j)) →
      ∀ (G : ∀ i j, bulkFields k A (U i) (U j) →ₗ[k]
        bulkFields k A (U (bar i)) (U (bar j)) →ₗ[k] Z.obj Xd.surface),
      (∀ i j φ φ' w, w = G i j φ φ' ↔ IsCircleValue Z Xd f r (e i) (e j) φ φ' w) →
      ∀ (n : I → I → ℕ) (b : ∀ i j, Module.Basis (Fin (n i j)) k (bulkFields k A (U i) (U j)))
        (b' : ∀ i j, Module.Basis (Fin (n i j)) k (bulkFields k A (U (bar i)) (U (bar j)))),
        (∀ i j α β, P i j (b i j α) (b' i j β) = (Pi.single α 1 : _ → k) β) →
        IsCorrelator Z Xd (∑ i, ∑ j,
          (TensorCat.ribbonScalarDim k θ (U i) * TensorCat.ribbonScalarDim k θ (U j)) •
            ∑ α, G i j (b i j α) (b' i j α)))
    (hinterval : ∀ (X : WorldSheet k A) f r (M N : Mod C A), IsIntervalCollar X f r M N →
      ∀ (Xd : Double X) (P : ∀ i, boundaryFields k M N (U i) →ₗ[k]
        boundaryFields k N M (U (bar i)) →ₗ[k] k),
      (∀ i, IsBoundaryPairing Z (e i) (P i)) →
      ∀ (G : ∀ i, boundaryFields k M N (U i) →ₗ[k]
        boundaryFields k N M (U (bar i)) →ₗ[k] Z.obj Xd.surface),
      (∀ i ψ ψ' w, w = G i ψ ψ' ↔ IsIntervalValue Z Xd f r (e i) ψ ψ' w) →
      ∀ (n : I → ℕ) (b : ∀ i, Module.Basis (Fin (n i)) k (boundaryFields k M N (U i)))
        (b' : ∀ i, Module.Basis (Fin (n i)) k (boundaryFields k N M (U (bar i)))),
        (∀ i α β, P i (b i α) (b' i β) = (Pi.single α 1 : _ → k) β) →
        IsCorrelator Z Xd (∑ i, TensorCat.ribbonScalarDim k θ (U i) • ∑ α, G i (b i α) (b' i α))) :
    (∀ S, FiniteDimensional k (Z.obj S)) ∧
    (∀ X : WorldSheet k A, Nonempty (Double X) ∧ ∀ Xd : Double X,
      ∃ L : MultilinearMap k (fun c => bulkFields k A (X.bulkLeft c) (X.bulkRight c))
          (MultilinearMap k
            (fun c => boundaryFields k (X.bdrySource c) (X.bdryTarget c) (X.bdryColour c))
            (Z.obj Xd.surface)),
        ∀ F F' x, IsCorrelator Z (Xd.withFields F F') x ↔ L F F' = x) ∧
    (∃ P : ∀ i j, bulkFields k A (U i) (U j) →ₗ[k]
          bulkFields k A (U (bar i)) (U (bar j)) →ₗ[k] k,
      (∀ i j, IsBulkPairing Z (e i) (e j) (P i j) ∧ (P i j).IsPerfPair) ∧
      ∀ (X : WorldSheet k A) f r, IsCircleCollar X f r → ∀ Xd : Double X,
      ∃ G : ∀ i j, bulkFields k A (U i) (U j) →ₗ[k]
          bulkFields k A (U (bar i)) (U (bar j)) →ₗ[k] Z.obj Xd.surface,
        (∀ i j φ φ' w, w = G i j φ φ' ↔ IsCutCircleValue Z Xd f r (e i) (e j) φ φ' w) ∧
        ∀ (n : I → I → ℕ) (b : ∀ i j, Module.Basis (Fin (n i j)) k (bulkFields k A (U i) (U j)))
          (b' : ∀ i j, Module.Basis (Fin (n i j)) k (bulkFields k A (U (bar i)) (U (bar j)))),
          (∀ i j α β, P i j (b i j α) (b' i j β) = (Pi.single α 1 : _ → k) β) →
          IsCorrelator Z Xd (∑ i, ∑ j,
            (TensorCat.ribbonScalarDim k θ (U i) * TensorCat.ribbonScalarDim k θ (U j)) •
              ∑ α, G i j (b i j α) (b' i j α))) ∧
    ∀ M N : Mod C A, ∃ P : ∀ i, boundaryFields k M N (U i) →ₗ[k]
          boundaryFields k N M (U (bar i)) →ₗ[k] k,
      (∀ i, IsBoundaryPairing Z (e i) (P i) ∧ (P i).IsPerfPair) ∧
      ∀ (X : WorldSheet k A) f r, IsIntervalCollar X f r M N → ∀ Xd : Double X,
      ∃ G : ∀ i, boundaryFields k M N (U i) →ₗ[k]
          boundaryFields k N M (U (bar i)) →ₗ[k] Z.obj Xd.surface,
        (∀ i ψ ψ' w, w = G i ψ ψ' ↔ IsCutIntervalValue Z Xd f r (e i) ψ ψ' w) ∧
        ∀ (n : I → ℕ) (b : ∀ i, Module.Basis (Fin (n i)) k (boundaryFields k M N (U i)))
          (b' : ∀ i, Module.Basis (Fin (n i)) k (boundaryFields k N M (U (bar i)))),
          (∀ i α β, P i (b i α) (b' i β) = (Pi.single α 1 : _ → k) β) →
          IsCorrelator Z Xd
            (∑ i, TensorCat.ribbonScalarDim k θ (U i) • ∑ α, G i (b i α) (b' i α)) := by
  refine ⟨RT.finite_obj hθ hd Z, fun X => ⟨(hW X).1, fun Xd =>
    exists_correlatorMap Z Xd fun F F' => (hW _).2 _⟩, ?_, fun M N => ?_⟩
  · choose P hP hperf using hbulk
    refine ⟨P, fun i j => ⟨hP i j, hperf i j⟩, fun X f r hf Xd => ?_⟩
    choose G hG using fun i j => exists_circleGluing Z hW hf Xd (e i) (e j)
    exact ⟨G, fun i j φ φ' w => (hG i j φ φ' w).trans (isCircleValue_iff Z hθ hd),
      hcircle X f r hf Xd P hP G hG⟩
  · choose P hP hperf using hbdry M N
    refine ⟨P, fun i => ⟨hP i, hperf i⟩, fun X f r hf Xd => ?_⟩
    choose G hG using fun i => exists_intervalGluing Z hW hf Xd (e i)
    exact ⟨G, fun i ψ ψ' w => (hG i ψ ψ' w).trans (isIntervalValue_iff Z hθ hd),
      hinterval X f r M N hf Xd P hP G hG⟩

end DefectTQFT.FRS

end
