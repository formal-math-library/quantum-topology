/-
The box series of a closed string link from the values of its traces.
-/
import Canon.Aarhus.Proofs.Assembly.Closings
import Canon.Aarhus.Proofs.ReducedClosure
import Canon.Bridge.Proofs.WRT.PerturbativePSU.BoxSeries
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LinkColourValue

/-!
# The box series of a closed string link

The traces of `σ Ž` of a string link are a Gaussian series, so a braid closing to the same framed
link has a box series whose moments are the weight of the prenormalised integral, as soon as the
traces have the values of the coloured numbers.

## Main results

* `WRT.eval_rhoVector_vandermondeProd`
* `WRT.hasBoxSeries_of_closesTo`
-/

noncomputable section

open Finset Matrix Canon CartanDatum LusztigSpecialisation OhtsukiGauss Jacobi SlTrace
open scoped Manifold

namespace WRT

/-- The product of the differences at the Weyl vector is a natural number. -/
theorem eval_rhoVector_vandermondeProd (n : ℕ) :
    MvPolynomial.eval (rhoVector n) (vandermondeProd n ℂ) = (rhoProduct n : ℂ) := by
  rw [vandermondeProd, rhoProduct, map_prod, Nat.cast_prod]
  refine prod_congr rfl fun p hp => ?_
  simp only [orderedPairs, mem_filter, mem_univ, true_and] at hp
  rw [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_X, rhoVector, rhoVector,
    Nat.cast_sub (Fin.le_def.1 hp.le)]
  ring

variable {m k r : ℕ} [NeZero m]

/-- **The box series of a closed string link.** -/
theorem hasBoxSeries_of_closesTo {J : Type} [Fintype J] [DecidableEq J] (e : J ≃ Fin r)
    {T : TangleB r 0} {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) r}
    (hT : T.IsMorse) (hTL : T.ClosesTo L.toLink) {g : J → ℤ} (hg : ∀ j, g j ≠ 0)
    (hm : Aarhus.matrixOf L = Matrix.diagonal fun x => (g (e.symm x) : ℂ))
    (β : BraidGroup k) (f : Fin k → J) {N : ℕ}
    (b : Module.Basis (Fin N) ℂ (LieAlgebra.SpecialLinear.sl (Fin (m + 1)) ℂ))
    (hb : ∀ i j, slWeightSeries.form ℂ (m + 1) (b i) (b j) = if i = j then 1 else 0)
    (hW : ∀ w : Fin r → Fin m → ℕ, (∀ x, (fun i => (w x i : ℤ)) ∈
        LinearMap.range (typeA m).weightLattice.rootHom) →
      ∀ t : Colour r × Fin (m + 1 - 1) → ℂ,
        (∀ (x : Colour r) (i : Fin m), (∑ j, t (x, j) * MvPolynomial.cartanVector ℂ i.castSucc j) -
            ∑ j, t (x, j) * MvPolynomial.cartanVector ℂ i.succ j = (w x i.rev : ℂ) + 1) →
        ∃ (ζ s : (LaurentSeries ℂ)ˣ) (y : LaurentSeries ℂ),
          s ^ (typeA m).weightDenominator = ζ ∧
          (ζ : LaurentSeries ℂ) ^ 2 = HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.exp ℂ) ∧
          IsColouredInvariant (typeA m) ζ s (fun j => WeylModule (typeA m) ζ (w j)) β
            (e ∘ f) y ∧
          HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.map (MvPolynomial.eval t)
              (PowerSeries.mk fun d => MvPolynomial.weylDenominator ℂ (Colour r) (m + 1) *
                traceColours (fun a => (b a).1) (Colour r) (tensorPolynomial ℂ r
                  (isStructureTensor_slStructure b hb)
                  (GradedCompletion.component _ d
                    (Aarhus.symmetrizedIntegral T L.framing))))) =
            HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.C ((rhoProduct (m + 1) : ℂ) ^ r)) *
              ((∏ x, (typeA m).weylQuantumDimension ζ (w x)) * y)) :
    HasBoxSeries (m := m) β f g (boxUnit m)
      (slWeightSeries ℂ (m + 1) (Aarhus.preIntegral T L)) := by
  rw [Aarhus.preIntegral, hm]
  refine hasBoxSeries_of_traceValues e β f hg b hb
    (hm ▸ Aarhus.isGaussian_of_closesTo Aarhus.isReducedClosure_of_closesTo hT hTL)
    fun w hw t ht => ?_
  obtain ⟨ζ, s, y, hs, hζ, hy, hval⟩ := hW (fun x => w (e.symm x)) (fun x => hw _) t ht
  have hfin := (TypeA.isNormalisedSimple (m := m)).1.1
  obtain ⟨z, hz⟩ := exists_isColouredInvariant_weylModule (k := LaurentSeries ℂ) w hfin hs β f
    fun p => e.injective (hy.2.2.2.1 p)
  have hz' : ∀ v : J → Fin m → ℕ, v = w →
      IsColouredInvariant (typeA m) ζ s (fun j => WeylModule (typeA m) ζ (v j)) β f z := by
    rintro v rfl
    exact hz
  refine ⟨ζ, s, z, hs, hζ, hz, hval.trans ?_⟩
  rw [IsColouredInvariant.eq_of_rename (g := fun x => w (e.symm x)) hfin e
      (x := z) (hz' _ (funext fun j => congrArg w (e.symm_apply_apply j))) hy,
    Equiv.prod_comp e.symm fun j => (typeA m).weylQuantumDimension ζ (w j)]

end WRT

end
