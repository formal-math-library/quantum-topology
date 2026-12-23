/-
Series depending on fields on a part of the boundary through integrals of regular factors.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.GraphKernels
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeamPairing.Linear

/-!
# Expansions of series in boundary fields

A series depending on fields on a part of the boundary may have an expansion in integrals of regular
factors at a given order in the vertices.  Such series are closed under finite combinations with
Laurent polynomials in `ħ` as coefficients and under signs of the degrees of the fields.

## Main definitions

* `FieldTheoryResults.BVBFV.HasSeriesExpansion`: a series has an expansion at one order.

## Main results

* `FieldTheoryResults.BVBFV.HasSeriesExpansion.list_sum`, `FieldTheoryResults.BVBFV.HasSeriesExpansion.C_mul`,
  `FieldTheoryResults.BVBFV.HasSeriesExpansion.koszulSign_mul`
* `FieldTheoryResults.BVBFV.hasSeriesExpansion_feynmanState`: sums over graphs have expansions.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV QuantisationTheory.BVBFV

variable {n k : ℕ} {P : PolarisedManifold n}

/-- The coefficients of order `K` in the vertices of a series depending on fields on `A` have an
expansion with `m` more points. -/
def HasSeriesExpansion (G : GaugeData n P.M P.N) (inA : Bool) (A : Set P.N) (K m : ℕ)
    (v : (u : Fin k → ℕ) → (∀ r, formsOn P A (u r)) → StateRing) : Prop :=
  HasSeamExpansionWith P G inA A K m fun u β e => (PowerSeries.coeff K (v u β)).coeff e

variable {G : GaugeData n P.M P.N} {inA : Bool} {A : Set P.N} {K m : ℕ}
  {v v' : (u : Fin k → ℕ) → (∀ r, formsOn P A (u r)) → StateRing}

/-- Only the coefficients of order `K` matter. -/
theorem HasSeriesExpansion.congr (h : HasSeriesExpansion G inA A K m v)
    (h' : ∀ u β, PowerSeries.coeff K (v' u β) = PowerSeries.coeff K (v u β)) :
    HasSeriesExpansion G inA A K m v' :=
  HasSeamExpansionWith.mul_degree h (fun _ => 1) fun u _ β e => by rw [one_mul, h']

/-- Multiples by Laurent polynomials in `ħ`. -/
theorem HasSeriesExpansion.C_mul (h : HasSeriesExpansion G inA A K m v)
    (x : LaurentPolynomial ℂ) :
    HasSeriesExpansion G inA A K m fun u β => PowerSeries.C x * v u β :=
  HasSeamExpansionWith.sum (τ := x.coeff.support) (fun _ => h) (fun s => x.coeff s) (fun s => s)
    fun u _ β e => (coeff_coeff_C_mul x _ K e).trans
      (Finset.sum_coe_sort x.coeff.support fun s =>
        x.coeff s * (PowerSeries.coeff K (v u β)).coeff (e - s)).symm

/-- Finite sums. -/
theorem HasSeriesExpansion.list_sum {τ : Type*} {L : List τ}
    {w : τ → (u : Fin k → ℕ) → (∀ r, formsOn P A (u r)) → StateRing}
    (h : ∀ t ∈ L, HasSeriesExpansion G inA A K m (w t)) :
    HasSeriesExpansion G inA A K m fun u β => (L.map fun t => w t u β).sum :=
  HasSeamExpansionWith.sum (τ := Fin L.length) (fun t => h _ (List.get_mem L t)) 1 0
    fun u _ β e => by
      show (PowerSeries.coeff K (L.map fun t => w t u β).sum).coeff e = _
      rw [← Fin.sum_univ_fun_getElem, map_sum, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
      simp

/-- Signs of the degrees of the fields. -/
theorem HasSeriesExpansion.koszulSign_mul (h : HasSeriesExpansion G inA A K m v) (a : ℤ)
    (d : ℕ → ℤ) :
    HasSeriesExpansion G inA A K m fun u β => koszulSign StateRing a (d (∑ r, u r)) * v u β :=
  HasSeamExpansionWith.mul_degree h (fun s => (((a * d s).negOnePow : ℤˣ) : ℤ)) fun u _ β e => by
    rw [coeff_koszulSign_mul, coeff_hbarMonomial_zero_mul]

/-- **Sums over graphs have expansions**, with one more point for every other field. -/
theorem hasSeriesExpansion_feynmanState {ι : Type} (V : Interaction n P.M ι) (W : ResidualSpace P)
    (hA : A ⊆ bif inA then P.aPart else P.aPartᶜ) (i : Fin k → ι)
    {a : List (W.gaugeData.variables ι).Point} (hm : a.countP isFieldVariable = m) :
    HasSeriesExpansion W.gaugeData inA A K m fun _ β =>
      feynmanState V W.gaugeData P.orientation P.boundaryOrientation
        (List.ofFn (fun r => letterVariable W hA (i r) (β r)) ++ a) := by
  have h := hasSeamExpansionWith_markedSum (K := K) (V := V) W hA i [] a
  rwa [markedSum_nil_eq_feynmanState, List.nil_append, hm] at h

end FieldTheoryResults.BVBFV
