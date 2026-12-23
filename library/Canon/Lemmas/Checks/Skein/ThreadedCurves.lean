/-
Threading the components of a primitive diagram gives the product of Chebyshev polynomials.
-/
import Canon.Lemmas.Skein.ThreadedDiagram
import Canon.Lemmas.Skein.ThreadSum
import Canon.Lemmas.Skein.VerticalPower

/-!
# The skein of a threaded primitive diagram as a threaded framed link

Abdiel and Frohman thread the components `S i` of a primitive diagram with the Chebyshev
polynomials `T_(k i)` and state that the result is the product of the elements `T_(k i) (S i)` of
the skein algebra.  Threading is an operation on framed links: each monomial `X ^ j` stands for
`j` parallel copies of a component, and the combinations at the components are multiplied out.
This file proves the formula from that operation, `Skein.threadFamily`, for the vertical bands
over the curves of a diagram.

## Main statements

* `ChecksThreadedCurves.mk_cable_eq_prod`: parallel copies of the curves of a diagram are the
  product of the powers of their classes.
* `ChecksThreadedCurves.threadFamily_eq_skein`: threading the diagram with the Chebyshev polynomials
  of its integers gives `Skein.ThreadedDiagram.skein`.
-/

open scoped Manifold ContDiff
open Set Skein Skein.ThreadedDiagram

namespace ChecksThreadedCurves

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F]
  [IsManifold (𝓡∂ 2) ∞ F] (o : Manifold.Orientation (𝓡∂ 2) F) (R : Type*) [CommRing R] (A : Rˣ)

/-- The link made of `k i` parallel copies of the `i`-th curve of a primitive diagram, pushed off
along the vertical framing, has as its class in the skein algebra the product of the `k i`-th
powers of the classes of the curves. -/
theorem mk_cable_eq_prod (w : ThreadedDiagram F) (k : Fin w.n → ℕ) :
    SkeinModule.mk (thickenedOrientation o) R A (cable ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (fun i => verticalBand (unitCurve w.curves i) (fun _ => 0) 1) k) =
      (List.ofFn fun i => curveClass o R A (range (w.curves i)) ^ k i).prod := by
  choose K hK using exists_framedLink_range w
  have hb : IsBandFamily ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      fun i => verticalBand (unitCurve w.curves i) (fun _ => (0 : ℝ)) 1 :=
    isBandFamily_verticalBand_const (m := fun _ => 0) (r := fun _ => 1) (fun _ => one_pos)
      (contMDiff_unitCurve w.curves) (periodic_unitCurve w.curves)
      (mfderiv_unitCurve_ne_zero w.curves) (fun i t t' h => (unitCurve_eq_imp w.curves h).2)
      (fun i j hij ⟨t, t', h⟩ => absurd (unitCurve_eq_imp w.curves h).1 hij)
      (fun i t => w.isInteriorPoint i _)
  simp only [fun i => curveClass_eq_mk_of_coe_eq o R A (hK i)]
  refine mk_iUnion_prod_iUnion_Icc_eq_prod o R A (contMDiff_unitCurve w.curves)
    (periodic_unitCurve w.curves) (mfderiv_unitCurve_ne_zero w.curves)
    (fun i j t t' h => unitCurve_eq_imp w.curves h) (fun i t => w.isInteriorPoint i _)
    (a₀ := fun _ => -1) (b₀ := fun _ => 1) (fun _ => by norm_num)
    (fun i => by rw [hK i, range_unitCurve]) k
    (fun i j => -1 + 4 * (j : ℝ) / (2 * (k i : ℝ) - 1))
    (fun i j => -1 + (4 * (j : ℝ) + 2) / (2 * (k i : ℝ) - 1))
    (fun i j hj => strip_lower_lt_upper (Nat.zero_lt_of_lt hj) j)
    (fun i j' hj' j hj => strip_upper_lt_lower (Nat.zero_lt_of_lt hj') hj) _ ?_
  rw [coe_cable hb]
  ext ⟨x, y⟩
  simp only [mem_ofPred_eq, verticalBand_apply, zero_add, one_mul, Prod.mk.injEq, mem_iUnion,
    mem_prod, mem_range, mem_parallelStrip_iff_Icc, Finset.mem_range, exists_prop]
  exact ⟨fun ⟨i, s, t, ⟨j, hj, ht⟩, hs, hy⟩ => ⟨i, ⟨s, hs⟩, j, hj, hy ▸ ht⟩,
    fun ⟨i, ⟨s, hs⟩, j, hj, ht⟩ => ⟨i, s, y, ⟨j, hj, ht⟩, hs, rfl⟩⟩

/-- Threading the components of a primitive diagram with the Chebyshev polynomials `T_(k i)`, in the
sense of framed links, gives the product of the elements `T_(k i) (S i)`. -/
theorem threadFamily_eq_skein (w : ThreadedDiagram F) :
    threadFamily (thickenedOrientation o) A
        (fun i => Polynomial.Chebyshev.C R (w.colour i))
        (fun i => verticalBand (unitCurve w.curves i) (fun _ => 0) 1) = w.skein o R A := by
  have h : threadFamily (thickenedOrientation o) A
      (fun i => Polynomial.Chebyshev.C R (w.colour i))
      (fun i => verticalBand (unitCurve w.curves i) (fun _ => 0) 1) =
    threadSum (fun i => Polynomial.Chebyshev.C R (w.colour i)) fun k =>
      SkeinModule.mk (thickenedOrientation o) R A (cable ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (fun i => verticalBand (unitCurve w.curves i) (fun _ => 0) 1) k) := rfl
  rw [h]
  simp only [mk_cable_eq_prod]
  exact threadSum_ofFn_prod_pow _ _

end ChecksThreadedCurves
