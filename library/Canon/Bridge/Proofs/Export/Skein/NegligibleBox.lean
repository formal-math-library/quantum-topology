/-
Negligible Temperley–Lieb elements inserted in a box of a three-manifold.
-/
import Canon.Bridge.Proofs.Export.Skein.NegligibleMatchings
import Canon.Bridge.Proofs.Export.Skein.PlanarNegligible
import Canon.Bridge.Proofs.Export.Skein.ThreadingKilled
import Canon.Lemmas.Skein.Threading

/-!
# Negligible elements inserted in a box

A linear map that kills the threadings of `S_{r-1}` kills the combination of links that carry the
diagrams of a negligible element over coordinates of space.  For `r = 2` the loop value is zero
and every link which is not empty is killed, as the class of a link threads `S_1 = X`.

## Main results

* `Export.sum_smul_map_mk_eq_zero`
* `Export.map_mk_eq_zero_of_two`
-/

open Set Function Bundle Module CategoryTheory Polynomial
open scoped Manifold ContDiff
open TemperleyLiebB (TLCat TL Diagram)

noncomputable section

namespace Export

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M] (o : Manifold.Orientation I M)

/-- For `r = 2` the class of a link with a component is killed. -/
theorem map_mk_eq_zero_of_two {R : Type*} [CommRing R] (A : Rˣ) {V : Type*} [AddCommGroup V]
    [Module R V] (q : Skein.SkeinModule o R A →ₗ[R] V)
    (hq : ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M), Skein.IsBandFamily I b →
      ∀ (P : Fin n → R[X]) (i : Fin n), P i = Chebyshev.S R ((2 : ℕ) - 1 : ℤ) →
        q (Skein.threadFamily o A P b) = 0)
    {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : Skein.IsBandFamily I b) (i : Fin n)
    {L : Skein.FramedLink I M} (hL : (L : Set M) = Skein.bandSet b) :
    q (Skein.SkeinModule.mk o R A L) = 0 := by
  rw [← Skein.thread_X o A hb L hL]
  exact hq n b hb _ i (by norm_num)

variable [FiniteDimensional ℝ E] [SecondCountableTopology M] [I.Boundaryless]
  (hE : finrank ℝ E = 3) {K : Type u} [Field K] {A : Kˣ} {δ : K}

include hE

/-- **Negligible elements in a box.**  Framed links whose cores and widths agree off coordinates
of space and carry there, with `c D` circles, the diagrams `D`: a linear map that kills the
threadings of `S_{r-1}` kills their combination with the coefficients of a negligible element,
each divided by its loop values. -/
theorem sum_smul_map_mk_eq_zero (hδA : δ = -(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) (hδ : δ ≠ 0)
    {r : ℕ} (hr : 2 ≤ r) (hA : orderOf (A ^ 4) = r) (hrK : (r : K) ≠ 0)
    {V : Type*} [AddCommGroup V] [Module K V] (q : Skein.SkeinModule o K A →ₗ[K] V)
    (hq : ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M), Skein.IsBandFamily I b →
      ∀ (P : Fin n → K[X]) (i : Fin n), P i = Chebyshev.S K ((r : ℤ) - 1) →
        q (Skein.threadFamily o A P b) = 0)
    {N : ℕ} (z : TLCat.obj K δ N ⟶ TLCat.obj K δ N) (hz : TemperleyLiebB.IsNegligible K δ z)
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : Canon.Skein.IsPositiveEmbedding o.toOther φ)
    {x : Fin N → ℝ} (hx : ∀ i, |x i| < 1) (hm : StrictMono x) {L₀ : Canon.FramedLink I M}
    (h₀ : Canon.Skein.BoxAlgebra.IsPlanarOver φ L₀ (Canon.Skein.Encircling.rowLines x))
    {c : Diagram N N → ℕ} {L : Diagram N N → Canon.FramedLink I M}
    (hL : ∀ D, Canon.Skein.BoxAlgebra.CarriesMatching φ L₀ x (Diagram.toMatching D) (c D) (L D))
    {U : Diagram N N → Skein.FramedLink I M}
    (hU : ∀ D, Skein.OtherBridge.linkClass (L D) =
      Quotient.mk (Skein.FramedLink.isotopySetoid I M) (U D)) :
    ∑ D, ((TL.basis K δ N).repr z D * (δ ^ c D)⁻¹) • q (Skein.SkeinModule.mk o K A (U D)) = 0 := by
  let Φ := Skein.OtherBridge.skeinModuleEquiv o hE K A
  have h := PlanarNegligible.sum_smul_apply_mk_eq_zero hE hδA hδ hr hA hrK
    (q := q ∘ₗ Φ.toLinearMap) (fun G i Q hQ => map_threadEach_eq_zero o hE A q _ hq G i Q hQ)
    Finset.univ ((TL.basis K δ N).repr z) (fun D => Diagram.toMatching D)
    (isNegligible_toMatching z hz) hφ hx hm h₀ fun D _ => hL D
  refine Eq.trans (Finset.sum_congr rfl fun D _ => ?_) h
  exact congrArg (((TL.basis K δ N).repr z D * (δ ^ c D)⁻¹) • ·) (congrArg q
    (Skein.OtherBridge.skeinModuleEquiv_mk o hE K A (L D) (U D) (hU D)).symm)

end Export

end
