/-
Negligible endomorphisms above insertions in a box with no bottom points.
-/
import Canon.Export.Skein.BoxInsertion
import Canon.Bridge.Proofs.Export.Skein.BoxInsertionPlanar
import Canon.Bridge.Proofs.Export.Skein.NegligibleBelowRow

/-!
# Negligible endomorphisms above insertions in a box

The diagrams out of no points inserted in a box below one row of points: the combination by a
morphism followed by a negligible endomorphism of the row is killed by every linear map that
kills the threadings of `S_{r-1}`.

## Main results

* `Export.linearCombination_boxInsertion_eq_zero`
-/

open Set Function Module CategoryTheory Polynomial
open scoped Manifold ContDiff
open TemperleyLiebB (TLCat TL Diagram)
open Canon.Skein.BoxAlgebra

noncomputable section

namespace Export

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {K : Type u} [Field K] {A : Kˣ} {δ : K}
  {V : Type*} [AddCommGroup V] [Module K V]

/-- **Negligible endomorphisms above an insertion.**  Diagrams out of no points inserted below a
row in a box and completed by one tangle outside: a linear map that kills the threadings of
`S_{r-1}` kills the combination by a morphism followed by a negligible endomorphism. -/
theorem linearCombination_boxInsertion_eq_zero (hE : finrank ℝ E = 3)
    (hδA : δ = -(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) (hδ : δ ≠ 0)
    {r : ℕ} (hr : 2 ≤ r) (hA : orderOf (A ^ 4) = r) (hrK : (r : K) ≠ 0)
    (q : Skein.SkeinModule o K A →ₗ[K] V)
    (hq : ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M), Skein.IsBandFamily I b →
      ∀ (P : Fin n → K[X]) (i : Fin n), P i = Chebyshev.S K ((r : ℤ) - 1) →
        q (Skein.threadFamily o A P b) = 0)
    {N : ℕ} (x : TLCat.obj K δ 0 ⟶ TLCat.obj K δ N) {z : TLCat.obj K δ N ⟶ TLCat.obj K δ N}
    (hz : TemperleyLiebB.IsNegligible K δ z) {φ : EuclideanSpace ℝ (Fin 3) → M} {p : Fin N → ℝ}
    {L : Diagram 0 N → Skein.FramedLink I M} (hL : IsBoxInsertion o φ Fin.elim0 p L) :
    Finsupp.linearCombination K (fun D => q (Skein.SkeinModule.mk o K A (L D)))
      (show Diagram 0 N →₀ K from x ≫ z) = 0 := by
  rcases isEmpty_or_nonempty (Diagram 0 N) with h | h
  · rw [Subsingleton.elim (show Diagram 0 N →₀ K from x ≫ z) 0, map_zero]
  obtain ⟨k, b, hb, hout⟩ := hL.exists_bands
  choose hbp hflat T hT hcore using hb
  obtain ⟨ψ, L', S, hψ, hagree, hS⟩ := exists_planar_links_of_box hE hL.contMDiff hL.preserves
    hL.injective hL.abs_bottom_lt hL.abs_top_lt (fun D => (hbp D).1) hflat hT hcore
    fun D D' => ⟨(hout D D').1, by rw [← (hbp D).2, ← (hbp D').2]; exact (hout D D').2⟩
  choose hS hS1 hplan hclass using hS
  let Φ := Skein.OtherBridge.skeinModuleEquiv o hE K A
  have h0 := linearCombination_below_row_eq_zero (q ∘ₗ Φ.toLinearMap) hE hδA hδ hr hA hrK
    (fun G i Q hQ => map_threadEach_eq_zero o hE A q _ hq G i Q hQ) x hz hψ hL.abs_top_lt
    hL.strictMono_top hS hS1 hplan hagree
  refine Eq.trans (congrArg (fun G => Finsupp.linearCombination K G _) (funext fun D => ?_)) h0
  rw [pow_zero, inv_one, one_smul, LinearMap.comp_apply, LinearEquiv.coe_coe,
    Skein.OtherBridge.skeinModuleEquiv_mk o hE K A (L' D) (L D) (hclass D (L D) (hbp D).2)]

end Export

end
