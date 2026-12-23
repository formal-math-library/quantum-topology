/-
Triangles of the auxiliary quadruple with given vertices and label have one domain.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Plus.AuxAdmissible
import Canon.Lemmas.FloerAnalysis.SURG.Plus.AuxClasses
import Canon.Lemmas.FloerAnalysis.HS.TopTriangleList

/-!
# Uniqueness at a label

Two classes of triangles of the auxiliary quadruple with the same vertices that avoid the
basepoint differ by a multi-periodic domain, and its label is the difference of their labels.  So
when the labels agree, one class has no negative multiplicity and the other is zero off a closed
set that leaves two opposite fibres of each band free, the two have the same multiplicities.

## Main results

* `FloerAnalysis.Surgery.TriangleFrame.triangleMultiplicity_eq_of_label`: the uniqueness.
-/

open Set Function Finsupp HeegaardFloer Manifold Manifold3
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.Surgery.TriangleFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] {t : ℕ} (F : TriangleFrame S t) {ε : ℝ}
  (hS : _root_.Surface.IsOfType S (t + 1) 0 0)

/-- **Classes of one label have one domain.**  Two classes with the same vertices that avoid the
basepoint and have the same label have the same multiplicities when the first is nowhere negative
and the second is zero off `O`. -/
theorem triangleMultiplicity_eq_of_label (hε : 0 < ε) (hε' : ε ≤ 1) (hε8 : ε < 1 / 8)
    (hr : ε ≤ F.radius)
    (hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ)
    {i j l : Fin 4} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) {O : Set S} (hOc : IsClosed O)
    (hOband : ∀ k, ∃ θ, Injective (fun a => auxGraphs ε a θ) ∧
      ∀ y, |y| < 1 → F.band k (θ, y) ∉ O ∧ F.band k (θ + π, y) ∉ O)
    {x : (F.auxQuadruple hε hε' hε8 hr hS hc).Generator i j}
    {y : (F.auxQuadruple hε hε' hε8 hr hS hc).Generator j l}
    {v : (F.auxQuadruple hε hε' hε8 hr hS hc).Generator i l}
    {ψ ψ₀ : TriangleClass (HeegaardFloer.torus (range ∘ F.auxFamilies hε hε' i))
      (HeegaardFloer.torus (range ∘ F.auxFamilies hε hε' j))
      (HeegaardFloer.torus (range ∘ F.auxFamilies hε hε' l)) x.1 y.1 v.1}
    (hw : IsTriangleMultiplicity F.base ψ 0) (hw₀ : IsTriangleMultiplicity F.base ψ₀ 0)
    (hnn : ∀ p ∉ ⋃ a, circleSet (F.auxFamilies hε hε' a), ∀ n,
      IsTriangleMultiplicity p ψ n → 0 ≤ n)
    (hO : ∀ p ∉ ⋃ a, circleSet (F.auxFamilies hε hε' a), p ∉ O →
      IsTriangleMultiplicity p ψ₀ 0)
    {f f₀ : S → ℤ} (hf : ∀ k, IsTriangleMultiplicity (F.labelPoint ε k) ψ (f (F.labelPoint ε k)))
    (hf₀ : ∀ k, IsTriangleMultiplicity (F.labelPoint ε k) ψ₀ (f₀ (F.labelPoint ε k)))
    (hlab : F.label ε f = F.label ε f₀) {p : S}
    (hp : p ∉ ⋃ a, circleSet (F.auxFamilies hε hε' a)) (n : ℤ) :
    IsTriangleMultiplicity p ψ n ↔ IsTriangleMultiplicity p ψ₀ n := by
  classical
  have hbase : ∀ a k, F.base ∉ range (F.auxFamilies hε hε' a k) := fun a k hk =>
    F.base_outside (F.circleSet_auxFamilies_subset_inner hε hε' hε8 hr a (mem_iUnion.2 ⟨k, hk⟩))
  have hwfree : ∀ {χ : TriangleClass (HeegaardFloer.torus (range ∘ F.auxFamilies hε hε' i))
      (HeegaardFloer.torus (range ∘ F.auxFamilies hε hε' j))
      (HeegaardFloer.torus (range ∘ F.auxFamilies hε hε' l)) x.1 y.1 v.1},
      IsTriangleMultiplicity F.base χ 0 → IsWFreeTriangle (fun _ : Fin 1 => F.base) χ :=
    fun {χ} hχ _ r => ⟨fun hr' => (existsUnique_isTriangleMultiplicity (hbase i) (hbase j)
      (hbase l) χ).unique hr' hχ, fun hr' => hr' ▸ hχ⟩
  obtain ⟨N, hN, hNm⟩ := (F.auxQuadruple hε hε' hε8 hr hS hc).exists_triangleDomain hij hjl hil ψ (hwfree (χ := ψ) hw)
  obtain ⟨N₀, hN₀, hN₀m⟩ := (F.auxQuadruple hε hε' hε8 hr hS hc).exists_triangleDomain hij hjl hil ψ₀ (hwfree (χ := ψ₀) hw₀)
  have hzero := F.aux_eq_zero_of_nonneg_off hS hε hε' hε8 hr hc hOc hOband
    ((F.auxQuadruple hε hε' hε8 hr hS hc).isMultiPeriodicDomain_sub hN hN₀) (Or.inl ?_) (fun q hq hqO => ?_) p hp
  · exact (hNm p hp n).trans ((show N p = N₀ p from sub_eq_zero.1 hzero) ▸ (hN₀m p hp n).symm)
  · have hval : ∀ k, N (F.labelPoint ε k) = f (F.labelPoint ε k) ∧
        N₀ (F.labelPoint ε k) = f₀ (F.labelPoint ε k) := fun k => by
      have hk := F.labelPoint_notMem hε hε' (by linarith) hr k
      exact ⟨((hNm _ hk _).1 (hf k)).symm, ((hN₀m _ hk _).1 (hf₀ k)).symm⟩
    simp only [label, sub_smul, Finset.sum_sub_distrib, sub_eq_zero]
    simp only [fun k => (hval k).1, fun k => (hval k).2]
    exact hlab
  · have h1 := (hN₀m q hq 0).1 (hO q hq hqO)
    have h2 := hnn q hq _ ((hNm q hq _).2 rfl)
    show 0 ≤ N q - N₀ q
    omega

end FloerAnalysis.Surgery.TriangleFrame

end
