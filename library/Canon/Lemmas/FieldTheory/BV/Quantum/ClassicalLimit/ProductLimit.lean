/-
The classical limit of a product of quantum observables.
-/
import Canon.Lemmas.FieldTheory.BV.LocalOrder.Quantisation
import Canon.Lemmas.FieldTheory.BV.Quantum.Convergence.Smoothly
import Canon.Lemmas.FieldTheory.BV.Quantum.Convergence.SmoothlyMaps
import Canon.Lemmas.FieldTheory.BV.Quantum.Product.OrderZero
import Canon.Lemmas.FieldTheory.BV.Quantum.Support.Common

/-!
# Limits of products

Tensor products and products of observables with supports in fixed compact sets are sequentially
continuous for pointwise convergence.  In order zero the product of quantum observables is the
product of classical parts, so a classical limit of a product is the product of classical limits.

## Main results

* `BVTheory.tendsto_tensor`, `BVTheory.tendsto_observableMul`.
* `BVTheory.QuantisationOf.IsSmallScaleProduct.isClassicalLimit`.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] {E : FieldBundle n M} {k l : ℕ}

/-- **Tensor products are sequentially continuous** on functionals that in the end have supports
in fixed compact sets. -/
theorem tendsto_tensor {F : ℕ → Functional E k} {F₀ : Functional E k}
    {G : ℕ → Functional E l} {G₀ : Functional E l} {K : Set (Fin k → M)} {L : Set (Fin l → M)}
    (hF : ∀ j, IsDistribution (F j)) (hF₀ : IsDistribution F₀) (hK : IsCompact K)
    (hFK : ∀ᶠ j in atTop, distSupport (F j) ⊆ K) (hF₀K : distSupport F₀ ⊆ K)
    (hFlim : ∀ s, IsSmoothKernel s → Tendsto (fun j => F j s) atTop (𝓝 (F₀ s)))
    (hG : ∀ j, IsDistribution (G j)) (hG₀ : IsDistribution G₀) (hL : IsCompact L)
    (hGL : ∀ᶠ j in atTop, distSupport (G j) ⊆ L) (hG₀L : distSupport G₀ ⊆ L)
    (hGlim : ∀ s, IsSmoothKernel s → Tendsto (fun j => G j s) atTop (𝓝 (G₀ s)))
    {s : Kernel E (k + l)} (hs : IsSmoothKernel s) :
    Tendsto (fun j => tensor (F j) (G j) s) atTop (𝓝 (tensor F₀ G₀ s)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hFK.and hGL)
  refine (tendsto_add_atTop_iff_nat N).1 ?_
  simp only [tensor_apply]
  refine tendsto_apply_of_tendstoSmoothly (fun j => hF (j + N)) hF₀ hK
    (fun j => (hN _ (Nat.le_add_left N j)).1) hF₀K
    (fun t ht => (hFlim t ht).comp (tendsto_add_atTop_nat N)) (tendstoSmoothly_pi fun α => ?_)
  have hlim := fun t (ht : IsSmoothKernel t) => (hGlim t ht).comp (tendsto_add_atTop_nat N)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have e : ∀ x : Fin 0 → M, tensorSlice x α s = tensorSlice Fin.elim0 α s :=
      fun x => by rw [Subsingleton.elim x Fin.elim0]
    simp only [e]
    exact tendstoSmoothly_of_tendsto (hlim _ (hs.tensorSlice _ _))
  · refine TendstoSmoothly.apply_family (H := fun j _ => G (j + N)) (H₀ := fun _ => G₀)
      (fun j _ => hG _) (fun _ => hG₀)
      (fun _ _ => ⟨L, hL, fun _ _ => ⟨fun j => (hN _ (Nat.le_add_left N j)).2, hG₀L⟩⟩)
      (fun t ht => tendstoSmoothly_of_tendsto (hlim t ht)) ⟨0, hk⟩
      (σ := fun _ x => tensorSlice x α s) (σ₀ := fun x => tensorSlice x α s)
      (tendstoSmoothly_const ?_)
    exact contMDiff_pi_space.2 fun β =>
      contMDiff_const.mul ((contMDiff_pi_space.1 hs (Fin.append α β)).comp contMDiff_append)

/-- **Products of observables are sequentially continuous** on smooth arrays, when the factors in
each degree in the end have supports in a fixed compact set. -/
theorem tendsto_observableMul {A B : ℕ → Jet E} {A₀ B₀ : Jet E}
    (hA : ∀ j a, IsDistribution (A j a)) (hA₀ : ∀ a, IsDistribution (A₀ a))
    (hAK : ∀ a, ∃ K : Set (Fin a → M), IsCompact K ∧
      (∀ᶠ j in atTop, distSupport (A j a) ⊆ K) ∧ distSupport (A₀ a) ⊆ K)
    (hAlim : ∀ a s, IsSmoothKernel s → Tendsto (fun j => A j a s) atTop (𝓝 (A₀ a s)))
    (hB : ∀ j a, IsDistribution (B j a)) (hB₀ : ∀ a, IsDistribution (B₀ a))
    (hBK : ∀ a, ∃ K : Set (Fin a → M), IsCompact K ∧
      (∀ᶠ j in atTop, distSupport (B j a) ⊆ K) ∧ distSupport (B₀ a) ⊆ K)
    (hBlim : ∀ a s, IsSmoothKernel s → Tendsto (fun j => B j a s) atTop (𝓝 (B₀ a s)))
    (m : ℕ) {w : Kernel E m} (hw : IsSmoothKernel w) :
    Tendsto (fun j => observableMul (A j) (B j) m w) atTop
      (𝓝 (observableMul A₀ B₀ m w)) := by
  simp only [observableMul_eq_sum, Finset.sum_apply]
  refine tendsto_finsetSum _ fun p hp => ?_
  obtain ⟨a, b⟩ := p
  obtain rfl : a + b = m := Finset.mem_antidiagonal.mp hp
  simp only [mulTerm_add, onSmooth_apply _ hw, shuffleProduct]
  refine tendsto_finsetSum _ fun π _ => ?_
  obtain ⟨K, hK, hK₁, hK₂⟩ := hAK a
  obtain ⟨L, hL, hL₁, hL₂⟩ := hBK b
  exact tendsto_tensor (hA · a) (hA₀ a) hK hK₁ hK₂ (hAlim a) (hB · b) (hB₀ b) hL hL₁ hL₂
    (hBlim b) (hw.reindex π)

variable [SecondCountableTopology M] [MeasurableSpace M] {T : ClassicalTheory n M}
  {G : GaugeFixing T} {S₀ : Jet T.bundle} {I : QuantisationOf G S₀} {U V W : Set M} {p q r : ℤ}

/-- Along parametrices that tend to zero the classical parts of an observable in the end have
supports in a fixed compact set, and with a classical limit they converge on all smooth arrays. -/
theorem QuantisationOf.IsClassicalLimit.tendsto_of_isSmoothKernel
    (hP : ∀ Φ Ψ : Parametrix G, ∃ P, IsPropagatorDifference Φ Ψ P ∧
      tsupport P ⊆ distSupport Φ.1 ∪ distSupport Ψ.1)
    (hwithin : ∀ W : Set (Fin 2 → M), IsDiagonalNhd W → ∃ Φ : Parametrix G, Φ.IsWithin W)
    (hU : IsOpen U) {O : QuantumSeries G} (hO : I.IsObservable U p O.family) {o : Jet T.bundle}
    (ho : IsClassicalObservable V q o) (hl : I.IsClassicalLimit O.family o)
    {Φ : ℕ → Parametrix G} (hΦ : TendsToZero Φ) (hΦp : PropagatorsTendToZero Φ)
    (k : ℕ) :
    (∃ K : Set (Fin k → M), IsCompact K ∧
      (∀ᶠ j in atTop, distSupport (O.family (Φ j) 0 k) ⊆ K) ∧ distSupport (o k) ⊆ K) ∧
      ∀ s, IsSmoothKernel s →
        Tendsto (fun j => O.family (Φ j) 0 k s) atTop (𝓝 (o k s)) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  obtain ⟨C, -, hC, W, L, hW, hL, hs⟩ :=
    I.hasSupportsOverCompacts_singleton hP hwithin hU hO (0, k)
  obtain ⟨D, -, hD, hoD⟩ := ho.hasCompactSupportIn k
  set K : Set (Fin k → M) := univ.pi fun _ => C ∪ D
  have hK : IsCompact K := isCompact_univ_pi fun _ => hC.union hD
  have hev : ∀ᶠ j in atTop, distSupport (O.family (Φ j) 0 k) ⊆ K :=
    (hΦ W L hW hL).mono fun j hj =>
      (hs O rfl (Φ j) hj).trans (pi_mono fun _ _ => subset_union_left)
  have hoK : distSupport (o k) ⊆ K := hoD.trans (pi_mono fun _ _ => subset_union_right)
  refine ⟨⟨K, hK, hev, hoK⟩, fun s hsm => ?_⟩
  obtain ⟨χ, hχ, hχc, -, h1⟩ := exists_symmetric_cutoff (n := n) k (hC.union hD)
  have hts : IsTestKernel (χ • s : Kernel T.bundle k) :=
    ⟨hsm.mul_fun hχ, hχc.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_left χ s)⟩
  rw [← (ho.isDistribution k).apply_mul_fun (hK.of_isClosed_subset (isClosed_distSupport _) hoK)
    hχ (fun x hx => h1 x (hoK hx)) hsm]
  refine (hl Φ hΦ hΦp k _ hts).congr' (hev.mono fun j hj => ?_)
  exact (hO.isDistribution (Φ j) 0 k).apply_mul_fun
    (hK.of_isClosed_subset (isClosed_distSupport _) hj) hχ (fun x hx => h1 x (hj hx)) hsm

/-- **The classical limit of a product** is the product of the classical limits. -/
theorem QuantisationOf.IsSmallScaleProduct.isClassicalLimit
    (hPc : ∀ (Φ Ψ : Parametrix G) (P : Kernel T.bundle 2),
      IsPropagatorDifference Φ Ψ P → IsContractionKernel P)
    (hP : ∀ Φ Ψ : Parametrix G, ∃ P, IsPropagatorDifference Φ Ψ P ∧
      tsupport P ⊆ distSupport Φ.1 ∪ distSupport Ψ.1)
    (hwithin : ∀ W : Set (Fin 2 → M), IsDiagonalNhd W → ∃ Φ : Parametrix G, Φ.IsWithin W)
    (hU : IsOpen U) (hV : IsOpen V) {A B O : QuantumSeries G} (hA : I.IsObservable U p A.family)
    (hB : I.IsObservable V q B.family) (hO : I.IsObservable W r O.family)
    (h : I.IsSmallScaleProduct A.family B.family O.family) {a b : Jet T.bundle}
    (ha : IsClassicalObservable U p a) (hb : IsClassicalObservable V q b)
    (hla : I.IsClassicalLimit A.family a) (hlb : I.IsClassicalLimit B.family b) :
    I.IsClassicalLimit O.family (observableMul a b) := fun Φ hΦ hΦp m w hw => by
  have hA' := fun k => hla.tendsto_of_isSmoothKernel hP hwithin hU hA ha hΦ hΦp k
  have hB' := fun k => hlb.tendsto_of_isSmoothKernel hP hwithin hV hB hb hΦ hΦp k
  simp only [h.apply_zero hPc (fun Φ Ψ => (hP Φ Ψ).imp fun _ hP => hP.1) hwithin hA hB hO]
  exact tendsto_observableMul (fun j => hA.isDistribution (Φ j) 0) ha.isDistribution
    (fun k => (hA' k).1) (fun k => (hA' k).2) (fun j => hB.isDistribution (Φ j) 0)
    hb.isDistribution (fun k => (hB' k).1) (fun k => (hB' k).2) m hw.1

end BVTheory

/-! ### The quantisations of a theory -/

namespace BVTheory.Quantisation

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] {E : FieldBundle n M} {k l : ℕ}
variable [SecondCountableTopology M] [MeasurableSpace M] {T : ClassicalTheory n M}
  {G : GaugeFixing T} {I : Quantisation G} {U V W : Set M} {p q r : ℤ}

/-- **The classical limit of a product** is the product of the classical limits. -/
theorem IsSmallScaleProduct.isClassicalLimit
    (hPc : ∀ (Φ Ψ : Parametrix G) (P : Kernel T.bundle 2),
      IsPropagatorDifference Φ Ψ P → IsContractionKernel P)
    (hP : ∀ Φ Ψ : Parametrix G, ∃ P, IsPropagatorDifference Φ Ψ P ∧
      tsupport P ⊆ distSupport Φ.1 ∪ distSupport Ψ.1)
    (hwithin : ∀ W : Set (Fin 2 → M), IsDiagonalNhd W → ∃ Φ : Parametrix G, Φ.IsWithin W)
    (hU : IsOpen U) (hV : IsOpen V) {A B O : QuantumSeries G} (hA : I.IsObservable U p A.family)
    (hB : I.IsObservable V q B.family) (hO : I.IsObservable W r O.family)
    (h : I.IsSmallScaleProduct A.family B.family O.family) {a b : Jet T.bundle}
    (ha : IsClassicalObservable U p a) (hb : IsClassicalObservable V q b)
    (hla : I.IsClassicalLimit A.family a) (hlb : I.IsClassicalLimit B.family b) :
    I.IsClassicalLimit O.family (observableMul a b) := by
  rw [I.isObservable_eq] at *
  exact QuantisationOf.IsSmallScaleProduct.isClassicalLimit hPc hP hwithin hU hV hA hB hO h ha hb
    hla hlb

end BVTheory.Quantisation
