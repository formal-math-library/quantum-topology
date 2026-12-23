/-
The spectral flow along paths of perturbations and connections.
-/
import Canon.InstantonFloer.Closed.Proofs.Spectral.PathFlow
import Canon.InstantonFloer.Closed.Proofs.Generic.Linearise

/-!
# The spectral flow along moving perturbations

When the perturbation moves continuously with the connection the shifted Hessians have a spectral
flow, and it depends on the perturbations and connections at the ends alone.

## Main results

* `FarTopology.InstantonClosed.exists_isSpectralFlow_elements`: the flow exists.
* `FarTopology.InstantonClosed.isSpectralFlow_elements_of_eigenCount`: homotopies of the ends
  that keep the multiplicity of zero keep the flow.
-/

open Set Module Filter Topology InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} (P : PerturbationFamily e) (δ : ℝ)

/-- Continuous perturbations and connections give operators continuous for relative bounds. -/
theorem eventually_norm_shiftedEnd_elements_sub_le {X : Type*} [TopologicalSpace X]
    {π : X → P.Element} (hπ : Continuous π) {B : X → Form M} (hB : ∀ t, IsConnection (B t))
    (hc : ∀ a, Continuous fun p : X × M => B p.1 a p.2) (t : X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 t, ∀ v, ‖shiftedEnd P (π s) δ (hB s) v - shiftedEnd P (π t) δ (hB t) v‖ ≤
      ε * (‖v‖ + ‖shiftedEnd P (π t) δ (hB t) v‖) := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_gradientDerivEnd_le_norm P
  have h2 : ∀ᶠ s in 𝓝 t, K * ‖π s - π t‖ < ε / 2 := by
    have hc' : Continuous fun s => K * ‖π s - π t‖ := by fun_prop
    exact hc'.continuousAt.eventually (Iio_mem_nhds (by simpa using half_pos hε))
  filter_upwards [eventually_norm_shiftedEnd_sub_le P (π t) δ hB hc t (half_pos hε), h2]
    with s hs hs' v
  set w := shiftedEnd P (π t) δ (hB t) v
  have he : shiftedEnd P (π s) δ (hB s) v - shiftedEnd P (π t) δ (hB s) v =
      gradientDerivEnd P (π s - π t) (hB s) v := by
    rw [← hessianEnd_sub_element P (π s) (π t) (hB s) v]
    simp [shiftedEnd]
  calc ‖shiftedEnd P (π s) δ (hB s) v - w‖
      ≤ ‖gradientDerivEnd P (π s - π t) (hB s) v‖ + ‖shiftedEnd P (π t) δ (hB s) v - w‖ := by
        rw [← he]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε / 2 * (‖v‖ + ‖w‖) + ε / 2 * (‖v‖ + ‖w‖) := add_le_add ((hK _ (hB s) v).trans
        ((mul_le_mul_of_nonneg_right hs'.le (norm_nonneg v)).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) (half_pos hε).le)))
        (hs v)
    _ = _ := by ring

/-- **The spectral flow along continuous perturbations and connections exists.** -/
theorem exists_isSpectralFlow_elements {α β : ℝ} (hαβ : α ≤ β) {π : ℝ → P.Element}
    (hπ : Continuous π) {B : ℝ → Form M} (hB : ∀ t, IsConnection (B t))
    (hc : ∀ a, Continuous fun p : ℝ × M => B p.1 a p.2) :
    ∃ n : ℤ, SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P (π t) δ (B t)) α β n :=
  SpectralFlow.exists_isSpectralFlow_of_regularOperator hαβ toPair toPair_injective
    (T := fun t => shiftedEnd P (π t) δ (hB t))
    (fun t _ μ => eigenspace_shiftedHessian P (π t) δ (hB t) μ)
    (fun t _ => regularOperator_shiftedEnd P (π t) δ (hB t))
    fun t _ _ hε => (eventually_norm_shiftedEnd_elements_sub_le P δ hπ hB hc t hε).filter_mono
      nhdsWithin_le_nhds

/-- **Homotopies of the ends keeping their kernels keep the flow**: the connections at the ends
are fixed and the perturbations at the ends move along segments. -/
theorem isSpectralFlow_elements_of_eigenCount {α β : ℝ} (hαβ : α ≤ β) {π π' : ℝ → P.Element}
    (hπ : Continuous π) (hπ' : Continuous π') {B B' : ℝ → Form M} (hB : ∀ t, IsConnection (B t))
    (hc : ∀ a, Continuous fun p : ℝ × M => B p.1 a p.2) (hB' : ∀ t, IsConnection (B' t))
    (hc' : ∀ a, Continuous fun p : ℝ × M => B' p.1 a p.2)
    (hBα : B α = B' α) (hBβ : B β = B' β)
    (hα : ∀ u ∈ Icc (0 : ℝ) 1,
      SpectralFlow.eigenCount (shiftedHessian P ((1 - u) • π α + u • π' α) δ (B α)) {0} =
        SpectralFlow.eigenCount (shiftedHessian P (π α) δ (B α)) {0})
    (hβ : ∀ u ∈ Icc (0 : ℝ) 1,
      SpectralFlow.eigenCount (shiftedHessian P ((1 - u) • π β + u • π' β) δ (B β)) {0} =
        SpectralFlow.eigenCount (shiftedHessian P (π β) δ (B β)) {0})
    {n : ℤ} (h : SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P (π t) δ (B t)) α β n) :
    SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P (π' t) δ (B' t)) α β n := by
  set F : ℝ → ℝ → Form M := fun u t => (1 - u) • B t + u • B' t with hFdef
  set σ : ℝ → ℝ → P.Element := fun u t => (1 - u) • π t + u • π' t with hσdef
  have hF : ∀ u t, IsConnection (F u t) := fun u t => ((hB t).smul _).add ((hB' t).smul _)
  have hFc : ∀ a, Continuous fun p : (ℝ × ℝ) × M => F p.1.1 p.1.2 a p.2 := fun a => by
    simp only [F, Pi.add_apply, Pi.smul_apply]
    have hp : Continuous fun p : (ℝ × ℝ) × M => (p.1.2, p.2) := by fun_prop
    exact ((continuous_const.sub continuous_fst.fst).smul ((hc a).comp hp)).add
        (continuous_fst.fst.smul ((hc' a).comp hp))
  have hσc : Continuous fun q : ℝ × ℝ => σ q.1 q.2 :=
    ((continuous_const.sub continuous_fst).smul (hπ.comp continuous_snd)).add
      (continuous_fst.smul (hπ'.comp continuous_snd))
  have hend : ∀ t, B t = B' t → ∀ u, F u t = B t := fun t h₂ u => by simp [F, ← h₂, sub_smul]
  have h01 := left_mem_Icc.2 (zero_le_one' ℝ)
  have key := SpectralFlow.isSpectralFlow_of_homotopy (γ := 0) (ν := 1) hαβ toPair
    toPair_injective (D := fun u t => shiftedHessian P (σ u t) δ (F u t))
    (T := fun u t => shiftedEnd P (σ u t) δ (hF u t))
    (fun u _ t _ μ => eigenspace_shiftedHessian P (σ u t) δ (hF u t) μ)
    (fun u _ t _ => regularOperator_shiftedEnd P (σ u t) δ (hF u t))
    (fun u _ t _ ε hε => (eventually_norm_shiftedEnd_elements_sub_le P δ
      (π := fun q : ℝ × ℝ => σ q.1 q.2) hσc (B := fun q : ℝ × ℝ => F q.1 q.2)
      (fun q => hF q.1 q.2) hFc (u, t) hε).filter_mono nhdsWithin_le_nhds)
    (fun u hu => ⟨by rw [hend α hBα u, hend α hBα 0, hα u hu, hα 0 h01],
      by rw [hend β hBβ u, hend β hBβ 0, hβ u hu, hβ 0 h01]⟩)
    h01 (right_mem_Icc.2 zero_le_one) (n := n)
  simpa [σ, F] using key (by simpa [σ, F] using h)

/-- The element with given coefficients of the first `m` terms. -/
def firstTerms (m : ℕ) : (Fin m → ℝ) →ₗ[ℝ] P.Element where
  toFun u := ⟨fun i => if h : i < m then u ⟨i, h⟩ else 0,
    summable_of_ne_finset_zero (s := Finset.range m) fun i hi => by
      simp [(by simpa using hi : ¬i < m)]⟩
  map_add' u v := Subtype.ext <| funext fun i => by
    show _ = (if h : i < m then u ⟨i, h⟩ else 0) + if h : i < m then v ⟨i, h⟩ else 0
    split_ifs with h <;> simp [h]
  map_smul' c u := Subtype.ext <| funext fun i => by
    show _ = c * if h : i < m then u ⟨i, h⟩ else 0
    split_ifs with h <;> simp [h]

omit [CompactSpace M] [T2Space M] in
/-- The coefficients of the first terms. -/
theorem firstTerms_apply {m : ℕ} (u : Fin m → ℝ) (i : ℕ) :
    (firstTerms P m u).1 i = if h : i < m then u ⟨i, h⟩ else 0 :=
  rfl

omit [CompactSpace M] [T2Space M] in
/-- The element of first terms depends continuously on its coefficients. -/
theorem continuous_firstTerms (m : ℕ) : Continuous (firstTerms P m) :=
  LinearMap.continuous_of_finiteDimensional _

end FarTopology.InstantonClosed

end
