import Canon.Geometry.Manifold.GenericMap.Multijet
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold.MultijetAgreement

open JetSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']

/-- For `σ ∈ S₁,₀ ⊆ J²(M, N)` with `finrank E = finrank E' = 2` (a surface into a surface), the
full intrinsic derivative `Φ : T_x M → Hom(K, L)`, `Φ v u = [D²σ(v, u)]` (the map (1.6), which
exists and is fixed by this formula), is onto (`σ ∈ S₁^{(2),0}`), and its kernel `C` satisfies
`C ⊓ K = ⊥`, `C ⊔ K = ⊤` and `dσ(C) = im dσ`, for `K = ker dσ` and `L = coker dσ`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §1.4, unnumbered
(p. 51, prose, the map (1.6) and its kernel `C`).
Catalogue: qt-def-double-fold-multijet-stratum. -/
theorem fullIntrinsic_surjective_and_map_ker_eq_range
    (hE : Module.finrank ℝ E = 2) (hE' : Module.finrank ℝ E' = 2)
    {σ : JetSpace I I' M N 2} (hσ : σ ∈ boardmanStratum 1 0) :
    (∃ Φ : E →ₗ[ℝ] kernel one_le_two σ →ₗ[ℝ] Cokernel one_le_two σ,
      ∀ v u, Φ v u = Submodule.mkQ _ (iteratedDerivative 2 le_rfl σ ![v, (u : E)])) ∧
    ∀ Φ : E →ₗ[ℝ] kernel one_le_two σ →ₗ[ℝ] Cokernel one_le_two σ,
      (∀ v u, Φ v u = Submodule.mkQ _ (iteratedDerivative 2 le_rfl σ ![v, (u : E)])) →
      Function.Surjective Φ ∧ LinearMap.ker Φ ⊓ kernel one_le_two σ = ⊥ ∧
        LinearMap.ker Φ ⊔ kernel one_le_two σ = ⊤ ∧
        (LinearMap.ker Φ).map (differential one_le_two σ : E →ₗ[ℝ] E') =
          LinearMap.range (differential one_le_two σ : E →ₗ[ℝ] E') := by
  let D := iteratedDerivative 2 le_rfl σ
  refine ⟨⟨LinearMap.mk₂ ℝ (fun (v : E) (u : kernel one_le_two σ) =>
      Submodule.mkQ (LinearMap.range (differential one_le_two σ : E →ₗ[ℝ] E')) (D ![v, (u : E)]))
    (fun v₁ v₂ u => by rw [← map_add]; exact congrArg _ (D.cons_add ![(u : E)] v₁ v₂))
    (fun c v u => by rw [← map_smul]; exact congrArg _ (D.cons_smul ![(u : E)] c v))
    (fun v u₁ u₂ => by rw [← map_add]; exact congrArg _ ((D.curryLeft v).cons_add ![] u₁ u₂))
    (fun c v u => by rw [← map_smul]; exact congrArg _ ((D.curryLeft v).cons_smul ![] c u)),
    fun _ _ => rfl⟩, fun Φ hΦ => ?_⟩
  obtain ⟨h1, h2⟩ := hσ
  have key : ∀ τ : JetSpace I I' M N 2,
      differential le_rfl (truncate one_le_two τ) = differential one_le_two τ := fun τ => by
    induction τ using Quotient.ind; rfl
  have hrk : Module.finrank ℝ
      (LinearMap.range (differential one_le_two σ : E →ₗ[ℝ] E')) = 1 := by
    have h1' : Module.finrank ℝ (LinearMap.range (differential le_rfl (truncate one_le_two σ) :
        E →ₗ[ℝ] E')) + 1 = min (Module.finrank ℝ E) (Module.finrank ℝ E') := h1
    rw [key, hE, hE', min_self] at h1'
    exact Nat.succ_injective h1'
  have hK : Module.finrank ℝ (kernel one_le_two σ) = 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker (differential one_le_two σ : E →ₗ[ℝ] E')
    rw [hrk, hE] at h
    change 1 + Module.finrank ℝ (kernel one_le_two σ) = 2 at h
    omega
  have hL : Module.finrank ℝ (Cokernel one_le_two σ) = 1 := by
    have h := Submodule.finrank_quotient_add_finrank
      (LinearMap.range (differential one_le_two σ : E →ₗ[ℝ] E'))
    rw [hrk, hE'] at h
    change Module.finrank ℝ (Cokernel one_le_two σ) + 1 = 2 at h
    omega
  have hHom : Module.finrank ℝ (kernel one_le_two σ →ₗ[ℝ] Cokernel one_le_two σ) = 1 := by
    rw [Module.finrank_linearMap, hK, hL]
  have hres : ∀ u : kernel one_le_two σ, Φ u = intrinsicSecondDerivative le_rfl σ u :=
    fun u => LinearMap.ext fun w => by rw [hΦ]; rfl
  have h2' : Module.finrank ℝ (LinearMap.range (intrinsicSecondDerivative le_rfl σ)) + 0 =
      min (Module.finrank ℝ (kernel one_le_two σ))
        (Module.finrank ℝ (kernel one_le_two σ →ₗ[ℝ] Cokernel one_le_two σ)) := h2
  rw [hK, hHom, min_self, Nat.add_zero] at h2'
  have htop : LinearMap.range (intrinsicSecondDerivative le_rfl σ) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [h2', hHom])
  have hinj : LinearMap.ker (intrinsicSecondDerivative le_rfl σ) = ⊥ := by
    have := LinearMap.finrank_range_add_finrank_ker (intrinsicSecondDerivative le_rfl σ)
    rw [hK] at this
    exact Submodule.finrank_eq_zero.1 (by omega)
  have hsurj : Function.Surjective Φ := fun g => by
    obtain ⟨u, hu⟩ := LinearMap.range_eq_top.1 htop g
    exact ⟨u, (hres u).trans hu⟩
  have hinf : LinearMap.ker Φ ⊓ kernel one_le_two σ = ⊥ := by
    rw [eq_bot_iff]
    rintro v ⟨hvC, hvK⟩
    have h0 : intrinsicSecondDerivative le_rfl σ ⟨v, hvK⟩ = 0 :=
      (hres ⟨v, hvK⟩).symm.trans (LinearMap.mem_ker.1 hvC)
    have h0' : (⟨v, hvK⟩ : kernel one_le_two σ) = 0 := by
      have := LinearMap.mem_ker.2 h0
      rw [hinj] at this
      exact (Submodule.mem_bot ℝ).1 this
    exact (Submodule.mem_bot ℝ).2 (congrArg Subtype.val h0')
  have hC : Module.finrank ℝ (LinearMap.ker Φ) = 1 := by
    have := LinearMap.finrank_range_add_finrank_ker Φ
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, hHom, hE] at this
    omega
  have hsup : LinearMap.ker Φ ⊔ kernel one_le_two σ = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    have := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker Φ) (kernel one_le_two σ)
    rw [hinf, finrank_bot, hC, hK] at this
    omega
  have hmap : LinearMap.range (differential one_le_two σ : E →ₗ[ℝ] E') =
      (LinearMap.ker Φ ⊔ kernel one_le_two σ).map (differential one_le_two σ : E →ₗ[ℝ] E') := by
    rw [hsup, Submodule.map_top]
  refine ⟨hsurj, hinf, hsup, le_antisymm LinearMap.map_le_range (hmap.le.trans ?_)⟩
  rw [Submodule.map_sup]
  refine sup_le le_rfl ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [show (differential one_le_two σ : E →ₗ[ℝ] E') x = 0 from LinearMap.mem_ker.1 hx]
  exact zero_mem _

/-- For models of dimension `2`, a multijet `p` lies in `doubleFoldStratum I I' b` exactly when its
two `2`-jets are in `S₁,₀` over a common target point and the lines `dσᵢ(Cᵢ)`, `Cᵢ` the kernel
of the full intrinsic derivative `Φᵢ v u = [D²σᵢ(v, u)]` (the map (1.6)), coincide iff `b = true`:
the split by `im dσᵢ` is the printed split by `dσᵢ(Cᵢ)`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §1.4, unnumbered
(pp. 51-52, prose).
Catalogue: qt-def-double-fold-multijet-stratum. -/
theorem mem_doubleFoldStratum_iff_map_ker_fullIntrinsic
    (hE : Module.finrank ℝ E = 2) (hE' : Module.finrank ℝ E' = 2) (b : Bool)
    (p : MultijetSpace I I' M N fun _ : Fin 2 => 2)
    (Φ : (i : Fin 2) → E →ₗ[ℝ] kernel one_le_two (p.1 i) →ₗ[ℝ] Cokernel one_le_two (p.1 i))
    (hΦ : ∀ i v u, Φ i v u =
      Submodule.mkQ _ (iteratedDerivative 2 le_rfl (p.1 i) ![v, (u : E)])) :
    p ∈ doubleFoldStratum I I' b ↔ (∀ i, p.1 i ∈ boardmanStratum 1 0) ∧
      p ∈ MultijetSpace.coincidenceLocus I I' M N _ ∧
      ((LinearMap.ker (Φ 0)).map (differential one_le_two (p.1 0) : E →ₗ[ℝ] E') =
        (LinearMap.ker (Φ 1)).map (differential one_le_two (p.1 1) : E →ₗ[ℝ] E') ↔
          b = true) := by
  constructor
  · rintro ⟨hS, hc, hb⟩
    refine ⟨hS, hc, ?_⟩
    rw [((fullIntrinsic_surjective_and_map_ker_eq_range hE hE' (hS 0)).2 (Φ 0) (hΦ 0)).2.2.2,
      ((fullIntrinsic_surjective_and_map_ker_eq_range hE hE' (hS 1)).2 (Φ 1) (hΦ 1)).2.2.2]
    exact hb
  · rintro ⟨hS, hc, hb⟩
    refine ⟨hS, hc, ?_⟩
    rw [((fullIntrinsic_surjective_and_map_ker_eq_range hE hE' (hS 0)).2 (Φ 0) (hΦ 0)).2.2.2,
      ((fullIntrinsic_surjective_and_map_ker_eq_range hE hE' (hS 1)).2 (Φ 1) (hΦ 1)).2.2.2] at hb
    exact hb

end Manifold.MultijetAgreement
