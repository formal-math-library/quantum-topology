import Canon.Geometry.Manifold.GenericMap.Multijet
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

noncomputable section

namespace DoubleFoldAgreement

open Manifold JetSpace
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']

/-- For a smooth `f : M → N` with `finrank E = finrank E'`, the `2`-jet `j²f(x)` lies in the
Thom–Boardman stratum `S₁,₀` of `Manifold.doubleFoldStratum` exactly when `x` is a critical point
of `f` and a fold point of `f` (`ker df_x = ℝ v`, `D²f(x)(v, v) ∉ im df_x`).
See more: none printed; library lemma serving Schommer-Pries §1.4.
Catalogue: qt-def-double-fold-multijet-stratum. -/
theorem jet_mem_boardmanStratum_one_zero_iff (hdim : Module.finrank ℝ E = Module.finrank ℝ E')
    (f : C^∞⟮I, M; I', N⟯) (x : M) :
    jet I I' 2 f x ∈ boardmanStratum 1 0 ↔
      x ∈ criticalSet I I' f ∧ IsFoldPoint I I' hdim f x := by
  have hn : Module.finrank ℝ
      (LinearMap.range (differential one_le_two (jet I I' 2 f x) : E →ₗ[ℝ] E')) +
      Module.finrank ℝ (kernel one_le_two (jet I I' 2 f x)) = Module.finrank ℝ E :=
    LinearMap.finrank_range_add_finrank_ker _
  have hq : Module.finrank ℝ (Cokernel one_le_two (jet I I' 2 f x)) + Module.finrank ℝ
      (LinearMap.range (differential one_le_two (jet I I' 2 f x) : E →ₗ[ℝ] E')) =
      Module.finrank ℝ E' :=
    Submodule.finrank_quotient_add_finrank _
  have hHom : Module.finrank ℝ (kernel one_le_two (jet I I' 2 f x)) = 1 →
      Module.finrank ℝ (Cokernel one_le_two (jet I I' 2 f x)) = 1 →
      Module.finrank ℝ (kernel one_le_two (jet I I' 2 f x) →ₗ[ℝ]
        Cokernel one_le_two (jet I I' 2 f x)) = 1 := fun hK hL => by
    rw [Module.finrank_linearMap, hK, hL]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : Module.finrank ℝ
        (LinearMap.range (differential one_le_two (jet I I' 2 f x) : E →ₗ[ℝ] E')) + 1 =
        min (Module.finrank ℝ E) (Module.finrank ℝ E') := h1
    rw [hdim, min_self] at h1'
    have hK : Module.finrank ℝ (kernel one_le_two (jet I I' 2 f x)) = 1 := by omega
    have hL : Module.finrank ℝ (Cokernel one_le_two (jet I I' 2 f x)) = 1 := by omega
    have h2' : Module.finrank ℝ
        (LinearMap.range (intrinsicSecondDerivative le_rfl (jet I I' 2 f x))) + 0 =
        min (Module.finrank ℝ (kernel one_le_two (jet I I' 2 f x)))
          (Module.finrank ℝ (kernel one_le_two (jet I I' 2 f x) →ₗ[ℝ]
            Cokernel one_le_two (jet I I' 2 f x))) := h2
    rw [hK, hHom hK hL, min_self, Nat.add_zero] at h2'
    obtain ⟨v, hv0, hvspan⟩ := finrank_eq_one_iff'.1 hK
    refine ⟨fun hs => ?_, (f.contMDiff x).of_le ENat.LEInfty.out, (v : E),
      fun h => hv0 (Subtype.ext h), ?_, fun hmem => ?_⟩
    · have htop : LinearMap.range
          (differential one_le_two (jet I I' 2 f x) : E →ₗ[ℝ] E') = ⊤ :=
        LinearMap.range_eq_top.2 hs
      rw [htop, finrank_top] at h1'
      omega
    · change LinearMap.ker (differential one_le_two (jet I I' 2 f x) : E →ₗ[ℝ] E') = ℝ ∙ (v : E)
      apply le_antisymm
      · intro w hw
        obtain ⟨c, hc⟩ := hvspan ⟨w, hw⟩
        exact Submodule.mem_span_singleton.2 ⟨c, congrArg Subtype.val hc⟩
      · exact (Submodule.span_singleton_le_iff_mem _ _).2 v.2
    · have hzero : (Submodule.Quotient.mk (iteratedFDerivWithin ℝ 2
          (writtenInExtChartAt I I' x f) (Set.range I) (extChartAt I x x) ![(v : E), (v : E)]) :
          Cokernel one_le_two (jet I I' 2 f x)) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).2 hmem
      have hISD : intrinsicSecondDerivative le_rfl (jet I I' 2 f x) = 0 := by
        refine LinearMap.ext fun u => LinearMap.ext fun w => ?_
        obtain ⟨a, rfl⟩ := hvspan u
        obtain ⟨c, rfl⟩ := hvspan w
        have hvv : intrinsicSecondDerivative le_rfl (jet I I' 2 f x) v v = 0 := hzero
        simp [hvv]
      rw [hISD, LinearMap.range_zero, finrank_bot] at h2'
      omega
  · rintro ⟨-, -, v, hv0, hker, hD⟩
    have hker' : LinearMap.ker (differential one_le_two (jet I I' 2 f x) : E →ₗ[ℝ] E') =
        ℝ ∙ v := hker
    have hK : Module.finrank ℝ (kernel one_le_two (jet I I' 2 f x)) = 1 := by
      change Module.finrank ℝ
        (LinearMap.ker (differential one_le_two (jet I I' 2 f x) : E →ₗ[ℝ] E')) = 1
      rw [hker', finrank_span_singleton hv0]
    have h1' : Module.finrank ℝ
        (LinearMap.range (differential one_le_two (jet I I' 2 f x) : E →ₗ[ℝ] E')) + 1 =
        Module.finrank ℝ E' := by omega
    have hL : Module.finrank ℝ (Cokernel one_le_two (jet I I' 2 f x)) = 1 := by omega
    have hvK : v ∈ kernel one_le_two (jet I I' 2 f x) := by
      change v ∈ LinearMap.ker (differential one_le_two (jet I I' 2 f x) : E →ₗ[ℝ] E')
      rw [hker']
      exact Submodule.mem_span_singleton_self v
    refine ⟨?_, ?_⟩
    · change Module.finrank ℝ
          (LinearMap.range (differential one_le_two (jet I I' 2 f x) : E →ₗ[ℝ] E')) + 1 =
          min (Module.finrank ℝ E) (Module.finrank ℝ E')
      rw [hdim, min_self]
      exact h1'
    · change Module.finrank ℝ
          (LinearMap.range (intrinsicSecondDerivative le_rfl (jet I I' 2 f x))) + 0 =
          min (Module.finrank ℝ (kernel one_le_two (jet I I' 2 f x)))
            (Module.finrank ℝ (kernel one_le_two (jet I I' 2 f x) →ₗ[ℝ]
              Cokernel one_le_two (jet I I' 2 f x)))
      rw [hK, hHom hK hL, min_self, Nat.add_zero]
      have hle := Submodule.finrank_le
        (LinearMap.range (intrinsicSecondDerivative le_rfl (jet I I' 2 f x)))
      rw [hHom hK hL] at hle
      have hne : LinearMap.range (intrinsicSecondDerivative le_rfl (jet I I' 2 f x)) ≠ ⊥ := by
        intro h
        have hm := LinearMap.mem_range_self
          (intrinsicSecondDerivative le_rfl (jet I I' 2 f x)) ⟨v, hvK⟩
        rw [h] at hm
        have h00 := LinearMap.congr_fun ((Submodule.mem_bot ℝ).1 hm) ⟨v, hvK⟩
        rw [LinearMap.zero_apply] at h00
        have hmk : (Submodule.Quotient.mk (iteratedFDerivWithin ℝ 2
            (writtenInExtChartAt I I' x f) (Set.range I) (extChartAt I x x) ![v, v]) :
            Cokernel one_le_two (jet I I' 2 f x)) = 0 := h00
        exact hD ((Submodule.Quotient.mk_eq_zero _).1 hmk)
      have := mt Submodule.finrank_eq_zero.1 hne
      omega

/-- For a smooth `f : M → N` with `finrank E = finrank E'`, the multijets of `f` in the part `b`
of `Manifold.doubleFoldStratum` are those at the pairs of distinct fold points of `f` with one
image at which the images of the two differentials coincide (`b = true`) or differ
(`b = false`).
See more: none printed; library lemma serving Schommer-Pries §1.4.
Catalogue: qt-def-double-fold-multijet-stratum. -/
theorem multijet_preimage_doubleFoldStratum (hdim : Module.finrank ℝ E = Module.finrank ℝ E')
    (f : C^∞⟮I, M; I', N⟯) (b : Bool) :
    multijet I I' (fun _ : Fin 2 => 2) f ⁻¹' doubleFoldStratum I I' b =
      {x : Fin 2 ↪ M | (∀ i, x i ∈ criticalSet I I' f ∧ IsFoldPoint I I' hdim f (x i)) ∧
        f (x 0) = f (x 1) ∧
        (LinearMap.range (mfderiv I I' f (x 0) : E →L[ℝ] E').toLinearMap =
          LinearMap.range (mfderiv I I' f (x 1) : E →L[ℝ] E').toLinearMap ↔ b = true)} := by
  ext x
  have hc : multijet I I' (fun _ : Fin 2 => 2) f x ∈
      MultijetSpace.coincidenceLocus I I' M N (fun _ : Fin 2 => 2) ↔ f (x 0) = f (x 1) := by
    constructor
    · intro h
      exact h 0 1
    · intro h i j
      have key : ∀ k : Fin 2, f (x k) = f (x 0) := Fin.forall_fin_two.2 ⟨rfl, h.symm⟩
      exact (key i).trans (key j).symm
  constructor
  · rintro ⟨hS, hco, hb⟩
    exact ⟨fun i => (jet_mem_boardmanStratum_one_zero_iff hdim f (x i)).1 (hS i), hc.1 hco, hb⟩
  · rintro ⟨hF, hco, hb⟩
    exact ⟨fun i => (jet_mem_boardmanStratum_one_zero_iff hdim f (x i)).2 (hF i), hc.2 hco, hb⟩

end DoubleFoldAgreement
