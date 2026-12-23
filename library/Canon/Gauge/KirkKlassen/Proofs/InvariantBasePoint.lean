/-
The Chern–Simons invariant of a representation under change of base point, and of the trivial
representation.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Gauge.ChernSimons.TrivialConnection
import Canon.Gauge.KirkKlassen.Proofs.Invariant
import Canon.Lemmas.Gauge.SeifertLeadingTerm.Classification

/-!
# Base points and the trivial representation

* `Gauge.IsChernSimonsInvariant.of_path`: an invariant of a representation stays one when the base
  point moves along a path.
* `Gauge.IsTransport.isChernSimonsInvariant`: the class of the functional of a flat connection is
  an invariant of its holonomy.
* `Gauge.isChernSimonsInvariant_one_zero`: the trivial representation of a manifold has the
  invariant zero.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator

open Matrix (specialUnitaryGroup)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

universe u

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {A : Connection I M (specialUnitaryGroup (Fin 2) ℂ)}
  {τ : PathTransport M (specialUnitaryGroup (Fin 2) ℂ)}

/-- The class of the functional of a flat connection is an invariant of its holonomy. -/
theorem IsTransport.isChernSimonsInvariant [I.Boundaryless] (hA : A.IsFlat) (hτ : IsTransport A τ)
    (o : Manifold.Orientation I M) {x₀ : M}
    {ρ : FundamentalGroup M x₀ →* specialUnitaryGroup (Fin 2) ℂ}
    (g : specialUnitaryGroup (Fin 2) ℂ)
    (hρ : τ.holonomyHom x₀ = (MulAut.conj g).toMonoidHom.comp ρ) :
    IsChernSimonsInvariant o ρ (((chernSimons o A).re : ℝ) : AddCircle (1 : ℝ)) :=
  ⟨A, g, hA, hρ ▸ hτ.hasHolonomy hA x₀, rfl⟩

/-- **Change of base point.**  An invariant of `ρ` precomposed with the change of base point along
a path is an invariant of `ρ`, and conversely. -/
theorem IsChernSimonsInvariant.of_path [I.Boundaryless] {o : Manifold.Orientation I M} {x₀ x₁ : M}
    (γ : Path x₀ x₁) (ρ : FundamentalGroup M x₁ →* specialUnitaryGroup (Fin 2) ℂ)
    {c : AddCircle (1 : ℝ)}
    (h : IsChernSimonsInvariant o
      (ρ.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).toMonoidHom) c) :
    IsChernSimonsInvariant o ρ c := by
  obtain ⟨A, g, hA, hg, rfl⟩ := h
  obtain ⟨τ, hτ⟩ := exists_isTransport A hA
  have hx := hτ.holonomyHom_eq_of_hasHolonomy hA hg
  refine hτ.isChernSimonsInvariant hA o ((τ.toFun γ)⁻¹ * g) (MonoidHom.ext fun b => ?_)
  obtain ⟨a, rfl⟩ := (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).surjective b
  have ha : τ.holonomyHom x₁ (FundamentalGroup.fundamentalGroupMulEquivOfPath γ a) =
      (τ.toFun γ)⁻¹ * τ.holonomyHom x₀ a * τ.toFun γ := by
    induction a using Quotient.inductionOn with
    | _ p =>
      change (τ.toFun (γ.symm.trans (p.trans γ)))⁻¹ = _ * (τ.toFun p)⁻¹ * _
      rw [τ.map_trans, τ.map_trans, τ.toFun_symm]
      group
  rw [ha, hx]
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  group

/-- The trivial representation has the invariant zero. -/
theorem isChernSimonsInvariant_one_zero [I.Boundaryless] (o : Manifold.Orientation I M) (x₀ : M) :
    IsChernSimonsInvariant o
      (1 : FundamentalGroup M x₀ →* specialUnitaryGroup (Fin 2) ℂ) 0 := by
  set A := Connection.trivial I M (specialUnitaryGroup (Fin 2) ℂ)
  have hprim : IsPrimitiveOn A Set.univ fun _ => 1 :=
    ⟨fun x _ => contMDiffAt_const, fun x _ v => by
      rw [mfderiv_const]
      simp [A, Connection.trivial]⟩
  have hflat : A.IsFlat := isFlat_of_forall_exists_isPrimitiveOn fun x =>
    ⟨_, _, isOpen_univ, Set.mem_univ x, hprim⟩
  have hτ : IsTransport A (PathTransport.trivial M (specialUnitaryGroup (Fin 2) ℂ)) :=
    IsTransport.of_forall_exists fun x =>
      ⟨_, _, isOpen_univ, Set.mem_univ x, hprim, fun a b γ _ => by simp⟩
  have h := hτ.isChernSimonsInvariant hflat o (x₀ := x₀) (ρ := 1) 1 (MonoidHom.ext fun a => by
    induction a using Quotient.inductionOn with
    | _ p => exact (congrArg (·⁻¹) rfl).trans (by simp))
  have h0 : chernSimons o A = 0 := by
    have hf : chernSimons.form A = fun x => 0 :=
      funext (Connection.csFormOf_trivial (traceCLM 2) (2 / 3))
    unfold chernSimons
    rw [hf]
    unfold Manifold.integral
    split_ifs
    · exact mul_eq_zero_of_right _ (finsum_eq_zero_of_forall_eq_zero fun c =>
        MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun y _ => smul_zero _)
    · exact mul_zero _
  simpa [h0] using h

end Gauge
