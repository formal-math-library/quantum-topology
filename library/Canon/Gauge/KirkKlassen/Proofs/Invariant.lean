/-
Every `SU(2)`-representation of a closed three-manifold has exactly one Chern–Simons invariant.
-/
import Canon.Bridge.Proofs.Gauge.GaugeInvariance
import Canon.Gauge.ChernSimonsInvariantOfRepresentation
import Canon.Lemmas.Gauge.Holonomy.Existence
import Canon.Lemmas.Gauge.Holonomy.PathOrderedExp
import Canon.Lemmas.Gauge.Holonomy.Representation
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SmoothLoop

/-!
# The Chern–Simons invariant of an `SU(2)`-representation exists and is unique

A holonomy representation is given on smooth loops only; every class has one, so two flat
connections with conjugate holonomy representations have conjugate transports, are gauge
equivalent, and their functionals differ by an integer.

## Main results

* `Gauge.exists_contMDiffOn_homotopic`: every class of loops has a smooth loop.
* `Gauge.IsTransport.holonomyHom_eq_of_hasHolonomy`: the holonomy representation is that of the
  transport.
* `Gauge.existsUnique_isChernSimonsInvariant`: existence and uniqueness of the invariant.
-/

namespace Gauge

open scoped Manifold ContDiff Topology Matrix Matrix.Norms.L2Operator

open Set

open Matrix (specialUnitaryGroup)

set_option maxSynthPendingDepth 3

noncomputable section

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Every class of loops has a loop smooth on the unit interval.** -/
theorem exists_contMDiffOn_homotopic {x₀ : M} (γ : Path x₀ x₀) :
    ∃ δ : Path x₀ x₀, ContMDiffOn 𝓘(ℝ, ℝ) I ∞ δ.extend (Icc 0 1) ∧ δ.Homotopic γ := by
  obtain ⟨f, r, F, hf, hper, hr, hflat, hF1, hF0, hFf, hFx⟩ :=
    Canon.Skein.exists_smooth_loop_homotopy (I := I) γ
  have h0 : f 0 = x₀ := hflat 0 0 (by simpa using hr.le)
  have h1 : f 1 = x₀ := by simpa [h0] using hper 0
  let δ : Path x₀ x₀ := ⟨⟨fun t => f t, hf.continuous.comp continuous_subtype_val⟩, h0, h1⟩
  refine ⟨δ, hf.contMDiffOn.congr fun t ht => ?_, ?_⟩
  · rw [δ.extend_apply ht]
    rfl
  refine Path.Homotopic.symm ⟨{
    toFun := fun p => F ((p.1 : ℝ), (p.2 : ℝ))
    continuous_toFun := by fun_prop
    map_zero_left := fun t => ?_
    map_one_left := fun t => hFf _
    prop' := fun s t ht => ?_ }⟩
  · change F (((0 : unitInterval) : ℝ), (t : ℝ)) = γ t
    rw [Icc.coe_zero, hF0]
    rcases eq_or_lt_of_le t.2.2 with h | h
    · rw [show t = 1 from Subtype.ext h]
      simp
    · rw [Int.fract_eq_self.2 ⟨t.2.1, h⟩, γ.extend_extends']
  · rcases ht with rfl | rfl
    · change F ((s : ℝ), ((0 : unitInterval) : ℝ)) = γ 0
      rw [Icc.coe_zero, hFx, γ.source]
    · change F ((s : ℝ), ((1 : unitInterval) : ℝ)) = γ 1
      rw [Icc.coe_one, γ.target, ← zero_add (1 : ℝ), hF1, hFx]

variable [FiniteDimensional ℝ E] [I.Boundaryless]
  {A : Connection I M (specialUnitaryGroup (Fin 2) ℂ)}
  {τ : PathTransport M (specialUnitaryGroup (Fin 2) ℂ)}

/-- The holonomy representation of a flat connection is the one of its transport. -/
theorem IsTransport.holonomyHom_eq_of_hasHolonomy (hA : A.IsFlat) (hτ : IsTransport A τ) {x₀ : M}
    {ρ : FundamentalGroup M x₀ →* specialUnitaryGroup (Fin 2) ℂ} (hρ : A.HasHolonomy x₀ ρ) :
    τ.holonomyHom x₀ = ρ := by
  refine MonoidHom.ext fun c => inv_injective ?_
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath c)
  obtain ⟨δ, hδ, hδγ⟩ := exists_contMDiffOn_homotopic (I := I) γ
  rw [← Path.Homotopic.Quotient.eq.2 hδγ, ← map_inv, ← map_inv]
  exact Subtype.ext ((hτ.hasHolonomy hA x₀ δ hδ).unique (hρ δ hδ))

variable {N : Type u} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

/-- Two flat connections on a closed oriented three-manifold with conjugate holonomy
representations have Chern–Simons functionals that differ by an integer. -/
theorem exists_int_chernSimons_of_hasHolonomy_conj (o : Manifold.Orientation (𝓡 3) N)
    {A A' : Connection (𝓡 3) N (specialUnitaryGroup (Fin 2) ℂ)} (hA : A.IsFlat) (hA' : A'.IsFlat)
    {x₀ : N} {ρ : FundamentalGroup N x₀ →* specialUnitaryGroup (Fin 2) ℂ}
    {g g' : specialUnitaryGroup (Fin 2) ℂ}
    (hρ : A.HasHolonomy x₀ ((MulAut.conj g).toMonoidHom.comp ρ))
    (hρ' : A'.HasHolonomy x₀ ((MulAut.conj g').toMonoidHom.comp ρ)) :
    ∃ d : ℤ, chernSimons o A' = chernSimons o A + d := by
  have : PathConnectedSpace N := pathConnectedSpace_of_boundaryless (I := 𝓡 3)
  obtain ⟨τ, hτ⟩ := exists_isTransport A hA
  obtain ⟨τ', hτ'⟩ := exists_isTransport A' hA'
  refine GaugeEquivalent.exists_int_chernSimons ((hτ.gaugeEquivalent_iff hA hA' hτ' x₀).2
    ⟨g * g'⁻¹, fun c => ?_⟩) le_rfl o
  rw [hτ.holonomyHom_eq_of_hasHolonomy hA hρ, hτ'.holonomyHom_eq_of_hasHolonomy hA' hρ']
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  group

/-- **The Chern–Simons invariant of a representation exists and is unique.** -/
theorem existsUnique_isChernSimonsInvariant (o : Manifold.Orientation (𝓡 3) N) {x₀ : N}
    (ρ : FundamentalGroup N x₀ →* specialUnitaryGroup (Fin 2) ℂ) :
    ∃! c, IsChernSimonsInvariant o ρ c := by
  obtain ⟨A, τ, hA, hτ, hρ⟩ := exists_isFlat_holonomyHom_eq (I := 𝓡 3) (by simp) x₀ ρ
  refine ⟨_, ⟨A, 1, hA, ?_, rfl⟩, ?_⟩
  · rw [show (MulAut.conj (1 : specialUnitaryGroup (Fin 2) ℂ)).toMonoidHom.comp ρ = ρ from
      MonoidHom.ext fun c => by simp, ← hρ]
    exact hτ.hasHolonomy hA x₀
  · rintro c ⟨A', g, hA', hg, rfl⟩
    obtain ⟨d, hd⟩ := exists_int_chernSimons_of_hasHolonomy_conj o hA hA' (g := 1) (by
      rw [show (MulAut.conj (1 : specialUnitaryGroup (Fin 2) ℂ)).toMonoidHom.comp ρ = ρ from
        MonoidHom.ext fun c => by simp, ← hρ]
      exact hτ.hasHolonomy hA x₀) hg
    rw [hd, Complex.add_re, AddCircle.coe_add, Complex.intCast_re]
    simp

end

end Gauge
