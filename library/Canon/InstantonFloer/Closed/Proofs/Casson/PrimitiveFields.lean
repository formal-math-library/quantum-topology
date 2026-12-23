/-
Global fields from primitives in families.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.CutSpaces
import Canon.InstantonFloer.Closed.Proofs.Casson.FamilyPrimitive
import Canon.InstantonFloer.Closed.Proofs.Casson.FieldExtend

/-!
# Fields from primitives in families

A continuous linear family of forms which are covariant derivatives on a connected open set gives
a linear family of global functions whose covariant derivatives are these forms on a closed
subset, with given values at a point, jointly continuous with their covariant derivatives.  The
gap and the parallel extensions of the cut complex are such families.

## Main results

* `FarTopology.InstantonClosed.Casson.exists_primitiveFields`: the fields.
-/

open Set Filter Topology InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FarTopology.InstantonClosed.Casson

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {Q : Type*} [TopologicalSpace Q]

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Values continuous in each component are continuous. -/
theorem continuous_value_of_toPair {v : Q → PairFields e}
    (h₀ : Continuous fun q : Q × M => (toPair (v q.1)).1 q.2)
    (h₁ : ∀ a, Continuous fun q : Q × M => (toPair (v q.1)).2 a q.2) :
    Continuous fun q : Q × M => v q.1 q.2 := by
  refine continuous_induced_rng.2 ?_
  have h : ∀ k : Fin 4, Continuous fun q : Q × M => (v q.1 q.2).1 k :=
    Fin.cases h₀ fun a => h₁ a
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi h)

variable [T2Space M] {F : Type*} [AddCommGroup F] [Module ℝ F]

variable (e) in
/-- **Fields from primitives in families.**  If the forms of a linear family have primitives with
given values at a point on a connected open set, a linear family of global functions has these
values and, on a closed subset, these forms as covariant derivatives; it is continuous in
parameter and point together with its covariant derivative. -/
theorem exists_primitiveFields {O K : Set M} (hO : IsOpen O) (hOc : IsPreconnected O)
    (hK : IsClosed K) (hKO : K ⊆ O) {A : Q → Form M} (hA : ∀ q, IsConnection (A q))
    (hAc : ∀ a, Continuous fun p : Q × M => A p.1 a p.2) {b : Q → F →ₗ[ℝ] formFields e}
    (hbc : ∀ f, ContinuousOn (fun p : Q × M => (b p.1 f).1 p.2) (univ ×ˢ O)) {x₀ : M}
    (hx₀ : x₀ ∈ K) {η : Q → F →ₗ[ℝ] ℍ[ℝ]} (hη : ∀ f, Continuous fun q => η q f)
    (hex : ∀ q f, ∃ ψ, ψ x₀ = η q f ∧ IsPrimitiveOn e (A q) (toPair (b q f).1).2 O ψ) :
    ∃ γ : Q → F →ₗ[ℝ] functionFields e,
      (∀ q f, (toPair (γ q f).1).1 x₀ = η q f) ∧
      (∀ q f, ∀ x ∈ K, (gaugeEnd (hA q) (γ q f)).1 x = (b q f).1 x) ∧
      (∀ f, Continuous fun p : Q × M => (γ p.1 f).1 p.2) ∧
      ∀ f, Continuous fun p : Q × M => (gaugeEnd (hA p.1) (γ p.1 f)).1 p.2 := by
  let b' : Q → F →ₗ[ℝ] Form M := fun q =>
    LinearMap.snd ℝ (M → ℍ[ℝ]) (Form M) ∘ₗ toPair ∘ₗ (formFields e).subtype ∘ₗ b q
  have hb' : ∀ f a, ContinuousOn (fun p : Q × M => b' p.1 f a p.2) (univ ×ˢ O) := fun f a =>
    ((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℍ[ℝ]) a.succ).comp continuous_subtype_val
      ).comp_continuousOn (hbc f)
  obtain ⟨ψ, hψ⟩ := exists_primitive_family hO hOc hA (fun a => (hAc a).continuousOn) hb'
    (hKO hx₀) hη hex
  obtain ⟨E, hEq, hEc, -, hEd⟩ := exists_extend_functions e hK hO hKO ψ
    (fun q f y hy => ((hψ f).2.1 q y hy).1.contMDiffWithinAt)
    (fun q f y hy => ((hψ f).2.1 q y hy).2.1) fun f => (hψ f).2.2.1
  have hnear : ∀ q f, ∀ x ∈ K, ∀ᶠ y in 𝓝 x, (toPair (E q f).1).1 y = ψ q f y := fun q f x hx =>
    eventually_nhdsSet_iff_forall.1 (hEq q f) x hx
  refine ⟨E, fun q f => (hnear q f x₀ hx₀).self_of_nhds.trans ((hψ f).1 q),
    fun q f x hx => ?_, fun f => ?_, fun f => ?_⟩
  · refine Subtype.ext (WithLp.ofLp_injective 2 (funext (Fin.cases ?_ fun a => ?_)))
    · show (toPair (gaugeEnd (hA q) (E q f)).1).1 x = (toPair (b q f).1).1 x
      rw [mem_formFields.1 (gaugeEnd (hA q) (E q f)).2, mem_formFields.1 (b q f).2]
    · show (toPair (gaugeEnd (hA q) (E q f)).1).2 a x = (toPair (b q f).1).2 a x
      rw [toPair_gaugeEnd, show (toPair (b q f).1).2 a x = b' q f a x from rfl,
        ← ((hψ f).2.1 q x (hKO hx)).2.2 a]
      simp only [covDeriv, deriv_congr_germ e a (hnear q f x hx),
        (hnear q f x hx).self_of_nhds]
  · refine continuous_value_of_toPair (v := fun q => (E q f).1) (hEc f) fun a => ?_
    simp only [mem_functionFields.1 (E _ f).2]
    exact continuous_const
  · refine continuous_value_of_toPair (v := fun q => (gaugeEnd (hA q) (E q f)).1) ?_ fun a => ?_
    · simp only [mem_formFields.1 (gaugeEnd (hA _) (E _ f)).2]
      exact continuous_const
    · simp only [toPair_gaugeEnd, covDeriv, Ring.lie_def]
      exact (hEd a f ((hψ f).2.2.2 a)).add (((hAc a).mul (hEc f)).sub ((hEc f).mul (hAc a)))

end FarTopology.InstantonClosed.Casson

end
