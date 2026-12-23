/-
Small perturbations with solutions that have a term in the skein-valued count.
-/
import Canon.Lemmas.BareCurves.Chain.Generic
import Canon.Lemmas.BareCurves.Chain.Round
import Canon.Lemmas.BareCurves.Static.Existence

/-!
# Perturbations with good solutions

## Main result

* `BareCurves.exists_forall_isGood`: there are small perturbations whose solutions are clean,
  regular and transverse to a given four-chain.
-/

open AlgebraicTopology Manifold Set SkeinCount
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ChartedSpace E X]
  [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
  {o : Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop}
  {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X} {V : Type} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V] {w : X → V}

/-- **Small perturbations with good solutions**: for the curves of confined classes there are small
perturbations whose solutions are clean, regular and transverse to a given four-chain.  They change
`J` near the curves only. -/
theorem exists_forall_isGood (hcl : IsSpinTest closes) (hσ : σ.IsTamed J)
    (hi : σ.IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i))
    {Ω : ∀ x : X, TangentSpace 𝓘(ℝ, E) x [⋀^Fin 3]→L[ℝ] ℂ} (hΩ : IsRealVolumeForm J i Ω)
    (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w) {K : Set X} (hK : IsCompact K)
    {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {n : ℤ} {a ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (hA : IsConfined σ J 𝒜 n K a ε₀) {K' : Set X} (hK' : IsClosed K')
    (hKK : K ⊆ interior K') {v : ∀ m : M, TangentSpace (𝓡 3) m} (C : FourChain J i o v) {ε : ℝ}
    (hε : 0 < ε) : ∃ Λ : StaticFamily σ J (range i), Λ.IsSmall ε ∧
      (∃ C' ⊆ K', IsClosed C' ∧ Disjoint C' (range i) ∧
        ∀ u k p, ∀ x ∉ C', Λ.branch () u k p x = J x) ∧
      ∀ u ∈ Λ.solutions 𝒜 n (), IsGood closes C Λ () u := by
  have hC := C.isFourChain
  have hJ := hC.isAlmostComplexStructure
  obtain ⟨ε₂, hε₂, h₂⟩ := exists_forall_of_isGeneric hcl hJ hσ hi hc hΩ hK hε₀ hA hw
    (isGeneric_isTransverse hC.contMDiff_field C) isOpen_interior hKK hε
  obtain ⟨ε₁, hε₁, h₁⟩ := exists_forall_of_isGeneric hcl hJ hσ hi hc hΩ hK hε₀ hA hw
    (isGeneric_isAcross hC.contMDiff_field hC.field_ne_zero) isOpen_interior hKK hε₂
  obtain ⟨Λ, hΛ, ⟨K₀, hK₀, -, hΛK⟩, h⟩ := exists_isRegularNear hcl hJ hσ hi hc hΩ hw hK hε₀ hA
    isOpen_interior (fun u hu hn hcl p => ⟨p, mem_connectedComponent, hKK ((hA u _
      (fun p => isWithin_self hσ _ _ _) hu hn hcl).1 p)⟩) hε₁
  obtain ⟨Λ₁, hΛ₁, hK₁, h₁⟩ := h₁ Λ hΛ (fun t u k p x hx => hΛK t u k p x fun h => hx (hK₀ h))
    fun u hu => ⟨(h u hu).1, (h u hu).2, trivial⟩
  obtain ⟨Λ₂, hΛ₂, hK₂, h₂⟩ := h₂ Λ₁ hΛ₁ hK₁ h₁
  obtain ⟨C', hC', hCi, hΛC⟩ := Λ₂.exists_support
  refine ⟨Λ₂, hΛ₂, ⟨C' ∩ K', inter_subset_right, hC'.inter hK', hCi.mono_left inter_subset_left,
    fun u k p x hx => ?_⟩, fun u hu =>
      ⟨(h₂ u hu).1, (h₂ u hu).2.2, (h₂ u hu).2.1.exists_hasWeight hu.1⟩⟩
  exact (not_and_or.1 hx).elim (hΛC () u k p x) fun h => hK₂ () u k p x (mt (interior_subset ·) h)

end BareCurves
