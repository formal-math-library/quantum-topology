/-
Complex frames of a complexified vector bundle from trivialisations of its real vectors.
-/
import Canon.Lemmas.ComparisonTheorems.FramingNumber.ComplexifiedMap

/-!
# Frames of a complexified vector bundle

A real linear map `λ` of a real vector space `T` to `ℂⁿ` whose complex-linear extension is an
isomorphism is given by its inverse `g`, a complex frame of `T ⊗ ℂ` with `g (λ v) = v ⊗ 1`.  For a
family of such maps of the fibres of a real vector bundle that is continuous on the real vectors,
the frames are continuous.

## Main result

* `ComparisonTheorems.FramingNumber.continuousAt_complexFrame`: the frames are continuous.
-/

open Bundle Module Set Topology

noncomputable section

namespace ComparisonTheorems.FramingNumber

attribute [local instance] ringHomIsometric_algebraMap finiteDimensional_complexified

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {E : X → Type} [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  [VectorBundle ℝ F E] [∀ b, ContinuousSMul ℝ (E b)] {Z : Type} [TopologicalSpace Z]

/-- **Frames of the complexification are continuous** when the coordinates of the real vectors
are. -/
theorem continuousAt_complexFrame {n : ℕ} {h : Z → X} {z₀ : Z} (hh : ContinuousAt h z₀)
    {l : ∀ z, E (h z) → Fin n → ℂ}
    (hl : ∀ v : ∀ z, E (h z), ContinuousAt (fun z => (⟨h z, v z⟩ : TotalSpace F E)) z₀ →
      ContinuousAt (fun z => l z (v z)) z₀)
    {g : ∀ z, (Fin n → ℂ) ≃ₗ[ℂ] Complexified (E (h z))} (hg : ∀ z v, g z (l z v) = realVector v)
    {c : Z → Fin n → ℂ} (hc : ContinuousAt c z₀) :
    ContinuousAt (fun z => (⟨h z, g z (c z)⟩ :
      TotalSpace (Complexified F) fun b => Complexified (E b))) z₀ := by
  let t := trivializationAt F E (h z₀)
  have ht : h z₀ ∈ t.baseSet := mem_baseSet_trivializationAt F E (h z₀)
  let b := finBasis ℝ F
  -- the constant vectors of the trivialisation
  let e : Fin (finrank ℝ F) → ∀ z, E (h z) := fun j z => t.symm (h z) (b j)
  have he : ∀ j, ContinuousAt (fun z => (⟨h z, e j z⟩ : TotalSpace F E)) z₀ := fun j =>
    ContinuousAt.comp (f := fun z => (h z, b j)) (x := z₀)
      (t.continuousOn_symm.continuousAt ((t.open_baseSet.prod isOpen_univ).mem_nhds
        ⟨ht, mem_univ (b j)⟩)) (hh.prodMk continuousAt_const)
  let N : Z → (Fin (finrank ℝ F) → ℂ) →L[ℂ] (Fin n → ℂ) := fun z =>
    LinearMap.toContinuousLinearMap (Fintype.linearCombination ℂ fun j => l z (e j z))
  have hN' : ∀ z a, N z a = ∑ j, a j • l z (e j z) := fun z a => rfl
  have hN : ContinuousAt N z₀ := continuousAt_clm_apply.2 fun a => by
    simp only [hN']
    exact tendsto_finsetSum _ fun j _ => (hl _ (he j)).const_smul (a j)
  have hgN : ∀ z a, g z (N z a) = ∑ j, a j • realVector (e j z) := fun z a => by
    rw [hN', map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hg]
  -- at the given point they are a frame
  obtain ⟨r, hr⟩ := exists_complexifiedEquiv (t.continuousLinearEquivAt ℝ (h z₀) ht)
    (b.map (t.linearEquivAt ℝ (h z₀) ht).symm)
  have hz₀ : N z₀ = ((r.trans (g z₀).symm).toContinuousLinearEquiv :
      (Fin (finrank ℝ F) → ℂ) →L[ℂ] (Fin n → ℂ)) := ContinuousLinearMap.ext fun a => by
    refine (g z₀).injective ((hgN z₀ a).trans ?_)
    change _ = g z₀ ((g z₀).symm (r a))
    rw [LinearEquiv.apply_symm_apply, hr]
    rfl
  have hinv : ContinuousAt (fun z => (N z).inverse) z₀ := by
    refine ContinuousAt.comp (g := ContinuousLinearMap.inverse) ?_ hN
    rw [hz₀]
    exact (contDiffAt_map_inverse (n := 0) _).continuousAt
  have hsum : ContinuousAt (fun z => (⟨h z, ∑ j, (N z).inverse (c z) j • realVector (e j z)⟩ :
      TotalSpace (Complexified F) fun b => Complexified (E b))) z₀ := by
    have h1 : ∀ j, ContinuousAt (fun z => (N z).inverse (c z) j) z₀ := fun j =>
      (continuous_apply j).continuousAt.comp (hinv.clm_apply hc)
    exact continuousAt_sum_smul hh h1 fun j => continuousAt_realVector (he j)
  refine hsum.congr ?_
  have hmem : ∀ᶠ z in 𝓝 z₀, N z ∈ range
      ((↑) : ((Fin (finrank ℝ F) → ℂ) ≃L[ℂ] (Fin n → ℂ)) → _ →L[ℂ] _) := by
    refine hN ?_
    rw [hz₀]
    exact ContinuousLinearEquiv.nhds _
  filter_upwards [hmem] with z ⟨φ, hφ⟩
  refine congrArg (TotalSpace.mk (h z)) ((hgN z _).symm.trans (congrArg (g z) ?_))
  rw [← hφ, ContinuousLinearMap.inverse_equiv]
  exact φ.apply_symm_apply (c z)

end ComparisonTheorems.FramingNumber
