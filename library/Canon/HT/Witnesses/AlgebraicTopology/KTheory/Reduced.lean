import Canon.AlgebraicTopology.KTheory.Reduced
import Canon.AlgebraicTopology.KTheory.Reduced.Sanity

open Bundle Bundle.ComplexVectorBundle Topology TensorProduct

namespace HT.Witnesses.AlgebraicTopology.KTheory.Reduced

variable {X : Type} [TopologicalSpace X]

/-- Over a discrete base, a map out of a total space is continuous once it is continuous on each
fibre, read through any linear identification of the fibre with a finite-dimensional space. -/
theorem continuous_of_fibre [DiscreteTopology X] (ξ : ComplexVectorBundle X) {Z : Type*}
    [TopologicalSpace Z] (f : TotalSpace ℂ ξ.E → Z)
    (hf : ∀ (x : X) (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
      (L : ξ.E x ≃ₗ[ℂ] F), Continuous fun w => f ⟨x, L.symm w⟩) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨F, _, _, _, U, φ, ψ, -, hx, h₁, h₂, c, -⟩ := ξ.locallyTrivial p.proj
  let L : ξ.E p.proj ≃ₗ[ℂ] F := LinearEquiv.ofLinearMap (φ p.proj) (ψ p.proj)
    (LinearMap.ext (h₂ p.proj hx)) (LinearMap.ext (h₁ p.proj hx))
  have hS : IsOpen (TotalSpace.proj ⁻¹' {p.proj} : Set (TotalSpace ℂ ξ.E)) :=
    (isOpen_discrete _).preimage ξ.continuous_proj
  have hsub : (TotalSpace.proj ⁻¹' {p.proj} : Set (TotalSpace ℂ ξ.E)) ⊆
      TotalSpace.proj ⁻¹' U := fun q hq => by
    rw [Set.mem_preimage, Set.mem_singleton_iff.1 hq]; exact hx
  have hc : ContinuousOn (fun q : TotalSpace ℂ ξ.E => (fun w => f ⟨p.proj, L.symm w⟩)
      (φ q.proj q.snd)) (TotalSpace.proj ⁻¹' {p.proj}) :=
    (hf p.proj F L).comp_continuousOn (continuous_snd.comp_continuousOn (c.mono hsub))
  refine (hc.congr fun q hq => ?_).continuousAt (hS.mem_nhds rfl)
  obtain ⟨y, v⟩ := q
  obtain rfl : y = p.proj := hq
  show f ⟨p.proj, v⟩ = f ⟨p.proj, ψ p.proj (φ p.proj v)⟩
  rw [h₁ _ hx v]

/-- A map into a single fibre of a total space is continuous once it is continuous read through
every linear identification of the fibre with a finite-dimensional space. -/
theorem continuous_into_fibre (η : ComplexVectorBundle X) (x : X) {Z : Type*}
    [TopologicalSpace Z] (g : Z → η.E x)
    (hg : ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
      (L : η.E x ≃ₗ[ℂ] F), Continuous fun z => L (g z)) :
    Continuous fun z => (⟨x, g z⟩ : TotalSpace ℂ η.E) := by
  obtain ⟨F, _, _, _, U, φ, ψ, -, hx, h₁, h₂, -, c'⟩ := η.locallyTrivial x
  let L : η.E x ≃ₗ[ℂ] F := LinearEquiv.ofLinearMap (φ x) (ψ x)
    (LinearMap.ext (h₂ x hx)) (LinearMap.ext (h₁ x hx))
  refine (c'.comp_continuous (continuous_const.prodMk (hg F L)) fun _ => ⟨hx, trivial⟩).congr
    fun z => ?_
  show (⟨x, ψ x (φ x (g z))⟩ : TotalSpace ℂ η.E) = ⟨x, g z⟩
  rw [h₁ x hx]

/-- Over a discrete base, bundles with the same rank at every point are isomorphic. -/
theorem isomorphic_of_finrank_eq [DiscreteTopology X] (ξ η : ComplexVectorBundle X)
    (h : ∀ x, Module.finrank ℂ (ξ.E x) = Module.finrank ℂ (η.E x)) : ξ.Isomorphic η := by
  have := ReducedKTheorySanity.finite_fibre ξ
  have := ReducedKTheorySanity.finite_fibre η
  let e : ∀ x, ξ.E x ≃ₗ[ℂ] η.E x := fun x => LinearEquiv.ofFinrankEq _ _ (h x)
  refine ⟨e, ?_, ?_⟩
  · refine continuous_of_fibre ξ _ fun x F _ _ _ L => continuous_into_fibre η x _
      fun F' _ _ _ L' => ?_
    exact (L'.toLinearMap ∘ₗ (e x).toLinearMap ∘ₗ
      L.symm.toLinearMap).continuous_of_finiteDimensional
  · refine continuous_of_fibre η _ fun x F _ _ _ L => continuous_into_fibre ξ x _
      fun F' _ _ _ L' => ?_
    exact (L'.toLinearMap ∘ₗ (e x).symm.toLinearMap ∘ₗ
      L.symm.toLinearMap).continuous_of_finiteDimensional

/-- Over a discrete base, subspaces `V x` of a fixed finite-dimensional `W` form a complex vector
bundle, its total space topologised as a subspace of `X × W`. -/
noncomputable def ofSubspaces [DiscreteTopology X] (W : Type) [NormedAddCommGroup W]
    [NormedSpace ℂ W] [FiniteDimensional ℂ W] (V : X → Submodule ℂ W) : ComplexVectorBundle X :=
  letI : TopologicalSpace (TotalSpace ℂ fun x => V x) :=
    TopologicalSpace.induced (fun p => (p.proj, (p.snd : W))) inferInstance
  have hc : IsInducing fun p : TotalSpace ℂ (fun x => V x) => (p.proj, (p.snd : W)) :=
    IsInducing.induced _
  { E := fun x => V x
    continuous_proj := continuous_fst.comp hc.continuous
    locallyTrivial := fun x => by
      have P : ∀ y, ∃ C : Submodule ℂ W, IsCompl (V y) C := fun y => Submodule.exists_isCompl _
      let π' : ∀ y, W →ₗ[ℂ] V y := fun y =>
        Submodule.projectionOnto (V y) _ (P y).choose_spec
      have hπ : ∀ y (v : V y), π' y v = v := fun y v => by simp [π']
      refine ⟨V x, inferInstance, inferInstance, inferInstance, {x},
        fun y => π' x ∘ₗ (V y).subtype, fun y => π' y ∘ₗ (V x).subtype, isOpen_discrete _, rfl,
        ?_, ?_, ?_, ?_⟩
      · rintro y hy v
        obtain rfl : y = x := hy
        simp only [LinearMap.comp_apply, Submodule.subtype_apply, hπ]
      · rintro y hy w
        obtain rfl : y = x := hy
        simp only [LinearMap.comp_apply, Submodule.subtype_apply, hπ]
      · exact ((continuous_fst.comp hc.continuous).prodMk
          ((π' x).continuous_of_finiteDimensional.comp
            (continuous_snd.comp hc.continuous))).continuousOn
      · refine hc.continuousOn_iff.2 (ContinuousOn.congr (f := fun q : X × V x => (q.1, (q.2 : W)))
          (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousOn ?_)
        rintro ⟨y, w⟩ ⟨hy, -⟩
        obtain rfl : y = x := hy
        show (y, ((π' y (w : W) : V y) : W)) = (y, (w : W))
        rw [hπ] }

section Tensor

variable [Fintype X] [DecidableEq X] [DiscreteTopology X]

/-- The rank `rank ξ_x · rank η_x` of `ξ ⊗ η` at `x`. -/
noncomputable def tensorRank (ξ η : ComplexVectorBundle X) (x : X) : ℕ :=
  Module.finrank ℂ (ξ.E x) * Module.finrank ℂ (η.E x)

/-- The ambient space `∏ₓ ℂ^{rank ξ_x · rank η_x}` of the fibres of `ξ ⊗ η`. -/
abbrev TensorModel (ξ η : ComplexVectorBundle X) : Type :=
  ∀ x, Fin (tensorRank ξ η x) → ℂ

/-- The fibre of `ξ ⊗ η` over `x`: the `x`-th summand of `TensorModel ξ η`. -/
noncomputable def tensorFibre (ξ η : ComplexVectorBundle X) (x : X) :
    Submodule ℂ (TensorModel ξ η) :=
  LinearMap.range (LinearMap.single ℂ (fun x => Fin (tensorRank ξ η x) → ℂ) x)

/-- The tensor product bundle `ξ ⊗ η` over a finite discrete space. -/
noncomputable def tensor (ξ η : ComplexVectorBundle X) : ComplexVectorBundle X :=
  ofSubspaces (TensorModel ξ η) (tensorFibre ξ η)

omit [Fintype X] [DiscreteTopology X] in
/-- The `x`-th summand of `TensorModel ξ η` has dimension `rank ξ_x · rank η_x`. -/
theorem finrank_tensorFibre (ξ η : ComplexVectorBundle X) (x : X) :
    Module.finrank ℂ (tensorFibre ξ η x) = tensorRank ξ η x := by
  rw [tensorFibre, LinearMap.finrank_range_of_inj
    (f := LinearMap.single ℂ (fun x => Fin (tensorRank ξ η x) → ℂ) x)
    fun _ _ h => Pi.single_injective x h,
    Module.finrank_fin_fun]

/-- The rank of `ξ ⊗ η` is the product of the ranks. -/
theorem finrank_tensor (ξ η : ComplexVectorBundle X) (x : X) :
    Module.finrank ℂ ((tensor ξ η).E x) =
      Module.finrank ℂ (ξ.E x) * Module.finrank ℂ (η.E x) :=
  finrank_tensorFibre ξ η x

/-- The fibre of `ξ ⊗ η` over `x` is `ξ_x ⊗ η_x`. -/
noncomputable def fiberEquiv (ξ η : ComplexVectorBundle X) (x : X) :
    (tensor ξ η).E x ≃ₗ[ℂ] ξ.E x ⊗[ℂ] η.E x :=
  haveI := ReducedKTheorySanity.finite_fibre ξ x
  haveI := ReducedKTheorySanity.finite_fibre η x
  haveI := ReducedKTheorySanity.finite_fibre (tensor ξ η) x
  LinearEquiv.ofFinrankEq _ _ (by rw [finrank_tensor, Module.finrank_tensorProduct])

/-- `(v, w) ↦ v ⊗ w` is continuous from `ξ ⊕ η` to `ξ ⊗ η`. -/
theorem continuous_tmul (ξ η : ComplexVectorBundle X) :
    Continuous fun p : TotalSpace ℂ (fun x => ξ.E x × η.E x) =>
      (⟨p.proj, (fiberEquiv ξ η p.proj).symm (p.snd.1 ⊗ₜ p.snd.2)⟩ :
        TotalSpace ℂ (tensor ξ η).E) := by
  have hι : IsInducing fun p : TotalSpace ℂ (tensor ξ η).E =>
      (p.proj, ((id p.snd : tensorFibre ξ η p.proj) : TensorModel ξ η)) := IsInducing.induced _
  refine continuous_of_fibre (ξ.whitneySum η) _ fun x F _ _ _ L => ?_
  refine hι.continuous_iff.2 (continuous_const.prodMk ?_)
  let β : ξ.E x →ₗ[ℂ] η.E x →ₗ[ℂ] TensorModel ξ η := (TensorProduct.mk ℂ _ _).compr₂
    ((tensorFibre ξ η x).subtype ∘ₗ (fiberEquiv ξ η x).symm.toLinearMap)
  let γ : F →ₗ[ℂ] F →ₗ[ℂ] TensorModel ξ η :=
    (β ∘ₗ (LinearMap.fst ℂ _ _ ∘ₗ L.symm.toLinearMap)).compl₂
      (LinearMap.snd ℂ _ _ ∘ₗ L.symm.toLinearMap)
  let Γ : F →ₗ[ℂ] F →L[ℂ] TensorModel ξ η :=
    LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ γ
  exact (Γ.continuous_of_finiteDimensional.clm_apply continuous_id).congr fun w => rfl

/-- The tensor product of complex vector bundles over a finite discrete space, with its laws. -/
noncomputable def tensorProductData : TensorProductData X where
  tensor := tensor
  fiberEquiv := fiberEquiv
  continuous_tmul := continuous_tmul
  congr := fun ⟨h, _, _⟩ ⟨k, _, _⟩ => isomorphic_of_finrank_eq _ _ fun x => by
    rw [finrank_tensor, finrank_tensor, (h x).finrank_eq, (k x).finrank_eq]
  assoc ξ η ζ := isomorphic_of_finrank_eq _ _ fun x => by
    simp only [finrank_tensor, mul_assoc]
  comm ξ η := isomorphic_of_finrank_eq _ _ fun x => by
    simp only [finrank_tensor, mul_comm]
  one_tensor ξ := isomorphic_of_finrank_eq _ _ fun x => by
    rw [finrank_tensor, ReducedKTheorySanity.finrank_trivial, one_mul]
  zero_tensor ξ := isomorphic_of_finrank_eq _ _ fun x => by
    rw [finrank_tensor, ReducedKTheorySanity.finrank_trivial, zero_mul]
  tensor_whitneySum ξ η ζ := isomorphic_of_finrank_eq _ _ fun x => by
    rw [finrank_tensor, ReducedKTheorySanity.finrank_whitneySum,
      ReducedKTheorySanity.finrank_whitneySum, finrank_tensor, finrank_tensor, mul_add]

end Tensor

/-- The tensor product of complex vector bundles over the two-point space `Fin 2` (discrete),
giving the ring `K(2 pts) ≅ ℤ × ℤ`: fibre `ξ_x ⊗ η_x` over each point.
Original citation: Hatcher, Vector Bundles and K-Theory, §2.1.
See more: Randal-Williams, Characteristic classes and K-theory, §3.1.2. -/
noncomputable def tensorProductDataFinTwo : TensorProductData (Fin 2) :=
  tensorProductData

end HT.Witnesses.AlgebraicTopology.KTheory.Reduced
