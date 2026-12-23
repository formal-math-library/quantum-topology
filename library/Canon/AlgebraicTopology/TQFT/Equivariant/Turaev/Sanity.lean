import Canon.AlgebraicTopology.TQFT.Equivariant.Turaev

open TensorProduct HQFT MulOpposite
open scoped Manifold

universe u v w

noncomputable section

namespace CrossedGroupAlgebra

variable {G K L : Type*} [Group G] [CommRing K] [Ring L] [Algebra K L]

/-- For the trivial group the orbifold algebra is the whole (ungauged) algebra `C = C_1`.
Catalogue: qt-def-orbifold-algebra-g-invariant-part-of-a-turaev-algebra-sanity-1. -/
theorem orbifoldAlgebra_eq_of_subsingleton [Subsingleton G] {𝒜 : G → Submodule K L}
    (h𝒜 : IsGroupGradedAlgebra 𝒜) (φ : G →* L ≃ₐ[K] L) :
    Subalgebra.toSubmodule (orbifoldAlgebra φ) = 𝒜 1 := by
  have htop : 𝒜 1 = ⊤ :=
    top_unique (h𝒜.iSup_eq_top ▸ iSup_le fun α => (Subsingleton.elim α 1) ▸ le_rfl)
  rw [htop, eq_top_iff]
  intro x _
  simp only [Subalgebra.mem_toSubmodule, orbifoldAlgebra, Algebra.mem_iInf,
    AlgHom.mem_equalizer]
  intro g
  rw [Subsingleton.elim g 1, map_one]
  rfl

/-- The average `∑_h α_h(x)` of any element over a finite group lies in the orbifold algebra
(in every sector, not only `C_1`).
Catalogue: qt-def-orbifold-algebra-g-invariant-part-of-a-turaev-algebra-sanity-2. -/
theorem sum_mem_orbifoldAlgebra [Fintype G] (φ : G →* L ≃ₐ[K] L) (x : L) :
    ∑ h, φ h x ∈ orbifoldAlgebra φ := by
  simp only [orbifoldAlgebra, Algebra.mem_iInf, AlgHom.mem_equalizer]
  intro g
  show φ g (∑ h, φ h x) = ∑ h, φ h x
  rw [map_sum]
  simp_rw [← AlgEquiv.mul_apply, ← map_mul]
  exact Equiv.sum_comp (Equiv.mulLeft g) (fun h => φ h x)

/-- Non-instance: for `ℤ` acting on `ℂ` over `ℝ` through powers of complex conjugation, `i` is not
in the orbifold algebra (it is moved by conjugation).
Catalogue: qt-def-orbifold-algebra-g-invariant-part-of-a-turaev-algebra-sanity-3. -/
theorem I_not_mem_orbifoldAlgebra_conjAe :
    Complex.I ∉ orbifoldAlgebra (zpowersHom (ℂ ≃ₐ[ℝ] ℂ) Complex.conjAe) := by
  intro hI
  simp only [orbifoldAlgebra, Algebra.mem_iInf, AlgHom.mem_equalizer] at hI
  have h := congrArg Complex.im (hI (Multiplicative.ofAdd 1))
  simp only [zpowersHom_apply, toAdd_ofAdd, zpow_one, AlgEquiv.coe_toAlgHom, Complex.conjAe_coe,
    Complex.conj_I, AlgHom.coe_id, id_eq, Complex.neg_im, Complex.I_im] at h
  norm_num at h

/-- The orbifold algebra is Mathlib's fixed-point subalgebra `FixedPoints.subalgebra K L G` of the
action `g • x = φ g x` (`MulSemiringAction.compHom L φ`, commuting with `K` since every `φ g` is
`K`-linear).
Catalogue: qt-def-orbifold-algebra-g-invariant-part-of-a-turaev-algebra-sanity-4. -/
theorem orbifoldAlgebra_eq_fixedPoints_subalgebra (φ : G →* L ≃ₐ[K] L) :
    letI := MulSemiringAction.compHom L φ
    haveI : SMulCommClass G K L := ⟨fun g c x => map_smul (φ g) c x⟩
    orbifoldAlgebra φ = FixedPoints.subalgebra K L G := by
  ext x
  simp only [orbifoldAlgebra, Algebra.mem_iInf, AlgHom.mem_equalizer]
  exact Iff.rfl

end CrossedGroupAlgebra

namespace GroupGrading

section Circle

variable {G K L : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G] [CommRing K] [Ring L]
  [Algebra K L] {𝒜 : G → Submodule K L}

/-- On the trivially bundled circle `S × G` every state takes values in `C_1` at the points
`(x, 1)` (the holonomy is `1`).
Catalogue: qt-con-the-vector-space-h-s-p-assigned-to-a-circle-s-with-a-g-bundl-sanity-1. -/
theorem ConjAction.circleStates_product_mem (α : ConjAction 𝒜) {ψ}
    (hψ : ψ ∈ α.circleStates (PrincipalBundle.product G (AddCircle (1 : ℝ)))) (s : ℝ) :
    ψ ((s : AddCircle (1 : ℝ)), (1 : G)) ∈ 𝒜 1 := by
  let Γ : C(ℝ, (PrincipalBundle.product G (AddCircle (1 : ℝ))).E) :=
    ⟨fun s => ((s : AddCircle (1 : ℝ)), (1 : G)), continuous_coinduced_rng.prodMk continuous_const⟩
  exact (hψ Γ fun _ => rfl).1 s 1 (Prod.ext (AddCircle.coe_add_period 1 s) (mul_one 1).symm)

/-- Every `c ∈ C_1` is the value at `(x, 1)` of a state of the trivially bundled circle, namely
`(x, k) ↦ α_{k⁻¹} c`; with the previous proposition, `H(S, S × G) ≅ C_1`.
Catalogue: qt-con-the-vector-space-h-s-p-assigned-to-a-circle-s-with-a-g-bundl-sanity-2. -/
theorem ConjAction.circleStates_product_of_mem (α : ConjAction 𝒜) {c : L} (hc : c ∈ 𝒜 1) :
    (fun e : AddCircle (1 : ℝ) × G => α.toMonoidHom e.2⁻¹ c) ∈
      α.circleStates (PrincipalBundle.product G (AddCircle (1 : ℝ))) := by
  intro Γ _
  have hconst : ∀ s s' : ℝ, Prod.snd (Γ s) = Prod.snd (Γ s') := fun s s' =>
    PreconnectedSpace.constant inferInstance (continuous_snd.comp Γ.continuous)
  refine ⟨fun s g h => ?_, fun s s' k _ => ?_⟩
  · have h2 : Prod.snd (Γ (s + 1)) = Prod.snd (Γ s) * g := congrArg Prod.snd h
    rw [hconst (s + 1) s] at h2
    obtain rfl : g = 1 := by simpa only [left_eq_mul] using h2
    have := α.map_mem (Prod.snd (Γ s))⁻¹ 1 hc
    simpa only [mul_one, inv_inv, inv_mul_cancel] using this
  · show α.toMonoidHom (Prod.snd (Γ s') * k)⁻¹ c =
      α.toMonoidHom k⁻¹ (α.toMonoidHom (Prod.snd (Γ s))⁻¹ c)
    rw [hconst s' s, mul_inv_rev, map_mul, AlgEquiv.mul_apply]

end Circle

section PairOfPants

variable {G K L : Type*} [Group G] [Field K] [Ring L] [Algebra K L] {𝒜 : G → Submodule K L}
  (hmul : ∀ ⦃α β : G⦄ ⦃a b : L⦄, a ∈ 𝒜 α → b ∈ 𝒜 β → a * b ∈ 𝒜 (α * β))
  (θ : 𝒜 1 →ₗ[K] K)

/-- Counit on the first factor: `(θ ⊗ id) c_{1,g}(a) = a`, i.e. `∑ θ(a ξⁱ) ξᵢ = a`.
Catalogue: qt-con-the-equivariant-pair-of-pants-comultiplication-c-g1-g2-sanity-1. -/
theorem pairOfPantsComul_counit_fst (g : G) [(tracePairing hmul θ g).IsPerfPair]
    [FiniteDimensional K (𝒜 g)] (a : 𝒜 (1 * g)) :
    (TensorProduct.lid K (𝒜 g) (LinearMap.rTensor (𝒜 g) θ (pairOfPantsComul hmul θ 1 g a)) : L) =
      a := by
  let a' : 𝒜 g := ⟨a.1, by simpa only [one_mul] using a.2⟩
  have he (φ : Module.Dual K (𝒜 g)) :
      θ ⟨a.1 * ((tracePairing hmul θ g).flip.toPerfPair.symm φ : L), by
        simpa only [one_mul, mul_inv_cancel] using
          hmul a.2 ((tracePairing hmul θ g).flip.toPerfPair.symm φ).2⟩ = φ a' := by
    show (tracePairing hmul θ g).flip.toPerfPair
      ((tracePairing hmul θ g).flip.toPerfPair.symm φ) a' = φ a'
    rw [LinearEquiv.apply_symm_apply]
  rw [pairOfPantsComul]
  simp only [LinearMap.flip_apply, LinearMap.comp_apply, LinearMap.coe_rTensorHom]
  rw [dualityElement, coevaluation_apply_one]
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_coe,
    TensorProduct.comm_tmul, LinearMap.rTensor_tmul, LinearMap.mk₂_apply, TensorProduct.lid_tmul,
    he, Module.Basis.coord_apply]
  exact congrArg Subtype.val ((Module.Basis.ofVectorSpace K (𝒜 g)).sum_repr a')

/-- Counit on the second factor: `(id ⊗ θ) c_{g,1}(a) = a`, i.e. `a ∑ θ(ξᵢ) ξⁱ = a · 1`.
Catalogue: qt-con-the-equivariant-pair-of-pants-comultiplication-c-g1-g2-sanity-2. -/
theorem pairOfPantsComul_counit_snd (h1 : (1 : L) ∈ 𝒜 1) (g : G)
    [(tracePairing hmul θ 1).IsPerfPair] [FiniteDimensional K (𝒜 1)] (a : 𝒜 (g * 1)) :
    (TensorProduct.rid K (𝒜 g) (LinearMap.lTensor (𝒜 g) θ (pairOfPantsComul hmul θ g 1 a)) : L) =
      a := by
  have h1' : (1 : L) ∈ 𝒜 (1 : G)⁻¹ := by simpa only [inv_one] using h1
  have hθ : (tracePairing hmul θ 1).flip.toPerfPair.symm θ = ⟨1, h1'⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    ext x
    simp only [LinearMap.toPerfPair_apply, LinearMap.flip_apply, tracePairing,
      LinearMap.mk₂_apply, mul_one]
  have hs : (((tracePairing hmul θ 1).flip.toPerfPair.symm
      (∑ i, θ (Module.Basis.ofVectorSpace K (𝒜 1) i) •
        (Module.Basis.ofVectorSpace K (𝒜 1)).coord i) : 𝒜 (1 : G)⁻¹) : L) = 1 := by
    rw [Module.Basis.sum_dual_apply_smul_coord, hθ]
  simp only [map_sum, map_smul, Submodule.coe_sum, SetLike.val_smul] at hs
  rw [pairOfPantsComul]
  simp only [LinearMap.flip_apply, LinearMap.comp_apply, LinearMap.coe_rTensorHom]
  rw [dualityElement, coevaluation_apply_one]
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_coe,
    TensorProduct.comm_tmul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearMap.mk₂_apply,
    TensorProduct.rid_tmul, Submodule.coe_sum, SetLike.val_smul]
  simp_rw [← Algebra.mul_smul_comm]
  rw [← Finset.mul_sum, hs, mul_one]

end PairOfPants

end GroupGrading

namespace CrossedGroupAlgebra

section TuraevAlgebra

variable {G K L : Type*} [Group G] [CommRing K] [Ring L] [Algebra K L]

/-- Agreement (Moore–Segal §7.1, Theorem 4 and Remark 2): a Turaev algebra `(C, α)` with trace
`θ = η 1` is exactly Turaev's crossed algebra `IsCrossedGroupAlgebra 𝒜 η α`, i.e. a graded
Frobenius algebra (`η a b = θ (a b)`) with (1) `α_h C_g ⊆ C_{hgh⁻¹}` and `θ (α_h x) = θ x`,
(2) `α_g = id` on `C_g`, (3) `α_h (ψ) x = x ψ` for `ψ ∈ C_g`, `x ∈ C_h`, and (4) the torus trace
identity. Moore–Segal's invariance of `θ` is equivalent to Turaev's invariance of `η`.
Catalogue: qt-def-turaev-algebra-crossed-g-frobenius-algebra. -/
theorem isCrossedGroupAlgebra_iff_turaevAlgebra {𝒜 : G → Submodule K L}
    {η : LinearMap.BilinForm K L} {φ : G →* L ≃ₐ[K] L} :
    IsCrossedGroupAlgebra 𝒜 η φ ↔ IsGroupGradedFrobenius 𝒜 η ∧
      (∀ (h : G) ⦃g : G⦄ ⦃x : L⦄, x ∈ 𝒜 g → φ h x ∈ 𝒜 (h * g * h⁻¹)) ∧
      (∀ (h : G) (x : L), η 1 (φ h x) = η 1 x) ∧
      (∀ ⦃g : G⦄ ⦃x : L⦄, x ∈ 𝒜 g → φ g x = x) ∧
      (∀ ⦃g h : G⦄ ⦃ψ x : L⦄, ψ ∈ 𝒜 g → x ∈ 𝒜 h → φ h ψ * x = x * ψ) ∧
      (∀ ⦃α β : G⦄ ⦃c : L⦄, c ∈ 𝒜 (α * β * α⁻¹ * β⁻¹) →
        ∀ [Module.Finite K (𝒜 α)] [Module.Projective K (𝒜 α)] [Module.Finite K (𝒜 β)]
          [Module.Projective K (𝒜 β)] (h₁ : ∀ a ∈ 𝒜 α, c * φ β a ∈ 𝒜 α)
          (h₂ : ∀ b ∈ 𝒜 β, φ α⁻¹ (c * b) ∈ 𝒜 β),
          LinearMap.projectiveTrace K (𝒜 α)
              ((LinearMap.mulLeft K c ∘ₗ (φ β).toLinearMap).restrict h₁) =
            LinearMap.projectiveTrace K (𝒜 β)
              (((φ α⁻¹).toLinearMap ∘ₗ LinearMap.mulLeft K c).restrict h₂)) := by
  have hθ : ∀ (hF : IsGroupGradedFrobenius 𝒜 η) (x y : L), η x y = η 1 (x * y) :=
    fun hF x y => by rw [← hF.assoc, one_mul]
  constructor
  · intro h
    exact ⟨h.toIsGroupGradedFrobenius, h.map_mem,
      fun β x => by simpa only [map_one] using h.form_map β 1 x, h.map_eq_self, h.map_mul_eq,
      h.trace_eq⟩
  · rintro ⟨hF, h1, h2, h3, h4, h5⟩
    exact ⟨hF, h1, fun β a b => by rw [hθ hF, hθ hF a, ← map_mul, h2], h3, h4, h5⟩

end TuraevAlgebra

end CrossedGroupAlgebra
