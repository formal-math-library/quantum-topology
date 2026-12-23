/-
The space of connections on the punctured disc that is reduced by the gauge action of `n((t))`.
-/
import Canon.Lemmas.ComplementaryLemmas.GelfandDickey.Bracket
import Canon.Lemmas.ComplementaryLemmas.GelfandDickey.LoopForm

/-!
# The level set of the moment map for the gauge action

Let `g` be a Lie algebra of finite dimension with a nondegenerate invariant symmetric form `Φ`, let
`n` be an isotropic subalgebra, and let `p` be an element of `g` orthogonal to the commutators of
`n`. The connections `d/dt + η` with `η` in `p + n((t))^⊥` form a space of connections as in
`ComplementaryLemmas.GelfandDickey.ConnectionSpace`. For a Borel subalgebra with nilpotent radical `n` and
`p` the sum of the negative simple root vectors this is the space of opers before the reduction.

* `ComplementaryLemmas.GelfandDickey.loopSpace`: the space of connections.
-/

namespace ComplementaryLemmas.GelfandDickey

open TensorProduct LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k g : Type*} [Field k] [LieRing g] [LieAlgebra k g] {Φ : LinearMap.BilinForm k g}

/-- The form pairs `t ^ M g[[t]]` and `t ^ N g[[t]]` to zero if `M + N` is not negative. -/
theorem loopResidueForm_eq_zero {M N : ℤ} (h : 0 ≤ M + N) {x y : formalLoopAlgebra k g}
    (hx : x ∈ loopPower M) (hy : y ∈ loopPower N) : loopResidueForm k Φ x y = 0 := by
  rw [loopPower_eq_span] at hx hy
  refine LinearMap.BilinMap.apply_apply_mem_of_mem_span ⊥ _ _ (loopResidueForm k Φ) ?_ x y hx hy
  rintro _ ⟨f, x, hf, rfl⟩ _ ⟨h, y, hh, rfl⟩
  rw [loopResidueForm_tmul, coeff_mul_eq_zero hf hh (by omega), zero_mul]
  exact zero_mem _

/-- The series with coefficients in orthogonal subspaces are orthogonal. -/
theorem loopResidueForm_eq_zero_of_orthogonal {U U' : Submodule k g}
    (h : ∀ x ∈ U, ∀ y ∈ U', Φ x y = 0) {x y : formalLoopAlgebra k g}
    (hx : x ∈ loopSubmodule U) (hy : y ∈ loopSubmodule U') : loopResidueForm k Φ x y = 0 := by
  rw [loopSubmodule_eq_span] at hx hy
  refine LinearMap.BilinMap.apply_apply_mem_of_mem_span ⊥ _ _ (loopResidueForm k Φ) ?_ x y hx hy
  rintro _ ⟨f, x, hx, rfl⟩ _ ⟨l, y, hy, rfl⟩
  rw [loopResidueForm_tmul, h x hx y hy, mul_zero]
  exact zero_mem _

/-- The orthogonal complement of the series with coefficients in a subspace. -/
theorem mem_loopSubmodule_orthogonal {U : Submodule k g} {y : formalLoopAlgebra k g} :
    y ∈ loopSubmodule (Φ.orthogonal U) ↔ ∀ x ∈ loopSubmodule U, loopResidueForm k Φ x y = 0 := by
  refine ⟨fun hy x hx => loopResidueForm_eq_zero_of_orthogonal (U' := Φ.orthogonal U)
    (fun x hx y hy => hy x hx) hx hy, fun h => mem_loopSubmodule.2 fun i x hx => ?_⟩
  have := h _ (tmul_mem_loopSubmodule (HahnSeries.single (-1 - i) 1) hx)
  rwa [loopResidueForm_single, sub_sub_cancel] at this

/-- The commutators of series with coefficients in `n` are orthogonal to the level set. -/
theorem loopResidueForm_lie_eq_zero {n : LieSubalgebra k g} {p : g}
    (hp : ∀ x ∈ n, ∀ y ∈ n, Φ ⁅x, y⁆ p = 0) {η x y : formalLoopAlgebra k g}
    (hη : η ∈ operLevelSet k Φ n p) (hx : x ∈ loopSubmodule n.toSubmodule)
    (hy : y ∈ loopSubmodule n.toSubmodule) : loopResidueForm k Φ ⁅x, y⁆ η = 0 := by
  rw [loopSubmodule_eq_span] at hx hy
  refine LinearMap.BilinMap.apply_apply_mem_of_mem_span ⊥ _ _
    ((LieAlgebra.ad k (formalLoopAlgebra k g)).toLinearMap.compr₂
      ((loopResidueForm k Φ).flip η)) ?_ x y hx hy
  rintro _ ⟨f, x, hx, rfl⟩ _ ⟨l, y, hy, rfl⟩
  change loopResidueForm k Φ ((f * l) ⊗ₜ ⁅x, y⁆) η = 0
  rw [hη _ _ (n.lie_mem hx hy), loopResidueForm_tmul, hp x hx y hy, mul_zero]

theorem lie_mem_loopPower {M N : ℤ} {x y : formalLoopAlgebra k g} (hx : x ∈ loopPower M)
    (hy : y ∈ loopPower N) : ⁅x, y⁆ ∈ loopPower (M + N) := by
  rw [loopPower_eq_span] at hx hy
  refine LinearMap.BilinMap.apply_apply_mem_of_mem_span _ _ _
    (LieAlgebra.ad k (formalLoopAlgebra k g)).toLinearMap ?_ x y hx hy
  rintro _ ⟨f, x, hf, rfl⟩ _ ⟨h, y, hh, rfl⟩
  exact mem_loopPower.2 fun i hi => by
    change loopCoeff i ((f * h) ⊗ₜ ⁅x, y⁆) = 0
    rw [loopCoeff_tmul, coeff_mul_eq_zero hf hh hi, zero_smul]

/-- A linear map and its adjoint induce adjoint maps of the loop algebra. -/
theorem loopResidueForm_lTensor {S T : g →ₗ[k] g} (h : ∀ x y, Φ (S x) y = Φ x (T y))
    (x y : formalLoopAlgebra k g) : loopResidueForm k Φ (S.lTensor (LaurentSeries k) x) y =
      loopResidueForm k Φ x (T.lTensor (LaurentSeries k) y) := by
  have h' : loopResidueForm k Φ ∘ₗ S.lTensor (LaurentSeries k) =
      (loopResidueForm k Φ).compl₂ (T.lTensor (LaurentSeries k)) :=
    TensorProduct.ext' fun f x => TensorProduct.ext' fun l y => by
      change loopResidueForm k Φ (f ⊗ₜ S x) (l ⊗ₜ y) = loopResidueForm k Φ (f ⊗ₜ x) (l ⊗ₜ T y)
      rw [loopResidueForm_tmul, loopResidueForm_tmul, h]
  exact LinearMap.congr_fun₂ h' x y

/-- A subspace is the kernel of a projection that has an adjoint. -/
theorem exists_projection [FiniteDimensional k g] (hs : Φ.IsSymm) (hn : Φ.Nondegenerate)
    (U : Submodule k g) : ∃ S T : g →ₗ[k] g, (∀ x, x - S x ∈ U) ∧ (∀ x ∈ U, S x = 0) ∧
      ∀ x y, Φ (S x) y = Φ x (T y) := by
  obtain ⟨r, hr⟩ := U.subtype.exists_leftInverse_of_injective (by simp)
  refine ⟨LinearMap.id - U.subtype ∘ₗ r,
    Φ.leftAdjointOfNondegenerate hn (LinearMap.id - U.subtype ∘ₗ r), fun x => by simp,
    fun x hx => ?_, fun x y => ?_⟩
  · have := LinearMap.congr_fun hr ⟨x, hx⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.id_apply] at this
    simp [this]
  · rw [hs.eq, hs.eq x, Φ.isAdjointPairLeftAdjointOfNondegenerate hn _ y x]

/-- **The space of connections** `d/dt + η` on the punctured disc with `η` in `p + n((t))^⊥`, for an
isotropic subalgebra `n` and an element `p` orthogonal to the commutators of `n`. -/
noncomputable def loopSpace [FiniteDimensional k g] (hΦ : Φ.lieInvariant g) (hs : Φ.IsSymm)
    (hd : Φ.Nondegenerate) (n : LieSubalgebra k g) (hn : ∀ x ∈ n, ∀ y ∈ n, Φ x y = 0) (p : g)
    (hp : ∀ x ∈ n, ∀ y ∈ n, Φ ⁅x, y⁆ p = 0) : ConnectionSpace k (formalLoopAlgebra k g) where
  form := loopResidueForm k Φ
  form_symm := loopResidueForm_symm hs
  form_lie := loopResidueForm_lie hΦ
  deriv := loopDeriv k g
  deriv_lie := loopDeriv_lie
  form_deriv := loopResidueForm_loopDeriv
  n := loopSubmodule n.toSubmodule
  b := loopSubmodule (Φ.orthogonal n.toSubmodule)
  mem_b _ := mem_loopSubmodule_orthogonal
  proj := (exists_projection hs hd n.toSubmodule).choose.lTensor (LaurentSeries k)
  sub_proj_mem x := mem_loopSubmodule.2 fun i => by
    rw [map_sub, loopCoeff_lTensor]
    exact (exists_projection hs hd n.toSubmodule).choose_spec.choose_spec.1 _
  adjoint := (exists_projection hs hd n.toSubmodule).choose_spec.choose.lTensor (LaurentSeries k)
  adjoint_mem y := mem_loopSubmodule.2 fun i x hx => by
    have h := (exists_projection hs hd n.toSubmodule).choose_spec.choose_spec.2
    rw [loopCoeff_lTensor, ← h.2, h.1 x hx, map_zero, LinearMap.zero_apply]
  form_proj := loopResidueForm_lTensor
    (exists_projection hs hd n.toSubmodule).choose_spec.choose_spec.2.2
  pole N := loopPower (-N : ℤ)
  pole_mono N M h := loopPower_anti (by omega)
  exists_mem_pole := exists_mem_loopPower
  adjoint_mem_pole hy := mem_loopPower.2 fun i hi => by
    rw [loopCoeff_lTensor, mem_loopPower.1 hy i hi, map_zero]
  exists_deriv_mem N := ⟨N + 1, fun x hx => mem_loopPower.2 fun i hi => by
    rw [loopCoeff_loopDeriv, mem_loopPower.1 hx (i + 1) (by omega), smul_zero]⟩
  exists_lie_mem N := ⟨N + N, fun x hx y hy => loopPower_anti (by omega) (lie_mem_loopPower hx hy)⟩
  exists_orthogonal_le := ⟨0, fun x hx => mem_loopPower.2 fun i hi => by
    refine hd.1 _ fun y => ?_
    have := hx (HahnSeries.single (-1 - i) 1 ⊗ₜ y) (mem_loopPower.2 fun j hj => by
      rw [loopCoeff_tmul, HahnSeries.coeff_single_of_ne (by omega), zero_smul])
    rwa [loopResidueForm_symm hs, loopResidueForm_single, sub_sub_cancel, ← hs.eq] at this⟩
  exists_form_eq F N hF := exists_loopResidueForm_eq hd F (N := N) fun x hx => hF x fun y hy =>
    loopResidueForm_eq_zero (by omega) (mem_loopPower.2 hx) hy
  points := operLevelSet k Φ n p
  add_mem_points {η v} hη hv f x hx := by
    rw [map_add, hη f x hx, mem_loopSubmodule_orthogonal.1 hv _ (tmul_mem_loopSubmodule f hx),
      add_zero]
  deriv_add_lie_mem {η x} hη hx := mem_loopSubmodule_orthogonal.2 fun z hz => by
    have hx' : loopDeriv k g x ∈ loopSubmodule n.toSubmodule := mem_loopSubmodule.2 fun i => by
      rw [loopCoeff_loopDeriv]
      exact Submodule.smul_mem _ _ (mem_loopSubmodule.1 hx _)
    rw [map_add, loopResidueForm_eq_zero_of_orthogonal hn hz hx', zero_add, ← lie_skew, map_neg,
      ← loopResidueForm_lie hΦ, loopResidueForm_lie_eq_zero hp hη hz hx, neg_zero]

end ComplementaryLemmas.GelfandDickey
