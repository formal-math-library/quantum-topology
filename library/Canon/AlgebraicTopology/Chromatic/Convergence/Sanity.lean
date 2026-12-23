import Canon.AlgebraicTopology.Chromatic.Convergence
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.TensorProduct.Finite

noncomputable section

open CategoryTheory Limits MonoidalCategory Module

namespace ExteriorWedgeSanity

/-- `ℚᵏ` as an object of `ModuleCat ℚ`. -/
abbrev V (k : ℕ) : ModuleCat.{0} ℚ := ModuleCat.of ℚ (Fin k → ℚ)

instance (k : ℕ) : Module.Finite ℚ (V k) := inferInstanceAs (Module.Finite ℚ (Fin k → ℚ))

/-- `ℚᵏ` has dimension `k`. -/
theorem finrank_V (k : ℕ) : finrank ℚ (V k) = k := by
  show finrank ℚ (Fin k → ℚ) = k
  simp

/-- In `ModuleCat ℚ` a right-folded tensor product `M₁ ⊗ (⋯ ⊗ (Mⱼ ⊗ ℚ))` of finite-dimensional
spaces is finite-dimensional, of dimension the product of the dimensions. -/
theorem foldr_tensor_finrank :
    ∀ l : List (ModuleCat.{0} ℚ), (∀ M ∈ l, Module.Finite ℚ M) →
      Module.Finite ℚ (List.foldr (fun A B => A ⊗ B) (𝟙_ (ModuleCat.{0} ℚ)) l : ModuleCat ℚ) ∧
        finrank ℚ (List.foldr (fun A B => A ⊗ B) (𝟙_ (ModuleCat.{0} ℚ)) l : ModuleCat ℚ) =
          (l.map fun M : ModuleCat.{0} ℚ => finrank ℚ M).prod
  | [], _ => ⟨inferInstanceAs (Module.Finite ℚ ℚ), by
      rw [List.map_nil, List.prod_nil]
      exact Module.finrank_self ℚ⟩
  | M :: l, h => by
    obtain ⟨h1, h2⟩ := foldr_tensor_finrank l fun N hN => h N (by simp [hN])
    have := h1
    have := h M (by simp)
    refine ⟨inferInstanceAs (Module.Finite ℚ (TensorProduct ℚ M
      (List.foldr (fun A B => A ⊗ B) (𝟙_ (ModuleCat.{0} ℚ)) l : ModuleCat ℚ))), ?_⟩
    show finrank ℚ (TensorProduct ℚ M
      (List.foldr (fun A B => A ⊗ B) (𝟙_ (ModuleCat.{0} ℚ)) l : ModuleCat ℚ)) = _
    rw [Module.finrank_tensorProduct, h2, List.map_cons, List.prod_cons]

/-- In `ModuleCat ℚ`, `dim (M ⊞ N) = dim M + dim N`. -/
theorem finrank_biprod (M N : ModuleCat.{0} ℚ) [Module.Finite ℚ M] [Module.Finite ℚ N] :
    Module.Finite ℚ (M ⊞ N : ModuleCat ℚ) ∧
      finrank ℚ (M ⊞ N : ModuleCat ℚ) = finrank ℚ M + finrank ℚ N := by
  let e := (ModuleCat.biprodIsoProd M N).toLinearEquiv
  have : Module.Finite ℚ (ModuleCat.of ℚ (M × N)) := inferInstanceAs (Module.Finite ℚ (M × N))
  exact ⟨Module.Finite.equiv e.symm, e.finrank_eq.trans (Module.finrank_prod (R := ℚ))⟩

/-- In `ModuleCat ℚ`, `dim (⨁ⱼ fⱼ) = ∑ⱼ dim fⱼ` over a finite index. -/
theorem finrank_biproduct {J : Type} [Fintype J] (f : J → ModuleCat.{0} ℚ)
    [∀ j, Module.Finite ℚ (f j)] :
    Module.Finite ℚ (⨁ f : ModuleCat ℚ) ∧
      finrank ℚ (⨁ f : ModuleCat ℚ) = ∑ j, finrank ℚ (f j) := by
  let e := (ModuleCat.biproductIsoPi f).toLinearEquiv
  have : Module.Finite ℚ (ModuleCat.of ℚ (∀ j, f j)) :=
    inferInstanceAs (Module.Finite ℚ (∀ j, f j))
  exact ⟨Module.Finite.equiv e.symm, e.finrank_eq.trans (Module.finrank_pi_fintype (R := ℚ))⟩

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- Degenerate case: the smash product over the empty set of indices is the unit `S⁰`. -/
theorem subsetTensor_empty {n : ℕ} (X : Fin n → C) : subsetTensor X ∅ = 𝟙_ C := by
  simp [subsetTensor]

/-- Agreement with the right fold `List.foldr (⊗) 𝟙`: over `{0, 2} ⊆ {0, 1, 2}` the smash product
is the fold of `[X 0, X 2]`, the factors indexed by the subset, in increasing order. -/
theorem subsetTensor_zero_two (X : Fin 3 → C) :
    subsetTensor X {0, 2} = List.foldr (fun A B => A ⊗ B) (𝟙_ C) [X 0, X 2] := by
  rfl

/-- Characterisation in `ModuleCat ℚ`: the smash product over `S` of `ℚ^{d i}` is
finite-dimensional of dimension `∏_{i ∈ S} d i` (the product over the elements of `S` in
increasing order). -/
theorem finrank_subsetTensor_V {n : ℕ} (d : Fin n → ℕ) (S : Finset (Fin n)) :
    Module.Finite ℚ (subsetTensor (fun i => V (d i)) S : ModuleCat ℚ) ∧
      finrank ℚ (subsetTensor (fun i => V (d i)) S : ModuleCat ℚ) =
        (((List.finRange n).filter fun i => decide (i ∈ S)).map d).prod := by
  obtain ⟨h1, h2⟩ := foldr_tensor_finrank
    (((List.finRange n).filter fun i => decide (i ∈ S)).map fun i => V (d i))
    (by
      intro M hM
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hM
      infer_instance)
  refine ⟨h1, h2.trans ?_⟩
  rw [List.map_map]
  exact congrArg List.prod (List.map_congr_left fun i _ => finrank_V (d i))

/-- In `ModuleCat ℚ`, with `(X₀, X₁, X₂) = (ℚ², ℚ³, ℚ⁵)`, the smash product over
`{0, 2}` is `ℚ² ⊗ ℚ⁵ ⊗ ℚ`, of dimension `10`. -/
theorem finrank_subsetTensor :
    finrank ℚ (subsetTensor (fun i : Fin 3 => V (![2, 3, 5] i)) {0, 2} : ModuleCat ℚ) = 10 := by
  rw [(finrank_subsetTensor_V _ _).2]
  decide

/-- In `ModuleCat ℚ`, `Λ_{ℚ²}(ℚ¹, ℚ³) = ℚ² ⊕ ℚ¹ ⊕ ℚ³ ⊕ (ℚ¹ ⊗ ℚ³)` has dimension
`2 + 1 + 3 + 3 = 9`. -/
theorem finrank_exteriorWedge :
    finrank ℚ (exteriorWedge (V 2) (fun i : Fin 2 => V (![1, 3] i)) : ModuleCat ℚ) = 9 := by
  have hS : ∀ S : {S : Finset (Fin 2) // S.Nonempty},
      Module.Finite ℚ (subsetTensor (fun i : Fin 2 => V (![1, 3] i)) S.1 : ModuleCat ℚ) :=
    fun S => (finrank_subsetTensor_V ![1, 3] S.1).1
  have hd : ∀ S : {S : Finset (Fin 2) // S.Nonempty},
      finrank ℚ (subsetTensor (fun i : Fin 2 => V (![1, 3] i)) S.1 : ModuleCat ℚ) =
        (((List.finRange 2).filter fun i => decide (i ∈ S.1)).map ![1, 3]).prod :=
    fun S => (finrank_subsetTensor_V ![1, 3] S.1).2
  obtain ⟨hf, hs⟩ := finrank_biproduct
    fun S : {S : Finset (Fin 2) // S.Nonempty} => subsetTensor (fun i : Fin 2 => V (![1, 3] i)) S.1
  rw [exteriorWedge, (finrank_biprod _ _).2, hs, finrank_V]
  simp only [hd]
  decide

variable [HasZeroMorphisms C] [HasFiniteBiproducts C] [HasBinaryBiproducts C]

/-- Degenerate case `n = 0`: with no `Xᵢ` the wedge is `R` alone, and `ι` is an isomorphism. -/
theorem isIso_ι_of_fin_zero (R : C) (X : Fin 0 → C) : IsIso (exteriorWedge.ι R X) := by
  have hJ : IsEmpty {S : Finset (Fin 0) // S.Nonempty} :=
    ⟨fun S => by
      obtain ⟨i, -⟩ := S.2
      exact i.elim0⟩
  have hZ : IsZero (⨁ fun S : {S : Finset (Fin 0) // S.Nonempty} => subsetTensor X S.1) := by
    rw [IsZero.iff_id_eq_zero]
    apply biproduct.hom_ext
    intro S
    exact hJ.elim S
  exact Iso.isIso_hom (isoBiprodZero hZ)

/-- Agreement with `biprod.inl`: `ι` is the inclusion of the first summand `R` of
`Λ_R(X) = R ⊞ ⨁_{S ≠ ∅} X_S`. -/
theorem ι_eq_inl {n : ℕ} (R : C) (X : Fin n → C) : exteriorWedge.ι R X = biprod.inl :=
  rfl

/-- In `ModuleCat ℚ`, `ι : ℚ² → Λ_{ℚ²}(ℚ¹, ℚ³)` followed by the projection to the `ℚ²`
summand sends `e₀` to `e₀` (so `ι` is the summand inclusion, not the zero map). -/
theorem fst_ι_apply :
    (biprod.fst : exteriorWedge (V 2) (fun i : Fin 2 => V (![1, 3] i)) ⟶ V 2).hom
        ((exteriorWedge.ι (V 2) fun i : Fin 2 => V (![1, 3] i)).hom (Pi.single 0 1)) =
      (Pi.single 0 1 : Fin 2 → ℚ) := by
  have h : exteriorWedge.ι (V 2) (fun i : Fin 2 => V (![1, 3] i)) ≫ biprod.fst = 𝟙 _ :=
    biprod.inl_fst
  change (exteriorWedge.ι (V 2) (fun i : Fin 2 => V (![1, 3] i)) ≫ biprod.fst).hom
    (Pi.single 0 1 : Fin 2 → ℚ) = _
  rw [h]
  rfl

end ExteriorWedgeSanity
