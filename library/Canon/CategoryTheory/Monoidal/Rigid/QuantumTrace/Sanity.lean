import Canon.CategoryTheory.Monoidal.Rigid.QuantumTrace
import Canon.CategoryTheory.Monoidal.Fusion.PivotalDimension
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Trace

/-!
# Tests for the quantum trace

* The composite that defines it; the unit object; agreement with the two other carriers of the
  same trace in the library.
* Where the endomorphisms of the unit are the scalars, the quantum trace is a unique scalar.
* In finite-dimensional vector spaces the quantum trace of `φ` followed by the canonical map
  `V → V**` is the ordinary trace of `φ`: values for matrices, the dimension for `φ = 1`,
  additivity and cyclicity.
* The quantum trace needs duals of `X` and `X*` only: it is defined for the unit of a monoidal
  category that is not rigid.
-/

namespace CategoryTheory.QuantumTraceSanity

universe u v

open MonoidalCategory HasRightDual

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- In a right rigid category, the setting of the source, the quantum trace is the composite
`𝟙 ⟶ X ⊗ X* ⟶ X** ⊗ X* ⟶ 𝟙`: coevaluation of `X`, then `a` on the first factor, then evaluation
of `X*`. -/
theorem quantumTrace_eq_of_rightRigid [RightRigidCategory C] {X : C}
    (a : X ⟶ rightDual (rightDual X)) :
    quantumTrace a =
      η_ X (rightDual X) ≫ a ▷ rightDual X ≫ ε_ (rightDual X) (rightDual (rightDual X)) :=
  rfl

/-- For the unit object, which is its own dual, the quantum trace of an endomorphism of the unit
is that endomorphism. -/
theorem quantumTrace_unit (a : 𝟙_ C ⟶ 𝟙_ C) :
    @quantumTrace C _ _ (𝟙_ C) _ (hasRightDualUnit (C := C)) a = a := by
  change (ρ_ _).inv ≫ a ▷ _ ≫ (ρ_ _).hom = a
  rw [← Category.assoc, ← rightUnitor_inv_naturality, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- Where the endomorphisms of the unit are the scalars `k`, as in a fusion category over an
algebraically closed field, the quantum trace is a unique scalar. -/
theorem existsUnique_quantumTrace_eq_smul {k : Type*} [Field k] [Preadditive C] [Linear k C]
    (h : Function.Bijective fun c : k => c • 𝟙 (𝟙_ C)) {X : C} [HasRightDual X]
    [HasRightDual (rightDual X)] (a : X ⟶ rightDual (rightDual X)) :
    ∃! c : k, quantumTrace a = c • 𝟙 (𝟙_ C) := by
  obtain ⟨c, hc⟩ := h.2 (quantumTrace a)
  exact ⟨c, hc.symm, fun c' hc' => h.1 (hc'.symm.trans hc.symm)⟩

/-- The quantum trace is the left quantum trace of the library's pivotal dimensions. -/
theorem quantumTrace_eq_leftQuantumTrace {X : C} [HasRightDual X] [HasRightDual (rightDual X)]
    (a : X ⟶ rightDual (rightDual X)) : quantumTrace a = MonoidalCategory.leftQuantumTrace a :=
  rfl

end General

section VectorSpaces

open FGModuleCat

/-- The canonical map of a finite-dimensional vector space to its double dual. -/
noncomputable def canonicalToDoubleDual (K : Type u) [Field K] (V : FGModuleCat.{u} K) :
    V ⟶ rightDual (rightDual V) :=
  ConcreteCategory.ofHom (Module.Dual.eval K V)

/-- In finite-dimensional vector spaces the quantum trace of `φ`, read through the canonical map
`V → V**`, is the ordinary trace of `φ`. -/
theorem quantumTrace_comp_apply_one (K : Type u) [Field K] (V : FGModuleCat.{u} K)
    (φ : V →ₗ[K] V) :
    (quantumTrace ((ConcreteCategory.ofHom φ : V ⟶ V) ≫ canonicalToDoubleDual K V)).hom
      (1 : K) = LinearMap.trace K V φ := by
  classical
  change contractLeft K (Module.Dual K V)
      (LinearMap.rTensor (Module.Dual K V) (Module.Dual.eval K V ∘ₗ φ)
        (coevaluation K V (1 : K))) = _
  rw [coevaluation_apply_one]
  simp only [map_sum, LinearMap.rTensor_tmul, contractLeft_apply, LinearMap.comp_apply,
    Module.Dual.eval_apply]
  rw [LinearMap.trace_eq_matrix_trace K (Module.Basis.ofVectorSpace K V), Matrix.trace]
  simp [LinearMap.toMatrix_apply]

/-- The quantum trace of the canonical map `V → V**` is the dimension of `V`. -/
theorem quantumTrace_canonical (K : Type u) [Field K] (V : FGModuleCat.{u} K) :
    quantumTrace (canonicalToDoubleDual K V) =
      (Module.finrank K V : K) • 𝟙 (𝟙_ (FGModuleCat.{u} K)) := by
  have h := quantumTrace_comp_apply_one K V LinearMap.id
  rw [LinearMap.trace_id] at h
  ext : 1
  refine LinearMap.ext_ring ?_
  refine Eq.trans ?_ (h.trans ?_)
  · rfl
  · change _ = (Module.finrank K V : K) • (1 : K)
    rw [smul_eq_mul, mul_one]

/-- On the rational plane the quantum trace of the canonical map is `2`. -/
theorem quantumTrace_canonical_rat_two :
    (quantumTrace (canonicalToDoubleDual ℚ (FGModuleCat.of ℚ (Fin 2 → ℚ)))).hom (1 : ℚ) =
      (2 : ℚ) := by
  have h := quantumTrace_comp_apply_one ℚ (FGModuleCat.of ℚ (Fin 2 → ℚ)) LinearMap.id
  rw [LinearMap.trace_id] at h
  refine Eq.trans ?_ (h.trans ?_)
  · rfl
  · change ((Module.finrank ℚ (Fin 2 → ℚ) : ℕ) : ℚ) = 2
    rw [Module.finrank_fin_fun]
    norm_num

/-- The quantum trace of the matrix `!![1, 2; 3, 4]` is `5`. -/
theorem quantumTrace_matrix_rat_five :
    (quantumTrace ((ConcreteCategory.ofHom (Matrix.toLin' !![(1 : ℚ), 2; 3, 4]) :
          FGModuleCat.of ℚ (Fin 2 → ℚ) ⟶ FGModuleCat.of ℚ (Fin 2 → ℚ)) ≫
        canonicalToDoubleDual ℚ (FGModuleCat.of ℚ (Fin 2 → ℚ)))).hom (1 : ℚ) = (5 : ℚ) := by
  rw [quantumTrace_comp_apply_one, Matrix.trace_toLin'_eq, Matrix.trace_fin_two]
  norm_num

/-- The quantum trace of a nilpotent matrix is `0`, though the matrix is not. -/
theorem quantumTrace_nilpotent :
    (quantumTrace ((ConcreteCategory.ofHom (Matrix.toLin' !![(0 : ℚ), 1; 0, 0]) :
          FGModuleCat.of ℚ (Fin 2 → ℚ) ⟶ FGModuleCat.of ℚ (Fin 2 → ℚ)) ≫
        canonicalToDoubleDual ℚ (FGModuleCat.of ℚ (Fin 2 → ℚ)))).hom (1 : ℚ) = (0 : ℚ) := by
  rw [quantumTrace_comp_apply_one, Matrix.trace_toLin'_eq, Matrix.trace_fin_two]
  norm_num

/-- Over the complex numbers, an algebraically closed field of characteristic zero as the source
asks, the quantum trace of `!![1, I; 0, 2]` is `3`. -/
theorem quantumTrace_matrix_complex :
    (quantumTrace ((ConcreteCategory.ofHom (Matrix.toLin' !![(1 : ℂ), Complex.I; 0, 2]) :
          FGModuleCat.of ℂ (Fin 2 → ℂ) ⟶ FGModuleCat.of ℂ (Fin 2 → ℂ)) ≫
        canonicalToDoubleDual ℂ (FGModuleCat.of ℂ (Fin 2 → ℂ)))).hom (1 : ℂ) = (3 : ℂ) := by
  rw [quantumTrace_comp_apply_one, Matrix.trace_toLin'_eq, Matrix.trace_fin_two]
  norm_num

/-- The quantum trace of the canonical map of the plane is not the identity of the unit. -/
theorem quantumTrace_canonical_rat_ne_id :
    quantumTrace (canonicalToDoubleDual ℚ (FGModuleCat.of ℚ (Fin 2 → ℚ))) ≠
      𝟙 (𝟙_ (FGModuleCat ℚ)) := by
  intro h
  have h2 := quantumTrace_canonical_rat_two
  rw [h] at h2
  change (1 : ℚ) = 2 at h2
  norm_num at h2

/-- The quantum trace is additive in the linear map. -/
theorem quantumTrace_add (K : Type u) [Field K] (V : FGModuleCat.{u} K) (φ ψ : V →ₗ[K] V) :
    (quantumTrace ((ConcreteCategory.ofHom (φ + ψ) : V ⟶ V) ≫ canonicalToDoubleDual K V)).hom
      (1 : K) =
    (quantumTrace ((ConcreteCategory.ofHom φ : V ⟶ V) ≫ canonicalToDoubleDual K V)).hom (1 : K) +
      (quantumTrace ((ConcreteCategory.ofHom ψ : V ⟶ V) ≫ canonicalToDoubleDual K V)).hom
        (1 : K) := by
  rw [quantumTrace_comp_apply_one, quantumTrace_comp_apply_one, quantumTrace_comp_apply_one,
    map_add]

/-- The quantum trace is cyclic: `Tr(φ ψ) = Tr(ψ φ)`. -/
theorem quantumTrace_comp_comm (K : Type u) [Field K] (V : FGModuleCat.{u} K)
    (φ ψ : V →ₗ[K] V) :
    (quantumTrace ((ConcreteCategory.ofHom (φ ∘ₗ ψ) : V ⟶ V) ≫ canonicalToDoubleDual K V)).hom
      (1 : K) =
    (quantumTrace ((ConcreteCategory.ofHom (ψ ∘ₗ φ) : V ⟶ V) ≫ canonicalToDoubleDual K V)).hom
      (1 : K) := by
  rw [quantumTrace_comp_apply_one, quantumTrace_comp_apply_one]
  exact LinearMap.trace_mul_comm K φ ψ

end VectorSpaces

section NotRigid

/-- The quantum trace asks for duals of `X` and `X*` only: the product of the discrete monoidal
category of the natural numbers with vector spaces is not rigid, yet the quantum trace of an
endomorphism of its unit is defined, and is that endomorphism. -/
theorem quantumTrace_unit_not_rightRigid (K : Type u) [Field K] :
    IsEmpty (RightRigidCategory (Discrete (Multiplicative ℕ) × FGModuleCat.{u} K)) ∧
      ∀ a : 𝟙_ (Discrete (Multiplicative ℕ) × FGModuleCat.{u} K) ⟶
          𝟙_ (Discrete (Multiplicative ℕ) × FGModuleCat.{u} K),
        @quantumTrace (Discrete (Multiplicative ℕ) × FGModuleCat.{u} K) _ _
          (𝟙_ (Discrete (Multiplicative ℕ) × FGModuleCat.{u} K)) _
          (hasRightDualUnit (C := Discrete (Multiplicative ℕ) × FGModuleCat.{u} K)) a = a := by
  refine ⟨⟨fun h => ?_⟩, fun a => quantumTrace_unit a⟩
  let X : Discrete (Multiplicative ℕ) × FGModuleCat.{u} K :=
    (⟨Multiplicative.ofAdd 1⟩, 𝟙_ (FGModuleCat.{u} K))
  have := h.rightDual X
  have e : (1 : Multiplicative ℕ) =
      Multiplicative.ofAdd 1 * (HasRightDual.rightDual X).1.as :=
    (η_ X (HasRightDual.rightDual X)).1.down.down
  have e' := congrArg Multiplicative.toAdd e
  rw [toAdd_one, toAdd_mul, toAdd_ofAdd] at e'
  omega

end NotRigid

end CategoryTheory.QuantumTraceSanity
