import Canon.AlgebraicTopology.KTheory.Equivariant.EInfinity
import Canon.AlgebraicTopology.KTheory.Equivariant.Sanity
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

open CategoryTheory
open scoped TensorProduct

noncomputable section

namespace EquivariantKTheorySanity

section Structures

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {𝒰 : {𝒰 : UnitaryRepresentation G // 𝒰.IsCompleteUniverse}}

/-- Every subspace of a point of `ku^{BG}(1₊)` is finite-dimensional. -/
theorem finiteDimensional_space (E : (GammaSpace.equivariantKTheory 𝒰).obj.obj (FinBasedSet.plus 1))
    (a : Option (Fin 1)) : FiniteDimensional ℂ (E.1.space a) :=
  haveI := E.1.finiteDimensional_iSup
  Submodule.finiteDimensional_of_le (le_iSup E.1.space a)

variable {C : Operad.{0}}

/-- A binary direct sum in `ku^{BG}(1₊)` adds dimensions: `dim θ(c; V₀, V₁) = dim V₀ + dim V₁`
.
Catalogue: ht-con-equivariant-k-theory. -/
theorem finrank_act_two (T : GammaSpace.EquivariantDirectSumEInfinity 𝒰 C) (c : C.ops 2)
    (V : Fin 2 → (GammaSpace.equivariantKTheory 𝒰).obj.obj (FinBasedSet.plus 1)) :
    Module.finrank ℂ ((T.alg.act c V).1.space (some 0)) =
      Module.finrank ℂ ((V 0).1.space (some 0)) + Module.finrank ℂ ((V 1).1.space (some 0)) := by
  have := finiteDimensional_space (V 0) (some 0)
  have := finiteDimensional_space (V 1) (some 0)
  have h0 := LinearEquiv.finrank_eq
    (Submodule.equivMapOfInjective _ (T.incl c 0).injective ((V 0).1.space (some 0)))
  have h1 := LinearEquiv.finrank_eq
    (Submodule.equivMapOfInjective _ (T.incl c 1).injective ((V 1).1.space (some 0)))
  have ho := (T.isOrtho_incl c (show (0 : Fin 2) ≠ 1 by decide)).mono
    (LinearMap.map_le_range (p := (V 0).1.space (some 0)))
    (LinearMap.map_le_range (p := (V 1).1.space (some 0)))
  have := Submodule.finrank_sup_add_finrank_inf_eq
    (((V 0).1.space (some 0)).map (T.incl c 0).toLinearMap)
    (((V 1).1.space (some 0)).map (T.incl c 1).toLinearMap)
  rw [ho.disjoint.eq_bot, finrank_bot, add_zero] at this
  have hsup : (⨆ i, ((V i).1.space (some 0)).map (T.incl c i).toLinearMap) =
      ((V 0).1.space (some 0)).map (T.incl c 0).toLinearMap ⊔
        ((V 1).1.space (some 0)).map (T.incl c 1).toLinearMap :=
    le_antisymm (iSup_le fun i => by fin_cases i; exacts [le_sup_left, le_sup_right])
      (sup_le (le_iSup (fun i => ((V i).1.space (some 0)).map (T.incl c i).toLinearMap) 0)
        (le_iSup (fun i => ((V i).1.space (some 0)).map (T.incl c i).toLinearMap) 1))
  rw [T.space_act, hsup, this]
  exact congrArg₂ (· + ·) h0.symm h1.symm

/-- No operad with an indiscrete space of binary operations acts by `⊕`: it is no `E∞` operad. -/
theorem isEmpty_equivariantDirectSumEInfinity_of_indiscrete [IndiscreteTopology (C.ops 2)] :
    IsEmpty (GammaSpace.EquivariantDirectSumEInfinity 𝒰 C) := by
  refine ⟨fun T => ?_⟩
  have := T.isEInfinity.t2Space 2
  obtain ⟨e, -⟩ := T.isEInfinity.isLocalEquiv 2
  exact absurd (T.isEInfinity.isSigmaFree 2 (Equiv.swap 0 1) (e PUnit.unit)
    (Inseparable.all _ _).eq) (by decide)

variable {P : Operad.EInfinityPair.{0}}

/-- The additive unit `0 = θ₀(∗)` of the `E∞` ring space `ku^{BG}(1₊)` is the zero subspace
(pins `space_act`).
Catalogue: ht-con-equivariant-k-theory. -/
theorem zero_space (T : GammaSpace.EquivariantTensorEInfinityRing 𝒰 P) :
    T.toEInfinityRingSpace.zero.1.space (some 0) = ⊥ := by
  change (T.alg.act default Fin.elim0).1.space (some 0) = ⊥
  rw [T.space_act]
  exact iSup_of_empty _

/-- The multiplicative action on `ku^{BG}(1₊)` multiplies dimensions:
`dim ξ(g; V₁, …, Vₙ) = ∏ dim Vᵢ`.
Catalogue: ht-con-equivariant-k-theory. -/
theorem finrank_mulAct (T : GammaSpace.EquivariantTensorEInfinityRing 𝒰 P) {n : ℕ}
    (g : P.mul.ops n) (V : Fin n → (GammaSpace.equivariantKTheory 𝒰).obj.obj (FinBasedSet.plus 1)) :
    Module.finrank ℂ ((T.mulAlg.act g V).1.space (some 0)) =
      ∏ i, Module.finrank ℂ ((V i).1.space (some 0)) := by
  have := fun i => finiteDimensional_space (V i) (some 0)
  have hinj : Function.Injective
      (PiTensorProduct.map fun i => ((V i).1.space (some 0)).subtype) := by
    have hsplit (i : Fin n) :=
      ((V i).1.space (some 0)).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
    choose r hr using hsplit
    exact Function.LeftInverse.injective (g := PiTensorProduct.map r) fun x => by
      have hret : PiTensorProduct.map r ∘ₗ
          PiTensorProduct.map (fun i => ((V i).1.space (some 0)).subtype) = LinearMap.id := by
        simp only [← PiTensorProduct.map_comp, hr, PiTensorProduct.map_id]
      exact (LinearMap.congr_fun hret x :)
  rw [T.space_mulAct, LinearMap.finrank_range_of_inj (by
      intro x y hxy; exact hinj (T.injective_tensorMap g hxy)),
    Module.finrank_eq_card_basis
      (Basis.piTensorProduct fun i => Module.finBasis ℂ ((V i).1.space (some 0))),
    Fintype.card_pi]
  simp only [Fintype.card_fin]

/-- The multiplicative unit `1 = ξ₀(∗)` of the `E∞` ring space `ku^{BG}(1₊)` is a line, the image
of the empty tensor power `ℂ`.
Catalogue: ht-con-equivariant-k-theory. -/
theorem finrank_one_space (T : GammaSpace.EquivariantTensorEInfinityRing 𝒰 P) :
    Module.finrank ℂ (T.toEInfinityRingSpace.one.1.space (some 0)) = 1 :=
  (finrank_mulAct T default Fin.elim0).trans (by simp only [Finset.univ_eq_empty,
    Finset.prod_empty])

/-- A binary tensor product in `ku^{BG}(1₊)` multiplies dimensions:
`dim ξ(g; V₀, V₁) = dim V₀ · dim V₁`.
Catalogue: ht-con-equivariant-k-theory. -/
theorem finrank_mulAct_two (T : GammaSpace.EquivariantTensorEInfinityRing 𝒰 P)
    (g : P.mul.ops 2)
    (V : Fin 2 → (GammaSpace.equivariantKTheory 𝒰).obj.obj (FinBasedSet.plus 1)) :
    Module.finrank ℂ ((T.mulAlg.act g V).1.space (some 0)) =
      Module.finrank ℂ ((V 0).1.space (some 0)) * Module.finrank ℂ ((V 1).1.space (some 0)) := by
  rw [finrank_mulAct, Fin.prod_univ_two]

end Structures

end EquivariantKTheorySanity
