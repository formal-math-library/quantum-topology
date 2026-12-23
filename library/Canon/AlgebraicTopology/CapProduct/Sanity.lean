import Canon.AlgebraicTopology.CapProduct
import Canon.Bordism.PoincareDual.Sanity
import Canon.Lemmas.AlgebraicTopology.CapClass

/-!
# Tests for the cap product

* the cap product of the class of any cocycle `α` with the class of any cycle `μ` is the class of
  `α ∩ μ`; hence it exists, is unique, and is additive in both variables;
* `⟨ψ, γ ∩ w⟩ = ⟨ψ ⌣ γ, w⟩`;
* the unit class fixes every homology class, and capping the fundamental class of a closed
  oriented manifold gives the Poincaré dual;
* on the torus, capping the fundamental class with the two winding classes gives `1` and `-1` on
  the other one, so the class is evaluated on back faces.
-/

namespace AlgebraicTopology.CapProductSanity

universe u

open CategoryTheory

variable {X : Type u} [TopologicalSpace X] {p q : ℕ}
  {γ γ' : singularCohomologyB ℤ X ℤ q}
  {w w' : (singularHomologyB ℤ (p + q)).obj (TopCat.of X)}
  {y y' : (singularHomologyB ℤ p).obj (TopCat.of X)}

/-- The homology class of a finitely supported chain. -/
noncomputable def chainClass {d : ℕ} (z : singularChain X d) :
    (singularHomologyB ℤ d).obj (TopCat.of X) :=
  cycleClass ℤ (singularChainComplexB ℤ X) d ((singularChainLinearEquivFinsupp ℤ X d).symm z)

/-- The chain of an element of the cycles has no boundary. -/
theorem boundary_iCycles {d : ℕ} (c : (singularChainComplexB ℤ X).cycles d) :
    singularChainBoundary X d (singularChainLinearEquivFinsupp ℤ X d
      (((singularChainComplexB ℤ X).iCycles d).hom c)) = 0 := by
  cases d with
  | zero => rfl
  | succ n =>
    refine (LinearMap.congr_fun
      (singularChainBoundary_comp_singularChainLinearEquivFinsupp (X := X) n) _).trans ?_
    show singularChainLinearEquivFinsupp ℤ X n _ = 0
    refine (congrArg _ ?_).trans (map_zero _)
    exact congrArg (fun f => f.hom c) ((singularChainComplexB ℤ X).iCycles_d (n + 1) n)

/-- The class of an element of the cycles is the class of its chain. -/
theorem homologyπ_eq {d : ℕ} (c : (singularChainComplexB ℤ X).cycles d) :
    ((singularChainComplexB ℤ X).homologyπ d).hom c =
      chainClass (singularChainLinearEquivFinsupp ℤ X d
        (((singularChainComplexB ℤ X).iCycles d).hom c)) := by
  have h : IsCycle ℤ (singularChainComplexB ℤ X) d
      (((singularChainComplexB ℤ X).iCycles d).hom c) := by
    have h2 := (singularChainComplexB ℤ X).iCycles_d d ((ComplexShape.down ℕ).next d)
    exact congrArg (fun f => f.hom c) h2
  unfold chainClass
  rw [LinearEquiv.symm_apply_apply, cycleClass_of_isCycle ℤ d _ h]
  congr 1
  apply (ModuleCat.mono_iff_injective ((singularChainComplexB ℤ X).iCycles d)).1 inferInstance
  rw [iCycles_moduleCatCyclesIso_inv]

/-- Every homology class is that of a cycle. -/
theorem exists_chain {d : ℕ} (w : (singularHomologyB ℤ d).obj (TopCat.of X)) :
    ∃ z : singularChain X d, singularChainBoundary X d z = 0 ∧ chainClass z = w := by
  obtain ⟨c, hc⟩ := (ModuleCat.epi_iff_surjective _).1
    (inferInstance : Epi ((singularChainComplexB ℤ X).homologyπ d)) w
  exact ⟨_, boundary_iCycles c, (homologyπ_eq c).symm.trans hc⟩

/-- The cap product of the class of a cocycle `α` with that of a cycle `μ` is the class of
`α ∩ μ`, for every choice of representatives. -/
theorem isCapProduct_mk_iff (α : singularCocyclesB ℤ X ℤ q) {μ : singularChain X (p + q)}
    (hμ : singularChainBoundary X (p + q) μ = 0) :
    IsCapProduct (Submodule.Quotient.mk α) (chainClass μ) y ↔
      y = chainClass (capChain p q (p + q) (α : singularCochain X ℤ q) μ) := by
  constructor
  · rintro ⟨α', c, hα, hc, rfl⟩
    rw [homologyπ_eq] at hc
    exact cycleClass_capChain_eq (mem_singularCocycles.1 α'.2) (mem_singularCocycles.1 α.2)
      (singularCohomologyB.mk_eq_mk_iff.1 hα) (boundary_iCycles c) hμ
      ((cycleClass_symm_eq_iff _ _ (boundary_iCycles c) hμ).1 hc)
  · rintro rfl
    obtain ⟨c, hc, hcl⟩ := exists_cycles_iCycles_eq_symm μ hμ
    refine ⟨α, c, rfl, hcl, ?_⟩
    rw [hc, LinearEquiv.apply_symm_apply]
    rfl

/-- Every pair of classes has exactly one cap product. -/
theorem existsUnique_isCapProduct (γ : singularCohomologyB ℤ X ℤ q)
    (w : (singularHomologyB ℤ (p + q)).obj (TopCat.of X)) :
    ∃! y, IsCapProduct γ w y := by
  obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ γ
  obtain ⟨μ, hμ, rfl⟩ := exists_chain w
  exact ⟨_, (isCapProduct_mk_iff α hμ).2 rfl, fun _ h => (isCapProduct_mk_iff α hμ).1 h⟩

theorem eq_of_isCapProduct (h : IsCapProduct γ w y) (h' : IsCapProduct γ w y') : y = y' :=
  (existsUnique_isCapProduct γ w).unique h h'

/-- The cap product of a cocycle and a cycle is a cycle. -/
theorem isCycle_capChain (α : singularCocyclesB ℤ X ℤ q) {μ : singularChain X (p + q)}
    (hμ : singularChainBoundary X (p + q) μ = 0) :
    IsCycle ℤ (singularChainComplexB ℤ X) p ((singularChainLinearEquivFinsupp ℤ X p).symm
      (capChain p q (p + q) (α : singularCochain X ℤ q) μ)) :=
  isCycle_singularChainLinearEquivFinsupp_symm _
    (singularChainBoundary_capChain_eq_zero p q (p + q) rfl _ (mem_singularCocycles.1 α.2) μ hμ)

/-- Additivity in the cohomology class. -/
theorem isCapProduct_add_left (h : IsCapProduct γ w y) (h' : IsCapProduct γ' w y') :
    IsCapProduct (γ + γ') w (y + y') := by
  obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ γ
  obtain ⟨α', rfl⟩ := Submodule.Quotient.mk_surjective _ γ'
  obtain ⟨μ, hμ, rfl⟩ := exists_chain w
  rw [isCapProduct_mk_iff α hμ] at h
  rw [isCapProduct_mk_iff α' hμ] at h'
  refine (isCapProduct_mk_iff (α + α') hμ).2 ?_
  rw [h, h']
  refine (cycleClass_add ℤ p _ _ (isCycle_capChain α hμ) (isCycle_capChain α' hμ)).symm.trans ?_
  rw [← map_add, ← capChain_add_left]
  rfl

/-- Additivity in the homology class. -/
theorem isCapProduct_add_right (h : IsCapProduct γ w y) (h' : IsCapProduct γ w' y') :
    IsCapProduct γ (w + w') (y + y') := by
  obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ γ
  obtain ⟨μ, hμ, rfl⟩ := exists_chain w
  obtain ⟨μ', hμ', rfl⟩ := exists_chain w'
  rw [isCapProduct_mk_iff α hμ] at h
  rw [isCapProduct_mk_iff α hμ'] at h'
  have hs : singularChainBoundary X (p + q) (μ + μ') = 0 := by rw [map_add, hμ, hμ', add_zero]
  have hc : chainClass μ + chainClass μ' = chainClass (μ + μ') := by
    rw [chainClass, chainClass, chainClass, map_add]
    exact (cycleClass_add ℤ _ _ _ (isCycle_singularChainLinearEquivFinsupp_symm μ hμ)
      (isCycle_singularChainLinearEquivFinsupp_symm μ' hμ')).symm
  rw [hc]
  refine (isCapProduct_mk_iff α hs).2 ?_
  rw [h, h', chainClass, chainClass, chainClass, map_add, map_add]
  exact (cycleClass_add ℤ p _ _ (isCycle_capChain α hμ) (isCycle_capChain α hμ')).symm

/-- `0 ∩ w = 0`. -/
theorem isCapProduct_zero_left_iff : IsCapProduct 0 w y ↔ y = 0 := by
  obtain ⟨y₀, hy₀⟩ := (existsUnique_isCapProduct (0 : singularCohomologyB ℤ X ℤ q) w).exists
  have h2 := isCapProduct_add_left hy₀ hy₀
  rw [add_zero] at h2
  have h0 : y₀ = 0 := by simpa using eq_of_isCapProduct h2 hy₀
  exact ⟨fun h => (eq_of_isCapProduct h hy₀).trans h0, fun h => h ▸ h0 ▸ hy₀⟩

/-- The cap product is adjoint to the cup product on the right: `⟨ψ, α ∩ μ⟩ = (ψ ⌣ α)(μ)`. -/
theorem kronecker_eq (α : singularCocyclesB ℤ X ℤ q) {μ : singularChain X (p + q)}
    (hμ : singularChainBoundary X (p + q) μ = 0)
    (h : IsCapProduct (Submodule.Quotient.mk α) (chainClass μ) y)
    (ψ : singularCocyclesB ℤ X ℤ p) :
    singularCohomologyB.kronecker ℤ X ℤ p (Submodule.Quotient.mk ψ) y =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) p q
        (ψ : singularCochain X ℤ p) (α : singularCochain X ℤ q)) μ := by
  rw [(isCapProduct_mk_iff α hμ).1 h, chainClass, kronecker_mk_cycleClass_symm _ _
      (singularChainBoundary_capChain_eq_zero p q (p + q) rfl _ (mem_singularCocycles.1 α.2) μ hμ),
    linearCombination_capChain_eq_cochainCupAux, cochainCup_eq_cochainCupAux]

/-- The unit class fixes every homology class. -/
theorem isCapProduct_one_iff {d : ℕ} (h1 : (fun _ => (1 : ℤ)) ∈ singularCocyclesB ℤ X ℤ 0)
    {w y : (singularHomologyB ℤ d).obj (TopCat.of X)} :
    IsCapProduct (q := 0) (Submodule.Quotient.mk ⟨fun _ => 1, h1⟩) w y ↔ y = w := by
  obtain ⟨μ, hμ, rfl⟩ := exists_chain w
  rw [isCapProduct_mk_iff (q := 0) _ hμ]
  rw [show capChain d 0 (d + 0) (fun _ => (1 : ℤ)) μ = μ from capChain_const_one d μ]

/-- The Poincaré dual is the cap product with the fundamental class. -/
theorem isCapProduct_fundamentalClass_iff {M : BordismB.ClosedOrientedManifold (p + q)}
    {γ : singularCohomologyB ℤ M.carrier ℤ q}
    {y : (singularHomologyB ℤ p).obj (TopCat.of M.carrier)} :
    IsCapProduct γ M.fundamentalClass y ↔ M.IsPoincareDual γ y := by
  obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ γ
  obtain ⟨μ, hμ, hw⟩ := exists_chain (X := M.carrier) M.fundamentalClass
  rw [← hw, isCapProduct_mk_iff α hμ]
  exact (PoincareDualSanity.isPoincareDual_mk_iff_of_cycleClass_eq_fundamentalClass α hμ hw).symm

section Torus

open BordismB Manifold.FlatTorus

variable {y : (singularHomologyB ℤ 1).obj (TopCat.of flatTorus.carrier)}

/-- The first winding class takes the value `1` on the second capped with the torus. -/
theorem kronecker_torus_two
    (h : IsCapProduct (p := 1) (q := 1) (Submodule.Quotient.mk (windingCocycleTwo ℤ))
      flatTorus.fundamentalClass y) :
    singularCohomologyB.kronecker ℤ flatTorus.carrier ℤ 1
      (Submodule.Quotient.mk (windingCocycleOne ℤ)) y = 1 :=
  PoincareDualSanity.kronecker_windingCocycleOne_of_isPoincareDual_windingCocycleTwo
    (isCapProduct_fundamentalClass_iff.1 h)

/-- The second winding class takes the value `-1` on the first capped with the torus: the class is
evaluated on back faces. -/
theorem kronecker_torus_one
    (h : IsCapProduct (p := 1) (q := 1) (Submodule.Quotient.mk (windingCocycleOne ℤ))
      flatTorus.fundamentalClass y) :
    singularCohomologyB.kronecker ℤ flatTorus.carrier ℤ 1
      (Submodule.Quotient.mk (windingCocycleTwo ℤ)) y = -1 :=
  PoincareDualSanity.kronecker_windingCocycleTwo_of_isPoincareDual_windingCocycleOne
    (isCapProduct_fundamentalClass_iff.1 h)

/-- Zero is not the cap product of the second winding class with the torus. -/
theorem not_isCapProduct_torus_zero :
    ¬ IsCapProduct (p := 1) (q := 1) (Submodule.Quotient.mk (windingCocycleTwo ℤ))
      flatTorus.fundamentalClass 0 := fun h =>
  PoincareDualSanity.not_isPoincareDual_windingCocycleTwo_flatTorus.1
    (isCapProduct_fundamentalClass_iff.1 h)

end Torus

end AlgebraicTopology.CapProductSanity
