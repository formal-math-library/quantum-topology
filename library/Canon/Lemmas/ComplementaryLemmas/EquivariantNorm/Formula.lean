import Canon.Lemmas.ComplementaryLemmas.EquivariantNorm.Value

/-!
# The formula for the norm of a commutative algebra over the rational numbers

## Main results

* `ComplementaryLemmas.EquivariantNorm.isEquivariantNorm_iff`: a map is the norm if and only if it sends
  `r₁ ⊗ ⋯ ⊗ rₙ` to `∏ⱼ εⱼ(rⱼ)`.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
open SSet hiding Fam
open InfinityCat FoundationalLemmas.TensorPresentable RatVect
open InfinityCat.FurtherTheory.RationalAlgebra
open scoped TensorProduct

noncomputable section

namespace ComplementaryLemmas.EquivariantNorm

section Naturality

universe v u

variable {D : Type u} [Category.{v} D] {X : SSet.{max u v}} (H : X ⊗ Δ[1] ⟶ nerve D) {x : X _⦋0⦌}
  {e : X _⦋1⦌} {a b : D} {u : a ⟶ b} {f : a ⟶ a} {g : b ⟶ b}

/-- A homotopy to a nerve is natural along a loop. -/
theorem comp_eq_comp_of_homotopy (h₁ : X.δ 1 e = x) (h₀ : X.δ 0 e = x)
    (hu : SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H) = ComposableArrows.mk₁ u)
    (hf : (ι₀ ≫ H).app _ e = ComposableArrows.mk₁ f)
    (hg : (ι₁ ≫ H).app _ e = ComposableArrows.mk₁ g) : f ≫ u = u ≫ g := by
  rw [component_eq_app_σ] at hu
  refine mk₁_injective ((δ_one_eq_comp (t := H.app _ (cylinderUpper e)) ?_ ?_).symm.trans
    (Eq.trans ?_ (δ_one_eq_comp (t := H.app _ (cylinderLower e)) ?_ ?_)))
  · rw [← δ_naturality_apply, δ_two_cylinderUpper]
    exact hf
  · rw [← δ_naturality_apply, δ_zero_cylinderUpper, h₀]
    exact hu
  · rw [← δ_naturality_apply, ← δ_naturality_apply, δ_one_cylinderUpper, δ_one_cylinderLower]
  · rw [← δ_naturality_apply, δ_two_cylinderLower, h₁]
    exact hu
  · rw [← δ_naturality_apply, δ_zero_cylinderLower]
    exact hg

end Naturality

variable {G : Type 1} [Group G] {n : ℕ} {ρ : G →* Equiv.Perm (Fin n)} {R : Type} [CommRing R]
  [Algebra ℚ R] [MulSemiringAction G R]

/-- The faces of a family of triangles at a vertex. -/
theorem δ_component {B X : SSet.{1}} (φ : B ⊗ Δ[2] ⟶ X) (b : B _⦋0⦌) (j : Fin 3) :
    X.δ j (SSet.yonedaEquiv (lift (SSet.const b) (𝟙 Δ[2]) ≫ φ)) =
      SSet.yonedaEquiv (lift (SSet.const b) (𝟙 Δ[1]) ≫ (B ◁ stdSimplex.δ j) ≫ φ) := by
  rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, comp_lift, comp_const, Category.comp_id,
    lift_whiskerLeft_assoc, Category.id_comp]

/-- The edges at the base vertex at which the algebra multiplies. -/
theorem actionFamily_component {k l : ℕ} (α : FinPtd.of.{1} k ⟶ FinPtd.of l)
    {f : Δ[1] ⟶ finPointedNerve.{1}}
    (hf : nfinIso.inv.app _ (SSet.yonedaEquiv f) = ComposableArrows.mk₁ α) :
    SSet.yonedaEquiv (lift f (SSet.const (baseVertex G)) ≫ actionFamily G R) =
      ComposableArrows.mk₁ (multiply R α (1 : G)) := by
  refine Eq.trans ?_ (actionFamily_edge (R := R) α (1 : G) hf)
  rw [yonedaEquiv_comp]
  exact congrArg ((actionFamily G R).app _) (Prod.ext rfl (ComposableArrows.ext₁ rfl rfl
    ((Category.id_comp _).trans (Category.comp_id _)).symm))

/-- A norm is the map `r₁ ⊗ ⋯ ⊗ rₙ ↦ ∏ⱼ εⱼ(rⱼ)`. -/
theorem norm_edge {i : Fin n} {norm : nerve (SingleObj G) ⊗ Δ[1] ⟶ underlyingCategory vectorSpaces}
    (h : IsEquivariantNorm (tensorPowers ρ) i (actionAlgebra G R) norm) {ε : Fin n → G}
    (hε : ∀ j, ρ (ε j) i = j) :
    vectIso.inv.app _ (SSet.yonedaEquiv (lift (SSet.const (baseVertex G)) (𝟙 Δ[1]) ≫ norm)) =
      ComposableArrows.mk₁ (ModuleCat.ofHom (normMap R ε)) := by
  obtain ⟨σ, τ, ω, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := h.exists_factorisation
  have hA : commAlgebraFamily (actionAlgebra G R) = actionFamily G R :=
    uncurry_ofFamily _ _ _
  obtain ⟨u, hu, hu'⟩ := exists_δ_two_eq (h₇.trans (by
    rw [hA]
    refine actionFamily_component (FinPtd.rho.{1} n i) ?_
    rw [Equiv.apply_symm_apply, ← nfinIso_hom_rho, inv_hom_app]
    rfl)) (h₈.trans (component_edge ρ i))
  replace hu := h₆.symm.trans hu
  have hι₀ : ι₀ ≫ nerve (SingleObj G) ◁ SSet.stdSimplex.δ 2 ≫ σ = lift (𝟙 _)
      (SSet.const (InducedTuple.underlying (actionAlgebra G R))) ≫ (tensorPowers ρ).tuple := by
    rw [← InducedTuple.ι₀_whiskerLeft_δ_one, h₅, InducedTuple.ι₀_whiskerLeft_δ_one, h₃]
    exact InducedTuple.ι₀_foldAt _ _
  have hι₁ : ι₁ ≫ nerve (SingleObj G) ◁ SSet.stdSimplex.δ 2 ≫ σ =
      lift (permNerveMap ρ) (𝟙 _) ≫ actionFamily G R := by
    rw [← InducedTuple.ι₀_whiskerLeft_δ_zero, h₂, hA, ← Category.assoc, comp_lift, ι₀_fst]
    exact congrArg (fun φ => lift φ _ ≫ _) (InducedTuple.ι₀_foldAt_comp (tensorPowers ρ) _)
  have hnat (g : G) : permute ρ R g ≫ u = u ≫ multiply R (fun k : Fin n => some (ρ g k)) g := by
    refine comp_eq_comp_of_homotopy _ (δ_loop g 1) (δ_loop g 0) hu ?_ ?_
    · rw [hι₀]
      exact tuple_edge g
    · rw [hι₁]
      exact actionFamily_edge _ g (ComposableArrows.ext₁ rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm)
  have hσ₁ := δ_one_eq_comp ((δ_component σ (baseVertex G) 2).trans hu)
    (g := multiply R (FinPtd.fold.{1} n) (1 : G)) ((δ_component σ (baseVertex G) 0).trans (by
      rw [h₂, hA, ← Category.assoc, comp_lift, lift_fst]
      refine actionFamily_component _ ?_
      rw [← Category.assoc, yonedaEquiv_comp]
      refine (congrArg (fun s => nfinIso.inv.app (op ⦋1⦌) (vectorSpaces.app _ s))
        (foldAt_edge (R := R) ρ)).trans ?_
      exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm))
  obtain ⟨f, hf, hf'⟩ := exists_δ_zero_eq ((δ_component τ (baseVertex G) 2).trans (by
    rw [h₃]
    exact foldAt_edge (R := R) ρ)) (((δ_component τ (baseVertex G) 1).trans (by
      rw [← h₅, δ_component])).trans hσ₁)
  obtain ⟨ν, hν, rfl⟩ := exists_single_map (V := ModuleCat.of ℚ (⨂[ℚ] _ : Fin n, R))
    (W := ModuleCat.of ℚ R) (f := f) (e := vectIso.inv.app _
      (SSet.yonedaEquiv (lift (SSet.const (baseVertex G)) (𝟙 Δ[1]) ≫ norm))) (by
    refine Eq.trans ?_ ((δ_component τ (baseVertex G) 0).symm.trans hf)
    rw [h₄, ← Category.assoc, yonedaEquiv_comp, ← vectIso_inv_comp]
    rfl)
  rw [hν, eq_normMap hu' hnat hf' hε]

/-- **The norm of a commutative algebra over the rational numbers with an action of a group is the
map `r₁ ⊗ ⋯ ⊗ rₙ ↦ ∏ⱼ εⱼ(rⱼ)`, where `εⱼ` takes the place `i` to the place `j`.** -/
theorem isEquivariantNorm_iff {i : Fin n} {ε : Fin n ≃ G} (hε : ∀ j, ρ (ε j) i = j)
    {norm : nerve (SingleObj G) ⊗ Δ[1] ⟶ underlyingCategory vectorSpaces}
    (h₀ : ι₀ ≫ norm = lift (𝟙 _) (SSet.const (InducedTuple.underlying (actionAlgebra G R))) ≫
      (tensorPowers ρ).tensor)
    (h₁ : ι₁ ≫ norm = actionAlgebra G R ≫ commAlgebraForget vectorSpaces) :
    IsEquivariantNorm (tensorPowers ρ) i (actionAlgebra G R) norm ↔
      vectIso.inv.app _ (SSet.yonedaEquiv (lift (SSet.const (baseVertex G)) (𝟙 Δ[1]) ≫ norm)) =
        ComposableArrows.mk₁ (ModuleCat.ofHom (normMap R ε)) := by
  refine ⟨fun h => norm_edge h hε, fun h => ?_⟩
  obtain ⟨norm', h', h₀', h₁'⟩ := InducedTuple.exists_isEquivariantNorm (tensorPowers ρ)
    (actionAlgebra G R) isSymmetricMonoidalInfinityCategory_vectorSpaces.2 hε
  suffices e : norm = norm' from e ▸ h'
  rw [← cancel_mono vectIso.inv]
  refine cylinder_hom_ext ?_ ?_ fun x => ?_
  · rw [← Category.assoc, ← Category.assoc, h₀, h₀']
  · rw [← Category.assoc, ← Category.assoc, h₁, h₁']
  · obtain rfl : x = baseVertex G := ComposableArrows.ext₀ rfl
    rw [← component_eq_app_σ, ← component_eq_app_σ, ← Category.assoc, ← Category.assoc]
    exact (yonedaEquiv_comp _ _).trans
      ((h.trans (norm_edge h' hε).symm).trans (yonedaEquiv_comp _ _).symm)

end ComplementaryLemmas.EquivariantNorm
