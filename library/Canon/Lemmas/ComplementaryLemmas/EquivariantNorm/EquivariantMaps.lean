import Canon.Lemmas.ComplementaryLemmas.EquivariantNorm.Formula

/-!
# The norm among the equivariant maps

A commutative algebra `R` over `ℚ` with an action of a group that permutes `n` places freely and
transitively has many equivariant maps `R ⊗ ⋯ ⊗ R ⟶ R`. The norm is `r₁ ⊗ ⋯ ⊗ rₙ ↦ ∏ⱼ εⱼ(rⱼ)`.

## Main results

* `ComplementaryLemmas.EquivariantNorm.equivariantMap`: an equivariant map as a map of functors on the
  group.
* `ComplementaryLemmas.EquivariantNorm.isEquivariantNorm_equivariantMap_iff`: which equivariant maps are
  norms.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
open SSet hiding Fam
open InfinityCat FoundationalLemmas.TensorPresentable RatVect
open InfinityCat.FurtherTheory.RationalAlgebra
open PiTensorProduct (tprod)
open scoped TensorProduct

noncomputable section

namespace ComplementaryLemmas.EquivariantNorm

variable {G : Type 1} [Group G]

attribute [local instance] uliftCategory

/-- The nerve of a functor from the category of a group to the vector spaces. -/
def repMap (F : SingleObj G ⥤ Vect) : nerve (SingleObj G) ⟶ nerve Vect where
  app _ := ↾fun s => s ⋙ F

/-- The lift of the objects to the next universe. -/
def liftObjects : nerve (SingleObj G) ⟶ nerve (ULift.{1} (SingleObj G)) where
  app _ := ↾fun s => s ⋙ ULift.upFunctor

/-- The homotopy of a natural transformation of such functors. -/
def repHomotopy {F F' : SingleObj G ⥤ Vect} (α : F ⟶ F') :
    nerve (SingleObj G) ⊗ Δ[1] ⟶ nerve Vect :=
  liftObjects ▷ Δ[1] ≫ nerveHomotopyLift (Functor.whiskerLeft ULift.downFunctor α)

section

variable {F F' : SingleObj G ⥤ Vect} (α : F ⟶ F')

theorem ι₀_repHomotopy : ι₀ ≫ repHomotopy α = repMap F := by
  rw [repHomotopy, ι₀_comp_assoc, ι₀_nerveHomotopyLift]
  rfl

theorem ι₁_repHomotopy : ι₁ ≫ repHomotopy α = repMap F' := by
  rw [repHomotopy, ι₁_comp_assoc, ι₁_nerveHomotopyLift]
  rfl

end

variable {n : ℕ} (ρ : G →* Equiv.Perm (Fin n)) (R : Type) [CommRing R]
  [Algebra ℚ R] [MulSemiringAction G R]

/-- The tensor power of `R` with the permutations of its factors. -/
abbrev permuted : SingleObj G ⥤ Vect :=
  (𝟭 _).prod' ((Functor.const _).obj (ModuleCat.of ℚ R)) ⋙ tensorPower ρ

variable (G) in
/-- The vector space `R` with the action of the group. -/
def acted : SingleObj G ⥤ Vect where
  obj _ := ModuleCat.of ℚ R
  map g := ModuleCat.ofHom (act R g)
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun x => one_smul G x)
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext fun x => mul_smul g f x)

variable {ρ R} in
/-- The homotopy of an equivariant map from the tensor power of `R` to `R`. -/
def equivariantMap {ν : (⨂[ℚ] _ : Fin n, R) →ₗ[ℚ] R}
    (hν : ∀ (g : G) (r : Fin n → R), ν (tprod ℚ (r ∘ (ρ g).symm)) = g • ν (tprod ℚ r)) :
    nerve (SingleObj G) ⊗ Δ[1] ⟶ underlyingCategory vectorSpaces :=
  repHomotopy (F := permuted ρ R) (F' := acted G R)
    { app _ := ModuleCat.ofHom ν
      naturality _ _ g := ModuleCat.hom_ext (PiTensorProduct.ext (MultilinearMap.ext fun x =>
        (congrArg ν (permuteMap_tprod (ρ g) _ x)).trans (hν g x))) } ≫ vectIso.hom

variable {ρ R} {ν : (⨂[ℚ] _ : Fin n, R) →ₗ[ℚ] R}
  (hν : ∀ (g : G) (r : Fin n → R), ν (tprod ℚ (r ∘ (ρ g).symm)) = g • ν (tprod ℚ r))

theorem ι₀_equivariantMap : ι₀ ≫ equivariantMap hν =
    lift (𝟙 _) (SSet.const (InducedTuple.underlying (actionAlgebra G R))) ≫
      (tensorPowers ρ).tensor := by
  have h : SSet.const (InducedTuple.underlying (actionAlgebra G R)) ≫ vectIso.inv =
      SSet.const (X := nerve (SingleObj G)) (nerveEquiv.symm (ModuleCat.of ℚ R)) :=
    (const_comp _ _).trans (congrArg SSet.const (vectIso_inv_underlying G R))
  have h' : lift (𝟙 (nerve (SingleObj G))) (SSet.const (InducedTuple.underlying
      (actionAlgebra G R))) ≫ pairs =
        lift (𝟙 _) (SSet.const (nerveEquiv.symm (ModuleCat.of ℚ R))) ≫ nervePair := by
    rw [pairs, lift_whiskerLeft_assoc, h]
  rw [equivariantMap, ← Category.assoc, ι₀_repHomotopy]
  refine Eq.trans ?_ (congrArg (· ≫ nerveMapLift (tensorPower ρ) ≫ vectIso.hom) h').symm
  rfl

theorem ι₁_equivariantMap : ι₁ ≫ equivariantMap hν =
    actionAlgebra G R ≫ commAlgebraForget vectorSpaces := by
  rw [equivariantMap, ← Category.assoc, ι₁_repHomotopy]
  refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans (comp_commAlgebraForget_actionAlgebra G R)).symm
  refine ((Category.assoc _ _ _).trans (congrArg (repMap (acted G R) ≫ ·) vectIso_hom_ι)).trans ?_
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun s => ?_
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j f => heq_of_eq ?_
  refine RatVect.hom_ext rfl fun (k : Fin 1) x => ?_
  obtain rfl := Subsingleton.elim k 0
  exact (congrArg (fun r : R => (s.map f : G) • r) (Fintype.prod_subsingleton
    (fun i : Over (𝟙 (FinPtd.of.{1} 1)) 0 => x ⟨i.1, i.2⟩) ⟨0, rfl⟩)).symm

/-- The edge of the homotopy of an equivariant map. -/
theorem equivariantMap_edge : vectIso.inv.app _ (SSet.yonedaEquiv
    (lift (SSet.const (baseVertex G)) (𝟙 Δ[1]) ≫ equivariantMap hν)) =
      ComposableArrows.mk₁ (ModuleCat.ofHom ν) := by
  rw [equivariantMap, ← Category.assoc, yonedaEquiv_comp, inv_hom_app, repHomotopy,
    component_whiskerRight]
  exact component_nerveHomotopyLift _ (ULift.up (SingleObj.star G))

/-- The product of the translates is equivariant. -/
theorem normMap_comp {i : Fin n} {ε : Fin n ≃ G} (hε : ∀ j, ρ (ε j) i = j) (g : G) (r : Fin n → R) :
    normMap R ε (tprod ℚ (r ∘ (ρ g).symm)) = g • normMap R ε (tprod ℚ r) := by
  have h (j : Fin n) : ε (ρ g j) = g * ε j := by
    obtain ⟨k, hk⟩ := ε.surjective (g * ε j)
    rw [← hk, ← hε k, hk, map_mul, Equiv.Perm.mul_apply, hε]
  rw [normMap_tprod, normMap_tprod, Finset.smul_prod', ← Equiv.prod_comp (ρ g)]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [h, mul_smul, Function.comp_apply, Equiv.symm_apply_apply]

/-- **An equivariant map `R ⊗ ⋯ ⊗ R ⟶ R` is the norm if and only if it sends `r₁ ⊗ ⋯ ⊗ rₙ` to
`∏ⱼ εⱼ(rⱼ)`, where `εⱼ` takes the place `i` to the place `j`.** -/
theorem isEquivariantNorm_equivariantMap_iff {i : Fin n} {ε : Fin n ≃ G}
    (hε : ∀ j, ρ (ε j) i = j) :
    IsEquivariantNorm (tensorPowers ρ) i (actionAlgebra G R) (equivariantMap hν) ↔
      ∀ r : Fin n → R, ν (tprod ℚ r) = ∏ j, ε j • r j := by
  rw [isEquivariantNorm_iff hε (ι₀_equivariantMap hν) (ι₁_equivariantMap hν), equivariantMap_edge]
  refine ⟨fun h r => ?_, fun h => congrArg (fun φ => ComposableArrows.mk₁ (ModuleCat.ofHom φ))
    (PiTensorProduct.ext (MultilinearMap.ext fun r => (h r).trans (normMap_tprod _ _).symm))⟩
  exact (congrArg (fun φ => φ.hom (tprod ℚ r)) (mk₁_injective h)).trans (normMap_tprod _ _)

/-- The product of the translates is the norm. -/
theorem isEquivariantNorm_normMap {i : Fin n} {ε : Fin n ≃ G} (hε : ∀ j, ρ (ε j) i = j) :
    IsEquivariantNorm (tensorPowers ρ) i (actionAlgebra G R)
      (equivariantMap (normMap_comp (R := R) hε)) :=
  (isEquivariantNorm_equivariantMap_iff _ hε).2 (normMap_tprod ε)

end ComplementaryLemmas.EquivariantNorm
