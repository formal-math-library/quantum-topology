/-
The Euler characteristic theory, a topological quantum field theory in every dimension.
-/
import Canon.Bordism.TQFT
import Canon.Lemmas.Bordism.Category
import Canon.Lemmas.Bordism.EulerChar
import Canon.Lemmas.CategoryTheory.UnitValued
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Analysis.Complex.Exponential

/-!
# The Euler characteristic theory

For complex numbers `κ` and `ℓ` there is a topological quantum field theory `Z_(κ,ℓ)` in every
dimension whose value on every manifold is the complex line, and whose value on a bordism `W`
from `M` to `N` is the multiplication by the exponential of
`κ * (χ(W) - ℓ * χ(M) - (1 - ℓ) * χ(N))`.  It is a functor because the Euler characteristic of
a gluing of `W₁` and `W₂` along `N` is `χ(W₁) + χ(W₂) - χ(N)`, and it is monoidal because the
Euler characteristic of a disjoint union is the sum.

## Main definitions

* `BordismB.eulerWeight κ ℓ W`: the number `exp (κ * (χ(W) - ℓ * χ(M) - (1 - ℓ) * χ(N)))`.
* `BordismB.eulerMap κ ℓ f`: the multiplication by the weight of the bordisms of the class `f`.
* `BordismB.eulerTQFT m κ ℓ`: the theory `Z_(κ,ℓ)` on the closed oriented `m`-manifolds.
-/

open CategoryTheory MonoidalCategory AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

variable {m : ℕ} {M N P M' N' : ClosedOrientedManifold m}

/-- The weight of a bordism `W` from `M` to `N` in the Euler characteristic theory with
parameters `κ` and `ℓ`: the exponential of `κ * (χ(W) - ℓ * χ(M) - (1 - ℓ) * χ(N))`, where `χ`
is the Euler characteristic. -/
def eulerWeight (κ ℓ : ℂ) (W : BordismB M N) : ℂ :=
  Complex.exp (κ * (eulerCharacteristic W.carrier - ℓ * eulerCharacteristic M.carrier -
    (1 - ℓ) * eulerCharacteristic N.carrier))

variable {κ ℓ : ℂ}

/-- Equivalent bordisms have the same weight. -/
theorem eulerWeight_eq_of_equiv {W W' : BordismB M N} (h : W.Equiv W') :
    eulerWeight κ ℓ W = eulerWeight κ ℓ W' := by
  simp only [eulerWeight, h.eulerCharacteristic_eq]

/-- The bordism attached to a diffeomorphism has weight `1`. -/
theorem eulerWeight_ofDiffeo (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) : eulerWeight κ ℓ (ofDiffeo f hf) = 1 := by
  simp only [eulerWeight, eulerCharacteristic_ofDiffeo,
    ← ClosedOrientedManifold.eulerCharacteristic_eq_of_diffeomorph f]
  refine Complex.exp_eq_one_iff.2 ⟨0, ?_⟩
  push_cast
  ring

/-- The cylinder has weight `1`. -/
theorem eulerWeight_cylinder (M : ClosedOrientedManifold m) :
    eulerWeight κ ℓ (cylinder M) = 1 := by
  simp only [eulerWeight, eulerCharacteristic_cylinder]
  refine Complex.exp_eq_one_iff.2 ⟨0, ?_⟩
  push_cast
  ring

/-- The weight of a gluing is the product of the weights. -/
theorem IsGluing.eulerWeight_eq {W₁ : BordismB M N} {W₂ : BordismB N P} {X : BordismB M P}
    {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂) :
    eulerWeight κ ℓ X = eulerWeight κ ℓ W₁ * eulerWeight κ ℓ W₂ := by
  have hc : (eulerCharacteristic X.carrier : ℂ) =
      eulerCharacteristic W₁.carrier + eulerCharacteristic W₂.carrier -
        eulerCharacteristic N.carrier := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast h.eulerCharacteristic_add
  simp only [eulerWeight, ← Complex.exp_add, hc]
  congr 1
  ring

/-- The weight of a disjoint union is the product of the weights. -/
theorem eulerWeight_sum (W : BordismB M N) (W' : BordismB M' N') :
    eulerWeight κ ℓ (W.sum W') = eulerWeight κ ℓ W * eulerWeight κ ℓ W' := by
  simp only [eulerWeight, ← Complex.exp_add, eulerCharacteristic_sum,
    ClosedOrientedManifold.eulerCharacteristic_sum, Int.cast_add]
  congr 1
  ring

/-- The linear map of the Euler characteristic theory on a class of bordisms from `M` to `N`:
the multiplication, on the complex line, by the weight of any bordism of the class. -/
def eulerMap (κ ℓ : ℂ) (f : M ⟶ N) : 𝟙_ (ModuleCat.{0} ℂ) ⟶ 𝟙_ (ModuleCat.{0} ℂ) :=
  Quotient.lift
    (fun W : BordismB M N => ModuleCat.ofHom (eulerWeight κ ℓ W • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)))
    (fun _ _ h => congrArg (fun c : ℂ => ModuleCat.ofHom (c • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)))
      (eulerWeight_eq_of_equiv h)) f

/-- The map of the class of a bordism is the multiplication by its weight. -/
theorem eulerMap_mk (W : BordismB M N) :
    eulerMap κ ℓ (Hom.mk W : M ⟶ N) =
      ModuleCat.ofHom (eulerWeight κ ℓ W • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) :=
  rfl

/-- The composite of the multiplications by `a` and by `b` is the multiplication by `a * b`. -/
theorem ofHom_smul_id_comp (a b : ℂ) :
    (ModuleCat.ofHom (a • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) ≫
      ModuleCat.ofHom (b • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) :
      𝟙_ (ModuleCat.{0} ℂ) ⟶ 𝟙_ (ModuleCat.{0} ℂ)) =
      ModuleCat.ofHom ((a * b) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
  simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
    LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
  ring

/-- The map of an identity is the identity. -/
theorem eulerMap_id (M : ClosedOrientedManifold m) : eulerMap κ ℓ (𝟙 M) = 𝟙 _ := by
  change eulerMap κ ℓ (Hom.mk (cylinder M) : M ⟶ M) = _
  rw [eulerMap_mk, eulerWeight_cylinder, one_smul]
  rfl

/-- The map of a composite is the composite of the maps. -/
theorem eulerMap_comp (f : M ⟶ N) (g : N ⟶ P) :
    eulerMap κ ℓ (f ≫ g) = eulerMap κ ℓ f ≫ eulerMap κ ℓ g := by
  obtain ⟨W₁, rfl⟩ := Hom.exists_rep f
  obtain ⟨W₂, rfl⟩ := Hom.exists_rep g
  have hX : ((Hom.mk W₁ : M ⟶ N) ≫ (Hom.mk W₂ : N ⟶ P) : M ⟶ P) =
      (Hom.mk (glue W₁ W₂) : M ⟶ P) := Hom.mk_comp_mk W₁ W₂
  rw [hX, eulerMap_mk, eulerMap_mk, eulerMap_mk, ofHom_smul_id_comp,
    (isGluing_glue W₁ W₂).eulerWeight_eq]

/-- The map of a disjoint union is the composite of the maps. -/
theorem eulerMap_tensorHom (f : M ⟶ N) (g : M' ⟶ N') :
    eulerMap κ ℓ (f ⊗ₘ g) = eulerMap κ ℓ f ≫ eulerMap κ ℓ g := by
  obtain ⟨W, rfl⟩ := Hom.exists_rep f
  obtain ⟨W', rfl⟩ := Hom.exists_rep g
  change eulerMap κ ℓ (Hom.mk (W.sum W') : M.sum M' ⟶ N.sum N') = _
  rw [eulerMap_mk, eulerMap_mk, eulerMap_mk, ofHom_smul_id_comp, eulerWeight_sum]

/-- The map of the class attached to a diffeomorphism is the identity. -/
theorem eulerMap_ofDiffeo (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) :
    eulerMap κ ℓ (Hom.ofDiffeo f hf : M ⟶ N) = 𝟙 _ := by
  change eulerMap κ ℓ (Hom.mk (ofDiffeo f hf) : M ⟶ N) = _
  rw [eulerMap_mk, eulerWeight_ofDiffeo, one_smul]
  rfl

/-- The **Euler characteristic theory** `Z_(κ,ℓ)` of dimension `m + 1`, for two complex numbers
`κ` and `ℓ`.  It is a closed topological quantum field theory: a symmetric monoidal functor from
the bordism category, whose objects are the closed oriented `m`-manifolds, whose morphisms are
the classes of oriented bordisms of dimension `m + 1` and whose tensor product is the disjoint
union, to the category of complex vector spaces.  Its value on every object is the line `ℂ`.
Its value on the class of a bordism `W` with incoming boundary `M` and outgoing boundary `N` is
the scalar `exp (κ * (χ(W) - ℓ * χ(M) - (1 - ℓ) * χ(N)))`, acting on `ℂ` by multiplication;
`χ` is the Euler characteristic, and the factor `κ` stands before the whole difference.

See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.23
See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.24
See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.23
Convention: the index `m` is the dimension of the objects, so the source's `n` is `m + 1`; `ℓ` is the source's `λ`; `χ` is `AlgebraicTopology.eulerCharacteristic`; the unit comparison is the identity of `ℂ` and the tensor comparisons are the multiplication `ℂ ⊗ ℂ → ℂ`. -/
def eulerTQFT (m : ℕ) (κ ℓ : ℂ) : TQFT m (ModuleCat.{0} ℂ) :=
  .ofBraided (Functor.unitValued (fun f => eulerMap κ ℓ f) eulerMap_id eulerMap_comp)
    (Functor.unitValuedBraided (fun f => eulerMap κ ℓ f) eulerMap_id eulerMap_comp
      eulerMap_tensorHom
      (fun X Y Z => eulerMap_ofDiffeo (ClosedOrientedManifold.sumAssoc X Y Z)
        (ClosedOrientedManifold.preserves_sumAssoc X Y Z))
      (fun X => eulerMap_ofDiffeo (ClosedOrientedManifold.emptySum X)
        (ClosedOrientedManifold.preserves_emptySum X))
      (fun X => eulerMap_ofDiffeo (ClosedOrientedManifold.sumEmpty X)
        (ClosedOrientedManifold.preserves_sumEmpty X))
      (fun X Y => eulerMap_ofDiffeo (ClosedOrientedManifold.sumComm X Y)
        (ClosedOrientedManifold.preserves_sumComm X Y)))

end BordismB
