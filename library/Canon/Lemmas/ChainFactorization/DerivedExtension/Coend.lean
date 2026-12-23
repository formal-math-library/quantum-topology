/-
Maps out of and between tensor products over a dg category.
-/
import Canon.ChainFactorization.DGModule

/-!
# Maps of tensor products over a dg category

The tensor product `P ⊗_A N` of a contravariant dg functor and a left module is functorial in both
arguments, and a linear map out of it is determined on classes of pairs.

* `ChainFactorization.DerivedExtension.coend_hom_ext`, `coendDesc`: maps out of `P ⊗_A N`.
* `ChainFactorization.DerivedExtension.coendMapRight`: the map given by a morphism of left modules,
  a chain map that commutes with the maps given by transformations in the other argument.
-/

universe w u v

noncomputable section

namespace ChainFactorization.DerivedExtension

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory
open scoped TensorProduct

variable {R : Type w} [CommRing R] {A : Type u} [Category.{v} A] [Preadditive A] [Linear R A]
  [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A]
  {P P' : ContravariantFunctor.{w, u, v, u} R A} {N N' : LeftModule.{w, v, u, u} R A}

/-- Linear maps out of the tensor product that agree on classes of pairs agree. -/
theorem coend_hom_ext {M : Type*} [AddCommMonoid M] [Module R M]
    {f g : coendModule P N →ₗ[R] M}
    (h : ∀ (a : A) (p : ℤ) (x : P.obj a), x ∈ P.deg a p → ∀ y,
      f (coendClass P N a x y) = g (coendClass P N a x y)) : f = g :=
  LinearMap.ext fun z => coend_induction P N (C := fun z => f z = g z) (by simp)
    (fun hx _ => h _ _ _ hx _) (fun a b ha hb => by rw [map_add, map_add, ha, hb]) z

open scoped Classical in
/-- The map out of the tensor product given by balanced bilinear maps. -/
def coendDesc {M : Type*} [AddCommGroup M] [Module R M] (β : ∀ a, P.obj a →ₗ[R] N.obj a →ₗ[R] M)
    (h : ∀ {a b : A} (φ : a ⟶ b) (x : P.obj b) (y : N.obj a),
      β a (P.act φ x) y = β b x (N.act φ y)) : coendModule P N →ₗ[R] M :=
  (coendRelations P N).liftQ (DirectSum.toModule R A M fun a => TensorProduct.lift (β a))
    (Submodule.span_le.2 (by
      rintro _ ⟨a, b, φ, x, y, rfl⟩
      simp [h]))

@[simp]
theorem coendDesc_coendClass {M : Type*} [AddCommGroup M] [Module R M]
    (β : ∀ a, P.obj a →ₗ[R] N.obj a →ₗ[R] M)
    (h : ∀ {a b : A} (φ : a ⟶ b) (x : P.obj b) (y : N.obj a),
      β a (P.act φ x) y = β b x (N.act φ y)) (a : A) (x : P.obj a) (y : N.obj a) :
    coendDesc β h (coendClass P N a x y) = β a x y := by
  classical
  rw [coendDesc, coendClass_apply, Submodule.mkQ_apply]
  exact (Submodule.liftQ_apply _ _ _).trans (by simp)

@[simp]
theorem coendMap_coendClass (g : ContravariantFunctor.Hom P P') (a : A) (x : P.obj a)
    (y : N.obj a) :
    coendMap N g (coendClass P N a x y) = coendClass P' N a (g.app a x) y := by
  classical
  rw [coendMap, coendClass_apply, coendClass_apply, Submodule.mkQ_apply, Submodule.mapQ_apply]
  simp [sumMap]

/-- The maps of tensor products commute with the differentials. -/
theorem coendD_coendMap (g : ContravariantFunctor.Hom P P') (z : coendModule P N) :
    coendD P' N (coendMap N g z) = coendMap N g (coendD P N z) := by
  refine LinearMap.congr_fun (coend_hom_ext (f := coendD P' N ∘ₗ coendMap N g)
    (g := coendMap N g ∘ₗ coendD P N) fun a p x hx y => ?_) z
  simp [coendD_coendClass P N hx, coendD_coendClass P' N (g.app_mem hx), g.d_app, Units.smul_def]

variable (P) in
/-- The map `P ⊗_A N ⟶ P ⊗_A N'` that a morphism of left modules gives. -/
def coendMapRight (φ : N ⟶ N') : coendModule P N →ₗ[R] coendModule P N' :=
  coendDesc (fun a => (coendClass P N' a).compl₂ (φ.app a))
    fun ψ x y => by simp [coendClass_act, φ.app_act]

@[simp]
theorem coendMapRight_coendClass (φ : N ⟶ N') (a : A) (x : P.obj a) (y : N.obj a) :
    coendMapRight P φ (coendClass P N a x y) = coendClass P N' a x (φ.app a y) :=
  coendDesc_coendClass _ (fun ψ x y => by simp [coendClass_act, φ.app_act]) a x y

variable (P) in
/-- The map given by a morphism of left modules commutes with the differentials. -/
theorem coendD_coendMapRight (φ : N ⟶ N') (z : coendModule P N) :
    coendD P N' (coendMapRight P φ z) = coendMapRight P φ (coendD P N z) := by
  refine LinearMap.congr_fun (coend_hom_ext (f := coendD P N' ∘ₗ coendMapRight P φ)
    (g := coendMapRight P φ ∘ₗ coendD P N) fun a p x hx y => ?_) z
  simp [coendD_coendClass P N hx, coendD_coendClass P N' hx, φ.d_app, Units.smul_def]

/-- The maps in the two arguments commute. -/
theorem coendMap_coendMapRight (g : ContravariantFunctor.Hom P P') (φ : N ⟶ N')
    (z : coendModule P N) :
    coendMap N' g (coendMapRight P φ z) = coendMapRight P' φ (coendMap N g z) := by
  refine LinearMap.congr_fun (coend_hom_ext (f := coendMap N' g ∘ₗ coendMapRight P φ)
    (g := coendMapRight P' φ ∘ₗ coendMap N g) fun a p x _ y => ?_) z
  simp

end ChainFactorization.DerivedExtension
