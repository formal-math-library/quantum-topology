import Canon.RingTheory.Valuation.AffinoidAlgebra
import Canon.AlgebraicGeometry.Adic.ContinuousValuation
import Mathlib.Algebra.Category.ModuleCat.Presheaf
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Topology.Algebra.Ring.Ideal

noncomputable section

open CategoryTheory Opposite TensorProduct

universe u

namespace AffinoidAlgebra

variable {k : Type u} [NormedField k] [IsUltrametricDist k] [IsNonarchimedeanField k]
  {A : Type u} [CommRing A] [TopologicalSpace A] [Algebra k A]

/-- A map `φ : (A, A⁺) → (B, B⁺)` of affinoid `k`-algebras of topologically finite type is étale
(`Spa(B, B⁺) → Spa(A, A⁺)` is an affinoid étale map): `φ` is continuous and for every affinoid
`k`-algebra `C` of topologically finite type, ideal `I ⊆ C` with `I² = 0`, and continuous
`χ : A → C`, `ψ : B → C/I` with `ψ ∘ φ = χ mod I`, there is a unique continuous `θ : B → C` with
`θ mod I = ψ` and `θ ∘ φ = χ`.
See more: Scholze, *p-adic Hodge theory for rigid-analytic varieties*, Proposition 9.2 (i),
construction.
Catalogue: nt-con-etale-sheafification-of-a-coherent-module-on-an-affinoid-adi. -/
def IsEtale {B : Type u} [CommRing B] [TopologicalSpace B] [Algebra k B]
    (P : AffinoidAlgebra k A) (Q : AffinoidAlgebra k B) (φ : A →ₐ[k] B) : Prop :=
  P.IsTopologicallyFiniteType ∧ Q.IsTopologicallyFiniteType ∧ Continuous φ ∧
    ∀ (C : Type u) [CommRing C] [TopologicalSpace C] [Algebra k C] (R : AffinoidAlgebra k C),
      R.IsTopologicallyFiniteType → ∀ I : Ideal C, I ^ 2 = ⊥ →
      ∀ (χ : A →ₐ[k] C) (ψ : B →ₐ[k] C ⧸ I), Continuous χ → Continuous ψ →
        ψ.comp φ = (Ideal.Quotient.mkₐ k I).comp χ →
        ∃! θ : B →ₐ[k] C, Continuous θ ∧ (Ideal.Quotient.mkₐ k I).comp θ = ψ ∧ θ.comp φ = χ

variable (P : AffinoidAlgebra k A)

/-- An object of the affinoid étale site of `X = Spa(A, A⁺)`: an affinoid étale map
`U = Spa(B, B⁺) → X`, given by an affinoid `k`-algebra `(B, B⁺)` and an étale `φ : A → B`.
See more: Scholze, *p-adic Hodge theory for rigid-analytic varieties*, Proposition 9.2 (i),
construction.
Catalogue: nt-con-etale-sheafification-of-a-coherent-module-on-an-affinoid-adi. -/
structure EtaleOver where
  /-- The ring `B = 𝒪_U(U)`. -/
  B : Type u
  [commRing : CommRing B]
  [topologicalSpace : TopologicalSpace B]
  [algebra : Algebra k B]
  /-- The affinoid `k`-algebra `(B, B⁺)`. -/
  Q : AffinoidAlgebra k B
  /-- The map `A = 𝒪_X(X) → B` inducing `U → X`. -/
  φ : A →ₐ[k] B
  /-- `U → X` is étale. -/
  isEtale : P.IsEtale Q φ

attribute [instance] EtaleOver.commRing EtaleOver.topologicalSpace EtaleOver.algebra

namespace EtaleOver

variable {P}

/-- `B = 𝒪_U(U)` is an `A`-algebra through `φ : A → B`.
See more: Scholze, *p-adic Hodge theory for rigid-analytic varieties*, Proposition 9.2 (i),
construction.
Catalogue: nt-con-etale-sheafification-of-a-coherent-module-on-an-affinoid-adi. -/
instance (U : P.EtaleOver) : Algebra A U.B :=
  U.φ.toRingHom.toAlgebra

/-- A morphism `U → V` over `X` of the affinoid étale site: a continuous `A`-algebra map
`𝒪_V(V) → 𝒪_U(U)`.
See more: Scholze, *p-adic Hodge theory for rigid-analytic varieties*, Proposition 9.2 (i),
construction.
Catalogue: nt-con-etale-sheafification-of-a-coherent-module-on-an-affinoid-adi. -/
@[ext]
structure Hom (U V : P.EtaleOver) where
  /-- The map `𝒪_V(V) → 𝒪_U(U)`. -/
  toAlgHom : V.B →ₐ[A] U.B
  continuous_toAlgHom : Continuous toAlgHom

/-- The affinoid étale site of `X` as a category: composition of maps over `X`.
See more: Scholze, *p-adic Hodge theory for rigid-analytic varieties*, Proposition 9.2 (i),
construction.
Catalogue: nt-con-etale-sheafification-of-a-coherent-module-on-an-affinoid-adi. -/
instance : Category P.EtaleOver where
  Hom := Hom
  id U := ⟨AlgHom.id A U.B, continuous_id⟩
  comp f g := ⟨f.toAlgHom.comp g.toAlgHom, f.continuous_toAlgHom.comp g.continuous_toAlgHom⟩
  id_comp f := Hom.ext (AlgHom.comp_id f.toAlgHom)
  comp_id f := Hom.ext (AlgHom.id_comp f.toAlgHom)
  assoc _ _ _ := Hom.ext (AlgHom.comp_assoc _ _ _)

/-- The identity of `U` is the identity of `𝒪_U(U)`.
See more: Scholze, *p-adic Hodge theory for rigid-analytic varieties*, Proposition 9.2 (i),
construction.
Catalogue: nt-con-etale-sheafification-of-a-coherent-module-on-an-affinoid-adi. -/
@[simp]
lemma id_toAlgHom (U : P.EtaleOver) : Hom.toAlgHom (𝟙 U : U ⟶ U) = AlgHom.id A U.B :=
  rfl

/-- Composition `U → V → W` is composition `𝒪_W(W) → 𝒪_V(V) → 𝒪_U(U)`.
See more: Scholze, *p-adic Hodge theory for rigid-analytic varieties*, Proposition 9.2 (i),
construction.
Catalogue: nt-con-etale-sheafification-of-a-coherent-module-on-an-affinoid-adi. -/
@[simp]
lemma comp_toAlgHom {U V W : P.EtaleOver} (f : U ⟶ V) (g : V ⟶ W) :
    Hom.toAlgHom (f ≫ g) = (Hom.toAlgHom f).comp (Hom.toAlgHom g) :=
  rfl

/-- A family `(fᵢ : Vᵢ → U)ᵢ` of the affinoid étale site is a covering if it is jointly
surjective: every `x ∈ Spa(𝒪_U(U), 𝒪_U⁺(U))` is `fᵢ(y)` for some `i` and `y ∈ Vᵢ`, i.e.
`|fᵢ(a)(y)| ≤ |fᵢ(b)(y)| ↔ |a(x)| ≤ |b(x)|` for all `a, b`.
See more: Scholze, *p-adic Hodge theory for rigid-analytic varieties*, Proposition 9.2 (i),
construction.
Catalogue: nt-con-etale-sheafification-of-a-coherent-module-on-an-affinoid-adi. -/
def IsCovering {U : P.EtaleOver} {ι : Type*} (V : ι → P.EtaleOver) (f : ∀ i, V i ⟶ U) : Prop :=
  ∀ x : Spa U.Q.toHuberPair, ∃ (i : ι) (y : Spa (V i).Q.toHuberPair),
    ∀ a b : U.B, y.1.vle (Hom.toAlgHom (f i) a) (Hom.toAlgHom (f i) b) ↔ x.1.vle a b

variable (P) in
/-- The structure presheaf `𝒪_{X_ét}` on the affinoid étale site: `U ↦ 𝒪_U(U) = B`.
See more: Scholze, *p-adic Hodge theory for rigid-analytic varieties*, Proposition 9.2 (i),
construction.
Catalogue: nt-con-etale-sheafification-of-a-coherent-module-on-an-affinoid-adi. -/
def structurePresheaf : P.EtaleOverᵒᵖ ⥤ CommRingCat.{u} where
  obj U := CommRingCat.of U.unop.B
  map f := CommRingCat.ofHom (Hom.toAlgHom f.unop).toRingHom
  map_id _ := rfl
  map_comp _ _ := rfl

end EtaleOver

variable (M : Type u) [AddCommGroup M] [Module A M]

/-- The étale sheafification `F_ét` of the coherent module `F` with `F(X) = M` on the affinoid
`X = Spa(A, A⁺)`: the presheaf of `𝒪_{X_ét}`-modules `U ↦ 𝒪_U(U) ⊗_{𝒪_X(X)} F(X) = B ⊗_A M`,
with restriction `b ⊗ m ↦ f(b) ⊗ m` along `f : 𝒪_U(U) → 𝒪_V(V)`.
See more: Scholze, *p-adic Hodge theory for rigid-analytic varieties*, Proposition 9.2 (i),
construction.
Catalogue: nt-con-etale-sheafification-of-a-coherent-module-on-an-affinoid-adi. -/
def etaleSheafification [Module.Finite A M] :
    PresheafOfModules.{u} (EtaleOver.structurePresheaf P ⋙ forget₂ CommRingCat RingCat) :=
  let F : P.EtaleOverᵒᵖ ⥤ Ab.{u} :=
    { obj U := AddCommGrpCat.of (U.unop.B ⊗[A] M)
      map f := AddCommGrpCat.ofHom
        ((EtaleOver.Hom.toAlgHom f.unop).toLinearMap.rTensor M).toAddMonoidHom
      map_id U := by
        ext x
        simp only [unop_id, EtaleOver.id_toAlgHom, AlgHom.toLinearMap_id, LinearMap.rTensor_id,
          ConcreteCategory.hom_ofHom, LinearMap.toAddMonoidHom_coe, LinearMap.id_coe, id_eq,
          AddCommGrpCat.hom_id, AddMonoidHom.id_apply]
      map_comp f g := by
        ext x
        simp only [unop_comp, EtaleOver.comp_toAlgHom, AlgHom.comp_toLinearMap,
          ConcreteCategory.hom_ofHom, LinearMap.toAddMonoidHom_coe, LinearMap.rTensor_comp_apply,
          AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply] }
  letI inst : ∀ U, Module ((EtaleOver.structurePresheaf P ⋙ forget₂ CommRingCat RingCat).obj U)
      (F.obj U) := fun U => (inferInstance : Module U.unop.B (U.unop.B ⊗[A] M))
  PresheafOfModules.ofPresheaf F fun U V f (b : U.unop.B) (x : U.unop.B ⊗[A] M) => by
    change (EtaleOver.Hom.toAlgHom f.unop).toLinearMap.rTensor M (b • x) =
      EtaleOver.Hom.toAlgHom f.unop b • (EtaleOver.Hom.toAlgHom f.unop).toLinearMap.rTensor M x
    induction x using TensorProduct.induction_on with
    | zero => simp only [smul_zero, map_zero]
    | tmul c m =>
      simp only [TensorProduct.smul_tmul', LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
        smul_eq_mul, map_mul]
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]

end AffinoidAlgebra
