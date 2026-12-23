import Canon.CategoryTheory.Linear.CauchyTensor

/-!
# Functoriality of the completed tensor product

The completed tensor product acts on linear functors and on the transformations between them.

* `CategoryTheory.cauchyTensor.map k S G` is the functor between completed tensor products
  obtained from linear functors `S` and `G`.
* `CategoryTheory.cauchyTensor.map₂ ρ σ` is the natural transformation obtained from `ρ` and `σ`.
* `CategoryTheory.cauchyTensor.endo k μ ν` treats endomorphisms of identity functors.
-/

noncomputable section

universe w v v' u u' u₃ u₄

namespace CategoryTheory

open Limits Idempotents
open scoped TensorProduct

/-- Additive functors `S` and `T` extend to matrices by acting on each entry. A natural
transformation `η : S ⟶ T` extends along with them, as the diagonal matrix of its components. -/
def mapMatNatTrans
    {E : Type u} [Category.{v} E] [Preadditive E]
    {E' : Type u'} [Category.{v} E'] [Preadditive E']
    {S T : E ⥤ E'} [S.Additive] [T.Additive]
    (η : S ⟶ T) : S.mapMat_ ⟶ T.mapMat_ where
  app X := fun i j => S.map ((𝟙 X : X ⟶ X) i j) ≫ η.app (X.X j)
  naturality X Y f := by
    -- An entry of a product of matrices, pushed through `S` and followed by `η`.
    have expand {M₁ M₂ M₃ : Mat_ E} (g : M₁ ⟶ M₂) (h : M₂ ⟶ M₃) (i : M₁.ι) (j : M₃.ι) :
        S.map ((g ≫ h) i j) ≫ η.app (M₃.X j) =
          ∑ t, S.map (g i t) ≫ S.map (h t j) ≫ η.app (M₃.X j) := by
      rw [Mat_.comp_apply, Functor.map_sum]
      rw [Preadditive.sum_comp]
      exact Finset.sum_congr rfl fun t _ => by rw [Functor.map_comp, Category.assoc]
    apply Mat_.hom_ext
    intro (i : X.ι) (j : Y.ι)
    have key := calc
      ∑ t, S.map (f i t) ≫ S.map ((𝟙 Y : Y ⟶ Y) t j) ≫ η.app (Y.X j)
      _ = S.map ((f ≫ 𝟙 Y) i j) ≫ η.app (Y.X j) := (expand f (𝟙 Y) i j).symm
      _ = S.map ((𝟙 X ≫ f) i j) ≫ η.app (Y.X j) := by
        rw [Category.comp_id, Category.id_comp]
      _ = ∑ t, S.map ((𝟙 X : X ⟶ X) i t) ≫ S.map (f t j) ≫ η.app (Y.X j) :=
        expand (𝟙 X) f i j
      _ = ∑ t, (S.map ((𝟙 X : X ⟶ X) i t) ≫ η.app (X.X t)) ≫ T.map (f t j) :=
        Finset.sum_congr rfl fun t _ => by rw [Category.assoc, η.naturality]
    exact key

namespace LinearTensor

variable (k : Type w) [Field k] {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
variable {B : Type u'} [Category.{v'} B] [Preadditive B] [Linear k B]
variable {A' : Type u₃} [Category.{v} A'] [Preadditive A'] [Linear k A']
variable {B' : Type u₄} [Category.{v'} B'] [Preadditive B'] [Linear k B']
variable (S : A ⥤ A') [S.Additive] [S.Linear k]
variable (T : B ⥤ B') [T.Additive] [T.Linear k]

/-- The functor on categories of pairs given by linear functors `S` and `T`. It sends the object
`⟨x, y⟩` to `⟨S x, T y⟩`, and on morphisms it is the tensor product of the linear maps by which
`S` and `T` act on spaces of morphisms. -/
def prodMap :
    LinearTensor k A B ⥤ LinearTensor k A' B' where
  obj x := ⟨S.obj x.fst, T.obj x.snd⟩
  map m := TensorProduct.map (S.mapLinearMap k) (T.mapLinearMap k) m
  map_id x := by
    rw [LinearTensor.id_def, TensorProduct.map_tmul]
    rw [LinearTensor.id_def]
    simp only [Functor.coe_mapLinearMap, Functor.map_id]
  map_comp m n := by
    iterate 2 rw [LinearTensor.comp_def]
    -- Both sides are bilinear, so pure tensors suffice.
    induction m using TensorProduct.induction_on with
    | zero => simp only [LinearMap.zero_apply, map_zero]
    | add m₁ m₂ e₁ e₂ => simp only [LinearMap.add_apply, map_add, e₁, e₂]
    | tmul a b =>
      induction n using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add n₁ n₂ e₁ e₂ => simp only [map_add, e₁, e₂]
      | tmul c d =>
        simp only [compₗ, Function.comp_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
          TensorProduct.curry_apply, TensorProduct.lift.tmul, TensorProduct.map_tmul,
          TensorProduct.tensorTensorTensorComm_tmul, Linear.leftComp_apply, Linear.comp_apply,
          Functor.map_comp, Functor.coe_mapLinearMap]

instance : (prodMap k S T).Additive where
  map_add {_ _ m n} :=
    map_add (TensorProduct.map (S.mapLinearMap k) (T.mapLinearMap k)) m n

variable {k S T}
variable {S' : A ⥤ A'} [S'.Additive] [S'.Linear k]
variable {T' : B ⥤ B'} [T'.Additive] [T'.Linear k]

/-- Naturality of `ρ ⊗ σ` on pairs: applying `S ⊗ T` to a morphism and then the tensor of the
components agrees with applying the tensor of the components and then `S' ⊗ T'`. -/
theorem prodMap₂_naturality (ρ : S ⟶ S') (σ : T ⟶ T')
    {x y : LinearTensor k A B} (m : HomSpace x y) :
    compₗ
        (⟨S.obj x.fst, T.obj x.snd⟩ : LinearTensor k A' B')
        ⟨S.obj y.fst, T.obj y.snd⟩
        ⟨S'.obj y.fst, T'.obj y.snd⟩
        (TensorProduct.map (S.mapLinearMap k) (T.mapLinearMap k) m)
        (ρ.app y.fst ⊗ₜ σ.app y.snd) =
      compₗ
        (⟨S.obj x.fst, T.obj x.snd⟩ : LinearTensor k A' B')
        ⟨S'.obj x.fst, T'.obj x.snd⟩
        ⟨S'.obj y.fst, T'.obj y.snd⟩
        (ρ.app x.fst ⊗ₜ σ.app x.snd)
        (TensorProduct.map (S'.mapLinearMap k) (T'.mapLinearMap k) m) := by
  induction m using TensorProduct.induction_on with
  | zero => simp only [LinearMap.zero_apply, map_zero]
  | add m₁ m₂ e₁ e₂ => simp only [LinearMap.add_apply, map_add, e₁, e₂]
  | tmul a b =>
    simp only [compₗ, Function.comp_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
      TensorProduct.curry_apply, TensorProduct.lift.tmul, TensorProduct.map_tmul,
      TensorProduct.tensorTensorTensorComm_tmul, Linear.leftComp_apply, Linear.comp_apply,
      NatTrans.naturality, Functor.coe_mapLinearMap]

/-- The transformation between functors of pairs given by `ρ` and `σ`, whose component at `⟨x, y⟩`
is the pure tensor `ρ_x ⊗ σ_y`. -/
def prodMap₂ (ρ : S ⟶ S') (σ : T ⟶ T') :
    prodMap k S T ⟶ prodMap k S' T' where
  app x := ρ.app x.fst ⊗ₜ σ.app x.snd
  naturality _ _ m := prodMap₂_naturality ρ σ m

end LinearTensor

variable (k : Type w) [Field k] {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
variable {B : Type u'} [Category.{v'} B] [Preadditive B] [Linear k B]

namespace cauchyTensor

variable {A' : Type u₃} [Category.{v} A'] [Preadditive A'] [Linear k A']
variable {B' : Type u₄} [Category.{v'} B'] [Preadditive B'] [Linear k B']
variable (S : A ⥤ A') [S.Additive] [S.Linear k]
variable (G : B ⥤ B') [G.Additive] [G.Linear k]

/-- The functor `S ⊗̂ G : A ⊗̂ B ⥤ A' ⊗̂ B'` induced by linear functors `S` and `G`. On pairs it is
`⟨a, b⟩ ↦ ⟨S a, G b⟩` with `f ⊗ g ↦ S f ⊗ G g`; this is extended to matrices, acting on each entry,
and from there to idempotents.

Convention: the page prints `⊗̂` on objects; on functors it is this induced functor.

See more: bdsv-modular-categories-bordism p.10
See more: bdsv-modular-categories-bordism p.9
See more: bdsv-modular-categories-bordism p.11
See more: bdsv-modular-categories-bordism p.10 -/
def map :
    (cauchyTensor k A B).carrier ⥤ (cauchyTensor k A' B').carrier :=
  (functorExtension₂ (DeligneTensor k A B) (DeligneTensor k A' B')).obj
    (LinearTensor.prodMap k S G).mapMat_

/-- The functor `S ⊗̂ G` sends a sum of two morphisms to the sum of their images. -/
theorem map_map_add {P Q : (cauchyTensor k A B).carrier} (m n : P ⟶ Q) :
    (map k S G).map (m + n) = (map k S G).map m + (map k S G).map n := by
  refine Karoubi.hom_ext _ _ ?_
  refine Mat_.hom_ext _ _ fun i j => ?_
  exact map_add (TensorProduct.map (S.mapLinearMap k) (G.mapLinearMap k)) (m.f i j) (n.f i j)

/-- Additivity of the functor `S ⊗̂ G`.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, Definition 2.7.
Catalogue: qt-con-completed-tensor-product-in-2vect. -/
instance : (map k S G).Additive where
  map_add {_ _ m n} := map_map_add k S G m n

/-- The functor `S ⊗̂ G` commutes with multiplying a morphism by a scalar. -/
theorem map_map_smul {P Q : (cauchyTensor k A B).carrier} (c : k) (m : P ⟶ Q) :
    (map k S G).map (c • m) = c • (map k S G).map m := by
  refine Karoubi.hom_ext _ _ ?_
  refine Mat_.hom_ext _ _ fun s t => ?_
  exact map_smul (TensorProduct.map (S.mapLinearMap k) (G.mapLinearMap k)) c (m.f s t)

/-- Linearity over `k` of the functor `S ⊗̂ G`.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, Definition 2.7.
Catalogue: qt-con-completed-tensor-product-in-2vect. -/
instance : (map k S G).Linear k where
  map_smul {_ _} m c := map_map_smul k S G c m

variable {k S G}
variable {S' : A ⥤ A'} [S'.Additive] [S'.Linear k]
variable {G' : B ⥤ B'} [G'.Additive] [G'.Linear k]

/-- The natural transformation `ρ ⊗̂ σ : S ⊗̂ G ⟶ S' ⊗̂ G'` induced by `ρ` and `σ`. On pairs its
component at `⟨a, b⟩` is `ρ_a ⊗ σ_b`; on matrices these components form a diagonal matrix, and the
result is then extended to idempotents.

Convention: the page prints `⊗̂` on objects; on natural transformations it is this induced transformation.

See more: bdsv-modular-categories-bordism p.10
See more: bdsv-modular-categories-bordism p.9
See more: bdsv-modular-categories-bordism p.11
See more: bdsv-modular-categories-bordism p.10 -/
def map₂ (ρ : S ⟶ S') (σ : G ⟶ G') :
    map k S G ⟶ map k S' G' :=
  (functorExtension₂ (DeligneTensor k A B) (DeligneTensor k A' B')).map
    (mapMatNatTrans (LinearTensor.prodMap₂ ρ σ))

variable (k) in
/-- The endotransformation `μ ⊗̂ ν` of the identity functor of `A ⊗̂ B`, whose component at `a ⊠ b`
is `μ_a ⊗ ν_b`.
This is the action of ⊗̂ on 2-morphisms, restricted to endotransformations of identity
functors. Definition 2.7 gives no formula for that action, so the component μ_a ⊗ ν_b is our
reading. Cauchy completeness of A and B is not assumed.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, Definition 2.7.
Catalogue: qt-con-completed-tensor-product-in-2vect. -/
def endo (μ : 𝟭 A ⟶ 𝟭 A) (ν : 𝟭 B ⟶ 𝟭 B) :
    𝟭 (cauchyTensor k A B).carrier ⟶ 𝟭 (cauchyTensor k A B).carrier :=
  cauchyCompletion.centralExt k {
      app x := μ.app x.fst ⊗ₜ ν.app x.snd
      naturality x y m := by
        change LinearTensor.compₗ x y y m _ = LinearTensor.compₗ x x y _ m
        induction m using TensorProduct.induction_on with
        | zero => simp only [LinearMap.zero_apply, map_zero]
        | add m₁ m₂ e₁ e₂ => simp only [LinearMap.add_apply, map_add, e₁, e₂]
        | tmul f g =>
          have slideμ : f ≫ μ.app y.fst = μ.app x.fst ≫ f := μ.naturality f
          have slideν : g ≫ ν.app y.snd = ν.app x.snd ≫ g := ν.naturality g
          simp only [LinearTensor.compₗ, Function.comp_apply, LinearMap.coe_comp,
            LinearEquiv.coe_coe, TensorProduct.curry_apply, TensorProduct.lift.tmul,
            TensorProduct.map_tmul, TensorProduct.tensorTensorTensorComm_tmul,
            Linear.leftComp_apply, Linear.comp_apply, slideμ, slideν] }

end cauchyTensor

end CategoryTheory
