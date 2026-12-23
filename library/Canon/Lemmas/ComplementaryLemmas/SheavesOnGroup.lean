/-
The weak invariants of the sheaves on an affine group scheme.
-/
import Canon.Lemmas.ComplementaryLemmas.ConvolutionModule
import Canon.Lemmas.Hopf.HopfModule
import Canon.RepresentationTheory.GeometricLanglands.WeakAction.GCategory.Restriction

/-!
# The weak invariants of the sheaves on an affine group scheme

Let `G = Spec A` be an affine group scheme over a field `k`. The sheaves on `G` act on themselves by
convolution and on vector spaces through the map from `G` to a point. The pull-back along this map
sends a vector space `W` to `A ⊗ W` and is a functor of `G`-categories. The functors of
`G`-categories from vector spaces to the sheaves on `G` are the weak invariants of the sheaves on
`G`, and each of them is of the form `W ↦ A ⊗ (W ⊗ V)` for a vector space `V`: so the invariants
are the vector spaces.

For a functor `F` of `G`-categories from vector spaces to the sheaves on `G` the `A`-module `F(k)`
is a Hopf module, with the coaction `F(k) → F(A ⊗ k) ≅ A ⊗ F(k)`, and `V` is the space of its
coinvariants.

## Main results

* `point`, `free`, `lineator`, `pullback`: vector spaces as a `G`-category, the functor
  `W ↦ A ⊗ W`, its structure maps and the functor of `G`-categories.
* `isEquivalence_toInvariants_pullback`: the invariants of the sheaves on `G` are vector spaces.
* `not_isEquivalence_pullback`: the pull-back is no equivalence if `A` is larger than `k`.
-/

universe u

noncomputable section

open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open AlgebraicGeometry.AffineGroupScheme BialgebraRep
open scoped TensorProduct

namespace ComplementaryLemmas.SheavesOnGroup

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A]

/-! ### Free modules -/

/-- The vector space of an `A`-module. -/
abbrev space (M : BialgebraRep k A) : BialgebraRep k k :=
  (BialgebraRep.restrict (Bialgebra.unitBialgHom k A : k →ₐ[k] A)).obj M

/-- The functor `W ↦ A ⊗ W` from vector spaces to `A`-modules; `A` acts on the left factor. -/
def free : BialgebraRep k k ⥤ BialgebraRep k A where
  obj W := ⟨A ⊗[k] W, Hopf.leftAct k A W⟩
  map f := ⟨f.toLinearMap.lTensor A, fun _ => TensorProduct.ext' fun _ _ => rfl⟩
  map_id _ := Hom.ext (TensorProduct.ext' fun _ _ => rfl)
  map_comp _ _ := Hom.ext (TensorProduct.ext' fun _ _ => rfl)

/-- A morphism from a free module is determined by its values at the elements `1 ⊗ w`. -/
theorem free_hom_ext {W : BialgebraRep k k} {N : BialgebraRep k A} {f g : free.obj W ⟶ N}
    (h : ∀ w : W, f.toLinearMap ((1 : A) ⊗ₜ[k] w) = g.toLinearMap ((1 : A) ⊗ₜ[k] w)) : f = g := by
  have key (f : free.obj W ⟶ N) (a : A) (w : W) :
      f.toLinearMap (a ⊗ₜ[k] w) = N.ρ a (f.toLinearMap ((1 : A) ⊗ₜ[k] w)) :=
    (congrArg (fun b => f.toLinearMap (b ⊗ₜ[k] w)) (mul_one a).symm).trans
      (LinearMap.congr_fun (f.comm a) ((1 : A) ⊗ₜ[k] w))
  exact Hom.ext <| TensorProduct.ext' fun a w =>
    (key f a w).trans <| (congrArg (N.ρ a) (h w)).trans (key g a w).symm

/-- A morphism from the free module on a tensor product is determined by its values at the elements
`1 ⊗ (m ⊗ w)`. -/
theorem free_tensor_hom_ext {M W : BialgebraRep k k} {N : BialgebraRep k A}
    {f g : free.obj (M ⊗ W) ⟶ N} (h : ∀ (m : M) (w : W),
      f.toLinearMap ((1 : A) ⊗ₜ[k] (m ⊗ₜ[k] w)) = g.toLinearMap ((1 : A) ⊗ₜ[k] (m ⊗ₜ[k] w))) :
    f = g :=
  free_hom_ext <| LinearMap.congr_fun <|
    (TensorProduct.ext' h : f.toLinearMap ∘ₗ TensorProduct.mk k A (M.carrier ⊗[k] W.carrier) 1 =
      g.toLinearMap ∘ₗ TensorProduct.mk k A (M.carrier ⊗[k] W.carrier) 1)

/-- Two linear maps that agree at the elements `1 ⊗ ((l ⊗ m) ⊗ w)` agree at all `1 ⊗ t`. -/
theorem eq_of_eq_tmul {L M W Q : Type u} [AddCommGroup L] [Module k L] [AddCommGroup M]
    [Module k M] [AddCommGroup W] [Module k W] [AddCommGroup Q] [Module k Q]
    {f g : A ⊗[k] ((L ⊗[k] M) ⊗[k] W) →ₗ[k] Q} (h : ∀ (l : L) (m : M) (w : W),
      f ((1 : A) ⊗ₜ[k] ((l ⊗ₜ[k] m) ⊗ₜ[k] w)) = g ((1 : A) ⊗ₜ[k] ((l ⊗ₜ[k] m) ⊗ₜ[k] w)))
    (t : (L ⊗[k] M) ⊗[k] W) : f ((1 : A) ⊗ₜ[k] t) = g ((1 : A) ⊗ₜ[k] t) :=
  LinearMap.congr_fun (TensorProduct.ext_threefold h :
    f ∘ₗ TensorProduct.mk k A ((L ⊗[k] M) ⊗[k] W) 1 =
      g ∘ₗ TensorProduct.mk k A ((L ⊗[k] M) ⊗[k] W) 1) t

/-! ### The isomorphism `A ⊗ X ≅ A ⊗ X` that moves the action to both factors -/

section Twist

open Hopf Coalgebra WithConv

variable {X : Type u} [AddCommGroup X] [Module k X] (σ : A →ₐ[k] Module.End k X)

/-- The action of `A` on the linear maps from an `A`-module `X` to `A ⊗ X` through `X`. -/
def precomp : A →ₐ[k] Module.End k (X →ₗ[k] A ⊗[k] X) :=
  AlgHom.ofLinearMap ((LinearMap.llcomp k X X (A ⊗[k] X)).flip ∘ₗ σ.toLinearMap)
    (by ext; simp)
    (fun a b => by ext; simp [mul_comm a b])

/-- If `g` and `h` are inverse to each other for the convolution product, so are the endomorphisms
`a ⊗ x ↦ ∑ g a₁ (a₂ ⊗ -) x` and `a ⊗ x ↦ ∑ h a₁ (a₂ ⊗ -) x` of `A ⊗ X`. -/
theorem lift_coactConv_comp (g h : A →ₗ[k] Module.End k (X →ₗ[k] A ⊗[k] X))
    (hg : ∀ (a : A) (T : A ⊗[k] X →ₗ[k] A ⊗[k] X) (φ : X →ₗ[k] A ⊗[k] X),
      T ∘ₗ g a φ = g a (T ∘ₗ φ))
    (hgh : toConv g * toConv h = 1) :
    TensorProduct.lift (coactConv comul h (TensorProduct.mk k A X)) ∘ₗ
      TensorProduct.lift (coactConv comul g (TensorProduct.mk k A X)) = LinearMap.id := by
  refine TensorProduct.ext ?_
  let T := TensorProduct.lift (coactConv comul h (TensorProduct.mk k A X))
  have h1 : LinearMap.llcomp k X (A ⊗[k] X) (A ⊗[k] X) T ∘ₗ TensorProduct.mk k A X =
      coactConv comul h (TensorProduct.mk k A X) := by
    ext a x
    simp [T]
  have h2 := comp_coactConv comul (LinearMap.llcomp k X (A ⊗[k] X) (A ⊗[k] X) T) g g
    (fun a => LinearMap.ext fun φ => hg a T φ) (TensorProduct.mk k A X)
  rw [h1, ← coactConv_mul comul coassoc_apply, hgh, coactConv_one comul (fun a => by simp)] at h2
  ext a x
  exact LinearMap.congr_fun (LinearMap.congr_fun h2 a) x

/-- For an `A`-module `X`, the map `a ⊗ x ↦ ∑ a₂ ⊗ a₁ x`; its inverse is
`a ⊗ x ↦ ∑ a₂ ⊗ S(a₁) x`. -/
def twist : A ⊗[k] X ≃ₗ[k] A ⊗[k] X :=
  LinearEquiv.ofLinearMap
    (TensorProduct.lift (coactConv comul (precomp σ).toLinearMap (TensorProduct.mk k A X)))
    (TensorProduct.lift (coactConv comul ((precomp σ).toLinearMap ∘ₗ HopfAlgebra.antipode k)
      (TensorProduct.mk k A X)))
    (lift_coactConv_comp _ _ (fun _ _ _ => rfl) (toConv_comp_antipode_mul _))
    (lift_coactConv_comp _ _ (fun _ _ _ => rfl) (toConv_mul_comp_antipode _))

end Twist

/-! ### The pull-back as a functor of `G`-categories -/

section Lineator

variable (M : BialgebraRep k A) (W : BialgebraRep k k)

/-- The map `a ⊗ (m ⊗ w) ↦ a • (m ⊗ (1 ⊗ w))`, where `A` acts on `M ⊗ (A ⊗ W)` through its
comultiplication. -/
def lineator : A ⊗[k] (M ⊗[k] W) ≃ₗ[k] M ⊗[k] (A ⊗[k] W) :=
  twist ((Module.End.rTensorAlgHom k M W).comp M.ρ) ≪≫ₗ TensorProduct.leftComm k A M W

/-- The value of `lineator` at `a ⊗ t`. -/
theorem lineator_tmul (a : A) (t : M.carrier ⊗[k] W.carrier) : lineator M W (a ⊗ₜ[k] t) =
    (M.tensor (free.obj W)).ρ a ((TensorProduct.mk k A W 1).lTensor M t) := by
  have key (m : M) (w : W) (t : A ⊗[k] A) : TensorProduct.leftComm k A M W (TensorProduct.lift
      (precomp ((Module.End.rTensorAlgHom k M W).comp M.ρ)).toLinearMap
        ((TensorProduct.mk k A (M ⊗[k] W)).lTensor A t) (m ⊗ₜ[k] w)) =
      Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
        (Algebra.TensorProduct.map M.ρ (Hopf.leftAct k A W) t) (m ⊗ₜ[k] ((1 : A) ⊗ₜ[k] w)) := by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
    | tmul b c =>
      change M.ρ b m ⊗ₜ[k] (c ⊗ₜ[k] w) = M.ρ b m ⊗ₜ[k] ((c * 1) ⊗ₜ[k] w)
      rw [mul_one]
  have h : (lineator M W).toLinearMap ∘ₗ TensorProduct.mk k A (M ⊗[k] W) a =
      (M.tensor (free.obj W)).ρ a ∘ₗ (TensorProduct.mk k A W 1).lTensor M :=
    TensorProduct.ext' fun m w => key m w (Coalgebra.comul a)
  exact LinearMap.congr_fun h t

/-- `lineator` sends `1 ⊗ (m ⊗ w)` to `m ⊗ (1 ⊗ w)`. -/
theorem lineator_one_tmul (t : M.carrier ⊗[k] W.carrier) :
    lineator M W ((1 : A) ⊗ₜ[k] t) = (TensorProduct.mk k A W 1).lTensor M t := by
  rw [lineator_tmul, map_one]
  rfl

/-- `lineator` commutes with the actions of `A`. -/
theorem lineator_comm (a : A) : (lineator M W).toLinearMap ∘ₗ Hopf.leftAct k A (M ⊗[k] W) a =
    (M.tensor (free.obj W)).ρ a ∘ₗ (lineator M W).toLinearMap :=
  TensorProduct.ext' fun b t => by
    change lineator M W ((a * b) ⊗ₜ[k] t) = (M.tensor (free.obj W)).ρ a (lineator M W (b ⊗ₜ[k] t))
    rw [lineator_tmul, lineator_tmul, map_mul]
    rfl

/-- `lineator` as an isomorphism of `A`-modules. -/
def lineatorIso : free.obj (space M ⊗ W) ≅ M ⊗ free.obj W :=
  isoMk (X := free.obj (space M ⊗ W)) (Y := M ⊗ free.obj W) (lineator M W) (lineator_comm M W)

/-- `lineatorIso` sends `1 ⊗ (m ⊗ w)` to `m ⊗ (1 ⊗ w)`. -/
theorem lineatorIso_hom_one (m : M) (w : W) :
    (lineatorIso M W).hom.toLinearMap ((1 : A) ⊗ₜ[k] (m ⊗ₜ[k] w)) = m ⊗ₜ[k] ((1 : A) ⊗ₜ[k] w) :=
  lineator_one_tmul M W _

end Lineator

open GCategory

variable (k A) in
/-- Vector spaces as a `G`-category: a sheaf on `G` acts through its vector space of sections. -/
abbrev point : GCategory k A := (regular k k).restrict (Bialgebra.unitBialgHom k A)

/-- The functor `free` between `G`-categories. -/
def pullbackFunctor : point k A ⥤ regular k A := free

/-- The structure isomorphism of the pull-back. -/
def pullbackIso (M : BialgebraRep k A) (W : point k A) :
    pullbackFunctor.obj (M ⊙ₗ W) ≅ M ⊙ₗ pullbackFunctor.obj W :=
  lineatorIso M W

/-- The structure isomorphism is natural in the sheaf. -/
theorem pullbackIso_naturality_left {M M' : BialgebraRep k A} (f : M ⟶ M') (W : point k A) :
    pullbackFunctor.map (f ⊵ₗ W) ≫ (pullbackIso M' W).hom =
      (pullbackIso M W).hom ≫ f ⊵ₗ pullbackFunctor.obj W :=
  free_tensor_hom_ext fun m w => (lineatorIso_hom_one M' W (f.toLinearMap m) w).trans <|
    (congrArg (f ⊵ₗ pullbackFunctor.obj W).toLinearMap (lineatorIso_hom_one M W m w)).symm

/-- The structure isomorphism is natural in the vector space. -/
theorem pullbackIso_naturality_right (M : BialgebraRep k A) {W W' : point k A} (f : W ⟶ W') :
    pullbackFunctor.map (M ⊴ₗ f) ≫ (pullbackIso M W').hom =
      (pullbackIso M W).hom ≫ M ⊴ₗ pullbackFunctor.map f :=
  free_tensor_hom_ext fun m w => (lineatorIso_hom_one M W' m (f.toLinearMap w)).trans <|
    (congrArg (M ⊴ₗ pullbackFunctor.map f).toLinearMap (lineatorIso_hom_one M W m w)).symm

/-- The structure isomorphism is associative. -/
theorem pullbackIso_associativity (M M' : BialgebraRep k A) (W : point k A) :
    (pullbackIso (M ⊗ M') W).hom ≫ (αₗ M M' (pullbackFunctor.obj W)).hom =
      pullbackFunctor.map (αₗ M M' W).hom ≫ (pullbackIso M (M' ⊙ₗ W)).hom ≫
        M ⊴ₗ (pullbackIso M' W).hom := by
  let V : BialgebraRep k k := W
  have h (m : M) (m' : M') (v : V) : TensorProduct.assoc k M M' (A ⊗[k] V)
      (lineator (M ⊗ M') V ((1 : A) ⊗ₜ[k] ((m ⊗ₜ[k] m') ⊗ₜ[k] v))) =
        (lineator M' V).toLinearMap.lTensor M
          (lineator M (space M' ⊗ V) ((1 : A) ⊗ₜ[k] (m ⊗ₜ[k] (m' ⊗ₜ[k] v)))) := by
    rw [lineator_one_tmul, lineator_one_tmul]
    exact (congrArg (m ⊗ₜ[k] ·) (lineator_one_tmul M' V (m' ⊗ₜ[k] v))).symm
  exact free_hom_ext (W := space (M ⊗ M') ⊗ V) (N := M ⊗ M' ⊗ free.obj V) (eq_of_eq_tmul h)

/-- The structure isomorphism is compatible with the units. -/
theorem pullbackIso_unitality (W : point k A) :
    (λₗ[BialgebraRep k A] (pullbackFunctor.obj W)).inv =
      pullbackFunctor.map (λₗ[BialgebraRep k A] W).inv ≫
        (pullbackIso (𝟙_ (BialgebraRep k A)) W).hom :=
  free_hom_ext fun w => (lineatorIso_hom_one (𝟙_ (BialgebraRep k A)) W (1 : k) w).symm

instance : (pullbackFunctor : point k A ⥤ regular k A).LeftLinear (BialgebraRep k A) where
  μₗ M W := (pullbackIso M W).inv
  δₗ M W := (pullbackIso M W).hom
  μₗ_naturality_left f W := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, pullbackIso_naturality_left]
  μₗ_naturality_right M _ _ f := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, pullbackIso_naturality_right]
  μₗ_associativity M M' W := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← Category.assoc, Iso.eq_comp_inv, Category.assoc,
      reassoc_of% pullbackIso_associativity M M' W, ← actionHomRight_comp, Iso.hom_inv_id,
      actionHomRight_id, Category.comp_id]
  μₗ_unitality W := by
    rw [← cancel_epi (λₗ[BialgebraRep k A] (pullbackFunctor.obj W)).inv, Iso.inv_hom_id,
      pullbackIso_unitality, Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp,
      Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  δₗ_naturality_left := pullbackIso_naturality_left
  δₗ_naturality_right M _ _ f := pullbackIso_naturality_right M f
  δₗ_associativity := pullbackIso_associativity
  δₗ_unitality_inv := pullbackIso_unitality
  μₗ_comp_δₗ M W := (pullbackIso M W).inv_hom_id
  δₗ_comp_μₗ M W := (pullbackIso M W).hom_inv_id

variable (k A) in
/-- The pull-back `W ↦ A ⊗ W` is linear and preserves colimits. -/
theorem isCocontinuousLinear_free :
    PrTensor.IsCocontinuousLinear k (free : BialgebraRep k k ⥤ BialgebraRep k A) := by
  refine ConvolutionModule.isCocontinuousLinear_of_comp_forget _ ?_
  have := forget_preservesColimits k k
  have : PreservesColimitsOfSize.{u, u} (tensorLeft (ModuleCat.of k A)) := inferInstance
  have h : PrTensor.IsCocontinuousLinear k
      (BialgebraRep.forget k k ⋙ tensorLeft (ModuleCat.of k A)) :=
    ⟨inferInstance, inferInstance, inferInstance⟩
  exact h

variable (k A) in
/-- The pull-back along the map from `G` to a point, as a functor of `G`-categories: it sends a
vector space `W` to the `A`-module `A ⊗ W`. -/
def pullback : point k A ⟶ regular k A := ⟨⟨pullbackFunctor⟩, isCocontinuousLinear_free k A⟩

/-- If `A` is larger than `k`, the pull-back is no equivalence: `A` has more endomorphisms as an
`A`-module than `k` has. -/
theorem not_isEquivalence_pullback (h : ¬ Function.Surjective (algebraMap k A)) :
    ¬ (pullback k A).obj.toFunctor.IsEquivalence := fun _ => h fun b => by
  let W : BialgebraRep k k := 𝟙_ _
  let f : free.obj W ⟶ free.obj W := ⟨(Algebra.lmul k A b).rTensor k, fun a =>
    TensorProduct.ext' fun c w => congrArg (· ⊗ₜ[k] w) (mul_left_comm b a c)⟩
  obtain ⟨g, hg⟩ : ∃ g : W ⟶ W, free.map g = f := (pullback k A).obj.toFunctor.map_surjective f
  let c : k := g.toLinearMap (1 : k)
  have hc : c • (1 : A) = (1 : k) • (b * 1) :=
    congrArg (fun h => TensorProduct.rid k A (h.toLinearMap ((1 : A) ⊗ₜ[k] (1 : k)))) hg
  exact ⟨c, by rw [Algebra.algebraMap_eq_smul_one, hc, one_smul, mul_one]⟩

/-! ### Linear maps as morphisms -/

/-- A linear map as a morphism of representations of `k`. -/
def ofLinear {W W' : BialgebraRep k k} (g : W →ₗ[k] W') : W ⟶ W' where
  toLinearMap := g
  comm c := by
    have h (V : BialgebraRep k k) : V.ρ c = c • LinearMap.id := V.ρ.commutes c
    rw [h, h, LinearMap.comp_smul, LinearMap.smul_comp, LinearMap.comp_id, LinearMap.id_comp]

/-- The morphism from `k` to `W` that sends `1` to `w`. -/
def pt {W : BialgebraRep k k} (w : W) : 𝟙_ (BialgebraRep k k) ⟶ W :=
  ofLinear (LinearMap.toSpanSingleton k W w)

/-- A morphism carries the vector `w` to its image. -/
theorem pt_comp {W W' : BialgebraRep k k} (w : W) (f : W ⟶ W') :
    pt w ≫ f = pt (f.toLinearMap w) :=
  Hom.ext (LinearMap.ext fun c : k => map_smul f.toLinearMap c w)

/-- The morphism `w ↦ p ⊗ w`. -/
def insertLeft {P : BialgebraRep k A} (p : P) (W : BialgebraRep k k) : W ⟶ space P ⊗ W :=
  ofLinear (W' := space P ⊗ W) (TensorProduct.mk k P W p)

/-! ### The Hopf module of a functor -/

section ModuleFunctor

open Functor.OplaxLeftLinear Functor.LeftLinear

variable (F : point k A ⟶ regular k A)

/-- The functor from vector spaces to `A`-modules that underlies a functor of `G`-categories. -/
def under : BialgebraRep k k ⥤ BialgebraRep k A := F.obj.toFunctor

/-- The structure isomorphism `F (P ⊗ W) ≅ P ⊗ F W`. -/
def structureIso (P : BialgebraRep k A) (W : BialgebraRep k k) :
    (under F).obj (space P ⊗ W) ≅ P ⊗ (under F).obj W := (μₗIso F.obj.toFunctor P W).symm

/-- For an element `p` of an `A`-module `P`, the composite `F W → F (P ⊗ W) ≅ P ⊗ F W` of the
morphism induced by `w ↦ p ⊗ w` and the structure isomorphism. -/
def coact {P : BialgebraRep k A} (p : P) (W : BialgebraRep k k) :
    (under F).obj W ⟶ P ⊗ (under F).obj W :=
  (under F).map (insertLeft p W) ≫ (structureIso F P W).hom

/-- `coact` is natural in the vector space. -/
@[reassoc]
theorem coact_naturality {P : BialgebraRep k A} (p : P) {W W' : BialgebraRep k k} (f : W ⟶ W') :
    (under F).map f ≫ coact F p W' = coact F p W ≫ P ◁ (under F).map f := by
  have h : (under F).map (space P ◁ f) ≫ (structureIso F P W').hom =
      (structureIso F P W).hom ≫ P ◁ (under F).map f := δₗ_naturality_right F.obj.toFunctor P f
  have h' : f ≫ insertLeft p W' = insertLeft p W ≫ space P ◁ f := rfl
  rw [coact, coact, Category.assoc, ← h, ← Functor.map_comp_assoc, h', Functor.map_comp_assoc]

/-- `coact` is natural in the `A`-module. -/
theorem coact_map {P P' : BialgebraRep k A} (f : P ⟶ P') (p : P) (W : BialgebraRep k k) :
    coact F (f.toLinearMap p) W = coact F p W ≫ f ▷ (under F).obj W := by
  let f' := (BialgebraRep.restrict (Bialgebra.unitBialgHom k A : k →ₐ[k] A)).map f
  have h : (under F).map (f' ▷ W) ≫ (structureIso F P' W).hom =
      (structureIso F P W).hom ≫ f ▷ (under F).obj W := δₗ_naturality_left F.obj.toFunctor f W
  have h' : insertLeft (f.toLinearMap p) W = insertLeft p W ≫ f' ▷ W := rfl
  rw [coact, coact, Category.assoc, ← h, h', Functor.map_comp_assoc]

/-- `coact` at a pure tensor is the composite of its values at the two factors. -/
theorem coact_tmul {P P' : BialgebraRep k A} (p : P) (p' : P') (W : BialgebraRep k k) :
    coact F (P := P ⊗ P') (p ⊗ₜ[k] p') W ≫ (α_ P P' ((under F).obj W)).hom =
      coact F p W ≫ P ◁ coact F p' W := by
  let a : space (P ⊗ P') ⊗ W ⟶ space P ⊗ space P' ⊗ W := (αₗ P P' (show point k A from W)).hom
  have h : (structureIso F (P ⊗ P') W).hom ≫ (α_ P P' ((under F).obj W)).hom =
      (under F).map a ≫ (structureIso F P (space P' ⊗ W)).hom ≫ P ◁ (structureIso F P' W).hom :=
    δₗ_associativity F.obj.toFunctor P P' W
  have h' : insertLeft (P := P ⊗ P') (p ⊗ₜ[k] p') W ≫ a =
      insertLeft p' W ≫ insertLeft p (space P' ⊗ W) := rfl
  have hn := coact_naturality_assoc F p (insertLeft p' W) (P ◁ (structureIso F P' W).hom)
  rw [← whiskerLeft_comp, coact, Category.assoc, ← Functor.map_comp_assoc, ← h',
    Functor.map_comp_assoc, ← h, ← Category.assoc] at hn
  exact hn

/-- `coact` at the unit object is the unitor. -/
theorem coact_one (W : BialgebraRep k k) :
    coact F (P := 𝟙_ (BialgebraRep k A)) (1 : k) W = (λ_ ((under F).obj W)).inv :=
  (δₗ_unitality_inv F.obj.toFunctor W).symm

variable (k A) in
/-- The `A`-module `A`. -/
def reg : BialgebraRep k A := ⟨A, Algebra.lmul k A⟩

/-- The coaction `F k → A ⊗ F k`. -/
def coaction : (under F).obj (𝟙_ _) →ₗ[k] A ⊗[k] (under F).obj (𝟙_ _) :=
  (coact F (P := reg k A) (1 : A) (𝟙_ _)).toLinearMap

/-- The coaction determines `coact` at `k`. -/
theorem coact_apply {P : BialgebraRep k A} (p : P) (n : (under F).obj (𝟙_ _)) :
    (coact F p (𝟙_ _)).toLinearMap n =
      (P.ρ.toLinearMap.flip p).rTensor ((under F).obj (𝟙_ _)) (coaction F n) := by
  let f : reg k A ⟶ P := ⟨P.ρ.toLinearMap.flip p, fun a => LinearMap.ext fun b : A =>
    LinearMap.congr_fun (map_mul P.ρ a b) p⟩
  have hp : f.toLinearMap (1 : A) = p := LinearMap.congr_fun (map_one P.ρ) p
  exact (congrArg (fun q => (coact F q (𝟙_ _)).toLinearMap n) hp).symm.trans
    (congrArg (fun f => f.toLinearMap n) (coact_map F f (1 : A) (𝟙_ _)))

/-- The coaction is linear over `A`. -/
theorem coaction_ρ (a : A) (n : (under F).obj (𝟙_ _)) :
    coaction F (((under F).obj (𝟙_ _)).ρ a n) =
      Hopf.tensorAct ((under F).obj (𝟙_ _)).ρ a (coaction F n) := by
  let N := (under F).obj (𝟙_ _)
  have key (t : A ⊗[k] A) : Algebra.TensorProduct.lift (Hopf.leftAct k A N) (Hopf.rightAct N.ρ)
      (Hopf.commute_leftAct_rightAct N.ρ) t =
        Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
          (Algebra.TensorProduct.map (Algebra.lmul k A) N.ρ t) := by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul b c => exact TensorProduct.ext' fun x n => rfl
  exact (LinearMap.congr_fun ((coact F (P := reg k A) (1 : A) (𝟙_ _)).comm a) n).trans
    (LinearMap.congr_fun (key (Coalgebra.comul a)) (coaction F n)).symm

/-- The coaction is coassociative. -/
theorem coaction_coassoc (n : (under F).obj (𝟙_ _)) :
    TensorProduct.assoc k A A ((under F).obj (𝟙_ _)) (Coalgebra.comul.rTensor _ (coaction F n)) =
      (coaction F).lTensor A (coaction F n) := by
  have key (t : A ⊗[k] A) : Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
      (Algebra.TensorProduct.map (Algebra.lmul k A) (Algebra.lmul k A) t)
        ((1 : A) ⊗ₜ[k] (1 : A)) = t := by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
    | tmul b c =>
      change (b * 1) ⊗ₜ[k] (c * 1) = b ⊗ₜ[k] c
      rw [mul_one, mul_one]
  have h : (Coalgebra.comul : A →ₗ[k] A ⊗[k] A) =
      ((reg k A).tensor (reg k A)).ρ.toLinearMap.flip ((1 : A) ⊗ₜ[k] (1 : A)) :=
    LinearMap.ext fun a => (key (Coalgebra.comul a)).symm
  rw [h]
  exact (congrArg (TensorProduct.assoc k A A _)
    (coact_apply F (P := reg k A ⊗ reg k A) ((1 : A) ⊗ₜ[k] (1 : A)) n)).symm.trans
      (congrArg (fun f => f.toLinearMap n)
        (coact_tmul F (P := reg k A) (P' := reg k A) (1 : A) (1 : A) (𝟙_ _)))

/-- The coaction is counital. -/
theorem coaction_counit (n : (under F).obj (𝟙_ _)) :
    TensorProduct.lid k _ (Coalgebra.counit.rTensor _ (coaction F n)) = n := by
  have h : (Coalgebra.counit : A →ₗ[k] k) = (𝟙_ (BialgebraRep k A)).ρ.toLinearMap.flip (1 : k) :=
    LinearMap.ext fun a => (mul_one (Coalgebra.counit (R := k) a)).symm
  rw [h]
  exact (congrArg (TensorProduct.lid k _)
    ((coact_apply F (P := 𝟙_ (BialgebraRep k A)) (1 : k) n).symm.trans
      (congrArg (fun f => f.toLinearMap n) (coact_one F (𝟙_ _))))).trans (one_smul k n)

/-! ### Each functor comes from a vector space -/

/-- The space of coinvariants of the Hopf module `F k`. -/
def coinv : BialgebraRep k k := BialgebraRep.trivial k (Hopf.coinvariants (coaction F))

/-- The fundamental theorem of Hopf modules for `F k`: the map `a ⊗ v ↦ a v` from the free module
on the coinvariants is an isomorphism. -/
def coinvIso : free.obj (coinv F) ≅ (under F).obj (𝟙_ _) :=
  isoMk (X := free.obj (coinv F)) (Hopf.coinvEquiv ((under F).obj (𝟙_ _)).ρ (coaction F)
    (coaction_coassoc F) (coaction_counit F) (coaction_ρ F)) fun a =>
      TensorProduct.ext' fun (b : A) (v : Hopf.coinvariants (coaction F)) =>
        LinearMap.congr_fun (map_mul ((under F).obj (𝟙_ _)).ρ a b) v

/-- `coact` sends a coinvariant `v` to `p ⊗ v`. -/
theorem coact_coinv {P : BialgebraRep k A} (p : P) (v : Hopf.coinvariants (coaction F)) :
    (coact F p (𝟙_ _)).toLinearMap v = p ⊗ₜ[k] (v : (under F).obj (𝟙_ _)) := by
  refine (coact_apply F p _).trans ?_
  rw [Hopf.mem_coinvariants.1 v.2]
  exact congrArg (· ⊗ₜ[k] (v : (under F).obj (𝟙_ _))) (LinearMap.congr_fun (map_one P.ρ) p)

/-- For an `A`-module `M`, the isomorphism `A ⊗ (M ⊗ V) ≅ M ⊗ (A ⊗ V) ≅ M ⊗ F k ≅ F (M ⊗ k)`, where
`V` is the space of coinvariants. -/
def coinvTensorIso (M : BialgebraRep k A) :
    free.obj (space M ⊗ coinv F) ≅ (under F).obj (space M ⊗ 𝟙_ _) :=
  lineatorIso M (coinv F) ≪≫ whiskerLeftIso M (coinvIso F) ≪≫ (structureIso F M (𝟙_ _)).symm

/-- The value of `coinvTensorIso` at `1 ⊗ (m ⊗ v)`. -/
theorem coinvTensorIso_one_tmul {M : BialgebraRep k A} (m : M)
    (v : Hopf.coinvariants (coaction F)) :
    (coinvTensorIso F M).hom.toLinearMap ((1 : A) ⊗ₜ[k] (m ⊗ₜ[k] v)) =
      ((under F).map (insertLeft m (𝟙_ _))).toLinearMap v := by
  have h : (M ◁ (coinvIso F).hom).toLinearMap ((lineatorIso M (coinv F)).hom.toLinearMap
      ((1 : A) ⊗ₜ[k] (m ⊗ₜ[k] v))) = m ⊗ₜ[k] (v : (under F).obj (𝟙_ _)) :=
    (congrArg (M ◁ (coinvIso F).hom).toLinearMap (lineatorIso_hom_one M (coinv F) m v)).trans
      (congrArg (m ⊗ₜ[k] ·) (LinearMap.congr_fun (map_one ((under F).obj (𝟙_ _)).ρ) v))
  exact (congrArg (structureIso F M (𝟙_ _)).inv.toLinearMap
    (h.trans (coact_coinv F m v).symm)).trans (congrArg (fun f => f.toLinearMap
      (((under F).map (insertLeft m (𝟙_ _))).toLinearMap v)) (structureIso F M (𝟙_ _)).hom_inv_id)

/-- A vector space as the underlying space of an `A`-module with trivial action. -/
def trivialIso (M : BialgebraRep k k) : M ≅ space (BialgebraRep.trivial A M) :=
  isoMk (X := M) (Y := space (BialgebraRep.trivial A M)) (LinearEquiv.refl k M)
    (ofLinear (W := M) (W' := space (BialgebraRep.trivial A M)) LinearMap.id).comm

/-- The isomorphism `A ⊗ (M ⊗ V) ≅ F M` for a vector space `M`, where `V` is the space of
coinvariants. -/
def reconstruction (M : BialgebraRep k k) : free.obj (M ⊗ coinv F) ≅ (under F).obj M :=
  free.mapIso (whiskerRightIso (trivialIso (A := A) M) (coinv F)) ≪≫
    coinvTensorIso F (BialgebraRep.trivial A M) ≪≫
    (under F).mapIso (ρ_ (space (BialgebraRep.trivial A M)) ≪≫ (trivialIso (A := A) M).symm)

/-- The isomorphism sends `1 ⊗ (m ⊗ v)` to the image of `v` under `F k → F M`, `1 ↦ m`. -/
theorem reconstruction_one_tmul {M : BialgebraRep k k} (m : M)
    (v : Hopf.coinvariants (coaction F)) :
    (reconstruction F M).hom.toLinearMap ((1 : A) ⊗ₜ[k] (m ⊗ₜ[k] v)) =
      ((under F).map (pt m)).toLinearMap v := by
  let M' := BialgebraRep.trivial (k := k) A M
  let e : space M' ⊗ 𝟙_ _ ⟶ M := (ρ_ (space M')).hom ≫ (trivialIso (A := A) M).inv
  have h : (under F).map (insertLeft (P := M') m (𝟙_ _)) ≫ (under F).map e =
      (under F).map (pt m) := by
    rw [← Functor.map_comp]
    rfl
  exact (congrArg ((under F).map e).toLinearMap (coinvTensorIso_one_tmul F (M := M') m v)).trans
    (congrArg (fun f => f.toLinearMap v) h)

/-- The isomorphism is natural in the vector space. -/
theorem reconstruction_naturality {M M' : BialgebraRep k k} (f : M ⟶ M') :
    free.map (f ▷ coinv F) ≫ (reconstruction F M').hom =
      (reconstruction F M).hom ≫ (under F).map f :=
  free_tensor_hom_ext fun m (v : Hopf.coinvariants (coaction F)) => by
    have h : (under F).map (pt m) ≫ (under F).map f = (under F).map (pt (f.toLinearMap m)) := by
      rw [← Functor.map_comp, pt_comp]
    exact (reconstruction_one_tmul F (f.toLinearMap m) v).trans <|
      (congrArg (fun f => f.toLinearMap v) h).symm.trans
        (congrArg ((under F).map f).toLinearMap (reconstruction_one_tmul F m v)).symm

/-- The isomorphism is compatible with the structure isomorphisms. -/
theorem reconstruction_comm (P : BialgebraRep k A) (M : BialgebraRep k k) :
    (reconstruction F (space P ⊗ M)).hom ≫ (structureIso F P M).hom =
      free.map (α_ (space P) M (coinv F)).hom ≫ (lineatorIso P (M ⊗ coinv F)).hom ≫
        P ◁ (reconstruction F M).hom :=
  free_hom_ext <| eq_of_eq_tmul fun (p : P) (m : M) (v : Hopf.coinvariants (coaction F)) => by
    have h : (under F).map (pt (W := space P ⊗ M) (p ⊗ₜ[k] m)) ≫ (structureIso F P M).hom =
        coact F p (𝟙_ _) ≫ P ◁ (under F).map (pt m) := by
      rw [← coact_naturality, coact, ← Functor.map_comp_assoc]
      congr 2
      exact (pt_comp m (insertLeft p M)).symm
    refine (congrArg (structureIso F P M).hom.toLinearMap
      (reconstruction_one_tmul F (M := space P ⊗ M) (p ⊗ₜ[k] m) v)).trans ?_
    refine (congrArg (fun f => f.toLinearMap v) h).trans ?_
    refine (congrArg (P ◁ (under F).map (pt m)).toLinearMap (coact_coinv F p v)).trans ?_
    refine Eq.trans ?_ (congrArg (P ◁ (reconstruction F M).hom).toLinearMap
      (lineatorIso_hom_one P (M ⊗ coinv F) p (m ⊗ₜ[k] v))).symm
    exact congrArg (p ⊗ₜ[k] ·) (reconstruction_one_tmul F m v).symm

/-- The functor of `G`-categories `M ↦ A ⊗ (M ⊗ V)` given by a vector space `V`. -/
abbrev ofSpace (V : BialgebraRep k k) : point k A ⟶ regular k A :=
  (toInvariants (Bialgebra.unitBialgHom k A) (pullback k A)).obj (show regular k k from V)

/-- Each functor of `G`-categories from vector spaces to the sheaves on `G` is given by the space of
coinvariants. -/
def ofSpaceCoinvIso : ofSpace (coinv F) ≅ F :=
  ObjectProperty.isoMk _ <| ModuleFunctor.isoMk
    (NatIso.ofComponents (reconstruction F) (reconstruction_naturality F)) (reconstruction_comm F)

/-- The transformation of functors that underlies a morphism. -/
def underMap {F G : point k A ⟶ regular k A} (α : F ⟶ G) : under F ⟶ under G := α.hom.natTrans

/-- A morphism commutes with `coact`. -/
theorem coact_underMap {F G : point k A ⟶ regular k A} (α : F ⟶ G) {P : BialgebraRep k A} (p : P)
    (W : BialgebraRep k k) :
    coact F p W ≫ P ◁ (underMap α).app W = (underMap α).app W ≫ coact G p W := by
  have h : (underMap α).app (space P ⊗ W) ≫ (structureIso G P W).hom =
      (structureIso F P W).hom ≫ P ◁ (underMap α).app W := α.hom.comm P W
  rw [coact, coact, Category.assoc, ← h, NatTrans.naturality_assoc]

/-- A morphism maps coinvariants to coinvariants. -/
theorem underMap_mem_coinvariants {F G : point k A ⟶ regular k A} (α : F ⟶ G)
    {n : (under F).obj (𝟙_ _)} (hn : n ∈ Hopf.coinvariants (coaction F)) :
    ((underMap α).app (𝟙_ _)).toLinearMap n ∈ Hopf.coinvariants (coaction G) := by
  have h : coaction F n = (1 : A) ⊗ₜ[k] n := hn
  exact (congrArg (fun f => f.toLinearMap n)
    (coact_underMap α (P := reg k A) (1 : A) (𝟙_ _))).symm.trans
      (congrArg (reg k A ◁ (underMap α).app (𝟙_ _)).toLinearMap h)

end ModuleFunctor

/-! ### The invariants are the vector spaces -/

/-- The elements `1 ⊗ t` of `A ⊗ (k ⊗ V)` are coinvariant. -/
theorem one_tmul_mem_coinvariants (V : BialgebraRep k k) (t : k ⊗[k] V) :
    (1 : A) ⊗ₜ[k] t ∈ Hopf.coinvariants (coaction (ofSpace (A := A) V)) := by
  have h : coaction (ofSpace (A := A) V) ∘ₗ TensorProduct.mk k A (k ⊗[k] V) 1 =
      TensorProduct.mk k A (A ⊗[k] (k ⊗[k] V)) 1 ∘ₗ TensorProduct.mk k A (k ⊗[k] V) 1 :=
    TensorProduct.ext' fun c v => lineatorIso_hom_one (reg k A) (𝟙_ _ ⊗ V) (1 : A) (c ⊗ₜ[k] v)
  exact LinearMap.congr_fun h t

/-- The map `a ⊗ (c ⊗ v) ↦ ε(a) c v`, the fibre at the unit of `G`. -/
def atUnit (V : BialgebraRep k k) : A ⊗[k] (k ⊗[k] V) →ₗ[k] V :=
  (TensorProduct.lid k V).toLinearMap ∘ₗ (TensorProduct.lid k (k ⊗[k] V)).toLinearMap ∘ₗ
    Coalgebra.counit.rTensor (k ⊗[k] V)

/-- The fibre of `1 ⊗ (1 ⊗ v)` at the unit is `v`. -/
theorem atUnit_one_tmul {V : BialgebraRep k k} (v : V) :
    atUnit V ((1 : A) ⊗ₜ[k] ((1 : k) ⊗ₜ[k] v)) = v := by
  simp [atUnit]

/-- A coinvariant of `A ⊗ (k ⊗ V)` is determined by its fibre at the unit. -/
theorem eq_one_tmul_atUnit (V : BialgebraRep k k) {n : A ⊗[k] (k ⊗[k] V)}
    (hn : n ∈ Hopf.coinvariants (coaction (ofSpace (A := A) V))) :
    n = (1 : A) ⊗ₜ[k] ((1 : k) ⊗ₜ[k] atUnit V n) := by
  let F := ofSpace (A := A) V
  let N := (under F).obj (𝟙_ _)
  let P : A ⊗[k] (k ⊗[k] V) →ₗ[k] A ⊗[k] (k ⊗[k] V) := Hopf.coinvProj N.ρ (coaction F)
  have h : P = TensorProduct.mk k A (k ⊗[k] V) 1 ∘ₗ TensorProduct.mk k k V 1 ∘ₗ atUnit V := by
    refine TensorProduct.ext' fun a t => ?_
    let x : A ⊗[k] (k ⊗[k] V) := 1 ⊗ₜ[k] t
    have ha : N.ρ a x = a ⊗ₜ[k] t := congrArg (· ⊗ₜ[k] t) (mul_one a)
    have h₁ := Hopf.coinvProj_act N.ρ (coaction F) (coaction_ρ F) a x
    rw [Hopf.coinvProj_of_mem N.ρ (coaction F) (one_tmul_mem_coinvariants V t), ha] at h₁
    refine h₁.trans ((TensorProduct.tmul_smul _ _ _).symm.trans (congrArg ((1 : A) ⊗ₜ[k] ·) ?_))
    exact ((TensorProduct.lid k V).symm_apply_apply _).symm
  exact (Hopf.coinvProj_of_mem N.ρ (coaction F) hn).symm.trans (LinearMap.congr_fun h n)

instance : (toInvariants (Bialgebra.unitBialgHom k A) (pullback k A)).Faithful where
  map_injective {X Y f g} h := by
    let V : BialgebraRep k k := X
    let W : BialgebraRep k k := Y
    let f' : V ⟶ W := f
    let g' : V ⟶ W := g
    have h' : (free (A := A)).map (𝟙_ _ ◁ f') = free.map (𝟙_ _ ◁ g') :=
      congrArg (fun α => (underMap α).app (𝟙_ _)) h
    have hfg : f' = g' := Hom.ext <| LinearMap.ext fun v =>
      (atUnit_one_tmul (A := A) (f'.toLinearMap v)).symm.trans <| (congrArg (fun α => atUnit W
        (α.toLinearMap ((1 : A) ⊗ₜ[k] ((1 : k) ⊗ₜ[k] v)))) h').trans (atUnit_one_tmul _)
    exact hfg

instance : (toInvariants (Bialgebra.unitBialgHom k A) (pullback k A)).Full where
  map_surjective {X Y} α := by
    let V : BialgebraRep k k := X
    let W : BialgebraRep k k := Y
    let α' : under (ofSpace (A := A) V) ⟶ under (ofSpace (A := A) W) := underMap α
    let T : A ⊗[k] (k ⊗[k] V) →ₗ[k] A ⊗[k] (k ⊗[k] W) := (α'.app (𝟙_ _)).toLinearMap
    let f : V ⟶ W := ofLinear (atUnit W ∘ₗ T ∘ₗ TensorProduct.mk k A (k ⊗[k] V) 1 ∘ₗ
      TensorProduct.mk k k V 1)
    have hf (v : V) : T ((1 : A) ⊗ₜ[k] ((1 : k) ⊗ₜ[k] v)) =
        (1 : A) ⊗ₜ[k] ((1 : k) ⊗ₜ[k] f.toLinearMap v) :=
      eq_one_tmul_atUnit W (underMap_mem_coinvariants α (one_tmul_mem_coinvariants V (1 ⊗ₜ[k] v)))
    refine ⟨f, ObjectProperty.hom_ext _ (ModuleFunctor.hom_ext (NatTrans.ext (funext fun M => ?_)))⟩
    let M' : BialgebraRep k k := M
    have h : free.map (M' ◁ f) = α'.app M' := free_tensor_hom_ext fun m v => by
      have hm (Z : BialgebraRep k k) (z : Z) : (free.map (pt m ▷ Z)).toLinearMap
          ((1 : A) ⊗ₜ[k] ((1 : k) ⊗ₜ[k] z)) = (1 : A) ⊗ₜ[k] (m ⊗ₜ[k] z) :=
        congrArg (fun m => (1 : A) ⊗ₜ[k] (m ⊗ₜ[k] z)) (one_smul k m)
      have hn : free.map (pt m ▷ V) ≫ α'.app M' = α'.app (𝟙_ _) ≫ free.map (pt m ▷ W) :=
        α'.naturality (pt m)
      exact (hm W (f.toLinearMap v)).symm.trans <|
        (congrArg (free.map (pt m ▷ W)).toLinearMap (hf v)).symm.trans <|
          (congrArg (fun g => g.toLinearMap ((1 : A) ⊗ₜ[k] ((1 : k) ⊗ₜ[k] v))) hn).symm.trans <|
            congrArg (α'.app M').toLinearMap (hm V v)
    exact h

variable (k A) in
/-- **The weak invariants of the sheaves on `G` are the vector spaces**: each functor of
`G`-categories from vector spaces to the sheaves on `G` is `M ↦ A ⊗ (M ⊗ V)` for a vector space
`V`, and the morphisms between two such functors are the linear maps between the vector spaces. -/
theorem isEquivalence_toInvariants_pullback :
    (toInvariants (Bialgebra.unitBialgHom k A) (pullback k A)).IsEquivalence where
  essSurj := ⟨fun F => ⟨coinv F, ⟨ofSpaceCoinvIso F⟩⟩⟩

end ComplementaryLemmas.SheavesOnGroup
