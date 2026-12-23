/-
The bi-invariants of the trivial group: bimodule functors on vector spaces are vector spaces.
-/
import Canon.Lemmas.TensorCat.Dual.TwoSidedAction
import Canon.RepresentationTheory.GeometricLanglands.Averaging.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# The bi-invariants of the trivial group

For the trivial group the bi-invariants of a category with a two-sided action are the functors from
vector spaces to vector spaces that commute with tensoring on both sides. Such a functor is the
tensor product with its value at the ground field: the comparison maps of the two actions are fixed
by the maps from the ground field, so they carry no data.

* `ComplementaryLemmas.BiInvariants.μₗ_tmul`: the comparison map of a bimodule functor on pure tensors.
* `ComplementaryLemmas.BiInvariants.homOfNatTrans`: every natural transformation between bimodule functors
  is a morphism of bimodule functors.
* `ComplementaryLemmas.BiInvariants.vectorSpaces`: evaluation at the ground field is an equivalence from
  bimodule functors to vector spaces.
-/

namespace ComplementaryLemmas.BiInvariants

open CategoryTheory MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear MonoidalOpposite
open scoped TensorProduct CategoryTheory.Prod

universe u

attribute [local instance] TensorCat.twoSidedLeftAction

variable {k : Type u} [Field k]

/-- The map `k → V` with value `v` at `1`. -/
def vec (V : ModuleCat.{u} k) (v : V) : 𝟙_ (ModuleCat.{u} k) ⟶ V :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton k V v)

/-- The map `k → V` with value `v` at `1`, applied to `1`. -/
theorem vec_one (V : ModuleCat.{u} k) (v : V) : (vec V v).hom (1 : k) = v :=
  one_smul k v

/-- The unit of the two-sided action on a pure tensor. -/
theorem actionUnit_tmul (V : ModuleCat.{u} k) (r r' : k) (v : V) :
    (λₗ V : 𝟙_ (ModuleCat.{u} k × (ModuleCat.{u} k)ᴹᵒᵖ) ⊙ₗ V ≅ V).hom.hom
      ((r ⊗ₜ[k] v) ⊗ₜ[k] r' :) = r' • r • v := by
  change (λ_ V).hom.hom (r' • (r ⊗ₜ[k] v)) = r' • r • v
  rw [map_smul]
  rfl

/-- The insertion `t → (a ⊗ t) ⊗ b`, `s ↦ (α ⊗ s) ⊗ β`. -/
def insert {a b : ModuleCat.{u} k} (α : a) (β : b) (t : ModuleCat.{u} k) : t ⟶ (a ⊗ t) ⊗ b :=
  ModuleCat.ofHom
    ((TensorProduct.mk k (a ⊗ t : ModuleCat.{u} k) b).flip β ∘ₗ TensorProduct.mk k a t α)

variable (F : WeakInvariants (ModuleCat.{u} k × (ModuleCat.{u} k)ᴹᵒᵖ) (ModuleCat.{u} k)
  (ModuleCat.{u} k))

/-- The comparison map of a bimodule functor `F` sends `(α ⊗ y) ⊗ β` to the image of `y` under the
value of `F` at the insertion of `α` and `β`. -/
theorem μₗ_tmul (a b t : ModuleCat.{u} k) (α : a) (β : b) (y : F.functor.obj t) :
    (μₗ F.functor ((a, mop b) : ModuleCat.{u} k × (ModuleCat.{u} k)ᴹᵒᵖ) t).hom
      ((α ⊗ₜ[k] y) ⊗ₜ[k] β : ((a ⊗ F.functor.obj t) ⊗ b : ModuleCat.{u} k)) =
      (F.functor.map (insert α β t)).hom y := by
  have h1 := μₗ_naturality_left F.functor (vec a α ×ₘ (vec b β).mop) t
  have h2 : μₗ F.functor (𝟙_ (ModuleCat.{u} k × (ModuleCat.{u} k)ᴹᵒᵖ)) t =
      (λₗ (F.functor.obj t)).hom ≫ F.functor.map (λₗ t).inv := by
    rw [μₗ_unitality, Category.assoc, ← F.functor.map_comp, Iso.hom_inv_id, F.functor.map_id,
      Category.comp_id]
  have h3 : (λₗ t).inv ≫ (vec a α ×ₘ (vec b β).mop) ⊵ₗ t = insert α β t := by
    ext s
    change ((vec a α).hom (1 : k) ⊗ₜ[k] s) ⊗ₜ[k] (vec b β).hom (1 : k) = (α ⊗ₜ[k] s) ⊗ₜ[k] β
    rw [vec_one, vec_one]
  have h4 : (vec a α ×ₘ (vec b β).mop) ⊵ₗ F.functor.obj t ≫ μₗ F.functor (a, mop b) t =
      (λₗ (F.functor.obj t)).hom ≫ F.functor.map (insert α β t) := by
    rw [h1, ← h3, F.functor.map_comp, ← Category.assoc, ← h2]
    rfl
  have h5 := congrArg (fun f => f.hom (((1 : k) ⊗ₜ[k] y) ⊗ₜ[k] (1 : k))) h4
  change (μₗ F.functor (a, mop b) t).hom
    (((vec a α).hom (1 : k) ⊗ₜ[k] y) ⊗ₜ[k] (vec b β).hom (1 : k)) =
    (F.functor.map (insert α β t)).hom ((λₗ (F.functor.obj t)).hom.hom _) at h5
  rwa [vec_one, vec_one, actionUnit_tmul, one_smul, one_smul] at h5

/-- Morphisms out of the two-sided action agree if they agree on pure tensors. -/
theorem action_ext {a b t Y : ModuleCat.{u} k} {g g' : (a ⊗ t) ⊗ b ⟶ Y}
    (h : ∀ (α : a) (s : t) (β : b), g.hom ((α ⊗ₜ[k] s) ⊗ₜ[k] β) = g'.hom ((α ⊗ₜ[k] s) ⊗ₜ[k] β)) :
    g = g' := by
  ext : 1
  refine TensorProduct.ext_threefold h

variable {F} {G : WeakInvariants (ModuleCat.{u} k × (ModuleCat.{u} k)ᴹᵒᵖ) (ModuleCat.{u} k)
  (ModuleCat.{u} k)}

/-- Every natural transformation between bimodule functors on vector spaces is a morphism of
bimodule functors. -/
def homOfNatTrans (τ : F.functor ⟶ G.functor) : F ⟶ G where
  τ := τ
  comm a t := action_ext fun α y β => by
    have h1 := μₗ_tmul F a.1 a.2.unmop t α β y
    have h2 := μₗ_tmul G a.1 a.2.unmop t α β ((τ.app t).hom y)
    have h3 := congrArg (fun f => f.hom y) (τ.naturality (insert α β t))
    exact h2.trans (h3.symm.trans (congrArg (τ.app _).hom h1.symm))

/-- The tensor product of a vector space with two copies of the ground field. -/
def rightUnits (t : ModuleCat.{u} k) :
    ((t, mop (𝟙_ (ModuleCat.{u} k))) : ModuleCat.{u} k × (ModuleCat.{u} k)ᴹᵒᵖ) ⊙ₗ
      𝟙_ (ModuleCat.{u} k) ≅ t :=
  ρ_ (t ⊗ 𝟙_ (ModuleCat.{u} k)) ≪≫ ρ_ t

/-- The insertion of a vector and a scalar next to the ground field, read in the vector space. -/
theorem insert_rightUnits (t : ModuleCat.{u} k) (α : t) (r : k) :
    insert α (show 𝟙_ (ModuleCat.{u} k) from r) (𝟙_ (ModuleCat.{u} k)) ≫ (rightUnits t).hom =
      vec t (r • α) := by
  ext
  change (ρ_ t).hom.hom (r • (α ⊗ₜ[k] (1 : k))) = (1 : k) • r • α
  rw [map_smul, one_smul]
  exact congrArg (r • ·) (one_smul k α)

variable (F) in
/-- The value of a bimodule functor at a vector space as its value at the ground field, tensored
with the vector space. -/
def fromUnit (t : ModuleCat.{u} k) :
    ((t, mop (𝟙_ (ModuleCat.{u} k))) : ModuleCat.{u} k × (ModuleCat.{u} k)ᴹᵒᵖ) ⊙ₗ
      F.functor.obj (𝟙_ (ModuleCat.{u} k)) ≅ F.functor.obj t :=
  Functor.LeftLinear.μₗIso F.functor _ _ ≪≫ F.functor.mapIso (rightUnits t)

variable (F) in
/-- The map `fromUnit` on pure tensors. -/
theorem fromUnit_tmul (t : ModuleCat.{u} k) (α : t) (r : k)
    (x : F.functor.obj (𝟙_ (ModuleCat.{u} k))) :
    (fromUnit F t).hom.hom ((α ⊗ₜ[k] x) ⊗ₜ[k] r :) = (F.functor.map (vec t (r • α))).hom x := by
  rw [← insert_rightUnits, F.functor.map_comp]
  exact congrArg (F.functor.map (rightUnits t).hom).hom (μₗ_tmul F t (𝟙_ _) (𝟙_ _) α r x)

/-- Morphisms out of a value of a bimodule functor are determined by their composites with the
images of the maps from the ground field. -/
theorem map_vec_ext {t Y : ModuleCat.{u} k} {g g' : F.functor.obj t ⟶ Y}
    (h : ∀ α, F.functor.map (vec t α) ≫ g = F.functor.map (vec t α) ≫ g') : g = g' := by
  rw [← cancel_epi (fromUnit F t).hom]
  refine action_ext fun α x r => ?_
  have h1 := fromUnit_tmul F t α r x
  exact (congrArg g.hom h1).trans ((congrArg (fun f => f.hom x) (h (r • α))).trans
    (congrArg g'.hom h1).symm)

variable (F G) in
/-- Every map between the values at the ground field of two bimodule functors extends to a natural
transformation. -/
theorem exists_natTrans
    (g : F.functor.obj (𝟙_ (ModuleCat.{u} k)) ⟶ G.functor.obj (𝟙_ (ModuleCat.{u} k))) :
    ∃ τ : F.functor ⟶ G.functor, τ.app (𝟙_ (ModuleCat.{u} k)) = g := by
  let app (t : ModuleCat.{u} k) : F.functor.obj t ⟶ G.functor.obj t :=
    (fromUnit F t).inv ≫ (_ ⊴ₗ g) ≫ (fromUnit G t).hom
  have happ (t : ModuleCat.{u} k) (α : t) :
      F.functor.map (vec t α) ≫ app t = g ≫ G.functor.map (vec t α) := by
    ext x
    have h1 := fromUnit_tmul F t α 1 x
    have h2 := fromUnit_tmul G t α 1 (g.hom x)
    have h3 := congrArg (fun f => f.hom ((α ⊗ₜ[k] x) ⊗ₜ[k] (1 : k))) (fromUnit F t).hom_inv_id
    rw [one_smul] at h1 h2
    change (fromUnit G t).hom.hom ((_ ⊴ₗ g).hom ((fromUnit F t).inv.hom
      ((F.functor.map (vec t α)).hom x))) = _
    rw [← h1]
    exact (congrArg (fun z => (fromUnit G t).hom.hom ((_ ⊴ₗ g).hom z)) h3).trans h2
  refine ⟨{ app := app, naturality := fun t t' φ => map_vec_ext fun α => ?_ }, ?_⟩
  · have h : vec t α ≫ φ = vec t' (φ.hom α) := by
      ext
      simp [vec]
    rw [← Category.assoc, ← F.functor.map_comp, h, happ, ← Category.assoc, happ, Category.assoc,
      ← G.functor.map_comp, h]
  · have h := happ (𝟙_ _) (1 : k)
    have h1 : vec (𝟙_ (ModuleCat.{u} k)) (1 : k) = 𝟙 _ := by
      ext
      exact mul_one (1 : k)
    rwa [h1, F.functor.map_id, G.functor.map_id, Category.id_comp, Category.comp_id] at h

variable (k) in
/-- Evaluation at the ground field, on the bimodule functors of vector spaces. -/
abbrev evalUnit : WeakInvariants (ModuleCat.{u} k × (ModuleCat.{u} k)ᴹᵒᵖ) (ModuleCat.{u} k)
    (ModuleCat.{u} k) ⥤ ModuleCat.{u} k :=
  WeakInvariants.oblv (𝟙_ (ModuleCat.{u} k))

instance : (evalUnit k).Faithful where
  map_injective {F G} f g h := WeakInvariants.Hom.ext <| by
    ext t : 2
    refine map_vec_ext fun α => ?_
    rw [f.τ.naturality, g.τ.naturality]
    exact congrArg (· ≫ _) h

instance : (evalUnit k).Full where
  map_surjective {F G} g := by
    obtain ⟨τ, hτ⟩ := exists_natTrans F G g
    exact ⟨homOfNatTrans τ, hτ⟩

section Existence

/-- Morphisms out of the two-sided action on a tensor product agree if they agree on pure
tensors. -/
theorem action_ext₄ {a b V t Y : ModuleCat.{u} k} {g g' : (a ⊗ (V ⊗ t)) ⊗ b ⟶ Y}
    (h : ∀ (α : a) (v : V) (s : t) (β : b), g.hom ((α ⊗ₜ[k] (v ⊗ₜ[k] s)) ⊗ₜ[k] β) =
      g'.hom ((α ⊗ₜ[k] (v ⊗ₜ[k] s)) ⊗ₜ[k] β)) : g = g' :=
  action_ext fun α s β => by
    induction s using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero, TensorProduct.zero_tmul, map_zero]
    | add s s' hs hs' =>
      rw [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, map_add, hs, hs']
    | tmul v s => exact h α v s β

/-- Morphisms out of a double two-sided action on a tensor product agree if they agree on pure
tensors. -/
theorem action_ext₆ {a a' b b' V t Y : ModuleCat.{u} k}
    {g g' : ((a ⊗ a') ⊗ (V ⊗ t)) ⊗ (b' ⊗ b) ⟶ Y}
    (h : ∀ (α : a) (α' : a') (v : V) (s : t) (β' : b') (β : b),
      g.hom (((α ⊗ₜ[k] α') ⊗ₜ[k] (v ⊗ₜ[k] s)) ⊗ₜ[k] (β' ⊗ₜ[k] β)) =
        g'.hom (((α ⊗ₜ[k] α') ⊗ₜ[k] (v ⊗ₜ[k] s)) ⊗ₜ[k] (β' ⊗ₜ[k] β))) : g = g' :=
  action_ext₄ fun α v s β => by
    induction α using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.zero_tmul, map_zero]
    | add α α' hα hα' => simp only [TensorProduct.add_tmul, map_add, hα, hα']
    | tmul α α' =>
      induction β using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.tmul_zero, map_zero]
      | add β β' hβ hβ' => simp only [TensorProduct.tmul_add, map_add, hβ, hβ']
      | tmul β' β => exact h α α' v s β' β

variable (V : ModuleCat.{u} k)

/-- The tensor product with a vector space commutes with tensoring on both sides. -/
def lineator (x : ModuleCat.{u} k × (ModuleCat.{u} k)ᴹᵒᵖ) (t : ModuleCat.{u} k) :
    x ⊙ₗ (V ⊗ t) ≅ V ⊗ (x ⊙ₗ t) :=
  whiskerRightIso ((α_ _ _ _).symm ≪≫ whiskerRightIso (β_ _ _) _ ≪≫ α_ _ _ _) _ ≪≫ α_ _ _ _

/-- The tensor product with a vector space, as a lax bimodule functor. -/
@[instance_reducible]
def tensorLeftLax : (tensorLeft V).LaxLeftLinear (ModuleCat.{u} k × (ModuleCat.{u} k)ᴹᵒᵖ) where
  μₗ x t := (lineator V x t).hom
  μₗ_naturality_left f t := action_ext₄ fun α v s β => rfl
  μₗ_naturality_right x t t' φ := action_ext₄ fun α v s β => rfl
  μₗ_associativity x y t := action_ext₆ fun α α' v s β' β => rfl
  μₗ_unitality t := action_ext₄ fun r v s r' => by
    refine (actionUnit_tmul (V ⊗ t) r r' (v ⊗ₜ[k] s)).trans (Eq.trans ?_
      (congrArg (fun z : t => v ⊗ₜ[k] z) (actionUnit_tmul t r r' s)).symm)
    rw [TensorProduct.tmul_smul, TensorProduct.tmul_smul]

attribute [local instance] tensorLeftLax

/-- The tensor product with a vector space, as a bimodule functor. -/
@[instance_reducible]
def tensorLeftLinear : (tensorLeft V).LeftLinear (ModuleCat.{u} k × (ModuleCat.{u} k)ᴹᵒᵖ) where
  δₗ x t := (lineator V x t).inv
  δₗ_naturality_left {x _} f t := by
    rw [← cancel_epi (lineator V x t).hom]
    exact action_ext₄ fun α v s β => rfl
  δₗ_naturality_right x t t' φ := by
    rw [← cancel_epi (lineator V x t).hom]
    exact action_ext₄ fun α v s β => rfl
  δₗ_associativity x y t := by
    rw [← cancel_epi (lineator V (x ⊗ y) t).hom]
    exact action_ext₆ fun α α' v s β' β => rfl
  δₗ_unitality_inv t := (Iso.eq_comp_inv _).2 (μₗ_unitality_inv (tensorLeft V) t)
  μₗ_comp_δₗ x t := (lineator V x t).hom_inv_id
  δₗ_comp_μₗ x t := (lineator V x t).inv_hom_id

variable (k) in
instance : (evalUnit k).EssSurj where
  mem_essImage V :=
    letI := tensorLeftLinear V
    ⟨⟨tensorLeft V⟩, ⟨ρ_ V⟩⟩

end Existence

instance : (evalUnit k).IsEquivalence where

variable (k) in
/-- **The bi-invariants of the trivial group are vector spaces.** The category of functors from
vector spaces to vector spaces that commute with tensoring on both sides is equivalent to the
category of vector spaces, by evaluation at the ground field. -/
noncomputable def vectorSpaces : WeakInvariants (ModuleCat.{u} k × (ModuleCat.{u} k)ᴹᵒᵖ)
    (ModuleCat.{u} k) (ModuleCat.{u} k) ≌ ModuleCat.{u} k :=
  (evalUnit k).asEquivalence

end ComplementaryLemmas.BiInvariants
