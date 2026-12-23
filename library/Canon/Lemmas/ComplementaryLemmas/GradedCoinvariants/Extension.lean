/-
A balanced functor on pairs of vector spaces extends to the morphisms of constant families.
-/
import Canon.Lemmas.ComplementaryLemmas.GradedCoinvariants.Basic

/-!
# Balanced functors act on morphisms of constant families

Let `G` be a balanced functor on pairs of vector spaces over the representations of a group `A`.
A morphism between the constant families at `V` and `V'` is a family of linear maps from `V` to
`V'` indexed by `A`. The balancing of `G` lets every such family act from `G (V, W)` to
`G (V', W)`.

* `ComplementaryLemmas.GradedCoinvariants.twist`: the automorphism of `G (V ⊗ M, W)` by which the
  balancing of a representation `M` differs from that of its underlying space with the trivial
  action.
* `ComplementaryLemmas.GradedCoinvariants.ins_ins_twist_tensor`: the automorphism of a tensor product of
  representations is the composite of those of its factors.
* `ComplementaryLemmas.GradedCoinvariants.extend`: the value of `G` at a morphism of constant families. It
  extends the value at linear maps (`ComplementaryLemmas.GradedCoinvariants.extend_map`), is compatible
  with composition (`ComplementaryLemmas.GradedCoinvariants.extend_comp`), and at the action of `A` on a
  representation it is the automorphism above (`ComplementaryLemmas.GradedCoinvariants.extend_action`).
-/

universe u

namespace ComplementaryLemmas.GradedCoinvariants

open CategoryTheory Limits MonoidalCategory

attribute [local instance] rightAction leftAction

noncomputable section

variable {k : Type u} [Field k] {A : Type} [Group A] {L : Type (u + 1)} [Category.{u} L]
  [Preadditive L] [Linear k L]
  (G : TensorCat.BalancedFunctor k (Action (ModuleCat.{u} k) A) (ModuleCat.{u} k)
    (ModuleCat.{u} k) L)

/-- The value of a balanced functor at a pair of vector spaces. -/
abbrev val (V W : ModuleCat.{u} k) : L := (G.functor.obj V).obj W

/-- The value of a balanced functor at a linear map in the first variable. -/
def mapL {V V' : ModuleCat.{u} k} (f : V ⟶ V') (W : ModuleCat.{u} k) : val G V W ⟶ val G V' W :=
  (G.functor.map f).app W

/-- The value of a balanced functor at a linear map in the second variable. -/
def mapR (V : ModuleCat.{u} k) {W W' : ModuleCat.{u} k} (g : W ⟶ W') : val G V W ⟶ val G V W' :=
  (G.functor.obj V).map g

/-- The first variable respects identities. -/
theorem mapL_id (V W : ModuleCat.{u} k) : mapL G (𝟙 V) W = 𝟙 _ := by
  simp [mapL]

/-- The second variable respects identities. -/
theorem mapR_id (V W : ModuleCat.{u} k) : mapR G V (𝟙 W) = 𝟙 _ := by
  simp [mapR]

/-- The first variable respects composition. -/
@[reassoc]
theorem mapL_comp {V V' V'' : ModuleCat.{u} k} (f : V ⟶ V') (f' : V' ⟶ V'') (W : ModuleCat.{u} k) :
    mapL G (f ≫ f') W = mapL G f W ≫ mapL G f' W := by
  simp [mapL]

/-- The second variable respects composition. -/
@[reassoc]
theorem mapR_comp (V : ModuleCat.{u} k) {W W' W'' : ModuleCat.{u} k} (g : W ⟶ W') (g' : W' ⟶ W'') :
    mapR G V (g ≫ g') = mapR G V g ≫ mapR G V g' := by
  simp [mapR]

/-- Linear maps in the two variables commute. -/
@[reassoc]
theorem mapL_mapR {V V' : ModuleCat.{u} k} (f : V ⟶ V') {W W' : ModuleCat.{u} k} (g : W ⟶ W') :
    mapL G f W ≫ mapR G V' g = mapR G V g ≫ mapL G f W' :=
  ((G.functor.map f).naturality g).symm

section Balancing

variable {X Y : ModuleCat.{u} k} (ρ : A →* End X) (σ : A →* End Y)

/-- The balancing isomorphism of an action `ρ` of the group on a vector space `X`. -/
def beta (V : ModuleCat.{u} k) (W : ModuleCat.{u} k) : val G (V ⊗ X) W ≅ val G V (X ⊗ W) :=
  G.balancing V ⟨X, ρ⟩ W

/-- The balancing is natural in the first variable. -/
@[reassoc]
theorem beta_left {V V' : ModuleCat.{u} k} (f : V ⟶ V') (W : ModuleCat.{u} k) :
    mapL G (f ▷ X) W ≫ (beta G ρ V' W).hom = (beta G ρ V W).hom ≫ mapL G f (X ⊗ W) := by
  have h := G.balancing_naturality f (𝟙 (⟨X, ρ⟩ : Action (ModuleCat.{u} k) A)) (𝟙 W)
  change mapL G (f ⊗ₘ 𝟙 X) W ≫ mapR G (V' ⊗ X) (𝟙 W) ≫ (beta G ρ V' W).hom =
    (beta G ρ V W).hom ≫ mapL G f (X ⊗ W) ≫ mapR G V' (𝟙 X ⊗ₘ 𝟙 W) at h
  rwa [tensorHom_id, mapR_id, Category.id_comp, id_tensorHom_id, mapR_id, Category.comp_id] at h

/-- The balancing is natural in the second variable. -/
@[reassoc]
theorem beta_right (V : ModuleCat.{u} k) {W W' : ModuleCat.{u} k} (h : W ⟶ W') :
    mapR G (V ⊗ X) h ≫ (beta G ρ V W').hom = (beta G ρ V W).hom ≫ mapR G V (X ◁ h) := by
  have e := G.balancing_naturality (𝟙 V) (𝟙 (⟨X, ρ⟩ : Action (ModuleCat.{u} k) A)) h
  change mapL G (𝟙 V ⊗ₘ 𝟙 X) W ≫ mapR G (V ⊗ X) h ≫ (beta G ρ V W').hom =
    (beta G ρ V W).hom ≫ mapL G (𝟙 V) (X ⊗ W) ≫ mapR G V (𝟙 X ⊗ₘ h) at e
  rwa [id_tensorHom_id, mapL_id, Category.id_comp, mapL_id, Category.id_comp, id_tensorHom] at e

variable {ρ σ} in
/-- The balancing is natural in the representation. -/
@[reassoc]
theorem beta_mid (V : ModuleCat.{u} k) {g : X ⟶ Y} (hg : ∀ a, ρ a ≫ g = g ≫ σ a)
    (W : ModuleCat.{u} k) :
    mapL G (V ◁ g) W ≫ (beta G σ V W).hom = (beta G ρ V W).hom ≫ mapR G V (g ▷ W) := by
  have h := G.balancing_naturality (𝟙 V) (⟨g, hg⟩ : Action.Hom ⟨X, ρ⟩ ⟨Y, σ⟩) (𝟙 W)
  change mapL G (𝟙 V ⊗ₘ g) W ≫ mapR G (V ⊗ Y) (𝟙 W) ≫ (beta G σ V W).hom =
    (beta G ρ V W).hom ≫ mapL G (𝟙 V) (X ⊗ W) ≫ mapR G V (g ⊗ₘ 𝟙 W) at h
  rwa [id_tensorHom, mapR_id, Category.id_comp, mapL_id, Category.id_comp, tensorHom_id] at h

/-- The action on the tensor product of two vector spaces with actions. -/
def tensorAction : A →* End (X ⊗ Y) :=
  ((⟨X, ρ⟩ : Action (ModuleCat.{u} k) A) ⊗ ⟨Y, σ⟩).ρ

/-- The balancing of a tensor product is the composite of the balancings of its factors. -/
theorem beta_tensor (V : ModuleCat.{u} k) (W : ModuleCat.{u} k) :
    mapL G (α_ V X Y).inv W ≫ (beta G σ (V ⊗ X) W).hom ≫ (beta G ρ V (Y ⊗ W)).hom =
      (beta G (tensorAction ρ σ) V W).hom ≫ mapR G V (α_ X Y W).hom :=
  G.pentagon V ⟨X, ρ⟩ ⟨Y, σ⟩ W

/-- The balancing of the trivial representation on the field is the unitor. -/
theorem beta_unit (V W : ModuleCat.{u} k) :
    (beta G (1 : A →* End (𝟙_ (ModuleCat.{u} k))) V W).hom ≫ mapR G V (λ_ W).hom =
      mapL G (ρ_ V).hom W :=
  G.triangle V W

/-- The tensor product of two trivial actions is trivial. -/
theorem tensorAction_one_one : tensorAction (1 : A →* End X) (1 : A →* End Y) = 1 := by
  ext1 a
  exact id_tensorHom_id X Y

/-- The linear map `w ↦ n ⊗ w`. -/
def insLeft {X : ModuleCat.{u} k} (x : X) (W : ModuleCat.{u} k) : W ⟶ X ⊗ W :=
  ModuleCat.ofHom (TensorProduct.mk k X W x)

/-- The balancing of a trivial action moves an inserted vector from one variable to the other. -/
theorem ins_beta_one (V : ModuleCat.{u} k) (x : X) (W : ModuleCat.{u} k) :
    mapL G (ins V x) W ≫ (beta G (1 : A →* End X) V W).hom = mapR G V (insLeft x W) := by
  let g : 𝟙_ (ModuleCat.{u} k) ⟶ X := ModuleCat.ofHom (LinearMap.toSpanSingleton k X x)
  have h₁ : ins V x = (ρ_ V).inv ≫ V ◁ g := by
    rw [Iso.eq_inv_comp]
    refine ModuleCat.hom_ext (TensorProduct.ext' fun v r => ?_)
    change (r • v) ⊗ₜ[k] x = v ⊗ₜ[k] (r • x)
    rw [TensorProduct.smul_tmul]
  have h₂ : insLeft x W = (λ_ W).inv ≫ g ▷ W := by
    rw [Iso.eq_inv_comp]
    refine ModuleCat.hom_ext (TensorProduct.ext' fun r w => ?_)
    change x ⊗ₜ[k] (r • w) = (r • x) ⊗ₜ[k] w
    rw [TensorProduct.smul_tmul]
  have h₃ : mapL G (ρ_ V).inv W ≫ (beta G (1 : A →* End (𝟙_ (ModuleCat.{u} k))) V W).hom =
      mapR G V (λ_ W).inv := by
    have h := beta_unit (A := A) G V W
    have h' : (beta G (1 : A →* End (𝟙_ (ModuleCat.{u} k))) V W).hom =
        mapL G (ρ_ V).hom W ≫ mapR G V (λ_ W).inv := by
      rw [← h, Category.assoc, ← mapR_comp, Iso.hom_inv_id, mapR_id, Category.comp_id]
    rw [h', ← mapL_comp_assoc, Iso.inv_hom_id, mapL_id, Category.id_comp]
  have h₄ := beta_mid G (ρ := (1 : A →* End (𝟙_ (ModuleCat.{u} k)))) (σ := (1 : A →* End X)) V
    (g := g) (fun a => (Category.id_comp g).trans (Category.comp_id g).symm) W
  rw [h₁, mapL_comp, Category.assoc, h₄, reassoc_of% h₃, h₂, mapR_comp]

/-- The automorphism of `G (V ⊗ X, W)` by which the balancing of an action on `X` differs from that
of the trivial action. -/
def twist (V : ModuleCat.{u} k) (W : ModuleCat.{u} k) : val G (V ⊗ X) W ≅ val G (V ⊗ X) W :=
  beta G (1 : A →* End X) V W ≪≫ (beta G ρ V W).symm

/-- The automorphism of a trivial action is the identity. -/
theorem twist_one (V W : ModuleCat.{u} k) : (twist G (1 : A →* End X) V W).hom = 𝟙 _ :=
  Iso.hom_inv_id _

variable {ρ σ} in
/-- A morphism that is compatible with the balancings of two actions and with those of the trivial
actions commutes with the automorphisms. -/
theorem twist_comm {V W V' W' : ModuleCat.{u} k} (p : val G (V ⊗ X) W ⟶ val G (V' ⊗ Y) W')
    (q : val G V (X ⊗ W) ⟶ val G V' (Y ⊗ W'))
    (h₁ : p ≫ (beta G (1 : A →* End Y) V' W').hom = (beta G (1 : A →* End X) V W).hom ≫ q)
    (h₂ : p ≫ (beta G σ V' W').hom = (beta G ρ V W).hom ≫ q) :
    p ≫ (twist G σ V' W').hom = (twist G ρ V W).hom ≫ p := by
  have h₃ : (beta G ρ V W).inv ≫ p = q ≫ (beta G σ V' W').inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, h₂]
  change p ≫ (beta G (1 : A →* End Y) V' W').hom ≫ (beta G σ V' W').inv =
    ((beta G (1 : A →* End X) V W).hom ≫ (beta G ρ V W).inv) ≫ p
  rw [reassoc_of% h₁, Category.assoc, h₃]

/-- The automorphism of an action is natural in the first variable. -/
@[reassoc]
theorem twist_left {V V' : ModuleCat.{u} k} (f : V ⟶ V') (W : ModuleCat.{u} k) :
    mapL G (f ▷ X) W ≫ (twist G ρ V' W).hom = (twist G ρ V W).hom ≫ mapL G (f ▷ X) W :=
  twist_comm G _ (mapL G f (X ⊗ W)) (beta_left G 1 f W) (beta_left G ρ f W)

/-- The automorphism of an action is natural in the second variable. -/
@[reassoc]
theorem twist_right (V : ModuleCat.{u} k) {W W' : ModuleCat.{u} k} (h : W ⟶ W') :
    mapR G (V ⊗ X) h ≫ (twist G ρ V W').hom = (twist G ρ V W).hom ≫ mapR G (V ⊗ X) h :=
  twist_comm G _ (mapR G V (X ◁ h)) (beta_right G 1 V h) (beta_right G ρ V h)

variable {ρ σ} in
/-- The automorphism of an action is natural in the representation. -/
@[reassoc]
theorem twist_mid (V : ModuleCat.{u} k) {g : X ⟶ Y} (hg : ∀ a, ρ a ≫ g = g ≫ σ a)
    (W : ModuleCat.{u} k) :
    mapL G (V ◁ g) W ≫ (twist G σ V W).hom = (twist G ρ V W).hom ≫ mapL G (V ◁ g) W :=
  twist_comm G _ (mapR G V (g ▷ W))
    (beta_mid G V (fun _ => (Category.id_comp g).trans (Category.comp_id g).symm) W)
    (beta_mid G V hg W)

/-- The balancing of a tensor product after the associator. -/
theorem associator_beta_tensor (V W : ModuleCat.{u} k) :
    mapL G (α_ V X Y).hom W ≫ (beta G (tensorAction ρ σ) V W).hom =
      (beta G σ (V ⊗ X) W).hom ≫ (beta G ρ V (Y ⊗ W)).hom ≫ mapR G V (α_ X Y W).inv := by
  have h := congrArg (fun t => mapL G (α_ V X Y).hom W ≫ t ≫ mapR G V (α_ X Y W).inv)
    (beta_tensor G ρ σ V W)
  simp only [Category.assoc, ← mapL_comp_assoc, ← mapR_comp, Iso.hom_inv_id, mapL_id, mapR_id,
    Category.id_comp, Category.comp_id] at h
  exact h.symm

/-- On inserted vectors, the automorphism of a tensor product of two actions is the composite of the
automorphisms of its factors, each applied after the insertion of its vector. -/
theorem ins_ins_twist_tensor (V W : ModuleCat.{u} k) (x : X) (y : Y) :
    mapL G (ins V x ≫ ins (V ⊗ X) y ≫ (α_ V X Y).hom) W ≫
        (twist G (tensorAction ρ σ) V W).hom =
      mapL G (ins V x) W ≫ (twist G ρ V W).hom ≫ mapL G (ins (V ⊗ X) y) W ≫
        (twist G σ (V ⊗ X) W).hom ≫ mapL G (α_ V X Y).hom W := by
  have h₁ := associator_beta_tensor G (1 : A →* End X) (1 : A →* End Y) V W
  rw [tensorAction_one_one] at h₁
  have h₂ : mapR G V (α_ X Y W).inv ≫ (beta G (tensorAction ρ σ) V W).inv =
      (beta G ρ V (Y ⊗ W)).inv ≫ (beta G σ (V ⊗ X) W).inv ≫ mapL G (α_ V X Y).hom W := by
    rw [Iso.comp_inv_eq, Category.assoc, Category.assoc, associator_beta_tensor,
      Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc]
  have h₃ := twist_right G ρ V (insLeft y W)
  rw [← ins_beta_one (A := A)] at h₃
  change _ ≫ (beta G (1 : A →* End X) V (Y ⊗ W)).hom ≫ (beta G ρ V (Y ⊗ W)).inv = _ at h₃
  change _ ≫ (beta G (1 : A →* End (X ⊗ Y)) V W).hom ≫ (beta G (tensorAction ρ σ) V W).inv = _
  have h₄ : (twist G σ (V ⊗ X) W).hom =
      (beta G (1 : A →* End Y) (V ⊗ X) W).hom ≫ (beta G σ (V ⊗ X) W).inv := rfl
  rw [mapL_comp, mapL_comp, Category.assoc, Category.assoc, reassoc_of% h₁, h₂,
    reassoc_of% h₃, h₄, Category.assoc]

end Balancing

/-- The basis vector at `1` of the regular representation. -/
def unitVec : (regular k A).V := Finsupp.single (1 : A) (1 : k)

/-- The value of a balanced functor at a morphism of constant families: insert the basis vector at
`1` of the regular representation, apply the automorphism of the regular representation, and then
the linear map that belongs to the morphism. -/
def extend {V V' : ModuleCat.{u} k} (t : (const k A).obj V ⟶ (const k A).obj V')
    (W : ModuleCat.{u} k) : val G V W ⟶ val G V' W :=
  mapL G (ins V (unitVec (k := k) (A := A))) W ≫ (twist G (regular k A).ρ V W).hom ≫
    mapL G (mate t) W

/-- The value at the morphism that in degree `a` is `v ↦ j (v ⊗ a m)`, for a vector `m` of a
representation and a linear map `j`. -/
theorem extend_eq {V V' : ModuleCat.{u} k} (M : Action (ModuleCat.{u} k) A) (m : M.V)
    (j : V ⊗ M.V ⟶ V') (t : (const k A).obj V ⟶ (const k A).obj V')
    (ht : ∀ a : Discrete A, t.app a = ins V ((M.ρ a.as).hom m) ≫ j) (W : ModuleCat.{u} k) :
    extend G t W = mapL G (ins V m) W ≫ (twist G M.ρ V W).hom ≫ mapL G j W := by
  have h₁ : mate t = V ◁ (orbit M m).hom ≫ j := by
    refine ModuleCat.hom_ext (TensorProduct.ext (LinearMap.ext fun v =>
      Finsupp.lhom_ext' fun a => LinearMap.ext_ring ?_))
    have h₂ := congrArg (fun f => f.hom v) ((ins_mate t ⟨a⟩).trans (ht ⟨a⟩))
    rw [regular_ρ_single, mul_one, ← orbit_single] at h₂
    exact h₂
  have h₂ : ins V m = ins V (unitVec (k := k) (A := A)) ≫ V ◁ (orbit M m).hom := by
    rw [ins_whiskerLeft, unitVec, orbit_single, map_one]
    rfl
  rw [extend, h₁, h₂, mapL_comp, mapL_comp, Category.assoc, ← twist_mid_assoc G V (orbit M m).comm]

/-- The value at a linear map, taken in all degrees, is the value of the balanced functor at it. -/
theorem extend_map {V V' : ModuleCat.{u} k} (f : V ⟶ V') (W : ModuleCat.{u} k) :
    extend G ((const k A).map f) W = mapL G f W := by
  have e : ins V (1 : k) ≫ (ρ_ V).hom = 𝟙 V := by
    ext v
    exact one_smul k v
  rw [extend_eq G ⟨𝟙_ (ModuleCat.{u} k), 1⟩ (1 : k) ((ρ_ V).hom ≫ f) _ fun a => ?_, twist_one,
    Category.id_comp, ← mapL_comp]
  · rw [reassoc_of% e]
  · exact (congrArg (· ≫ f) e).symm.trans (Category.assoc _ _ _)

/-- The component in degree `a` of a morphism of constant families, recovered from its linear map. -/
theorem ins_unitVec_mate {V V' : ModuleCat.{u} k} (t : (const k A).obj V ⟶ (const k A).obj V')
    (a : Discrete A) : ins V (((regular k A).ρ a.as).hom unitVec) ≫ mate t = t.app a :=
  ins_mate t a

/-- The value at a composite of morphisms of constant families is the composite of the values. -/
@[reassoc]
theorem extend_comp {V V' V'' : ModuleCat.{u} k} (t : (const k A).obj V ⟶ (const k A).obj V')
    (t' : (const k A).obj V' ⟶ (const k A).obj V'') (W : ModuleCat.{u} k) :
    extend G (t ≫ t') W = extend G t W ≫ extend G t' W := by
  have ht (a : Discrete A) : (t ≫ t').app a =
      ins (M := (regular k A).V ⊗ (regular k A).V) V
        ((tensorAction (regular k A).ρ (regular k A).ρ a.as).hom (unitVec ⊗ₜ[k] unitVec)) ≫
      (α_ V (regular k A).V (regular k A).V).inv ≫ mate t ▷ (regular k A).V ≫ mate t' := by
    change _ = ins (M := (regular k A).V ⊗ (regular k A).V) V
      (((regular k A).ρ a.as).hom unitVec ⊗ₜ[k] ((regular k A).ρ a.as).hom unitVec) ≫ _
    rw [← ins_ins_assoc, Iso.hom_inv_id_assoc, ← ins_naturality_assoc, ins_unitVec_mate,
      ← Category.assoc, ins_unitVec_mate]
    rfl
  rw [extend_eq G ⟨(regular k A).V ⊗ (regular k A).V,
    tensorAction (regular k A).ρ (regular k A).ρ⟩ _ _ _ ht, ← ins_ins]
  have h := ins_ins_twist_tensor G (regular k A).ρ (regular k A).ρ V W unitVec unitVec
  rw [reassoc_of% h, ← mapL_comp, Iso.hom_inv_id_assoc, mapL_comp, ← twist_left_assoc,
    ← mapL_comp_assoc, ← ins_naturality, mapL_comp_assoc]
  simp only [extend, Category.assoc]

variable {G} in
/-- The value of a cocontinuous balanced functor at the action of the group on a representation is
the automorphism of the representation. -/
theorem extend_action (hG : PrTensor.IsCocontinuousBilinear k G.functor) (V : ModuleCat.{u} k)
    (M : Action (ModuleCat.{u} k) A) (t : (const k A).obj (V ⊗ M.V) ⟶ (const k A).obj (V ⊗ M.V))
    (ht : ∀ a : Discrete A, t.app a = V ◁ M.ρ a.as) (W : ModuleCat.{u} k) :
    extend G t W = (twist G M.ρ V W).hom := by
  obtain ⟨-, -, h⟩ := hG.2 W
  refine hom_ext_ins (G.functor.flip.obj W) V M.V fun m => ?_
  change mapL G (ins V m) W ≫ _ = mapL G (ins V m) W ≫ _
  rw [← extend_map, ← extend_comp, extend_eq G M m (𝟙 _) _ fun a => ?_, extend_map, mapL_id,
    Category.comp_id]
  rw [Category.comp_id, ← ins_whiskerLeft, ← ht]
  rfl

end

end ComplementaryLemmas.GradedCoinvariants
