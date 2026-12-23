/-
Vector spaces as a module category over the representations of a group, families of vector
spaces, and the balanced functor from pairs of vector spaces to constant families.
-/
import Canon.Lemmas.PrTensor.EilenbergWatts
import Canon.Lemmas.PrTensor.IdempotentRep
import Canon.Lemmas.PrTensor.TwistedRep
import Canon.PrTensor.RelativeProduct

/-!
# Constant families of vector spaces as a balanced functor

Let `A` be a group and `k` a field. The category `Action (ModuleCat k) A` of representations
of `A` acts on vector spaces from both sides: a representation acts by the tensor product with
its underlying space. The category `Discrete A ⥤ ModuleCat k` is that of families of vector
spaces indexed by `A`.

* `ComplementaryLemmas.GradedCoinvariants.pairing k A`: the functor `(V, W) ↦ V ⊗ W`, as a constant
  family, with the balancing `(V ⊗ M) ⊗ W ≅ V ⊗ (M ⊗ W)` that in degree `a` is the associator
  after the action of `a⁻¹` on the representation `M`.
* `ComplementaryLemmas.GradedCoinvariants.toConst`, `ComplementaryLemmas.GradedCoinvariants.ofConst`: every
  family is a direct summand of the constant family at its sum, in a natural way.
* `ComplementaryLemmas.GradedCoinvariants.regular`, `ComplementaryLemmas.GradedCoinvariants.mate`: a morphism
  between the constant families at `V` and `V'` is the same as a linear map from the tensor
  product of `V` with the regular representation to `V'`.
-/

universe u

namespace ComplementaryLemmas.GradedCoinvariants

open CategoryTheory Limits MonoidalCategory

noncomputable section

variable (k : Type u) [Field k] (A : Type)

/-- The functor that sends a vector space to the constant family at it. -/
abbrev const : ModuleCat.{u} k ⥤ Discrete A ⥤ ModuleCat.{u} k := Functor.const (Discrete A)

/-- The constant family is additive in the vector space. -/
instance const_additive : (const k A).Additive where

/-- The constant family is linear in the vector space. -/
instance const_linear : (const k A).Linear k where

/-- The functor of two variables that sends `V` and `W` to the constant family at `V ⊗ W`. -/
abbrev pairingFunctor : ModuleCat.{u} k ⥤ ModuleCat.{u} k ⥤ Discrete A ⥤ ModuleCat.{u} k :=
  curriedTensor (ModuleCat.{u} k) ⋙ (Functor.whiskeringRight _ _ _).obj (const k A)

/-- The tensor product of vector spaces is cocontinuous and linear in each variable. -/
theorem isCocontinuousBilinear_tensor :
    PrTensor.IsCocontinuousBilinear k (curriedTensor (ModuleCat.{u} k)) :=
  (PrTensor.isPrTensor_moduleCat k).isCocontinuousBilinear_curriedTensor

/-- The constant family at `V ⊗ W` is cocontinuous and linear in `V` and in `W`. -/
theorem isCocontinuousBilinear_pairingFunctor :
    PrTensor.IsCocontinuousBilinear k (pairingFunctor k A) := by
  have h := isCocontinuousBilinear_tensor k
  refine ⟨fun V => ?_, fun V => ?_⟩
  · obtain ⟨h₁, h₂, h₃⟩ := h.1 V
    exact ⟨(inferInstance : ((curriedTensor (ModuleCat.{u} k)).obj V ⋙ const k A).Additive),
      (inferInstance : ((curriedTensor (ModuleCat.{u} k)).obj V ⋙ const k A).Linear k),
      (inferInstance : PreservesColimitsOfSize.{u, u}
        ((curriedTensor (ModuleCat.{u} k)).obj V ⋙ const k A))⟩
  · obtain ⟨h₁, h₂, h₃⟩ := h.2 V
    exact ⟨(inferInstance : ((curriedTensor (ModuleCat.{u} k)).flip.obj V ⋙ const k A).Additive),
      (inferInstance : ((curriedTensor (ModuleCat.{u} k)).flip.obj V ⋙ const k A).Linear k),
      (inferInstance : PreservesColimitsOfSize.{u, u}
        ((curriedTensor (ModuleCat.{u} k)).flip.obj V ⋙ const k A))⟩

variable {k A}

/-! ### Vectors -/

/-- The linear map `v ↦ v ⊗ m`. -/
def ins (V : ModuleCat.{u} k) {M : ModuleCat.{u} k} (m : M) : V ⟶ V ⊗ M :=
  ModuleCat.ofHom ((TensorProduct.mk k V M).flip m)

/-- Inserting a vector and then applying a linear map to it is inserting its image. -/
@[reassoc]
theorem ins_whiskerLeft (V : ModuleCat.{u} k) {M N : ModuleCat.{u} k} (m : M) (f : M ⟶ N) :
    ins V m ≫ V ◁ f = ins V (f.hom m) := by
  ext v
  rfl

/-- Inserting a vector is natural in the other factor. -/
@[reassoc]
theorem ins_naturality {V W : ModuleCat.{u} k} (f : V ⟶ W) {M : ModuleCat.{u} k} (m : M) :
    f ≫ ins W m = ins V m ≫ f ▷ M := by
  ext v
  rfl

/-- Inserting two vectors in turn is inserting their tensor product. -/
@[reassoc]
theorem ins_ins (V : ModuleCat.{u} k) {M N : ModuleCat.{u} k} (m : M) (n : N) :
    ins V m ≫ ins (V ⊗ M) n ≫ (α_ V M N).hom = ins V (m ⊗ₜ[k] n : (M ⊗ N : ModuleCat.{u} k)) := by
  ext v
  rfl

/-- For a cocontinuous functor `H` on vector spaces, a morphism out of `H (V ⊗ M)` is determined by
its composites with the images of the maps `v ↦ v ⊗ m`, for the vectors `m` of `M`. -/
theorem hom_ext_ins {D : Type*} [Category* D] (H : ModuleCat.{u} k ⥤ D)
    [PreservesColimitsOfSize.{u, u} H] (V M : ModuleCat.{u} k) {X : D} {f g : H.obj (V ⊗ M) ⟶ X}
    (h : ∀ m : M, H.map (ins V m) ≫ f = H.map (ins V m) ≫ g) : f = g := by
  have : PreservesColimitsOfSize.{u, u} (tensorLeft V) :=
    PrTensor.preservesColimits_tensorLeft_moduleCat k V
  refine Cofan.IsColimit.hom_ext (PrTensorLemmas.mapBasisCofanIsColimit (tensorLeft V ⋙ H)
    (Module.Free.chooseBasis k M)) _ _ fun i => ?_
  have hi : V ◁ PrTensorLemmas.vec k M (Module.Free.chooseBasis k M i) =
      (ρ_ V).hom ≫ ins V (Module.Free.chooseBasis k M i) := by
    rw [← Iso.inv_comp_eq]
    ext v
    change v ⊗ₜ[k] ((1 : k) • Module.Free.chooseBasis k M i) = v ⊗ₜ[k] Module.Free.chooseBasis k M i
    rw [one_smul]
  change H.map (V ◁ PrTensorLemmas.vec k M (Module.Free.chooseBasis k M i)) ≫ f =
    H.map (V ◁ PrTensorLemmas.vec k M (Module.Free.chooseBasis k M i)) ≫ g
  rw [hi, H.map_comp, Category.assoc, Category.assoc, h]

/-! ### Every family is a direct summand of a constant one -/

open scoped Classical in
/-- The projection of the sum of a family to its member at `b`. -/
def sumProj (X : Discrete A ⥤ ModuleCat.{u} k) (b : Discrete A) : colimit X ⟶ X.obj b :=
  colimit.desc X
    { pt := X.obj b
      ι := Discrete.natTrans fun a => if h : a = b then X.map (eqToHom h) else 0 }

/-- The inclusion of a member followed by the projection to it is the identity. -/
@[reassoc]
theorem ι_sumProj (X : Discrete A ⥤ ModuleCat.{u} k) (b : Discrete A) :
    colimit.ι X b ≫ sumProj X b = 𝟙 _ := by
  simp [sumProj]

/-- The inclusion of a member followed by the projection to another one is zero. -/
@[reassoc]
theorem ι_sumProj_of_ne (X : Discrete A ⥤ ModuleCat.{u} k) {a b : Discrete A} (h : a ≠ b) :
    colimit.ι X a ≫ sumProj X b = 0 := by
  simp [sumProj, h]

/-- The projection of the sum to a member is natural in the family. -/
@[reassoc]
theorem sumProj_naturality {X Y : Discrete A ⥤ ModuleCat.{u} k} (f : X ⟶ Y) (b : Discrete A) :
    colimMap f ≫ sumProj Y b = sumProj X b ≫ f.app b := by
  refine colimit.hom_ext fun a => ?_
  rw [ι_colimMap_assoc]
  by_cases h : a = b
  · subst h
    rw [ι_sumProj, ι_sumProj_assoc, Category.comp_id]
  · rw [ι_sumProj_of_ne _ h, ι_sumProj_of_ne_assoc _ h, comp_zero, zero_comp]

/-- The inclusion of a family in the constant family at its sum. -/
def toConst (X : Discrete A ⥤ ModuleCat.{u} k) : X ⟶ (const k A).obj (colimit X) :=
  (colimit.cocone X).ι

/-- The projection of the constant family at the sum of a family to the family. -/
def ofConst (X : Discrete A ⥤ ModuleCat.{u} k) : (const k A).obj (colimit X) ⟶ X :=
  Discrete.natTrans fun b => sumProj X b

/-- A family is a direct summand of the constant family at its sum. -/
@[reassoc]
theorem toConst_ofConst (X : Discrete A ⥤ ModuleCat.{u} k) : toConst X ≫ ofConst X = 𝟙 X := by
  ext b : 2
  exact ι_sumProj X b

/-- The inclusion of a family in the constant family at its sum is natural. -/
@[reassoc]
theorem toConst_naturality {X Y : Discrete A ⥤ ModuleCat.{u} k} (f : X ⟶ Y) :
    f ≫ toConst Y = toConst X ≫ (const k A).map (colimMap f) := by
  ext b : 2
  exact (ι_colimMap f b).symm

/-- The projection of the constant family at the sum of a family to the family is natural. -/
@[reassoc]
theorem ofConst_naturality {X Y : Discrete A ⥤ ModuleCat.{u} k} (f : X ⟶ Y) :
    ofConst X ≫ f = (const k A).map (colimMap f) ≫ ofConst Y := by
  ext b : 2
  exact (sumProj_naturality f b).symm

/-! ### Vector spaces as a module category over representations -/

variable (k A) [Group A]

/-- Vector spaces as a right module category over representations: a representation acts by the
tensor product with its underlying space. -/
@[instance_reducible]
def rightAction :
    MonoidalRightAction (Action (ModuleCat.{u} k) A) (ModuleCat.{u} k) where
  actionObj V M := (V ⊗ M.V : ModuleCat.{u} k)
  actionHomLeft f M := (f ▷ M.V : (_ ⊗ M.V : ModuleCat.{u} k) ⟶ _ ⊗ M.V)
  actionHomRight V _ _ g := (V ◁ g.hom : (V ⊗ _ : ModuleCat.{u} k) ⟶ V ⊗ _)
  actionHom f g := (f ⊗ₘ g.hom : (_ ⊗ _ : ModuleCat.{u} k) ⟶ _ ⊗ _)
  actionHom_def f g := MonoidalCategory.tensorHom_def f g.hom
  actionAssocIso V M N := (α_ V M.V N.V).symm
  actionUnitIso V := ρ_ V
  actionHom_comp f₁ f₂ g₁ g₂ := (MonoidalCategory.tensorHom_comp_tensorHom f₁ g₁.hom f₂ g₂.hom).symm
  actionAssocIso_hom_naturality f g h := associator_inv_naturality f g.hom h.hom

/-- Vector spaces as a left module category over representations: a representation acts by the
tensor product with its underlying space. -/
@[instance_reducible]
def leftAction :
    MonoidalLeftAction (Action (ModuleCat.{u} k) A) (ModuleCat.{u} k) where
  actionObj M V := (M.V ⊗ V : ModuleCat.{u} k)
  actionHomLeft g V := (g.hom ▷ V : (_ ⊗ V : ModuleCat.{u} k) ⟶ _ ⊗ V)
  actionHomRight M _ _ f := (M.V ◁ f : (M.V ⊗ _ : ModuleCat.{u} k) ⟶ M.V ⊗ _)
  actionHom g f := (g.hom ⊗ₘ f : (_ ⊗ _ : ModuleCat.{u} k) ⟶ _ ⊗ _)
  actionHom_def g f := MonoidalCategory.tensorHom_def g.hom f
  actionAssocIso M N V := α_ M.V N.V V
  actionUnitIso V := λ_ V
  actionHom_comp f₁ f₂ g₁ g₂ := (MonoidalCategory.tensorHom_comp_tensorHom f₁.hom g₁ f₂.hom g₂).symm
  actionAssocIso_hom_naturality f g h := associator_naturality f.hom g.hom h

attribute [local instance] rightAction leftAction

variable {k A}

/-- The action of a group element on a representation, as an isomorphism of vector spaces. -/
def act (a : A) (M : Action (ModuleCat.{u} k) A) : M.V ≅ M.V where
  hom := M.ρ a
  inv := M.ρ a⁻¹
  hom_inv_id := by
    have := (map_mul M.ρ a⁻¹ a).symm
    simpa using this
  inv_hom_id := by
    have := (map_mul M.ρ a a⁻¹).symm
    simpa using this

/-- The action of the inverse of a group element commutes with morphisms of representations. -/
theorem act_naturality (a : A) {M N : Action (ModuleCat.{u} k) A} (g : M ⟶ N) :
    (act a M).inv ≫ g.hom = g.hom ≫ (act a N).inv :=
  g.comm a⁻¹

variable (k A)

variable {k A} in
/-- The associator after the action of `a⁻¹` on the representation in the middle. -/
def balancingAt (a : A) (V : ModuleCat.{u} k) (M : Action (ModuleCat.{u} k) A)
    (W : ModuleCat.{u} k) : (V ⊗ M.V) ⊗ W ≅ V ⊗ M.V ⊗ W :=
  whiskerRightIso (whiskerLeftIso V (act a M).symm) W ≪≫ α_ V M.V W

variable {k A} in
/-- The balancing isomorphism of constant families: in degree `a` it is the associator after the
action of `a⁻¹` on the representation in the middle. -/
def bal (V : ModuleCat.{u} k) (M : Action (ModuleCat.{u} k) A) (W : ModuleCat.{u} k) :
    (const k A).obj ((V ⊗ M.V) ⊗ W) ≅ (const k A).obj (V ⊗ M.V ⊗ W) :=
  Discrete.natIso fun a => balancingAt a.as V M W

/-- The constant family at `V ⊗ W`, as a balanced functor of `V` and `W` over the representations
of `A`. -/
def pairing : TensorCat.BalancedFunctor k (Action (ModuleCat.{u} k) A) (ModuleCat.{u} k)
    (ModuleCat.{u} k) (Discrete A ⥤ ModuleCat.{u} k) where
  functor := pairingFunctor k A
  isRightExactBilinear := (isCocontinuousBilinear_pairingFunctor k A).isRightExactBilinear
  balancing V M W := bal V M W
  balancing_naturality {V V' M M' W W'} f g h := by
    ext a : 2
    change (f ⊗ₘ g.hom) ▷ W ≫ (V' ⊗ M'.V) ◁ h ≫ (V' ◁ (act a.as M').inv) ▷ W' ≫
        (α_ V' M'.V W').hom =
      ((V ◁ (act a.as M).inv) ▷ W ≫ (α_ V M.V W).hom) ≫ f ▷ (M.V ⊗ W) ≫ V' ◁ (g.hom ⊗ₘ h)
    have e : (f ⊗ₘ g.hom) ≫ V' ◁ (act a.as M').inv = V ◁ (act a.as M).inv ≫ (f ⊗ₘ g.hom) := by
      rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
        act_naturality, Category.comp_id, Category.id_comp]
    rw [whisker_exchange_assoc, ← comp_whiskerRight_assoc, e, comp_whiskerRight_assoc,
      Category.assoc, ← MonoidalCategory.tensorHom_def, ← associator_naturality,
      MonoidalCategory.tensorHom_def _ h, Category.assoc]
  pentagon V M N W := by
    ext a : 2
    change (α_ V M.V N.V).inv ▷ W ≫ (((V ⊗ M.V) ◁ (act a.as N).inv) ▷ W ≫
        (α_ (V ⊗ M.V) N.V W).hom) ≫
        (V ◁ (act a.as M).inv) ▷ (N.V ⊗ W) ≫ (α_ V M.V (N.V ⊗ W)).hom =
      ((V ◁ ((act a.as M).inv ⊗ₘ (act a.as N).inv)) ▷ W ≫ (α_ V (M.V ⊗ N.V) W).hom) ≫
        V ◁ (α_ M.V N.V W).hom
    simp [MonoidalCategory.tensorHom_def']
  triangle V W := by
    ext a : 2
    change ((V ◁ 𝟙 _) ▷ W ≫ (α_ V (𝟙_ (ModuleCat.{u} k)) W).hom) ≫ V ◁ (λ_ W).hom = (ρ_ V).hom ▷ W
    simp

variable {k A}

/-! ### The regular representation -/

variable (k A) in
/-- The regular representation: the free vector space on the group, on which the group acts by
multiplication from the left. -/
def regular : Action (ModuleCat.{u} k) A where
  V := ModuleCat.of k (A →₀ k)
  ρ :=
    { toFun a := ModuleCat.ofHom (Finsupp.lmapDomain k k (a * ·))
      map_one' := ModuleCat.hom_ext (Finsupp.lhom_ext' fun b => LinearMap.ext_ring (by
        change Finsupp.lmapDomain k k (1 * ·) (Finsupp.single b (1 : k)) = Finsupp.single b 1
        simp))
      map_mul' a a' := ModuleCat.hom_ext (Finsupp.lhom_ext' fun b => LinearMap.ext_ring (by
        change Finsupp.lmapDomain k k (a * a' * ·) (Finsupp.single b (1 : k)) =
          Finsupp.lmapDomain k k (a * ·) (Finsupp.lmapDomain k k (a' * ·) (Finsupp.single b 1))
        simp [mul_assoc])) }

/-- A group element carries a basis vector of the regular representation to the one of the
product. -/
theorem regular_ρ_single (a b : A) :
    ((regular k A).ρ a).hom (Finsupp.single b (1 : k)) = Finsupp.single (a * b) (1 : k) := by
  change Finsupp.lmapDomain k k (a * ·) (Finsupp.single b (1 : k)) = _
  simp

/-- A product acts by the composite of the actions of its factors. -/
theorem ρ_mul_apply (M : Action (ModuleCat.{u} k) A) (a b : A) (m : M.V) :
    (M.ρ (a * b)).hom m = (M.ρ a).hom ((M.ρ b).hom m) := by
  rw [map_mul]
  rfl

/-- The morphism from the regular representation that sends each basis vector to the translate of a
given vector. -/
def orbit (M : Action (ModuleCat.{u} k) A) (m : M.V) : regular k A ⟶ M where
  hom := ModuleCat.ofHom (Finsupp.linearCombination k fun a => (M.ρ a).hom m)
  comm a := ModuleCat.hom_ext (Finsupp.lhom_ext' fun b => LinearMap.ext_ring (by
    change Finsupp.linearCombination k (fun a => (M.ρ a).hom m)
        (((regular k A).ρ a).hom (Finsupp.single b (1 : k))) =
      (M.ρ a).hom (Finsupp.linearCombination k (fun a => (M.ρ a).hom m) (Finsupp.single b (1 : k)))
    rw [regular_ρ_single, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
      one_smul, one_smul, ρ_mul_apply]))

/-- The value of the orbit map at a basis vector. -/
theorem orbit_single (M : Action (ModuleCat.{u} k) A) (m : M.V) (a : A) :
    (orbit M m).hom.hom (Finsupp.single a (1 : k)) = (M.ρ a).hom m := by
  change Finsupp.linearCombination k (fun a => (M.ρ a).hom m) (Finsupp.single a (1 : k)) = _
  rw [Finsupp.linearCombination_single, one_smul]

/-- The linear map in degree `a` of a morphism of constant families. -/
def atDegree {V V' : ModuleCat.{u} k} (t : (const k A).obj V ⟶ (const k A).obj V') (a : A) :
    V →ₗ[k] V' :=
  (t.app ⟨a⟩).hom

/-- The linear map `v ⊗ [a] ↦ t_a v` on the tensor product with the regular representation that
belongs to a morphism `t` between constant families. -/
def mate {V V' : ModuleCat.{u} k} (t : (const k A).obj V ⟶ (const k A).obj V') :
    V ⊗ (regular k A).V ⟶ V' :=
  ModuleCat.ofHom (TensorProduct.lift (Finsupp.linearCombination k (atDegree t)).flip)

/-- A morphism of constant families is recovered from its linear map by inserting the translates of
the basis vector at `1`. -/
theorem ins_mate {V V' : ModuleCat.{u} k} (t : (const k A).obj V ⟶ (const k A).obj V')
    (a : Discrete A) :
    ins V (((regular k A).ρ a.as).hom (Finsupp.single 1 (1 : k))) ≫ mate t = t.app a := by
  rw [regular_ρ_single, mul_one]
  ext v
  change (Finsupp.linearCombination k (atDegree t) (Finsupp.single a.as (1 : k))) v = _
  rw [Finsupp.linearCombination_single, one_smul]
  rfl

end

end ComplementaryLemmas.GradedCoinvariants
