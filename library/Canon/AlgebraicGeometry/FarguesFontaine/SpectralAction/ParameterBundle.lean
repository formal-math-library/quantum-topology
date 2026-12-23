import Canon.AlgebraicGeometry.FarguesFontaine.SpectralAction.WeilTensorFunctor
import Canon.Lemmas.ComplementaryLemmas.LParameter.TensorHom

/-!
# Vector bundles on the stack of L-parameters

Let `Ĝ` be a group functor over a commutative ring `Λ`, and `^LG = Ĝ ⋊ Q` for a quotient `Q` of a
group `W`.  An L-parameter with values in a `Λ`-algebra `A` is a homomorphism `W → ^LG(A)` over `Q`.
These are the points of the space `Z¹(W, Ĝ)`, on which `Ĝ` acts by conjugation.  A representation
`V` of `Ĝ` gives the vector bundle `O ⊗ V` on the stack `[Z¹(W, Ĝ)/Ĝ]`.  These bundles, with all
morphisms between them, form a monoidal category.  By a theorem of Fargues and Scholze they generate
the perfect complexes on the stack, for many groups.

On the bundle of a representation `V` of `(^LG)^I` the group `W^I` acts: at an L-parameter `φ`, a
family `γ` acts on the fibre `A ⊗ V` as the family of the points `φ(γ_i)` of `^LG`.

## Main definitions

* `ComplementaryLemmas.LParameter.ParameterPoint`: the L-parameters with values in the algebras.
* `ComplementaryLemmas.LParameter.ParameterBundle`: the monoidal category of the bundles `O ⊗ V`.
* `ComplementaryLemmas.LParameter.ParameterBundle.universal`: the functor `V ↦ O ⊗ V` with the actions of
  `W^I`.
* `ComplementaryLemmas.LParameter.ParameterBundle.toLevel`: the restriction to the parameters of a level.
-/

universe u

open CategoryTheory MonoidalCategory Published2.GroupFunctor TensorProduct

noncomputable section

namespace ComplementaryLemmas.LParameter

variable {Λ : Type u} [CommRing Λ] {Ĝ LG : CommAlgCat.{u} Λ ⥤ GrpCat.{u}} {Q : Type u} [Group Q]
  {W : Type*} [Group W] {κ : Type*}

/-- A point of the space `Z¹(W, Ĝ)` of **L-parameters**: a homomorphism `φ` from `W` to the points
of `^LG` in a `Λ`-algebra `A`, over `Q`, which is trivial on one of the given subgroups `P i` of `W`
(the open subgroups of the wild inertia group, for the Weil group). -/
structure ParameterPoint (q : LG ⟶ (Functor.const _).obj (GrpCat.of Q)) (π : W →* Q)
    (P : κ → Subgroup W) where
  /-- The algebra of the values. -/
  A : CommAlgCat.{u} Λ
  /-- The L-parameter. -/
  φ : W →* LG.obj A
  over (w : W) : (q.app A).hom (φ w) = π w
  level : ∃ i, ∀ w ∈ P i, φ w = 1

/-- The **vector bundle `O ⊗ V` on the stack of L-parameters** `[Z¹(W, Ĝ)/Ĝ]` of a representation
`V` of `Ĝ`: its fibre at an L-parameter with values in `A` is the module `A ⊗ V`, on which `Ĝ(A)`
acts through `V`. -/
structure ParameterBundle (ι : Ĝ ⟶ LG) (q : LG ⟶ (Functor.const _).obj (GrpCat.of Q)) (π : W →* Q)
    (P : κ → Subgroup W) where
  /-- The representation `V`. -/
  rep : FinRep Ĝ

namespace ParameterBundle

variable {ι : Ĝ ⟶ LG} {q : LG ⟶ (Functor.const _).obj (GrpCat.of Q)} {π : W →* Q}
  {P : κ → Subgroup W}

/-- The families of linear maps between the fibres of two bundles at all L-parameters. -/
def Family (E F : ParameterBundle ι q π P) : Type _ :=
  ∀ x : ParameterPoint q π P, x.A ⊗[Λ] E.rep.obj →ₗ[x.A] x.A ⊗[Λ] F.rep.obj

instance instAddCommGroupFamily (E F : ParameterBundle ι q π P) : AddCommGroup (Family E F) :=
  inferInstanceAs (AddCommGroup (∀ x : ParameterPoint q π P,
    x.A ⊗[Λ] E.rep.obj →ₗ[x.A] x.A ⊗[Λ] F.rep.obj))

instance instModuleFamily (E F : ParameterBundle ι q π P) : Module Λ (Family E F) :=
  inferInstanceAs (Module Λ (∀ x : ParameterPoint q π P,
    x.A ⊗[Λ] E.rep.obj →ₗ[x.A] x.A ⊗[Λ] F.rep.obj))

/-- The **morphisms of bundles**: the families of linear maps between the fibres that commute with
maps `h` of algebras followed by the action of points `g` of `Ĝ`, which take the L-parameter `φ` to
`g h(φ) g⁻¹`. -/
def homSubmodule (E F : ParameterBundle ι q π P) : Submodule Λ (Family E F) where
  carrier := {f | ∀ (x y : ParameterPoint q π P) (h : x.A ⟶ y.A) (g : Ĝ.obj y.A),
    (∀ w, y.φ w = (ι.app y.A).hom g * (LG.map h).hom (x.φ w) * ((ι.app y.A).hom g)⁻¹) →
    ∀ v, f y (E.rep.obj.act y.A g (h.hom.toLinearMap.rTensor E.rep.obj v)) =
      F.rep.obj.act y.A g (h.hom.toLinearMap.rTensor F.rep.obj (f x v))}
  add_mem' {f f'} hf hf' x y h g hy v := by
    refine (congrArg₂ (· + ·) (hf x y h g hy v) (hf' x y h g hy v)).trans ?_
    rw [← map_add, ← map_add]
    rfl
  zero_mem' x y h g hy v := by
    refine Eq.trans ?_ (congrArg (F.rep.obj.act y.A g) (map_zero _)).symm
    exact (map_zero _).symm
  smul_mem' c f hf x y h g hy v := by
    refine (congrArg (c • ·) (hf x y h g hy v)).trans ?_
    rw [← LinearMap.map_smul_of_tower, ← map_smul]
    rfl

instance instCategory : Category (ParameterBundle ι q π P) where
  Hom E F := homSubmodule E F
  id E := ⟨fun _ => LinearMap.id, fun _ _ _ _ _ _ => rfl⟩
  comp f g := ⟨fun x => g.1 x ∘ₗ f.1 x, fun x y h a hy v => by
    rw [LinearMap.comp_apply, f.2 x y h a hy, g.2 x y h a hy, LinearMap.comp_apply]⟩

/-- The map of the fibres at an L-parameter. -/
def Hom.app {E F : ParameterBundle ι q π P} (f : E ⟶ F) (x : ParameterPoint q π P) :
    x.A ⊗[Λ] E.rep.obj →ₗ[x.A] x.A ⊗[Λ] F.rep.obj :=
  f.1 x

theorem hom_ext {E F : ParameterBundle ι q π P} {f g : E ⟶ F} (h : ∀ x, Hom.app f x = Hom.app g x) :
    f = g :=
  Subtype.ext (funext h)

/-- Morphisms of bundles are added fibre by fibre. -/
instance instPreadditive : Preadditive (ParameterBundle ι q π P) where
  homGroup E F := inferInstanceAs (AddCommGroup (homSubmodule E F))
  add_comp _ _ _ _ _ _ := hom_ext fun _ => LinearMap.comp_add ..
  comp_add _ _ _ _ _ _ := hom_ext fun _ => LinearMap.add_comp ..

/-- Morphisms of bundles are multiplied by scalars fibre by fibre. -/
instance instLinear : Linear Λ (ParameterBundle ι q π P) where
  homModule E F := inferInstanceAs (Module Λ (homSubmodule E F))
  smul_comp _ _ _ _ _ _ := hom_ext fun _ => LinearMap.comp_smul ..
  comp_smul _ _ _ _ _ _ := hom_ext fun _ => LinearMap.smul_comp ..

/-- The morphism of bundles of a morphism of representations. -/
def ofHom {V V' : FinRep Ĝ} (f : V ⟶ V') : (⟨V⟩ : ParameterBundle ι q π P) ⟶ ⟨V'⟩ :=
  ⟨fun x => (Rep.Hom.toLinearMap f.hom).baseChange x.A, fun _ y h g _ v =>
    (LinearMap.congr_fun (f.hom.2 y.A g) (h.hom.toLinearMap.rTensor V.obj v)).symm.trans
      (congrArg (V'.obj.act y.A g) (baseChange_rTensor h.hom _ v))⟩

/-- The tensor product of morphisms of bundles. -/
def tensorHom {E E' F F' : ParameterBundle ι q π P} (f : E ⟶ E') (g : F ⟶ F') :
    (⟨E.rep ⊗ F.rep⟩ : ParameterBundle ι q π P) ⟶ ⟨E'.rep ⊗ F'.rep⟩ :=
  ⟨fun x => homMul (Hom.app f x) (Hom.app g x), fun x y h a hy =>
    homMul_natural h.hom (f.2 x y h a hy) (g.2 x y h a hy)⟩

variable (ι q π P) in
/-- The functor from the representations of `Ĝ` to the bundles that sends `V` to `O ⊗ V`. -/
def ofRep : FinRep Ĝ ⥤ ParameterBundle ι q π P where
  obj V := ⟨V⟩
  map := ofHom
  map_id _ := hom_ext fun _ => LinearMap.baseChange_id ..
  map_comp _ _ := hom_ext fun _ => LinearMap.baseChange_comp ..

instance instMonoidalCategoryStruct : MonoidalCategoryStruct (ParameterBundle ι q π P) where
  tensorObj E F := ⟨E.rep ⊗ F.rep⟩
  tensorUnit := ⟨𝟙_ (FinRep Ĝ)⟩
  tensorHom := tensorHom
  whiskerLeft E _ _ g := tensorHom (𝟙 E) g
  whiskerRight f F := tensorHom f (𝟙 F)
  associator E F G := (ofRep ι q π P).mapIso (α_ E.rep F.rep G.rep)
  leftUnitor E := (ofRep ι q π P).mapIso (λ_ E.rep)
  rightUnitor E := (ofRep ι q π P).mapIso (ρ_ E.rep)

/-- The functor `V ↦ O ⊗ V` takes tensor products of morphisms to tensor products. -/
theorem ofRep_tensor {V V' U U' : FinRep Ĝ} (f : V ⟶ V') (g : U ⟶ U') :
    tensorHom ((ofRep ι q π P).map f) ((ofRep ι q π P).map g) = (ofRep ι q π P).map (f ⊗ₘ g) :=
  hom_ext fun _ => homMul_baseChange _ _

instance instMonoidalCategory : MonoidalCategory (ParameterBundle ι q π P) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun _ _ => hom_ext fun _ => homMul_id)
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun _ _ _ _ => hom_ext fun _ => homMul_comp _ _ _ _)
    (associator_naturality := fun _ _ _ => hom_ext fun _ => homMul_assoc _ _ _)
    (leftUnitor_naturality := fun _ => hom_ext fun _ => homMul_lid _)
    (rightUnitor_naturality := fun _ => hom_ext fun _ => homMul_rid _)
    (pentagon := fun E F G H => by
      have h := congrArg (ofRep ι q π P).map (MonoidalCategory.pentagon E.rep F.rep G.rep H.rep)
      rw [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.id_tensorHom, Functor.map_comp,
        Functor.map_comp, Functor.map_comp, ← ofRep_tensor, ← ofRep_tensor,
        CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id] at h
      exact h)
    (triangle := fun E F => by
      have h := congrArg (ofRep ι q π P).map (MonoidalCategory.triangle E.rep F.rep)
      rw [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.id_tensorHom, Functor.map_comp,
        ← ofRep_tensor, ← ofRep_tensor, CategoryTheory.Functor.map_id,
        CategoryTheory.Functor.map_id] at h
      exact h)

theorem ofRep_whiskerRight {V V' : FinRep Ĝ} (f : V ⟶ V') (U : FinRep Ĝ) :
    (ofRep ι q π P).map f ▷ (ofRep ι q π P).obj U = (ofRep ι q π P).map (f ▷ U) := by
  rw [← MonoidalCategory.tensorHom_id f, ← ofRep_tensor, CategoryTheory.Functor.map_id]
  rfl

theorem ofRep_whiskerLeft (U : FinRep Ĝ) {V V' : FinRep Ĝ} (f : V ⟶ V') :
    (ofRep ι q π P).obj U ◁ (ofRep ι q π P).map f = (ofRep ι q π P).map (U ◁ f) := by
  rw [← MonoidalCategory.id_tensorHom U, ← ofRep_tensor, CategoryTheory.Functor.map_id]
  rfl

/-- The functor `V ↦ O ⊗ V` is monoidal. -/
instance monoidalOfRep : (ofRep ι q π P).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun f U => (Category.comp_id _).trans
        ((ofRep_whiskerRight f U).trans (Category.id_comp _).symm)
      μIso_hom_natural_right := fun U f => (Category.comp_id _).trans
        ((ofRep_whiskerLeft U f).trans (Category.id_comp _).symm)
      associativity := fun V V' V'' => by
        have h : ∀ X Y : ParameterBundle ι q π P, 𝟙 X ▷ Y = 𝟙 (X ⊗ Y) := id_whiskerRight
        have h' : ∀ X Y : ParameterBundle ι q π P, X ◁ 𝟙 Y = 𝟙 (X ⊗ Y) := whiskerLeft_id
        exact (congrArg (· ≫ _) (h _ _)).trans ((Category.id_comp _).trans
          ((Category.id_comp _).trans ((congrArg (_ ≫ ·) ((Category.comp_id _).trans
            (h' _ _))).trans (Category.comp_id _)).symm))
      left_unitality := fun V => ((congrArg (· ≫ 𝟙 _ ≫ (λ_ _).hom) (id_whiskerRight _ _)).trans
        ((Category.id_comp _).trans (Category.id_comp _))).symm
      right_unitality := fun V => ((congrArg (· ≫ 𝟙 _ ≫ (ρ_ _).hom) (whiskerLeft_id _ _)).trans
        ((Category.id_comp _).trans (Category.id_comp _))).symm }

theorem familyAct_rTensor {I : Type} (V : FinRep (power LG I)) {A B : CommAlgCat.{u} Λ} (h : A ⟶ B)
    (g : I → LG.obj A) (v : A ⊗[Λ] V.obj) :
    familyAct V B (fun i => (LG.map h).hom (g i)) (h.hom.toLinearMap.rTensor V.obj v) =
      h.hom.toLinearMap.rTensor V.obj (familyAct V A g v) := by
  induction v using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add v w hv hw => simp only [map_add, hv, hw]
  | tmul a v =>
    have e : a ⊗ₜ[Λ] v = a • (1 ⊗ₜ v) := by rw [smul_tmul', smul_eq_mul, mul_one]
    have e' : h.hom.toLinearMap.rTensor V.obj (1 ⊗ₜ v) = 1 ⊗ₜ v :=
      congrArg (· ⊗ₜ v) (map_one h.hom)
    rw [e, rTensor_smul, map_smul (familyAct V B _), map_smul (familyAct V A g), rTensor_smul, e']
    exact congrArg (h.hom a • ·) (Rep.act_map V.obj h g v)

theorem familyAct_tensor {I : Type} (V V' : FinRep (power LG I)) (A : CommAlgCat.{u} Λ)
    (g : I → LG.obj A) : familyAct (V ⊗ V') A g = homMul (familyAct V A g) (familyAct V' A g) :=
  hom_ext_baseMul fun v w => (Rep.tensorObj_act V.obj V'.obj A g v w).trans (homMul_baseMul ..).symm

/-- The action of a family `γ` in `W^I` on the bundle of a representation of `(^LG)^I`: at an
L-parameter `φ` the points `φ(γ_i)` of `^LG` act on the fibre. -/
def weilAct (I : Type) [Finite I] (V : FinRep (power LG I)) (γ : I → W) :
    (ofRep ι q π P).obj ((FinRep.restrict (diagonal ι I)).obj V) ⟶
      (ofRep ι q π P).obj ((FinRep.restrict (diagonal ι I)).obj V) :=
  ⟨fun x => familyAct V x.A fun i => x.φ (γ i), fun x y h g hy v => by
    have key (t : y.A ⊗[Λ] V.obj) : familyAct V y.A (fun i => y.φ (γ i))
        (familyAct V y.A (fun _ => (ι.app y.A).hom g) t) =
          familyAct V y.A (fun _ => (ι.app y.A).hom g)
            (familyAct V y.A (fun i => (LG.map h).hom (x.φ (γ i))) t) := by
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]
      refine congrArg (fun a => familyAct V y.A a t) (funext fun i => ?_)
      exact (congrArg (· * _) (hy (γ i))).trans (inv_mul_cancel_right _ _)
    exact (key _).trans (congrArg (familyAct V y.A fun _ => (ι.app y.A).hom g)
      (familyAct_rTensor V h _ v))⟩

/-- The isomorphism between the tensor product of the bundles of two representations and the bundle
of their tensor product, which is the identity of the fibres. -/
def muHom (I : Type) (V V' : FinRep (power LG I)) :
    (ofRep ι q π P).obj ((FinRep.restrict (diagonal ι I)).obj V) ⊗
        (ofRep ι q π P).obj ((FinRep.restrict (diagonal ι I)).obj V') ⟶
      (ofRep ι q π P).obj ((FinRep.restrict (diagonal ι I)).obj (V ⊗ V')) :=
  (ofRep ι q π P).map (Functor.LaxMonoidal.μ (FinRep.restrict (diagonal ι I)) V V')

theorem weilAct_tensor (I : Type) [Finite I] (V V' : FinRep (power LG I)) (γ : I → W) :
    muHom (ι := ι) (q := q) (π := π) (P := P) I V V' ≫ weilAct I (V ⊗ V') γ =
      tensorHom (weilAct I V γ) (weilAct I V' γ) ≫ muHom I V V' := by
  refine hom_ext fun x => ?_
  have h := comp_refl_baseChange (familyAct_tensor V V' x.A fun i => x.φ (γ i))
  exact h

variable (ι q π P) in
/-- The **universal tensor functor** `V ↦ O ⊗ V` to the bundles on the stack of L-parameters, with
the actions of `W^I` on the bundles of the representations of `(^LG)^I` through the universal
L-parameter (`weilAct`). -/
def universal : WeilTensorFunctor ι q π (ParameterBundle ι q π P) where
  functor := ofRep ι q π P
  act I _ :=
    { toFun γ :=
        { app V := weilAct I V γ
          naturality V V' f := hom_ext fun x => f.hom.2 x.A fun i => x.φ (γ i) }
      map_one' := NatTrans.ext (funext fun V => hom_ext fun x =>
        (congrArg (familyAct V x.A) (funext fun _ => map_one x.φ)).trans (map_one _))
      map_mul' γ γ' := NatTrans.ext (funext fun V => hom_ext fun x =>
        (congrArg (familyAct V x.A) (funext fun i => map_mul x.φ (γ i) (γ' i))).trans
          (map_mul _ _ _)) }
  act_isMonoidal I _ γ :=
    { unit := hom_ext fun x => by
        rfl
      tensor V V' :=
        have hμ : Functor.LaxMonoidal.μ (FinRep.restrict (diagonal ι I) ⋙ ofRep ι q π P) V V' =
          muHom I V V' := Category.id_comp _
        (congrArg (· ≫ weilAct I (V ⊗ V') γ) hμ).trans ((weilAct_tensor I V V' γ).trans
          (congrArg (tensorHom (weilAct I V γ) (weilAct I V' γ) ≫ ·) hμ).symm) }
  act_reindex f V γ := rfl
  act_quotient I _ V γ g hg := hom_ext fun x => hg x.A (fun i => x.φ (γ i)) fun i => x.over (γ i)

/-- The restriction of the bundles to the L-parameters that are trivial on `P i`. -/
def toLevel (i : κ) : ParameterBundle ι q π P ⥤ ParameterBundle ι q π fun _ : Unit => P i where
  obj E := ⟨E.rep⟩
  map f := ⟨fun x => Hom.app f ⟨x.A, x.φ, x.over, i, x.level.choose_spec⟩, fun x y =>
    f.2 ⟨x.A, x.φ, x.over, i, x.level.choose_spec⟩ ⟨y.A, y.φ, y.over, i, y.level.choose_spec⟩⟩

end ParameterBundle

end ComplementaryLemmas.LParameter
