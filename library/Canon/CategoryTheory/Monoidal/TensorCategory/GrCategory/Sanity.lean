import Canon.CategoryTheory.Monoidal.TensorCategory.GrCategory
import Canon.CategoryTheory.Monoidal.Fusion.Autoequivalence.Widening.CheckUnitIffEquivalence
import Canon.Lemmas.CategoryTheory.GradedVectFinite
import Canon.Lemmas.CategoryTheory.GradedVectSummand
import Canon.Lemmas.CategoryTheory.GradedVectUnit
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

namespace GrCategorySanity

open CategoryTheory MonoidalCategory groupCohomology

section Cocycle

variable {G M : Type} [Monoid G] [CommGroup M] [MulDistribMulAction G M]

/-- The constant function `1` is a 3-cocycle (the untwisted case).
Catalogue: qt-def-group-3-cocycle. -/
theorem isMulCocycle₃_one : IsMulActionCocycle₃ (fun _ : G × G × G => (1 : M)) :=
  ⟨fun _ _ _ _ => by simp⟩

/-- Every 3-coboundary `δφ` of a 2-cochain is a 3-cocycle (`δ² = 0`, with the `G`-action).
Catalogue: qt-def-group-3-cocycle. -/
theorem isMulCocycle₃_coboundary (φ : G × G → M) :
    IsMulActionCocycle₃ (fun x : G × G × G => x.1 • φ (x.2.1, x.2.2) * (φ (x.1 * x.2.1, x.2.2))⁻¹ *
      φ (x.1, x.2.1 * x.2.2) * (φ (x.1, x.2.1))⁻¹) := by
  refine ⟨fun g₁ g₂ g₃ g₄ => ?_⟩
  simp only [smul_mul', smul_inv', mul_smul, mul_assoc]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel

/-- A constant `c ≠ 1` is not a 3-cocycle.
Catalogue: qt-def-group-3-cocycle. -/
theorem not_isMulCocycle₃_const {c : M} (hc : c ≠ 1) :
    ¬ IsMulActionCocycle₃ (fun _ : G × G × G => c) := fun h =>
  hc (by simpa using (h.cocycle 1 1 1 1).symm)

omit [MulDistribMulAction G M] in
/-- The constant cochain `1` is normalized.
Catalogue: qt-def-normalized-group-cocycle. -/
theorem isNormalized₃_one : IsNormalized₃ (fun _ : G × G × G => (1 : M)) :=
  fun _ => ⟨rfl, rfl⟩

/-- A normalized 3-cocycle satisfies `ω(g, 1, h) = 1` (Exercise 2.3.9).
Catalogue: qt-def-normalized-group-cocycle. -/
theorem IsNormalized₃.apply_one_mid {ω : G × G × G → M} (hω : IsMulActionCocycle₃ ω)
    (hn : IsNormalized₃ ω) (g h : G) : ω (g, 1, h) = 1 := by
  have := hω.cocycle g 1 1 h
  simp only [mul_one, one_mul, (hn g).1, (hn h).2, smul_one] at this
  simpa using this

end Cocycle

section Gr

/-- The constant cochain `1` is a cocycle for any action through `ρ` (helper instance). -/
instance factOne {G A : Type} [Monoid G] [CommGroup A] (ρ : G →* MulAut A) :
    Fact (letI := MulAction.compHom A ρ; IsMulActionCocycle₃ (fun _ : G × G × G => (1 : A))) :=
  let _ : MulAction G A := MulAction.compHom A ρ
  ⟨⟨fun g _ _ _ => show (1 : A) * 1 = 1 * 1 * ρ g 1 by simp⟩⟩

/-- `ℤ/2`, written multiplicatively. -/
abbrev Z2 : Type := Multiplicative (ZMod 2)

/-- The sign 3-cocycle `ω(a, b, c) = (-1)^{abc}` of `ℤ/2` with values in `ℤˣ`. -/
def signCocycle : Z2 × Z2 × Z2 → ℤˣ := fun x =>
  if Multiplicative.toAdd x.1 * Multiplicative.toAdd x.2.1 * Multiplicative.toAdd x.2.2 = 1
  then -1 else 1

/-- The sign cochain is a 3-cocycle for the trivial action (helper instance). -/
instance factSign :
    Fact (letI := MulAction.compHom ℤˣ (1 : Z2 →* MulAut ℤˣ); IsMulActionCocycle₃ signCocycle) :=
  let _ : MulAction Z2 ℤˣ := MulAction.compHom ℤˣ (1 : Z2 →* MulAut ℤˣ)
  ⟨⟨by decide⟩⟩

/-- The sign cochain `ω(a, b, c) = (-1)^{abc}` of `ℤ/2` with values in `ℤˣ = {±1}` (trivial
action) is a 3-cocycle: the generator of `H³(ℤ/2, ℂˣ) ≅ ℤ/2`, the associator of the
nontrivially twisted `Vec_{ℤ/2}^ω` (EGNO, Example 2.3.8).
Catalogue: qt-def-group-3-cocycle. -/
theorem isMulCocycle₃_sign :
    @IsMulActionCocycle₃ Z2 ℤˣ _ _ (MulAction.compHom ℤˣ (1 : Z2 →* MulAut ℤˣ)).toSMul signCocycle :=
  factSign.out

/-- The generator `δ_a` of `Vec_{ℤ/2}^ω` for the sign cocycle. -/
def δa : GrCategory (1 : Z2 →* MulAut ℤˣ) signCocycle := TensorCat.DeltaCategory.of (.ofAdd 1)

/-- In `Vec_{ℤ/2}^ω` for the sign cocycle the associator of `δ_a, δ_a, δ_a` is `-1`.
Catalogue: qt-con-vec-g-g-graded-vector-spaces-with-associator-twisted-by-a-3. -/
theorem twisted_associator_sign :
    TensorCat.DeltaCategory.scalar (α_ δa δa δa).hom = -1 := by
  decide

/-- For `ω = 1` the associator of `C_G^ω(A)` is the identity, as in `C_G(A)`.
Catalogue: qt-con-vec-g-g-graded-vector-spaces-with-associator-twisted-by-a-3. -/
theorem twisted_one_associator {G A : Type} [Monoid G] [CommGroup A]
    (X Y Z : GrCategory (1 : G →* MulAut A) (fun _ : G × G × G => (1 : A))) :
    TensorCat.DeltaCategory.scalar (α_ X Y Z).hom = 1 := rfl

/-- For a normalized cocycle the left unitor of `C_G^ω(A)` is the identity (Exercise 2.3.9).
Catalogue: qt-con-the-gr-category-c-g-a-associated-to-a-group-3-cocycle. -/
theorem leftUnitor_scalar_of_normalized {G A : Type} [Monoid G] [CommGroup A]
    (ρ : G →* MulAut A) (ω : G × G × G → A)
    [Fact (letI := MulAction.compHom A ρ; IsMulActionCocycle₃ ω)] (hn : IsNormalized₃ ω)
    (X : GrCategory ρ ω) : TensorCat.DeltaCategory.scalar (λ_ X).hom = 1 := by
  change (ω (1, 1, X.as))⁻¹ = 1
  rw [(hn _).2, inv_one]

/-- In `C_G^ω(A)` the left whiskering `δ_g ◁ a` acts on `a ∈ End(δ_h)` through `ρ(g)`.
Catalogue: qt-con-the-gr-category-c-g-a-associated-to-a-group-3-cocycle. -/
theorem whiskerLeft_scalar {G A : Type} [Monoid G] [CommGroup A] (ρ : G →* MulAut A)
    (X Y : GrCategory ρ (fun _ => (1 : A))) (f : Y ⟶ Y) :
    TensorCat.DeltaCategory.scalar (X ◁ f) = ρ X.as (TensorCat.DeltaCategory.scalar f) := rfl

end Gr

section Bimod

variable (k : Type) [CommRing k] (A : Type) [Ring A] [Algebra k A]

/-- The unit object of `A-bimod` is `A` itself.
Catalogue: qt-con-a-bimod-is-monoidal-under-the-tensor-product-over-a. -/
theorem algebraBimod_unit_X : Bimod.X (𝟙_ (AlgebraBimod k A)) = ModuleCat.of k A := rfl

/-- The tensor product of `A-bimod` is Mathlib's relative tensor product `M ⊗_A N` (a
coequalizer of the two actions of `A` on `M ⊗ N`).
Catalogue: qt-con-a-bimod-is-monoidal-under-the-tensor-product-over-a. -/
theorem algebraBimod_tensor_X (M N : AlgebraBimod k A) :
    Bimod.X (M ⊗ N : AlgebraBimod k A) =
      Bimod.TensorBimod.X (M : Bimod (algebraMon k A) (algebraMon k A)) N := rfl

/-- `F(M)(N) = M ⊗_A N`.
Catalogue: qt-con-the-functor-from-bimodules-to-endofunctors-via-tensoring. -/
theorem tensorFunctor_obj_obj (M : AlgebraBimod k A) (N : AlgebraLeftMod k A) :
    (MonoidalOpposite.unmop ((AlgebraBimod.tensorFunctor k A).obj M)).obj N =
      Bimod.tensorBimod (M : Bimod (algebraMon k A) (algebraMon k A))
        (N : Bimod (algebraMon k A) (Mon.trivial (ModuleCat.{0} k))) := rfl

/-- `F(A) ≅ id`: tensoring with the regular bimodule is isomorphic to the identity.
Catalogue: qt-con-the-functor-from-bimodules-to-endofunctors-via-tensoring. -/
theorem tensorFunctor_unit (N : AlgebraLeftMod k A) :
    Nonempty ((MonoidalOpposite.unmop
      ((AlgebraBimod.tensorFunctor k A).obj (𝟙_ (AlgebraBimod k A)))).obj N ≅ N) :=
  ⟨Bimod.leftUnitorBimod (N : Bimod (algebraMon k A) (Mon.trivial (ModuleCat.{0} k)))⟩

end Bimod

section Aut

/-- A constant endofunctor of `Discrete Bool` is not an autoequivalence.
Catalogue: qt-def-category-of-autoequivalences. -/
theorem not_isEquivalence_const :
    ¬ EndofunctorCategory.isEquivalence (Discrete Bool)
      (MonoidalOpposite.mop ((Functor.const (Discrete Bool)).obj ⟨true⟩)) := by
  intro h
  have : ((Functor.const (Discrete Bool)).obj (⟨true⟩ : Discrete Bool)).IsEquivalence := h
  have e := ((Functor.const (Discrete Bool)).obj (⟨true⟩ : Discrete Bool)).objObjPreimageIso
    ⟨false⟩
  exact absurd (Discrete.eq_of_hom e.hom) (by simp)

/-- Every morphism of `Aut(C)` is an isomorphism.
Catalogue: qt-def-category-of-autoequivalences. -/
theorem autoequivalences_isIso {C : Type} [Category C] {F F' : Autoequivalences C}
    (f : F ⟶ F') : IsIso f := inferInstance

/-- In `Aut(C)`, `F ⊗ F' = F ∘ F'` (first `F'`, then `F`).
Catalogue: qt-def-category-of-autoequivalences. -/
theorem autoequivalences_tensor {C : Type} [Category C] (F F' : Autoequivalences C) :
    MonoidalOpposite.unmop (F ⊗ F').of.obj =
      MonoidalOpposite.unmop F'.of.obj ⋙ MonoidalOpposite.unmop F.of.obj := rfl

/-- The map on the points of `X` of an autoequivalence of the discrete category on `X`. -/
def objMap {X : Type} (F : Autoequivalences (Discrete X)) (x : X) : X :=
  ((MonoidalOpposite.unmop F.of.obj).obj ⟨x⟩).as

/-- An autoequivalence of the discrete category on `X` permutes the points of `X`: it is
faithful and full, hence injective on points, and essentially surjective, hence surjective. -/
theorem objMap_bijective {X : Type} (F : Autoequivalences (Discrete X)) :
    Function.Bijective (objMap F) := by
  have hF : (MonoidalOpposite.unmop F.of.obj).IsEquivalence := F.of.property
  constructor
  · intro x y h
    have e : (MonoidalOpposite.unmop F.of.obj).obj ⟨x⟩ =
        (MonoidalOpposite.unmop F.of.obj).obj ⟨y⟩ := Discrete.ext h
    exact Discrete.eq_of_hom ((MonoidalOpposite.unmop F.of.obj).preimage (eqToHom e))
  · intro y
    exact ⟨((MonoidalOpposite.unmop F.of.obj).objPreimage ⟨y⟩).as,
      Discrete.eq_of_hom ((MonoidalOpposite.unmop F.of.obj).objObjPreimageIso ⟨y⟩).hom⟩

/-- Two autoequivalences of the discrete category on `X` with the same map on points are the
same object of `Aut(C)`. -/
theorem ext_of_objMap {X : Type} {F F' : Autoequivalences (Discrete X)}
    (h : objMap F = objMap F') : F = F' := by
  obtain ⟨⟨F, hF⟩⟩ := F
  obtain ⟨⟨F', hF'⟩⟩ := F'
  have e : (MonoidalOpposite.unmop F : Discrete X ⥤ Discrete X) = MonoidalOpposite.unmop F' :=
    CategoryTheory.Functor.ext (fun x : Discrete X => Discrete.ext (congrFun h x.as))
      fun _ _ _ => Subsingleton.elim _ _
  obtain rfl : F = F' := MonoidalOpposite.unmop_injective e
  rfl

/-- The objects of `Aut(C)` for the discrete category on `X` are the permutations of `X`. -/
noncomputable def autoequivalencesDiscreteEquiv (X : Type) :
    Autoequivalences (Discrete X) ≃ Equiv.Perm X where
  toFun F := Equiv.ofBijective (objMap F) (objMap_bijective F)
  invFun σ := ⟨⟨MonoidalOpposite.mop (Discrete.equivalence σ).functor,
    inferInstanceAs (Discrete.equivalence σ).functor.IsEquivalence⟩⟩
  left_inv _ := ext_of_objMap (funext fun _ => rfl)
  right_inv _ := Equiv.ext fun _ => rfl

/-- `Aut(C)` of the discrete category on two points has exactly two objects, the identity and
the exchange of the two points; the two constant endofunctors are not among them.
Catalogue: qt-def-category-of-autoequivalences. -/
theorem card_autoequivalences_discrete_bool :
    Nat.card (Autoequivalences (Discrete Bool)) = 2 := by
  rw [Nat.card_congr (autoequivalencesDiscreteEquiv Bool), Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_bool]
  rfl

end Aut

section Action

variable {G : Type} [Group G] {C : Type} [Category C]

/-- An action has `T_1 ≅ 𝟭` in `Aut(C)`.
Catalogue: qt-def-group-action-on-a-category. -/
theorem CategoryAction.nonempty_one_iso (T : CategoryAction G C) :
    Nonempty (T.functor.obj ⟨1⟩ ≅ 𝟙_ (Autoequivalences C)) :=
  ⟨(Functor.Monoidal.εIso T.functor).symm⟩

/-- An action has `γ_{g,h} : T_g ∘ T_h ≅ T_{gh}`.
Catalogue: qt-def-group-action-on-a-category. -/
theorem CategoryAction.nonempty_mul_iso (T : CategoryAction G C) (g h : G) :
    Nonempty (T.functor.obj ⟨g⟩ ⊗ T.functor.obj ⟨h⟩ ≅ T.functor.obj ⟨g * h⟩) :=
  ⟨Functor.Monoidal.μIso T.functor ⟨g⟩ ⟨h⟩⟩

/-- An action on a monoidal category has `γ_{g,h} : T_g ∘ T_h ≅ T_{gh}` in `Aut⊗(C)`.
Catalogue: qt-def-group-action-on-a-category. -/
theorem MonoidalCategoryAction.nonempty_mul_iso [MonoidalCategory C]
    (T : MonoidalCategoryAction G C) (g h : G) :
    Nonempty (T.functor.obj ⟨g⟩ ⊗ T.functor.obj ⟨h⟩ ≅ T.functor.obj ⟨g * h⟩) :=
  ⟨Functor.Monoidal.μIso T.functor ⟨g⟩ ⟨h⟩⟩

end Action

section ModuleEnd

variable {C : Type} [Category C] [MonoidalCategory C]

/-- `L(X)` is `X ⊗ -`.
Catalogue: qt-con-category-of-c-module-endofunctors-and-the-left-multiplicatio. -/
theorem leftMul_obj_obj (X Y : C) :
    (MonoidalOpposite.unmop ((ModuleEndofunctorCategory.leftMul C).obj X)).toFunctor.obj Y =
      X ⊗ Y := rfl

/-- The module structure of `L(X)` is the associator `a_{X,Y,Z}`.
Catalogue: qt-con-category-of-c-module-endofunctors-and-the-left-multiplicatio. -/
theorem leftMul_μᵣ (X Y Z : C) :
    Functor.LaxRightLinear.μᵣ
      (MonoidalOpposite.unmop ((ModuleEndofunctorCategory.leftMul C).obj X)).toFunctor Y Z =
      (α_ X Y Z).hom := rfl

/-- In `C′`, `(F¹, c¹) ⊗ (F², c²)` has underlying functor `F¹ ∘ F²`.
Catalogue: qt-con-category-of-c-module-endofunctors-and-the-left-multiplicatio. -/
theorem moduleEndofunctor_tensor (F F' : ModuleEndofunctorCategory C) :
    (MonoidalOpposite.unmop (F ⊗ F')).toFunctor =
      (MonoidalOpposite.unmop F').toFunctor ⋙ (MonoidalOpposite.unmop F).toFunctor := rfl

end ModuleEnd

section Discrete

variable (G : Type) [Group G] (X : Type) [MulAction G X]

/-- Morphisms of `Aut(Discrete X)` are unique. -/
instance subsingleton_hom (F F' : Autoequivalences (Discrete X)) : Subsingleton (F ⟶ F') :=
  ⟨fun _ _ => Core.hom_ext (ObjectProperty.hom_ext _
    (MonoidalOpposite.hom_ext (NatTrans.ext (funext fun _ => Subsingleton.elim _ _))))⟩

/-- The translation `T_g = g • -` as an autoequivalence of `Discrete X`. -/
def translate (g : G) : Autoequivalences (Discrete X) :=
  ⟨⟨MonoidalOpposite.mop (Discrete.equivalence (MulAction.toPerm g : X ≃ X)).functor,
    inferInstanceAs (Discrete.equivalence (MulAction.toPerm g : X ≃ X)).functor.IsEquivalence⟩⟩

/-- Two autoequivalences of `Discrete X` agreeing on objects are isomorphic. -/
def isoOfObj {F F' : Autoequivalences (Discrete X)}
    (h : ∀ x, (MonoidalOpposite.unmop F.of.obj).obj x = (MonoidalOpposite.unmop F'.of.obj).obj x) :
    F ≅ F' :=
  Core.isoMk (ObjectProperty.isoMk _ ((mopFunctor _).mapIso
    (NatIso.ofComponents (fun x => eqToIso (h x)) (fun _ => Subsingleton.elim _ _))))

/-- The monoidal structure of `g ↦ T_g`: `T_1 ≅ 𝟭` and `T_g ∘ T_h ≅ T_{gh}`. -/
def translateCoreMonoidal : (Discrete.functor (translate G X)).CoreMonoidal where
  εIso := isoOfObj X fun x => Discrete.ext (one_smul G x.as).symm
  μIso g h := isoOfObj X fun x => Discrete.ext (mul_smul g.as h.as x.as).symm
  μIso_hom_natural_left _ _ := Subsingleton.elim _ _
  μIso_hom_natural_right _ _ := Subsingleton.elim _ _
  associativity _ _ _ := Subsingleton.elim _ _
  left_unitality _ := Subsingleton.elim _ _
  right_unitality _ := Subsingleton.elim _ _

/-- The action of `G` on `Discrete X` by translation, `T_g(x) = g • x`. -/
def translationAction : CategoryAction G (Discrete X) where
  functor := Discrete.functor (translate G X)
  monoidal := (translateCoreMonoidal G X).toMonoidal

end Discrete

section DiscreteMonoidal

variable (G : Type) [Group G] (M : Type) [CommMonoid M] [MulDistribMulAction G M]

/-- The tensor functor `T_g = g • -` of the discrete monoidal category `Discrete M`. -/
def autFun (g : G) : LaxMonoidalFunctor (Discrete M) (Discrete M) :=
  LaxMonoidalFunctor.of (Discrete.monoidalFunctor (MulDistribMulAction.toMonoidHom M g))

/-- Two lax monoidal endofunctors of `Discrete M` agreeing on objects are isomorphic. -/
def lmIso {F F' : LaxMonoidalFunctor (Discrete M) (Discrete M)}
    (h : ∀ x, F.obj x = F'.obj x) : F ≅ F' :=
  LaxMonoidalFunctor.isoOfComponents (fun x => eqToIso (h x)) (fun _ => Subsingleton.elim _ _)
    (Subsingleton.elim _ _) (fun _ _ => Subsingleton.elim _ _)

/-- Each `T_g = g • -` is a strong monoidal functor (its `ε`, `μ` are isomorphisms). -/
theorem autFun_isStrong (g : G) : LaxMonoidalFunctor.isStrong (Discrete M) (autFun G M g) :=
  ⟨inferInstance, fun _ _ => inferInstance⟩

/-- `[T_g] [T_h] = 1` in the skeleton when `gh = 1`. -/
theorem autFun_skeleton_mul {g h : G} (hgh : g * h = 1) :
    toSkeleton (⟨autFun G M g, autFun_isStrong G M g⟩ :
      (LaxMonoidalFunctor.isStrong (Discrete M)).FullSubcategory) *
    toSkeleton ⟨autFun G M h, autFun_isStrong G M h⟩ = 1 := by
  rw [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq]
  exact congr_toSkeleton_of_iso (ObjectProperty.isoMk _
    (lmIso M fun x => Discrete.ext (by
      change g • h • x.as = x.as
      rw [← mul_smul, hgh, one_smul])))

/-- `T_g` is a tensor autoequivalence, with inverse `T_{g⁻¹}`. -/
theorem autFun_isTensorAutoequivalence (g : G) :
    LaxMonoidalFunctor.isTensorAutoequivalence (Discrete M) (autFun G M g) :=
  ⟨autFun_isStrong G M g, isUnit_iff_exists.2 ⟨_,
    autFun_skeleton_mul G M (mul_inv_cancel g), autFun_skeleton_mul G M (inv_mul_cancel g)⟩⟩

/-- Morphisms of `Aut⊗(Discrete M)` are unique. -/
instance subsingleton_tensorAut_hom (F F' : MonoidalAutGroupoid (Discrete M)) :
    Subsingleton (F ⟶ F') :=
  ⟨fun _ _ => Core.hom_ext (ObjectProperty.hom_ext _ (LaxMonoidalFunctor.hom_ext
    (NatTrans.ext (funext fun _ => Subsingleton.elim _ _))))⟩

/-- `T_g` as an object of `Aut⊗(Discrete M)`. -/
def tensorAut (g : G) : MonoidalAutGroupoid (Discrete M) :=
  ⟨⟨autFun G M g, autFun_isTensorAutoequivalence G M g⟩⟩

/-- The monoidal structure of `g ↦ T_g`: `T_1 ≅ 𝟭` and `T_g ∘ T_h ≅ T_{gh}`. -/
def tensorAutCoreMonoidal : (Discrete.functor (tensorAut G M)).CoreMonoidal where
  εIso := Core.isoMk (ObjectProperty.isoMk _
    (lmIso M fun x => Discrete.ext (one_smul G x.as).symm))
  μIso g h := Core.isoMk (ObjectProperty.isoMk _
    (lmIso M fun x => Discrete.ext (mul_smul g.as h.as x.as).symm))
  μIso_hom_natural_left _ _ := Subsingleton.elim _ _
  μIso_hom_natural_right _ _ := Subsingleton.elim _ _
  associativity _ _ _ := Subsingleton.elim _ _
  left_unitality _ := Subsingleton.elim _ _
  right_unitality _ := Subsingleton.elim _ _

/-- The action of `G` on the discrete monoidal category `Discrete M` by the tensor
autoequivalences `T_g(m) = g • m`. -/
def autAction : MonoidalCategoryAction G (Discrete M) where
  functor := Discrete.functor (tensorAut G M)
  monoidal := (tensorAutCoreMonoidal G M).toMonoidal

end DiscreteMonoidal

section Models

/-- The symmetric group `S₃` acting on the discrete category `Discrete (Fin 3)` by permuting
its objects (the action of a group on a set, viewed as an action on a category). -/
def permAction : CategoryAction (Equiv.Perm (Fin 3)) (Discrete (Fin 3)) :=
  translationAction _ _

/-- The action is not trivial: the transposition `(0 1)` sends the object `0` to `1`. -/
theorem permAction_swap :
    (MonoidalOpposite.unmop (permAction.functor.obj ⟨Equiv.swap 0 1⟩).of.obj).obj ⟨0⟩ = ⟨1⟩ :=
  rfl

/-- `ℤ/3`, written multiplicatively. -/
abbrev Z3 : Type := Multiplicative (ZMod 3)

/-- `Aut(ℤ/3) ≅ ℤ/2` acting on the discrete monoidal category `Discrete (ℤ/3)` (the categorical
group of `ℤ/3`) by its tensor autoequivalences `m ↦ φ(m)`. -/
def mulAutAction : MonoidalCategoryAction (MulAut Z3) (Discrete Z3) :=
  autAction _ _

/-- The action is not trivial: inversion sends the object `a` to `a⁻¹ ≠ a`. -/
theorem mulAutAction_inv :
    ((mulAutAction.functor.obj ⟨MulEquiv.inv _⟩).of.obj.obj ⟨.ofAdd 1⟩).as = .ofAdd 2 :=
  rfl

end Models

section OneTest

variable (G A : Type) [Monoid G] [CommGroup A]

/-- The identity on objects `C_G^1(A) ⥤ C_G(A)` for `ρ = 1`, `ω = 1`. -/
def grOneFunctor :
    GrCategory (1 : G →* MulAut A) (fun _ => (1 : A)) ⥤ TensorCat.DeltaCategory G A :=
  𝟭 (TensorCat.DeltaCategory G A)

/-- The monoidal structure of `grOneFunctor`: `μ` and `ε` are identities. -/
def grOneCoreMonoidal : (grOneFunctor G A).CoreMonoidal where
  εIso := Iso.refl _
  μIso _ _ := Iso.refl _
  μIso_hom_natural_left _ _ := TensorCat.DeltaCategory.hom_ext ((mul_one _).trans (one_mul _).symm)
  μIso_hom_natural_right _ _ := TensorCat.DeltaCategory.hom_ext ((mul_one _).trans (one_mul _).symm)
  associativity _ _ _ := TensorCat.DeltaCategory.hom_ext rfl
  left_unitality _ := TensorCat.DeltaCategory.hom_ext (by simp : (1 : A) = 1 * (1 * (1 : A)⁻¹))
  right_unitality _ := TensorCat.DeltaCategory.hom_ext (by simp : (1 : A) = 1 * (1 * 1))

/-- For `ρ = 1` and `ω = 1`, the identity on objects `C_G^ω(A) ⥤ C_G(A)` is monoidal and an
isomorphism of categories (fully faithful, bijective on objects): the trivial coboundary case of
`C_G^ω(A) ≃ C_G(A)`.
Catalogue: qt-con-the-gr-category-c-g-a-associated-to-a-group-3-cocycle.
Catalogue: qt-con-vec-g-g-graded-vector-spaces-with-associator-twisted-by-a-3. -/
theorem grCategory_one_monoidal_iso :
    Nonempty (grOneFunctor G A).Monoidal ∧ (grOneFunctor G A).IsEquivalence ∧
      Function.Bijective (grOneFunctor G A).obj :=
  ⟨⟨(grOneCoreMonoidal G A).toMonoidal⟩,
    inferInstanceAs (𝟭 (TensorCat.DeltaCategory G A)).IsEquivalence, Function.bijective_id⟩

end OneTest

section VectOneTest

variable (k G : Type) [Field k] [Monoid G] [DecidableEq G]

/-- The constant cochain `1` is normalized (helper instance). -/
instance factNormalizedOne : Fact (IsNormalized₃ (fun _ : G × G × G => (1 : kˣ))) :=
  ⟨isNormalized₃_one⟩

/-- The identity functor `k-Vec_G^1 ⥤ k-Vec_G`. -/
def vectOneFunctor :
    TwistedGradedObject k (fun _ : G × G × G => (1 : kˣ)) ⥤ MonoidGradedVect k G :=
  𝟭 (MonoidGradedVect k G)

/-- The monoidal structure of `vectOneFunctor`: `μ` and `ε` are identities. -/
noncomputable def vectOneCoreMonoidal : (vectOneFunctor k G).CoreMonoidal where
  εIso := Iso.refl _
  μIso _ _ := Iso.refl _
  μIso_hom_natural_left _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  μIso_hom_natural_right _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  associativity X Y Z := by
    have key (X Y Z : MonoidGradedVect k G) :
        𝟙 (X ⊗ Y) ▷ Z ≫ 𝟙 _ ≫ (MonoidGradedVect.twist (fun _ => 1) X Y Z ≫ (α_ X Y Z).hom) =
          (α_ X Y Z).hom ≫ X ◁ 𝟙 (Y ⊗ Z) ≫ 𝟙 _ := by
      have h1 : MonoidGradedVect.twist (fun _ : G × G × G => (1 : kˣ)) X Y Z = 𝟙 _ := by
        funext j
        refine GradedObject.Monoidal.tensorObj₃'_ext _ _ fun a b c h => ?_
        have e : GradedObject.Monoidal.ιTensorObj₃' X Y Z a b c j h ≫
            MonoidGradedVect.twist (fun _ : G × G × G => (1 : kˣ)) X Y Z j =
              ((1 : kˣ) : k) • GradedObject.Monoidal.ιTensorObj₃' X Y Z a b c j h :=
          GradedObject.ι_mapBifunctor₁₂BifunctorDesc
            (ρ₁₂ := GradedObject.Monoidal.ρ₁₂ (I := Additive G)) _ _ _ _ h
        rw [e, Units.val_one, one_smul]
        exact (Category.comp_id _).symm
      rw [h1]
      simp only [MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id,
        Category.id_comp, Category.comp_id]
      exact Category.id_comp _
    exact key X Y Z
  left_unitality X := by
    have key (X : MonoidGradedVect k G) : (λ_ X).hom = 𝟙 (𝟙_ _) ▷ X ≫ 𝟙 _ ≫
        ((λ_ X).hom ≫ (MonoidGradedVect.scaleIso (fun _ => (1 : kˣ)⁻¹) X).hom) := by
      have h1 : (MonoidGradedVect.scaleIso (fun _ : G => (1 : kˣ)⁻¹) X).hom = 𝟙 X :=
        funext fun j => by
          change ((↑(1⁻¹ : kˣ) : k) • 𝟙 (X j)) = 𝟙 (X j)
          rw [inv_one, Units.val_one, one_smul]
      rw [h1]
      simp
    exact key X
  right_unitality X := by
    have key (X : MonoidGradedVect k G) : (ρ_ X).hom = X ◁ 𝟙 (𝟙_ _) ≫ 𝟙 _ ≫
        ((ρ_ X).hom ≫ (MonoidGradedVect.scaleIso (fun _ => (1 : kˣ)) X).hom) := by
      have h1 : (MonoidGradedVect.scaleIso (fun _ : G => (1 : kˣ)) X).hom = 𝟙 X :=
        funext fun j => by
          change (((1 : kˣ) : k) • 𝟙 (X j)) = 𝟙 (X j)
          rw [Units.val_one, one_smul]
      rw [h1]
      simp
    exact key X

/-- For `ω = 1`, `k-Vec_G^ω` is monoidally isomorphic to `k-Vec_G` via the identity functor
(monoidal, an equivalence, bijective on objects).
Catalogue: qt-con-vec-g-g-graded-vector-spaces-with-associator-twisted-by-a-3. -/
theorem twistedVect_one_monoidal_iso :
    Nonempty (vectOneFunctor k G).Monoidal ∧ (vectOneFunctor k G).IsEquivalence ∧
      Function.Bijective (vectOneFunctor k G).obj :=
  ⟨⟨(vectOneCoreMonoidal k G).toMonoidal⟩,
    inferInstanceAs (𝟭 (MonoidGradedVect k G)).IsEquivalence, Function.bijective_id⟩

end VectOneTest

section Omega3

/-- `ζ = 2 ∈ (ZMod 7)ˣ`, of order 3. -/
def ζ7 : (ZMod 7)ˣ := ⟨2, 4, by decide, by decide⟩

/-- The order-3 cocycle `ω(a, b, c) = ζ^{a ⌊(b + c)/3⌋}` of `ℤ/3` with values in `(ZMod 7)ˣ`
(trivial action), a generator of `H³(ℤ/3, μ₃)`; unlike the sign cocycle it is not its own
inverse. -/
def omega3 : Z3 × Z3 × Z3 → (ZMod 7)ˣ := fun x =>
  ζ7 ^ ((Multiplicative.toAdd x.1).val *
    (((Multiplicative.toAdd x.2.1).val + (Multiplicative.toAdd x.2.2).val) / 3))

/-- `omega3` is a 3-cocycle for the trivial action (helper instance). -/
instance factOmega3 :
    Fact (letI := MulAction.compHom (ZMod 7)ˣ (1 : Z3 →* MulAut (ZMod 7)ˣ)
      IsMulActionCocycle₃ omega3) :=
  let _ : MulAction Z3 (ZMod 7)ˣ := MulAction.compHom (ZMod 7)ˣ (1 : Z3 →* MulAut (ZMod 7)ˣ)
  ⟨⟨by decide⟩⟩

/-- `7` is prime, so `ZMod 7` is a field (helper instance). -/
instance fact_prime_seven : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

/-- `δ_1` in `C_{ℤ/3}^ω((ZMod 7)ˣ)` for `ω = omega3`. -/
def δ₁ : GrCategory (1 : Z3 →* MulAut (ZMod 7)ˣ) omega3 := TensorCat.DeltaCategory.of (.ofAdd 1)

/-- `δ_2` in `C_{ℤ/3}^ω((ZMod 7)ˣ)` for `ω = omega3`. -/
def δ₂ : GrCategory (1 : Z3 →* MulAut (ZMod 7)ˣ) omega3 := TensorCat.DeltaCategory.of (.ofAdd 2)

/-- In `C_{ℤ/3}^ω((ZMod 7)ˣ)` for the order-3 cocycle `omega3`, the associator of `δ_1, δ_1, δ_2`
is `ζ = omega3(1, 1, 2)`, and not `ζ⁻¹ = ζ²`: the associator is `ω(g, h, m)`, not its inverse.
Catalogue: qt-con-vec-g-g-graded-vector-spaces-with-associator-twisted-by-a-3. -/
theorem twisted_associator_omega3 :
    TensorCat.DeltaCategory.scalar (α_ δ₁ δ₁ δ₂).hom = ζ7 := by
  decide

/-- In `k-Vec_{ℤ/3}^ω` over `k = ZMod 7` for the order-3 cocycle `omega3`, the associator
restricted to the summand `(X_a ⊗ Y_b) ⊗ Z_c` is `omega3(a, b, c)` times the associator of
`k-Vec_G`.
Catalogue: qt-con-vec-g-g-graded-vector-spaces-with-associator-twisted-by-a-3. -/
theorem twistedVect_associator_omega3 (X Y Z : TwistedGradedObject (ZMod 7) omega3)
    (a b c j : Additive Z3) (h : a + b + c = j) :
    GradedObject.Monoidal.ιTensorObj₃' X Y Z a b c j h ≫ (α_ X Y Z).hom j =
      (omega3 (a.toMul, b.toMul, c.toMul) : ZMod 7) •
        (GradedObject.Monoidal.ιTensorObj₃' X Y Z a b c j h ≫
          (@MonoidalCategoryStruct.associator (MonoidGradedVect (ZMod 7) Z3) _ _ X Y Z).hom j) := by
  have e (X Y Z : MonoidGradedVect (ZMod 7) Z3) :
      GradedObject.Monoidal.ιTensorObj₃' X Y Z a b c j h ≫ MonoidGradedVect.twist omega3 X Y Z j =
        (omega3 (a.toMul, b.toMul, c.toMul) : ZMod 7) •
          GradedObject.Monoidal.ιTensorObj₃' X Y Z a b c j h :=
    GradedObject.ι_mapBifunctor₁₂BifunctorDesc
      (ρ₁₂ := GradedObject.Monoidal.ρ₁₂ (I := Additive Z3)) _ _ _ _ h
  change GradedObject.Monoidal.ιTensorObj₃' X Y Z a b c j h ≫
      MonoidGradedVect.twist omega3 X Y Z j ≫
        (@MonoidalCategoryStruct.associator (MonoidGradedVect (ZMod 7) Z3) _ _ X Y Z).hom j = _
  rw [← Category.assoc, e X Y Z, Linear.smul_comp]

end Omega3

section ActionDerived

variable {G : Type} [Group G] {C : Type} [Category C]

/-- Each `T_g` is invertible in `Aut(C)`: `T_g ⊗ T_{g⁻¹} ≅ 𝟙` (from `γ_{g,g⁻¹}` and `T_1 ≅ 𝟭`).
Catalogue: qt-def-group-action-on-a-category. -/
theorem CategoryAction.nonempty_mul_inv_iso (T : CategoryAction G C) (g : G) :
    Nonempty (T.functor.obj ⟨g⟩ ⊗ T.functor.obj ⟨g⁻¹⟩ ≅ 𝟙_ (Autoequivalences C)) :=
  ⟨Functor.Monoidal.μIso T.functor ⟨g⟩ ⟨g⁻¹⟩ ≪≫
    T.functor.mapIso (eqToIso (Discrete.ext (mul_inv_cancel g))) ≪≫
    (Functor.Monoidal.εIso T.functor).symm⟩

/-- Each `T_g` is invertible in `Aut⊗(C)`: `T_g ⊗ T_{g⁻¹} ≅ 𝟙`.
Catalogue: qt-def-group-action-on-a-category. -/
theorem MonoidalCategoryAction.nonempty_mul_inv_iso [MonoidalCategory C]
    (T : MonoidalCategoryAction G C) (g : G) :
    Nonempty (T.functor.obj ⟨g⟩ ⊗ T.functor.obj ⟨g⁻¹⟩ ≅ 𝟙_ (MonoidalAutGroupoid C)) :=
  ⟨Functor.Monoidal.μIso T.functor ⟨g⟩ ⟨g⁻¹⟩ ≪≫
    T.functor.mapIso (eqToIso (Discrete.ext (mul_inv_cancel g))) ≪≫
    (Functor.Monoidal.εIso T.functor).symm⟩

/-- The constant functor at the unit of a monoidal category is monoidal. -/
def constUnitCoreMonoidal (D : Type*) [Category D] [MonoidalCategory D] :
    ((Functor.const (Discrete G)).obj (𝟙_ D)).CoreMonoidal where
  εIso := Iso.refl _
  μIso _ _ := λ_ (𝟙_ D)
  μIso_hom_natural_left _ _ := by simp
  μIso_hom_natural_right _ _ := by simp
  associativity _ _ _ := by simp [unitors_equal]
  left_unitality _ := by simp
  right_unitality _ := by simp [unitors_equal]

end ActionDerived

section ActionTrivial

/-- The trivial action exists for every group `G` and category `C`: `T_g = 𝟭` for all `g`.
Catalogue: qt-def-group-action-on-a-category. -/
theorem CategoryAction.exists_trivial (G C : Type) [Group G] [Category C] :
    ∃ T : CategoryAction G C, ∀ g : G, T.functor.obj ⟨g⟩ = 𝟙_ (Autoequivalences C) :=
  ⟨{ functor := (Functor.const (Discrete G)).obj (𝟙_ (Autoequivalences C))
     monoidal := (constUnitCoreMonoidal (G := G) (Autoequivalences C)).toMonoidal }, fun _ => rfl⟩

/-- The trivial action on a monoidal category exists for every `G` and `C`: `T_g = 𝟭`.
Catalogue: qt-def-group-action-on-a-category. -/
theorem MonoidalCategoryAction.exists_trivial (G C : Type) [Group G] [Category C]
    [MonoidalCategory C] :
    ∃ T : MonoidalCategoryAction G C, ∀ g : G, T.functor.obj ⟨g⟩ = 𝟙_ (MonoidalAutGroupoid C) :=
  ⟨{ functor := (Functor.const (Discrete G)).obj (𝟙_ (MonoidalAutGroupoid C))
     monoidal := (constUnitCoreMonoidal (G := G) (MonoidalAutGroupoid C)).toMonoidal }, fun _ => rfl⟩

end ActionTrivial

section BimodMu

attribute [local instance] Bimod.monBicategory

variable (k : Type) [CommRing k] (A : Type) [Ring A] [Algebra k A]

/-- The monoidal structure `μ_{M,N} : F(M) ∘ F(N) ⟶ F(M ⊗_A N)` of `F : A-bimod ⥤ End(A-mod)` at
`P` is the inverse bimodule associator `M ⊗_A (N ⊗_A P) ⟶ (M ⊗_A N) ⊗_A P`.
Catalogue: qt-con-the-functor-from-bimodules-to-endofunctors-via-tensoring. -/
theorem tensorFunctor_μ_app (M N : AlgebraBimod k A) (P : AlgebraLeftMod k A) :
    (MonoidalOpposite.unmop (Functor.LaxMonoidal.μ (AlgebraBimod.tensorFunctor k A) M N)).app P =
      (Bimod.associatorBimod (M : Bimod (algebraMon k A) (algebraMon k A))
        (N : Bimod (algebraMon k A) (algebraMon k A))
        (P : Bimod (algebraMon k A) (Mon.trivial (ModuleCat.{0} k)))).inv := rfl

end BimodMu

section CocycleTriv

/-- For an action fixing every element, the cocycle identity with an action is that of a 3-cocycle
of the group.
Catalogue: qt-def-group-3-cocycle. -/
theorem isMulActionCocycle₃_iff_isMulCocycle₃OnProd {G M : Type} [Group G] [CommGroup M]
    [SMul G M] (h : ∀ (g : G) (m : M), g • m = m) (f : G × G × G → M) :
    IsMulActionCocycle₃ f ↔ IsMulCocycle₃OnProd f :=
  ⟨fun hf => isMulCocycle₃OnProd_iff.mpr fun a b c d =>
      (hf.cocycle a b c d).trans (by rw [h]),
    fun hf => ⟨fun a b c d => (isMulCocycle₃OnProd_iff.mp hf a b c d).trans (by rw [h])⟩⟩

/-- On `G = M = ℤ/2` (written multiplicatively) the cube `ω(a, b, c) = abc` is a 3-cocycle of the
group: the trivial action is asked, whatever action of `G` on `M` instance search would find (here
left multiplication, under which the identity with an action fails at `g₁ = a`,
`g₂ = g₃ = g₄ = 1`).
Catalogue: qt-def-group-3-cocycle. -/
theorem isMulCocycle₃OnProd_cube :
    IsMulCocycle₃OnProd (fun x : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) ×
        Multiplicative (ZMod 2) => Multiplicative.ofAdd
      (Multiplicative.toAdd x.1 * Multiplicative.toAdd x.2.1 * Multiplicative.toAdd x.2.2)) :=
  isMulCocycle₃OnProd_iff.mpr (by decide)

end CocycleTriv

/-- On `ℤ/2` with values in `ℤˣ`, the cochain that is `-1` exactly when its middle argument is the
generator is normalized: a normalized cochain may have `ω(1, a, 1) = -1`.
Catalogue: qt-def-normalized-group-cocycle. -/
theorem isNormalized₃_middle_sign :
    IsNormalized₃ (fun x : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) ×
      Multiplicative (ZMod 2) => if x.2.1 = 1 then (1 : ℤˣ) else -1) := by
  unfold IsNormalized₃
  decide

/-- On `ℤ/2` with values in `ℤˣ`: the cochain that is `-1` exactly when its last argument is the
generator is not normalized, and neither is the cochain that is `-1` exactly when its first
argument is the generator.
Catalogue: qt-def-normalized-group-cocycle. -/
theorem not_isNormalized₃_last_first_sign :
    ¬ IsNormalized₃ (fun x : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) ×
        Multiplicative (ZMod 2) => if x.2.2 = 1 then (1 : ℤˣ) else -1) ∧
      ¬ IsNormalized₃ (fun x : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) ×
        Multiplicative (ZMod 2) => if x.1 = 1 then (1 : ℤˣ) else -1) := by
  unfold IsNormalized₃
  decide

/-- In `A-bimod` the left unitor `A ⊗_A M ⟶ M` is induced by the left action of `A` on `M`: its
composite with the quotient map `A ⊗ M ⟶ A ⊗_A M` is the action.
Catalogue: qt-con-a-bimod-is-monoidal-under-the-tensor-product-over-a. -/
theorem algebraBimod_leftUnitor_π (k : Type) [CommRing k] (A : Type) [Ring A] [Algebra k A]
    (M : AlgebraBimod k A) :
    Limits.coequalizer.π ((Bimod.regular (algebraMon k A)).actRight ▷ Bimod.X M)
        ((α_ _ _ _).hom ≫ (Bimod.regular (algebraMon k A)).X ◁ Bimod.actLeft M) ≫
      Bimod.Hom.hom (λ_ M).hom = Bimod.actLeft M :=
  Limits.coequalizer.π_desc _ _

/-- For `A = 𝔽₂ × 𝔽₂` over `k = 𝔽₂`, the unit object tensored with itself in `A-bimod` has
underlying module with `4` elements.
Catalogue: qt-con-a-bimod-is-monoidal-under-the-tensor-product-over-a. -/
theorem algebraBimod_card_unit_tensor_unit :
    Nat.card ((Bimod.X (𝟙_ (AlgebraBimod (ZMod 2) (ZMod 2 × ZMod 2)) ⊗
      𝟙_ (AlgebraBimod (ZMod 2) (ZMod 2 × ZMod 2)) : AlgebraBimod (ZMod 2) (ZMod 2 × ZMod 2)) :
        ModuleCat.{0} (ZMod 2))) = 4 := by
  let e : (Bimod.X (𝟙_ (AlgebraBimod (ZMod 2) (ZMod 2 × ZMod 2)) ⊗
      𝟙_ (AlgebraBimod (ZMod 2) (ZMod 2 × ZMod 2)) : AlgebraBimod (ZMod 2) (ZMod 2 × ZMod 2)) :
        ModuleCat.{0} (ZMod 2)) ≅ ModuleCat.of (ZMod 2) (ZMod 2 × ZMod 2) :=
    ⟨Bimod.LeftUnitorBimod.hom (Bimod.regular (algebraMon (ZMod 2) (ZMod 2 × ZMod 2))),
      Bimod.LeftUnitorBimod.inv (Bimod.regular (algebraMon (ZMod 2) (ZMod 2 × ZMod 2))),
      Bimod.LeftUnitorBimod.hom_inv_id _, Bimod.LeftUnitorBimod.inv_hom_id _⟩
  rw [Nat.card_congr e.toLinearEquiv.toEquiv, Nat.card_prod, Nat.card_zmod]

/-- For an action `T` of `G` on a discrete category `Discrete X`, `T_g (T_h x) = T_{gh} x` on
objects: through `γ_{g,h} : T_g ∘ T_h ≅ T_{gh}`, `g ↦ T_g` is a left action on the objects.
Catalogue: qt-def-group-action-on-a-category. -/
theorem CategoryAction.obj_obj_discrete {G X : Type} [Group G]
    (T : CategoryAction G (Discrete X)) (g h : G) (x : Discrete X) :
    (MonoidalOpposite.unmop (T.functor.obj ⟨g⟩).of.obj).obj
        ((MonoidalOpposite.unmop (T.functor.obj ⟨h⟩).of.obj).obj x) =
      (MonoidalOpposite.unmop (T.functor.obj ⟨g * h⟩).of.obj).obj x :=
  Discrete.ext (Discrete.eq_of_hom
    ((Functor.Monoidal.μIso T.functor ⟨g⟩ ⟨h⟩).hom.iso.hom.hom.unmop.app x))

section TwistedVect

variable (k G : Type) [Field k] [Monoid G] [DecidableEq G]

/-! ### The twisted associativity constraint of graded vector spaces -/

/-- On the summand `(X_a ⊗ Y_b) ⊗ Z_c` the twisted associativity constraint is `ω(a, b, c)` times
the associativity constraint of graded vector spaces. -/
theorem ι_twistedAssociator (ω : G × G × G → kˣ) (X Y Z : MonoidGradedVect k G)
    (a b c j : Additive G) (h : a + b + c = j) :
    GradedObject.Monoidal.ιTensorObj₃' X Y Z a b c j h ≫
        (MonoidGradedVect.twistedAssociator ω X Y Z).hom j =
      (ω (a.toMul, b.toMul, c.toMul) : k) •
        (GradedObject.Monoidal.ιTensorObj₃' X Y Z a b c j h ≫ (α_ X Y Z).hom j) := by
  have e : GradedObject.Monoidal.ιTensorObj₃' X Y Z a b c j h ≫
      MonoidGradedVect.twist ω X Y Z j =
        (ω (a.toMul, b.toMul, c.toMul) : k) • GradedObject.Monoidal.ιTensorObj₃' X Y Z a b c j h :=
    GradedObject.ι_mapBifunctor₁₂BifunctorDesc
      (ρ₁₂ := GradedObject.Monoidal.ρ₁₂ (I := Additive G)) _ _ _ _ h
  change GradedObject.Monoidal.ιTensorObj₃' X Y Z a b c j h ≫
      MonoidGradedVect.twist ω X Y Z j ≫ (α_ X Y Z).hom j = _
  rw [← Category.assoc, e, Linear.smul_comp]

/-- The twisted associativity constraint is the only isomorphism with the values of
`ι_twistedAssociator` on the summands. -/
theorem twistedAssociator_hom_ext (ω : G × G × G → kˣ) (X Y Z : MonoidGradedVect k G)
    (f : (X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z))
    (hf : ∀ (a b c j : Additive G) (h : a + b + c = j),
      GradedObject.Monoidal.ιTensorObj₃' X Y Z a b c j h ≫ f j =
        (ω (a.toMul, b.toMul, c.toMul) : k) •
          (GradedObject.Monoidal.ιTensorObj₃' X Y Z a b c j h ≫ (α_ X Y Z).hom j)) :
    f = (MonoidGradedVect.twistedAssociator ω X Y Z).hom := by
  funext j
  refine GradedObject.Monoidal.tensorObj₃'_ext _ _ fun a b c h => ?_
  rw [hf a b c j h, ι_twistedAssociator]

/-- For the constant function `1` the twisted associativity constraint is the associativity
constraint of graded vector spaces. -/
theorem twistedAssociator_one (X Y Z : MonoidGradedVect k G) :
    (MonoidGradedVect.twistedAssociator (fun _ : G × G × G => (1 : kˣ)) X Y Z).hom =
      (α_ X Y Z).hom :=
  (twistedAssociator_hom_ext k G _ X Y Z _ fun a b c j h => by
    rw [Units.val_one, one_smul]).symm

/-- On three copies of the unit graded vector space, which is `k` in the degree of the unit
element, the twisted associativity constraint is `ω(1, 1, 1)` times the associativity
constraint. -/
theorem twistedAssociator_tensorUnit (ω : G × G × G → kˣ) (j : Additive G) :
    (MonoidGradedVect.twistedAssociator ω (𝟙_ (MonoidGradedVect k G)) (𝟙_ _) (𝟙_ _)).hom j =
      (ω (1, 1, 1) : k) • (α_ (𝟙_ (MonoidGradedVect k G)) (𝟙_ _) (𝟙_ _)).hom j := by
  refine MonoidGradedVect.tensorUnit₃_hom_ext _ _ fun h0 => ?_
  rw [ι_twistedAssociator, Linear.comp_smul]
  rfl

/-- Over the rational numbers, for the constant function `2` on the group with two elements, the
twisted associativity constraint of three copies of the unit graded vector space is twice the
associativity constraint in degree `0`. -/
theorem twistedAssociator_two :
    (MonoidGradedVect.twistedAssociator
      (fun _ : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2) =>
        Units.mk0 (2 : ℚ) two_ne_zero)
      (𝟙_ (MonoidGradedVect ℚ (Multiplicative (ZMod 2)))) (𝟙_ _) (𝟙_ _)).hom 0 =
      (2 : ℚ) • (α_ (𝟙_ (MonoidGradedVect ℚ (Multiplicative (ZMod 2)))) (𝟙_ _) (𝟙_ _)).hom 0 :=
  twistedAssociator_tensorUnit ℚ (Multiplicative (ZMod 2)) _ 0

/-- It is not the associativity constraint of graded vector spaces. -/
theorem twistedAssociator_two_ne :
    (MonoidGradedVect.twistedAssociator
      (fun _ : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2) =>
        Units.mk0 (2 : ℚ) two_ne_zero)
      (𝟙_ (MonoidGradedVect ℚ (Multiplicative (ZMod 2)))) (𝟙_ _) (𝟙_ _)).hom 0 ≠
      (α_ (𝟙_ (MonoidGradedVect ℚ (Multiplicative (ZMod 2)))) (𝟙_ _) (𝟙_ _)).hom 0 := fun h => by
  rw [twistedAssociator_two] at h
  have h1 : (2 : ℚ) = 1 :=
    MonoidGradedVect.smul_associator_tensorUnit_injective (by rw [h, one_smul])
  norm_num at h1

variable {k G}

/-- The associativity constraint of the monoidal category of graded vector spaces twisted by a
3-cocycle `ω` is the twisted associativity constraint. -/
theorem associator_eq_twistedAssociator (ω : G × G × G → kˣ)
    [Fact (letI := MulAction.compHom kˣ (1 : G →* MulAut kˣ); IsMulActionCocycle₃ ω)]
    (X Y Z : TwistedGradedObject k ω) :
    α_ X Y Z = MonoidGradedVect.twistedAssociator ω X Y Z :=
  rfl

/-- For a 3-cocycle `ω` the twisted associativity constraint satisfies the pentagon identity. -/
theorem twistedAssociator_pentagon (ω : G × G × G → kˣ)
    [Fact (letI := MulAction.compHom kˣ (1 : G →* MulAut kˣ); IsMulActionCocycle₃ ω)]
    (X₁ X₂ X₃ X₄ : MonoidGradedVect k G) :
    (MonoidGradedVect.twistedAssociator ω X₁ X₂ X₃).hom ▷ X₄ ≫
        (MonoidGradedVect.twistedAssociator ω X₁ (X₂ ⊗ X₃) X₄).hom ≫
          X₁ ◁ (MonoidGradedVect.twistedAssociator ω X₂ X₃ X₄).hom =
      (MonoidGradedVect.twistedAssociator ω (X₁ ⊗ X₂) X₃ X₄).hom ≫
        (MonoidGradedVect.twistedAssociator ω X₁ X₂ (X₃ ⊗ X₄)).hom :=
  MonoidalCategory.pentagon (C := TwistedGradedObject k ω) X₁ X₂ X₃ X₄

/-! ### Rescaling a graded vector space degree by degree -/

omit [Monoid G] [DecidableEq G] in
/-- In degree `g` the rescaling by `c` multiplies by `c(g)`, and its inverse by `c(g)⁻¹`. -/
theorem scaleIso_apply (c : G → kˣ) (X : MonoidGradedVect k G) (j : Additive G) (x : X j) :
    ((MonoidGradedVect.scaleIso c X).hom j).hom x = (c j.toMul : k) • x ∧
      ((MonoidGradedVect.scaleIso c X).inv j).hom x = (↑(c j.toMul)⁻¹ : k) • x :=
  ⟨rfl, rfl⟩

omit [Monoid G] [DecidableEq G] in
/-- The rescaling by the constant function `1` is the identity. -/
theorem scaleIso_one (X : MonoidGradedVect k G) :
    MonoidGradedVect.scaleIso (fun _ : G => (1 : kˣ)) X = Iso.refl X :=
  Iso.ext <| funext fun j => by
    show ((1 : kˣ) : k) • 𝟙 (X j) = 𝟙 (X j)
    rw [Units.val_one, one_smul]

omit [Monoid G] [DecidableEq G] in
/-- The rescaling by a product of two functions is the composite of the two rescalings. -/
theorem scaleIso_mul (c d : G → kˣ) (X : MonoidGradedVect k G) :
    MonoidGradedVect.scaleIso (c * d) X =
      MonoidGradedVect.scaleIso c X ≪≫ MonoidGradedVect.scaleIso d X :=
  Iso.ext <| funext fun j => by
    show ((c j.toMul * d j.toMul : kˣ) : k) • 𝟙 (X j) =
      ((c j.toMul : k) • 𝟙 (X j)) ≫ ((d j.toMul : k) • 𝟙 (X j))
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, Units.val_mul, mul_comm]

omit [Monoid G] [DecidableEq G] in
/-- The rescaling commutes with every morphism of graded vector spaces. -/
theorem scaleIso_hom_naturality (c : G → kˣ) {X Y : MonoidGradedVect k G} (f : X ⟶ Y) :
    (MonoidGradedVect.scaleIso c X).hom ≫ f = f ≫ (MonoidGradedVect.scaleIso c Y).hom :=
  funext fun j => by
    show ((c j.toMul : k) • 𝟙 (X j)) ≫ f j = f j ≫ ((c j.toMul : k) • 𝟙 (Y j))
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]

/-- The unit constraints of the monoidal category of graded vector spaces twisted by a 3-cocycle
`ω` are those of graded vector spaces rescaled by `g ↦ ω(1, 1, g)⁻¹` on the left and by
`g ↦ ω(g, 1, 1)` on the right. -/
theorem unitor_eq_scaleIso (ω : G × G × G → kˣ)
    [Fact (letI := MulAction.compHom kˣ (1 : G →* MulAut kˣ); IsMulActionCocycle₃ ω)]
    (X : TwistedGradedObject k ω) :
    λ_ X = @MonoidalCategoryStruct.leftUnitor (MonoidGradedVect k G) _ _ X ≪≫
        MonoidGradedVect.scaleIso (fun g => (ω (1, 1, g))⁻¹) X ∧
      ρ_ X = @MonoidalCategoryStruct.rightUnitor (MonoidGradedVect k G) _ _ X ≪≫
        MonoidGradedVect.scaleIso (fun g => ω (g, 1, 1)) X :=
  ⟨rfl, rfl⟩

/-- Over the rational numbers, the rescaling by the constant function `2` of the graded vector
space that is `ℚ` in every degree sends `1` to `2` in degree `0`. -/
theorem scaleIso_two_apply :
    ((MonoidGradedVect.scaleIso (fun _ : Multiplicative (ZMod 2) => Units.mk0 (2 : ℚ) two_ne_zero)
      (fun _ => ModuleCat.of ℚ ℚ)).hom 0).hom (1 : ℚ) = 2 := by
  show (2 : ℚ) • (1 : ℚ) = 2
  norm_num

/-- Over the rational numbers, for the function on the group with two elements that is `1` at
the unit element and `2` at the other one, the rescaling of the graded vector space that is `ℚ`
in every degree fixes `1` in degree `0` and sends `1` to `2` in degree `1`: each degree is
rescaled by the value of the function at that degree. -/
theorem scaleIso_apply_nonconstant :
    ((MonoidGradedVect.scaleIso
        (fun g : Multiplicative (ZMod 2) => if g = 1 then (1 : ℚˣ) else Units.mk0 2 two_ne_zero)
        (fun _ => ModuleCat.of ℚ ℚ)).hom 0).hom (1 : ℚ) = 1 ∧
      ((MonoidGradedVect.scaleIso
        (fun g : Multiplicative (ZMod 2) => if g = 1 then (1 : ℚˣ) else Units.mk0 2 two_ne_zero)
        (fun _ => ModuleCat.of ℚ ℚ)).hom (Additive.ofMul (Multiplicative.ofAdd 1))).hom (1 : ℚ) =
          2 := by
  constructor
  · show (((if (1 : Multiplicative (ZMod 2)) = 1 then (1 : ℚˣ) else Units.mk0 2 two_ne_zero :
      ℚˣ) : ℚ)) • (1 : ℚ) = 1
    rw [if_pos rfl, Units.val_one, one_smul]
  · show (((if Multiplicative.ofAdd (1 : ZMod 2) = 1 then (1 : ℚˣ) else Units.mk0 2 two_ne_zero :
      ℚˣ) : ℚ)) • (1 : ℚ) = 2
    rw [if_neg (by decide), Units.val_mk0, smul_eq_mul, mul_one]

end TwistedVect

section FiniteDimensional

variable {k G : Type} [Field k] [Monoid G] [DecidableEq G] (ω : G × G × G → kˣ)

/-! ### Graded vector spaces of finite dimension -/

/-- The unit graded vector space is of finite dimension. -/
theorem finiteDimensional_tensorUnit
    [Fact (letI := MulAction.compHom kˣ (1 : G →* MulAut kˣ); IsMulActionCocycle₃ ω)] :
    TwistedMonoidGradedVect.finiteDimensional k ω (𝟙_ (TwistedGradedObject k ω)) :=
  (TwistedMonoidGradedVect.finiteDimensional k ω).prop_unit

/-- The tensor product of two graded vector spaces of finite dimension is of finite dimension. -/
theorem finiteDimensional_tensor
    [Fact (letI := MulAction.compHom kˣ (1 : G →* MulAut kˣ); IsMulActionCocycle₃ ω)]
    {X Y : TwistedGradedObject k ω} (hX : TwistedMonoidGradedVect.finiteDimensional k ω X)
    (hY : TwistedMonoidGradedVect.finiteDimensional k ω Y) :
    TwistedMonoidGradedVect.finiteDimensional k ω (X ⊗ Y) :=
  (TwistedMonoidGradedVect.finiteDimensional k ω).prop_tensor hX hY

omit [Monoid G] [DecidableEq G] in
/-- A graded vector space of finite dimension is of finite dimension in each degree, and it is
zero in all but finitely many degrees. -/
theorem finiteDimensional_apply {X : TwistedGradedObject k ω}
    (hX : TwistedMonoidGradedVect.finiteDimensional k ω X) :
    (∀ g : Additive G, FiniteDimensional k (X g)) ∧
      {g : Additive G | ¬ Limits.IsZero (X g)}.Finite :=
  ⟨hX.2, hX.1⟩

omit [Monoid G] in
/-- The graded vector space that is `V` in one degree and zero in the others is of finite
dimension exactly when `V` is. -/
theorem finiteDimensional_single_iff (g : Additive G) (V : ModuleCat.{0} k) :
    TwistedMonoidGradedVect.finiteDimensional k ω
        (fun j => if j = g then V else ModuleCat.of k PUnit) ↔ FiniteDimensional k V := by
  constructor
  · intro h
    have := h.2 g
    beta_reduce at this
    rwa [if_pos rfl] at this
  · intro h
    refine ⟨(Set.finite_singleton g).subset fun j hj => ?_, fun j => ?_⟩
    · by_contra hne
      refine hj ?_
      beta_reduce
      rw [if_neg (fun h' : j = g => hne (Set.mem_singleton_iff.mpr h'))]
      exact ModuleCat.isZero_of_subsingleton _
    · beta_reduce
      by_cases hj : j = g
      · rw [if_pos hj]; exact h
      · rw [if_neg hj]; infer_instance

omit [Monoid G] in
/-- A graded vector space is of finite dimension exactly when the direct sum of its components,
the underlying vector space, is of finite dimension. -/
theorem finiteDimensional_iff_finite_directSum (X : Additive G → ModuleCat.{0} k) :
    TwistedMonoidGradedVect.finiteDimensional k ω X ↔
      Module.Finite k (DirectSum (Additive G) fun g => X g) :=
  ModuleCat.finite_directSum_iff X

end FiniteDimensional

/-- The graded vector space over the one-element group that is the space of finitely supported
sequences of rational numbers is not of finite dimension. -/
theorem not_finiteDimensional_finsupp (ω : Unit × Unit × Unit → ℚˣ) :
    ¬ TwistedMonoidGradedVect.finiteDimensional ℚ ω (fun _ => ModuleCat.of ℚ (ℕ →₀ ℚ)) := by
  intro h
  have h1 : FiniteDimensional ℚ (ℕ →₀ ℚ) := h.2 0
  have h2 : Finite ℕ := (Finsupp.basisSingleOne (R := ℚ) (ι := ℕ)).linearIndependent.finite
  exact not_finite ℕ

/-- The graded vector space over the infinite cyclic group that is `ℚ` in every degree is not of
finite dimension. -/
theorem not_finiteDimensional_const
    (ω : Multiplicative ℤ × Multiplicative ℤ × Multiplicative ℤ → ℚˣ) :
    ¬ TwistedMonoidGradedVect.finiteDimensional ℚ ω (fun _ => ModuleCat.of ℚ ℚ) := fun h => by
  have h1 : {g : Additive (Multiplicative ℤ) | ¬ Limits.IsZero (ModuleCat.of ℚ ℚ)} = Set.univ :=
    Set.eq_univ_of_forall fun g hz => by
      have : Subsingleton ℚ := ModuleCat.isZero_iff_subsingleton.mp hz
      exact zero_ne_one (Subsingleton.elim (0 : ℚ) 1)
  have h2 : (Set.univ : Set (Additive (Multiplicative ℤ))).Finite := h1 ▸ h.1
  exact Set.infinite_univ h2

section Subcategory

variable {k G : Type} [Field k] [Monoid G] [DecidableEq G] (ω : G × G × G → kˣ)
  [Fact (letI := MulAction.compHom kˣ (1 : G →* MulAut kˣ); IsMulActionCocycle₃ ω)]

/-! ### The monoidal subcategory of the graded vector spaces of finite dimension -/

/-- The objects of the monoidal subcategory are the graded vector spaces of finite dimension. -/
theorem finiteDimensionalSubcategory_obj (X : TwistedGradedObject k ω) :
    (TwistedMonoidGradedVect.finiteDimensionalSubcategory k ω).obj X ↔
      TwistedMonoidGradedVect.finiteDimensional k ω X :=
  Iff.rfl

/-- The monoidal subcategory is full: it holds every morphism between two of its objects. -/
theorem finiteDimensionalSubcategory_hom
    {X Y : (TwistedMonoidGradedVect.finiteDimensionalSubcategory k ω).obj.FullSubcategory}
    (f : X ⟶ Y) : (TwistedMonoidGradedVect.finiteDimensionalSubcategory k ω).hom f :=
  trivial

/-- The monoidal subcategory holds the unit object, and with two objects their tensor product,
whose associativity constraint in the full subcategory is the twisted one. -/
theorem finiteDimensionalSubcategory_tensor
    (X Y Z : (TwistedMonoidGradedVect.finiteDimensionalSubcategory k ω).obj.FullSubcategory) :
    (𝟙_ (TwistedMonoidGradedVect.finiteDimensionalSubcategory k ω).obj.FullSubcategory).obj =
        𝟙_ (TwistedGradedObject k ω) ∧
      (X ⊗ Y).obj = X.obj ⊗ Y.obj ∧
        (α_ X Y Z).hom.hom = (MonoidGradedVect.twistedAssociator ω X.obj Y.obj Z.obj).hom :=
  ⟨rfl, rfl, rfl⟩

end Subcategory

section ActionOrder

/-! ### The order of composition in an action -/

/-- Left multiplication is an action of a group `G` on the discrete category of `G`: there is an
action with `T_g(x) = g x`. -/
theorem CategoryAction.exists_leftMul (G : Type) [Group G] :
    ∃ T : CategoryAction G (Discrete G), ∀ g x : G,
      (MonoidalOpposite.unmop (T.functor.obj ⟨g⟩).of.obj).obj ⟨x⟩ = ⟨g * x⟩ :=
  ⟨translationAction G G, fun _ _ => rfl⟩

/-- Right multiplication `T_g(x) = x g` reverses the order of products: it is not an action of
the symmetric group on three letters on its discrete category. -/
theorem CategoryAction.not_exists_rightMul :
    ¬ ∃ T : CategoryAction (Equiv.Perm (Fin 3)) (Discrete (Equiv.Perm (Fin 3))),
      ∀ g x : Equiv.Perm (Fin 3),
        (MonoidalOpposite.unmop (T.functor.obj ⟨g⟩).of.obj).obj ⟨x⟩ = ⟨x * g⟩ := by
  rintro ⟨T, hT⟩
  have h := CategoryAction.obj_obj_discrete T (Equiv.swap 0 1) (Equiv.swap 1 2) ⟨1⟩
  rw [hT (Equiv.swap 1 2) 1, hT (Equiv.swap 0 1), hT (Equiv.swap 0 1 * Equiv.swap 1 2) 1] at h
  exact absurd (congrArg Discrete.as h) (by decide)

/-- For an action `T` of `G` on the discrete monoidal category of a monoid `M`,
`T_g (T_h x) = T_{gh} x` on objects: through `γ_{g,h} : T_g ∘ T_h ≅ T_{gh}`, `g ↦ T_g` is a left
action on the elements of `M`. -/
theorem MonoidalCategoryAction.obj_obj_discrete_monoid {G M : Type} [Group G] [Monoid M]
    (T : MonoidalCategoryAction G (Discrete M)) (g h : G) (x : Discrete M) :
    (T.functor.obj ⟨g⟩).of.obj.obj ((T.functor.obj ⟨h⟩).of.obj.obj x) =
      (T.functor.obj ⟨g * h⟩).of.obj.obj x :=
  Discrete.ext (Discrete.eq_of_hom
    ((Functor.Monoidal.μIso T.functor ⟨g⟩ ⟨h⟩).hom.iso.hom.hom.hom.app x))

/-- The automorphisms of a commutative monoid `M` act on the discrete monoidal category of `M`:
there is an action with `T_φ(x) = φ(x)`. -/
theorem MonoidalCategoryAction.exists_mulAut (M : Type) [CommMonoid M] :
    ∃ T : MonoidalCategoryAction (MulAut M) (Discrete M), ∀ (φ : MulAut M) (x : M),
      (T.functor.obj ⟨φ⟩).of.obj.obj ⟨x⟩ = ⟨φ x⟩ :=
  ⟨autAction _ _, fun _ _ => rfl⟩

/-- The exchange of the two factors of the four-group `ℤˣ × ℤˣ`. -/
def swapAut : MulAut (ℤˣ × ℤˣ) := MulEquiv.prodComm

/-- The automorphism `(a, b) ↦ (a b, b)` of the four-group `ℤˣ × ℤˣ`, which does not commute
with the exchange of the two factors. -/
def shearAut : MulAut (ℤˣ × ℤˣ) where
  toFun x := (x.1 * x.2, x.2)
  invFun x := (x.1 * x.2, x.2)
  left_inv := by decide
  right_inv := by decide
  map_mul' x y := Prod.ext (mul_mul_mul_comm _ _ _ _) rfl

/-- The inverses `T_φ(x) = φ⁻¹(x)` reverse the order of products: they are not an action of the
automorphism group of the four-group `ℤˣ × ℤˣ`, which is not commutative, on its discrete
monoidal category. -/
theorem MonoidalCategoryAction.not_exists_mulAut_inv :
    ¬ ∃ T : MonoidalCategoryAction (MulAut (ℤˣ × ℤˣ)) (Discrete (ℤˣ × ℤˣ)),
      ∀ (φ : MulAut (ℤˣ × ℤˣ)) (x : ℤˣ × ℤˣ),
        (T.functor.obj ⟨φ⟩).of.obj.obj ⟨x⟩ = ⟨φ⁻¹ x⟩ := by
  rintro ⟨T, hT⟩
  have h := MonoidalCategoryAction.obj_obj_discrete_monoid T swapAut shearAut ⟨(-1, 1)⟩
  rw [hT shearAut, hT swapAut, hT (swapAut * shearAut)] at h
  exact absurd (congrArg Discrete.as h) (by decide)

end ActionOrder

section ActionEquivalence

open Functor.LaxMonoidal

/-- The objects of the target of an action are the source's tensor autoequivalences: a lax
monoidal endofunctor of `C` underlies an object of `MonoidalAutGroupoid C` exactly when its
structure maps are isomorphisms and its underlying functor is an equivalence of categories.
Catalogue: qt-def-group-action-on-a-category. -/
theorem monoidalAutGroupoid_exists_iff {C : Type} [Category C] [MonoidalCategory C]
    (F : LaxMonoidalFunctor C C) :
    (∃ X : MonoidalAutGroupoid C, X.of.obj = F) ↔
      (IsIso (ε F.toFunctor) ∧ ∀ X Y : C, IsIso (μ F.toFunctor X Y)) ∧
        F.toFunctor.IsEquivalence := by
  constructor
  · rintro ⟨X, rfl⟩
    obtain ⟨h, hE⟩ :=
      (AutoequivalenceUnitIff.isTensorAutoequivalence_iff X.of.obj).1 X.of.property
    exact ⟨h, hE⟩
  · rintro ⟨h, hE⟩
    exact ⟨⟨⟨F, (AutoequivalenceUnitIff.isTensorAutoequivalence_iff F).2 ⟨h, hE⟩⟩⟩, rfl⟩

/-- The underlying equivalence: for an action `T` of `G` on a monoidal category, every `T_g` is a
strong monoidal functor whose underlying functor is an equivalence of categories.
Catalogue: qt-def-group-action-on-a-category. -/
theorem MonoidalCategoryAction.functor_obj_equivalence {G C : Type} [Group G] [Category C]
    [MonoidalCategory C] (T : MonoidalCategoryAction G C) (g : G) :
    (IsIso (ε (T.functor.obj ⟨g⟩).of.obj.toFunctor) ∧
        ∀ X Y : C, IsIso (μ (T.functor.obj ⟨g⟩).of.obj.toFunctor X Y)) ∧
      (T.functor.obj ⟨g⟩).of.obj.toFunctor.IsEquivalence :=
  (monoidalAutGroupoid_exists_iff _).1 ⟨T.functor.obj ⟨g⟩, rfl⟩

/-- On the discrete monoidal category of a monoid `M` an equivalence of categories is injective
on objects, so every `T_g` of an action is: no group element acts by a functor that identifies
two elements of `M`.
Catalogue: qt-def-group-action-on-a-category. -/
theorem MonoidalCategoryAction.obj_injective_discrete_monoid {G M : Type} [Group G] [Monoid M]
    (T : MonoidalCategoryAction G (Discrete M)) (g : G) :
    Function.Injective (T.functor.obj ⟨g⟩).of.obj.obj := by
  intro x y h
  have hE := (MonoidalCategoryAction.functor_obj_equivalence T g).2
  exact Discrete.ext (Discrete.eq_of_hom
    ((T.functor.obj ⟨g⟩).of.obj.toFunctor.preimage (eqToHom h)))

/-- The constant functor at the unit of the discrete monoidal category of `ℤ/3`, the strong
monoidal endofunctor of the trivial endomorphism of `ℤ/3`. -/
def constZ3 : LaxMonoidalFunctor (Discrete Z3) (Discrete Z3) :=
  LaxMonoidalFunctor.of (Discrete.monoidalFunctor (1 : Z3 →* Z3))

/-- Non-example: a strong monoidal endofunctor that is no equivalence is refused. The constant
functor at the unit of the discrete monoidal category of `ℤ/3` has invertible structure maps,
but it underlies no object of the target of an action, and no group element of any action on
this category acts by it.
Catalogue: qt-def-group-action-on-a-category. -/
theorem MonoidalCategoryAction.not_exists_obj_eq_constZ3 :
    (IsIso (ε constZ3.toFunctor) ∧ ∀ X Y, IsIso (μ constZ3.toFunctor X Y)) ∧
      (∀ x, constZ3.obj x = 𝟙_ (Discrete Z3)) ∧
      (¬ ∃ X : MonoidalAutGroupoid (Discrete Z3), X.of.obj = constZ3) ∧
      ∀ (G : Type) [Group G] (T : MonoidalCategoryAction G (Discrete Z3)) (g : G),
        ¬ ∀ x, (T.functor.obj ⟨g⟩).of.obj.obj x = constZ3.obj x := by
  refine ⟨⟨inferInstanceAs (IsIso (ε (Discrete.monoidalFunctor (1 : Z3 →* Z3)))),
    fun X Y => inferInstanceAs (IsIso (μ (Discrete.monoidalFunctor (1 : Z3 →* Z3)) X Y))⟩,
    fun _ => rfl, ?_, ?_⟩
  · rintro ⟨X, hX⟩
    have hE := ((monoidalAutGroupoid_exists_iff constZ3).1 ⟨X, hX⟩).2
    have h : (Multiplicative.ofAdd 1 : Z3) = 1 := Discrete.eq_of_hom
      (constZ3.toFunctor.preimage (X := ⟨Multiplicative.ofAdd 1⟩) (Y := ⟨1⟩) (eqToHom rfl))
    exact absurd h (by decide)
  · intro G _ T g h
    have hi := MonoidalCategoryAction.obj_injective_discrete_monoid T g
      ((h ⟨Multiplicative.ofAdd 1⟩).trans (h ⟨1⟩).symm)
    exact absurd (congrArg Discrete.as hi) (by decide)

end ActionEquivalence

section Summand

/-! ### The twisted associativity constraint on summands of degrees other than the unit -/

/-- The graded vector space over `ℤ/3` that is `ZMod 7` in every degree. -/
def constSeven : MonoidGradedVect (ZMod 7) Z3 := fun _ => ModuleCat.of (ZMod 7) (ZMod 7)

/-- The degree `n` of `ℤ/3`. -/
abbrev deg (n : ZMod 3) : Additive Z3 := Additive.ofMul (Multiplicative.ofAdd n)

/-- For the order-3 cocycle `omega3` and the graded vector space that is `ZMod 7` in every degree,
the twisted associativity constraint on the summand of the degrees `(1, 1, 2)` is
`omega3(1, 1, 2) = 2` times the associativity constraint of graded vector spaces. -/
theorem twistedAssociator_omega3_one_one_two (h : deg 1 + deg 1 + deg 2 = deg 1) :
    GradedObject.Monoidal.ιTensorObj₃' constSeven constSeven constSeven (deg 1) (deg 1) (deg 2)
        (deg 1) h ≫ (MonoidGradedVect.twistedAssociator omega3 constSeven constSeven constSeven).hom
          (deg 1) =
      (2 : ZMod 7) • (GradedObject.Monoidal.ιTensorObj₃' constSeven constSeven constSeven (deg 1)
        (deg 1) (deg 2) (deg 1) h ≫ (α_ constSeven constSeven constSeven).hom (deg 1)) :=
  ι_twistedAssociator (ZMod 7) Z3 omega3 constSeven constSeven constSeven _ _ _ _ h

/-- On the summand of the degrees `(2, 1, 1)`, the same three in another order, it is the
associativity constraint of graded vector spaces itself, as `omega3(2, 1, 1) = 1`, and it is not
twice that constraint: the function is evaluated at the degrees of the three factors in their
order. -/
theorem twistedAssociator_omega3_two_one_one (h : deg 2 + deg 1 + deg 1 = deg 1) :
    GradedObject.Monoidal.ιTensorObj₃' constSeven constSeven constSeven (deg 2) (deg 1) (deg 1)
        (deg 1) h ≫ (MonoidGradedVect.twistedAssociator omega3 constSeven constSeven constSeven).hom
          (deg 1) =
      GradedObject.Monoidal.ιTensorObj₃' constSeven constSeven constSeven (deg 2) (deg 1) (deg 1)
        (deg 1) h ≫ (α_ constSeven constSeven constSeven).hom (deg 1) ∧
    GradedObject.Monoidal.ιTensorObj₃' constSeven constSeven constSeven (deg 2) (deg 1) (deg 1)
        (deg 1) h ≫ (MonoidGradedVect.twistedAssociator omega3 constSeven constSeven constSeven).hom
          (deg 1) ≠
      (2 : ZMod 7) • (GradedObject.Monoidal.ιTensorObj₃' constSeven constSeven constSeven (deg 2)
        (deg 1) (deg 1) (deg 1) h ≫ (α_ constSeven constSeven constSeven).hom (deg 1)) := by
  have key := ι_twistedAssociator (ZMod 7) Z3 omega3 constSeven constSeven constSeven
    (deg 2) (deg 1) (deg 1) (deg 1) h
  have h1 : ((omega3 ((deg 2).toMul, (deg 1).toMul, (deg 1).toMul) : (ZMod 7)ˣ) : ZMod 7) = 1 := by
    decide
  rw [h1, one_smul] at key
  refine ⟨key, fun h2 => ?_⟩
  rw [key] at h2
  have h3 : (1 : ZMod 7) = 2 :=
    MonoidGradedVect.smul_ι_associator_injective constSeven constSeven constSeven _ _ _ _ h
      MonoidGradedVect.not_isZero_tensorUnit₃ (by rw [one_smul]; exact h2)
  exact absurd h3 (by decide)

/-- The graded vector space that is `ZMod 7` in every degree of `ℤ/3` is of finite dimension: an
object of the monoidal subcategory for the cocycle `omega3`. -/
def constSevenFD :
    (TwistedMonoidGradedVect.finiteDimensionalSubcategory (ZMod 7) omega3).obj.FullSubcategory :=
  ⟨constSeven, Set.toFinite _, fun _ => inferInstanceAs (FiniteDimensional (ZMod 7) (ZMod 7))⟩

/-- In the monoidal subcategory of the graded vector spaces of finite dimension twisted by the
order-3 cocycle `omega3`, the associativity constraint of three copies of the graded vector space
that is `ZMod 7` in every degree is, on the summand of the degrees `(1, 1, 2)`, twice the
associativity constraint of graded vector spaces: the subcategory carries the twisted
constraint. -/
theorem finiteDimensionalSubcategory_associator_omega3 (h : deg 1 + deg 1 + deg 2 = deg 1) :
    GradedObject.Monoidal.ιTensorObj₃' constSeven constSeven constSeven (deg 1) (deg 1) (deg 2)
        (deg 1) h ≫ (α_ constSevenFD constSevenFD constSevenFD).hom.hom (deg 1) =
      (2 : ZMod 7) • (GradedObject.Monoidal.ιTensorObj₃' constSeven constSeven constSeven (deg 1)
        (deg 1) (deg 2) (deg 1) h ≫
          (@MonoidalCategoryStruct.associator (MonoidGradedVect (ZMod 7) Z3) _ _
            constSeven constSeven constSeven).hom (deg 1)) :=
  twistedAssociator_omega3_one_one_two h

/-- The zero endomorphism of the graded vector space that is `ZMod 7` in every degree, in the
monoidal subcategory for the cocycle `omega3`. -/
def zeroSevenFD : constSevenFD ⟶ constSevenFD := ObjectProperty.homMk (fun _ => 0)

/-- The monoidal subcategory is full, and so it holds morphisms that are not isomorphisms: the
zero endomorphism of the graded vector space that is `ZMod 7` in every degree is one. -/
theorem finiteDimensionalSubcategory_hom_zero :
    (TwistedMonoidGradedVect.finiteDimensionalSubcategory (ZMod 7) omega3).hom zeroSevenFD ∧
      ¬ IsIso zeroSevenFD := by
  refine ⟨trivial, fun hf => ?_⟩
  have h1 : zeroSevenFD ≫ inv zeroSevenFD = 𝟙 constSevenFD := IsIso.hom_inv_id zeroSevenFD
  have h2 : (zeroSevenFD ≫ inv zeroSevenFD).hom (deg 0) =
      (𝟙 constSevenFD : constSevenFD ⟶ constSevenFD).hom (deg 0) := by rw [h1]
  have h3 : (zeroSevenFD ≫ inv zeroSevenFD).hom (deg 0) = 0 := by
    show zeroSevenFD.hom (deg 0) ≫ (inv zeroSevenFD).hom (deg 0) = 0
    exact Limits.zero_comp
  rw [h3] at h2
  have h4 := congrArg
    (fun g : ModuleCat.of (ZMod 7) (ZMod 7) ⟶ ModuleCat.of (ZMod 7) (ZMod 7) => g.hom 1) h2
  exact absurd h4 (by decide)

end Summand

section TwistedStructures

/-! ### The monoidal categories `C_G^ω(A)` and `k-Vec_G^ω` of a 3-cocycle -/

/-- In `C_G^ω(A)`: `δ_g ⊗ δ_h = δ_{g h}`, the unit object is `δ_1`, morphisms tensor to their
product, the associator at `δ_g, δ_h, δ_m` is `ω (g, h, m)` and the unit constraints at `δ_g` are
`(ω (1, 1, g))⁻¹` and `ω (g, 1, 1)`. -/
theorem twistedMonoidGradedCategory_data {G A : Type} [Group G] [CommGroup A]
    (ω : G × G × G → A) (hω : IsMulCocycle₃OnProd ω)
    (X Y Z : GrCategory (1 : G →* MulAut A) ω) (f : X ⟶ X) (g : Y ⟶ Y) :
    letI := TwistedMonoidGradedCategory ω hω
    TensorCat.DeltaCategory.as (X ⊗ Y : GrCategory (1 : G →* MulAut A) ω) = TensorCat.DeltaCategory.as X * TensorCat.DeltaCategory.as Y ∧
      TensorCat.DeltaCategory.as (𝟙_ (GrCategory (1 : G →* MulAut A) ω)) = 1 ∧
      TensorCat.DeltaCategory.scalar (f ⊗ₘ g) =
        TensorCat.DeltaCategory.scalar f * TensorCat.DeltaCategory.scalar g ∧
      TensorCat.DeltaCategory.scalar (α_ X Y Z).hom =
        ω (TensorCat.DeltaCategory.as X, TensorCat.DeltaCategory.as Y, TensorCat.DeltaCategory.as Z) ∧
      TensorCat.DeltaCategory.scalar (λ_ X).hom = (ω (1, 1, TensorCat.DeltaCategory.as X))⁻¹ ∧
      TensorCat.DeltaCategory.scalar (ρ_ X).hom = ω (TensorCat.DeltaCategory.as X, 1, 1) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The order-3 cochain of `ℤ/3` is a 3-cocycle of the group. -/
theorem isMulCocycle₃OnProd_omega3 : IsMulCocycle₃OnProd omega3 :=
  letI := MulAction.compHom (ZMod 7)ˣ (1 : Z3 →* MulAut (ZMod 7)ˣ)
  (factOmega3.out).cocycle

/-- In `C_{ℤ/3}^ω((ZMod 7)ˣ)` for the order-3 cocycle the associator at `δ_1, δ_1, δ_2` is `ζ`,
which is neither `1` nor `ζ⁻¹`. -/
theorem twistedMonoidGradedCategory_omega3 :
    letI := TwistedMonoidGradedCategory omega3 isMulCocycle₃OnProd_omega3
    TensorCat.DeltaCategory.scalar (α_ δ₁ δ₁ δ₂).hom = ζ7 ∧ ζ7 ≠ 1 ∧ ζ7 ≠ ζ7⁻¹ :=
  ⟨twisted_associator_omega3, by decide, by decide⟩

/-- `k-Vec_G^ω` has the tensor product and the unit object of `k-Vec_G`, and its associator is the
twisted one. -/
theorem twistedMonoidGradedVect_data {k G : Type} [Field k] [Group G] [DecidableEq G]
    (ω : G × G × G → kˣ) (hω : IsMulCocycle₃OnProd ω) (X Y Z : TwistedGradedObject k ω) :
    letI := TwistedMonoidGradedVect k ω hω
    (X ⊗ Y) = @MonoidalCategoryStruct.tensorObj (MonoidGradedVect k G) _ _ X Y ∧
      𝟙_ (TwistedGradedObject k ω) = 𝟙_ (MonoidGradedVect k G) ∧
      (α_ X Y Z).hom = (MonoidGradedVect.twistedAssociator ω X Y Z).hom :=
  ⟨rfl, rfl, rfl⟩

/-- In `k-Vec_G^ω` over `ZMod 7` for the order-3 cocycle of `ℤ/3`, on the summand of the degrees
`(1, 1, 2)` of three copies of the space that is `ZMod 7` in every degree the associator is twice
that of `k-Vec_G`. -/
theorem twistedMonoidGradedVect_omega3 (h : deg 1 + deg 1 + deg 2 = deg 1) :
    letI := TwistedMonoidGradedVect (ZMod 7) omega3 isMulCocycle₃OnProd_omega3
    let X : TwistedGradedObject (ZMod 7) omega3 := constSeven
    GradedObject.Monoidal.ιTensorObj₃' constSeven constSeven constSeven (deg 1) (deg 1) (deg 2)
        (deg 1) h ≫ (α_ X X X).hom (deg 1) =
      (2 : ZMod 7) • (GradedObject.Monoidal.ιTensorObj₃' constSeven constSeven constSeven (deg 1)
        (deg 1) (deg 2) (deg 1) h ≫
          (@MonoidalCategoryStruct.associator (MonoidGradedVect (ZMod 7) Z3) _ _
            constSeven constSeven constSeven).hom (deg 1)) :=
  twistedAssociator_omega3_one_one_two h

end TwistedStructures

end GrCategorySanity
