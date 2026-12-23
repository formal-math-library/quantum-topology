/-
Balanced functors over a braided category, loops that act through automorphisms of the discs, and
the balanced functors to the zero category and out of the empty one.
-/
import Canon.Lemmas.FactorizationHomology.LeftActionOfRight
import Canon.Lemmas.FactorizationHomology.ZeroAlgebra
import Canon.Lemmas.PrTensor.Bimodule
import Canon.Lemmas.PrTensor.LinearFunctorExamples
import Canon.Lemmas.PrTensor.TwistedRep
import Canon.Lemmas.PrTensor.VoidAction
import Canon.TensorCat.BraidedModule

/-!
# Loops that act through automorphisms of the discs

A monoidal automorphism `s` of the identity functor of a symmetric category makes every module
category braided: going round the annulus acts on a disc `a` by `s a`.  On the representations of a
commutative group every element of the group gives one.

* `Supplements.AnnulusTensor.braidedOfAut`: the braided module category.
* `Supplements.AnnulusTensor.map_actionHomRight_comp_balancing`: a balanced functor takes a
  morphism of discs on the first factor to the same morphism on the second.
* `Supplements.AnnulusTensor.isZero_of_smul`: a value of a functor of two variables is zero if
  different scalars on the variables agree on it.
* `Supplements.AnnulusTensor.elementAut`: the action of an element of a commutative group.
* `Supplements.AnnulusTensor.tensorCharRepIso`: the representation of a character is invertible.
* `Supplements.AnnulusTensor.zeroBalanced`: the balanced functor to the zero category; the
  functors that factor through it are those with zero values.
* `Supplements.AnnulusTensor.voidBalanced`: the balanced functor out of the empty module category.
-/

universe v v' u u' w

open CategoryTheory MonoidalCategory MonoidalRightAction PrTensor Limits
open FactorizationHomology.Bridge (leftActionOfRight)
open scoped ZeroObject

noncomputable section

namespace Supplements.AnnulusTensor

section Braided

variable {A : Type u} [Category.{v} A] [MonoidalCategory A]

/-- The automorphism `n ⊴ᵣ s` of `n ⊙ᵣ a` of an automorphism `s` of `a`. -/
@[simps]
def actAut {N : Type u'} [Category.{v'} N] [MonoidalRightAction A N] (n : N) {a : A} (s : a ≅ a) :
    n ⊙ᵣ a ≅ n ⊙ᵣ a where
  hom := n ⊴ᵣ s.hom
  inv := n ⊴ᵣ s.inv

/-- A monoidal automorphism `s` of the identity functor of a symmetric category makes every module
category braided, by `E n a = n ⊴ᵣ s a`. -/
@[simps]
def braidedOfAut [SymmetricCategory A] (N : Type u') [Category.{v'} N] [MonoidalRightAction A N]
    (s : ∀ a : A, a ≅ a) (hs : ∀ {a b : A} (f : a ⟶ b), f ≫ (s b).hom = (s a).hom ≫ f)
    (ht : ∀ a b : A, (s (a ⊗ b)).hom = (s a).hom ⊗ₘ (s b).hom) :
    TensorCat.BraidedModuleCategory A N where
  aut n a := actAut n (s a)
  aut_naturality {m m' x x'} f g := by
    simp only [actAut_hom]
    rw [actionHom_def, Category.assoc, ← actionHomRight_comp, hs, actionHomRight_comp,
      action_exchange_assoc]
  aut_action m x y := by
    have h : (β_ y x).inv ≫ (s y).hom ▷ x ≫ (β_ x y).inv = x ◁ (s y).hom := by
      rw [← SymmetricCategory.braiding_swap_eq_inv_braiding y x]
      simp
    have h₁ : (m ⊴ᵣ (s y).hom) ⊵ᵣ x = (αᵣ m y x).inv ≫ m ⊴ᵣ ((s y).hom ▷ x) ≫ (αᵣ m y x).hom := by
      simp
    simp only [actAut_hom]
    rw [h₁]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← actionHomRight_comp_assoc, h]
    simp
  aut_tensor m x y := by
    have h : m ⊴ᵣ (β_ x y).hom ≫ m ⊴ᵣ (β_ y x).hom = 𝟙 (m ⊙ᵣ (x ⊗ y)) := by
      rw [← actionHomRight_comp, SymmetricCategory.symmetry, actionHomRight_id]
    simp only [actAut_hom]
    rw [reassoc_of% h, ht, tensorHom_def']
    simp

end Braided

section Balanced

attribute [local instance] leftActionOfRight

variable {k : Type w} [Field k] {A : Type (w + 1)} [Category.{w} A] [MonoidalCategory A]
  [BraidedCategory A]
  {M : Type (w + 1)} [Category.{w} M] [Preadditive M] [Linear k M] [MonoidalRightAction A M]
  {N : Type (w + 1)} [Category.{w} N] [Preadditive N] [Linear k N] [MonoidalRightAction A N]
  {L : Type (w + 1)} [Category.{w} L] [Preadditive L] [Linear k L]

/-- The balancing of a balanced functor takes a morphism of discs on the first factor to the same
morphism on the second. -/
theorem map_actionHomRight_comp_balancing (F : TensorCat.BalancedFunctor k A M N L) (m : M)
    {a b : A} (f : a ⟶ b) (n : N) :
    (F.functor.map (m ⊴ᵣ f)).app n ≫ (F.balancing m b n).hom =
      (F.balancing m a n).hom ≫ (F.functor.obj m).map (n ⊴ᵣ f) := by
  have h := F.balancing_naturality (𝟙 m) f (𝟙 n)
  simp only [id_actionHom, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h
  exact h.trans (congrArg (fun t => (F.balancing m a n).hom ≫ (F.functor.obj m).map t)
    (MonoidalLeftAction.actionHom_id f n))

end Balanced

section Scalars

variable {k : Type w} [Field k] {M : Type (w + 1)} [Category.{w} M] [Preadditive M] [Linear k M]
  {N : Type (w + 1)} [Category.{w} N] [Preadditive N] [Linear k N]
  {L : Type (w + 1)} [Category.{w} L] [Preadditive L] [Linear k L]

/-- If an isomorphism between two values of a functor of two variables exchanges multiplication by
`c` on the first variable and by `d` on the second, the values are zero unless `c = d`. -/
theorem isZero_of_smul {F : M ⥤ N ⥤ L} (hF : IsCocontinuousBilinear k F) {m m' : M} {n n' : N}
    (s : (F.obj m).obj n ≅ (F.obj m').obj n') {f : m ⟶ m} {g : n' ⟶ n'} {c d : k}
    (hf : f = c • 𝟙 _) (hg : g = d • 𝟙 _)
    (h : (F.map f).app n ≫ s.hom = s.hom ≫ (F.obj m').map g) (hcd : c ≠ d) :
    IsZero ((F.obj m).obj n) := by
  have h₁ : (F.map f).app n = c • 𝟙 _ := by
    have := (hF.2 n).2.1
    have h' := (F.flip.obj n).map_smul c (𝟙 m)
    rw [CategoryTheory.Functor.map_id] at h'
    rw [hf]
    exact h'
  have h₂ : (F.obj m').map g = d • 𝟙 _ := by
    have := (hF.1 m').2.1
    rw [hg, Functor.map_smul, CategoryTheory.Functor.map_id]
  rw [h₁, h₂, Linear.smul_comp, Category.id_comp, Linear.comp_smul, Category.comp_id] at h
  have h₃ : (c - d) • s.hom = 0 := by
    rw [sub_smul, sub_eq_zero, h]
  have h₄ := (smul_eq_zero.1 h₃).resolve_left (sub_ne_zero.2 hcd)
  rw [IsZero.iff_id_eq_zero, ← s.hom_inv_id, h₄, zero_comp]

end Scalars

section Representations

variable {k : Type w} [Field k] {G : Type} [CommGroup G]

/-- The action of an element `z` of a commutative group, as an automorphism of a representation. -/
@[simps]
def elementAut (z : G) (X : Action (ModuleCat.{w} k) G) : X ≅ X where
  hom := ⟨X.ρ z, fun g => by
    change X.ρ z * X.ρ g = X.ρ g * X.ρ z
    rw [← map_mul, ← map_mul, mul_comm]⟩
  inv := ⟨X.ρ z⁻¹, fun g => by
    change X.ρ z⁻¹ * X.ρ g = X.ρ g * X.ρ z⁻¹
    rw [← map_mul, ← map_mul, mul_comm]⟩
  hom_inv_id := by
    ext1
    change X.ρ z⁻¹ * X.ρ z = 1
    rw [← map_mul, inv_mul_cancel, map_one]
  inv_hom_id := by
    ext1
    change X.ρ z * X.ρ z⁻¹ = 1
    rw [← map_mul, mul_inv_cancel, map_one]

/-- The action of an element is natural. -/
theorem comp_elementAut (z : G) {X Y : Action (ModuleCat.{w} k) G} (f : X ⟶ Y) :
    f ≫ (elementAut z Y).hom = (elementAut z X).hom ≫ f :=
  Action.Hom.ext (f.comm z).symm

/-- An element acts on a tensor product of representations through both factors. -/
theorem elementAut_tensor (z : G) (X Y : Action (ModuleCat.{w} k) G) :
    (elementAut z (X ⊗ Y)).hom = (elementAut z X).hom ⊗ₘ (elementAut z Y).hom :=
  rfl

/-- The representation of a character is invertible: every representation is a tensor product with
it. -/
def tensorCharRepIso (χ : G →* k) (X : Action (ModuleCat.{w} k) G) :
    (X ⊗ PrTensorLemmas.charRep (χ.comp invMonoidHom)) ⊗ PrTensorLemmas.charRep χ ≅ X :=
  Action.mkIso (ρ_ (X.V ⊗ 𝟙_ (ModuleCat.{w} k)) ≪≫ ρ_ X.V) fun g => by
    have h : χ g ≠ 0 := ((Group.isUnit g).map χ).ne_zero
    change ((X.ρ g ⊗ₘ (χ g⁻¹ • 𝟙 (𝟙_ (ModuleCat.{w} k)))) ⊗ₘ (χ g • 𝟙 (𝟙_ (ModuleCat.{w} k)))) ≫
      _ = _
    simp only [tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]
    simp [smul_smul, h]

/-- If an element acts on the tensor product with the representation of a character through the
second factor, it does so by the value of the character. -/
theorem eq_smul_of_hom_eq {z : G} {χ : G →* k} {X : Action (ModuleCat.{w} k) G}
    {f : X ⊗ PrTensorLemmas.charRep χ ⟶ X ⊗ PrTensorLemmas.charRep χ}
    (hf : f.hom = X.V ◁ (PrTensorLemmas.charRep χ).ρ z) : f = χ z • 𝟙 _ := by
  refine Action.Hom.ext (hf.trans ?_)
  have h : (PrTensorLemmas.charRep χ).ρ z = χ z • 𝟙 (PrTensorLemmas.charRep χ).V := rfl
  rw [Action.smul_hom, Action.id_hom, h, MonoidalLinear.whiskerLeft_smul]
  exact congrArg (χ z • ·) (MonoidalCategory.whiskerLeft_id _ _)

variable (k)

/-- The tensor product of representations is cocontinuous in each variable. -/
theorem isCocontinuousBilinear_curriedAction : IsCocontinuousBilinear k
    (curriedAction (Action (ModuleCat.{w} k) G) (Action (ModuleCat.{w} k) G)) :=
  have h := (PrTensorLemmas.isPrTensor_action k G).isCocontinuousBilinear_curriedTensor
  ⟨h.2, h.1⟩

/-- The tensor product of the unit and the representation of a character is not zero. -/
theorem not_isZero_curriedAction (χ : G →* k) :
    ¬ IsZero (((curriedAction (Action (ModuleCat.{w} k) G) (Action (ModuleCat.{w} k) G)).obj
      (𝟙_ (Action (ModuleCat.{w} k) G) ⊙ᵣ PrTensorLemmas.charRep χ)).obj (𝟙_ _)) := fun h =>
  PrTensorLemmas.id_moduleCat_unit_ne_zero k (congrArg Action.Hom.hom
    ((IsZero.iff_id_eq_zero (PrTensorLemmas.charRep χ)).1 (h.of_iso ((λ_ _).symm ≪≫ (λ_ _).symm))))

end Representations

section Zero

variable {k : Type w} [Field k] {C : Type (w + 1)} [Category.{w} C] [Preadditive C] [Linear k C]
  {L : Type (w + 1)} [Category.{w} L] [Preadditive L] [Linear k L]

/-- A functor with zero values is cocontinuous and linear. -/
theorem isCocontinuousLinear_of_isZero {F : C ⥤ L} (h : ∀ X, IsZero (F.obj X)) :
    IsCocontinuousLinear k F :=
  ⟨PrTensorLemmas.additive_of_isZero_obj F h, PrTensorLemmas.linear_of_isZero_obj k F h,
    PrTensorLemmas.preservesColimitsOfSize_of_isZero_obj F h⟩

/-- The objects of the zero category are zero. -/
theorem isZero_zeroCat (X : PrCat.ZeroCat.{w} k) : IsZero X :=
  (IsZero.iff_id_eq_zero X).2 (Subsingleton.elim _ _)

/-- The values of a linear functor on the zero category are zero. -/
theorem isZero_obj_zeroCat {G : PrCat.ZeroCat.{w} k ⥤ L} (hG : IsCocontinuousLinear k G)
    (X : PrCat.ZeroCat.{w} k) : IsZero (G.obj X) :=
  have := hG.1
  G.map_isZero (isZero_zeroCat X)

end Zero

section ZeroBalanced

attribute [local instance] leftActionOfRight

variable (k : Type w) [Field k] (A : Type (w + 1)) [Category.{w} A] [MonoidalCategory A]
  [BraidedCategory A]
  (M : Type (w + 1)) [Category.{w} M] [Preadditive M] [Linear k M] [MonoidalRightAction A M]
  (N : Type (w + 1)) [Category.{w} N] [Preadditive N] [Linear k N] [MonoidalRightAction A N]

/-- The functor of two variables to the zero category, as a balanced functor. -/
def zeroBalanced : TensorCat.BalancedFunctor k A M N (PrCat.ZeroCat.{w} k) where
  functor := (Functor.const M).obj ((Functor.const N).obj (Functor.empty _))
  isRightExactBilinear :=
    ⟨fun _ => (isCocontinuousLinear_of_isZero fun _ => isZero_zeroCat _).isRightExactLinear,
      fun _ => (isCocontinuousLinear_of_isZero fun _ => isZero_zeroCat _).isRightExactLinear⟩
  balancing _ _ _ := Iso.refl _
  balancing_naturality _ _ _ := Subsingleton.elim _ _
  pentagon _ _ _ _ := Subsingleton.elim _ _
  triangle _ _ := Subsingleton.elim _ _

/-- The functor to the zero category is cocontinuous in each variable. -/
theorem isCocontinuousBilinear_zeroBalanced :
    IsCocontinuousBilinear k (zeroBalanced k A M N).functor :=
  ⟨fun _ => isCocontinuousLinear_of_isZero fun _ => isZero_zeroCat _,
    fun _ => isCocontinuousLinear_of_isZero fun _ => isZero_zeroCat _⟩

variable {A M N} (L : Type (w + 1)) [Category.{w} L] [Preadditive L] [Linear k L]

/-- Composition with the functor to the zero category is full. -/
theorem full_postcompBalanced_zeroBalanced : (postcompBalanced k L (zeroBalanced k A M N)
    (isCocontinuousBilinear_zeroBalanced k A M N)).Full where
  map_surjective {G G'} f := ⟨ObjectProperty.homMk 0, by
    apply ObjectProperty.hom_ext
    apply TensorCat.BalancedFunctor.Hom.ext
    ext m n
    exact (isZero_obj_zeroCat G.property _).eq_of_src _ _⟩

/-- Composition with the functor to the zero category is faithful. -/
theorem faithful_postcompBalanced_zeroBalanced : (postcompBalanced k L (zeroBalanced k A M N)
    (isCocontinuousBilinear_zeroBalanced k A M N)).Faithful where
  map_injective {G G'} f f' _ := by
    apply ObjectProperty.hom_ext
    ext X
    exact (isZero_obj_zeroCat G.property _).eq_of_src _ _

/-- The balanced functors that factor through the zero category are those with zero values. -/
theorem essImage_postcompBalanced_zeroBalanced [IsLocallyPresentable.{w} L]
    (F : (cocontinuousBalanced k A M N L).FullSubcategory) :
    (postcompBalanced k L (zeroBalanced k A M N)
      (isCocontinuousBilinear_zeroBalanced k A M N)).essImage F ↔
        ∀ m n, IsZero ((F.obj.functor.obj m).obj n) := by
  constructor
  · rintro ⟨G, ⟨φ⟩⟩ m n
    exact (isZero_obj_zeroCat G.property _).of_iso
      (((TensorCat.BalancedFunctor.functorIso
        ((cocontinuousBalanced k A M N L).ι.mapIso φ)).app m).app n).symm
  · intro h
    obtain ⟨κ, hκ, h'⟩ := IsLocallyPresentable.exists_cardinal.{w} L
    have : HasColimitsOfSize.{w, w} L := inferInstance
    have : HasInitial L := inferInstance
    have : HasZeroObject L := hasZeroObject_of_hasInitial_object
    refine ⟨⟨(Functor.const _).obj (0 : L), isCocontinuousLinear_of_isZero fun _ => isZero_zero L⟩,
      ⟨ObjectProperty.isoMk _ (TensorCat.BalancedFunctor.isoMk
        (NatIso.ofComponents (fun m => NatIso.ofComponents
          (fun n => (isZero_zero L).iso (h m n)) fun f => ?_) fun f => ?_) fun m a n => ?_)⟩⟩
    · exact (isZero_zero L).eq_of_src _ _
    · ext n
      exact (isZero_zero L).eq_of_src _ _
    · exact (isZero_zero L).eq_of_src _ _

end ZeroBalanced

section Void

-- before the action that the empty category has from the left
attribute [local instance 1100] leftActionOfRight

variable (k : Type w) [Field k] (A : Type (w + 1)) [Category.{w} A] [MonoidalCategory A]
  [BraidedCategory A] (L : Type (w + 1)) [Category.{w} L] [Preadditive L] [Linear k L]

/-- The functor of two variables out of the empty module category, as a balanced functor. -/
def voidBalanced :
    TensorCat.BalancedFunctor k A PrTensorLemmas.Void.{w} PrTensorLemmas.Void.{w} L where
  functor := PrTensorLemmas.Void.elim _
  isRightExactBilinear := ⟨fun x => (nomatch x), fun x => (nomatch x)⟩
  balancing x := nomatch x
  balancing_naturality {x} := nomatch x
  pentagon x := nomatch x
  triangle x := nomatch x

/-- The empty module category is braided. -/
def voidBraided : TensorCat.BraidedModuleCategory A PrTensorLemmas.Void.{w} where
  aut x := nomatch x
  aut_naturality {x} := nomatch x
  aut_action x := nomatch x
  aut_tensor x := nomatch x

end Void

end Supplements.AnnulusTensor

end
