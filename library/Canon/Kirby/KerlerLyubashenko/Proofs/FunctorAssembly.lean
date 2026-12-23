/-
The functor on handlebodies assembled from values on lines of copies of the coend.
-/
import Canon.Kirby.KerlerLyubashenko
import Canon.Kirby.KerlerLyubashenko.Proofs.ValueTensor
import Canon.Other.Proofs.Lemmas.Category.Pattern.Slots.TensorList

/-!
# The functor of an assignment of values

An assignment of morphisms between lines of copies of an object `F` to the morphisms of
handlebodies that respects identities, composition, juxtaposition and crossings of bundles is a
braided monoidal functor: genus `g` goes to the line of `g` copies.  When `F` is isomorphic to the
end and the eight structure morphisms of genus one go to those of the end, it is a
Kerler–Lyubashenko functor.

## Main definitions

* `Kirby.KL.IsAssembly`: the assignment respects the operations.
* `Kirby.KL.IsAssembly.functor`: its functor.
* `Kirby.KL.HandleRule`: it takes the structure morphisms to those of the end.

## Main results

* `Kirby.KL.IsAssembly.exists_kerlerLyubashenko`: a Kerler–Lyubashenko functor.
-/

open CategoryTheory MonoidalCategory
open Canon Canon.SlicedTangle Canon.RibbonCategory
open Lyubashenko.Contraction

noncomputable section

namespace Kirby.KL

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {F : C}

/-- Splitting a line in three does not depend on the order. -/
theorem lineSplit_assoc (a b c : ℕ) :
    (lineSplit F a b).inv ▷ lineObj (coendLine F c) ≫ (lineSplit F (a + b) c).inv ≫
        eqToHom (congrArg (fun n => lineObj (coendLine F n)) (Nat.add_assoc a b c)) =
      (α_ _ _ _).hom ≫ lineObj (coendLine F a) ◁ (lineSplit F b c).inv ≫
        (lineSplit F a (b + c)).inv := by
  have key : ∀ {la lb lc lab lbc l l' : List (TangleEnd C)} (h₁ : lab = la ++ lb)
      (h₂ : lbc = lb ++ lc) (h₃ : l = lab ++ lc) (h₄ : l' = la ++ lbc) (h₅ : l = l'),
      (eqToIso (congrArg lineObj h₁) ≪≫ tensorListAppendIso (endObject id) la lb).inv ▷ lineObj lc ≫
          (eqToIso (congrArg lineObj h₃) ≪≫ tensorListAppendIso (endObject id) lab lc).inv ≫
            eqToHom (congrArg lineObj h₅) =
        (α_ (lineObj la) (lineObj lb) (lineObj lc)).hom ≫
          lineObj la ◁ (eqToIso (congrArg lineObj h₂) ≪≫
            tensorListAppendIso (endObject id) lb lc).inv ≫
          (eqToIso (congrArg lineObj h₄) ≪≫ tensorListAppendIso (endObject id) la lbc).inv := by
    intro la lb lc lab lbc l l' h₁ h₂ h₃ h₄ h₅
    subst h₁ h₂ h₃ h₄
    have e : eqToIso (congrArg lineObj h₅) =
        tensorListAppendIso (endObject id) (la ++ lb) lc ≪≫
          whiskerRightIso (tensorListAppendIso (endObject id) la lb) (lineObj lc) ≪≫
            α_ _ _ _ ≪≫
            whiskerLeftIso (lineObj la) (tensorListAppendIso (endObject id) lb lc).symm ≪≫
              (tensorListAppendIso (endObject id) la (lb ++ lc)).symm := by
      ext
      simp [reassoc_of% (tensorListAppendIso_assoc (endObject id) la lb lc)]
    rw [show eqToHom (congrArg lineObj h₅) = (eqToIso (congrArg lineObj h₅)).hom from rfl, e]
    simp
  exact key (coendLine_add F a b) (coendLine_add F b c) (coendLine_add F (a + b) c)
    (coendLine_add F a (b + c)) (congrArg (coendLine F) (Nat.add_assoc a b c))

/-- An empty first part splits off by the left unitor. -/
theorem lineSplit_zero_left (g : ℕ) :
    (lineSplit F 0 g).inv ≫
        eqToHom (congrArg (fun n => lineObj (coendLine F n)) (Nat.zero_add g)) =
      (λ_ (lineObj (coendLine F g))).hom := by
  have key : ∀ {l m : List (TangleEnd C)} (h₁ : l = [] ++ m) (h₂ : l = m),
      (eqToIso (congrArg lineObj h₁) ≪≫ tensorListAppendIso (endObject id) [] m).inv ≫
        eqToHom (congrArg lineObj h₂) = (λ_ (lineObj m)).hom := by
    intro l m h₁ h₂
    subst h₂
    simp
  exact key (coendLine_add F 0 g) (congrArg (coendLine F) (Nat.zero_add g))

/-- An empty last part splits off by the right unitor. -/
theorem lineSplit_zero_right (g : ℕ) :
    (lineSplit F g 0).inv ≫
        eqToHom (congrArg (fun n => lineObj (coendLine F n)) (Nat.add_zero g)) =
      (ρ_ (lineObj (coendLine F g))).hom := by
  have key : ∀ {l m : List (TangleEnd C)} (h₁ : l = m ++ []) (h₂ : l = m),
      (eqToIso (congrArg lineObj h₁) ≪≫ tensorListAppendIso (endObject id) m []).inv ≫
        eqToHom (congrArg lineObj h₂) = (ρ_ (lineObj m)).hom := by
    intro l m h₁ h₂
    subst h₂
    refine (Iso.inv_comp_eq _).2 (Eq.trans ?_ (congrArg (fun z => (eqToHom (congrArg lineObj h₁) ≫
      z) ≫ (ρ_ (lineObj l)).hom) (tensorListAppendIso_nil_right (endObject id) l)).symm)
    simp
  exact key (coendLine_add F g 0) (congrArg (coendLine F) (Nat.add_zero g))

variable [BraidedCategory C]
  (val : ∀ {g g' : ℕ}, ((HandlebodyCat.mk g) ⟶ ⟨g'⟩) → Box C (coendLine F g) (coendLine F g'))

/-- An assignment of values respects identities, composition, juxtaposition and crossings of
bundles. -/
structure IsAssembly : Prop where
  /-- Identities. -/
  map_id : ∀ g : ℕ, val (𝟙 (HandlebodyCat.mk g)) = 𝟙 _
  /-- Composition. -/
  map_comp : ∀ {g g' g'' : ℕ} (W : (HandlebodyCat.mk g) ⟶ ⟨g'⟩)
    (W' : (HandlebodyCat.mk g') ⟶ ⟨g''⟩), val (W ≫ W') = val W ≫ val W'
  /-- Juxtaposition. -/
  map_tensor : ∀ {a a' b b' : ℕ} (W : (HandlebodyCat.mk a) ⟶ ⟨a'⟩)
    (W' : (HandlebodyCat.mk b) ⟶ ⟨b'⟩),
    val (g := a + b) (g' := a' + b') (W ⊗ₘ W') = tensorBox (val W) (val W')
  /-- The crossing of bundles. -/
  map_braiding : ∀ a b : ℕ,
    val (g := a + b) (g' := b + a) (β_ (HandlebodyCat.mk a) ⟨b⟩).hom =
      (lineSplit F a b).hom ≫ (β_ (lineObj (coendLine F a)) (lineObj (coendLine F b))).hom ≫
        (lineSplit F b a).inv

variable {val} (A : IsAssembly val)
include A

/-- The functor of an assignment of values. -/
def IsAssembly.functor : HandlebodyCat ⥤ C where
  obj X := lineObj (coendLine F X.genus)
  map f := val f
  map_id X := A.map_id X.genus
  map_comp f f' := A.map_comp f f'

/-- Lines split: the functor is monoidal. -/
def IsAssembly.coreMonoidal : A.functor.CoreMonoidal where
  εIso := Iso.refl (𝟙_ C)
  μIso X Y := (lineSplit F X.genus Y.genus).symm
  μIso_hom_natural_left {X Y} f Z := by
    rw [← tensorHom_id f Z]
    change val f ▷ lineObj (coendLine F Z.genus) ≫ (lineSplit F Y.genus Z.genus).inv =
      (lineSplit F X.genus Z.genus).inv ≫ val (g := X.genus + Z.genus)
        (g' := Y.genus + Z.genus) (f ⊗ₘ 𝟙 (HandlebodyCat.mk Z.genus))
    rw [A.map_tensor, A.map_id]
    simp [tensorBox]
  μIso_hom_natural_right {X Y} Z f := by
    rw [← id_tensorHom Z f]
    change lineObj (coendLine F Z.genus) ◁ val f ≫ (lineSplit F Z.genus Y.genus).inv =
      (lineSplit F Z.genus X.genus).inv ≫ val (g := Z.genus + X.genus)
        (g' := Z.genus + Y.genus) (𝟙 (HandlebodyCat.mk Z.genus) ⊗ₘ f)
    rw [A.map_tensor, A.map_id]
    simp [tensorBox]
  associativity X Y Z := by
    rw [HandlebodyCat.associator_eq, eqToIso.hom, eqToHom_map]
    exact lineSplit_assoc X.genus Y.genus Z.genus
  left_unitality X := by
    rw [HandlebodyCat.leftUnitor_eq, eqToIso.hom, eqToHom_map]
    exact ((congrArg (· ≫ _) (id_whiskerRight (𝟙_ C) _)).trans
      ((Category.id_comp _).trans (lineSplit_zero_left X.genus))).symm
  right_unitality X := by
    rw [HandlebodyCat.rightUnitor_eq, eqToIso.hom, eqToHom_map]
    exact ((congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_id _ (𝟙_ C))).trans
      ((Category.id_comp _).trans (lineSplit_zero_right X.genus))).symm

/-- Crossings of bundles go to braidings: the functor is braided. -/
@[instance_reducible]
def IsAssembly.braided : A.functor.Braided where
  toMonoidal := A.coreMonoidal.toMonoidal
  braided X Y := by
    change (lineSplit F X.genus Y.genus).inv ≫
        val (g := X.genus + Y.genus) (g' := Y.genus + X.genus)
          (β_ (HandlebodyCat.mk X.genus) ⟨Y.genus⟩).hom =
      (β_ (lineObj (coendLine F X.genus)) (lineObj (coendLine F Y.genus))).hom ≫
        (lineSplit F Y.genus X.genus).inv
    rw [A.map_braiding, Iso.inv_hom_id_assoc]

omit A

variable [CategoryTheory.RibbonCategory C] {E : CategoryTheory.RibbonCategory.LyubashenkoEnd C}

/-- An assignment takes the structure morphisms of genus one to those of the end, the integral
form to `l` and the integral element to `L`. -/
structure HandleRule (val : ∀ {g g' : ℕ}, ((HandlebodyCat.mk g) ⟶ ⟨g'⟩) →
      Box C (coendLine F g) (coendLine F g'))
    (e : E.obj ≅ F) (l : E.obj ⟶ 𝟙_ C) (L : 𝟙_ C ⟶ E.obj) : Prop where
  /-- The product. -/
  mul : val (g := 2) (g' := 1) HandlebodyCat.mulHandle =
    (twoIso e).inv ≫ E.mul ≫ (oneIso e).hom
  /-- The unit. -/
  unit : val (g := 0) (g' := 1) HandlebodyCat.unitHandle = E.one ≫ (oneIso e).hom
  /-- The coproduct. -/
  comul : val (g := 1) (g' := 2) HandlebodyCat.comulHandle =
    (oneIso e).inv ≫ E.comul ≫ (twoIso e).hom
  /-- The counit. -/
  counit : val (g := 1) (g' := 0) HandlebodyCat.counitHandle = (oneIso e).inv ≫ E.counit
  /-- The antipode. -/
  antipode : val (g := 1) (g' := 1) HandlebodyCat.antipodeHandle =
    (oneIso e).inv ≫ E.antipode ≫ (oneIso e).hom
  /-- The ribbon morphism. -/
  ribbon : val (g := 1) (g' := 1) HandlebodyCat.ribbonHandle =
    (oneIso e).inv ≫ E.ribbon.hom ≫ (oneIso e).hom
  /-- The integral form. -/
  integral : val (g := 1) (g' := 0) HandlebodyCat.integralHandle = (oneIso e).inv ≫ l
  /-- The integral element. -/
  cointegral : val (g := 0) (g' := 1) HandlebodyCat.cointegralHandle = L ≫ (oneIso e).hom

omit [BraidedCategory C] [CategoryTheory.RibbonCategory C] in
/-- Two copies of one iso, split. -/
theorem tensor_oneIso {X : C} (e : X ≅ F) :
    ((oneIso e).hom ⊗ₘ (oneIso e).hom) ≫ (lineSplit F 1 1).inv = (twoIso e).hom := by
  have key : ∀ {Q : C} (f : X ⟶ Q), ((f ≫ (ρ_ Q).inv) ⊗ₘ (f ≫ (ρ_ Q).inv)) ≫
      (α_ Q (𝟙_ C) (Q ⊗ 𝟙_ C)).hom ≫ Q ◁ (λ_ (Q ⊗ 𝟙_ C)).hom =
        f ▷ X ≫ Q ◁ (f ≫ (ρ_ Q).inv) := fun f => by
    simp only [MonoidalCategory.tensorHom_def]
    monoidal
  refine Eq.trans ?_ (key e.hom)
  change _ ≫ ((α_ F (𝟙_ C) (F ⊗ 𝟙_ C)).hom ≫ F ◁ (λ_ (F ⊗ 𝟙_ C)).hom) ≫ 𝟙 _ = _
  rw [Category.comp_id]
  rfl

include A in
/-- An assignment that respects the operations and the structure morphisms gives a
Kerler–Lyubashenko functor. -/
theorem IsAssembly.exists_kerlerLyubashenko (e : E.obj ≅ F) {l : E.obj ⟶ 𝟙_ C}
    {L : 𝟙_ C ⟶ E.obj} (hl : E.IsTwoSidedIntegral l) (hL : E.IsTwoSidedCointegral L)
    (hLl : L ≫ l = 𝟙 (𝟙_ C)) (H : HandleRule val e l L) :
    ∃ (J : HandlebodyCat ⥤ C) (_ : J.Braided), IsKerlerLyubashenko J E l L := by
  let := A.braided
  have k₁ : ∀ {X Y Z : C} (a : X ≅ Y) (f : Z ⟶ X), (f ≫ a.hom) ≫ a.inv = f := by
    intros
    simp
  have k₂ : ∀ {X Y W : C} (a : X ≅ Y) (s : W ≅ Y ⊗ Y) (t : X ⊗ X ≅ W) (f : X ⊗ X ⟶ X),
      (a.hom ⊗ₘ a.hom) ≫ s.inv = t.hom →
        s.inv ≫ (t.inv ≫ f ≫ a.hom) ≫ a.inv = (a.inv ⊗ₘ a.inv) ≫ f := by
    intro X Y W a s t f h
    have ht : t = (a ⊗ᵢ a) ≪≫ s.symm := Iso.ext h.symm
    simp [ht]
  have k₃ : ∀ {X Y W : C} (a : X ≅ Y) (s : W ≅ Y ⊗ Y) (t : X ⊗ X ≅ W) (f : X ⟶ X ⊗ X),
      (a.hom ⊗ₘ a.hom) ≫ s.inv = t.hom →
        (a.inv ≫ f ≫ t.hom) ≫ s.hom ≫ (a.inv ⊗ₘ a.inv) = a.inv ≫ f := by
    intro X Y W a s t f h
    simp [← h]
  refine ⟨A.functor, A.braided, hl, hL, hLl, (oneIso e).symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (congrArg (fun z => (lineSplit F 1 1).inv ≫ z ≫ (oneIso e).inv) H.mul).trans
      (k₂ (oneIso e) (lineSplit F 1 1) (twoIso e) E.mul (tensor_oneIso e))
  · exact (Category.id_comp _).trans
      ((congrArg (· ≫ (oneIso e).inv) H.unit).trans (k₁ (oneIso e) E.one))
  · exact (congrArg (fun z => z ≫ (lineSplit F 1 1).hom ≫
      ((oneIso e).inv ⊗ₘ (oneIso e).inv)) H.comul).trans
      (k₃ (oneIso e) (lineSplit F 1 1) (twoIso e) E.comul (tensor_oneIso e))
  · exact (Category.comp_id _).trans H.counit
  · exact (congrArg (· ≫ (oneIso e).inv) H.antipode).trans
      ((Category.assoc _ _ _).trans (congrArg ((oneIso e).inv ≫ ·) (k₁ (oneIso e) E.antipode)))
  · exact (congrArg (· ≫ (oneIso e).inv) H.ribbon).trans
      ((Category.assoc _ _ _).trans (congrArg ((oneIso e).inv ≫ ·) (k₁ (oneIso e) E.ribbon.hom)))
  · exact (Category.comp_id _).trans H.integral
  · exact (Category.id_comp _).trans
      ((congrArg (· ≫ (oneIso e).inv) H.cointegral).trans (k₁ (oneIso e) L))

end Kirby.KL
