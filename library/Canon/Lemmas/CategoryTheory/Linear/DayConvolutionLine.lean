/-
The braided monoidal category of linear presheaves on the linear category with one object: the
tensor product of modules, with the maps and laws of Day convolution.
-/
import Canon.CategoryTheory.Linear.FreeCocompletion
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
import Mathlib.CategoryTheory.Monoidal.Transport
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Day convolution over the one-object linear category

Let `k` be a commutative ring. The `k`-linear category `Line k` has one object, whose
endomorphisms are the scalars; composition and tensor product of morphisms are the
multiplication of `k`, and the braiding is trivial. A `k`-linear presheaf on it is a `k`-module,
its value at the object, on which the scalars act by multiplication. The tensor product of
`k`-modules, with the exchange of factors as braiding, makes the presheaves a braided monoidal
category, and it is Day convolution: the universal map `F(*) ⊗ G(*) ⟶ (F ⊗ G)(* ⊗ *)` is the
identity, and the associator, the unitors and the braiding are those of the modules. A unit `t`
of `k` is an automorphism of the identity functor of `Line k`; its image on the presheaves is the
multiplication by `t` on every module.

## Main definitions

* `CategoryTheory.Linear.Line`: the `k`-linear braided monoidal category with one object and
  endomorphisms `k`, and `CategoryTheory.Linear.Line.twist`: the automorphism of its identity
  functor given by a unit of `k`.
* `CategoryTheory.Linear.Line.equivalence`: the presheaves on `Line k` are the `k`-modules.
* `CategoryTheory.Linear.Line.braidedCategory`: the braided monoidal structure on the presheaves
  given by the tensor product of their values.
* `CategoryTheory.Linear.Line.dayUnit`, `CategoryTheory.Linear.Line.dayUnitElement`: the universal
  map of the tensor product and the universal element of the unit.
* `CategoryTheory.Linear.presheafTwist`: the automorphism of the identity functor of the linear
  presheaves on a linear category given by the values on an automorphism of its identity functor.

## Main results

* `CategoryTheory.Linear.Line.exists_dayConvolution`: the tensor product of two presheaves is a
  Day convolution of them, with universal map `dayUnit`.
* `CategoryTheory.Linear.Line.dayUnit_tensorHom`, `dayUnit_associator`, `dayUnit_braiding`,
  `existsUnique_dayUnitElement_desc`, `dayUnit_leftUnitor`, `dayUnit_rightUnitor`: the tensor
  product of morphisms, the associator, the braiding, the unit and the unitors are those of Day
  convolution.
* `CategoryTheory.Linear.Line.nonempty_braided_yonedaModule`: the Yoneda embedding is a braided
  monoidal functor.
* `CategoryTheory.Linear.Line.preservesColimits_tensorLeft`, `preservesColimits_tensorRight`: the
  tensor product preserves small colimits in each variable.
* `CategoryTheory.Linear.Line.not_preservesLimits_tensorLeft`: it does not preserve limits when
  some scalar is neither a zero divisor nor a unit.
* `CategoryTheory.Linear.Line.presheafTwist_twist_hom_app_hom_app`: the image of the automorphism
  `t` is the multiplication by `t`.
-/

universe w

namespace CategoryTheory.Linear

open Opposite MonoidalCategory Limits
open scoped ExternalProduct

section Twist

variable (k : Type w) [CommRing k] {A : Type w} [SmallCategory A] [Preadditive A] [Linear k A]

/-- The automorphism of the identity functor of the linear presheaves on `A` whose value at a
presheaf `F` and an object `X` is the image under `F` of the automorphism `θ` of the identity
functor of `A` at `X`. -/
def presheafTwist (θ : 𝟭 A ≅ 𝟭 A) : 𝟭 (LeftModule k A) ≅ 𝟭 (LeftModule k A) :=
  NatIso.ofComponents
    (fun F => ObjectProperty.isoMk _ (NatIso.ofComponents
      (fun X => F.obj.mapIso (θ.app X.unop).op) fun {X Y} f => by
        change F.obj.map f ≫ F.obj.map (θ.hom.app Y.unop).op =
          F.obj.map (θ.hom.app X.unop).op ≫ F.obj.map f
        rw [← F.obj.map_comp, ← F.obj.map_comp]
        exact congrArg _ (Quiver.Hom.unop_inj (θ.hom.naturality f.unop).symm)))
    fun {F G} φ => ObjectProperty.hom_ext _ (NatTrans.ext (funext fun X =>
      (φ.hom.naturality (θ.hom.app X.unop).op).symm))

theorem presheafTwist_hom_app_hom_app (θ : 𝟭 A ≅ 𝟭 A) (F : LeftModule k A) (X : A) :
    ((presheafTwist k θ).hom.app F).hom.app (op X) = F.obj.map (θ.hom.app X).op :=
  rfl

end Twist

/-- The `k`-linear category with one object, whose endomorphisms are the scalars. -/
structure Line (k : Type w) : Type w where

namespace Line

variable (k : Type w) [CommRing k]

instance : Category.{w} (Line k) where
  Hom _ _ := k
  id _ := (1 : k)
  comp f g := (f * g : k)
  id_comp f := one_mul (f : k)
  comp_id f := mul_one (f : k)
  assoc f g h := mul_assoc (f : k) g h

variable {k}

/-- The object of the category. -/
abbrev pt : Line k := ⟨⟩

instance : Preadditive (Line k) where
  homGroup _ _ := inferInstanceAs (AddCommGroup k)
  add_comp _ _ _ f f' g := add_mul (f : k) f' g
  comp_add _ _ _ f g g' := mul_add (f : k) g g'

instance : Linear k (Line k) where
  homModule _ _ := inferInstanceAs (Module k k)
  smul_comp _ _ _ r f g := smul_mul_assoc r (f : k) (g : k)
  comp_smul _ _ _ f r g := mul_smul_comm r (f : k) (g : k)

/-- The tensor product of morphisms is the multiplication of scalars. -/
instance : MonoidalCategory (Line k) where
  tensorObj _ _ := pt
  whiskerLeft _ _ _ f := f
  whiskerRight f _ := f
  tensorHom f g := ((f : k) * (g : k) : k)
  tensorUnit := pt
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  tensorHom_def _ _ := rfl
  id_tensorHom_id _ _ := mul_one (1 : k)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := mul_mul_mul_comm (f₁ : k) f₂ g₁ g₂
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality f₁ f₂ f₃ :=
    show (((f₁ : k) * f₂) * f₃ * 1 : k) = 1 * (f₁ * (f₂ * f₃)) by ring
  leftUnitor_naturality f := show ((f : k) * 1 : k) = 1 * f by ring
  rightUnitor_naturality f := show ((f : k) * 1 : k) = 1 * f by ring
  pentagon _ _ _ _ := show ((1 : k) * (1 * 1) : k) = 1 * 1 by ring
  triangle _ _ := show ((1 : k) * 1 : k) = 1 by ring

instance : MonoidalPreadditive (Line k) where
  whiskerLeft_zero := rfl
  zero_whiskerRight := rfl
  whiskerLeft_add _ _ := rfl
  add_whiskerRight _ _ := rfl

instance : MonoidalLinear k (Line k) where
  whiskerLeft_smul _ _ _ _ _ := rfl
  smul_whiskerRight _ _ _ _ _ := rfl

/-- The braiding is the identity. -/
instance : BraidedCategory (Line k) where
  braiding _ _ := Iso.refl _
  braiding_naturality_right _ _ _ f := show ((f : k) * 1 : k) = 1 * f by ring
  braiding_naturality_left f _ := show ((f : k) * 1 : k) = 1 * f by ring
  hexagon_forward _ _ _ := rfl
  hexagon_reverse _ _ _ := rfl

/-- The automorphism of the identity functor of the one-object category given by a unit. -/
def twist (t : kˣ) : 𝟭 (Line k) ≅ 𝟭 (Line k) :=
  NatIso.ofComponents
    (fun _ => ⟨(t : k), ((t⁻¹ : kˣ) : k), t.mul_inv, t.inv_mul⟩)
    (fun f => mul_comm (f : k) (t : k))

/-- A linear presheaf on the one-object category sends the zero scalar to zero. -/
theorem map_zero (F : LeftModule k (Line k)) :
    F.obj.map (Quiver.Hom.op (0 : (pt : Line k) ⟶ pt)) = 0 := by
  have h := F.property (1 : k) (0 : (pt : Line k) ⟶ pt) 0
  simp only [one_smul, add_zero] at h
  exact left_eq_add.mp h

/-- On a linear presheaf on the one-object category every scalar acts by multiplication. -/
theorem map_eq_smul (F : LeftModule k (Line k)) {X Y : (Line k)ᵒᵖ} (f : X ⟶ Y) :
    F.obj.map f = (f.unop : k) • 𝟙 (F.obj.obj (op pt)) := by
  have h := F.property (f.unop : k) (𝟙 (pt : Line k)) 0
  have e : (f.unop : k) • 𝟙 (pt : Line k) + 0 = f.unop := by
    change (f.unop : k) * 1 + 0 = f.unop
    rw [mul_one, add_zero]
  rw [e, map_zero, add_zero] at h
  rw [show f = f.unop.op from rfl, h]
  congr 1
  exact F.obj.map_id _

variable (k)

/-- The value of a presheaf at the object. -/
def ev : LeftModule k (Line k) ⥤ ModuleCat.{w} k where
  obj F := F.obj.obj (op pt)
  map f := f.hom.app (op pt)

instance : (ev k).Faithful where
  map_injective h := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ => h))

/-- The presheaf with a given value, on which the scalars act by multiplication. -/
def const : ModuleCat.{w} k ⥤ LeftModule k (Line k) where
  obj M :=
    ⟨{  obj := fun _ => M
        map := fun f => (f.unop : k) • 𝟙 M
        map_id := fun _ => one_smul k (𝟙 M)
        map_comp := fun f g => by
          rw [Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul, mul_comm]
          rfl }, fun _ _ r f g => by
      change ((r • f + g : k)) • 𝟙 M = r • ((f : k) • 𝟙 M) + (g : k) • 𝟙 M
      rw [add_smul, smul_assoc]⟩
  map φ := ObjectProperty.homMk
    { app := fun _ => φ
      naturality := fun _ _ f => by
        change ((f.unop : k) • 𝟙 _) ≫ φ = φ ≫ ((f.unop : k) • 𝟙 _)
        rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id] }

/-- A presheaf on the one-object category is the presheaf given by its value. -/
def constEvIso (F : LeftModule k (Line k)) : (const k).obj ((ev k).obj F) ≅ F :=
  ObjectProperty.isoMk _ (NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
    change ((f.unop : k) • 𝟙 _) ≫ 𝟙 _ = 𝟙 _ ≫ F.obj.map f
    rw [Category.comp_id, Category.id_comp, map_eq_smul]
    rfl)

/-- The presheaves on the one-object category are the modules. -/
def equivalence : ModuleCat.{w} k ≌ LeftModule k (Line k) where
  functor := const k
  inverse := ev k
  unitIso := NatIso.ofComponents (fun _ => Iso.refl _)
  counitIso := NatIso.ofComponents (constEvIso k) fun {F G} φ =>
    ObjectProperty.hom_ext _ (NatTrans.ext (funext fun X =>
      (Category.comp_id _).trans (Category.id_comp _).symm))
  functor_unitIso_comp M := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun X =>
    Category.comp_id _))

instance : (ev k).IsEquivalence := (equivalence k).isEquivalence_inverse

instance : (const k).IsEquivalence := (equivalence k).isEquivalence_functor

instance : HasColimits (LeftModule k (Line k)) := Adjunction.has_colimits_of_equivalence (ev k)

/-- The tensor product of presheaves on the one-object category: the tensor product of their
values, with its unit and its structure isomorphisms. -/
instance monoidalCategoryStruct : MonoidalCategoryStruct (LeftModule k (Line k)) where
  tensorObj F G := (const k).obj ((ev k).obj F ⊗ (ev k).obj G)
  whiskerLeft F _ _ f := (const k).map ((ev k).obj F ◁ (ev k).map f)
  whiskerRight f G := (const k).map ((ev k).map f ▷ (ev k).obj G)
  tensorHom f g := (const k).map ((ev k).map f ⊗ₘ (ev k).map g)
  tensorUnit := (const k).obj (𝟙_ (ModuleCat.{w} k))
  associator F G H := (const k).mapIso (α_ ((ev k).obj F) ((ev k).obj G) ((ev k).obj H))
  leftUnitor F := (const k).mapIso (λ_ ((ev k).obj F)) ≪≫ constEvIso k F
  rightUnitor F := (const k).mapIso (ρ_ ((ev k).obj F)) ≪≫ constEvIso k F

/-- The value at the object carries the tensor product of presheaves to that of modules. -/
def inducingFunctorData : Monoidal.InducingFunctorData (ev k) where
  μIso _ _ := Iso.refl _
  εIso := Iso.refl _
  whiskerLeft_eq F _ _ f := by
    have h : (ev k).obj F ◁ (ev k).map f = 𝟙 _ ≫ ((ev k).obj F ◁ (ev k).map f) ≫ 𝟙 _ := by simp
    exact h
  whiskerRight_eq f G := by
    have h : (ev k).map f ▷ (ev k).obj G = 𝟙 _ ≫ ((ev k).map f ▷ (ev k).obj G) ≫ 𝟙 _ := by simp
    exact h
  tensorHom_eq f g := by
    have h : (ev k).map f ⊗ₘ (ev k).map g = 𝟙 _ ≫ ((ev k).map f ⊗ₘ (ev k).map g) ≫ 𝟙 _ := by
      simp
    exact h
  associator_eq F G H := by
    have h : (α_ ((ev k).obj F) ((ev k).obj G) ((ev k).obj H)).hom =
        (𝟙 _ ≫ (𝟙 _ ⊗ₘ 𝟙 _)) ≫ (α_ ((ev k).obj F) ((ev k).obj G) ((ev k).obj H)).hom ≫
          ((𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _) := by simp
    exact h
  leftUnitor_eq F := by
    have h : (λ_ ((ev k).obj F)).hom ≫ 𝟙 _ =
        (𝟙 _ ≫ (𝟙 _ ⊗ₘ 𝟙 _)) ≫ (λ_ ((ev k).obj F)).hom := by simp
    exact h
  rightUnitor_eq F := by
    have h : (ρ_ ((ev k).obj F)).hom ≫ 𝟙 _ =
        (𝟙 _ ≫ (𝟙 _ ⊗ₘ 𝟙 _)) ≫ (ρ_ ((ev k).obj F)).hom := by simp
    exact h

/-- The presheaves on the one-object category with the tensor product of their values. -/
instance monoidalCategory : MonoidalCategory (LeftModule k (Line k)) :=
  Monoidal.induced (ev k) (inducingFunctorData k)

instance : (ev k).Monoidal := Monoidal.fromInducedMonoidal (ev k) (inducingFunctorData k)

/-- The braiding of the presheaves on the one-object category: the exchange of the factors of
the tensor product of their values. -/
instance braidedCategory : BraidedCategory (LeftModule k (Line k)) :=
  .ofFaithful (ev k) (fun F G => (const k).mapIso (β_ ((ev k).obj F) ((ev k).obj G)))
    (fun F G => by
      change 𝟙 ((ev k).obj F ⊗ (ev k).obj G) ≫ (β_ ((ev k).obj F) ((ev k).obj G)).hom =
        (β_ ((ev k).obj F) ((ev k).obj G)).hom ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id])

theorem preservesColimits_tensorLeft (F : LeftModule k (Line k)) :
    PreservesColimitsOfSize.{w, w} (tensorLeft F) :=
  inferInstanceAs (PreservesColimitsOfSize.{w, w}
    (ev k ⋙ tensorLeft ((ev k).obj F) ⋙ const k))

theorem preservesColimits_tensorRight (F : LeftModule k (Line k)) :
    PreservesColimitsOfSize.{w, w} (tensorRight F) :=
  haveI : PreservesColimitsOfSize.{w, w} (tensorRight ((ev k).obj F)) :=
    preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight ((ev k).obj F))
  inferInstanceAs (PreservesColimitsOfSize.{w, w}
    (ev k ⋙ tensorRight ((ev k).obj F) ⋙ const k))

variable {k} in
/-- Tensoring with a presheaf on the one-object category need not preserve limits: for a scalar
`a` that is neither a zero divisor nor a unit, the tensor product with `k / a` sends the
injective multiplication by `a` on `k` to the zero map of a non-zero module. -/
theorem not_preservesLimits_tensorLeft {a : k} (ha : a ∈ nonZeroDivisors k) (hu : ¬ IsUnit a) :
    ¬ ∀ F : LeftModule k (Line k), PreservesLimitsOfSize.{w, w} (tensorLeft F) := by
  intro h
  let M : ModuleCat.{w} k := ModuleCat.of k (k ⧸ Ideal.span {a})
  let N : ModuleCat.{w} k := 𝟙_ (ModuleCat.{w} k)
  let φ : N ⟶ N := a • 𝟙 N
  have : Mono φ := by
    rw [ModuleCat.mono_iff_injective]
    intro x y hxy
    change a * (x : k) = a * (y : k) at hxy
    exact (mul_cancel_left_mem_nonZeroDivisors ha).mp hxy
  have := h ((const k).obj M)
  have hm : Mono ((tensorLeft ((const k).obj M)).map ((const k).map φ)) :=
    preserves_mono_of_preservesLimit _ _
  have hM : a • 𝟙 M = 0 := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective (x : k ⧸ Ideal.span {a})
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self a))
  have h0 : M ◁ φ = 0 := by
    have h5 : M ◁ φ = (a • 𝟙 M) ▷ N := by
      rw [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
        MonoidalCategory.whiskerLeft_id, id_whiskerRight]
    rw [h5, hM, MonoidalPreadditive.zero_whiskerRight]
  have hz : (tensorLeft ((const k).obj M)).map ((const k).map φ) = 0 := by
    change (const k).map (M ◁ φ) = 0
    rw [h0]
    rfl
  have h1 : 𝟙 ((const k).obj M ⊗ (const k).obj N) = 0 := by
    rw [← cancel_mono ((tensorLeft ((const k).obj M)).map ((const k).map φ)), hz]
    simp
  have h2 : 𝟙 (M ⊗ N) = 0 := congrArg (fun f => (ev k).map f) h1
  have h3 : 𝟙 M = 0 := by
    have h6 : (ρ_ M).inv ≫ 𝟙 (M ⊗ N) ≫ (ρ_ M).hom = 𝟙 M := by
      rw [Category.id_comp, Iso.inv_hom_id]
    rw [← h6, h2, zero_comp, comp_zero]
  have h4 : (Ideal.Quotient.mk (Ideal.span {a}) 1 : k ⧸ Ideal.span {a}) = 0 :=
    congrArg (fun f : M ⟶ M => f.hom (Ideal.Quotient.mk (Ideal.span {a}) 1)) h3
  exact hu (Ideal.span_singleton_eq_top.mp
    ((Ideal.eq_top_iff_one _).mpr (Ideal.Quotient.eq_zero_iff_mem.mp h4)))

theorem smul_id_comp {M N : ModuleCat.{w} k} (a : k) (φ : M ⟶ N) :
    (a • 𝟙 M) ≫ φ = φ ≫ (a • 𝟙 N) := by
  rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]

theorem map_whiskerRight_comp (F G : LeftModule k (Line k)) {x x' y y' : (Line k)ᵒᵖ}
    (f : x ⟶ x') (g : y ⟶ y') :
    F.obj.map f ▷ G.obj.obj y ≫ F.obj.obj x' ◁ G.obj.map g =
      ((f.unop : k) * (g.unop : k)) • 𝟙 (F.obj.obj (op pt) ⊗ G.obj.obj (op pt)) := by
  obtain ⟨⟨⟩⟩ := x
  obtain ⟨⟨⟩⟩ := x'
  obtain ⟨⟨⟩⟩ := y
  obtain ⟨⟨⟩⟩ := y'
  rw [map_eq_smul F f, map_eq_smul G g, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, id_whiskerRight, whiskerLeft_id, Linear.smul_comp,
    Linear.comp_smul, Category.comp_id, smul_smul]

/-- The universal map of Day convolution over the one-object category: the identity of the
tensor product of the values. -/
def dayUnit (F G : LeftModule k (Line k)) :
    F.obj ⊠ G.obj ⟶ tensor (Line k)ᵒᵖ ⋙ (F ⊗ G).obj where
  app _ := 𝟙 ((ev k).obj F ⊗ (ev k).obj G)
  naturality x y f := by
    change (F.obj.map f.1 ▷ _ ≫ _ ◁ G.obj.map f.2) ≫ 𝟙 _ =
      𝟙 _ ≫ ((f.1.unop * f.2.unop : k) • 𝟙 ((ev k).obj F ⊗ (ev k).obj G))
    rw [Category.comp_id, Category.id_comp]
    exact map_whiskerRight_comp k F G f.1 f.2

theorem existsUnique_dayUnit_desc (F G H : LeftModule k (Line k))
    (α : F.obj ⊠ G.obj ⟶ tensor (Line k)ᵒᵖ ⋙ H.obj) :
    ∃! β : F ⊗ G ⟶ H, dayUnit k F G ≫ Functor.whiskerLeft (tensor (Line k)ᵒᵖ) β.hom = α := by
  refine ⟨ObjectProperty.homMk
    { app := fun _ => α.app (op pt, op pt)
      naturality := fun x y f => ?_ }, ?_, fun β hβ => ?_⟩
  · obtain ⟨⟨⟩⟩ := x
    obtain ⟨⟨⟩⟩ := y
    change ((f.unop : k) • 𝟙 ((ev k).obj F ⊗ (ev k).obj G)) ≫ α.app (op pt, op pt) =
      α.app (op pt, op pt) ≫ H.obj.map f
    rw [map_eq_smul H]
    exact smul_id_comp k _ _
  · refine NatTrans.ext (funext fun x => ?_)
    exact Category.id_comp _
  · refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun x => ?_))
    have h := congrArg (fun γ => γ.app (op pt, op pt)) hβ
    exact (Category.id_comp _).symm.trans h

/-- The tensor product of two presheaves on the one-object category is a Day convolution of
them. -/
def dayConvolution (F G : LeftModule k (Line k)) : DayConvolution k F G where
  obj := F ⊗ G
  unit := dayUnit k F G
  existsUnique_desc := existsUnique_dayUnit_desc k F G

theorem exists_dayConvolution (F G : LeftModule k (Line k)) :
    ∃ (d : DayConvolution k F G) (e : F ⊗ G ≅ d.obj),
      dayUnit k F G ≫ Functor.whiskerLeft (tensor (Line k)ᵒᵖ) e.hom.hom = d.unit :=
  ⟨dayConvolution k F G, Iso.refl _,
    (congrArg _ (Functor.whiskerLeft_id' _)).trans (Category.comp_id _)⟩

/-- The value of the tensor product of two presheaves is the tensor product of their values. -/
theorem tensorObj_obj_obj (F G : LeftModule k (Line k)) (X : (Line k)ᵒᵖ) :
    (F ⊗ G).obj.obj X = F.obj.obj (op pt) ⊗ G.obj.obj (op pt) :=
  rfl

/-- The value of the unit presheaf is the module `k`. -/
theorem tensorUnit_obj_obj (X : (Line k)ᵒᵖ) :
    (𝟙_ (LeftModule k (Line k))).obj.obj X = 𝟙_ (ModuleCat.{w} k) :=
  rfl

theorem dayUnit_tensorHom {F F' G G' : LeftModule k (Line k)} (f : F ⟶ F') (g : G ⟶ G')
    (X Y : Line k) :
    (dayUnit k F G).app (op X, op Y) ≫ (f ⊗ₘ g).hom.app (op (X ⊗ Y)) =
      (f.hom.app (op X) ⊗ₘ g.hom.app (op Y)) ≫ (dayUnit k F' G').app (op X, op Y) :=
  (Category.id_comp _).trans (Category.comp_id _).symm

theorem dayUnit_associator (F G H : LeftModule k (Line k)) (X Y Z : Line k) :
    (dayUnit k F G).app (op X, op Y) ▷ H.obj.obj (op Z) ≫
        (dayUnit k (F ⊗ G) H).app (op (X ⊗ Y), op Z) ≫
        (α_ F G H).hom.hom.app (op ((X ⊗ Y) ⊗ Z)) =
      (α_ (F.obj.obj (op X)) (G.obj.obj (op Y)) (H.obj.obj (op Z))).hom ≫
        F.obj.obj (op X) ◁ (dayUnit k G H).app (op Y, op Z) ≫
        (dayUnit k F (G ⊗ H)).app (op X, op (Y ⊗ Z)) ≫
        (F ⊗ G ⊗ H).obj.map (α_ X Y Z).hom.op := by
  have h : 𝟙 ((ev k).obj F ⊗ (ev k).obj G) ▷ (ev k).obj H ≫ 𝟙 _ ≫
      (α_ ((ev k).obj F) ((ev k).obj G) ((ev k).obj H)).hom =
      (α_ ((ev k).obj F) ((ev k).obj G) ((ev k).obj H)).hom ≫ (ev k).obj F ◁ 𝟙 _ ≫ 𝟙 _ ≫
        ((1 : k) • 𝟙 ((ev k).obj F ⊗ (ev k).obj G ⊗ (ev k).obj H)) := by
    simp
  exact h

theorem dayUnit_braiding (F G : LeftModule k (Line k)) (X Y : Line k) :
    (dayUnit k F G).app (op X, op Y) ≫ (β_ F G).hom.hom.app (op (X ⊗ Y)) =
      (β_ (F.obj.obj (op X)) (G.obj.obj (op Y))).hom ≫ (dayUnit k G F).app (op Y, op X) ≫
        (G ⊗ F).obj.map (β_ X Y).hom.op := by
  have h : 𝟙 ((ev k).obj F ⊗ (ev k).obj G) ≫ (β_ ((ev k).obj F) ((ev k).obj G)).hom =
      (β_ ((ev k).obj F) ((ev k).obj G)).hom ≫ 𝟙 _ ≫
        ((1 : k) • 𝟙 ((ev k).obj G ⊗ (ev k).obj F)) := by
    simp
  exact h

/-- The universal element of the unit of Day convolution over the one-object category: the
scalar one. -/
def dayUnitElement :
    𝟙_ (ModuleCat.{w} k) ⟶ (𝟙_ (LeftModule k (Line k))).obj.obj (op (𝟙_ (Line k))) :=
  𝟙 _

theorem existsUnique_dayUnitElement_desc (H : LeftModule k (Line k))
    (v : 𝟙_ (ModuleCat.{w} k) ⟶ H.obj.obj (op (𝟙_ (Line k)))) :
    ∃! β : 𝟙_ (LeftModule k (Line k)) ⟶ H,
      dayUnitElement k ≫ β.hom.app (op (𝟙_ (Line k))) = v := by
  refine ⟨ObjectProperty.homMk
    { app := fun _ => v
      naturality := fun x y f => ?_ }, Category.id_comp _, fun β hβ => ?_⟩
  · obtain ⟨⟨⟩⟩ := x
    obtain ⟨⟨⟩⟩ := y
    change ((f.unop : k) • 𝟙 (𝟙_ (ModuleCat.{w} k))) ≫ v = v ≫ H.obj.map f
    rw [map_eq_smul H]
    exact smul_id_comp k _ _
  · refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun x => ?_))
    exact (Category.id_comp _).symm.trans hβ

theorem dayUnit_leftUnitor (F : LeftModule k (Line k)) (X : Line k) :
    dayUnitElement k ▷ F.obj.obj (op X) ≫
        (dayUnit k (𝟙_ (LeftModule k (Line k))) F).app (op (𝟙_ (Line k)), op X) ≫
        (λ_ F).hom.hom.app (op (𝟙_ (Line k) ⊗ X)) =
      (λ_ (F.obj.obj (op X))).hom ≫ F.obj.map (λ_ X).hom.op := by
  have h : 𝟙 (𝟙_ (ModuleCat.{w} k)) ▷ (ev k).obj F ≫ 𝟙 _ ≫ (λ_ ((ev k).obj F)).hom ≫ 𝟙 _ =
      (λ_ ((ev k).obj F)).hom ≫ F.obj.map (𝟙 (op pt)) := by
    simp only [id_whiskerRight, Category.id_comp, Category.comp_id,
      CategoryTheory.Functor.map_id]
    exact (Category.comp_id _).symm
  exact h

theorem dayUnit_rightUnitor (F : LeftModule k (Line k)) (X : Line k) :
    F.obj.obj (op X) ◁ dayUnitElement k ≫
        (dayUnit k F (𝟙_ (LeftModule k (Line k)))).app (op X, op (𝟙_ (Line k))) ≫
        (ρ_ F).hom.hom.app (op (X ⊗ 𝟙_ (Line k))) =
      (ρ_ (F.obj.obj (op X))).hom ≫ F.obj.map (ρ_ X).hom.op := by
  have h : (ev k).obj F ◁ 𝟙 (𝟙_ (ModuleCat.{w} k)) ≫ 𝟙 _ ≫ (ρ_ ((ev k).obj F)).hom ≫ 𝟙 _ =
      (ρ_ ((ev k).obj F)).hom ≫ F.obj.map (𝟙 (op pt)) := by
    simp only [whiskerLeft_id, Category.id_comp, Category.comp_id,
      CategoryTheory.Functor.map_id]
    exact (Category.comp_id _).symm
  exact h

/-- A scalar acts on the representable presheaf on the one-object category, whose value is the
module `k`, by multiplication. -/
theorem yonedaModule_map_hom_app {X Y : Line k} (f : X ⟶ Y) (Z : (Line k)ᵒᵖ) :
    ((yonedaModule k (Line k)).map f).hom.app Z = (f : k) • 𝟙 (𝟙_ (ModuleCat.{w} k)) :=
  ModuleCat.hom_ext (LinearMap.ext fun g : k => mul_comm g (f : k))

theorem yonedaModule_obj_map (X : Line k) {Z Z' : (Line k)ᵒᵖ} (f : Z ⟶ Z') :
    ((yonedaModule k (Line k)).obj X).obj.map f = (f.unop : k) • 𝟙 (𝟙_ (ModuleCat.{w} k)) :=
  ModuleCat.hom_ext (LinearMap.ext fun _ : k => rfl)

/-- The unit of the presheaves on the one-object category is the representable presheaf. -/
def yonedaUnitIso :
    𝟙_ (LeftModule k (Line k)) ≅ (yonedaModule k (Line k)).obj (𝟙_ (Line k)) :=
  ObjectProperty.isoMk _ (NatIso.ofComponents (fun _ => Iso.refl (𝟙_ (ModuleCat.{w} k)))
    fun {Z Z'} f => by
      have h : ((f.unop : k) • 𝟙 (𝟙_ (ModuleCat.{w} k))) ≫ 𝟙 _ =
          𝟙 _ ≫ ((f.unop : k) • 𝟙 (𝟙_ (ModuleCat.{w} k))) := by
        rw [Category.comp_id, Category.id_comp]
      rw [yonedaModule_obj_map]
      exact h)

/-- The tensor product of two copies of the representable presheaf on the one-object category
is the representable presheaf, by the multiplication of scalars. -/
def yonedaTensorIso (X Y : Line k) :
    (yonedaModule k (Line k)).obj X ⊗ (yonedaModule k (Line k)).obj Y ≅
      (yonedaModule k (Line k)).obj (X ⊗ Y) :=
  ObjectProperty.isoMk _ (NatIso.ofComponents (fun _ => λ_ (𝟙_ (ModuleCat.{w} k)))
    fun {Z Z'} f => by
      rw [yonedaModule_obj_map]
      exact smul_id_comp k _ _)

/-- The Yoneda embedding of the one-object category is monoidal. -/
def yonedaCoreMonoidal : (yonedaModule k (Line k)).CoreMonoidal where
  εIso := yonedaUnitIso k
  μIso := yonedaTensorIso k
  μIso_hom_natural_left {X Y} f X' := by
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun Z => ?_))
    have h : ((f : k) • 𝟙 (𝟙_ (ModuleCat.{w} k))) ▷ 𝟙_ (ModuleCat.{w} k) ≫
        (λ_ (𝟙_ (ModuleCat.{w} k))).hom =
        (λ_ (𝟙_ (ModuleCat.{w} k))).hom ≫ ((f : k) • 𝟙 (𝟙_ (ModuleCat.{w} k))) := by
      rw [MonoidalLinear.smul_whiskerRight, id_whiskerRight]
      exact smul_id_comp k _ _
    rw [← yonedaModule_map_hom_app k f (op pt)] at h
    exact h
  μIso_hom_natural_right {X Y} X' f := by
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun Z => ?_))
    have h : 𝟙_ (ModuleCat.{w} k) ◁ ((f : k) • 𝟙 (𝟙_ (ModuleCat.{w} k))) ≫
        (λ_ (𝟙_ (ModuleCat.{w} k))).hom =
        (λ_ (𝟙_ (ModuleCat.{w} k))).hom ≫ ((f : k) • 𝟙 (𝟙_ (ModuleCat.{w} k))) := by
      rw [MonoidalLinear.whiskerLeft_smul, whiskerLeft_id]
      exact smul_id_comp k _ _
    rw [← yonedaModule_map_hom_app k f (op pt)] at h
    exact h
  associativity X Y Z := by
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun W => ?_))
    have h : ∀ φ : 𝟙_ (ModuleCat.{w} k) ⟶ 𝟙_ (ModuleCat.{w} k), φ = (1 : k) • 𝟙 _ →
        (λ_ (𝟙_ (ModuleCat.{w} k))).hom ▷ 𝟙_ (ModuleCat.{w} k) ≫
          (λ_ (𝟙_ (ModuleCat.{w} k))).hom ≫ φ =
        (α_ (𝟙_ (ModuleCat.{w} k)) (𝟙_ (ModuleCat.{w} k)) (𝟙_ (ModuleCat.{w} k))).hom ≫
          𝟙_ (ModuleCat.{w} k) ◁ (λ_ (𝟙_ (ModuleCat.{w} k))).hom ≫
          (λ_ (𝟙_ (ModuleCat.{w} k))).hom := by
      rintro φ rfl
      rw [one_smul, Category.comp_id, ← Category.assoc (α_ _ _ _).hom, triangle, unitors_equal]
    exact h _ (yonedaModule_map_hom_app k (α_ X Y Z).hom W)
  left_unitality X := by
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun W => ?_))
    have h : ∀ φ : 𝟙_ (ModuleCat.{w} k) ⟶ 𝟙_ (ModuleCat.{w} k), φ = (1 : k) • 𝟙 _ →
        (λ_ (𝟙_ (ModuleCat.{w} k))).hom ≫ 𝟙 _ =
        𝟙 (𝟙_ (ModuleCat.{w} k)) ▷ 𝟙_ (ModuleCat.{w} k) ≫ (λ_ (𝟙_ (ModuleCat.{w} k))).hom ≫
          φ := by
      rintro φ rfl
      rw [one_smul, id_whiskerRight, Category.id_comp]
    exact h _ (yonedaModule_map_hom_app k (λ_ X).hom W)
  right_unitality X := by
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun W => ?_))
    have h : ∀ φ : 𝟙_ (ModuleCat.{w} k) ⟶ 𝟙_ (ModuleCat.{w} k), φ = (1 : k) • 𝟙 _ →
        (ρ_ (𝟙_ (ModuleCat.{w} k))).hom ≫ 𝟙 _ =
        𝟙_ (ModuleCat.{w} k) ◁ 𝟙 (𝟙_ (ModuleCat.{w} k)) ≫ (λ_ (𝟙_ (ModuleCat.{w} k))).hom ≫
          φ := by
      rintro φ rfl
      rw [one_smul, whiskerLeft_id, Category.id_comp, unitors_equal]
    exact h _ (yonedaModule_map_hom_app k (ρ_ X).hom W)

/-- The Yoneda embedding of the one-object category is a braided monoidal functor. -/
theorem nonempty_braided_yonedaModule : Nonempty (yonedaModule k (Line k)).Braided :=
  letI := (yonedaCoreMonoidal k).toMonoidal
  ⟨{ braided := fun X Y => by
      refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun W => ?_))
      have h : ∀ φ : 𝟙_ (ModuleCat.{w} k) ⟶ 𝟙_ (ModuleCat.{w} k), φ = (1 : k) • 𝟙 _ →
          (λ_ (𝟙_ (ModuleCat.{w} k))).hom ≫ φ =
          (β_ (𝟙_ (ModuleCat.{w} k)) (𝟙_ (ModuleCat.{w} k))).hom ≫
            (λ_ (𝟙_ (ModuleCat.{w} k))).hom := by
        rintro φ rfl
        rw [one_smul, Category.comp_id, braiding_leftUnitor, unitors_equal]
      exact h _ (yonedaModule_map_hom_app k (β_ X Y).hom W) }⟩

variable {k}

/-- The image on the presheaves of the automorphism given by a unit `t` is the multiplication by
`t` on the value of every presheaf. -/
theorem presheafTwist_twist_hom_app_hom_app (t : kˣ) (F : LeftModule k (Line k))
    (X : (Line k)ᵒᵖ) :
    ((presheafTwist k (twist t)).hom.app F).hom.app X = (t : k) • 𝟙 (F.obj.obj (op pt)) :=
  map_eq_smul F _

end Line

end CategoryTheory.Linear
