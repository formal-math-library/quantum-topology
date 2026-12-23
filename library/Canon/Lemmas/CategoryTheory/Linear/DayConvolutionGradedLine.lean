/-
The braided monoidal category of linear presheaves on the graded lines: the graded modules with
the exchange of factors twisted by `q ^ (a * b)`, with the maps and laws of Day convolution.
-/
import Canon.CategoryTheory.Linear.FreeCocompletion
import Canon.Lemmas.CategoryTheory.Linear.DayConvolutionExtension
import Canon.Lemmas.CategoryTheory.Linear.GradedLine
import Canon.Lemmas.CategoryTheory.Linear.GradedModuleBraiding
import Canon.Lemmas.CategoryTheory.Linear.GradedModuleColimits
import Mathlib.CategoryTheory.Monoidal.Transport

/-!
# Day convolution over the graded lines

Let `k` be a commutative ring and `q` a unit of `k`. A `k`-linear presheaf on the category
`GradedLine q` of graded lines is a graded module, the family of its values at the lines, on
which a morphism of lines acts by its scalar. The tensor product of graded modules
`(V ⊗ W)ₙ = ⨁_{i + j = n} Vᵢ ⊗ Wⱼ`, with the exchange of factors multiplied by `q ^ (i * j)` as
braiding, makes the presheaves a braided monoidal category, and it is Day convolution: the
universal map `F(a) ⊗ G(b) ⟶ (F ⊗ G)(a ⊗ b)` is the inclusion of the component of degrees `a`
and `b`, and the associator and the braiding are induced by those of the graded lines.

## Main definitions

* `CategoryTheory.Linear.GradedLine.act`: the action of a scalar between two components of a
  graded module.
* `CategoryTheory.Linear.GradedLine.equivalence`: the presheaves on the graded lines are the
  graded modules.
* `CategoryTheory.Linear.GradedLine.braidedCategory`: the braided monoidal structure on the
  presheaves given by the tensor product of graded modules and the twisted exchange.
* `CategoryTheory.Linear.GradedLine.dayUnit`, `CategoryTheory.Linear.GradedLine.dayDesc`: the
  universal map of the tensor product and the morphism that a natural family induces.

## Main results

* `CategoryTheory.Linear.GradedLine.exists_dayConvolution`: the tensor product of two presheaves
  is a Day convolution of them, with universal map `dayUnit`.
* `CategoryTheory.Linear.GradedLine.dayUnit_tensorHom`, `dayUnit_associator`,
  `dayUnit_braiding`: the tensor product of morphisms, the associator and the braiding are those
  of Day convolution; the braiding carries the scalar `q ^ (a * b)` of the graded lines.
* `CategoryTheory.Linear.GradedLine.preservesColimits_tensorLeft`,
  `preservesColimits_tensorRight`: the tensor product preserves small colimits in each variable.
* `CategoryTheory.Linear.GradedLine.hom_ext_dayUnit`, `hom_ext_dayUnit₃`: morphisms out of a
  tensor product of two or three presheaves are determined on the images of the universal maps.
-/

universe w

namespace CategoryTheory.Linear.GradedLine

open Opposite MonoidalCategory Limits GradedObject.Monoidal
open scoped ExternalProduct

variable {k : Type w} [CommRing k]

section Act

variable (V W : GradedObject ℤ (ModuleCat.{w} k))

/-- The action of a scalar from the component of degree `m` of a graded module to the component
of degree `n`: the multiplication when `m = n`, and zero otherwise. -/
def act (c : k) (m n : ℤ) : V m ⟶ V n :=
  if h : m = n then c • eqToHom (congrArg V h) else 0

/-- Within one degree a scalar acts by multiplication. -/
theorem act_self (c : k) (n : ℤ) : act V c n n = c • 𝟙 (V n) := by
  simp [act]

/-- Between different degrees every scalar acts by zero. -/
theorem act_of_ne (c : k) {m n : ℤ} (h : m ≠ n) : act V c m n = 0 :=
  dif_neg h

/-- The scalar zero acts by zero. -/
theorem act_zero (m n : ℤ) : act V 0 m n = 0 := by
  unfold act
  split_ifs <;> simp

/-- The actions of two scalars compose to the action of their product, when the first scalar
vanishes between different degrees. -/
theorem act_comp (c d : k) (m n p : ℤ) (hc : m ≠ n → c = 0) :
    act V c m n ≫ act V d n p = act V (c * d) m p := by
  by_cases hmn : m = n
  · subst hmn
    by_cases hmp : m = p
    · subst hmp
      rw [act_self, act_self, act_self, Linear.smul_comp, Linear.comp_smul, Category.comp_id,
        smul_smul]
    · rw [act_of_ne V d hmp, act_of_ne V _ hmp, Limits.comp_zero]
  · rw [hc hmn, zero_mul, act_zero, act_zero, Limits.zero_comp]

variable {V W} in
/-- A morphism of graded modules commutes with the action of a scalar. -/
theorem act_naturality (φ : V ⟶ W) (c : k) (m n : ℤ) :
    act V c m n ≫ φ n = φ m ≫ act W c m n := by
  by_cases h : m = n
  · subst h
    rw [act_self, act_self, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
      Category.comp_id]
  · rw [act_of_ne V c h, act_of_ne W c h, Limits.zero_comp, Limits.comp_zero]

/-- The action is linear in the scalar. -/
theorem act_smul_add (r c d : k) (m n : ℤ) :
    act V (r • c + d) m n = r • act V c m n + act V d m n := by
  unfold act
  split_ifs
  · rw [add_smul, smul_assoc]
  · rw [smul_zero, add_zero]

end Act

variable (q : kˣ)

/-- The graded module of the values of a presheaf on the graded lines. -/
def ev : LeftModule k (GradedLine q) ⥤ GradedObject ℤ (ModuleCat.{w} k) where
  obj F := fun n => F.obj.obj (op ⟨n⟩)
  map f := fun n => f.hom.app (op ⟨n⟩)

instance : (ev q).Faithful where
  map_injective h := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun a => congrFun h a.unop.deg))

/-- The presheaf on the graded lines with given values, on which the scalars act by
multiplication. -/
def const : GradedObject ℤ (ModuleCat.{w} k) ⥤ LeftModule k (GradedLine q) where
  obj V :=
    ⟨{  obj := fun a => V a.unop.deg
        map := fun {a b} f => act V (scalar f.unop) a.unop.deg b.unop.deg
        map_id := fun a => (act_self V 1 a.unop.deg).trans (one_smul k _)
        map_comp := fun {a b c} f g => by
          rw [act_comp V _ _ _ _ _ fun h => scalar_eq_zero f.unop (Ne.symm h)]
          exact congrArg (fun r => act V r _ _) (mul_comm _ _) }, fun a b r f g =>
      act_smul_add V r (scalar f) (scalar g) b.deg a.deg⟩
  map φ := ObjectProperty.homMk
    { app := fun a => φ a.unop.deg
      naturality := fun a b f => act_naturality φ _ _ _ }

variable {q} in
/-- On a linear presheaf on the graded lines a morphism acts by its scalar. -/
theorem map_eq_act (F : LeftModule k (GradedLine q)) {a b : (GradedLine q)ᵒᵖ} (f : a ⟶ b) :
    F.obj.map f = act ((ev q).obj F) (scalar f.unop) a.unop.deg b.unop.deg := by
  by_cases h : a.unop.deg = b.unop.deg
  · obtain ⟨⟨m⟩⟩ := a
    obtain ⟨⟨n⟩⟩ := b
    obtain rfl : m = n := h
    have e : f = (scalar f.unop • 𝟙 (⟨m⟩ : GradedLine q)).op :=
      Quiver.Hom.unop_inj (hom_ext (mul_one _).symm)
    rw [act_self]
    conv_lhs => rw [e]
    rw [LeftModule.map_smul_op]
    congr 1
    exact F.obj.map_id _
  · have e : f = (0 : b.unop ⟶ a.unop).op :=
      Quiver.Hom.unop_inj (hom_ext (scalar_eq_zero f.unop (Ne.symm h)))
    rw [act_of_ne _ _ h, e]
    exact LeftModule.map_zero_op F _ _

/-- A presheaf on the graded lines is the presheaf given by its values. -/
def constEvIso (F : LeftModule k (GradedLine q)) : (const q).obj ((ev q).obj F) ≅ F :=
  ObjectProperty.isoMk _ (NatIso.ofComponents (fun _ => Iso.refl _) fun {a b} f => by
    change act ((ev q).obj F) (scalar f.unop) a.unop.deg b.unop.deg ≫ 𝟙 _ = 𝟙 _ ≫ F.obj.map f
    rw [Category.comp_id, Category.id_comp, map_eq_act])

/-- The presheaves on the graded lines are the graded modules. -/
def equivalence : GradedObject ℤ (ModuleCat.{w} k) ≌ LeftModule k (GradedLine q) where
  functor := const q
  inverse := ev q
  unitIso := NatIso.ofComponents (fun _ => Iso.refl _)
  counitIso := NatIso.ofComponents (constEvIso q) fun {F G} φ =>
    ObjectProperty.hom_ext _ (NatTrans.ext (funext fun X =>
      (Category.comp_id _).trans (Category.id_comp _).symm))
  functor_unitIso_comp M := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun X =>
    Category.comp_id _))

instance : (ev q).IsEquivalence := (equivalence q).isEquivalence_inverse

instance : (const q).IsEquivalence := (equivalence q).isEquivalence_functor

/-- The tensor product of presheaves on the graded lines: the tensor product of their graded
modules of values, with its unit and its structure isomorphisms. -/
noncomputable instance monoidalCategoryStruct :
    MonoidalCategoryStruct (LeftModule k (GradedLine q)) where
  tensorObj F G := (const q).obj ((ev q).obj F ⊗ (ev q).obj G)
  whiskerLeft F _ _ f := (const q).map ((ev q).obj F ◁ (ev q).map f)
  whiskerRight f G := (const q).map ((ev q).map f ▷ (ev q).obj G)
  tensorHom f g := (const q).map ((ev q).map f ⊗ₘ (ev q).map g)
  tensorUnit := (const q).obj (𝟙_ (GradedObject ℤ (ModuleCat.{w} k)))
  associator F G H := (const q).mapIso (α_ ((ev q).obj F) ((ev q).obj G) ((ev q).obj H))
  leftUnitor F := (const q).mapIso (λ_ ((ev q).obj F)) ≪≫ constEvIso q F
  rightUnitor F := (const q).mapIso (ρ_ ((ev q).obj F)) ≪≫ constEvIso q F

/-- The values carry the tensor product of presheaves to that of graded modules. -/
noncomputable def inducingFunctorData : Monoidal.InducingFunctorData (ev q) where
  μIso _ _ := Iso.refl _
  εIso := Iso.refl _
  whiskerLeft_eq F _ _ f := by
    have h : (ev q).obj F ◁ (ev q).map f = 𝟙 _ ≫ ((ev q).obj F ◁ (ev q).map f) ≫ 𝟙 _ := by simp
    exact h
  whiskerRight_eq f G := by
    have h : (ev q).map f ▷ (ev q).obj G = 𝟙 _ ≫ ((ev q).map f ▷ (ev q).obj G) ≫ 𝟙 _ := by simp
    exact h
  tensorHom_eq f g := by
    have h : (ev q).map f ⊗ₘ (ev q).map g = 𝟙 _ ≫ ((ev q).map f ⊗ₘ (ev q).map g) ≫ 𝟙 _ := by
      simp
    exact h
  associator_eq F G H := by
    have h : (α_ ((ev q).obj F) ((ev q).obj G) ((ev q).obj H)).hom =
        (𝟙 _ ≫ (𝟙 _ ⊗ₘ 𝟙 _)) ≫ (α_ ((ev q).obj F) ((ev q).obj G) ((ev q).obj H)).hom ≫
          ((𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _) := by simp
    exact h
  leftUnitor_eq F := by
    have h : (λ_ ((ev q).obj F)).hom ≫ 𝟙 _ =
        (𝟙 _ ≫ (𝟙 _ ⊗ₘ 𝟙 _)) ≫ (λ_ ((ev q).obj F)).hom := by simp
    exact h
  rightUnitor_eq F := by
    have h : (ρ_ ((ev q).obj F)).hom ≫ 𝟙 _ =
        (𝟙 _ ≫ (𝟙 _ ⊗ₘ 𝟙 _)) ≫ (ρ_ ((ev q).obj F)).hom := by simp
    exact h

/-- The presheaves on the graded lines with the tensor product of their graded modules of
values. -/
noncomputable instance monoidalCategory : MonoidalCategory (LeftModule k (GradedLine q)) :=
  Monoidal.induced (ev q) (inducingFunctorData q)

noncomputable instance : (ev q).Monoidal :=
  Monoidal.fromInducedMonoidal (ev q) (inducingFunctorData q)

/-- The braiding of the presheaves on the graded lines: the exchange of the factors of the
tensor product of their graded modules of values, twisted by `q`. -/
noncomputable instance braidedCategory : BraidedCategory (LeftModule k (GradedLine q)) :=
  letI := GradedModule.braidedCategory q
  .ofFaithful (ev q)
    (fun F G => (const q).mapIso (GradedModule.braiding q ((ev q).obj F) ((ev q).obj G)))
    (fun F G => by
      change 𝟙 ((ev q).obj F ⊗ (ev q).obj G) ≫
          (GradedModule.braiding q ((ev q).obj F) ((ev q).obj G)).hom =
        (GradedModule.braiding q ((ev q).obj F) ((ev q).obj G)).hom ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id])

/-- Tensoring on the left with a presheaf on the graded lines preserves small colimits. -/
theorem preservesColimits_tensorLeft (F : LeftModule k (GradedLine q)) :
    PreservesColimitsOfSize.{w, w} (tensorLeft F) :=
  haveI := GradedModule.preservesColimits_tensorLeft ((ev q).obj F)
  inferInstanceAs (PreservesColimitsOfSize.{w, w}
    (ev q ⋙ tensorLeft ((ev q).obj F) ⋙ const q))

/-- Tensoring on the right with a presheaf on the graded lines preserves small colimits. -/
theorem preservesColimits_tensorRight (F : LeftModule k (GradedLine q)) :
    PreservesColimitsOfSize.{w, w} (tensorRight F) :=
  haveI := GradedModule.preservesColimits_tensorRight ((ev q).obj F)
  inferInstanceAs (PreservesColimitsOfSize.{w, w}
    (ev q ⋙ tensorRight ((ev q).obj F) ⋙ const q))

section DayUnit

variable (V W : GradedObject ℤ (ModuleCat.{w} k))

/-- A scalar acts on a component of the tensor product of two graded modules by
multiplication. -/
theorem ι_act (c : k) (i j n n' : ℤ) (h : i + j = n) (hn : n = n') :
    ιTensorObj V W i j n h ≫ act (V ⊗ W) c n n' = c • ιTensorObj V W i j n' (h.trans hn) := by
  subst hn
  rw [act_self, Linear.comp_smul]
  exact congrArg (c • ·) (Category.comp_id _)

/-- The actions of two scalars on the components of two graded modules give the action of
their product on the tensor product. -/
theorem act_whisker_ι (c d : k) (m m' n n' : ℤ) (hc : m ≠ m' → c = 0) (hd : n ≠ n' → d = 0) :
    (act V c m m' ▷ W n ≫ V m' ◁ act W d n n') ≫ ιTensorObj V W m' n' (m' + n') rfl =
      ιTensorObj V W m n (m + n) rfl ≫ act (V ⊗ W) (c * d) (m + n) (m' + n') := by
  by_cases hm : m = m'
  · subst hm
    by_cases hn : n = n'
    · subst hn
      rw [ι_act V W _ _ _ _ _ rfl rfl, act_self, act_self,
        MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, id_whiskerRight,
        MonoidalCategory.whiskerLeft_id, Linear.smul_comp, Linear.comp_smul, Category.comp_id,
        Linear.smul_comp, Linear.smul_comp, Category.id_comp, smul_smul]
    · rw [hd hn, mul_zero, act_zero, act_zero, Limits.comp_zero,
        MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero, Limits.zero_comp]
  · rw [hc hm, zero_mul, act_zero, act_zero, Limits.comp_zero,
      MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, Limits.zero_comp]

end DayUnit

/-- The universal map of Day convolution over the graded lines: the inclusion of the tensor
product of the values at two lines into the component of the sum of their degrees. -/
noncomputable def dayUnit (F G : LeftModule k (GradedLine q)) :
    F.obj ⊠ G.obj ⟶ tensor (GradedLine q)ᵒᵖ ⋙ (F ⊗ G).obj where
  app x := ιTensorObj ((ev q).obj F) ((ev q).obj G) x.1.unop.deg x.2.unop.deg
    (x.1.unop.deg + x.2.unop.deg) rfl
  naturality x y f := by
    have h := act_whisker_ι ((ev q).obj F) ((ev q).obj G) (scalar f.1.unop) (scalar f.2.unop)
      x.1.unop.deg y.1.unop.deg x.2.unop.deg y.2.unop.deg
      (fun h => scalar_eq_zero f.1.unop (Ne.symm h)) (fun h => scalar_eq_zero f.2.unop (Ne.symm h))
    rw [← map_eq_act F f.1, ← map_eq_act G f.2] at h
    exact h

/-- The universal map at the lines of degrees `i` and `j` is the inclusion of the component of
degrees `i` and `j` of the tensor product of graded modules. -/
theorem dayUnit_app (F G : LeftModule k (GradedLine q)) (i j : ℤ) :
    (dayUnit q F G).app (op ⟨i⟩, op ⟨j⟩) =
      ιTensorObj ((ev q).obj F) ((ev q).obj G) i j (i + j) rfl :=
  rfl

variable {q} in
/-- The morphism of graded modules out of the tensor product of the values of two presheaves
that a family of maps, natural in two lines, induces. -/
noncomputable def dayDescGraded {F G H : LeftModule k (GradedLine q)}
    (α : F.obj ⊠ G.obj ⟶ tensor (GradedLine q)ᵒᵖ ⋙ H.obj) :
    (ev q).obj F ⊗ (ev q).obj G ⟶ (ev q).obj H :=
  fun _ => tensorObjDesc (fun i j hij =>
    α.app (op ⟨i⟩, op ⟨j⟩) ≫ eqToHom (congrArg ((ev q).obj H) hij))

variable {q} in
/-- The morphism out of the tensor product of two presheaves on the graded lines that a family
of maps, natural in two lines, induces. -/
noncomputable def dayDesc {F G H : LeftModule k (GradedLine q)}
    (α : F.obj ⊠ G.obj ⟶ tensor (GradedLine q)ᵒᵖ ⋙ H.obj) : F ⊗ G ⟶ H :=
  (const q).map (dayDescGraded α) ≫ (constEvIso q H).hom

variable {q} in
/-- The induced morphism restricts along the universal map to the family that induces it. -/
theorem dayUnit_dayDesc {F G H : LeftModule k (GradedLine q)}
    (α : F.obj ⊠ G.obj ⟶ tensor (GradedLine q)ᵒᵖ ⋙ H.obj) :
    dayUnit q F G ≫ Functor.whiskerLeft (tensor (GradedLine q)ᵒᵖ) (dayDesc α).hom = α := by
  refine NatTrans.ext (funext fun x => ?_)
  obtain ⟨⟨⟨i⟩⟩, ⟨⟨j⟩⟩⟩ := x
  change ιTensorObj ((ev q).obj F) ((ev q).obj G) i j (i + j) rfl ≫
    (dayDescGraded α (i + j) ≫ 𝟙 _) = α.app (op ⟨i⟩, op ⟨j⟩)
  rw [Category.comp_id]
  exact (ι_tensorObjDesc _ _ _ _).trans (Category.comp_id _)

/-- The universal property of the tensor product of two presheaves on the graded lines: a
family of maps `F(a) ⊗ G(b) ⟶ H(a ⊗ b)`, natural in the two lines, factors uniquely through the
universal map. -/
theorem existsUnique_dayUnit_desc (F G H : LeftModule k (GradedLine q))
    (α : F.obj ⊠ G.obj ⟶ tensor (GradedLine q)ᵒᵖ ⋙ H.obj) :
    ∃! β : F ⊗ G ⟶ H,
      dayUnit q F G ≫ Functor.whiskerLeft (tensor (GradedLine q)ᵒᵖ) β.hom = α := by
  refine ⟨dayDesc α, dayUnit_dayDesc α, fun β hβ => ?_⟩
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun a => ?_))
  obtain ⟨⟨n⟩⟩ := a
  refine tensorObj_ext _ _ fun i j (hij : i + j = n) => ?_
  subst hij
  have h1 := congrArg (fun γ => γ.app (op ⟨i⟩, op ⟨j⟩)) hβ
  have h2 := congrArg (fun γ => γ.app (op ⟨i⟩, op ⟨j⟩)) (dayUnit_dayDesc α)
  exact h1.trans h2.symm

/-- The tensor product of two presheaves on the graded lines is a Day convolution of them. -/
noncomputable def dayConvolution (F G : LeftModule k (GradedLine q)) : DayConvolution k F G where
  obj := F ⊗ G
  unit := dayUnit q F G
  existsUnique_desc := existsUnique_dayUnit_desc q F G

/-- The tensor product of two presheaves on the graded lines, with the universal map
`dayUnit`, is a Day convolution of them. -/
theorem exists_dayConvolution (F G : LeftModule k (GradedLine q)) :
    ∃ (d : DayConvolution k F G) (e : F ⊗ G ≅ d.obj),
      dayUnit q F G ≫ Functor.whiskerLeft (tensor (GradedLine q)ᵒᵖ) e.hom.hom = d.unit :=
  ⟨dayConvolution q F G, Iso.refl _,
    (congrArg _ (Functor.whiskerLeft_id' _)).trans (Category.comp_id _)⟩

/-- The tensor product of two morphisms of presheaves on the graded lines is the morphism they
induce on the Day convolutions. -/
theorem dayUnit_tensorHom {F F' G G' : LeftModule k (GradedLine q)} (f : F ⟶ F') (g : G ⟶ G')
    (X Y : GradedLine q) :
    (dayUnit q F G).app (op X, op Y) ≫ (f ⊗ₘ g).hom.app (op (X ⊗ Y)) =
      (f.hom.app (op X) ⊗ₘ g.hom.app (op Y)) ≫ (dayUnit q F' G').app (op X, op Y) :=
  ι_tensorHom ((ev q).map f) ((ev q).map g) X.deg Y.deg (X.deg + Y.deg) rfl

/-- The associator of the presheaves on the graded lines is the one induced by the associator
of the graded lines. -/
theorem dayUnit_associator (F G H : LeftModule k (GradedLine q)) (X Y Z : GradedLine q) :
    (dayUnit q F G).app (op X, op Y) ▷ H.obj.obj (op Z) ≫
        (dayUnit q (F ⊗ G) H).app (op (X ⊗ Y), op Z) ≫
        (α_ F G H).hom.hom.app (op ((X ⊗ Y) ⊗ Z)) =
      (α_ (F.obj.obj (op X)) (G.obj.obj (op Y)) (H.obj.obj (op Z))).hom ≫
        F.obj.obj (op X) ◁ (dayUnit q G H).app (op Y, op Z) ≫
        (dayUnit q F (G ⊗ H)).app (op X, op (Y ⊗ Z)) ≫
        (F ⊗ G ⊗ H).obj.map (α_ X Y Z).hom.op := by
  obtain ⟨i⟩ := X
  obtain ⟨j⟩ := Y
  obtain ⟨l⟩ := Z
  have h1 := ιTensorObj₃'_associator_hom ((ev q).obj F) ((ev q).obj G) ((ev q).obj H) i j l
    (i + j + l) rfl
  rw [ιTensorObj₃'_eq _ _ _ i j l (i + j + l) rfl (i + j) rfl,
    ιTensorObj₃_eq _ _ _ i j l (i + j + l) rfl (j + l) rfl, Category.assoc] at h1
  have h2 := ι_act ((ev q).obj F) ((ev q).obj G ⊗ (ev q).obj H)
    (scalar (α_ (⟨i⟩ : GradedLine q) ⟨j⟩ ⟨l⟩).hom) i (j + l) (i + (j + l)) (i + j + l) rfl
    (add_assoc i j l).symm
  refine h1.trans ?_
  change _ = (α_ _ _ _).hom ≫ _ ◁ ιTensorObj ((ev q).obj G) ((ev q).obj H) j l (j + l) rfl ≫
    (ιTensorObj ((ev q).obj F) ((ev q).obj G ⊗ (ev q).obj H) i (j + l) (i + (j + l)) rfl ≫
      act ((ev q).obj F ⊗ (ev q).obj G ⊗ (ev q).obj H)
        (scalar (α_ (⟨i⟩ : GradedLine q) ⟨j⟩ ⟨l⟩).hom) (i + (j + l)) (i + j + l))
  rw [h2, scalar_associator_hom, one_smul]
  rfl

/-- The braiding of the presheaves on the graded lines is the one induced by the braiding
`q ^ (a * b)` of the graded lines: the exchange of factors followed by the action of the
braiding of the two lines. -/
theorem dayUnit_braiding (F G : LeftModule k (GradedLine q)) (X Y : GradedLine q) :
    (dayUnit q F G).app (op X, op Y) ≫ (β_ F G).hom.hom.app (op (X ⊗ Y)) =
      (β_ (F.obj.obj (op X)) (G.obj.obj (op Y))).hom ≫ (dayUnit q G F).app (op Y, op X) ≫
        (G ⊗ F).obj.map (β_ X Y).hom.op := by
  obtain ⟨i⟩ := X
  obtain ⟨j⟩ := Y
  have h1 := GradedModule.ι_braiding_hom q ((ev q).obj F) ((ev q).obj G) i j (i + j) rfl
  have h2 := ι_act ((ev q).obj G) ((ev q).obj F) ((q ^ (i * j) : kˣ) : k) j i (j + i) (i + j)
    rfl (add_comm j i)
  refine h1.trans ?_
  change _ = (β_ _ _).hom ≫
    (ιTensorObj ((ev q).obj G) ((ev q).obj F) j i (j + i) rfl ≫
      act ((ev q).obj G ⊗ (ev q).obj F) ((q ^ (i * j) : kˣ) : k) (j + i) (i + j))
  rw [h2, Linear.comp_smul]

variable {q} in
/-- Two morphisms out of the tensor product of two presheaves on the graded lines are equal when
they agree on the images of the universal map. -/
theorem hom_ext_dayUnit {F G H : LeftModule k (GradedLine q)} {φ ψ : F ⊗ G ⟶ H}
    (h : ∀ X Y : GradedLine q,
      (dayUnit q F G).app (op X, op Y) ≫ φ.hom.app (op (X ⊗ Y)) =
        (dayUnit q F G).app (op X, op Y) ≫ ψ.hom.app (op (X ⊗ Y))) : φ = ψ := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun a => ?_))
  obtain ⟨⟨n⟩⟩ := a
  refine tensorObj_ext _ _ fun i j (hij : i + j = n) => ?_
  subst hij
  exact h ⟨i⟩ ⟨j⟩

variable {q} in
/-- Two morphisms out of a tensor product of three presheaves on the graded lines, bracketed to
the left, are equal when they agree on the images of the universal maps. -/
theorem hom_ext_dayUnit₃ {F G H K : LeftModule k (GradedLine q)} {φ ψ : (F ⊗ G) ⊗ H ⟶ K}
    (h : ∀ X Y Z : GradedLine q,
      (dayUnit q F G).app (op X, op Y) ▷ H.obj.obj (op Z) ≫
          (dayUnit q (F ⊗ G) H).app (op (X ⊗ Y), op Z) ≫ φ.hom.app (op ((X ⊗ Y) ⊗ Z)) =
        (dayUnit q F G).app (op X, op Y) ▷ H.obj.obj (op Z) ≫
          (dayUnit q (F ⊗ G) H).app (op (X ⊗ Y), op Z) ≫ ψ.hom.app (op ((X ⊗ Y) ⊗ Z))) :
    φ = ψ := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun a => ?_))
  obtain ⟨⟨n⟩⟩ := a
  refine tensorObj₃'_ext _ _ fun i j l (hijl : i + j + l = n) => ?_
  subst hijl
  rw [ιTensorObj₃'_eq _ _ _ i j l (i + j + l) rfl (i + j) rfl]
  exact (Category.assoc _ _ _).trans ((h ⟨i⟩ ⟨j⟩ ⟨l⟩).trans (Category.assoc _ _ _).symm)

end CategoryTheory.Linear.GradedLine
