import Canon.AlgebraicTopology.TQFT.FiniteGauge
import Canon.CategoryTheory.Bicategory.Monoidal.Symmetric
import Canon.CategoryTheory.Enriched.Functor
import Canon.Geometry.Manifold.Bordism.FullyExtended
import Canon.RingTheory.Frobenius.GroupAlgebra
import Mathlib.Algebra.Category.FGModuleCat.Colimits
import Mathlib.CategoryTheory.Bicategory.Span.Basic
import Mathlib.CategoryTheory.Groupoid.Discrete
import Mathlib.CategoryTheory.Linear.Basic

open CategoryTheory Limits

universe w w' v u u₁ u₂ u₃

noncomputable section

namespace CategoryTheory

instance Comma.groupoid {A : Type u₁} [Groupoid.{v} A] {B : Type u₂} [Groupoid.{w} B]
    {T : Type u₃} [Category.{w'} T] (L : A ⥤ T) (R : B ⥤ T) : Groupoid (Comma L R) :=
  Groupoid.ofIsIso fun φ => (Comma.isoMk (asIso (CommaMorphism.left φ))
    (asIso (CommaMorphism.right φ)) (CommaMorphism.w φ)).isIso_hom

instance CostructuredArrow.groupoid {A : Type u₁} [Groupoid.{v} A] {T : Type u₃}
    [Category.{w'} T] (L : A ⥤ T) (t : T) : Groupoid (CostructuredArrow L t) :=
  inferInstanceAs (Groupoid (Comma L (Functor.fromPUnit.{0} t)))

namespace Groupoid

class IsFinite (G : Type u) [Groupoid.{v} G] : Prop where
  finite : Finite G
  finite_hom : ∀ x y : G, Finite (x ⟶ y)

@[instance_reducible]
def IsFinite.finCategory (G : Type u) [Groupoid.{u} G] [IsFinite G] : FinCategory G where
  fintypeObj := @Fintype.ofFinite G (IsFinite.finite (G := G))
  fintypeHom x y := @Fintype.ofFinite _ (IsFinite.finite_hom x y)

/-- The product of two finite groupoids is finite. -/
theorem IsFinite.isFinite_prod (Y : Type u₁) [Groupoid.{v} Y] (Z : Type u₂) [Groupoid.{w} Z]
    [IsFinite Y] [IsFinite Z] : IsFinite (Y × Z) where
  finite := by
    have := IsFinite.finite (G := Y); have := IsFinite.finite (G := Z); infer_instance
  finite_hom p q := by
    have := IsFinite.finite_hom p.1 q.1; have := IsFinite.finite_hom p.2 q.2
    exact inferInstanceAs (Finite ((p.1 ⟶ q.1) × (p.2 ⟶ q.2)))

instance IsFinite.prod (Y : Type u₁) [Groupoid.{v} Y] (Z : Type u₂) [Groupoid.{w} Z]
    [IsFinite Y] [IsFinite Z] : IsFinite (Y × Z) :=
  IsFinite.isFinite_prod Y Z

structure Correspondence (Y : Type u₁) [Groupoid.{v} Y] (Z : Type u₂) [Groupoid.{v} Z] where
  apex : Type w
  [groupoid : Groupoid.{v} apex]
  fst : apex ⥤ Y
  snd : apex ⥤ Z

attribute [instance] Correspondence.groupoid

namespace Correspondence

variable {Y : Type u₁} [Groupoid.{v} Y] {Z : Type u₂} [Groupoid.{v} Z]

@[simps]
def id (Y : Type u₁) [Groupoid.{v} Y] : Correspondence.{u₁} Y Y where
  apex := Y
  fst := 𝟭 Y
  snd := 𝟭 Y

@[simps]
def comp {W : Type u₃} [Groupoid.{v} W] (X : Correspondence.{w} Y Z)
    (X' : Correspondence.{w'} Z W) : Correspondence.{max w w' v} Y W where
  apex := Comma X.snd X'.fst
  fst := Comma.fst _ _ ⋙ X.fst
  snd := Comma.snd _ _ ⋙ X'.snd

abbrev toProd (X : Correspondence.{w} Y Z) : X.apex ⥤ Y × Z := X.fst.prod' X.snd

/-- A representative of a 2-morphism `X ⇒ X'` of correspondences: a correspondence between the
two apexes together with a natural isomorphism between its composites to `Y × Z`.

Convention: the part defined here is one representative; a 2-morphism is the class of its representatives under the equivalence of apexes, legs and isomorphisms, taken as a quotient over this structure. No finiteness is assumed here. -/
structure Hom2 (X X' : Correspondence.{w} Y Z) extends Correspondence.{w} X.apex X'.apex where
  iso : fst ⋙ X.toProd ≅ snd ⋙ X'.toProd

@[simps!]
def Hom2.id (X : Correspondence.{w} Y Z) : X.Hom2 X where
  toCorrespondence := Correspondence.id X.apex
  iso := Iso.refl _

@[simps]
def Hom2.vcomp {X X' X'' : Correspondence.{max w v} Y Z} (C : X.Hom2 X') (C' : X'.Hom2 X'') :
    X.Hom2 X'' where
  apex := Comma C.snd C'.fst
  fst := Comma.fst _ _ ⋙ C.fst
  snd := Comma.snd _ _ ⋙ C'.snd
  iso := Functor.isoWhiskerLeft (Comma.fst C.snd C'.fst) C.iso ≪≫
    Functor.isoWhiskerRight (@asIso _ _ _ _ (Comma.natTrans C.snd C'.fst)
      (NatIso.isIso_of_isIso_app _)) X'.toProd ≪≫
    Functor.isoWhiskerLeft (Comma.snd C.snd C'.fst) C'.iso

abbrev hofib (X : Correspondence.{w} Y Z) (p : Y × Z) : Type (max w v) :=
  CostructuredArrow X.toProd p

def hofibMap (X : Correspondence.{w} Y Z) {p p' : Y × Z} (f : p ⟶ p') :
    _root_.Quotient (isIsomorphicSetoid (X.hofib p)) →
      _root_.Quotient (isIsomorphicSetoid (X.hofib p')) :=
  Quotient.map' (CostructuredArrow.map f).obj fun _ _ ⟨e⟩ => ⟨(CostructuredArrow.map f).mapIso e⟩

def quantize (X : Correspondence.{w} Y Z) : (Y × Z)ᵒᵖ ⥤ ModuleCat.{max w v} ℂ where
  obj p := ModuleCat.of ℂ (_root_.Quotient (isIsomorphicSetoid (X.hofib p.unop)) → ℂ)
  map f := ModuleCat.ofHom (LinearMap.funLeft ℂ ℂ (X.hofibMap f.unop))
  map_id p := by
    ext φ q; induction q using Quotient.inductionOn with | h a => ?_
    change φ ⟦(CostructuredArrow.map (𝟙 _)).obj a⟧ = φ ⟦a⟧
    rw [CostructuredArrow.map_id]
  map_comp f g := by
    ext φ q; induction q using Quotient.inductionOn with | h a => ?_
    change φ ⟦(CostructuredArrow.map (g.unop ≫ f.unop)).obj a⟧ =
      φ ⟦(CostructuredArrow.map f.unop).obj ((CostructuredArrow.map g.unop).obj a)⟧
    rw [CostructuredArrow.map_comp]

def Hom2.quantize {X X' : Correspondence.{w} Y Z} (C : X.Hom2 X') (p : Y × Z) :
    (_root_.Quotient (isIsomorphicSetoid (X.hofib p)) → ℂ) →
      _root_.Quotient (isIsomorphicSetoid (X'.hofib p)) → ℂ :=
  Groupoid.pushPull (CostructuredArrow.pre C.fst X.toProd p)
    ((CostructuredArrow.mapNatIso C.iso).functor ⋙ CostructuredArrow.pre C.snd X'.toProd p)

open scoped Classical in
def transportSections (X : Correspondence.{w} Y Z)
    (s : (p : Y × Z) → X.quantize.obj (Opposite.op p)) :
    ((Σ x y : Y × Z, x ⟶ y) →₀ ℂ) →ₗ[ℂ] ((p : Y × Z) → X.quantize.obj (Opposite.op p)) :=
  Finsupp.linearCombination ℂ fun n => Pi.single n.1 ((X.quantize.map n.2.2.op).hom (s n.2.1))

def pathAlgebraSMul (X : Correspondence.{w} Y Z)
    (s : (p : Y × Z) → X.quantize.obj (Opposite.op p))
    (a : Module.End ℂ ((Σ x y : Y × Z, x ⟶ y) →₀ ℂ)) :
    (p : Y × Z) → X.quantize.obj (Opposite.op p) :=
  fun p => X.transportSections s (a (Finsupp.single ⟨p, p, 𝟙 p⟩ 1)) p

open scoped Classical in
@[instance_reducible]
def quantizeModule {Y Z : Type u} [Groupoid.{u} Y] [Groupoid.{u} Z] [IsFinite Y] [IsFinite Z]
    (X : Correspondence.{w} Y Z) :
    letI := IsFinite.finCategory (Y × Z)
    Module (pathAlgebra ℂ (Y × Z))ᵐᵒᵖ ((p : Y × Z) → X.quantize.obj (Opposite.op p)) :=
  letI := IsFinite.finCategory (Y × Z)
  have ι_add (s t : (p : Y × Z) → X.quantize.obj (Opposite.op p)) :
      X.transportSections (s + t) = X.transportSections s + X.transportSections t := by
    refine Finsupp.lhom_ext fun n r => ?_
    simp only [prod_Hom, transportSections, Pi.add_apply, map_add, Pi.single_add,
        Finsupp.linearCombination_single, smul_add, LinearMap.add_apply]
  have ι_smul (r : ℂ) (s : (p : Y × Z) → X.quantize.obj (Opposite.op p)) :
      X.transportSections (r • s) = r • X.transportSections s := by
    refine Finsupp.lhom_ext fun n c => ?_
    simp only [prod_Hom, transportSections, Pi.smul_apply, map_smul, Pi.single_smul,
        Finsupp.linearCombination_single, smul_smul, mul_comm, LinearMap.smul_apply]
  have act_add (s t : (p : Y × Z) → X.quantize.obj (Opposite.op p)) a :
      X.pathAlgebraSMul (s + t) a = X.pathAlgebraSMul s a + X.pathAlgebraSMul t a := by
    funext p; simp only [pathAlgebraSMul, prod_Hom, ι_add, LinearMap.add_apply, Pi.add_apply]
  have act_one (s : (p : Y × Z) → X.quantize.obj (Opposite.op p)) : X.pathAlgebraSMul s 1 = s := by
    funext p; simp only [pathAlgebraSMul, prod_Hom, transportSections, Module.End.one_apply,
        Finsupp.linearCombination_single, op_id, Functor.map_id, ModuleCat.hom_id, LinearMap.id_coe,
        id_eq, Pi.smul_apply, Pi.single_eq_same, one_smul]
  have gen : ∀ m : Σ x y : Y × Z, x ⟶ y, ∀ s, X.transportSections
      (X.pathAlgebraSMul s (pathAlgebraOp ℂ m)) = X.transportSections s ∘ₗ pathAlgebraOp ℂ m := by
    rintro ⟨x, y, m⟩ s
    refine Finsupp.lhom_ext fun ⟨a, b, n⟩ r => ?_
    by_cases h : b = x
    · subst h
      simp only [pathAlgebraSMul, transportSections, pathAlgebraOp, Finsupp.lsum_single, dif_pos,
        LinearMap.comp_apply, Finsupp.linearCombination_single, Finsupp.lsingle_apply, one_smul,
        Pi.single_eq_same, eqToHom_refl, Category.id_comp]
      rw [op_comp, Functor.map_comp]
      rfl
    · simp only [pathAlgebraSMul, transportSections, pathAlgebraOp, Finsupp.lsum_single, dif_neg h,
        LinearMap.zero_apply, map_zero, Pi.zero_apply, Finsupp.linearCombination_single,
        LinearMap.comp_apply, smul_zero, Pi.single_zero]
  have act_mul (a : Module.End ℂ ((Σ x y : Y × Z, x ⟶ y) →₀ ℂ))
      (ha : ∀ s, X.transportSections (X.pathAlgebraSMul s a) = X.transportSections s ∘ₗ a) b s :
      X.pathAlgebraSMul s (a * b) = X.pathAlgebraSMul (X.pathAlgebraSMul s a) b := by
    funext p
    change _ = X.transportSections (X.pathAlgebraSMul s a) _ p
    rw [ha s]
    rfl
  have act_addR (s : (p : Y × Z) → X.quantize.obj (Opposite.op p)) a b :
      X.pathAlgebraSMul s (a + b) = X.pathAlgebraSMul s a + X.pathAlgebraSMul s b := by
    funext p; simp only [pathAlgebraSMul, prod_Hom, LinearMap.add_apply, map_add, Pi.add_apply]
  have key : ∀ a ∈ pathAlgebra ℂ (Y × Z), ∀ s,
      X.transportSections (X.pathAlgebraSMul s a) = X.transportSections s ∘ₗ a := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem a ha => obtain ⟨m, rfl⟩ := ha; exact gen m
    | algebraMap r =>
      intro s
      have : X.pathAlgebraSMul s (algebraMap ℂ _ r) = r • s := by
        funext p; simp only [pathAlgebraSMul, prod_Hom, transportSections,
            Module.algebraMap_end_apply, Finsupp.smul_single, smul_eq_mul, mul_one,
            Finsupp.linearCombination_single, op_id, Functor.map_id, ModuleCat.hom_id,
            LinearMap.id_coe, id_eq, Pi.smul_apply, Pi.single_eq_same]
      rw [this, ι_smul]
      refine Finsupp.lhom_ext fun n c => ?_
      simp only [LinearMap.smul_apply, LinearMap.comp_apply, Module.algebraMap_end_apply,
        Finsupp.smul_single, smul_eq_mul]
      rw [← smul_eq_mul, ← Finsupp.smul_single, map_smul]
    | add a b _ _ iha ihb =>
      intro s; rw [act_addR, ι_add, iha, ihb, LinearMap.comp_add]
    | mul a b _ _ iha ihb =>
      intro s; rw [act_mul a iha, ihb, iha, Module.End.mul_eq_comp, LinearMap.comp_assoc]
  { smul a s := X.pathAlgebraSMul s a.unop.1
    one_smul := act_one
    mul_smul a b s := act_mul b.unop.1 (key _ b.unop.2) a.unop.1 s
    smul_zero a := by
      funext p
      change X.pathAlgebraSMul 0 _ p = 0
      simp only [pathAlgebraSMul, prod_Hom, transportSections, Pi.zero_apply, map_zero,
          Pi.single_zero, Finsupp.linearCombination_apply, smul_zero, Finsupp.sum_fun_zero]
    smul_add a s t := act_add s t _
    add_smul a b s := act_addR s _ _
    zero_smul s := by
      funext p; change X.pathAlgebraSMul s 0 p = 0; simp only [pathAlgebraSMul, prod_Hom,
          LinearMap.zero_apply, map_zero, Pi.zero_apply] }

end Correspondence

end Groupoid

structure FinGroupoid where
  carrier : Type u
  [groupoid : Groupoid.{u} carrier]
  [isFinite : Groupoid.IsFinite carrier]

attribute [instance] FinGroupoid.groupoid FinGroupoid.isFinite

structure FinGroupoid.Hom (Y Z : FinGroupoid.{u}) extends
    Groupoid.Correspondence.{u} Y.carrier Z.carrier where
  [isFinite : Groupoid.IsFinite apex]

/-- The apex of the identity span of a finite groupoid is finite. -/
theorem FinGroupoid.Hom.id_isFinite (Y : FinGroupoid.{u}) :
    Groupoid.IsFinite (Groupoid.Correspondence.id Y.carrier).apex :=
  Y.isFinite

def FinGroupoid.Hom.id (Y : FinGroupoid.{u}) : Y.Hom Y where
  toCorrespondence := Groupoid.Correspondence.id Y.carrier
  isFinite := FinGroupoid.Hom.id_isFinite Y

/-- The homotopy fibre product of two finite groupoids over a finite groupoid is finite. -/
theorem FinGroupoid.Hom.comp_isFinite {Y Z W : FinGroupoid.{u}} (X : Y.Hom Z) (X' : Z.Hom W) :
    Groupoid.IsFinite (X.toCorrespondence.comp X'.toCorrespondence).apex := by
  have := X.isFinite.finite; have := X'.isFinite.finite
  have := Z.isFinite.finite_hom; have := X.isFinite.finite_hom; have := X'.isFinite.finite_hom
  refine ⟨?_, fun c c' => ?_⟩
  · exact Finite.of_surjective
      (fun q : Σ x x', X.snd.obj x ⟶ X'.fst.obj x' => (⟨q.1, q.2.1, q.2.2⟩ : Comma _ _))
      fun c => ⟨⟨c.left, c.right, c.hom⟩, rfl⟩
  · exact Finite.of_injective (fun f : CommaMorphism c c' => (f.left, f.right))
      fun f g h => Comma.hom_ext f g (Prod.ext_iff.1 h).1 (Prod.ext_iff.1 h).2

def FinGroupoid.Hom.comp {Y Z W : FinGroupoid.{u}} (X : Y.Hom Z) (X' : Z.Hom W) : Y.Hom W where
  toCorrespondence := X.toCorrespondence.comp X'.toCorrespondence
  isFinite := FinGroupoid.Hom.comp_isFinite X X'

abbrev FinGroupoid.quantize (Y : FinGroupoid.{u}) :
    Subalgebra ℂ (Module.End ℂ ((Σ x y : Y.carrier, x ⟶ y) →₀ ℂ)) :=
  letI := Groupoid.IsFinite.finCategory Y.carrier
  pathAlgebra ℂ Y.carrier

end CategoryTheory

namespace PrincipalBundle

variable (F : Type v) [Group F] [TopologicalSpace F] [DiscreteTopology F]

def bunCorrespondence {M : Type u} [TopologicalSpace M] (S₀ S₁ : Set M) :
    Groupoid.Correspondence (Bun F S₀) (Bun F S₁) where
  apex := Bun F M
  fst := (restrictFunctor S₀).core
  snd := (restrictFunctor S₁).core

end PrincipalBundle

def FiniteGaugeTheory.intervalBimodule (F : Type u) [Group F] :
    (SingleObj F × SingleObj F)ᵒᵖ ⥤ ModuleCat.{u} ℂ :=
  (Groupoid.Correspondence.id (SingleObj F)).quantize

def HomotopyGaugeTheory.mappingSpan (X : Type u) [TopologicalSpace X] {M : Type u}
    [TopologicalSpace M] (S₀ S₁ : Set M) :
    Span (⊤ : MorphismProperty TopCat.{u}) ⊤ (TopCat.of C(S₀, X)) (TopCat.of C(S₁, X)) :=
  ⟨TopCat.of C(M, X), TopCat.ofHom ⟨fun f => f.restrict S₀, ContinuousMap.continuous_restrict S₀⟩,
    TopCat.ofHom ⟨fun f => f.restrict S₁, ContinuousMap.continuous_restrict S₁⟩, trivial, trivial⟩

namespace CategoryTheory

structure LinearFinColimCat where
  carrier : Type (u + 1)
  [category : Category.{u} carrier]
  [preadditive : Preadditive carrier]
  [linear : Linear ℂ carrier]
  [hasFiniteColimits : HasFiniteColimits carrier]

attribute [instance] LinearFinColimCat.category LinearFinColimCat.preadditive
  LinearFinColimCat.linear LinearFinColimCat.hasFiniteColimits

namespace LinearFinColimCat

abbrev Hom (C D : LinearFinColimCat.{u}) : Type _ :=
  ObjectProperty.FullSubcategory fun G : C.carrier ⥤ D.carrier =>
    PreservesFiniteColimits G ∧ G.Linear ℂ

def Hom.id (C : LinearFinColimCat.{u}) : C.Hom C := ⟨𝟭 _, inferInstance, inferInstance⟩

def Hom.comp {C D E : LinearFinColimCat.{u}} (G : C.Hom D) (H : D.Hom E) : C.Hom E :=
  ⟨G.obj ⋙ H.obj, by
    have := G.property.1; have := G.property.2; have := H.property.1; have := H.property.2
    exact ⟨comp_preservesFiniteColimits _ _, inferInstance⟩⟩

instance bicategory : Bicategory LinearFinColimCat.{u} where
  Hom C D := C.Hom D
  id := Hom.id
  comp := Hom.comp
  homCategory _ _ := inferInstance
  whiskerLeft G _ _ η := ObjectProperty.homMk (Functor.whiskerLeft G.obj η.hom)
  whiskerRight η H := ObjectProperty.homMk (Functor.whiskerRight η.hom H.obj)
  associator _ _ _ := ObjectProperty.isoMk _ (Functor.associator _ _ _)
  leftUnitor _ := ObjectProperty.isoMk _ (Functor.leftUnitor _)
  rightUnitor _ := ObjectProperty.isoMk _ (Functor.rightUnitor _)
  whiskerLeft_id := by
    intros; ext; simp only [Hom.comp, Functor.comp_obj, ObjectProperty.homMk,
        ObjectProperty.FullSubcategory.id_hom, Functor.whiskerLeft_id', NatTrans.id_app]
  whiskerLeft_comp := by
    intros; ext; simp only [Hom.comp, Functor.comp_obj, ObjectProperty.homMk,
        ObjectProperty.FullSubcategory.comp_hom, Functor.whiskerLeft_comp, NatTrans.comp_app,
        Functor.whiskerLeft_app]
  id_whiskerLeft := by
    intros; ext; simp only [Hom.id, Hom.comp, Functor.comp_obj, Functor.id_obj,
        ObjectProperty.homMk, Functor.whiskerLeft_app, ObjectProperty.isoMk,
        ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, Functor.leftUnitor_hom_app,
        Functor.leftUnitor_inv_app, Category.comp_id, Category.id_comp]
  comp_whiskerLeft := by
    intros; ext; simp only [Hom.comp, Functor.comp_obj, ObjectProperty.homMk,
        Functor.whiskerLeft_app, ObjectProperty.isoMk, Functor.whiskerLeft_twice,
        ObjectProperty.FullSubcategory.comp_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id,
        Iso.hom_inv_id_assoc]
  id_whiskerRight := by
    intros; ext; simp only [Hom.comp, Functor.comp_obj, ObjectProperty.homMk,
        ObjectProperty.FullSubcategory.id_hom, Functor.whiskerRight_id', NatTrans.id_app]
  comp_whiskerRight := by
    intros; ext; simp only [Hom.comp, Functor.comp_obj, ObjectProperty.homMk,
        ObjectProperty.FullSubcategory.comp_hom, Functor.whiskerRight_comp, NatTrans.comp_app,
        Functor.whiskerRight_app]
  whiskerRight_id := by
    intros; ext; simp only [Hom.id, Hom.comp, Functor.comp_obj, Functor.id_obj,
        ObjectProperty.homMk, Functor.whiskerRight_app, Functor.id_map, ObjectProperty.isoMk,
        ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, Functor.rightUnitor_hom_app,
        Functor.rightUnitor_inv_app, Category.comp_id, Category.id_comp]
  whiskerRight_comp := by
    intros; ext; simp only [Hom.comp, Functor.comp_obj, ObjectProperty.homMk,
        Functor.whiskerRight_app, Functor.comp_map, ObjectProperty.isoMk,
        Functor.whiskerRight_twice, ObjectProperty.FullSubcategory.comp_hom, Category.assoc,
        Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  whisker_assoc := by
    intros; ext; simp only [Hom.comp, Functor.comp_obj, ObjectProperty.homMk,
        Functor.whiskerRight_app, Functor.whiskerLeft_app, ObjectProperty.isoMk,
        ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, Functor.associator_hom_app,
        Functor.associator_inv_app, Category.comp_id, Category.id_comp]
  whisker_exchange := by
    intros; ext; simp only [Hom.comp, Functor.comp_obj, ObjectProperty.homMk,
        ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, Functor.whiskerLeft_app,
        Functor.whiskerRight_app, NatTrans.naturality]
  pentagon := by
    intros; ext; simp only [Hom.comp, Functor.comp_obj, ObjectProperty.homMk, ObjectProperty.isoMk,
        ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, Functor.whiskerRight_app,
        Functor.associator_hom_app, Functor.map_id, Functor.whiskerLeft_app, Category.comp_id]
  triangle := by
    intros; ext; simp only [Hom.id, Hom.comp, Functor.comp_obj, Functor.id_obj,
        ObjectProperty.isoMk, ObjectProperty.homMk, ObjectProperty.FullSubcategory.comp_hom,
        NatTrans.comp_app, Functor.associator_hom_app, Functor.whiskerLeft_app,
        Functor.leftUnitor_hom_app, Category.comp_id, Functor.whiskerRight_app,
        Functor.rightUnitor_hom_app, Functor.map_id]

instance strict : Bicategory.Strict LinearFinColimCat.{u} where
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

def vect : LinearFinColimCat.{0} := ⟨FGModuleCat.{0} ℂ⟩

end LinearFinColimCat

end CategoryTheory

abbrev FundamentalGroupoid.FDRep (Y : Type u) [TopologicalSpace Y] : Type (u + 1) :=
  FundamentalGroupoid Y ⥤ FGModuleCat.{u} ℂ
