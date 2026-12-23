import Canon.Lemmas.ComplementaryLemmas.EtaleAction.Cohomology
import Mathlib.AlgebraicGeometry.Sites.ConstantSheaf
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.Topology.LocallyConstant.Algebra

/-!
# Étale cohomology of constant sheaves in degree zero

The sections of the constant étale sheaf of an abelian group `A` are the locally constant functions
with values in `A`. So `H⁰(X, A)` is the group of locally constant functions from `X` to `A`.

## Main definitions

* `ComplementaryLemmas.EtaleAction.degreeZeroEquiv`: the isomorphism.

## Main results

* `ComplementaryLemmas.EtaleAction.constantMap_degreeZeroEquiv`: pullbacks are those of functions.
* `ComplementaryLemmas.EtaleAction.map_degreeZeroEquiv`: homomorphisms of coefficients.
-/

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

noncomputable section

namespace ComplementaryLemmas.EtaleAction

set_option backward.isDefEq.respectTransparency.types false in
instance (X : Scheme.{u}) :
    (Etale.forget X).IsContinuous X.smallEtaleTopology (etaleTopology.over X) := by
  have : PreservesFiniteLimits (Etale.forget X) :=
    inferInstanceAs (PreservesFiniteLimits (MorphismProperty.Over.forget @Etale ⊤ X))
  have : HasFiniteLimits X.Etale := inferInstance
  have : RepresentablyFlat (Etale.forget X) := flat_of_preservesFiniteLimits _
  rw [Functor.isContinuous_iff_coverPreserving]
  exact Functor.coverPreserving_restrictedTopology (G := MorphismProperty.Over.forget @Etale ⊤ X)
    (K := overGrothendieckTopology @Etale X)

instance (X : Scheme.{u}) :
    (Etale.forget X ⋙ Over.forget X).IsContinuous X.smallEtaleTopology etaleTopology :=
  Functor.isContinuous_comp _ _ _ (etaleTopology.over X) _

variable (X : Scheme.{u}) (A : AddCommGrpCat.{u})

/-- The discrete topology on a group of coefficients. -/
local instance discreteTopology : TopologicalSpace A := ⊥

local instance : DiscreteTopology A := ⟨rfl⟩

/-- The étale sheaf `V ↦ C(V, A)` of locally constant functions. -/
def continuousSheaf : Sheaf X.smallEtaleTopology AddCommGrpCat.{u} :=
  ((Etale.forget X ⋙ Over.forget X).sheafPushforwardContinuous _ _ etaleTopology).obj
    ⟨continuousMapPresheafAb A, .of_le
      (etaleTopology_le_proetaleTopology.trans proetaleTopology_le_fpqcTopology)
        (isSheaf_fpqcTopology_continuousMapPresheafAb A)⟩

/-- The constant functions. -/
def constantFunctions : (Functor.const X.Etaleᵒᵖ).obj A ⟶ (continuousSheaf X A).obj where
  app V := AddCommGrpCat.ofHom
    { toFun a := ContinuousMap.const V.unop.left a
      map_zero' := rfl
      map_add' _ _ := rfl }

instance : Presheaf.IsLocallyInjective X.smallEtaleTopology (constantFunctions X A) where
  equalizerSieve_mem {V} a b h := by
    rw [mem_smallEtaleTopology_iff]
    intro x
    refine ⟨V.unop, 𝟙 _, ?_, x, rfl⟩
    change a = b
    exact congrArg (fun g : C(V.unop.left, A) ↦ g x) h

instance : Presheaf.IsLocallySurjective X.smallEtaleTopology (constantFunctions X A) where
  imageSieve_mem {V} (g : C(V.left, A)) := by
    rw [mem_smallEtaleTopology_iff]
    intro x
    let W : V.left.Opens := ⟨g ⁻¹' {g x}, (isOpen_discrete _).preimage g.continuous⟩
    let i : Etale.mk (W.ι ≫ V.hom) ⟶ V := MorphismProperty.Over.homMk W.ι rfl trivial
    exact ⟨_, i, ⟨g x, ContinuousMap.ext fun w ↦ (w.2 : g w.1 = g x).symm⟩, ⟨x, rfl⟩, rfl⟩

/-- The constant sheaf maps to the sheaf of locally constant functions. -/
def constantToContinuous :
    (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj A ⟶ continuousSheaf X A :=
  ⟨sheafifyLift _ (constantFunctions X A) (continuousSheaf X A).property⟩

instance : IsIso (constantToContinuous X A) := by
  have h : IsIso ((presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{u}).map
      (constantFunctions X A)) :=
    (GrothendieckTopology.W_iff _ _).1 (GrothendieckTopology.W_of_isLocallyBijective _ _)
  have h' : constantToContinuous X A = ((sheafificationAdjunction _ _).homEquiv _ _).symm
    (constantFunctions X A) := rfl
  rw [h', Adjunction.homEquiv_counit]
  exact IsIso.comp_isIso' h inferInstance

theorem toSheafify_constantToContinuous :
    toSheafify X.smallEtaleTopology ((Functor.const _).obj A) ≫ (constantToContinuous X A).hom =
      constantFunctions X A :=
  toSheafify_sheafifyLift _ _ _

variable {X A} {Y : Scheme.{u}} (φ : X ⟶ Y) [IsIso φ] {B : AddCommGrpCat.{u}} (g : A ⟶ B)

/-- The restriction of the sheaf of locally constant functions. -/
def continuousRestrict : (restrict φ).obj (continuousSheaf Y A) ⟶ continuousSheaf X A :=
  ⟨{ app V := 𝟙 (AddCommGrpCat.of C(V.unop.left, A)) }⟩

theorem constantIso_hom_constantToContinuous :
    (constantIso φ).hom.app A ≫ constantToContinuous X A =
      (restrict φ).map (constantToContinuous Y A) ≫ continuousRestrict φ := by
  refine ((Iso.eq_inv_comp ((constantIso φ).app A)).1 (Sheaf.hom_ext
    (sheafify_hom_ext _ _ _ (continuousSheaf X A).property ?_)))
  refine (toSheafify_constantToContinuous X A).trans ?_
  ext V : 2
  have h := NatTrans.congr_app (toSheafify_constantIso_inv φ A) V
  have h' := NatTrans.congr_app (toSheafify_constantToContinuous Y A) (φ.etaleCompose.op.obj V)
  refine Eq.trans ?_ ((congrArg (· ≫ _) h).symm.trans (Category.assoc _ _ _))
  exact (Category.comp_id ((constantFunctions Y A).app (φ.etaleCompose.op.obj V))).symm.trans
    ((congrArg (· ≫ 𝟙 _) h').symm.trans (Category.assoc _ _ _))

/-- The effect of a homomorphism of coefficients on locally constant functions. -/
def continuousCoefficients : continuousSheaf X A ⟶ continuousSheaf X B :=
  ⟨{ app V := AddCommGrpCat.ofHom
      { toFun (s : C(V.unop.left, A)) := (⟨fun x ↦ g (s x), by fun_prop⟩ : C(V.unop.left, B))
        map_zero' := ContinuousMap.ext fun x ↦ map_zero g.hom
        map_add' s t := ContinuousMap.ext fun x ↦ map_add g.hom (s x) (t x) } }⟩

theorem constantSheaf_map_constantToContinuous :
    (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).map g ≫ constantToContinuous X B =
      constantToContinuous X A ≫ continuousCoefficients g := by
  refine Sheaf.hom_ext (sheafify_hom_ext _ _ _ (continuousSheaf X B).property ?_)
  have h := toSheafify_naturality X.smallEtaleTopology ((Functor.const X.Etaleᵒᵖ).map g)
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h.symm)).trans ?_
  refine ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (toSheafify_constantToContinuous X B))).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ _) (toSheafify_constantToContinuous X A).symm)
  rfl

instance (X : Scheme.{u}) : PreservesFiniteLimits (sections X) :=
  comp_preservesFiniteLimits _ _

variable (X A) in
/-- The global sections of the constant sheaf of `A` are the locally constant functions. -/
def sectionsIso : (sections X).obj ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj A) ≅
    AddCommGrpCat.of C(X, A) :=
  (sections X).mapIso (asIso (constantToContinuous X A))

variable (X A) in
/-- `H⁰(X, A)` is the group of locally constant functions from `X` to `A`. -/
def degreeZeroIso : AddCommGrpCat.of C(X, A) ≅
    (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u} ⋙ X.etaleCohomology 0).obj A :=
  let F := (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj A
  let e : (sections X).obj F ≅ ((sections X).rightDerived 0).obj F :=
    asIso ((sections X).toRightDerivedZero.app F)
  (sectionsIso X A).symm ≪≫ e

theorem sectionsMap_constantToContinuous :
    ((sectionsMap φ).app ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).obj A) ≫
        (sections X).map ((constantIso φ).hom.app A)) ≫
          (sections X).map (constantToContinuous X A) =
      (sections Y).map (constantToContinuous Y A) ≫
        AddCommGrpCat.ofHom (ContinuousMap.compAddMonoidHom' φ.base.hom) := by
  rw [Category.assoc, ← Functor.map_comp, constantIso_hom_constantToContinuous]
  exact ((constantToContinuous Y A).hom.naturality (etaleHom φ).op).trans rfl

theorem inv_comp_square {C : Type*} [Category* C] {a a' b b' c c' : C} (t : b ≅ a) (t' : b' ≅ a')
    {z : b ⟶ c} {z' : b' ⟶ c'} {w : b ⟶ b'} {m : c ⟶ c'} {n : a ⟶ a'}
    (h : z ≫ m = w ≫ z') (h' : w ≫ t'.hom = t.hom ≫ n) :
    (t.inv ≫ z) ≫ m = n ≫ t'.inv ≫ z' := by
  rw [Category.assoc, h, Iso.inv_comp_eq, ← Category.assoc, ← Category.assoc, ← h',
    Category.assoc _ t'.hom, Iso.hom_inv_id, Category.comp_id]

theorem degreeZeroIso_constantMap :
    (degreeZeroIso Y A).hom ≫ (constantMap φ 0).app A =
      AddCommGrpCat.ofHom (ContinuousMap.compAddMonoidHom' φ.base.hom) ≫
        (degreeZeroIso X A).hom :=
  inv_comp_square (sectionsIso Y A) (sectionsIso X A)
    (toRightDerivedZero_coefficientMap (restrict φ) (sectionsMap φ) (constantIso φ).hom A)
    (sectionsMap_constantToContinuous φ)

theorem degreeZeroIso_map :
    (degreeZeroIso X A).hom ≫
        (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u} ⋙ X.etaleCohomology 0).map g =
      (continuousCoefficients g).hom.app (op (Etale.mk (𝟙 X))) ≫ (degreeZeroIso X B).hom :=
  inv_comp_square (sectionsIso X A) (sectionsIso X B)
    ((sections X).toRightDerivedZero.naturality _).symm
    (congrArg (sections X).map (constantSheaf_map_constantToContinuous g))

variable (X A) in
/-- The locally constant functions from `X` to `A` are the classes in `H⁰(X, A)`. -/
def degreeZeroEquiv : LocallyConstant X A ≃+
    (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u} ⋙ X.etaleCohomology 0).obj A :=
  AddEquiv.trans (N := C(X, A))
    { toFun s := ⟨s, s.continuous⟩
      invFun s := ⟨s, (IsLocallyConstant.iff_continuous _).2 s.continuous⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl } (degreeZeroIso X A).addCommGroupIsoToAddEquiv

/-- The pullback in degree `0` is that of functions. -/
theorem constantMap_degreeZeroEquiv (s : LocallyConstant Y A) :
    (constantMap φ 0).app A (degreeZeroEquiv Y A s) =
      degreeZeroEquiv X A (s.comap φ.base.hom) := by
  change ((degreeZeroIso Y A).hom ≫ (constantMap φ 0).app A) (⟨s, s.continuous⟩ : C(Y, A)) = _
  rw [degreeZeroIso_constantMap]
  rfl

/-- Homomorphisms of coefficients in degree `0`. -/
theorem map_degreeZeroEquiv (s : LocallyConstant X A) :
    (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u} ⋙ X.etaleCohomology 0).map g
        (degreeZeroEquiv X A s) = degreeZeroEquiv X B (s.map g) :=
  ConcreteCategory.congr_hom (degreeZeroIso_map g) (⟨s, s.continuous⟩ : C(X, A))

end ComplementaryLemmas.EtaleAction
