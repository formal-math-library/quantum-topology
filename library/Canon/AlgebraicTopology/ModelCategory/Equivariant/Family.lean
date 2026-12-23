import Canon.AlgebraicTopology.SimplicialSpace.Bisimplicial
import Canon.AlgebraicTopology.ModelCategory.Equivariant.ModelStructure
import Mathlib.CategoryTheory.Action.Continuous
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Category.TopCat.Sphere

universe w v u

open CategoryTheory Limits HomotopicalAlgebra unitInterval

instance TopCat.hasForgetToTopCat : HasForget₂ TopCat.{u} TopCat.{u} :=
  ⟨𝟭 _, rfl⟩

namespace TopCat

noncomputable def diskCylinderInclusion (k : ℕ) : disk.{u} k ⟶ TopCat.of (disk.{u} k × I) :=
  ofHom ⟨fun x => (x, 0), by fun_prop⟩

def diskBoundaryInclusions : MorphismProperty TopCat.{u} :=
  MorphismProperty.ofHoms fun k : ℕ => diskBoundaryInclusion.{u} k

noncomputable def diskCylinderInclusions : MorphismProperty TopCat.{u} :=
  MorphismProperty.ofHoms fun k : ℕ => diskCylinderInclusion.{u} k

end TopCat

namespace ContAction

variable (V : Type u) [Category.{v} V] {FV : V → V → Type*} {CV : V → Type*}
  [∀ X Y, FunLike (FV X Y) (CV X) (CV Y)] [ConcreteCategory V FV] [HasForget₂ V TopCat]
  (G : Type w) [Group G] [TopologicalSpace G]

@[nolint unusedArguments]
def ProjectiveModel (_𝒞 : Set (ClosedSubgroup G)) := ContAction V G

variable [∀ H : Subgroup G, HasLimitsOfShape (SingleObj H) V]

def familyWeakEquivalences [CategoryWithWeakEquivalences V] (𝒞 : Set (ClosedSubgroup G)) :
    MorphismProperty (ContAction V G) :=
  fun _ _ f => ∀ H ∈ 𝒞, weakEquivalences V ((Action.fixedPointsFunctor V H.toSubgroup).map f.hom)

def familyFibrations [CategoryWithFibrations V] (𝒞 : Set (ClosedSubgroup G)) :
    MorphismProperty (ContAction V G) :=
  fun _ _ f => ∀ H ∈ 𝒞, fibrations V ((Action.fixedPointsFunctor V H.toSubgroup).map f.hom)

variable [CategoryWithWeakEquivalences V] [CategoryWithFibrations V]

def familyCofibrations (𝒞 : Set (ClosedSubgroup G)) : MorphismProperty (ContAction V G) :=
  (familyFibrations V G 𝒞 ⊓ familyWeakEquivalences V G 𝒞).llp

namespace ProjectiveModel

variable (𝒞 : Set (ClosedSubgroup G))

instance category : Category (ProjectiveModel V G 𝒞) := inferInstanceAs (Category (ContAction V G))

instance categoryWithWeakEquivalences : CategoryWithWeakEquivalences (ProjectiveModel V G 𝒞) :=
  ⟨familyWeakEquivalences V G 𝒞⟩

instance categoryWithFibrations : CategoryWithFibrations (ProjectiveModel V G 𝒞) :=
  ⟨familyFibrations V G 𝒞⟩

instance categoryWithCofibrations : CategoryWithCofibrations (ProjectiveModel V G 𝒞) :=
  ⟨familyCofibrations V G 𝒞⟩

end ProjectiveModel

def IsUniversalSpace [HasTerminal V] (𝒞 : Set (ClosedSubgroup G)) (E : ContAction V G) : Prop :=
  (∀ ⦃X Y : ContAction V G⦄ (p : X ⟶ Y), (familyFibrations V G 𝒞 ⊓ familyWeakEquivalences V G 𝒞) p →
      ∀ y : E ⟶ Y, ∃ x : E ⟶ X, x ≫ p = y) ∧
    ∀ H ∈ 𝒞, weakEquivalences V
      (terminal.from ((Action.fixedPointsFunctor V H.toSubgroup).obj E.obj))

section Orbit

variable {G : Type u} [Group G] [TopologicalSpace G] [ContinuousMul G]

noncomputable def orbitProd (H : Subgroup G) : TopCat.{u} ⥤ ContAction TopCat.{u} G where
  obj A := ⟨⟨TopCat.of ((G ⧸ H) × A),
    { toFun g := TopCat.ofHom ⟨fun p => (g • p.1, p.2), by fun_prop⟩
      map_one' := TopCat.ext fun p => Prod.ext (one_smul G p.1) rfl
      map_mul' g g' := TopCat.ext fun p => Prod.ext (mul_smul g g' p.1) rfl }⟩,
    ⟨show Continuous fun q : G × ((G ⧸ H) × A) => (q.1 • q.2.1, q.2.2) by fun_prop⟩⟩
  map f := ObjectProperty.homMk
    ⟨TopCat.ofHom ⟨fun p => (p.1, f.hom p.2), continuous_fst.prodMk
      (f.hom.continuous.comp continuous_snd)⟩, fun _ => rfl⟩

def familyGeneratingCofibrations (𝒞 : Set (ClosedSubgroup G)) :
    MorphismProperty (ContAction TopCat.{u} G) :=
  MorphismProperty.ofHoms fun p : ℕ × 𝒞 =>
    (orbitProd p.2.1.toSubgroup).map (TopCat.diskBoundaryInclusion.{u} p.1)

def familyGeneratingAcyclicCofibrations (𝒞 : Set (ClosedSubgroup G)) :
    MorphismProperty (ContAction TopCat.{u} G) :=
  MorphismProperty.ofHoms fun p : ℕ × 𝒞 =>
    (orbitProd p.2.1.toSubgroup).map (TopCat.diskCylinderInclusion.{u} p.1)

end Orbit

end ContAction

namespace MonoidHom

variable {K G : Type*} [Group K] [Group G] (α : K →* G) (X : Type*) [MulAction (K × G) X]

def centralizerOrbitRel : Setoid (α.graphFixedPoints X) :=
  (MulAction.orbitRel (α.centralizer.map (MonoidHom.inr K G)) X).comap Subtype.val

def flat [TopologicalSpace X] :
    C(Quotient (α.centralizerOrbitRel X), Quotient (MulAction.orbitRel (inr K G).range X)) where
  toFun := Quotient.map' Subtype.val fun _ _ ⟨⟨c, hc⟩, h⟩ =>
    ⟨⟨c, Subgroup.map_le_range (inr K G) _ hc⟩, h⟩
  continuous_toFun := continuous_subtype_val.quotient_map' _

end MonoidHom
