import Canon.AlgebraicGeometry.Group.Fppf.Basic
import Canon.AlgebraicGeometry.Group.Affine.Basic
import Canon.AlgebraicGeometry.Group.Affine.DerivedSeries
import Canon.AlgebraicGeometry.Group.Linear.Reductive
import Canon.AlgebraicGeometry.Group.Algebraic.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.CategoryTheory.Subfunctor.Basic
import Mathlib.Order.RelSeries


universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite
open scoped MonObj

namespace AlgebraicGeometry.GroupScheme

section Field

variable {k : Type u} [Field k] (G : Over (Spec (.of k))) [GrpObj G]

noncomputable def identityPoint : G.left :=
  η[G].left (IsLocalRing.closedPoint k)

def identityComponent : Set G.left :=
  connectedComponent (identityPoint G)

end Field

variable {S : Scheme.{u}}

def centralizer {H G : Over S} [GrpObj G] (i : H ⟶ G) : Subfunctor (yoneda.obj G) where
  obj T := {g | ∀ ⦃T' : Over S⦄ (f : T' ⟶ T.unop) (h : T' ⟶ H), Commute (f ≫ g) (h ≫ i)}
  map φ g hg T' f h := by
    change Commute (f ≫ φ.unop ≫ g) _
    rw [← Category.assoc]
    exact hg _ h

def normalizer {H G : Over S} [GrpObj G] (i : H ⟶ G) : Subfunctor (yoneda.obj G) where
  obj T := {g | ∀ ⦃T' : Over S⦄ (f : T' ⟶ T.unop) (h : T' ⟶ H),
    ∃ h' : T' ⟶ H, (f ≫ g) * (h ≫ i) * (f ≫ g)⁻¹ = h' ≫ i}
  map φ g hg T' f h := by
    change ∃ h' : T' ⟶ H, (f ≫ φ.unop ≫ g) * (h ≫ i) * (f ≫ φ.unop ≫ g)⁻¹ = h' ≫ i
    rw [← Category.assoc]
    exact hg _ h

def center (G : Over S) [GrpObj G] : Subfunctor (yoneda.obj G) :=
  centralizer (𝟙 G)

structure ClosedSubgroup (G : Over S) [GrpObj G] where
  X : Over S
  [grpObj : GrpObj X]
  incl : X ⟶ G
  [isMonHom : IsMonHom incl]
  isClosedImmersion : IsClosedImmersion incl.left

attribute [instance] ClosedSubgroup.grpObj ClosedSubgroup.isMonHom

namespace ClosedSubgroup

variable {G : Over S} [GrpObj G]

noncomputable def points (H : ClosedSubgroup G) (T : Over S) : Subgroup (T ⟶ G) :=
  (IsMonHom.monoidHom H.incl T).range

instance : LE (ClosedSubgroup G) :=
  ⟨fun H H' => ∀ T, H.points T ≤ H'.points T⟩

def NormalIn (H H' : ClosedSubgroup G) : Prop :=
  H ≤ H' ∧ ∀ T, ((H.points T).subgroupOf (H'.points T)).Normal

def IsSmoothConnectedAffine (H : ClosedSubgroup G) : Prop :=
  Smooth H.X.hom ∧ ConnectedSpace H.X.left ∧ IsAffine H.X.left

noncomputable def inclOfLE {H H' : ClosedSubgroup G} (h : H ≤ H') : H.X ⟶ H'.X :=
  (h H.X ⟨𝟙 _, Category.id_comp H.incl⟩).choose


instance (H : ClosedSubgroup G) : Mono H.incl :=
  have := H.isClosedImmersion
  Over.mono_of_mono_left _

@[reassoc (attr := simp)]
theorem inclOfLE_comp {H H' : ClosedSubgroup G} (h : H ≤ H') :
    inclOfLE h ≫ H'.incl = H.incl :=
  (h H.X ⟨𝟙 _, Category.id_comp H.incl⟩).choose_spec

instance isMonHom_inclOfLE {H H' : ClosedSubgroup G} (h : H ≤ H') : IsMonHom (inclOfLE h) where
  one_hom := by
    rw [← cancel_mono H'.incl, Category.assoc, inclOfLE_comp, IsMonHom.one_hom,
      IsMonHom.one_hom]
  mul_hom := by
    rw [← cancel_mono H'.incl, Category.assoc, inclOfLE_comp, IsMonHom.mul_hom,
      Category.assoc, IsMonHom.mul_hom, tensorHom_comp_tensorHom_assoc, inclOfLE_comp]


end ClosedSubgroup

structure CompositionSeries (G : Over S) [GrpObj G] extends
    RelSeries {p : ClosedSubgroup G × ClosedSubgroup G | p.1.NormalIn p.2} where
  head_points : ∀ T, toRelSeries.head.points T = ⊥
  last_points : ∀ T, toRelSeries.last.points T = ⊤

def CompositionSeries.IsSuccessiveQuotient {G : Over S} [GrpObj G] (s : CompositionSeries G)
    (i : Fin s.length) {Q : Over S} [GrpObj Q] (q : (s.toFun i.succ).X ⟶ Q) [IsMonHom q] :
    Prop :=
  ∃ h : s.toFun i.castSucc ≤ s.toFun i.succ, IsExtension (ClosedSubgroup.inclOfLE h) q

def ClosedSubgroup.IsAffinePart {k : Type u} [Field k] [PerfectField k]
    {G : Over (Spec (.of k))} [GrpObj G] (H : ClosedSubgroup G) : Prop :=
  Smooth G.hom ∧ QuasiCompact G.hom ∧ H.IsSmoothConnectedAffine ∧
    ∀ H' : ClosedSubgroup G, H'.IsSmoothConnectedAffine → H' ≤ H

end AlgebraicGeometry.GroupScheme
