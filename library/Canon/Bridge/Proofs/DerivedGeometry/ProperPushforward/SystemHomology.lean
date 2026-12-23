import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.SystemMaps
import Canon.Bridge.Proofs.InfinityCat.StableTriangulated
import Canon.Lemmas.DerivedGeometry.ProperPushforward.Proofs.ValueHomologyExact
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The components of the augmented Čech system are homological

As groups the component of the system at a nonempty set is homology at its point and the one at the
empty set is homology at the base of the pushforward.  So the components are additive, that at the
empty set is homological when the pushforward is triangulated, and the others are short exact on
triangles whose ends have no homology in the adjacent degrees.

## Main results

* `DerivedGeometry.Prestack.CoverPoints.additive_system`: additivity;
* `DerivedGeometry.Prestack.CoverPoints.isHomological_system_empty`: the empty set;
* `DerivedGeometry.Prestack.CoverPoints.shortExact_system`: nonempty sets.
-/

universe w u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial Opposite SSet
  MonoidalCategory CartesianMonoidalCategory InfinityCat InfinityFoundations
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace CategoryTheory.Functor.IsHomological

variable {C A B : Type*} [Category* C] [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasShift C ℤ] [HasZeroObject C] [Preadditive C]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [Pretriangulated C]
  (F : C ⥤ A) [F.PreservesZeroMorphisms] (U : A ⥤ B) [U.Faithful] [U.PreservesZeroMorphisms]
  [PreservesFiniteLimits U] [PreservesFiniteColimits U] [(F ⋙ U).IsHomological]

/-- A functor that is homological after an exact faithful one is short exact on a triangle whose
ends it kills in the adjacent degrees. -/
theorem shortExact_of_comp_faithful {T : Triangle C} (hT : T ∈ distTriang C)
    (h₁ : IsZero ((F ⋙ U).obj (T.obj₁⟦(1 : ℤ)⟧))) (h₃ : IsZero ((F ⋙ U).obj (T.obj₃⟦(-1 : ℤ)⟧))) :
    ((shortComplexOfDistTriangle T hT).map F).ShortExact := by
  have hf : Mono ((F ⋙ U).map T.mor₁) :=
    ((F ⋙ U).map_distinguished_exact _ (inv_rot_of_distTriang _ hT)).mono_g (h₃.eq_of_src _ _)
  have hg : Epi ((F ⋙ U).map T.mor₂) :=
    ((F ⋙ U).map_distinguished_exact _ (rot_of_distTriang _ hT)).epi_f (h₁.eq_of_tgt _ _)
  refine @ShortComplex.ShortExact.mk _ _ _ _ ((ShortComplex.exact_map_iff_of_faithful _ U).1
    ((F ⋙ U).map_distinguished_exact T hT)) ?_ ?_
  · exact U.mono_of_mono_map hf
  · exact U.epi_of_epi_map hg

end CategoryTheory.Functor.IsHomological

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k]

/-- Homology in degree zero at a point, as groups. -/
abbrev sheafHomologyGroup (Y : Prestack k) (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1}) ⥤ AddCommGrpCat.{u} :=
  homologyAt Y y ⋙ RingModule.moduleFunctor

section Value

variable {Y : Prestack k} {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
  {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  (hR : (dgPoints.algebra Y).app _ y = algebraVertex R)

/-- Homology at a point as groups is that of the modules. -/
def valueHomologyGroupSheafIso : valueHomologyGroup hR ≅ sheafHomologyGroup Y y :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl

include hR in
/-- Homology at a point as groups is homological. -/
theorem isHomological_sheafHomologyGroup
    [HasShift (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})) ℤ]
    [HasZeroObject (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1}))]
    [Preadditive (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1}))]
    [∀ n : ℤ, (shiftFunctor (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})) n).Additive]
    [Pretriangulated (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1}))]
    (φ : SuspensionIso (QCoh Y : SSet.{u + 1})
      (shiftFunctor (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})) (1 : ℤ)))
    (hdist : ∀ T : Triangle (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})),
      T ∈ distTriang _ ↔ IsCofiberTriangle φ T) :
    (sheafHomologyGroup Y y).IsHomological :=
  have := isHomological_valueHomology hR φ (isStableCategory_qcoh Y) hdist
  Functor.IsHomological.of_iso (valueHomologyGroupSheafIso hR)

end Value

namespace CoverPoints

variable {X Y : Prestack k} {f : X ⟶ Y} {κ : Type w}
  {P : κ → Set (X.points _⦋0⦌)} (D : CoverPoints f P)
  (G : ((SSet.truncation 2).obj (QCoh X : SSet.{u + 1})).HomotopyCategory ⥤
    ((SSet.truncation 2).obj (QCoh Y : SSet.{u + 1})).HomotopyCategory)
  (ε : G ⋙ mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback f)) ⟶ 𝟭 _)
  {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  (hR : (dgPoints.algebra Y).app _ D.base.1 = algebraVertex R)

/-- The system, on the homotopy category. -/
abbrev systemHo :
    SSet.hoFunctor.obj (QCoh X : SSet.{u + 1}) ⥤ Finset κ ⥤ ModuleCat.{u} R.1.zeroHomology :=
  D.system G ε hR

/-- The component at a set, as groups. -/
abbrev component (s : Finset κ) :
    SSet.hoFunctor.obj (QCoh X : SSet.{u + 1}) ⥤ AddCommGrpCat.{u} :=
  (D.systemHo G ε hR ⋙ (CategoryTheory.evaluation _ _).obj s) ⋙
    forget₂ (ModuleCat.{u} R.1.zeroHomology) AddCommGrpCat.{u}

/-- As groups the components are those of the system of algebras with modules. -/
def componentRingIso (s : Finset κ) :
    D.component G ε hR s ≅ (D.ringSystem G ε 0 ⋙ (CategoryTheory.evaluation _ _).obj s) ⋙
      RingModule.moduleFunctor :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl

/-- At a nonempty set: homology at its point. -/
def componentIso (s : {s : Finset κ // s.Nonempty}) :
    D.component G ε hR s.1 ≅ sheafHomologyGroup X (D.point s).1 :=
  D.componentRingIso G ε hR s.1 ≪≫ Functor.isoWhiskerRight (FinsetComplex.augmentedObjIso
    (D.points ⋙ Functor.curry.obj (sheafHomologyIn 0 X))
    (G ⋙ (Functor.curry.obj (sheafHomologyIn 0 Y)).obj (HomotopyCategory.mk D.base.1)) s)
      RingModule.moduleFunctor

/-- At the empty set: homology at the base of the pushforward. -/
def componentEmptyIso : D.component G ε hR ∅ ≅
    (G : SSet.hoFunctor.obj (QCoh X : SSet.{u + 1}) ⥤ SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})) ⋙
      sheafHomologyGroup Y D.base.1 :=
  D.componentRingIso G ε hR ∅ ≪≫
    Functor.isoWhiskerRight (D.ringSystemEmptyIso G ε 0) RingModule.moduleFunctor

variable [HasShift (SSet.hoFunctor.obj (QCoh X : SSet.{u + 1})) ℤ]
  [HasZeroObject (SSet.hoFunctor.obj (QCoh X : SSet.{u + 1}))]
  [Preadditive (SSet.hoFunctor.obj (QCoh X : SSet.{u + 1}))]
  [∀ n : ℤ, (shiftFunctor (SSet.hoFunctor.obj (QCoh X : SSet.{u + 1})) n).Additive]
  [Pretriangulated (SSet.hoFunctor.obj (QCoh X : SSet.{u + 1}))]
  (φ : SuspensionIso (QCoh X : SSet.{u + 1})
    (shiftFunctor (SSet.hoFunctor.obj (QCoh X : SSet.{u + 1})) (1 : ℤ)))
  (hdist : ∀ T : Triangle (SSet.hoFunctor.obj (QCoh X : SSet.{u + 1})),
    T ∈ distTriang _ ↔ IsCofiberTriangle φ T)

include φ hdist in
/-- Homology at a point of the system is homological. -/
theorem isHomological_point (s : {s : Finset κ // s.Nonempty}) :
    (sheafHomologyGroup X (D.point s).1).IsHomological :=
  isHomological_sheafHomologyGroup
    (hR := (⟨_, CoherentNerve.eq_ofNerve_zero _⟩ :
      ∃ S, (dgPoints.algebra X).app _ (D.point s).1 = algebraVertex S).choose_spec) φ hdist

section Empty

variable [HasShift (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})) ℤ]
  [HasZeroObject (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1}))]
  [Preadditive (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1}))]
  [∀ n : ℤ, (shiftFunctor (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})) n).Additive]
  [Pretriangulated (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1}))]
  (φ' : SuspensionIso (QCoh Y : SSet.{u + 1})
    (shiftFunctor (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})) (1 : ℤ)))
  (hdist' : ∀ T : Triangle (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})),
    T ∈ distTriang _ ↔ IsCofiberTriangle φ' T)
  {H : SSet.hoFunctor.obj (QCoh X : SSet.{u + 1}) ⥤ SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})}
  [H.CommShift ℤ] [H.IsTriangulated] (e : H ≅ G)

include φ' hdist' e in
/-- **The component at the empty set is homological.** -/
theorem isHomological_system_empty :
    (D.systemHo G ε hR ⋙ (CategoryTheory.evaluation _ _).obj ∅).IsHomological := by
  have := isHomological_sheafHomologyGroup hR φ' hdist'
  have : (D.component G ε hR ∅).IsHomological :=
    Functor.IsHomological.of_iso (Functor.isoWhiskerRight e (sheafHomologyGroup Y D.base.1) ≪≫
      (D.componentEmptyIso G ε hR).symm)
  have := Functor.additive_of_comp_faithful
    (D.systemHo G ε hR ⋙ (CategoryTheory.evaluation _ _).obj ∅)
    (forget₂ (ModuleCat.{u} R.1.zeroHomology) AddCommGrpCat.{u})
  exact
    { exact := fun T hT => (ShortComplex.exact_map_iff_of_faithful _
        (forget₂ (ModuleCat.{u} R.1.zeroHomology) AddCommGrpCat.{u})).1
          ((D.component G ε hR ∅).map_distinguished_exact T hT) }

include φ hdist φ' hdist' e in
/-- **The system is additive.** -/
theorem additive_system : (D.systemHo G ε hR).Additive where
  map_add {M N} a b := NatTrans.ext (funext fun s => by
    have : (D.component G ε hR s).Additive := by
      by_cases hs : s.Nonempty
      · have := D.isHomological_point φ hdist ⟨s, hs⟩
        exact Functor.additive_of_iso (D.componentIso G ε hR ⟨s, hs⟩).symm
      · obtain rfl := Finset.not_nonempty_iff_eq_empty.1 hs
        have := isHomological_sheafHomologyGroup hR φ' hdist'
        exact Functor.additive_of_iso (Functor.isoWhiskerRight e (sheafHomologyGroup Y D.base.1) ≪≫
          (D.componentEmptyIso G ε hR).symm)
    have := Functor.additive_of_comp_faithful (D.systemHo G ε hR ⋙
      (CategoryTheory.evaluation _ _).obj s)
      (forget₂ (ModuleCat.{u} R.1.zeroHomology) AddCommGrpCat.{u})
    exact (D.systemHo G ε hR ⋙ (CategoryTheory.evaluation _ _).obj s).map_add)

end Empty

include φ hdist in
/-- **Short exactness at a nonempty set** of a triangle whose ends have no homology at its point in
the adjacent degrees. -/
theorem shortExact_system [(D.systemHo G ε hR).PreservesZeroMorphisms]
    (T : Triangle (SSet.hoFunctor.obj (QCoh X : SSet.{u + 1}))) (hT : T ∈ distTriang _)
    (s : {s : Finset κ // s.Nonempty})
    (h₁ : IsZero ((sheafHomologyGroup X (D.point s).1).obj (T.obj₁⟦(1 : ℤ)⟧)))
    (h₃ : IsZero ((sheafHomologyGroup X (D.point s).1).obj (T.obj₃⟦(-1 : ℤ)⟧))) :
    (((shortComplexOfDistTriangle T hT).map (D.systemHo G ε hR)).map
      ((CategoryTheory.evaluation _ _).obj s.1)).ShortExact := by
  have := D.isHomological_point φ hdist s
  have : (D.component G ε hR s.1).IsHomological :=
    Functor.IsHomological.of_iso (D.componentIso G ε hR s).symm
  exact Functor.IsHomological.shortExact_of_comp_faithful
    (D.systemHo G ε hR ⋙ (CategoryTheory.evaluation _ _).obj s.1)
    (forget₂ (ModuleCat.{u} R.1.zeroHomology) AddCommGrpCat.{u}) hT
    (h₁.of_iso ((D.componentIso G ε hR s).app _)) (h₃.of_iso ((D.componentIso G ε hR s).app _))

end CoverPoints

end DerivedGeometry.Prestack

end
