import Canon.AlgebraicTopology.SimplicialSpace.GeometricRealization
import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Functor.OfSequence

universe u v w u₁ v₁

open CategoryTheory Limits Opposite Simplicial unitInterval

namespace ContinuousMap

variable {X : Type u} {Y : Type v} {Z : Type w} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]

abbrev DoubleMappingCylinder (i : C(Z, X)) (j : C(Z, Y)) : Type (max u v w) :=
  Quot fun (p q : X ⊕ Z × I ⊕ Y) ↦ (∃ z, p = .inr (.inl (z, 0)) ∧ q = .inl (i z)) ∨
    ∃ z, p = .inr (.inl (z, 1)) ∧ q = .inr (.inr (j z))

def DoubleMappingCylinder.inl (i : C(Z, X)) (j : C(Z, Y)) : C(X, DoubleMappingCylinder i j) :=
  ⟨fun x ↦ Quot.mk _ (.inl x), continuous_quot_mk.comp continuous_inl⟩

def DoubleMappingCylinder.inr (i : C(Z, X)) (j : C(Z, Y)) : C(Y, DoubleMappingCylinder i j) :=
  ⟨fun y ↦ Quot.mk _ (.inr (.inr y)), continuous_quot_mk.comp (continuous_inr.comp continuous_inr)⟩

def DoubleMappingCylinder.cyl (i : C(Z, X)) (j : C(Z, Y)) : C(Z × I, DoubleMappingCylinder i j) :=
  ⟨fun p ↦ Quot.mk _ (.inr (.inl p)), continuous_quot_mk.comp (continuous_inr.comp continuous_inl)⟩

abbrev IteratedMappingCylinder {A : Type w} [TopologicalSpace A] (f : C(A, X)) (g : C(X, Y)) :
    Type (max u v w) :=
  Quot fun (p q : A × I ⊕ X × I ⊕ Y) ↦ (∃ a, p = .inl (a, 1) ∧ q = .inr (.inl (f a, 0))) ∨
    ∃ x, p = .inr (.inl (x, 1)) ∧ q = .inr (.inr (g x))

abbrev MappingTelescope {A : ℕ → Type u} [∀ n, TopologicalSpace (A n)]
    (f : ∀ n, C(A n, A (n + 1))) : Type u :=
  Quot fun (p q : Σ n, A n × I) ↦ ∃ n x, p = ⟨n, (x, 1)⟩ ∧ q = ⟨n + 1, (f n x, 0)⟩

abbrev MappingTelescope.diagram {A : ℕ → Type u} [∀ n, TopologicalSpace (A n)]
    (f : ∀ n, C(A n, A (n + 1))) : ℕ ⥤ TopCat.{u} :=
  Functor.ofSequence (X := fun n ↦ TopCat.of (A n)) fun n ↦ TopCat.ofHom (f n)

noncomputable def MappingTelescope.toColimit {A : ℕ → Type u} [∀ n, TopologicalSpace (A n)]
    (f : ∀ n, C(A n, A (n + 1))) :
    C(MappingTelescope f, (colimit (MappingTelescope.diagram f) : TopCat.{u})) :=
  ⟨Quot.lift (fun p ↦ colimit.ι (MappingTelescope.diagram f) p.1 p.2.1) (by
      rintro _ _ ⟨n, x, rfl, rfl⟩
      have h := colimit.w (MappingTelescope.diagram f) (homOfLE (Nat.le_add_right n 1))
      rw [Functor.ofSequence_map_homOfLE_succ] at h
      exact (ConcreteCategory.congr_hom h x).symm),
    continuous_quot_lift _ (continuous_sigma fun n ↦
      (colimit.ι (MappingTelescope.diagram f) n).hom.continuous.comp continuous_fst)⟩

end ContinuousMap

namespace TopCat

noncomputable def doubleMappingCylinderCollapse {X Y Z : TopCat.{u}} (i : Z ⟶ X) (j : Z ⟶ Y) :
    C(ContinuousMap.DoubleMappingCylinder i.hom j.hom, ((pushout i j : TopCat.{u}) : Type u)) :=
  ⟨Quot.lift (Sum.elim (pushout.inl i j) (Sum.elim (fun p ↦ pushout.inl i j (i p.1))
      (pushout.inr i j))) (by
      rintro _ _ (⟨z, rfl, rfl⟩ | ⟨z, rfl, rfl⟩)
      · rfl
      · exact ConcreteCategory.congr_hom (pushout.condition (f := i) (g := j)) z),
    continuous_quot_lift _ ((pushout.inl i j).hom.continuous.sumElim
      ((((pushout.inl i j).hom.continuous.comp i.hom.continuous).comp continuous_fst).sumElim
        (pushout.inr i j).hom.continuous))⟩

variable {J : Type u} [SmallCategory J] (D : J ⥤ TopCat.{u})

noncomputable def simplicialReplacement : SimplicialObject TopCat.{u} where
  obj n := ∐ fun s : (nerve J).obj n ↦ D.obj (s.obj 0)
  map {m n} θ := Sigma.desc fun s ↦
    D.map (s.map (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0)))) ≫
      Sigma.ι (fun t : (nerve J).obj n ↦ D.obj (t.obj 0)) ((nerve J).map θ s)
  map_id n := Sigma.hom_ext _ _ fun s ↦ by
    erw [Sigma.ι_desc, s.map_id, D.map_id, Category.id_comp]
  map_comp {m n k} θ φ := Sigma.hom_ext _ _ fun s ↦ by
    erw [Sigma.ι_desc, Sigma.ι_desc_assoc, Category.assoc, Sigma.ι_desc, ← D.map_comp_assoc,
      ← s.map_comp]; rfl

noncomputable def gluedHocolim : TopCat.{u} :=
  SimplicialObject.geometricRealization.obj (simplicialReplacement D)

end TopCat

namespace HomotopicalAlgebra

variable (C : Type u) [Category.{v} C] [CategoryWithFibrations C] [CategoryWithWeakEquivalences C]
  (J : Type u₁) [Category.{v₁} J]

def projectiveCofibrations : MorphismProperty (J ⥤ C) :=
  ((trivialFibrations C).functorCategory J).llp

variable {C J}

def IsProjectivelyCofibrant [HasInitial C] (A : J ⥤ C) : Prop :=
  projectiveCofibrations C J (initial.to A)

variable [CategoryWithCofibrations C] [HasInitial C]

structure SpanCofibrantReplacement {X Y Z : C} (h : X ⟶ Y) (k : X ⟶ Z) where
  (X' Y' Z' : C)
  q : X' ⟶ X
  (qY : Y' ⟶ Y) (qZ : Z' ⟶ Z)
  (h' : X' ⟶ Y') (k' : X' ⟶ Z')
  (facY : h' ≫ qY = q ≫ h) (facZ : k' ≫ qZ = q ≫ k)
  (isCofibrant : IsCofibrant X') (weakEquivalence_q : WeakEquivalence q)
  (cofibration_h' : Cofibration h') (cofibration_k' : Cofibration k')
  (trivialFibration_qY : trivialFibrations C qY) (trivialFibration_qZ : trivialFibrations C qZ)

noncomputable def SpanCofibrantReplacement.homotopyPushout [HasPushouts C] {X Y Z : C}
    {h : X ⟶ Y} {k : X ⟶ Z} (R : SpanCofibrantReplacement h k) : C :=
  pushout R.h' R.k'

structure SequentialCofibrantReplacement (F : ℕ ⥤ C) where
  Q : ℕ → C
  g (n : ℕ) : Q n ⟶ Q (n + 1)
  q (n : ℕ) : Q n ⟶ F.obj n
  isCofibrant : IsCofibrant (Q 0)
  (cofibration (n : ℕ) : Cofibration (g n)) (weakEquivalence (n : ℕ) : WeakEquivalence (q n))
  fac (n : ℕ) : g n ≫ q (n + 1) = q n ≫ F.map (homOfLE (n.le_add_right 1))

def SequentialCofibrantReplacement.diagram {F : ℕ ⥤ C} (R : SequentialCofibrantReplacement F) :
    ℕ ⥤ C :=
  Functor.ofSequence R.g

def SequentialCofibrantReplacement.π {F : ℕ ⥤ C} (R : SequentialCofibrantReplacement F) :
    R.diagram ⟶ F := NatTrans.ofSequence R.q fun n ↦ by
  dsimp only [diagram]; rw [Functor.ofSequence_map_homOfLE_succ]; exact R.fac n

end HomotopicalAlgebra
