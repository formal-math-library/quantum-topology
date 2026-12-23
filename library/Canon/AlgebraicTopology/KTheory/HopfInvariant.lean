import Canon.AlgebraicTopology.KTheory.Graded
import Canon.AlgebraicTopology.HomologyTheory.EilenbergSteenrod
import Canon.AlgebraicTopology.CellularHomology.Collapse

open CategoryTheory unitInterval Bundle PointedTopCat

noncomputable section

universe u

namespace Bundle.ComplexKTheory

abbrev UnreducedGraded (X : TopCat.{u}) (n : ℤ) : Type _ := RelativeGraded X ∅ n

end Bundle.ComplexKTheory

namespace PointedTopCat

def diagSmash (X : PointedTopCat.{u}) (A : Set X.right) :
    quotientPair X.right A ⟶ smashProduct X (quotientPair X.right A) :=
  let F : X.right ⊕ Unit → SmashProduct X.pt (quotientPair X.right A).pt :=
    Sum.elim (fun x => SmashProduct.mk _ _ x (Quot.mk _ (.inl x))) fun _ => SmashProduct.base _ _
  have h : ∀ p, Sum.elim (· ∈ A) (fun _ => True) p → F p = SmashProduct.base _ _
    | .inl _, hx => Quot.sound ⟨.inr (Quot.sound ⟨hx, trivial⟩), .inl rfl⟩
    | .inr _, _ => rfl
  Under.homMk (TopCat.ofHom ⟨Quot.lift F fun p q hpq => (h p hpq.1).trans (h q hpq.2).symm,
    continuous_quot_lift _ (Continuous.sumElim (continuous_quot_mk.comp (continuous_id.prodMk
      (continuous_quot_mk.comp continuous_inl))) continuous_const)⟩) (by ext ⟨⟩; rfl)

def subInclusion (X : PointedTopCat.{u}) (A : Set X.right) (hA : X.pt ∈ A) : of A ⟨X.pt, hA⟩ ⟶ X :=
  Under.homMk (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩) (by ext ⟨⟩; rfl)

def subDiagonal (X : PointedTopCat.{u}) (A : Set X.right) (hA : X.pt ∈ A) :
    of A ⟨X.pt, hA⟩ ⟶ smashProduct X (of A ⟨X.pt, hA⟩) :=
  Under.homMk (TopCat.ofHom ⟨fun a => SmashProduct.mk _ _ ((subInclusion X A hA).right.hom a) a,
    continuous_quot_mk.comp ((subInclusion X A hA).right.hom.continuous.prodMk continuous_id)⟩)
    (by ext ⟨⟩; rfl)

end PointedTopCat

namespace Bundle.ComplexKTheory

abbrev UnreducedMul (X : TopCat.{u})
    (P : GradedExternalProduct (quotientPair X ∅) (quotientPair X ∅)) : Type _ :=
  InducedProduct P (quotientPairMap (𝟙 X) ∅ (∅ ∪ ∅) (Set.mapsTo_empty _ _) ≫ pairDiagonal X ∅ ∅)

abbrev RelProd (X Y : TopCat.{u}) (A : Set X) (B : Set Y)
    (P : GradedExternalProduct (quotientPair X A) (quotientPair Y B)) : Type _ :=
  InducedProduct P (pairSmash X Y A B)

abbrev RelMul (X : TopCat.{u}) (A B : Set X)
    (P : GradedExternalProduct (quotientPair X A) (quotientPair X B)) : Type _ :=
  InducedProduct P (pairDiagonal X A B)

abbrev ReducedMul (Y : PointedTopCat.{u}) (P : GradedExternalProduct Y Y) : Type _ :=
  InducedProduct P (smashDiagonal Y)

abbrev SMulSub (X : PointedTopCat.{u}) (A : Set X.right) (hA : X.pt ∈ A)
    (P : GradedExternalProduct X (of A ⟨X.pt, hA⟩)) : Type _ :=
  InducedProduct P (subDiagonal X A hA)

abbrev SMulRel (X : PointedTopCat.{u}) (A : Set X.right)
    (P : GradedExternalProduct X (quotientPair X.right A)) : Type _ :=
  InducedProduct P (diagSmash X A)

end Bundle.ComplexKTheory

namespace Topology

abbrev Join (X Y : Type*) : Type _ :=
  Quot fun p q : X × Y × I => p.2.2 = q.2.2 ∧ (p.2.2 = 0 ∧ p.1 = q.1 ∨ p.2.2 = 1 ∧ p.2.1 = q.2.1)

def Join.mk {X Y : Type*} (x : X) (y : Y) (t : I) : Join X Y := Quot.mk _ (x, y, t)

def hopfConstruction {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (g : C(X × Y, Z)) : C(Join X Y, UnreducedSuspension Z) :=
  ⟨Quot.lift (fun p => UnreducedSuspension.mk (g (p.1, p.2.1)) p.2.2) (by
    rintro ⟨x, y, t⟩ ⟨x', y', t'⟩ ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    exacts [(Quot.sound ⟨_, .inl ⟨rfl, rfl⟩⟩).trans (Quot.sound ⟨_, .inl ⟨rfl, rfl⟩⟩).symm,
      (Quot.sound ⟨_, .inr ⟨rfl, rfl⟩⟩).trans (Quot.sound ⟨_, .inr ⟨rfl, rfl⟩⟩).symm]),
    continuous_quot_lift _ (continuous_quot_mk.comp (continuous_inl.comp ((g.continuous.comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd))))⟩

end Topology

namespace PointedTopCat

open Bundle.ComplexKTheory

def IsHopfInvariant {X Y : PointedTopCat.{u}} (f : X ⟶ Y)
    {P : GradedExternalProduct (mappingCone f) (mappingCone f)} (M : ReducedMul (mappingCone f) P)
    (gB : reduced Y.pt) (gQ : reduced (suspension.obj X).pt) (h : ℤ) : Prop :=
  AddSubgroup.zmultiples gB = ⊤ ∧ AddSubgroup.zmultiples gQ = ⊤ ∧
    ∃ β : reduced (mappingCone f).pt,
      ComplexKTheory.pullback (mappingCone.incl f).right.hom β.1 = gB.1 ∧
      (M.mul ((β, 0) ⊗ₜ (β, 0))).1.1 =
        h • ComplexKTheory.pullback (mappingCone.toSuspension f).right.hom gQ.1

end PointedTopCat

end
