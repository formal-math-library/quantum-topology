import Canon.AlgebraicTopology.HomotopyColimit.Basic
import Canon.AlgebraicTopology.SimplicialCategory.Rigidification
import Canon.Lemmas.SimplicialCategory.RigidificationExists
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
import Mathlib.CategoryTheory.Enriched.EnrichedCat


universe w v u w' v' u₁ u₂

open CategoryTheory MonoidalCategory Simplicial Opposite TypeCat

namespace CategoryTheory

instance EnrichedCat.category (V : Type v) [Category.{w} V] [MonoidalCategory V] :
    Category (EnrichedCat.{w, v, u} V) where
  toCategoryStruct := inferInstance
  id_comp F := EnrichedFunctor.ext V (fun _ => rfl) (fun _ _ => by
    exact (Category.comp_id _).trans (Category.id_comp _))
  comp_id F := EnrichedFunctor.ext V (fun _ => rfl) (fun _ _ => by
    exact (Category.comp_id _).trans (Category.comp_id _))
  assoc F G H := EnrichedFunctor.ext V (fun _ => rfl) (fun _ _ => by
    exact (Category.comp_id _).trans (Category.assoc _ _ _))

variable {V : Type v} [Category.{w} V] [MonoidalCategory V]
  {W : Type v'} [Category.{w'} W] [MonoidalCategory W]

@[simps]
def EnrichedFunctor.transportEnrichment (G : V ⥤ W) [G.LaxMonoidal] {C : Type u₁}
    [EnrichedCategory V C] {D : Type u₂} [EnrichedCategory V D] (H : EnrichedFunctor V C D) :
    EnrichedFunctor W (TransportEnrichment G C) (TransportEnrichment G D) where
  obj := H.obj
  map X Y := G.map (H.map X Y)
  map_id X := by
    erw [TransportEnrichment.eId_eq, TransportEnrichment.eId_eq, Category.assoc, ← G.map_comp,
      H.map_id]
  map_comp X Y Z := by
    erw [TransportEnrichment.eComp_eq, TransportEnrichment.eComp_eq, Category.assoc,
      ← G.map_comp, H.map_comp, G.map_comp, Functor.LaxMonoidal.μ_natural_assoc]

@[simps]
def EnrichedCat.changeOfBase (G : V ⥤ W) [G.LaxMonoidal] :
    EnrichedCat.{w, v, u} V ⥤ EnrichedCat.{w', v', u} W where
  obj C := EnrichedCat.of W (TransportEnrichment G C)
  map {C D} H := EnrichedFunctor.transportEnrichment (C := C) (D := D) G H
  map_id C := EnrichedFunctor.ext W (fun _ => rfl) (fun _ _ => by
    exact (Category.comp_id _).trans (G.map_id _))
  map_comp H K := EnrichedFunctor.ext W (fun _ => rfl) (fun _ _ => by
    exact (Category.comp_id _).trans (G.map_comp _ _))

end CategoryTheory

namespace SSet

instance π₀Functor.laxMonoidal : π₀Functor.{u}.LaxMonoidal where
  ε := ↾fun _ => π₀.mk (X := 𝟙_ SSet.{u}) ⟨⟩
  μ X Y := ↾fun p =>
    π₀.lift (fun x => π₀.lift (fun y => π₀.mk (X := X ⊗ Y) (x, y))
        (fun _ _ e => π₀.sound (Edge.mk (X := X ⊗ Y) ((Edge.id x).edge, e.edge)
          (Prod.ext (Edge.id x).src_eq e.src_eq) (Prod.ext (Edge.id x).tgt_eq e.tgt_eq))) p.2)
      (fun x₀ x₁ e => by
        generalize p.2 = b
        induction b using π₀.rec with
        | mk y =>
          exact π₀.sound (Edge.mk (X := X ⊗ Y) (e.edge, (Edge.id y).edge)
            (Prod.ext e.src_eq (Edge.id y).src_eq) (Prod.ext e.tgt_eq (Edge.id y).tgt_eq))) p.1
  μ_natural_left f X' := by
    ext ⟨a, b⟩; induction a using π₀.rec; induction b using π₀.rec; rfl
  μ_natural_right X' f := by
    ext ⟨a, b⟩; induction a using π₀.rec; induction b using π₀.rec; rfl
  associativity X Y Z := by
    ext ⟨⟨a, b⟩, c⟩
    induction a using π₀.rec; induction b using π₀.rec; induction c using π₀.rec; rfl
  left_unitality X := by
    ext ⟨_, a⟩; induction a using π₀.rec; rfl
  right_unitality X := by
    ext ⟨a, _⟩; induction a using π₀.rec; rfl

end SSet

namespace CategoryTheory

namespace SimplicialCategory

def HomotopyCategory (C : Type u) [EnrichedCategory SSet.{v} C] : Type u :=
  TransportEnrichment SSet.π₀Functor.{v} C

instance (C : Type u) [EnrichedCategory SSet.{v} C] :
    EnrichedCategory (Type v) (HomotopyCategory C) :=
  inferInstanceAs (EnrichedCategory (Type v) (TransportEnrichment SSet.π₀Functor.{v} C))

instance (C : Type u) [EnrichedCategory SSet.{v} C] : Category.{v} (HomotopyCategory C) :=
  categoryOfEnrichedCategoryType _

end SimplicialCategory

open SimplicialCategory

variable {C : Type u₁} [EnrichedCategory SSet.{v} C] {D : Type u₂} [EnrichedCategory SSet.{v} D]

def EnrichedFunctor.homotopyCategoryMap (F : EnrichedFunctor SSet.{v} C D) :
    HomotopyCategory C ⥤ HomotopyCategory D :=
  enrichedFunctorTypeEquivFunctor (C := HomotopyCategory C) (D := HomotopyCategory D)
    (F.transportEnrichment SSet.π₀Functor)

structure EnrichedFunctor.IsDwyerKanEquivalence (F : EnrichedFunctor SSet.{v} C D) : Prop where
  essSurj : F.homotopyCategoryMap.EssSurj
  isWeakEquivalence (X Y : C) : SSet.IsWeakEquivalence (F.map X Y)

end CategoryTheory

namespace SSet

/-- The rigidification `C[X]` of a simplicial set `X`: a rigidification of `X`, which exists by
`SSet.nonempty_rigidification`, chosen once and for all. -/
noncomputable def rigidification (X : SSet.{u}) : Rigidification X :=
  (nonempty_rigidification X).some

/-- A map of simplicial sets `f : X ⟶ Y` is a *categorical equivalence* when the simplicial
functor `C[f] : C[X] ⟶ C[Y]` that it induces on rigidifications is a Dwyer–Kan equivalence.

See more: groth-short-course p.18
Original citation: Riehl (2014), Categorical homotopy theory, p.229.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, Definition 1.1.5.14, Remark 1.1.5.17
Convention: `C[X]` is `SSet.rigidification X`, one rigidification of `X` chosen among all of them; the condition is the same for any other rigidifications of `X` and `Y`. -/
def IsWeakCategoricalEquivalence {X Y : SSet.{u}} (f : X ⟶ Y) : Prop :=
  (Rigidification.map f (rigidification X) (rigidification Y)).IsDwyerKanEquivalence

end SSet
