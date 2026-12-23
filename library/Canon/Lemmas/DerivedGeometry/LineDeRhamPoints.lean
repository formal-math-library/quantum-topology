import Canon.DerivedGeometry.AffineLinePrestack
import Canon.DerivedGeometry.ClassicalDeRham
import Canon.DerivedGeometry.DG.ModuleObjects
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedFlat
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedHomology
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Presentation.Equations

/-!
# Dg points of the de Rham prestack of the affine line

A cycle of degree zero of a semifree algebra gives a point, the class of the cycle in the reduced
algebra, and a map of algebras gives an edge from it to the point of the image of the cycle.

## Main definitions and results

* `DerivedGeometry.LinePoints.pointAt`: the point of a cycle.
* `DerivedGeometry.LinePoints.pointEdge`: the edge of a map of algebras, with its two ends
  `DerivedGeometry.LinePoints.δ_one_pointEdge` and `DerivedGeometry.LinePoints.δ_zero_pointEdge`.
* `DerivedGeometry.LinePoints.polyMap`: the map from the polynomials that a cycle gives.
* `DerivedGeometry.LinePoints.residue_eq`, `DerivedGeometry.LinePoints.pointAt_eq`: cycles that
  differ by a nilpotent class give the same point.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CommDGAlgCat InfinityCat

namespace DerivedGeometry.LinePoints

variable {k : Type u} [CommRing k]

variable (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (z : R.1.zeroCycles)

/-- The reduced ring of the components of the algebra. -/
abbrev residueRing : CommAlgCat.{u} k :=
  ((animatedAlgebras.reducedPiZero k).app _ ((toAnimated k).app _ (algebraVertex R))).obj 0

/-- The class of a cycle in the reduced ring. -/
abbrev residue : residueRing R :=
  Ideal.Quotient.mk _ (piZeroClass (algebraVertex R) 0 z)

/-- The point of a cycle. -/
def pointAt : (Prestack.dgPoints (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌ :=
  ⟨(⟨(ComposableArrows.mk₀ (ClassicalPrestack.affineLine.point k (residueRing R) (residue R z)),
    (toAnimated k).app _ (algebraVertex R)), ComposableArrows.ext₀ rfl⟩, algebraVertex R), rfl⟩

/-- The coordinate of the point of a cycle is its class. -/
theorem coord_pointAt :
    ClassicalPrestack.affineLine.coord k
      (((pointAt R z).1.1.1.1 : ComposableArrows (ClassicalPrestack.affineLine k).obj 0).obj 0) =
    residue R z :=
  rfl

variable {R} {S : {R : CommDGAlgCat.{u} k // IsSemifree R}} (φ : R.1 ⟶ S.1)

/-- The map of reduced rings along an edge sends a class to the class of the image. -/
theorem residue_map :
    (((animatedAlgebras.reducedPiZero k).app (op ⦋1⦌)
      ((toAnimated k).app _ (algebraEdge φ).edge) : ComposableArrows (CommAlgCat.{u} k) 1).map
        (homOfLE (Fin.zero_le (1 : Fin 2)))).hom
      (Ideal.Quotient.mk _ (piZeroClass (algebraEdge φ).edge (0 : Fin 2) z)) =
    Ideal.Quotient.mk _ (piZeroClass (algebraEdge φ).edge (1 : Fin 2)
      (zeroCyclesMap (simplexMap (algebraEdge φ).edge (Fin.zero_le (1 : Fin 2))) z)) := by
  exact congrArg (Ideal.Quotient.mk _)
    (piZeroChain_map_piZeroClass (algebraEdge φ).edge (Fin.zero_le (1 : Fin 2)) z)

/-- A chain of two algebras with an element of the first, as a chain of points. -/
def lineChain (c : ComposableArrows (CommAlgCat.{u} k) 1) (x : c.obj 0) :
    ComposableArrows (ClassicalPrestack.affineLine k).obj 1 :=
  ComposableArrows.mk₁ (CategoryOfElements.homMk (F := forget (CommAlgCat.{u} k))
    ⟨c.obj 0, x⟩ ⟨c.obj 1, (c.map (homOfLE (Fin.zero_le (1 : Fin 2)))).hom x⟩
    (c.map (homOfLE (Fin.zero_le (1 : Fin 2)))) rfl)

/-- It lies over the chain of algebras. -/
theorem lineChain_p (c : ComposableArrows (CommAlgCat.{u} k) 1) (x : c.obj 0) :
    lineChain c x ⋙ (ClassicalPrestack.affineLine k).p = c :=
  ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The edge of points of a map of algebras. -/
def pointEdge : (Prestack.dgPoints (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋1⦌ :=
  ⟨(⟨(lineChain ((animatedAlgebras.reducedPiZero k).app _
      ((toAnimated k).app (op ⦋1⦌) (algebraEdge φ).edge))
      (Ideal.Quotient.mk _ (piZeroClass (algebraEdge φ).edge (0 : Fin 2) z)),
    (toAnimated k).app _ (algebraEdge φ).edge), lineChain_p _ _⟩, (algebraEdge φ).edge), rfl⟩

/-- It starts at the point of the cycle. -/
theorem δ_one_pointEdge :
    (Prestack.dgPoints (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}).δ 1 (pointEdge z φ) =
      pointAt R z := by
  refine Subtype.ext (Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) ?_)
  rotate_left
  · exact (NatTrans.naturality_apply (toAnimated k) (SimplexCategory.δ (1 : Fin 2)).op _).symm.trans
      (congrArg ((toAnimated k).app _) (algebraEdge φ).src_eq)
  · exact (algebraEdge φ).src_eq
  · exact ComposableArrows.ext₀ rfl

set_option maxHeartbeats 1000000 in
/-- It ends at the point of the image of the cycle. -/
theorem δ_zero_pointEdge :
    (Prestack.dgPoints (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}).δ 0
        (pointEdge z φ) =
      pointAt S (zeroCyclesMap φ z) := by
  refine Subtype.ext (Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) ?_)
  rotate_left
  · exact (NatTrans.naturality_apply (toAnimated k) (SimplexCategory.δ (0 : Fin 2)).op _).symm.trans
      (congrArg ((toAnimated k).app _) (algebraEdge φ).tgt_eq)
  · exact (algebraEdge φ).tgt_eq
  · refine ComposableArrows.ext₀ ?_
    have h := residue_map z φ
    rw [simplexMap_algebraEdge φ] at h
    exact congrArg (fun w => ClassicalPrestack.affineLine.point k (residueRing S) w) h

/-- The map from the polynomials in one variable to the algebra that sends the variable to a
cycle. -/
def polyMap : (polynomialDGAlgebra k 1).1 ⟶ R.1 :=
  ObjectProperty.homMk
    { toAlgHom := Presentation.substitution fun _ : Fin 1 => z
      map_mem := fun {n p} hp => by
        by_cases hn : n = 0
        · subst hn
          exact Presentation.substitution_mem _ _
        · rw [eq_zero_of_mem_degreeZeroDeg hn hp, map_zero]
          exact zero_mem _
      map_d := fun p => (map_zero _).trans (Presentation.d_substitution _ p).symm }

variable {φ}

/-- Cycles that differ by a nilpotent class have the same class in the reduced ring. -/
theorem residue_eq [Algebra ℚ k] {a b : R.1.zeroCycles} (h : IsNilpotent (toZeroHomology _ (b -
    a))) :
    residue R a = residue R b := by
  refine Ideal.Quotient.eq.2 (mem_nilradical.2 ?_)
  have h' : IsNilpotent (piZeroClass (algebraVertex R) 0 (b - a)) :=
    h.map (zeroHomologyEquiv (algebraVertex R) 0)
  have e : piZeroClass (algebraVertex R) 0 (a - b) = - piZeroClass (algebraVertex R) 0 (b - a) :=
    (congrArg _ (neg_sub b a).symm).trans (map_neg _ _)
  exact (congrArg IsNilpotent ((map_sub _ a b).symm.trans e)).mpr h'.neg

/-- Cycles with the same class give the same point. -/
theorem pointAt_eq {a b : R.1.zeroCycles} (h : residue R a = residue R b) :
    pointAt R a = pointAt R b :=
  Subtype.ext (Prod.ext (Subtype.ext (Prod.ext (ComposableArrows.ext₀
    (congrArg (ClassicalPrestack.affineLine.point k _) h)) rfl)) rfl)

end DerivedGeometry.LinePoints

end
