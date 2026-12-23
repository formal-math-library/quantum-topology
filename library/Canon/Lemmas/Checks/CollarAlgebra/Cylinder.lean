/-
Families of manifolds with structures over the interval, from cylinders on single subsets.
-/
import Canon.Lemmas.Checks.CollarAlgebra.Parts

/-!
# Families over the interval, from cylinders on single subsets

A cylinder of manifolds with structures on the single subsets gives a map from families of subsets,
with an end of the interval, to families of manifolds.  At each end this is the map of the members
by themselves, if the end of the cylinder is the value on single subsets.

## Main definitions and results

* `Checks.CollarAlgebra.MemberDiagram.exists_parts`
* `Checks.CollarAlgebra.MemberDiagram.ofSets`
* `Checks.CollarAlgebra.MemberDiagram.IsMembers.end_eq`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet Topology Set
open InfinityCat (FinPtd)
open BManifold (alongMembers Members)
open FactorizationHomology.IntervalOp (Fam Disc)

noncomputable section

namespace Checks.CollarAlgebra

variable {J : Set ℝ} {E : SSet.{1}} {f : E ⟶ snglrNerve}

namespace MemberDiagram

variable {D : Type 1} [Category.{0} D] {I : D ⥤ FinPtd.{1}}

/-- Diagrams with one functor are equal. -/
theorem ext {a b : MemberDiagram I} (h : a.functor = b.functor) : a = b := by
  obtain ⟨F, _⟩ := a
  obtain ⟨G, _⟩ := b
  obtain rfl : F = G := h
  rfl

/-- The values on members depend on the diagram of manifolds only. -/
theorem IsMembers.congr {a b : MemberDiagram I} {x : nerve D ⟶ alongMembers
      snglrMarkedNerve.forget snglrMarkedNerve.member f} {v w : nerve (Element I) ⟶ E}
    (h : a.IsMembers x v) (e : a.functor = b.functor) (e' : v = w) : b.IsMembers x w :=
  ext e ▸ e' ▸ h

variable {a : MemberDiagram (Fam.index.{0} J)}
  {x : nerve (Fam.{0} J) ⟶ alongMembers snglrMarkedNerve.forget snglrMarkedNerve.member f}
  {v : nerve (Element (Fam.index.{0} J)) ⟶ E}

/-- A map to families is joined to one of the members by themselves. -/
theorem exists_parts (h : a.IsMembers x v) :
    ∃ X, a.parts.IsMembers (f := f) X (nerveMap (partFunctor J) ≫ v) ∧
      nerveMap (CategoryTheory.Prod.sectR 1 (Fam.{0} J)) ≫ X = x := by
  obtain ⟨X, hX⟩ := a.parts.exists_isMembers (nerveMap (partFunctor J) ≫ v)
    ((Category.assoc _ _ _).trans (congrArg (nerveMap (partFunctor J) ≫ ·) h.over))
  refine ⟨X, hX, IsMembers.unique (a := a) ?_ h⟩
  refine (hX.comp (CategoryTheory.Prod.sectR 1 (Fam.{0} J))).congr ?_ ?_
  · exact congrArg (· ⋙ a.functor) (sectR_one_comp_partFunctor J)
  · exact congrArg (fun F : Element (Fam.index.{0} J) ⥤ Element (Fam.index.{0} J) =>
      nerveMap F ≫ v) (sectR_one_comp_partFunctor J)

end MemberDiagram

variable (J) in
/-- The subset that a member is, with the end of the interval. -/
def cylinderSet : Element (cylinderIndex J) ⥤ Fin 2 × Disc.{0} J where
  obj Z := (Z.base.1, ULift.up (Z.base.2.down.2 Z.idx))
  map {Z Z'} f := (f.1.1, ⟨⟨f.1.2.down.2.2 Z.idx Z'.idx f.2⟩⟩)

/-- The nerve of the product with the interval as the cylinder on the nerve. -/
def toCylinder (D : Type 1) [Category.{0} D] : nerve (Fin 2 × D) ⟶ nerve D ⊗ Δ[1] where
  app _ := ↾fun c => (c ⋙ CategoryTheory.Prod.snd _ _, SSet.stdSimplex.objEquiv.symm
    (SimplexCategory.mkHom ⟨fun k => (c.obj k).1, fun _ _ h => leOfHom (c.map (homOfLE h)).1⟩))
  naturality _ _ _ := rfl

/-- The diagram of the members for manifolds given for the subsets, disjoint subsets having
disjoint images. -/
def MemberDiagram.ofSets (b : Fin 2 × Disc.{0} J ⥤ SnglrInfty)
    (hb : ∀ {X X' Y : Fin 2 × Disc.{0} J} (f : X ⟶ Y) (f' : X' ⟶ Y),
      Disjoint X.2.down.1 X'.2.down.1 → Disjoint (range fun x => (b.map f).1 (0, x))
        (range fun x => (b.map f').1 (0, x))) :
    MemberDiagram (cylinderIndex J) where
  functor := cylinderSet J ⋙ b
  disjoint f i i' j h h' hne := hb _ _ (f.2.down.2.1 i i' j h h' hne)

namespace MemberDiagram

variable {a a' : MemberDiagram (Fam.index.{0} J)}
  {v v' : nerve (Element (Fam.index.{0} J)) ⟶ E}
  {X X' : nerve (Fin 2 × Fam.{0} J) ⟶
    alongMembers snglrMarkedNerve.forget snglrMarkedNerve.member f}
  {b : Fin 2 × Disc.{0} J ⥤ SnglrInfty}
  {hb : ∀ {X X' Y : Fin 2 × Disc.{0} J} (f : X ⟶ Y) (f' : X' ⟶ Y),
    Disjoint X.2.down.1 X'.2.down.1 → Disjoint (range fun x => (b.map f).1 (0, x))
      (range fun x => (b.map f').1 (0, x))} {u : nerve (Disc.{0} J) ⊗ Δ[1] ⟶ E}

/-- The end of the cylinder of a diagram on the subsets. -/
theorem IsMembers.end_eq {Y : nerve (Fin 2 × Fam.{0} J) ⟶
      alongMembers snglrMarkedNerve.forget snglrMarkedNerve.member f}
    (hY : (ofSets b hb).IsMembers Y (nerveMap (cylinderSet J) ≫ toCylinder _ ≫ u))
    (hX : a.parts.IsMembers X (nerveMap (partFunctor J) ≫ v)) (ε : Fin 2)
    (e : CategoryTheory.Prod.sectR ε (Disc.{0} J) ⋙ b = alone J ⋙ a.functor)
    (hu : nerveMap (CategoryTheory.Prod.sectR ε (Disc.{0} J)) ≫ toCylinder _ ≫ u =
      nerveMap (alone J) ≫ v) :
    nerveMap (CategoryTheory.Prod.sectR ε (Fam.{0} J)) ≫ Y =
      nerveMap (CategoryTheory.Prod.sectR 0 (Fam.{0} J)) ≫ X := by
  let a₀ : MemberDiagram (Fam.index.{0} J) := a.parts.comp (CategoryTheory.Prod.sectR 0 _)
  have h₀ : a₀.IsMembers (nerveMap (CategoryTheory.Prod.sectR 0 (Fam.{0} J)) ≫ X) _ := hX.comp _
  let b₀ : MemberDiagram (Fam.index.{0} J) :=
    (ofSets b hb).comp (CategoryTheory.Prod.sectR ε _)
  have h₁ : b₀.IsMembers (nerveMap (CategoryTheory.Prod.sectR ε (Fam.{0} J)) ≫ Y) _ := hY.comp _
  refine IsMembers.unique (a := a₀) (h₁.congr ?_ ?_) h₀
  · refine (congrArg (memberSet J ⋙ ·) e).trans ?_
    exact (congrArg (· ⋙ a.functor) (sectR_zero_comp_partFunctor J)).symm
  · refine (congrArg (nerveMap (memberSet J) ≫ ·) hu).trans ?_
    exact (congrArg (fun F : Element (Fam.index.{0} J) ⥤ Element (Fam.index.{0} J) =>
      nerveMap F ≫ v) (sectR_zero_comp_partFunctor J)).symm

end MemberDiagram

end Checks.CollarAlgebra
