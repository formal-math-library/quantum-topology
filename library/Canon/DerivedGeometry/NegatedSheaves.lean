import Canon.DerivedGeometry.QCoh

/-!
# Sheaves negated by loops of points

For a quasi-coherent sheaf on a prestack a loop at a dg point gives an endomorphism of the module
at that point.  The sheaves for which the endomorphisms of given loops are homotopic to negation
form a full sub-infinity-category.

## Main definitions

* `DerivedGeometry.SemifreeTuple.negEdge X`: negation of a tuple of modules, as an edge.
* `DerivedGeometry.Prestack.IsNegatedBy Y F e`: the loop `e` acts on `F` by negation.
* `DerivedGeometry.Prestack.negatedSheaves Y loops`: the sheaves negated by all the loops.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat SSet

noncomputable section

namespace DerivedGeometry.SemifreeTuple

variable {k : Type u} [CommRing k] (X : SemifreeTuple k)

/-- Negation of the modules at one level. -/
def negLevel (n : SimplexCategoryᵒᵖ) : X.level n ⟶ X.level n where
  algHom := 𝟙 _
  indexHom := 𝟙 _
  maps a := MultilinearMap.ofSemilinear _ (X.level n).obj a (ModuleTuple.fibre_id a)
    ((X.level n).obj a) (-AddMonoidHom.id _) (fun h => neg_mem h) (fun r u => (smul_neg r u).symm)
    (fun u => (map_neg ((X.level n).obj a).d u).symm)

/-- Negation, natural in the simplices. -/
def negForms : X.forms ⟶ X.forms where
  app := X.negLevel
  naturality {n n'} f := by
    refine ModuleTuple.Hom.ext (Category.comp_id _ |>.trans (Category.id_comp _).symm) rfl
      fun a x => ?_
    change (Int.negOnePow (Koszul.crossing _ _ _) : ℤ) • -((X.obj a).baseChangeMap _ _ ((tensorForms X.alg.1).map f).hom (x a).val) =
      (Int.negOnePow (Koszul.crossing _ _ _) : ℤ) • (X.obj a).baseChangeMap _ _ ((tensorForms X.alg.1).map f).hom (-(x a).val)
    exact congrArg (fun z => (Int.negOnePow (Koszul.crossing _ _ _) : ℤ) • z)
      (map_neg ((X.obj a).baseChangeMap _ _ ((tensorForms X.alg.1).map f).hom) (x a).val).symm

/-- Negation, as a map of the simplicial category of tuples. -/
def negHom : (show (moduleTuples k).Obj from X) ⟶ (show (moduleTuples k).Obj from X) :=
  ⟨X.negForms, fun _ _ => Category.comp_id _⟩

/-- The edge of negation in the family of modules. -/
def negEdge : (moduleFamily k) _⦋1⦌ :=
  (CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌) (ComposableArrows.mk₁ X.negHom)

end DerivedGeometry.SemifreeTuple

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] (Y : Prestack k)

/-- The family of modules of a quasi-coherent sheaf on the dg points. -/
def sectionMap (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    (dgPoints Y : SSet.{u + 1}) ⟶ moduleFamily k :=
  (homVertexEquiv _ _).symm F.1.1.1

/-- An edge of modules at `v` over an algebra `R` is homotopic to negation: a 2-simplex of
modules over `R` has it, negation and the identity as its faces.

See more: glc-i-construction-functor p.9
Convention: acting by minus one is read in the homotopy category of modules over the algebra, through a chosen 2-simplex that is not part of the data. -/
def IsNegationEdge (R : (DGAlgebra k) _⦋0⦌) (v : (moduleFamily k) _⦋0⦌)
    (m : (moduleFamily k) _⦋1⦌) : Prop :=
  ∃ σ : (moduleFamily k) _⦋2⦌,
    σ ∈ (Mod R).obj _ ∧
    (moduleFamily k).δ 2 σ = m ∧
    (moduleFamily k).δ 1 σ = SemifreeTuple.negEdge (v.obj ⟨⟨0⟩⟩) ∧
    (moduleFamily k).δ 0 σ = (moduleFamily k).σ 0 v

/-- A sheaf is negated by a loop of dg points if the loop acts on the value at its base point by
a map homotopic, over the constant algebra, to negation. The homotopy is a 2-simplex of modules
over that algebra with the two maps and the identity as its faces. -/
def IsNegatedBy (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌) (e : (dgPoints Y : SSet.{u + 1}) _⦋1⦌) : Prop :=
  let y := (dgPoints Y : SSet.{u + 1}).δ 1 e
  IsNegationEdge ((dgPoints.algebra Y).app _ y) ((sectionMap Y F).app _ y)
    ((sectionMap Y F).app _ e)

/-- The sheaves negated by each of a set of loops of points, a full sub-infinity-category.  For the
loops of the generator of the band of a gerbe of second roots of unity these are the twisted
sheaves.

See more: glc-i-construction-functor p.9
Convention: twisted sheaves for a gerbe banded by second roots of unity are taken as sheaves on the gerbe where the generator acts by -1, asked up to homotopy at every dg point; here for any given set of loops. -/
def negatedSheaves (loops : Set ((dgPoints Y : SSet.{u + 1}) _⦋1⦌)) :
    (QCoh Y : SSet.{u + 1}).Subcomplex :=
  InfinityCat.fullSubcomplex _ {F | ∀ e ∈ loops, IsNegatedBy Y F e}

end DerivedGeometry.Prestack

end
