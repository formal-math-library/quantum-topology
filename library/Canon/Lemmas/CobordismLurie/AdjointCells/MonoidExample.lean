import Canon.HigherCat.Adjoints
import Canon.Lemmas.HigherCat.AdjunctionUnit
import Canon.Lemmas.HigherCat.MonoidNerveComplete

/-!
# The 1-morphisms of the 2-category of a preordered monoid

In the double nerve of a preordered monoid `M`, regarded as a 2-uple simplicial space, the
1-morphisms are the elements of `M`, and adjoint pairs are read in `M`.

## Main results

* `CobordismLurie.MonoidExample.valEquiv`: the 1-morphisms are the elements.
* `CobordismLurie.MonoidExample.isAdjointPair_iff`: the adjoint pairs.
-/

namespace CobordismLurie.MonoidExample

universe u

open CategoryTheory Simplicial Opposite HigherCat

variable (M : Type u) [Monoid M] [Preorder M]

/-- The double nerve of `M` as a 2-uple simplicial space. -/
abbrev space : NUpleSimplicialSpace.{u} 2 :=
  NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 (monoidNerve M)

/-- The bisimplicial space of 1- and 2-morphisms of the double nerve as a 2-uple simplicial
space is the double nerve. -/
noncomputable def cellsIso : (space M).cells 1 ≅ monoidNerve M :=
  NUpleSimplicialSpace.ofBisimplicialIso 0 1 (cellIndexFunctor 1 2)
    (NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl)) (monoidNerve M)

variable {M}

/-- The 1-morphism of the double nerve of a 1-morphism of its space. -/
noncomputable def toNerve (f : (((space M).cells 1 _⦋1⦌) _⦋0⦌) _⦋0⦌) :
    (((monoidNerve M) _⦋1⦌) _⦋0⦌) _⦋0⦌ :=
  (((cellsIso M).hom.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) f

/-- The 1-morphism of the space of a 1-morphism of the double nerve. -/
noncomputable def ofNerve (f : (((monoidNerve M) _⦋1⦌) _⦋0⦌) _⦋0⦌) :
    (((space M).cells 1 _⦋1⦌) _⦋0⦌) _⦋0⦌ :=
  (((cellsIso M).inv.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) f

/-- Reading in the double nerve and back changes nothing. -/
theorem ofNerve_toNerve (f : (((space M).cells 1 _⦋1⦌) _⦋0⦌) _⦋0⦌) : ofNerve (toNerve f) = f :=
  congrArg (fun t : (space M).cells 1 ⟶ (space M).cells 1 =>
    ((t.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) f) (cellsIso M).hom_inv_id

/-- Reading in the space and back changes nothing. -/
theorem toNerve_ofNerve (f : (((monoidNerve M) _⦋1⦌) _⦋0⦌) _⦋0⦌) : toNerve (ofNerve f) = f :=
  congrArg (fun t : monoidNerve M ⟶ monoidNerve M =>
    ((t.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) f) (cellsIso M).inv_hom_id

/-- The element of a 1-morphism. -/
noncomputable def val (f : (((space M).cells 1 _⦋1⦌) _⦋0⦌) _⦋0⦌) : M :=
  (monoidNerve.chain (toNerve f)).1 0 1

/-- The 1-morphism of an element. -/
noncomputable def arrow (x : M) : (((space M).cells 1 _⦋1⦌) _⦋0⦌) _⦋0⦌ :=
  ofNerve (monoidNerve.arrow x)

/-- The element of the 1-morphism of `x` is `x`. -/
theorem val_arrow (x : M) : val (arrow x) = x := by
  rw [val, arrow, toNerve_ofNerve, monoidNerve.chain_arrow]

/-- A 1-morphism is that of its element. -/
theorem arrow_val (f : (((space M).cells 1 _⦋1⦌) _⦋0⦌) _⦋0⦌) : arrow (val f) = f := by
  rw [arrow, val, monoidNerve.arrow_chain, ofNerve_toNerve]

/-- The 1-morphisms are the elements. -/
noncomputable def valEquiv : (((space M).cells 1 _⦋1⦌) _⦋0⦌) _⦋0⦌ ≃ M :=
  ⟨val, arrow, arrow_val, val_arrow⟩

/-- `f` is left adjoint to `g` exactly when their elements satisfy the unit and counit
inequalities. -/
theorem isAdjointPair_iff [MulLeftMono M] [MulRightMono M]
    (f g : (((space M).cells 1 _⦋1⦌) _⦋0⦌) _⦋0⦌) :
    AdmitsAdjoints.IsAdjointPair ((space M).cells 1) f g ↔
      1 ≤ val f * val g ∧ val g * val f ≤ 1 := by
  refine Iff.trans ⟨fun h => exists_simplex_edges_map (cellsIso M).hom
      (fun _ hω => UnitCounitCell.map (cellsIso M).hom hω) 1 2 2 3 f g h, fun h => ?_⟩
    (monoidNerve.exists_simplex_edges_iff
      (fun ω => (unitCounitCell_iff_adjunctionArrows ω).trans (monoidNerve.cell_iff ω))
      (toNerve f) (toNerve g))
  have h' := exists_simplex_edges_map (cellsIso M).inv
    (fun _ hω => UnitCounitCell.map (cellsIso M).inv hω) 1 2 2 3 _ _ h
  change AdmitsAdjoints.IsAdjointPair _ (ofNerve (toNerve f)) (ofNerve (toNerve g)) at h'
  rwa [ofNerve_toNerve, ofNerve_toNerve] at h'

/-- In the 2-category of unbounded monotone self-maps of the natural numbers the successor has
no right adjoint. -/
theorem not_exists_right_succ :
    ¬ ∃ r, AdmitsAdjoints.IsAdjointPair ((space UnboundedEnd).cells 1)
      (arrow UnboundedEnd.succ) r := by
  rintro ⟨r, hr⟩
  rw [isAdjointPair_iff, val_arrow] at hr
  exact UnboundedEnd.not_exists_right_adjoint_succ ⟨val r, hr⟩

/-- In that 2-category every 1-morphism has a left adjoint. -/
theorem exists_left (f : (((space UnboundedEnd).cells 1 _⦋1⦌) _⦋0⦌) _⦋0⦌) :
    ∃ l, AdmitsAdjoints.IsAdjointPair ((space UnboundedEnd).cells 1) l f := by
  obtain ⟨y, hy⟩ := UnboundedEnd.exists_left_adjoint (val f)
  exact ⟨arrow y, (isAdjointPair_iff _ _).2 (by rwa [val_arrow])⟩

end CobordismLurie.MonoidExample
