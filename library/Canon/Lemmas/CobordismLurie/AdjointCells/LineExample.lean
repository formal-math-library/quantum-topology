import Canon.HigherCat.Adjoints
import Canon.Lemmas.HigherCat.AdjunctionUnit
import Canon.Lemmas.HigherCat.LineNerve

/-!
# The 1-morphisms of the 2-category of lines graded by a monoid

In the double nerve of the lines graded by a monoid `A`, over the field with two elements and
regarded as a 2-uple simplicial space, the 2-morphisms are not determined by their ends: there
are zero maps between any two lines.  So a unit and a counit exist for any two lines, while the
triangle identities single out the pairs of inverse degrees.

## Main results

* `CobordismLurie.LineExample.isAdjointPair_iff`: the adjoint pairs.
* `CobordismLurie.LineExample.exists_unit_counit`: units and counits exist for any two lines.
-/

namespace CobordismLurie.LineExample

universe u

open CategoryTheory Simplicial Opposite HigherCat

variable (A : Type u) [Monoid A]

/-- The double nerve of the lines graded by `A` as a 2-uple simplicial space. -/
abbrev space : NUpleSimplicialSpace.{u} 2 :=
  NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 (lineNerve A)

/-- The bisimplicial space of 1- and 2-morphisms of that space is the double nerve. -/
noncomputable def cellsIso : (space A).cells 1 ≅ lineNerve A :=
  NUpleSimplicialSpace.ofBisimplicialIso 0 1 (cellIndexFunctor 1 2)
    (NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl)) (lineNerve A)

variable {A}

/-- The degree of a 1-morphism. -/
noncomputable def val (f : (((space A).cells 1 _⦋1⦌) _⦋0⦌) _⦋0⦌) : A :=
  lineNerve.entry ((((cellsIso A).hom.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) f) 0 1

/-- The 1-morphism of a degree. -/
noncomputable def arrow (x : A) : (((space A).cells 1 _⦋1⦌) _⦋0⦌) _⦋0⦌ :=
  (((cellsIso A).inv.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) (lineNerve.arrow x)

/-- The degree of the 1-morphism of `x` is `x`. -/
theorem val_arrow (x : A) : val (arrow x) = x :=
  (congrArg (fun t : lineNerve A ⟶ lineNerve A => lineNerve.entry
    (((t.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) (lineNerve.arrow x)) 0 1)
      (cellsIso A).inv_hom_id).trans (lineNerve.entry_arrow x)

/-- A 1-morphism is that of its degree. -/
theorem arrow_val (f : (((space A).cells 1 _⦋1⦌) _⦋0⦌) _⦋0⦌) : arrow (val f) = f := by
  rw [arrow, val, lineNerve.arrow_entry]
  exact congrArg (fun t : (space A).cells 1 ⟶ (space A).cells 1 =>
    ((t.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) f) (cellsIso A).hom_inv_id

/-- The line of degree `x` is left adjoint to that of degree `y` exactly when `x` and `y` are
inverse to each other: a 2-morphism that satisfies a triangle identity is not zero. -/
theorem isAdjointPair_iff (f g : (((space A).cells 1 _⦋1⦌) _⦋0⦌) _⦋0⦌) :
    AdmitsAdjoints.IsAdjointPair ((space A).cells 1) f g ↔
      val f * val g = 1 ∧ val g * val f = 1 := by
  refine Iff.trans ⟨fun h => exists_simplex_edges_map (cellsIso A).hom
      (fun _ hω => UnitCounitCell.map (cellsIso A).hom hω) 1 2 2 3 f g h, fun h => ?_⟩
    (lineNerve.exists_simplex_edges_iff
      (fun ω => (unitCounitCell_iff_adjunctionArrows ω).trans (lineNerve.cell_iff ω))
      ((((cellsIso A).hom.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) f)
      ((((cellsIso A).hom.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) g))
  have h' := exists_simplex_edges_map (cellsIso A).inv
    (fun _ hω => UnitCounitCell.map (cellsIso A).inv hω) 1 2 2 3 _ _ h
  have hc : ∀ e : (((space A).cells 1 _⦋1⦌) _⦋0⦌) _⦋0⦌,
      (((cellsIso A).inv.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
        ((((cellsIso A).hom.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) e) = e := fun e =>
    congrArg (fun t : (space A).cells 1 ⟶ (space A).cells 1 =>
      ((t.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) e) (cellsIso A).hom_inv_id
  rw [hc, hc] at h'
  exact h'

/-- For any two lines there are a composite and 2-morphisms between an identity and it, in both
directions: candidates for a unit and a counit, zero maps. -/
theorem exists_unit_counit (x y : A) :
    ∃ ω : (((space A).cells 1 _⦋4⦌) _⦋0⦌) _⦋0⦌,
      edgeOf ((space A).cells 1) ω 1 2 = arrow x ∧ edgeOf ((space A).cells 1) ω 2 3 = arrow y ∧
        (∃ η : HoArrow ((space A).cells 1 _⦋1⦌), η.src = edgeOf ((space A).cells 1) ω 1 1 ∧
          η.tgt = edgeOf ((space A).cells 1) ω 1 3) ∧
        ∃ ε : HoArrow ((space A).cells 1 _⦋1⦌), ε.src = edgeOf ((space A).cells 1) ω 0 2 ∧
          ε.tgt = edgeOf ((space A).cells 1) ω 2 2 := by
  let ω := lineNerve.point (MonoidChain.ofList [y, x, y, x] 4)
  obtain ⟨-, h12, h23, -⟩ := MonoidChain.ofList_four_entries y x y x
  have hedge : ∀ (a b : Fin 5), a ≤ b → ∀ z, (MonoidChain.ofList [y, x, y, x] 4).1 a b = z →
      edgeOf (lineNerve A) ω a b = lineNerve.arrow z := fun a b hab z hz =>
    lineNerve.ext_one ((lineNerve.entry_edgeOf ω hab).trans (hz.trans
      (lineNerve.entry_arrow z).symm))
  refine ⟨(((cellsIso A).inv.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω, ?_, ?_, ?_, ?_⟩
  · rw [edgeOf_map, hedge 1 2 (by decide) x h12]
    rfl
  · rw [edgeOf_map, hedge 2 3 (by decide) y h23]
    rfl
  · obtain ⟨e, hes, het⟩ := lineNerve.exists_src_tgt (edgeOf (lineNerve A) ω 1 1)
      (edgeOf (lineNerve A) ω 1 3)
    exact ⟨e.map ((cellsIso A).inv.app (op ⦋1⦌)), by rw [HoArrow.src_map, hes, edgeOf_map],
      by rw [HoArrow.tgt_map, het, edgeOf_map]⟩
  · obtain ⟨e, hes, het⟩ := lineNerve.exists_src_tgt (edgeOf (lineNerve A) ω 0 2)
      (edgeOf (lineNerve A) ω 2 2)
    exact ⟨e.map ((cellsIso A).inv.app (op ⦋1⦌)), by rw [HoArrow.src_map, hes, edgeOf_map],
      by rw [HoArrow.tgt_map, het, edgeOf_map]⟩

end CobordismLurie.LineExample
