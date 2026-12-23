import Canon.DerivedGeometry.DerivedStack
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.VertexSubcomplex

/-!
# The nerve of the shape of a product cone

A simplex of the nerve of the opposite of `ProductShape n` that does not start at the cone point is
degenerate on a factor.  So the full simplicial subset on the factors is the nerve of their
discrete category.

## Main results

* `DerivedGeometry.mem_vertexSubcomplex_productShape`: the degenerate simplices.
* `DerivedGeometry.exists_iso_factors`: the full simplicial subset on the factors.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat

noncomputable section

namespace DerivedGeometry

variable {n : ℕ}

/-- The vertex of a factor. -/
abbrev factorVertex (i : ULift.{u + 1} (Fin n)) :
    (nerve (ProductShape.{u} n)ᵒᵖ : SSet.{u + 1}) _⦋0⦌ :=
  nerveEquiv.symm (op (WithTerminal.incl.obj (Discrete.mk i)))

/-- The cone point. -/
abbrev coneVertex (n : ℕ) : (nerve (ProductShape.{u} n)ᵒᵖ : SSet.{u + 1}) _⦋0⦌ :=
  nerveEquiv.symm (op WithTerminal.star)

/-- The edge from the cone point to a factor. -/
abbrev coneLeg (i : ULift.{u + 1} (Fin n)) : SSet.Edge (coneVertex n) (factorVertex i) :=
  nerve.edgeMk (WithTerminal.starTerminal.from
    (WithTerminal.incl.obj (Discrete.mk i) : ProductShape.{u} n)).op

/-- The vertices are the cone point and the factors. -/
theorem eq_coneVertex_or_factorVertex (v : (nerve (ProductShape.{u} n)ᵒᵖ : SSet.{u + 1}) _⦋0⦌) :
    v = coneVertex n ∨ ∃ i, v = factorVertex i := by
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective v
  obtain ⟨⟨⟨i⟩⟩ | _⟩ := x
  · exact Or.inr ⟨i, rfl⟩
  · exact Or.inl rfl

/-- Morphisms out of a factor in the opposite shape stay there. -/
theorem eq_of_hom_incl {i : ULift.{u + 1} (Fin n)} {x : (ProductShape.{u} n)ᵒᵖ}
    (f : op (WithTerminal.incl.obj (Discrete.mk i) : ProductShape.{u} n) ⟶ x) :
    x = op (WithTerminal.incl.obj (Discrete.mk i)) := by
  obtain ⟨y⟩ := x
  cases y with
  | of j => exact congrArg op (congrArg WithTerminal.of (Discrete.ext (Discrete.eq_of_hom f.unop)))
  | star => exact (f.unop : PEmpty).elim

/-- A simplex starting at a factor is degenerate on it. -/
theorem eq_map_const_of_first {d : SimplexCategoryᵒᵖ}
    (b : (nerve (ProductShape.{u} n)ᵒᵖ : SSet.{u + 1}).obj d) {i : ULift.{u + 1} (Fin n)}
    (h : b.obj 0 = op (WithTerminal.incl.obj (Discrete.mk i))) :
    b = (nerve (ProductShape.{u} n)ᵒᵖ : SSet.{u + 1}).map
      (SimplexCategory.const d.unop ⦋0⦌ 0).op (factorVertex i) :=
  CategoryTheory.Functor.ext
    (fun j => eq_of_hom_incl (eqToHom h.symm ≫ b.map (homOfLE (Fin.zero_le j))))
    fun _ _ _ => Quiver.Hom.unop_inj (Subsingleton.elim _ _)

/-- A simplex not starting at the cone point is degenerate on a vertex. -/
theorem mem_vertexSubcomplex_productShape {d : SimplexCategoryᵒᵖ}
    (b : (nerve (ProductShape.{u} n)ᵒᵖ : SSet.{u + 1}).obj d)
    (h : (nerve (ProductShape.{u} n)ᵒᵖ : SSet.{u + 1}).map
      (SimplexCategory.const ⦋0⦌ d.unop 0).op b ≠ coneVertex n) :
    b ∈ (vertexSubcomplex (nerve (ProductShape.{u} n)ᵒᵖ)).obj d := by
  rcases eq_coneVertex_or_factorVertex ((nerve (ProductShape.{u} n)ᵒᵖ : SSet.{u + 1}).map
    (SimplexCategory.const ⦋0⦌ d.unop 0).op b) with e | ⟨i, e⟩
  · exact absurd e h
  · rw [eq_map_const_of_first b
      (congrArg (fun z : ComposableArrows (ProductShape.{u} n)ᵒᵖ 0 => z.obj 0) e)]
    exact (vertexSubcomplex _).map _ (mem_vertexSubcomplex _)

/-- The discrete category of the factors maps isomorphically onto the full simplicial subset on
the factors. -/
theorem exists_iso_factors {P : Set ((nerve (ProductShape.{u} n)ᵒᵖ : SSet.{u + 1}) _⦋0⦌)}
    (hP : ∀ v, v ∈ P ↔ ∃ i, v = factorVertex i) :
    ∃ j : nerve (Discrete (ULift.{u + 1} (Fin n)))ᵒᵖ ⟶
        (InfinityCat.fullSubcomplex (nerve (ProductShape.{u} n)ᵒᵖ) P : SSet.{u + 1}),
      IsIso j ∧ j ≫ (InfinityCat.fullSubcomplex _ P).ι =
        nerveMap (WithTerminal.incl (C := Discrete (ULift.{u + 1} (Fin n)))).op := by
  let incl := nerveMap (WithTerminal.incl (C := Discrete (ULift.{u + 1} (Fin n)))).op
  let j := SSet.Subcomplex.lift incl (range_le_fullSubcomplex (P := P) incl fun y =>
    (hP _).2 ⟨(nerveEquiv y).unop.as, ComposableArrows.ext₀ rfl⟩)
  have : ∀ d, IsIso (j.app d) := fun d => (isIso_iff_bijective _).2 ⟨fun x y e => by
    have e' : incl.app d x = incl.app d y := congrArg Subtype.val e
    have ho : ∀ i, x.obj i = y.obj i := fun i => Opposite.unop_injective
      (WithTerminal.of.inj (congrArg (fun z => (z.obj i).unop)
        (e' : (incl.app d x : ComposableArrows _ _) = incl.app d y)))
    exact CategoryTheory.Functor.ext ho fun _ _ _ => Quiver.Hom.unop_inj (Subsingleton.elim _ _),
    fun ⟨b, hb⟩ => by
      obtain ⟨i, hi⟩ := (hP _).1 (hb (SimplexCategory.const ⦋0⦌ d.unop 0))
      have e := eq_map_const_of_first b
        (congrArg (fun z : ComposableArrows (ProductShape.{u} n)ᵒᵖ 0 => z.obj 0) hi)
      let v : (nerve (Discrete (ULift.{u + 1} (Fin n)))ᵒᵖ : SSet.{u + 1}) _⦋0⦌ :=
        nerveEquiv.symm (op (Discrete.mk i))
      have hv : incl.app (op ⦋0⦌) v = factorVertex i := ComposableArrows.ext₀ rfl
      exact ⟨(nerve (Discrete (ULift.{u + 1} (Fin n)))ᵒᵖ : SSet.{u + 1}).map
        (SimplexCategory.const d.unop ⦋0⦌ 0).op v,
          Subtype.ext (by
            change incl.app d _ = b
            exact (NatTrans.naturality_apply incl _ v).trans ((congrArg _ hv).trans e.symm))⟩⟩

  exact ⟨j, NatIso.isIso_of_isIso_app j, SSet.Subcomplex.lift_ι _ _⟩

end DerivedGeometry
