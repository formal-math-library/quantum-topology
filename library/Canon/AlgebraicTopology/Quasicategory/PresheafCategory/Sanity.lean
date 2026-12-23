/-
Tests for the presheaf ∞-category `SSet.presheaves`.
-/
import Canon.AlgebraicTopology.Quasicategory.PresheafCategory
import Canon.Lemmas.InfinityCat.KanNerveHomotopy
import Canon.Lemmas.InfinityCat.PresheafValues
import Canon.Models.CoherentNerve.KanNerve
import Canon.Models.PresheafInterval

/-!
# Tests for `SSet.presheaves`

Here `S` is the ∞-category of spaces `SSet.kanComplexNerve`, and `F(c)` is the Kan complex
`SSet.presheaves.valueAt F c` that a presheaf `F` on `C` assigns to a vertex `c` of `C`.

* `Pre(C)` is an ∞-category, for every simplicial set `C` (`quasicategory_presheaves`), and its
  objects are the functors `Cᵒᵖ ⟶ S` (`homOfVertex_presheaves_bijective`); among them are the
  constant presheaves at every space (`exists_presheaf_valueAt_eq`).
* Variance: a presheaf `F` on `C` takes an edge `c ⟶ c'` of `C` to a restriction map
  `F(c') ⟶ F(c)` (`nonempty_hom_valueAt_of_edge`), and presheaves on `D` restrict to presheaves
  on `C` along a map `C ⟶ D` (`exists_hom_presheaves_valueAt_eq`). On the interval `Δ¹` there
  is a presheaf with `F(0)` not empty and `F(1)` empty, the presheaf that the vertex `0`
  represents (`exists_presheaf_nonempty_zero_isEmpty_one`), and there is no presheaf with
  `F(0)` empty and `F(1)` not empty (`not_exists_presheaf_isEmpty_zero_nonempty_one`), although
  there is such a covariant functor, the arrow `∅ ⟶ Δ⁰` of `S`
  (`exists_functor_isEmpty_zero_nonempty_one`).
* The target `S`: the values of a presheaf are Kan complexes (`kanComplex_valueAt`). The
  2-simplices of `S` are the triangles of maps of Kan complexes that commute up to a chosen
  homotopy (`exists_two_simplex_kanComplexNerve_iff`), and `Pre(Δ⁰)` has a 2-simplex that is a
  homotopy between two different maps (`exists_two_simplex_presheaves_point`); with the nerve
  of the category of Kan complexes in place of `S` there would be none.
* Values: presheaves on the point are spaces, evaluation at the vertex being an isomorphism
  `Pre(Δ⁰) ≅ S` (`isIso_evalAt_presheaves_point`, `nonempty_presheaves_point_iso`), and the
  objects of `Pre(Δ⁰)` are the Kan complexes (`existsUnique_presheaf_point_valueAt_eq`); so
  `Pre(Δ⁰)` is not a point (`not_nonempty_isTerminal_presheaves_point`), whereas there is
  exactly one presheaf on the empty simplicial set
  (`nonempty_isTerminal_presheaves_of_isInitial`).
-/

namespace SSet.PresheafCategorySanity

universe u

open CategoryTheory Simplicial MonoidalCategory Limits SimplicialCategory Opposite

/-- `Pre(C)` is an ∞-category: the simplicial set of maps into the quasi-category `S` of spaces
is a quasi-category. -/
theorem quasicategory_presheaves (C : SSet.{u + 1}) : (presheaves.{u} C).Quasicategory := by
  have := quasicategory_kanComplexNerve.{u}
  infer_instance

/-- The objects of `Pre(C)` are the presheaves of spaces on `C`: reading a vertex as a map is a
bijection from the vertices of `Pre(C)` to the maps of simplicial sets `Cᵒᵖ ⟶ S`. -/
theorem homOfVertex_presheaves_bijective (C : SSet.{u + 1}) :
    Function.Bijective
      (homOfVertex : (presheaves.{u} C) _⦋0⦌ → (C.op ⟶ kanComplexNerve.{u})) :=
  homOfVertex_bijective _ _

/-- The value of a presheaf at a vertex `c` is the value of the functor on `Cᵒᵖ` at `c`, as
a vertex of `Cᵒᵖ`. -/
theorem valueAt_eq_kanValueAt {C : SSet.{u + 1}} (F : (presheaves.{u} C) _⦋0⦌) (c : C _⦋0⦌) :
    presheaves.valueAt F c = kanValueAt F (opObjEquiv.symm c) :=
  rfl

/-- Constant presheaves: for every space `x` there is a presheaf on `C` whose value at every
vertex of `C` is the Kan complex of `x`. -/
theorem exists_presheaf_valueAt_eq (C : SSet.{u + 1}) (x : kanComplexNerve.{u} _⦋0⦌) :
    ∃ F : (presheaves.{u} C) _⦋0⦌, ∀ c : C _⦋0⦌, presheaves.valueAt F c = (x.obj ⟨⟨0⟩⟩).obj :=
  ⟨diagramVertex (const x), fun c => by
    rw [valueAt_eq_kanValueAt, kanValueAt_diagramVertex, const_app_vertex]⟩

/-- Presheaves are contravariant: a presheaf `F` on `C` takes an edge `c ⟶ c'` of `C` to a map
of Kan complexes `F(c') ⟶ F(c)`. -/
theorem nonempty_hom_valueAt_of_edge {C : SSet.{u + 1}} (F : (presheaves.{u} C) _⦋0⦌)
    {c c' : C _⦋0⦌} (e : Edge c c') :
    Nonempty (presheaves.valueAt F c' ⟶ presheaves.valueAt F c) :=
  nonempty_hom_kanValueAt_op_of_edge F e

/-- Restriction along a map `f : C ⟶ D`: there is a map of simplicial sets `Pre(D) ⟶ Pre(C)`
that takes a presheaf `F` on `D` to a presheaf on `C` whose value at each vertex `c` of `C` is
`F(f(c))`. -/
theorem exists_hom_presheaves_valueAt_eq {C D : SSet.{u + 1}} (f : C ⟶ D) :
    ∃ r : presheaves.{u} D ⟶ presheaves.{u} C, ∀ (F : (presheaves.{u} D) _⦋0⦌) (c : C _⦋0⦌),
      presheaves.valueAt (r.app _ F) c = presheaves.valueAt F (f.app _ c) :=
  ⟨(MonoidalClosed.pre (opFunctor.map f)).app _, fun F c => by
    rw [valueAt_eq_kanValueAt, valueAt_eq_kanValueAt, kanValueAt_pre_app, opFunctor_map,
      Equiv.apply_symm_apply]⟩

/-- On the interval `Δ¹` there is a presheaf `F` with `F(0)` not empty and `F(1)` empty: on
objects, the presheaf represented by the vertex `0`, with its restriction map `∅ ⟶ Δ⁰` along
the edge `0 ⟶ 1`. -/
theorem exists_presheaf_nonempty_zero_isEmpty_one :
    ∃ F : (presheaves.{u} Δ[1]) _⦋0⦌,
      Nonempty ((presheaves.valueAt F (stdSimplex.obj₀Equiv.symm 0)) _⦋0⦌) ∧
        IsEmpty ((presheaves.valueAt F (stdSimplex.obj₀Equiv.symm 1)) _⦋0⦌) :=
  ⟨pointOverZero, nonempty_kanValueAt_pointOverZero_zero, isEmpty_kanValueAt_pointOverZero_one⟩

/-- There is a covariant functor `G` from the interval `Δ¹` to `S` with `G(0)` empty and `G(1)`
not empty: the arrow `∅ ⟶ Δ⁰` of `S`. -/
theorem exists_functor_isEmpty_zero_nonempty_one :
    ∃ G : ((ihom (Δ[1] : SSet.{u + 1})).obj kanComplexNerve.{u}) _⦋0⦌,
      IsEmpty ((kanValueAt G (stdSimplex.obj₀Equiv.symm 0)) _⦋0⦌) ∧
        Nonempty ((kanValueAt G (stdSimplex.obj₀Equiv.symm 1)) _⦋0⦌) :=
  ⟨emptyToPointArrow, isEmpty_kanValueAt_emptyToPointArrow_zero,
    nonempty_kanValueAt_emptyToPointArrow_one⟩

/-- No presheaf `F` on the interval `Δ¹` has `F(0)` empty and `F(1)` not empty, the values of
the covariant functor of `exists_functor_isEmpty_zero_nonempty_one`: the restriction map along
the edge `0 ⟶ 1` would be a map from `F(1)` to the empty `F(0)`. -/
theorem not_exists_presheaf_isEmpty_zero_nonempty_one :
    ¬ ∃ F : (presheaves.{u} Δ[1]) _⦋0⦌,
      IsEmpty ((presheaves.valueAt F (stdSimplex.obj₀Equiv.symm 0)) _⦋0⦌) ∧
        Nonempty ((presheaves.valueAt F (stdSimplex.obj₀Equiv.symm 1)) _⦋0⦌) := by
  rintro ⟨F, h0, ⟨v⟩⟩
  obtain ⟨f⟩ := nonempty_hom_valueAt_of_edge F stdSimplexOneEdge
  exact h0.false (f.app _ v)

/-- The values of a presheaf are Kan complexes: the objects of `S` are the Kan complexes, not
all simplicial sets. -/
theorem kanComplex_valueAt {C : SSet.{u + 1}} (F : (presheaves.{u} C) _⦋0⦌) (c : C _⦋0⦌) :
    KanComplex (presheaves.valueAt F c) :=
  (((evalAt kanComplexNerve.{u} (opObjEquiv.symm c)).app _ F).obj ⟨⟨0⟩⟩).property

/-- The 2-simplices of `S` are the triangles of maps of Kan complexes that commute up to a
chosen homotopy. Two maps `f g : X ⟶ Y` of Kan complexes are the faces opposite to the vertices
`1` and `2` of a 2-simplex of `S` whose face opposite to the vertex `0` is the identity of `Y`
exactly when there is a homotopy from `f` to `g`: an edge, from `f` to `g`, of the simplicial
set of maps from `X` to `Y`. -/
theorem exists_two_simplex_kanComplexNerve_iff
    {X Y : ObjectProperty.FullSubcategory fun K : SSet.{u} => KanComplex K} (f g : X ⟶ Y) :
    (∃ T : kanComplexNerve.{u} _⦋2⦌,
        kanComplexNerve.{u}.δ 0 T =
          (CoherentNerve.ofNerve _).app (op ⦋1⦌) (ComposableArrows.mk₁ (𝟙 Y)) ∧
        kanComplexNerve.{u}.δ 1 T =
          (CoherentNerve.ofNerve _).app (op ⦋1⦌) (ComposableArrows.mk₁ f) ∧
        kanComplexNerve.{u}.δ 2 T =
          (CoherentNerve.ofNerve _).app (op ⦋1⦌) (ComposableArrows.mk₁ g)) ↔
      ∃ e : (sHom X.obj Y.obj) _⦋1⦌,
        (sHom X.obj Y.obj).δ 1 e = homEquiv' X.obj Y.obj f.hom ∧
          (sHom X.obj Y.obj).δ 0 e = homEquiv' X.obj Y.obj g.hom :=
  CoherentNerve.exists_two_simplex_iff f g

/-- Presheaves on the point are spaces: evaluation at the vertex of `Δ⁰` is an isomorphism of
simplicial sets from `Pre(Δ⁰)` to `S`. -/
theorem isIso_evalAt_presheaves_point :
    IsIso (evalAt kanComplexNerve.{u} (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 0)) :
      presheaves.{u} Δ[0] ⟶ kanComplexNerve.{u}) :=
  isIso_evalAt_of_isTerminal isTerminalStdSimplexZeroOp _ _

/-- `Pre(Δ⁰)` is isomorphic to the ∞-category of spaces. -/
theorem nonempty_presheaves_point_iso :
    Nonempty (presheaves.{u} Δ[0] ≅ kanComplexNerve.{u}) := by
  have := isIso_evalAt_presheaves_point.{u}
  exact ⟨asIso (evalAt kanComplexNerve.{u} (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 0)))⟩

/-- `Pre(Δ⁰)` sees homotopies: it has a 2-simplex whose face opposite to the vertex `0` is
degenerate and whose faces opposite to the vertices `1` and `2` are different edges. Under the
isomorphism `Pre(Δ⁰) ≅ S` it is a homotopy between two different maps of Kan complexes, the
constant maps of the singular complex of the real line at `0` and at `1`. With the nerve of the
category of Kan complexes in place of `S` there is no such 2-simplex: it would be a commutative
triangle of maps `g`, `𝟙`, `f`, so that `f = g`. -/
theorem exists_two_simplex_presheaves_point :
    ∃ (T : (presheaves.{u} Δ[0]) _⦋2⦌) (v : (presheaves.{u} Δ[0]) _⦋0⦌),
      (presheaves.{u} Δ[0]).δ 0 T = (presheaves.{u} Δ[0]).σ 0 v ∧
        (presheaves.{u} Δ[0]).δ 1 T ≠ (presheaves.{u} Δ[0]).δ 2 T := by
  have := isIso_evalAt_presheaves_point.{u}
  exact exists_two_simplex_of_injective
    (inv (evalAt kanComplexNerve.{u} (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 0))))
    (ConcreteCategory.bijective_of_isIso _).1 exists_two_simplex_kanComplexNerve

/-- The presheaves on the point are the Kan complexes: for every Kan complex `K` there is
exactly one presheaf on `Δ⁰` whose value at the vertex of `Δ⁰` is `K`. -/
theorem existsUnique_presheaf_point_valueAt_eq (K : SSet.{u}) [KanComplex K] :
    ∃! F : (presheaves.{u} Δ[0]) _⦋0⦌,
      presheaves.valueAt F (stdSimplex.obj₀Equiv.symm 0) = K := by
  have hK : presheaves.valueAt
      (diagramVertex (const (kanComplexNerve.ofKanComplex ⟨K, inferInstance⟩)) :
        (presheaves.{u} Δ[0]) _⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = K := by
    rw [valueAt_eq_kanValueAt, kanValueAt_diagramVertex, const_app_vertex]
    rfl
  refine ⟨_, hK, fun F hF => ?_⟩
  have := isIso_evalAt_presheaves_point.{u}
  apply (ConcreteCategory.bijective_of_isIso ((evalAt kanComplexNerve.{u}
    (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 0))).app (Opposite.op ⦋0⦌))).1
  exact vertex_ext _ _ (ObjectProperty.FullSubcategory.ext (hF.trans hK.symm))

/-- `Pre(Δ⁰)` is not a point: the constant presheaves at the point and at the empty space are
two different objects. -/
theorem not_nonempty_isTerminal_presheaves_point :
    ¬ Nonempty (IsTerminal (presheaves.{u} Δ[0])) := by
  rintro ⟨hT⟩
  have h : (diagramVertex (const pt.{u}) : (presheaves.{u} Δ[0]) _⦋0⦌) =
      diagramVertex (const emptyV.{u}) :=
    yonedaEquiv.symm.injective (hT.hom_ext _ _)
  have h' := congrArg (fun F => kanValueAt F (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 0))) h
  simp only [kanValueAt_diagramVertex, const_app_vertex] at h'
  have v : ((pt.{u}.obj ⟨⟨0⟩⟩).obj) _⦋0⦌ := (stdSimplex.obj₀Equiv.symm 0 : Δ[0] _⦋0⦌)
  rw [h'] at v
  exact (v : PEmpty).elim

/-- There is exactly one presheaf on the empty simplicial set: `Pre(∅)` is a point. -/
theorem nonempty_isTerminal_presheaves_of_isInitial {E : SSet.{u + 1}} (hE : IsInitial E) :
    Nonempty (IsTerminal (presheaves.{u} E)) :=
  ⟨isTerminalIhomOfIsInitial (isInitialOp hE) _⟩

end SSet.PresheafCategorySanity
