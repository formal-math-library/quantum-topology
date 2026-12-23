import Canon.AlgebraicTopology.Quasicategory.MarkedSimplicial.Bicartesian
import Canon.AlgebraicTopology.SimplicialSpace.CompleteSegal

universe u

open CategoryTheory Limits Simplicial Opposite

namespace CategoryTheory.NFoldSimplicialObject

variable {n : ℕ} {X Y X' Y' : NFoldSimplicialObject n DeltaGenerated.{u}}

/-- A square `t : X ⟶ Y`, `l : X ⟶ X'`, `r : Y ⟶ Y'`, `b : X' ⟶ Y'` of n-fold simplicial spaces
is a *homotopy pullback square* if it commutes and for every `k = (k_1, …, k_n)` the square of
spaces at level `k` is a homotopy pullback: the canonical map `X_k → Y_k ×ʰ_{Y'_k} X'_k`,
`x ↦ (t x, l x, constant path)`, is a weak homotopy equivalence.
See more: Lurie, On the classification of topological field theories, Definition 2.1.35,
unnumbered clause.
See more: Lurie, On the classification of topological field theories, Definition 2.1.35, third
sentence.
Catalogue: qt-def-homotopy-pullback-square-of-n-fold-simplicial-spaces. -/
def IsHomotopyPullback (t : X ⟶ Y) (l : X ⟶ X') (r : Y ⟶ Y') (b : X' ⟶ Y') : Prop :=
  ∃ w : t ≫ r = l ≫ b, ∀ k, DeltaGenerated.weakHomotopyEquivalences
    (DeltaGenerated.coreflectorAdjunction.homEquiv _ _ (TopCat.ofHom
      ((ContinuousMap.toHomotopyPullback (r.app k).hom.hom (b.app k).hom.hom).comp
        ⟨fun x => ⟨((t.app k).hom.hom x, (l.app k).hom.hom x),
          congrArg (fun φ : X ⟶ Y' => (φ.app k).hom.hom x) w⟩,
          ((t.app k).hom.hom.continuous.prodMk (l.app k).hom.hom.continuous).subtype_mk _⟩)))

end CategoryTheory.NFoldSimplicialObject

namespace SSet.CategoricalPattern

/-- The *canonical categorical pattern* `(M_S, T, ∅)` on `S`: every edge and every 2-simplex is
marked and there are no cone diagrams; `(Set⁺_Δ)_{/P}` is `(Set⁺_Δ)_{/S}` with the coCartesian
model structure.
See more: Lurie, Higher Algebra, Example B.0.21.
Catalogue: qt-def-canonical-categorical-pattern. -/
def canonical (S : SSet.{u}) : CategoricalPattern S where
  markedEdges := Set.univ
  markedTriangles := Set.univ
  degenerate_subset_markedEdges := Set.subset_univ _
  degenerate_subset_markedTriangles := Set.subset_univ _
  Index := PEmpty
  diagramBase := PEmpty.elim
  diagram := fun α => α.elim
  diagram_edge_mem := fun α => α.elim
  diagram_triangle_mem := fun α => α.elim

/-- The categorical pattern `P0 = (Δ⁰, Hom(Δ¹, Δ⁰), Hom(Δ², Δ⁰), ∅)` on `Δ⁰`: every edge and
2-simplex marked, no cone diagrams (the canonical pattern on `Δ⁰`); `(Set⁺_Δ)_{/P0} ≃ Set⁺_Δ`.
See more: Lurie, Higher Algebra, §B.1, unnumbered (within the statement of Lemma B.1.13).
Catalogue: qt-con-the-categorical-pattern-p0-with-set-p0-set. -/
def point : CategoricalPattern Δ[0] := canonical Δ[0]

variable {C : SSet.{u}} (P : CategoricalPattern C) (K : SSet.MarkedOver C Unit)

/-- The *coCartesian sections* of `π_α : K ×_C K_α^◁ → K_α^◁` (for `π : K → C` and the diagram
`p_α` of `P`): sections `s` of `π_α` carrying every edge to a `π_α`-coCartesian edge.
See more: Lurie, Higher Algebra, p. 1509, prose (in the proof of Theorem B.4.2).
Catalogue: qt-con-the-auxiliary-categorical-pattern-p-used-to-factor-the-funct. -/
def CocartesianSection (α : P.Index) : Type u :=
  {s : leftCone (P.diagramBase α) ⟶ pullback K.hom (P.diagram α) //
    s ≫ pullback.snd K.hom (P.diagram α) = 𝟙 _ ∧
      ∀ e, s.app _ e ∈ cocartesianEdges (pullback.snd K.hom (P.diagram α))}

/-- The categorical pattern `P'' = (M, π⁻¹ T, {p''_{α,s}})` on `K`, for a marked simplicial set
`(K, M)` over `(C, M_C)`: `(α, s)` ranges over `α ∈ A` and coCartesian sections `s` of `π_α`, and
`p''_{α,s}` is `K_α^◁ → K ×_C K_α^◁ → K`. The hypothesis `h` (each `p''_{α,s}` carries edges into
`M`) is what makes `P''` a categorical pattern.
See more: Lurie, Higher Algebra, p. 1509, prose (in the proof of Theorem B.4.2).
Catalogue: qt-con-the-auxiliary-categorical-pattern-p-used-to-factor-the-funct. -/
noncomputable def sectionPattern (h : ∀ α (s : P.CocartesianSection K α) e,
    (s.1 ≫ pullback.fst K.hom (P.diagram α)).app _ e ∈ K.marked ()) :
    CategoricalPattern K.obj where
  markedEdges := K.marked ()
  markedTriangles := {t | K.hom.app _ t ∈ P.markedTriangles}
  degenerate_subset_markedEdges := K.degenerate_subset ()
  degenerate_subset_markedTriangles _ ht :=
    P.degenerate_subset_markedTriangles (degenerate_app_apply ht _)
  Index := Σ α, P.CocartesianSection K α
  diagramBase a := P.diagramBase a.1
  diagram a := a.2.1 ≫ pullback.fst K.hom (P.diagram a.1)
  diagram_edge_mem a e := h a.1 a.2 e
  diagram_triangle_mem a t := by
    obtain ⟨α, s, hs, -⟩ := a
    have key : s ≫ pullback.fst K.hom (P.diagram α) ≫ K.hom = P.diagram α := by
      rw [pullback.condition, ← Category.assoc, hs, Category.id_comp]
    show (s ≫ pullback.fst K.hom (P.diagram α) ≫ K.hom).app _ t ∈ P.markedTriangles
    rw [key]
    exact P.diagram_triangle_mem α t

variable {S : SSet.{u}} {P' : CategoricalPattern S}

/-- Given `f : X → Y` in `(Set⁺_Δ)_{/P}`, an object `W` is *good* if postcomposition with `f`
induces a homotopy equivalence `mapping W X ⟶ mapping W Y` (a map with a two-sided homotopy
inverse).
The source fixes P-fibered `X`, `Y` and `f` satisfying (3) of Lemma B.2.4; the notion needs none.
See more: Lurie, Higher Algebra, §B.2, unnumbered (within the proof of Lemma B.2.4).
Catalogue: qt-def-good-object-relative-to-a-fixed-map-satisfying-condition-3-o. -/
def IsGood {X Y : P'.MarkedOver} (f : X ⟶ Y) (W : P'.MarkedOver) : Prop :=
  ∃ g : mapping W Y ⟶ mapping W X,
    Nonempty (SSet.Homotopy (SSet.MarkedOver.mappingPostcomp W.obj f.hom ≫ g) (𝟙 _)) ∧
      Nonempty (SSet.Homotopy (g ≫ SSet.MarkedOver.mappingPostcomp W.obj f.hom) (𝟙 _))

end SSet.CategoricalPattern

namespace CategoryTheory

/-- The tiers of Freed's ladder of objects: an element of a set, or an n-category for `n : ℕ`
(`nCategory 0` is a set, a 0-category).
See more: Freed, Remarks on Chern–Simons theory, footnote 6.
Catalogue: qt-def-category-number. -/
inductive CategoryLevel : Type where
  | setElement
  | nCategory (n : ℕ)

/-- The category number of a `CategoryLevel`: the level `n` has number `n` (so `nCategory 0`
has `0`), and an element of a set has `-1`.
See more: Freed, Remarks on Chern–Simons theory, footnote 6.
Catalogue: qt-def-category-number. -/
def CategoryLevel.categoryNumber (l : CategoryLevel) : ℤ :=
  CategoryLevel.casesOn l (-1) fun n => (n : ℤ)

end CategoryTheory
