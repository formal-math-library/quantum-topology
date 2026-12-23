import Canon.CobordismGeneral.Values.Proofs.Exchange.Dictionary.Corners
import Canon.CobordismGeneral.Values.Proofs.Exchange.Words.Strict
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.PinnedPaths

/-!
# The components of word points

A point over two or three composable edges is in the component of a pair or a triple of objects
when its parts are in those of their factors, a column is in the component of a degenerate one
when one of its rows is in that of the mark, and a degenerate edge is in the component of the
empty word.  So the values of the members of an exchange are recognised among the words by their
parts.

## Main results

* `CobordismGeneral.Exchange.CompObj.π₀_mk_eq_of_parts`, `TripleObj.π₀_mk_eq_of_parts`.
* `CobordismGeneral.Exchange.π₀_mk_column_eq_of_row`, `π₀_mk_column_eq`: columns by one of their
  rows.
* `CobordismGeneral.Exchange.π₀_mk_degenerate_eq_empty`: degenerate edges.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge MonoidalCategory
  CartesianMonoidalCategory CobordismLow CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace CobordismGeneral.Exchange

section Parts

universe w v u

variable {K : Type u} [Category.{v} K] {Y : K ⥤ SimplicialObject (SimplicialObject SSet.{w})}
  {A B D : K}

/-- A point at a shape of pairs is known up to components by its two parts. -/
theorem ShapePair.π₀_mk_eq (s : ShapePair Y A B D) {p q : SimplexCategoryᵒᵖ}
    {u u' : (((Y.obj s.shape).obj p).obj q) _⦋0⦌}
    (h₁ : SSet.π₀.mk ((((Y.map s.fstMap).app p).app q).app (op ⦋0⦌) u) =
      SSet.π₀.mk ((((Y.map s.fstMap).app p).app q).app (op ⦋0⦌) u'))
    (h₂ : SSet.π₀.mk ((((Y.map s.sndMap).app p).app q).app (op ⦋0⦌) u) =
      SSet.π₀.mk ((((Y.map s.sndMap).app p).app q).app (op ⦋0⦌) u')) :
    SSet.π₀.mk u = SSet.π₀.mk u' :=
  (s.isPair p q).bijective_mapπ₀.1 (π₀_mk_prod_eq h₁ h₂)

variable {hY : IsSegalFamily Y}

/-- **Pairs by their parts.** A point in whose parts the factors of a pair lie is in the
component of the pair. -/
theorem CompObj.π₀_mk_eq_of_parts {s : ShapePair Y A B D} {a : ShapeBicat hY A}
    {b : ShapeBicat hY B} {d : ShapeBicat hY D} (w : CompObj hY s a b d)
    {u : levelPoint (Y.obj s.shape) 0}
    (h₁ : SSet.π₀.mk (mapPoint (Y.map s.fstMap) u) = SSet.π₀.mk a.mark)
    (h₂ : SSet.π₀.mk (mapPoint (Y.map s.sndMap) u) = SSet.π₀.mk b.mark) :
    SSet.π₀.mk u = SSet.π₀.mk w.pair.mark :=
  s.π₀_mk_eq (h₁.trans (congrArg (fun z => SSet.π₀.mk z.mark) w.fst_eq).symm)
    (h₂.trans (congrArg (fun z => SSet.π₀.mk z.mark) w.snd_eq).symm)

variable {C E T : K} {sl : ShapePair Y A B D} {sol : ShapePair Y D C T} {sr : ShapePair Y B C E}
  {sor : ShapePair Y A E T}

/-- A point at a shape of triples is known up to components by its three parts. -/
theorem ShapeTriple.π₀_mk_eq (τ : ShapeTriple Y sl sol sr sor) {p q : SimplexCategoryᵒᵖ}
    {u u' : (((Y.obj τ.shape).obj p).obj q) _⦋0⦌}
    (h₁ : SSet.π₀.mk ((((Y.map (τ.left ≫ sl.fstMap)).app p).app q).app (op ⦋0⦌) u) =
      SSet.π₀.mk ((((Y.map (τ.left ≫ sl.fstMap)).app p).app q).app (op ⦋0⦌) u'))
    (h₂ : SSet.π₀.mk ((((Y.map (τ.right ≫ sr.fstMap)).app p).app q).app (op ⦋0⦌) u) =
      SSet.π₀.mk ((((Y.map (τ.right ≫ sr.fstMap)).app p).app q).app (op ⦋0⦌) u'))
    (h₃ : SSet.π₀.mk ((((Y.map (τ.right ≫ sr.sndMap)).app p).app q).app (op ⦋0⦌) u) =
      SSet.π₀.mk ((((Y.map (τ.right ≫ sr.sndMap)).app p).app q).app (op ⦋0⦌) u')) :
    SSet.π₀.mk u = SSet.π₀.mk u' := by
  refine (τ.isPair p q).bijective_mapπ₀.1 (π₀_mk_prod_eq h₁ (sr.π₀_mk_eq ?_ ?_))
  · rw [Y.map_comp] at h₂
    exact h₂
  · rw [Y.map_comp] at h₃
    exact h₃

/-- **Triples by their parts.** A point in whose three parts the factors of a triple lie is in
the component of the triple. -/
theorem TripleObj.π₀_mk_eq_of_parts {τ : ShapeTriple Y sl sol sr sor} {a : ShapeBicat hY A}
    {b : ShapeBicat hY B} {c : ShapeBicat hY C} {d : ShapeBicat hY D} {e : ShapeBicat hY E}
    {t : ShapeBicat hY T} {l : CompObj hY sl a b d} {ol : CompObj hY sol d c t}
    {r : CompObj hY sr b c e} {or' : CompObj hY sor a e t} (z : TripleObj hY τ l ol r or')
    {u : levelPoint (Y.obj τ.shape) 0}
    (h₁ : SSet.π₀.mk (mapPoint (Y.map (τ.left ≫ sl.fstMap)) u) = SSet.π₀.mk a.mark)
    (h₂ : SSet.π₀.mk (mapPoint (Y.map (τ.right ≫ sr.fstMap)) u) = SSet.π₀.mk b.mark)
    (h₃ : SSet.π₀.mk (mapPoint (Y.map (τ.right ≫ sr.sndMap)) u) = SSet.π₀.mk c.mark) :
    SSet.π₀.mk u = SSet.π₀.mk z.triple.mark :=
  τ.π₀_mk_eq (h₁.trans (congrArg (fun z => SSet.π₀.mk z.mark) z.head_eq).symm)
    (h₂.trans (congrArg (fun z => SSet.π₀.mk z.mark) z.middle_eq).symm)
    (h₃.trans (congrArg (fun z => SSet.π₀.mk z.mark) z.last_eq).symm)

end Parts

section Triple

variable {W : SimplicialObject (SimplicialObject (SimplicialObject SSet.{0}))}

/-- **Columns by one of their rows**, over fibres whose columns at a vertex restrict by weak
equivalences. A column one of whose rows is in the component of a point is in that of the
degenerate column on the point. -/
theorem π₀_mk_column_eq_of_row {c : ChainShape (Objects W)} {b : ℕ}
    (s : ((((chainFibre W).obj c) _⦋0⦌) _⦋b⦌) _⦋0⦌) (i : Fin (b + 1))
    (hw : IsWeakEquivalence
      ((((chainFibre W).obj c) _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋b⦌ i).op))
    {m : levelPoint ((chainFibre W).obj c) 0}
    (h : SSet.π₀.mk (rowAt (SimplexCategory.const ⦋0⦌ ⦋b⦌ i) s) = SSet.π₀.mk m) :
    SSet.π₀.mk s = SSet.π₀.mk (rowAt (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0) m) := by
  refine hw.bijective_mapπ₀.1 ?_
  refine h.trans (congrArg SSet.π₀.mk ?_)
  let V := ((chainFibre W).obj c) _⦋0⦌
  change m = (V.map (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0).op ≫
    V.map (SimplexCategory.const ⦋0⦌ ⦋b⦌ i).op).app _ m
  rw [← V.map_comp, ← op_comp,
    Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋b⦌ i ≫ SimplexCategory.const ⦋b⦌ ⦋0⦌ 0) (𝟙 _),
    op_id, V.map_id]
  rfl

/-- **Degenerate edges are empty words** of word points, up to components. -/
theorem WordPoints.π₀_mk_degenerate_eq_empty (hW : IsTripleSegal W) {mark : Bool → Objects W}
    (T : WordPoints W mark) (s : Bool)
    (u : levelPoint ((chainFibre W).obj (pointShape (mark s))) 0) :
    SSet.π₀.mk (mapPoint ((chainFibre W).map (degenerateShape (mark s))) u) =
      SSet.π₀.mk ((T.wordSystem hW).empty s).mark := by
  let f : wordShape mark (ComposableArrows.mk₀ (⟨s⟩ : WordEnd)) ⟶ pointShape (mark s) :=
    ⟨𝟙 _, fun v => match v with | (0 : Fin 1) => rfl⟩
  have e := congrArg (fun z => SSet.π₀.mk z.mark)
    ((T.shapeMap_image hW _ f (degenerateShape (mark s))).trans
      (T.image_eq hW (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
        (by exact eq_oneWord (n := 0) (h := IsAlternating.zero s) rfl rfl rfl) _
        (WordPoints.oneShape 0 (IsAlternating.zero s))
        ((Category.comp_id _).trans (Category.id_comp _).symm)))
  refine Eq.trans ?_ e
  refine π₀_mk_app_eq (((((chainFibre W).map (degenerateShape (mark s))).app
    (op ⦋0⦌)).app (op ⦋0⦌))) ?_
  exact (isWeakEquivalence_toUnit_chainFibre hW (pointShape (mark s)) rfl _ _).bijective_mapπ₀.1
    rfl

end Triple

variable {Z : Local.Diagram 3} (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))

include hZ in
/-- **Columns by one of their rows.** A column of a fibre over a chain, one of whose rows is in
the component of a point, is in the component of the degenerate column on that point. -/
theorem π₀_mk_column_eq {c : ChainShape (Objects (diagramTriple Z))} {b : ℕ}
    (s : ((((chainFibre (diagramTriple Z)).obj c) _⦋0⦌) _⦋b⦌) _⦋0⦌) (i : Fin (b + 1))
    {m : levelPoint ((chainFibre (diagramTriple Z)).obj c) 0}
    (h : SSet.π₀.mk (rowAt (SimplexCategory.const ⦋0⦌ ⦋b⦌ i) s) = SSet.π₀.mk m) :
    SSet.π₀.mk s = SSet.π₀.mk (rowAt (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0) m) :=
  π₀_mk_column_eq_of_row s i (isWeakEquivalence_tripleCells_map_zero (hZ.2 (1 : ℕ)).1 c _) h

variable {mark : Bool → Objects (diagramTriple Z)} (T : WordPoints (diagramTriple Z) mark)

/-- **Degenerate edges are empty words**, up to components. -/
theorem π₀_mk_degenerate_eq_empty (s : Bool)
    (u : levelPoint ((chainFibre (diagramTriple Z)).obj (pointShape (mark s))) 0) :
    SSet.π₀.mk (mapPoint ((chainFibre (diagramTriple Z)).map (degenerateShape (mark s))) u) =
      SSet.π₀.mk ((T.wordSystem (isTripleSegal_diagramTriple hZ)).empty s).mark :=
  T.π₀_mk_degenerate_eq_empty (isTripleSegal_diagramTriple hZ) s u

end CobordismGeneral.Exchange
