/-
Pointed actions along a map into a part of a symmetric monoidal family.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.SplitActions

/-!
# Pointed actions

A small family has at most one point of each colour.  For a map `t : L ⟶ E` and sets of inert
and marked edges of `L` a pointed action on an algebra `B` is a map on small families and `L` over the smash
product that is `B ∘ t` at the module colour, preserves inert edges, and sends marked edges at the
families of algebra colours to coCartesian edges: an object under the unit acting on `B`, pushed
along the marked edges (Lurie, *Higher algebra*, 5.3.1).

## Main definitions

* `FieldTheoryResults.DefectTriple.SmallFamily`.
* `FieldTheoryResults.DefectTriple.pointedActions`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-- The split families with at most one point of each colour. -/
def isSmall : ObjectProperty SplitFamily.{u} :=
  fun X => ∀ i j : Fin X.obj.points.1, (i ∈ X.obj.points.2 ↔ j ∈ X.obj.points.2) → i = j

/-- The category of small families. -/
abbrev SmallFamily : Type u := isSmall.{u}.FullSubcategory

/-- The inclusion of the small families. -/
abbrev smallInclusion : nerve SmallFamily.{u} ⟶ nerve SplitFamily.{u} :=
  nerveMap isSmall.ι

/-- The module colour, as a small family. -/
def smallModule : SmallFamily.{u} :=
  ⟨moduleColour, fun i j _ => Subsingleton.elim (α := Fin 1) i j⟩

/-- The members of small families, as pointed sets. -/
abbrev smallEnvelope : nerve SmallFamily.{u} ⟶ NFin.{u} :=
  smallInclusion ≫ nerveMap splitInclusion ≫ moduleEnvelope

variable {E L V : SSet.{u}} (p : E ⟶ NFin.{u}) (q : V ⟶ NFin.{u}) (t : L ⟶ E)
  (N M : Set (L _⦋1⦌))

/-- A map on small families and `L` preserves inert edges, the inert ones of `L` being those in
`N`, and pushes the families of algebra colours along the marked edges. -/
def IsPointedAction (g : nerve SmallFamily.{u} ⊗ L ⟶ V) : Prop :=
  (∀ (e : (nerve SmallFamily.{u}) _⦋1⦌), ∀ l ∈ N,
    IsCoCartesianEdge moduleEnvelope ((smallInclusion ≫ nerveMap splitInclusion).app _ e) →
      IsCoCartesianEdge q (g.app _ (e, l))) ∧
  ∀ (x : SmallFamily.{u}), IsAlgebraFamily x.obj → ∀ l ∈ M,
    IsCoCartesianEdge q (g.app _ ((nerve SmallFamily.{u}).σ 0 (nerveEquiv.symm x), l))

/-- The edges over inert edges. -/
abbrev inertOver : Set (L _⦋1⦌) :=
  {l | IsCoCartesianEdge p (t.app _ l)}

/-- The pointed actions on `B` along `t`. -/
abbrev pointedActions (B : E ⟶ V) :
    ((ihom (nerve SmallFamily.{u} ⊗ L)).obj V).Subcomplex :=
  relativeSections q (nerve SmallFamily.{u} ◁ t ≫ smashProj smallEnvelope p)
    (IsPointedAction q N M) (lift (SSet.const (nerveEquiv.symm smallModule.{u})) (𝟙 L))
    (t ≫ B)

end FieldTheoryResults.DefectTriple

end
