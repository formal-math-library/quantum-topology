import Canon.CobordismLow.Structured.Proofs.Coproduct.ColourLocal
import Canon.CobordismLow.Structured.Proofs.Frames.OverContractible

/-!
# Frames and bordisms over the empty set

Bordisms with fields of a kind without values are bordisms coloured by no colour, so a map to
them out of a diagram without simplices is local.  Over the empty set of the base this is the
comparison of the orbits with the bordisms with fields of classes.

## Main results

* `CobordismLow.isLocal_fieldBord_of_isEmpty`: maps into bordisms with fields without values.
* `CobordismLow.isLocal_restrictMap_frameFieldMap_of_empty`: the comparison over the empty set.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord Canon.Bordism

namespace CobordismLow

variable {n : ℕ}

/-- A map from a diagram without simplices to the bordisms with fields of a kind without values is
local. -/
theorem isLocal_fieldBord_of_isEmpty {D : FieldType n} [IsEmpty D.Value] {L : Local.Diagram n}
    (α : L ⟶ Opens.fieldBord D) (hL : ∀ d l, IsEmpty ((L.obj d).obj l)) : Local.IsLocal α := by
  let χ : Coproduct.Colouring D 0 :=
    { colour := isEmptyElim
      continuous_colour := continuous_of_const fun v => isEmptyElim v }
  let j : L ⟶ Local.sigmaDiagram fun t => (χ.colourSub t).toDiagram :=
    { app := fun d =>
        { app := fun l => ↾fun x => ((hL d l).false x).elim
          naturality := fun l _ _ => ConcreteCategory.hom_ext _ _ fun x => ((hL d l).false x).elim }
      naturality := fun d _ _ => SSet.hom_ext fun l =>
        ConcreteCategory.hom_ext _ _ fun x => ((hL d l).false x).elim }
  have : IsIso j := by
    have : ∀ d, IsIso (j.app d) := fun d => by
      have : ∀ l, IsIso ((j.app d).app l) := fun l => (isIso_iff_bijective _).2
        ⟨fun x => ((hL d l).false x).elim, fun y => (y : Σ _ : Fin 0, _).1.elim0⟩
      exact NatIso.isIso_of_isIso_app _
    exact NatIso.isIso_of_isIso_app _
  have e : α = j ≫ Local.sigmaDesc fun t => (χ.colourSub t).ι := by
    ext d l x
    exact ((hL d l).false x).elim
  rw [e]
  exact (Local.isLocal_of_isIso j).comp χ.isLocal_sigmaDesc_colourSub

variable {P X : Type} [TopologicalSpace P] [TopologicalSpace X]
  [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) P] {π : C(P, X)}
  (A : SubMulAction (Matrix.orthogonalGroup (Fin n) ℝ) P) (hA : ∀ p, p ∉ A)
  (hmaps : Local.Sub.MapsInto (frameFieldMap (n := n) P) (pointOrbitsOver π (extSub ∅))
    (Opens.valueSub (structureClassType n P) (classesOver A)))

include hA in
/-- **Over the empty set** the map from the orbits to the bordisms with fields of classes is
local. -/
theorem isLocal_restrictMap_frameFieldMap_of_empty :
    Local.IsLocal (Local.Sub.restrictMap (frameFieldMap (n := n) P)
      (pointOrbitsOver π (extSub ∅)) (Opens.valueSub (structureClassType n P) (classesOver A))
      hmaps) := by
  let ι := mapPoint (n := n) (inclPoint A) (inclPoint_smul A)
  let hadm := isAdmissible_mapPoint (n := n) (inclPoint A) (inclPoint_smul A)
  let full := Opens.valueSub (structureClassType n A) fun x => classesOver A (ι x)
  have hfull : IsIso full.ι :=
    ⟨Local.Sub.lift (𝟙 _) full fun {_ _} _ p => classesOver_mapPoint A _, rfl, rfl⟩
  have hZ := Opens.isIso_restrictMap_fieldBordMap ι hadm (classesOver A)
    (isEmbedding_mapPoint_inclPoint A) (isAdmissible_of_mapPoint A)
    fun y hy => mem_range_mapPoint_inclPoint A y hy
  let Z := Local.Sub.restrictMap (Opens.fieldBordMap ι hadm) full _
    (Opens.mapsInto_fieldBordMap ι hadm (classesOver A))
  let α := Local.Sub.restrictMap (frameFieldMap (n := n) P)
      (pointOrbitsOver π (extSub ∅)) (Opens.valueSub (structureClassType n P) (classesOver A))
      hmaps
  have : IsEmpty (structureClassType n A).Value :=
    ⟨fun v => Quotient.inductionOn (motive := fun _ => False) v fun z => hA _ z.1.2⟩
  have hL : ∀ d l, IsEmpty (((pointOrbitsOver (n := n) π (extSub ∅)).toDiagram.obj d).obj l) :=
    fun d l => ⟨fun ⟨_, _, _, _, hu⟩ => hu (ExtSimplex.vertex 0)⟩
  have e : α = (α ≫ inv Z ≫ full.ι) ≫ inv full.ι ≫ Z := by simp
  show Local.IsLocal α
  rw [e]
  exact (isLocal_fieldBord_of_isEmpty _ hL).comp (Local.isLocal_of_isIso _)

end CobordismLow
