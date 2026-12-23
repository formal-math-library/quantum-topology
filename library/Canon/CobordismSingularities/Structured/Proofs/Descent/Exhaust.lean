import Canon.CobordismLow.Structured.Proofs.Assembly.Exhaust
import Canon.CobordismLow.Structured.Proofs.Assembly.Glue
import Canon.CobordismLow.Structured.Proofs.Tower.Robust

/-!
# Exhaustion by finite subcomplexes inside a class of families

Let `W` be a class of families of bordisms with fields kept by trimmings and let the values have
images in a Hausdorff CW complex.  Halving the intervals makes a family tame, so its images lie in
a finite subcomplex.  Hence the members of `W` over finite subcomplexes include locally in `W`.

## Main definitions

* `CobordismSingularities.Descent.valuesIn f W T`: the members of `W` with images in `T`.

## Main results

* `CobordismSingularities.Descent.isLocal_finiteSub_inter`: finite subcomplexes exhaust `W`.
* `CobordismSingularities.Descent.valuesIn_mono`, `inter_valuesIn_le`: the parts over subsets.
* `CobordismSingularities.Descent.isLocal_iUnion_valuesIn`: the same inside the diagram `W`.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat Topology CobordismLow
open CobordismLow.Tower (IsTrimClosed halve isLocal_halve finiteSub)
open Topology.RelCWComplex (cell)

noncomputable section

namespace CobordismSingularities.Descent

variable {n : ℕ} {D : FieldType n} {Y : Type} [TopologicalSpace Y] (f : C(D.Value, Y))

/-- Families with values in a prescribed set keep them under trimming. -/
theorem isTrimClosed_valueSub (p : D.Value → Prop) : IsTrimClosed (Opens.valueSub D p) := by
  intro d L r x h q
  obtain ⟨β, hβ⟩ := mem_iUnion.1 q.2
  exact h ⟨q.1, mem_iUnion.2 ⟨β, (Tower.mem_trim_part_iff.1 hβ).2⟩⟩

variable [CWComplex (univ : Set Y)]

/-- The families over finite subcomplexes are kept by trimming. -/
theorem isTrimClosed_finiteSub : IsTrimClosed (finiteSub f) :=
  fun r _ ⟨S, h⟩ => ⟨S, isTrimClosed_valueSub _ r h⟩

variable [T2Space Y] {W : Local.Sub (Opens.fieldBord D)}

/-- **Finite subcomplexes exhaust a class kept by trimmings**: its members over finite
subcomplexes include locally in it. -/
theorem isLocal_finiteSub_inter (hW : IsTrimClosed W) :
    Local.IsLocal (Local.Sub.homOfLE (Local.Sub.inter_le_right (finiteSub f) W)) := by
  have htame : ∀ {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
      {x : ((Opens.fieldBord D).obj d).obj L},
      (finiteSub f).Mem (Tower.trim (Tower.halfScale L.unop.len) x) := fun {d L x} => by
    have ht : Tower.IsTame (Tower.trim (Tower.halfScale L.unop.len) x) :=
      ⟨x, Tower.halfScale _, fun s => show (1 / 2 : ℝ) < 1 by norm_num, rfl⟩
    obtain ⟨S, hS, hx⟩ := ht.exists_cellUnion_value f
    exact ⟨⟨S, hS⟩, hx⟩
  exact Local.IsLocal.of_comp_comp (α := Local.Sub.homOfLE (Local.Sub.inter_le_right _ W))
    (β := halve W (Local.Sub.inter (finiteSub f) W) fun h => ⟨htame, hW _ h⟩)
    (isLocal_halve (V := Local.Sub.inter (finiteSub f) W) fun r _ h =>
      ⟨isTrimClosed_finiteSub f r h.1, hW r h.2⟩) (isLocal_halve hW)

omit [T2Space Y] [CWComplex (univ : Set Y)] in
/-- The members of `W` all of whose values have images in `T`. -/
def valuesIn (W : Local.Sub (Opens.fieldBord D)) (T : Set Y) : Local.Sub W.toDiagram :=
  Local.Sub.preimage W.ι (Opens.valueSub D fun v => f v ∈ T)

omit [T2Space Y] [CWComplex (univ : Set Y)] in
/-- The members over a smaller set are fewer. -/
theorem valuesIn_mono (W : Local.Sub (Opens.fieldBord D)) : Monotone (valuesIn f W) :=
  fun _ _ h _ _ _ hz p => h (hz p)

omit [T2Space Y] [CWComplex (univ : Set Y)] in
/-- The members over two sets lie over their intersection. -/
theorem inter_valuesIn_le (W : Local.Sub (Opens.fieldBord D)) (S T : Set Y) :
    Local.Sub.inter (valuesIn f W S) (valuesIn f W T) ≤ valuesIn f W (S ∩ T) :=
  fun _ _ _ hz p => ⟨hz.1 p, hz.2 p⟩

/-- **Exhaustion inside a class.** The members over finite subcomplexes include locally in the
diagram of the class. -/
theorem isLocal_iUnion_valuesIn (hW : IsTrimClosed W) :
    Local.IsLocal (Local.Sub.iUnion
      fun S : {S : Finset (Σ m, cell (univ : Set Y) m) // IsClosedCells S} =>
        valuesIn f W (cellUnion S.1)).ι := by
  let U := Local.Sub.iUnion
    fun S : {S : Finset (Σ m, cell (univ : Set Y) m) // IsClosedCells S} =>
      valuesIn f W (cellUnion S.1)
  let e : U.toDiagram ⟶ (Local.Sub.inter (finiteSub f) W).toDiagram :=
    Local.Sub.lift (U.ι ≫ W.ι) _ fun z => ⟨z.2, z.1.2⟩
  have : IsIso e := Local.Sub.isIso_lift _ _ _
    (fun {_ _} a b h => Subtype.ext (Subtype.ext h)) fun z hz => ⟨⟨⟨z, hz.2⟩, hz.1⟩, rfl⟩
  have he : e ≫ Local.Sub.homOfLE (Local.Sub.inter_le_right (finiteSub f) W) = U.ι := rfl
  show Local.IsLocal U.ι
  rw [← he]
  exact (Local.isLocal_of_isIso e).comp (isLocal_finiteSub_inter f hW)

end CobordismSingularities.Descent
