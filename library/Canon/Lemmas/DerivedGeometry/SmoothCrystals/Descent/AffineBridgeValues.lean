import Canon.DerivedGeometry.QuasiCoherentComplexes

/-!
# Values of maps of tuples on global sections

The value at one position of a map of tuples on homogeneous global sections at all positions of
the source is a global section, whatever the map of schemes; composites with a single position in
the source have no signs.

## Main definitions and results

* `AlgebraicGeometry.Scheme.KFlatTuple.topValue`: the value;
* `topValue_smul`, `topValue_add`: its rules;
* `AlgebraicGeometry.Scheme.KFlatTuple.app_comp`: composites with one position in the source.
-/

universe u

noncomputable section

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.Scheme.KFlatTuple

variable {S : Scheme.{u}} {P : ObjectProperty (Over S)} {A B C : KFlatTuple P}

/-- The value of a map of tuples at a position on global sections at the positions of the
source. -/
def topValue (f : A ⟶ B) (j : Fin B.arity) (y : ∀ i, GradedSection (A.complex i).obj ⊤) (n : ℤ) :
    Γ((B.complex j).obj.X n, ⊤) :=
  (f.map j).app ⊤ (fun a => y a.1) n

/-- With one position in the source a composite takes sections to the values at the values,
without signs. -/
theorem app_comp [Subsingleton (Fin A.arity)] (f : A ⟶ B) (g : B ⟶ C) (l : Fin C.arity)
    (U : A.base.obj.left.Opens) (y : ∀ i, GradedSection (A.complex i).obj U) (n : ℤ) :
    ((f ≫ g).map l).app U (fun a => y a.1) n =
      (g.map l).app (f.base.left ⁻¹ᵁ U) (fun j => (f.map j.1).out U fun a => y a.1) n := by
  refine Eq.trans (congrArg (fun t : ℤˣ => t • (g.map l).app (f.base.left ⁻¹ᵁ U)
      (ComplexMultilinearMap.innerValues (fiberEquiv f.index g.index l) (fun j => f.map j.1) U
        (fun a => y a.1)) n) ?_) (one_smul ℤˣ _)
  rw [koszulExponent_eq_zero _ _ fun p q h _ =>
    h.ne (Subtype.ext (Subsingleton.elim q.1 p.1)), Int.negOnePow_zero]

/-- The value is additive at a position over the target position. -/
theorem topValue_add (f : A ⟶ B) (j : Fin B.arity) {i : Fin A.arity} (hi : f.index i = some j)
    (y : ∀ i, GradedSection (A.complex i).obj ⊤) (m : ℤ) (v w : Γ((A.complex i).obj.X m, ⊤))
    (n : ℤ) :
    topValue f j (Function.update y i ⟨m, v + w⟩) n =
      topValue f j (Function.update y i ⟨m, v⟩) n +
        topValue f j (Function.update y i ⟨m, w⟩) n := by
  simp only [topValue]
  have e : ∀ z : GradedSection (A.complex i).obj ⊤,
      (fun a : {a : Fin A.arity // f.index a = some j} => Function.update y i z a.1) =
        Function.update (fun a : {a : Fin A.arity // f.index a = some j} => y a.1) ⟨i, hi⟩ z :=
    fun z => Function.update_comp_eq_of_injective' y Subtype.val_injective ⟨i, hi⟩ z
  rw [e, e, e]
  exact (f.map j).map_add ⊤ _ ⟨i, hi⟩ m v w n

/-- The value is linear along the map of schemes at a position over the target position. -/
theorem topValue_smul (f : A ⟶ B) (j : Fin B.arity) {i : Fin A.arity} (hi : f.index i = some j)
    (y : ∀ i, GradedSection (A.complex i).obj ⊤) (m : ℤ) (r : Γ(A.base.obj.left, ⊤))
    (v : Γ((A.complex i).obj.X m, ⊤)) (n : ℤ) :
    topValue f j (Function.update y i ⟨m, r • v⟩) n =
      (show Γ(B.base.obj.left, ⊤) from f.base.left.appTop r) •
        topValue f j (Function.update y i ⟨m, v⟩) n := by
  simp only [topValue]
  have e : ∀ z : GradedSection (A.complex i).obj ⊤,
      (fun a : {a : Fin A.arity // f.index a = some j} => Function.update y i z a.1) =
        Function.update (fun a : {a : Fin A.arity // f.index a = some j} => y a.1) ⟨i, hi⟩ z :=
    fun z => Function.update_comp_eq_of_injective' y Subtype.val_injective ⟨i, hi⟩ z
  rw [e, e]
  exact (f.map j).map_smul ⊤ _ ⟨i, hi⟩ m r v n

end AlgebraicGeometry.Scheme.KFlatTuple

end
