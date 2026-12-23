import Canon.CobordismLow.Structured.Proofs.Frames.Pairing
import Canon.CobordismLow.Structured.Proofs.SmallSimplices.OpenCover

/-!
# Bordisms with fields and simplices of a space

A continuous map `q : D.Value × P → E.Value` that keeps admissibility turns a family with fields
of kind `D` and a family of points of `P` over the same simplex into a family with fields of kind
`E`.  With simplices of `P` on extended simplices this is a natural pairing of diagrams, also
between subdiagrams that it respects.

## Main definitions

* `CobordismSingularities.Collar.pairField q hq u σ`: the paired family.
* `CobordismSingularities.Collar.fieldPairing q hq d`: the pairing at an index.
* `CobordismSingularities.Collar.subPairing h d`: the pairing of subdiagrams.

## Main results

* `CobordismSingularities.Collar.subPairing_natural`: the pairing is natural.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord Canon Canon.Bordism
open CobordismLow CobordismLow.Opens

noncomputable section

namespace CobordismSingularities.Collar

variable {n m m' : ℕ} {k k' : Fin n → ℕ} {a b : SimplexCategory} {D E : FieldType n}
  {P : Type} [TopologicalSpace P] (q : C(D.Value × P, E.Value))
  (hq : ∀ W x u, D.IsAdmissible W x → E.IsAdmissible W (q (x, u)))

/-- A family with fields and a family of points, as a family with fields of the values of `q`. -/
def pairField (u : C(TopologicalSimplex a.len, P))
    (σ : StructuredFamily (fieldStructure D) m k a) : StructuredFamily (fieldStructure E) m k a :=
  ⟨σ.family, ({
    value := fun p ↦ q (value σ p, u p.1.2)
    continuous_value := q.continuous.comp
      ((σ.str : TangentField D σ.family.total).continuous_value.prodMk
        (u.continuous.comp (continuous_snd.comp continuous_subtype_val)))
    isAdmissible := fun p ↦ hq _ _ _ ((σ.str : TangentField D σ.family.total).isAdmissible p) } :
    TangentField E σ.family.total)⟩

/-- The pairing at an index. -/
def fieldPairing (d : Local.Index n) :
    (fieldBord D).obj d ⊗ extComplex P ⟶ (fieldBord E).obj d where
  app L := ↾fun z ↦ pairField q hq (a := L.unop) (stdRestrict z.2) z.1
  naturality L L' f := by
    ext z
    refine StructuredFamily.eq_of_value_eq rfl fun p hp hp' ↦ ?_
    exact congrArg (fun s ↦ q (_, s)) (DFunLike.congr_fun (stdRestrict_map z.2 f.unop) p.2)

section Sub

variable {q hq} {S : Local.Sub (fieldBord D)} {T : Local.Sub (fieldBord E)}
  (h : ∀ {d : Local.Index n} {L : SimplexCategoryᵒᵖ} (z : ((fieldBord D).obj d).obj L)
    (u : (extComplex P).obj L), S.Mem z → T.Mem ((fieldPairing q hq d).app L (z, u)))

include h in
/-- The pairing of two subdiagrams that it respects. -/
def subPairing (d : Local.Index n) :
    S.toDiagram.obj d ⊗ extComplex P ⟶ T.toDiagram.obj d where
  app L := ↾fun z ↦ ⟨pairField q hq (a := L.unop) (stdRestrict z.2) z.1.1, h z.1.1 z.2 z.1.2⟩
  naturality L L' f := by
    ext z
    refine Subtype.ext (StructuredFamily.eq_of_value_eq rfl fun p hp hp' ↦ ?_)
    exact congrArg (fun s ↦ q (_, s)) (DFunLike.congr_fun (stdRestrict_map z.2 f.unop) p.2)

include h in
/-- The pairing of subdiagrams is natural in the indices. -/
theorem subPairing_natural (d d' : Local.Index n) (f : d ⟶ d') :
    S.toDiagram.map f ▷ _ ≫ subPairing h d' = subPairing h d ≫ T.toDiagram.map f := by
  ext L z
  refine Subtype.ext (StructuredFamily.eq_of_value_eq
    (Eq.trans (b := (((fieldBord D).map f).app L z.1.1).family) rfl rfl) fun p hp hp' ↦ ?_)
  refine congrArg (fun s ↦ q (_, stdRestrict z.2 s)) ?_
  show p.2 = TopologicalSimplex.map (𝟙 L.unop) (TopologicalSimplex.map (𝟙 L.unop) p.2)
  simp

end Sub

end CobordismSingularities.Collar
