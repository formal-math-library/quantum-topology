/-
The bordisms without points form a contractible part of the bordisms with fields.
-/
import Canon.FusionFieldTheory.Proofs.Rotation.EmptyFamily
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.EdgeParam
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.PointSimplices
import Canon.Other.Proofs.Lemmas.HigherCategory.Homotopic

/-!
# Bordisms without points

The bordisms with fields without points form a subdiagram whose spaces are the spaces of grids
of intervals, which are convex and hence contractible.

## Main definitions

* `FusionFieldTheory.Rotation.emptyPart`: the bordisms without points.

## Main results

* `FusionFieldTheory.Rotation.isContractible_emptyPart`: their spaces are contractible.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set HigherCat Canon.Bordism CobordismLow
open CobordismLow.Opens (fieldBord)

noncomputable section

namespace FusionFieldTheory.Rotation

variable {n : ℕ} (D : FieldType n)

/-- The bordisms with fields without points. -/
def emptyPart : Local.Sub (fieldBord D) :=
  Local.Sub.ofMem (fun σ ↦ (σ : StructuredFamily (fieldStructure D) _ _ _).family.total = ∅)
    (fun _ _ h ↦ total_reindex_eq_empty h _ _ _) fun a _ _ h ↦ by
      rw [Opens.fieldBord_map_apply]
      exact total_reindex_eq_empty h _ _ _

/-- The grid all of whose intervals are the unit interval. -/
def unitGrid {k : Fin n → ℕ} {l : ℕ} : IntervalGrid k l := fun _ ↦
  { lo := fun _ _ ↦ 0
    hi := fun _ _ ↦ 1
    continuous_lo := fun _ ↦ continuous_const
    continuous_hi := fun _ ↦ continuous_const
    lo_lt_hi := fun _ _ ↦ zero_lt_one
    monotone_lo := fun _ ↦ monotone_const
    monotone_hi := fun _ ↦ monotone_const }

/-- **The bordisms without points of an index form a contractible space.** -/
theorem isContractible_emptyPart (d : Local.Index n) :
    Canon.IsContractibleSSet ((emptyPart D).toDiagram.obj d) := by
  let X := (emptyPart D).toDiagram.obj d
  have key : ∀ {a b : SimplexCategory} (f : a ⟶ b)
      (I : IntervalGrid (fun i ↦ (d.2.unop i).len) b.len),
      (emptyFamily D (m := (Bridge.toCanonGamma.obj d.1).card) I).reindex some
        (fun _ ↦ OrderHom.id) f = emptyFamily D (I.reindex (fun _ ↦ OrderHom.id) f) :=
    fun f I ↦ reindex_emptyFamily I _ _ f
  let p : (Δ[0] : SSet.{0}) ⟶ X :=
    { app := fun L ↦ ↾fun _ ↦ ⟨emptyFamily D unitGrid, total_emptyFamily _⟩
      naturality := fun L L' f ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
        Subtype.ext (key f.unop unitGrid).symm }
  let H : X ⊗ (Δ[1] : SSet.{0}) ⟶ X :=
    { app := fun L ↦ ↾fun z ↦ ⟨emptyFamily D
        ((z.1.1 : StructuredFamily (fieldStructure D) _ _ L.unop).family.intervals.combine unitGrid
          (edgeParam z.2)), total_emptyFamily _⟩
      naturality := fun L L' f ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext (by
        refine Eq.trans ?_ (key f.unop _).symm
        rw [reindex_combine, ← edgeParam_map]
        rfl) }
  have h₀ : SSet.ι₀ ≫ H = 𝟙 X := SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    Subtype.ext ((congrArg (emptyFamily D) (combine_of_zero _ _ fun s ↦ edgeParam_ι₀ x s)).trans
      (eq_emptyFamily rfl x.2).symm)
  have h₁ : SSet.ι₁ ≫ H = SSet.stdSimplex.isTerminalObj₀.from X ≫ p :=
    SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦
      Subtype.ext (congrArg (emptyFamily D) (combine_of_one _ _ fun s ↦ edgeParam_ι₁ x s))
  exact Canon.IsWeakEquivalence.of_isHomotopic (g := p)
    (Canon.IsHomotopic.of_homotopy H h₀ h₁).symm
    (Canon.IsHomotopic.of_eq (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))

end FusionFieldTheory.Rotation
