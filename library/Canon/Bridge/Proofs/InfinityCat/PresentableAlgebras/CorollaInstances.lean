import Canon.Bridge.Proofs.InfinityCat.NerveCone.ColimitConeExistence
import Canon.Bridge.Proofs.InfinityCat.PresentableAlgebras.MonoidalTransports
import Canon.Lemmas.InfinityCat.SectionKan.CutsCombinatorics
import Canon.Lemmas.InfinityCat.SectionKan.LowStart
import Canon.Lemmas.InfinityCat.UnitalLifts.LocalTuples

/-!
# The corolla and the object without cells

In a presentably symmetric monoidal infinity-category, and in its underlying monoidal one, the
vertices over the object without cells are final over the base, there is one, and every diagram
of two objects in a fibre has a colimit cone there.  These are the inputs of free algebras on one
object (compare Lurie, *Higher algebra*, Proposition 2.1.2.5 and Section 3.1.3).

## Main results

* `InfinityCat.SymmetricMonoidalInfinityCategory.isFinalOver_zero`, `exists_vertex_zero` and
  their associative forms.
* `InfinityCat.SymmetricMonoidalInfinityCategory.IsPresentablySymmetricMonoidal.exists_endsCone`
  and its associative form.
-/

universe w u

open CategoryTheory SSet Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat

open SectionKan

/-- The chains of the two ends are small. -/
theorem small_nerve_lowEnd (n : SimplexCategoryᵒᵖ) : Small.{w} ((nerve LowEnd.{u}).obj n) := by
  have : Finite LowEnd.{u} := Finite.of_surjective
    (fun b : Bool ↦ if b then LowEnd.atZero else LowEnd.unit) fun a ↦ by
      cases a
      exacts [⟨true, rfl⟩, ⟨false, rfl⟩]
  exact small_of_injective (f := fun y : ComposableArrows LowEnd.{u} n.unop.len ↦ y.obj 0)
    fun y y' h ↦ ((chain_eq_const y).trans (congrArg (Functor.const _).obj h)).trans
      (chain_eq_const y').symm

/-- A fibre with colimits of the two ends has colimit cones on them. -/
theorem exists_endsCone_of_hasColimitsOfShape {C : SSet.{u}} [Quasicategory C]
    (hC : HasColimitsOfShape (nerve LowEnd.{u}) C) (d : nerve LowEnd.{u} ⟶ C) :
    ∃ F, nerveMap (Join.inclLeft LowEnd.{u} (Fin 1)) ≫ F = d ∧
      NerveCone.IsColimitOver (terminal.from _) F := by
  obtain ⟨h, x, h₀, hh⟩ := hC d
  obtain ⟨F, hF, hcol⟩ := NerveCone.exists_isColimitOver_of_isColimitCocone h x hh
  exact ⟨F, hF.trans h₀, hcol⟩

namespace SymmetricMonoidalInfinityCategory

variable (C : SymmetricMonoidalInfinityCategory.{u})

/-- The fibre over the object without cells has all extensions, after base change along cuts. -/
theorem exists_extension_fibre_associative_zero {K L : SSet.{u}} (i : K ⟶ L) [Mono i]
    (f : K ⟶ (fibre (associativeMonoidal C.proj)
      (nerveEquiv.symm (Cuts.obj.{u} 0) : (NDelta.{u} 1) _⦋0⦌) : SSet.{u})) :
    ∃ g, i ≫ g = f := by
  have e : (NDelta.cut.{u} 1).app (op ⦋0⦌) (nerveEquiv.symm (Cuts.obj.{u} 0)) = NFin.pt 0 :=
    ComposableArrows.ext₀ (congrArg FinPtd.of (by simp [DeltaN.numCells]; rfl))
  have key : ∀ {y : NFin.{u} _⦋0⦌}, y = NFin.pt 0 → ∀ {K L : SSet.{u}} (i : K ⟶ L) [Mono i]
      (f : K ⟶ (fibre C.proj y : SSet.{u})), ∃ g, i ≫ g = f := by
    rintro _ rfl
    exact Operators.exists_extension_fibre_zero C
  exact exists_extension_fibre_pullback_snd (p := C.proj) (NDelta.cut 1) _ (key e) i f

/-- The vertices over the object without cells are final over the base. -/
theorem isFinalOver_zero (x : C.total _⦋0⦌)
    (hx : C.proj.app _ x = nerveEquiv.symm (FinPtd.of.{u} 0)) : IsFinalOver C.proj x :=
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  C.isSymmetricMonoidal.isCoCartesianFibration.isFinalOver_of_extensions
    (Operators.exists_extension_fibre_zero C) x hx

/-- There is a vertex over the object without cells. -/
theorem exists_vertex_zero :
    ∃ x : C.total _⦋0⦌, C.proj.app _ x = nerveEquiv.symm (FinPtd.of.{u} 0) :=
  exists_vertex_of_extensions (Operators.exists_extension_fibre_zero C)

/-- The underlying monoidal infinity-category is a coCartesian fibration. -/
theorem isCoCartesianFibration_associativeMonoidal :
    IsCoCartesianFibration (associativeMonoidal C.proj) :=
  IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback _ _)
    C.isSymmetricMonoidal.isCoCartesianFibration

/-- In the underlying monoidal infinity-category the vertices over the object without cells are
final over the base. -/
theorem isFinalOver_associative_zero (x : (associativeMonoidalTotal C.proj) _⦋0⦌)
    (hx : (associativeMonoidal C.proj).app _ x = nerveEquiv.symm (Cuts.obj.{u} 0)) :
    IsFinalOver (associativeMonoidal C.proj) x :=
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  C.isCoCartesianFibration_associativeMonoidal.isFinalOver_of_extensions
    C.exists_extension_fibre_associative_zero x hx

/-- The underlying monoidal infinity-category has a vertex over the object without cells. -/
theorem exists_vertex_associative_zero : ∃ x : (associativeMonoidalTotal C.proj) _⦋0⦌,
    (associativeMonoidal C.proj).app _ x = nerveEquiv.symm (Cuts.obj.{u} 0) :=
  exists_vertex_of_extensions C.exists_extension_fibre_associative_zero

namespace IsPresentablySymmetricMonoidal

variable {C} (hC : C.IsPresentablySymmetricMonoidal.{w})

include hC

/-- Two objects of a fibre have a colimit cone there. -/
theorem exists_endsCone (s : NFin.{u} _⦋0⦌)
    (d : nerve LowEnd.{u} ⟶ (fibre C.proj s : SSet.{u})) :
    ∃ F, nerveMap (Join.inclLeft LowEnd.{u} (Fin 1)) ≫ F = d ∧
      NerveCone.IsColimitOver (terminal.from _) F :=
  have := C.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory (fibre C.proj s : SSet.{u}) := quasicategory_fibre _ _
  exists_endsCone_of_hasColimitsOfShape (hC.fibre_colimits small_nerve_lowEnd s) d

/-- Two objects of a fibre of the underlying monoidal infinity-category have a colimit cone. -/
theorem exists_endsCone_associative (s : (NDelta.{u} 1) _⦋0⦌)
    (d : nerve LowEnd.{u} ⟶ (fibre (associativeMonoidal C.proj) s : SSet.{u})) :
    ∃ F, nerveMap (Join.inclLeft LowEnd.{u} (Fin 1)) ≫ F = d ∧
      NerveCone.IsColimitOver (terminal.from _) F := by
  have := C.isCoCartesianFibration_associativeMonoidal.1
  have : Quasicategory (fibre (associativeMonoidal C.proj) s : SSet.{u}) := quasicategory_fibre _ _
  refine exists_endsCone_of_hasColimitsOfShape (fun d' ↦ ?_) d
  have sq : IsPullback _ (associativeMonoidal C.proj) C.proj (NDelta.cut 1) :=
    IsPullback.of_hasPullback _ _
  obtain ⟨h, x, h₀, hh⟩ := hC.fibre_colimits small_nerve_lowEnd _
    (d' ≫ (fibreIsoOfIsPullback sq s).hom)
  refine ⟨_, _, ?_, preservesColimitsOfShape_of_isIso (fibreIsoOfIsPullback sq s).inv h x hh⟩
  rw [← Category.assoc, h₀, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end IsPresentablySymmetricMonoidal

end SymmetricMonoidalInfinityCategory

end InfinityCat
