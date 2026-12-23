import Canon.AlgebraicTopology.Quasicategory.Enriched.Dual
import Canon.Lemmas.ComplementaryLemmas.DualFibration.PlainOpposite
import Canon.Lemmas.ComplementaryLemmas.DualFibration.Transport
import Canon.Lemmas.ComplementaryLemmas.DualFibration.Unique
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence

/-!
# Tests for the Cartesian fibration dual to a monoidal ∞-category
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

namespace ComplementaryLemmas.DualFibration

variable {V : SSet.{u}} {q : V ⟶ deltaOpNerve.{u}}

/-- Every coCartesian fibration over `Δᵒᵖ`, in particular every monoidal ∞-category, has a dual
Cartesian fibration. -/
theorem nonempty_dualCartesianFibration (hq : SSet.IsCocartesianFibration q) :
    Nonempty (DualCartesianFibration q) := by
  obtain ⟨F, a, -, ha, hd, -⟩ := exists_dualFibration hq
  have := hd.1
  exact ⟨⟨_, F, a, ha, 𝟙 _, CatTransfer.isEquivalenceOver_refl _⟩⟩

/-- The dual does not depend on the functor `F`: it is unique up to equivalence over `Δ`. -/
theorem exists_isEquivalenceOver (D D' : DualCartesianFibration q) :
    ∃ e : D.total ⟶ D'.total, IsEquivalenceOver D.proj D'.proj e :=
  exists_isEquivalenceOver_of_duals _ D.isEquivalenceOver_toNerve D'.isEquivalenceOver_toNerve
    D.isEquivalenceOver_dualToNerve D'.isEquivalenceOver_dualToNerve

/-- The values of the functor `F : Δᵒᵖ → Cat∞` are ∞-categories. -/
theorem quasicategory_functor (D : DualCartesianFibration q) (i : AsSmall.{u} SimplexCategoryᵒᵖ) :
    Quasicategory (D.functor.obj i) :=
  quasicategory_value _ (innerFibration_right D.isEquivalenceOver_toNerve) i

/-- `V^⊗ → Δᵒᵖ` is a coCartesian fibration. -/
theorem isCocartesianFibration (D : DualCartesianFibration q) : SSet.IsCocartesianFibration q := by
  have h := isCoCartesianFibration_of_relativeNerve D.isEquivalenceOver_toNerve
  refine ⟨h.1.1, fun x f hf => ?_⟩
  obtain ⟨a, ha, hp, hc⟩ := h.2 x f hf
  exact ⟨a, ha, hp, (FoundationalLemmas.LocalizationFibre.isCocartesianEdge_iff _ a).2 hc⟩

/-- `V^{∨⊗} → Δ` is a Cartesian fibration. -/
theorem isCartesianFibration (D : DualCartesianFibration q) : SSet.IsCartesianFibration D.proj :=
  isCartesianFibration_of_dual (quasicategory_functor D) D.isEquivalenceOver_dualToNerve

/-- The fibres of `V^{∨⊗} → Δ` are those of `V^⊗ → Δᵒᵖ`, not their opposites, and the transport is
the same: if `x → y` is a coCartesian edge of `V^⊗`, there is a Cartesian edge from `y` to `x` in
`V^{∨⊗}` over the opposite edge. -/
theorem exists_transport (D : DualCartesianFibration q) :
    ∃ f : ∀ v : deltaOpNerve.{u} _⦋0⦌,
        (fibre q v : SSet.{u}) ⟶ (fibre D.proj (opObjEquiv.symm v) : SSet.{u}),
      (∀ v, IsEquivalence (f v)) ∧
      ∀ {v w : deltaOpNerve.{u} _⦋0⦌} (x : (fibre q v : SSet.{u}) _⦋0⦌)
        (y : (fibre q w : SSet.{u}) _⦋0⦌) (d : Edge x.1 y.1), SSet.IsCocartesianEdge q d.edge →
        ∃ d' : Edge ((f w).app _ y).1 ((f v).app _ x).1, SSet.IsCartesianEdge D.proj d'.edge ∧
          D.proj.app _ d'.edge = opObjEquiv.symm (q.app _ d.edge) := by
  obtain ⟨f, hf, h, -⟩ := exists_transport_dual D.isEquivalenceOver_toNerve
    D.isEquivalenceOver_dualToNerve
  exact ⟨f, hf, fun x y d hd =>
    h x y d ((FoundationalLemmas.LocalizationFibre.isCocartesianEdge_iff q _).1 hd)⟩

/-- `V^{∨⊗}` is not the opposite of `V^⊗`, whose fibres are the opposite ones: the fibration over
`Δᵒᵖ` with the chain `0 < 1 < 2 < ⋯` as each fibre has a dual, and its opposite is not equivalent to
it. -/
theorem not_isEquivalenceOver_op (D : DualCartesianFibration chainFibration.{u})
    (e : D.total ⟶ opFunctor.obj _) :
    ¬ IsEquivalenceOver D.proj (opFunctor.map chainFibration.{u}) e := fun he => by
  obtain ⟨f, hf, -⟩ := exists_transport D
  have := innerFibration_left he
  have := innerFibration_right he
  exact not_isEquivalence_fibre_op (AsSmall.up.obj (op ⦋0⦌)) _
    ((hf _).comp (he.isEquivalence_fibreMap _))

/-- This fibration has a dual, and its opposite is a Cartesian fibration over `Δ` too. -/
theorem nonempty_dualCartesianFibration_chainFibration :
    Nonempty (DualCartesianFibration chainFibration.{u}) ∧
      SSet.IsCartesianFibration (opFunctor.map chainFibration.{u}) :=
  ⟨nonempty_dualCartesianFibration isCocartesianFibration_chainFibration,
    isCartesianFibration_op isCoCartesianFibration_chainFibration⟩

end ComplementaryLemmas.DualFibration

end
