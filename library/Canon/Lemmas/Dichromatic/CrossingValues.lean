/-
The dichromatic evaluation of braids with crossings.
-/
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.ReshetikhinTuraev.CutTrace
import Canon.Lemmas.ReshetikhinTuraev.LinkingMatrix
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.RibbonSpherical
import Canon.QuantumInvariant.Dichromatic

/-!
# The dichromatic evaluation of the kinked unknots and of the Hopf link

The closure of the generator of the braid group on two strands is the unknot of framing `1`,
that of its inverse the unknot of framing `-1`, and that of its square the Hopf link with both
framings `0`.  Their evaluations for the Kirby colours are sums of traces of the twist, of its
inverse and of the double braiding.

* `Dichromatic.kirbyEvaluation_pos_kink_undotted`, `Dichromatic.kirbyEvaluation_pos_kink_dotted`.
* `Dichromatic.kirbyEvaluation_neg_kink_undotted`, `Dichromatic.kirbyEvaluation_neg_kink_dotted`.
* `Dichromatic.kirbyEvaluation_hopf`: one component with a dot.
-/

universe w v v' u u'

open CategoryTheory MonoidalCategory Limits TensorCat ReshetikhinTuraev
open braidClosureValue

namespace Dichromatic

section Traces

variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [BraidedCategory D]
  [RightRigidCategory D] [Preadditive D] (θ : 𝟭 D ≅ 𝟭 D) {I : Type*} (V : I → D) [HasBiproduct V]

/-- The invariant of the closure of the generator on two strands is the trace of the twist of
its colour. -/
theorem colouredTrace_posKink (hθ : IsTwist θ)
    (col : Component [((0 : Fin (2 - 1)), true)] → I) :
    colouredTrace θ V [((0 : Fin (2 - 1)), true)] col =
      ribbonTrace θ (θ.hom.app (V (col (Component.mk _ 0)))) := by
  have h1 : Component.mk [((0 : Fin (2 - 1)), true)] 1 =
      Component.mk [((0 : Fin (2 - 1)), true)] 0 := by decide
  unfold colouredTrace
  change ribbonTrace θ (((biproduct.π V (col (Component.mk _ 0)) ≫
      biproduct.ι V (col (Component.mk _ 0))) ⊗ₘ ((biproduct.π V (col (Component.mk _ 1)) ≫
      biproduct.ι V (col (Component.mk _ 1))) ⊗ₘ 𝟙 (𝟙_ D))) ≫
      (BraidRep.rep (⨁ V) 2 (Braid.BraidGroup.σ (n := 2) (0 : Fin 1))).hom) = _
  rw [h1, ribbonTrace_cut_rep_σ θ V hθ]

/-- The invariant of the closure of the inverse of the generator on two strands is the trace of
the inverse twist of its colour. -/
theorem colouredTrace_negKink (hθ : IsRibbon θ)
    (col : Component [((0 : Fin (2 - 1)), false)] → I) :
    colouredTrace θ V [((0 : Fin (2 - 1)), false)] col =
      ribbonTrace θ (θ.inv.app (V (col (Component.mk _ 0)))) := by
  have h1 : Component.mk [((0 : Fin (2 - 1)), false)] 1 =
      Component.mk [((0 : Fin (2 - 1)), false)] 0 := by decide
  unfold colouredTrace
  change ribbonTrace θ (((biproduct.π V (col (Component.mk _ 0)) ≫
      biproduct.ι V (col (Component.mk _ 0))) ⊗ₘ ((biproduct.π V (col (Component.mk _ 1)) ≫
      biproduct.ι V (col (Component.mk _ 1))) ⊗ₘ 𝟙 (𝟙_ D))) ≫
      (BraidRep.rep (⨁ V) 2 (Braid.BraidGroup.σ (n := 2) (0 : Fin 1))⁻¹).hom) = _
  rw [h1, ribbonTrace_cut_rep_σ_inv, hθ.ribbonTrace_braiding_inv_self]

/-- The invariant of the closure of the square of the generator on two strands is the trace of
the double braiding of its two colours. -/
theorem colouredTrace_hopfWord
    (col : Component [((0 : Fin (2 - 1)), true), ((0 : Fin (2 - 1)), true)] → I) :
    colouredTrace θ V [((0 : Fin (2 - 1)), true), ((0 : Fin (2 - 1)), true)] col =
      sPairing θ (V (col (Component.mk _ 0))) (V (col (Component.mk _ 1))) := by
  have hw : Braid.BraidGroup.mk 2 (FreeGroup.mk
      [((0 : Fin (2 - 1)), true), ((0 : Fin (2 - 1)), true)]) =
      Braid.BraidGroup.σ (n := 2) (0 : Fin 1) * Braid.BraidGroup.σ (n := 2) (0 : Fin 1) := rfl
  have hR : (BraidRep.rep (⨁ V) 2 (Braid.BraidGroup.σ (n := 2) (0 : Fin 1) *
      Braid.BraidGroup.σ (n := 2) (0 : Fin 1))).hom =
      (BraidRep.rep (⨁ V) 2 (Braid.BraidGroup.σ (n := 2) (0 : Fin 1))).hom ≫
        (BraidRep.rep (⨁ V) 2 (Braid.BraidGroup.σ (n := 2) (0 : Fin 1))).hom := by
    rw [map_mul]
    rfl
  unfold colouredTrace
  rw [hw, hR]
  exact ribbonTrace_cut_rep_σ_mul_σ θ V _ _

end Traces

section Evaluation

variable {k : Type w} [Field k]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D] {θ : 𝟭 D ≅ 𝟭 D}

section Colour

variable {I J : Type*} [Fintype I] [Fintype J] (V : I ⊕ J → D) (c : I ⊕ J → k) [HasBiproduct V]
  {n : ℕ} (w : List (Fin (n - 1) × Bool)) [Unique (Component w)]

/-- A link of one component without a dot is a sum over the second colour. -/
theorem colourEvaluation_of_unique_undotted :
    colourEvaluation k θ V c w ∅ =
      ∑ j, c (.inr j) * endScalar k (colouredTrace θ V w fun _ => .inr j) := by
  classical
  rw [colourEvaluation, (Equiv.funUnique _ _).symm.sum_comp _ |>.symm, Fintype.sum_sum_type]
  simp only [Fintype.prod_unique]
  simp only [Equiv.funUnique_symm_apply]
  have hu : ∀ a, (uniqueElim a : Component w → I ⊕ J) = fun _ => a := fun a =>
    funext fun x => by rw [Subsingleton.elim x default, uniqueElim_default]
  simp [hu]

/-- A link of one component with a dot is a sum over the first colour. -/
theorem colourEvaluation_of_unique_dotted :
    colourEvaluation k θ V c w Set.univ =
      ∑ i, c (.inl i) * endScalar k (colouredTrace θ V w fun _ => .inl i) := by
  classical
  rw [colourEvaluation, (Equiv.funUnique _ _).symm.sum_comp _ |>.symm, Fintype.sum_sum_type]
  simp only [Fintype.prod_unique]
  simp only [Equiv.funUnique_symm_apply]
  have hu : ∀ a, (uniqueElim a : Component w → I ⊕ J) = fun _ => a := fun a =>
    funext fun x => by rw [Subsingleton.elim x default, uniqueElim_default]
  simp [hu]

end Colour

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] {F : C ⥤ D}
  [Fintype (SimpleClass C)] [Fintype (SimpleClass D)] [HasBiproduct (colour F)]

/-- The unknot of framing `1` without a dot evaluates to the sum over the simple objects `X` of
`C` of `dim X` times the trace of the twist of `FX`. -/
theorem kirbyEvaluation_pos_kink_undotted (hθ : IsTwist θ) :
    kirbyEvaluation k θ F [((0 : Fin (2 - 1)), true)] ∅ =
      ∑ b : SimpleClass C, PivotalCategoryB.scalarDim k b.out *
        endScalar k (ribbonTrace θ (θ.hom.app (F.obj b.out))) := by
  let _ : Unique (Component [((0 : Fin (2 - 1)), true)]) :=
    { default := Component.mk _ 0, uniq := by decide }
  rw [kirbyEvaluation, colourEvaluation_of_unique_undotted]
  simp only [colouredTrace_posKink θ (colour F) hθ]
  simp [colour, weight]

/-- The unknot of framing `1` with a dot evaluates to the sum over the simple objects `Y` of `D`
of `dim Y` times the trace of the twist of `Y`. -/
theorem kirbyEvaluation_pos_kink_dotted (hθ : IsTwist θ) :
    kirbyEvaluation k θ F [((0 : Fin (2 - 1)), true)] Set.univ =
      ∑ a : SimpleClass D, ribbonScalarDim k θ a.out *
        endScalar k (ribbonTrace θ (θ.hom.app a.out)) := by
  let _ : Unique (Component [((0 : Fin (2 - 1)), true)]) :=
    { default := Component.mk _ 0, uniq := by decide }
  rw [kirbyEvaluation, colourEvaluation_of_unique_dotted]
  simp only [colouredTrace_posKink θ (colour F) hθ]
  simp [colour, weight]

/-- The unknot of framing `-1` without a dot evaluates to the sum over the simple objects `X` of
`C` of `dim X` times the trace of the inverse twist of `FX`. -/
theorem kirbyEvaluation_neg_kink_undotted (hθ : IsRibbon θ) :
    kirbyEvaluation k θ F [((0 : Fin (2 - 1)), false)] ∅ =
      ∑ b : SimpleClass C, PivotalCategoryB.scalarDim k b.out *
        endScalar k (ribbonTrace θ (θ.inv.app (F.obj b.out))) := by
  let _ : Unique (Component [((0 : Fin (2 - 1)), false)]) :=
    { default := Component.mk _ 0, uniq := by decide }
  rw [kirbyEvaluation, colourEvaluation_of_unique_undotted]
  simp only [colouredTrace_negKink θ (colour F) hθ]
  simp [colour, weight]

/-- The unknot of framing `-1` with a dot evaluates to the sum over the simple objects `Y` of `D`
of `dim Y` times the trace of the inverse twist of `Y`. -/
theorem kirbyEvaluation_neg_kink_dotted (hθ : IsRibbon θ) :
    kirbyEvaluation k θ F [((0 : Fin (2 - 1)), false)] Set.univ =
      ∑ a : SimpleClass D, ribbonScalarDim k θ a.out *
        endScalar k (ribbonTrace θ (θ.inv.app a.out)) := by
  let _ : Unique (Component [((0 : Fin (2 - 1)), false)]) :=
    { default := Component.mk _ 0, uniq := by decide }
  rw [kirbyEvaluation, colourEvaluation_of_unique_dotted]
  simp only [colouredTrace_negKink θ (colour F) hθ]
  simp [colour, weight]

/-- The Hopf link with both framings `0` and a dot on the component of the first strand
evaluates to the sum over the simple objects `Y` of `D` and `X` of `C` of `dim Y · dim X` times
the trace of the double braiding of `Y` and `FX`. -/
theorem kirbyEvaluation_hopf :
    kirbyEvaluation k θ F [((0 : Fin (2 - 1)), true), ((0 : Fin (2 - 1)), true)]
        {Component.mk _ 0} =
      ∑ a : SimpleClass D, ∑ b : SimpleClass C,
        ribbonScalarDim k θ a.out * PivotalCategoryB.scalarDim k b.out *
          endScalar k (sPairing θ a.out (F.obj b.out)) := by
  classical
  let w : List (Fin (2 - 1) × Bool) := [((0 : Fin (2 - 1)), true), ((0 : Fin (2 - 1)), true)]
  let e : Fin 2 ≃ Component w :=
    Equiv.ofBijective (Component.mk _) ⟨by decide, Component.mk_surjective _⟩
  have h0 : ∀ a, e a = Component.mk w a := fun a => rfl
  let E : (SimpleClass D ⊕ SimpleClass C) × (SimpleClass D ⊕ SimpleClass C) ≃
      (Component w → SimpleClass D ⊕ SimpleClass C) :=
    (finTwoArrowEquiv _).symm.trans (e.arrowCongr (Equiv.refl _))
  have hE : ∀ p a, E p (Component.mk w a) = ![p.1, p.2] a := fun p a => by
    rw [← h0]
    simp [E]
  have hcond : ∀ p, (∀ x, ((E p x).isLeft = true ↔
      x ∈ ({Component.mk w 0} : Set (Component w)))) ↔ (p.1.isLeft = true ∧ p.2.isLeft =
          false) := by
    intro p
    rw [e.surjective.forall, Fin.forall_fin_two]
    simp only [h0, hE, Set.mem_singleton_iff]
    rw [← h0 1, ← h0 0, e.apply_eq_iff_eq]
    simp
  have hprod : ∀ p, ∏ x, weight k θ (E p x) = weight k θ p.1 * weight k θ p.2 := by
    intro p
    rw [← e.prod_comp, Fin.prod_univ_two, h0, h0, hE, hE]
    rfl
  have htr : ∀ p, colouredTrace θ (colour F) w (E p) =
      sPairing θ (colour F p.1) (colour F p.2) := by
    intro p
    rw [colouredTrace_hopfWord, hE, hE]
    rfl
  change colourEvaluation k θ (colour F) (weight k θ) w {Component.mk w 0} = _
  rw [colourEvaluation, ← E.sum_comp]
  simp only [hcond, hprod, htr, Fintype.sum_prod_type]
  simp [Fintype.sum_sum_type, colour, weight]

end Evaluation

end Dichromatic
