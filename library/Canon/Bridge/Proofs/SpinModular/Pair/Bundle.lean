import Canon.Bridge.Proofs.SpinModular.Pair.Substitution
import Canon.Bridge.Proofs.SpinModular.Pair.UnitBundle
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.TwistedBundle
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Encircling.Diagram

/-!
# Full twists of a bundle of one strand

One full twist of a bundle of one strand multiplies the value by the scalar of the twist of its
colour, or by its inverse for the negative twist.

## Main results

* `Canon.RibbonValue.value_fullTwist_single`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.RibbonValue

open Skein Skein.Encircled Skein.RibbonLevel

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [HasScalarEnd_o k (𝟙_ C)]

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [HasScalarEnd_o k (𝟙_ C)] in
/-- A diagram isotopic to the full turn of a bundle evaluates as the full turn does. -/
theorem eval_eq_of_wordIsotopic_fullTurnWord (o : Bool)
    {s : List (TangleEnd (C))}
    (d : SlicedTangle (C) (CouponColour C) s s)
    (hw : SlicedTangle.WordIsotopic s s d.slices (RibbonLevel.fullTurnWord o s)) :
    d.eval id (fun _ _ f => f) =
      (⟨RibbonLevel.fullTurnWord o s, RibbonLevel.isPath_fullTurnWord o s⟩ :
        SlicedTangle (C) (CouponColour C) s s).eval id
          (fun _ _ f => f) :=
  congrArg (SlicedTangle.DiagramCategory.evaluation (SlicedTangle.respectsCouponMoves id
      (fun _ _ f => f : ∀ ⦃s t : List (TangleEnd (C))⦄,
        CouponColour C s t → (endsObject id s ⟶ endsObject id t)))).map
    (SlicedTangle.DiagramCategory.homMk_eq_of_wordIsotopic (X := ⟨s⟩) (Y := ⟨s⟩) (d := d)
      (e := ⟨RibbonLevel.fullTurnWord o s, RibbonLevel.isPath_fullTurnWord o s⟩) hw)

/-- **A twisted strand.** One full twist of a bundle of one strand, of a colour with twist
scalar `θ`, multiplies the value by `θ` or, for the negative twist, by its inverse. -/
theorem value_fullTwist_single (o : Bool) {T T' : ClosedGraph C} {U : C}
    (h : T.1.IsDiscBundle 2 [(U, true)])
    (hu : ∀ a, ∀ u ∈ T.1.domain a, T.1.curve a u ∈ bundleCylinder 2 →
      ∃ b : ℝ, |b| = 1 ∧
        ((T.1.band a u).2 : EuclideanSpace ℝ (Fin 3)) = b • EuclideanSpace.single 0 1)
    (hc : EmbeddedRibbonGraph.IsCarriedBy (fullTwist (bif o then 1 else -1)) T.1 T'.1)
    {θ : k} (hθ : (RibbonCategory.twist U).hom = θ • 𝟙 U) (hθ0 : θ ≠ 0) :
    value k T' = (bif o then θ else θ⁻¹) * value k T := by
  obtain ⟨S, d, hiso, hsame, hid, hd, hword, hrow⟩ :=
    ClosedEmbeddedRibbonGraph.exists_twist_drawing o h hu hc
  have htw : (RibbonCategory.twist (endsObject _root_.id [(U, true)])).hom =
      θ • 𝟙 (endsObject _root_.id [(U, true)]) := by
    have e := RibbonCategory.twist_naturality (ρ_ U).hom
    show (RibbonCategory.twist (U ⊗ 𝟙_ C)).hom = θ • 𝟙 (U ⊗ 𝟙_ C)
    rw [← cancel_mono (ρ_ U).hom, ← e, hθ, Linear.comp_smul, Category.comp_id, Linear.smul_comp,
      Category.id_comp]
  have heval : d.eval _root_.id (fun _ _ f => f) = (bif o then θ else θ⁻¹) •
      𝟙 (endsObject _root_.id [(U, true)]) := by
    rw [eval_eq_of_wordIsotopic_fullTurnWord o d hword]
    cases o
    · rw [SlicedTangle.eval_fullTurn_neg]
      rw [← cancel_mono (RibbonCategory.twist (endsObject _root_.id [(U, true)])).hom,
        Iso.inv_hom_id, htw, Linear.smul_comp, Category.id_comp, smul_smul]
      show 𝟙 _ = (θ⁻¹ * θ) • 𝟙 _
      rw [inv_mul_cancel₀ hθ0, one_smul]
    · rw [SlicedTangle.eval_fullTurn_pos]
      exact htw
  have hout : (RibbonPicture.ofGraph S.1).restrict closedBoxᶜ =
      (RibbonPicture.ofGraph T.bundleCharted.1).restrict closedBoxᶜ :=
    restrict_closedBox_compl_congr hsame
  have key := sum_mul_value_eq_zero_of_substitution (k := k) ![T.bundleCharted, S]
    ![(bif o then θ else θ⁻¹), -1] (s := [(U, true)])
    (t := [(U, true)]) ![SlicedTangle.id _, d]
    (fun i j => by
      fin_cases i <;> fin_cases j
      exacts [rfl, hout.symm, hout, rfl])
    (fun i => by
      fin_cases i
      exacts [hid, hd])
    (δ := 1 / 3) (by norm_num) (x := lane 1) (x' := lane 1)
    (fun i => by
      have h1 := hrow (-(1 + 1 / 3)) (-1) (by norm_num) (by norm_num) (.inl le_rfl)
      have h2 := hrow 1 (1 + 1 / 3) (by norm_num) (by norm_num) (.inr le_rfl)
      fin_cases i
      exacts [⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩])
    (by
      refine (Fin.sum_univ_two _).trans ?_
      show (bif o then θ else θ⁻¹) • (SlicedTangle.id [(U, true)]).eval _root_.id (fun _ _ f => f) +
        (-1 : k) • d.eval _root_.id (fun _ _ f => f) = 0
      rw [heval, neg_smul, one_smul, SlicedTangle.eval_id]
      exact add_neg_cancel _)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, neg_mul, one_mul] at key
  rw [value_eq_of_isIsotopic (k := k) hiso,
    value_eq_of_isIsotopic (k := k) T.isIsotopic_bundleCharted]
  linear_combination -key

end Canon.RibbonValue

end
