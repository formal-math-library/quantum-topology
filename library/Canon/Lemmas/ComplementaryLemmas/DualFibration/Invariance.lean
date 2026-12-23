import Canon.Lemmas.InfinityCat.CartesianEdgeDual
import Canon.Lemmas.InfinityCat.EquivalenceOverFibration

/-!
# Cartesian fibrations along equivalences over the base

An equivalence over the base has an inverse over the base, and a map that is equivalent over the
base to a Cartesian fibration is a Cartesian fibration.

## Main results

* `ComplementaryLemmas.exists_inverse_over`
* `ComplementaryLemmas.isCartesianEdge_app_iff`
* `ComplementaryLemmas.isCartesianFibration_of_isEquivalenceOver`
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat MonoidalCategory CartesianMonoidalCategory

namespace ComplementaryLemmas

variable {X Y S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S} {e : X ⟶ Y}

/-- An equivalence over the base goes out of an inner fibration. -/
theorem innerFibration_left (h : IsEquivalenceOver p q e) : InnerFibration p :=
  h.2.choose_spec.2.1.1

/-- An equivalence over the base goes to an inner fibration. -/
theorem innerFibration_right (h : IsEquivalenceOver p q e) : InnerFibration q :=
  h.2.choose_spec.2.2.1

variable [Quasicategory S]

/-- An equivalence over the base has an inverse over the base. -/
theorem exists_inverse_over (h : IsEquivalenceOver p q e) :
    ∃ g : Y ⟶ X, IsEquivalenceOver q p g ∧ AreNaturallyEquivalentOver q (g ≫ e) (𝟙 Y) :=
  have := innerFibration_left h
  have := innerFibration_right h
  have : Quasicategory X := quasicategory_of_innerFibration p
  have : Quasicategory Y := quasicategory_of_innerFibration q
  have ⟨h₀, g, hg, h₁, h₂⟩ := h
  ⟨g, ⟨hg, e, h₀, LanglandsSpectral.areNaturallyEquivalentOver_symm h₂,
    LanglandsSpectral.areNaturallyEquivalentOver_symm h₁⟩, h₂⟩

/-- Cartesian edges are invariant under equivalences over the base. -/
theorem isCartesianEdge_app_iff (h : IsEquivalenceOver p q e) (x : X _⦋1⦌) :
    SSet.IsCartesianEdge q (e.app _ x) ↔ SSet.IsCartesianEdge p x := by
  have := innerFibration_left h
  have := innerFibration_right h
  have : Quasicategory X := quasicategory_of_innerFibration p
  have : Quasicategory Y := quasicategory_of_innerFibration q
  have he : opFunctor.map e ≫ opFunctor.map q = opFunctor.map p := by rw [← Functor.map_comp, h.1]
  have : Quasicategory S.op := SSet.JoyalHorn.quasicategory_op
  have : InnerFibration (opFunctor.map q) := SSet.JoyalHorn.innerFibration_op
  have : InnerFibration (opFunctor.map e ≫ opFunctor.map q) := by
    rw [he]
    exact SSet.JoyalHorn.innerFibration_op
  rw [isCartesianEdge_iff_isCoCartesianEdge_op, isCartesianEdge_iff_isCoCartesianEdge_op, ← he]
  exact FoundationalLemmas.isCoCartesianEdge_app_iff h.isEquivalence.op (opObjEquiv.symm x)

/-- A map that is equivalent over the base to a Cartesian fibration is a Cartesian fibration. -/
theorem isCartesianFibration_of_isEquivalenceOver (h : IsEquivalenceOver p q e)
    (hp : SSet.IsCartesianFibration p) : SSet.IsCartesianFibration q := by
  have hq := innerFibration_right h
  obtain ⟨g, hg⟩ := h.2
  obtain ⟨H, h₀, h₁, hHq, hH⟩ := hg.2.2.exists_invertibleTransformation
  refine ⟨hq, fun y f hf => ?_⟩
  -- the lift of the edge at the image of `y`, moved back
  obtain ⟨b, hb, hbf, hbc⟩ := hp.2 (g.app _ y) f (by
    rw [hf, ← NatTrans.comp_app_apply g, hg.1])
  let c := SSet.yonedaEquiv (lift (SSet.const y) (𝟙 Δ[1]) ≫ H)
  have hc₁ : Y.δ 1 c = e.app _ (g.app _ y) := by
    rw [δ_one_component, h₀]
    rfl
  have hc₀ : Y.δ 0 c = y := by
    rw [δ_zero_component, h₁]
    rfl
  obtain ⟨σ, hσ₂, hσ₀, hσ⟩ := exists_triangle_over q (e.app _ b) c
    (by rw [hc₁, ← δ_naturality_apply, hb]) (S.σ 1 f)
    ((δ_comp_σ_succ_apply (i := (1 : Fin 2)) f).trans (by
      rw [← hbf, ← NatTrans.comp_app_apply, h.1]))
    ((δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) (by decide) f).trans (by
      rw [app_component_eq hHq y, Category.assoc, h.1, hg.1, hf]))
  refine ⟨Y.δ 1 σ, ?_, ?_, IsCartesianEdge.long_of_triangle hq σ ?_ ?_⟩
  · exact (δ_comp_δ_self_apply (i := (0 : Fin 2)) σ).symm.trans ((congrArg (Y.δ 0) hσ₀).trans hc₀)
  · rw [δ_naturality_apply, hσ]
    exact δ_comp_σ_self_apply (i := (1 : Fin 2)) f
  · rw [hσ₀]
    exact isCartesianEdge_of_isInvertibleEdge hq (Edge.mk' c) (hH y)
  · rw [hσ₂]
    exact (isCartesianEdge_app_iff h b).2 hbc

end ComplementaryLemmas
