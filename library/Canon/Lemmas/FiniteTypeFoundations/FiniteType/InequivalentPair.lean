/-
Two cobordisms which no surgeries along graph claspers join.
-/
import Canon.Lemmas.FiniteTypeFoundations.Examples.NotLagrangian
import Canon.Lemmas.FiniteTypeFoundations.Topology.YkSurgeryKernel

/-!
# Cobordisms which are not `Y_k`-equivalent

In the product the difference of a meridian on the top and on the bottom dies; with the top
parametrised by the turn of a band it does not.  `Y_k`-equivalence keeps what dies, so the two
cobordisms are not `Y_k`-equivalent, for any `k`.

## Main results

* `FiniteTypeFoundations.exists_not_ykEquivalent_identity`.
-/

open Set Topology SingularHomology

noncomputable section

namespace FiniteTypeFoundations

open HandleTwist Windings

/-- **A cobordism which is `Y_k`-equivalent to the product for no `k`**: the product with the top
parametrised by the turn of a band. -/
theorem exists_not_ykEquivalent_identity {g : ℕ} (i : Fin g) :
    ∃ M : Cobordism g g,
      ∀ k, ¬ YkEquivalent k (Quot.mk _ M : CobordismClass g g) (Quot.mk _ (Cobordism.identity g)) := by
  obtain ⟨B, hoff, hband⟩ := exists_bandTurn g
  obtain ⟨M, e, ht, hb⟩ := exists_reparametrised (Cobordism.identity g) B
    fun x hx => hoff x (rim_mem_offBand hx)
  obtain ⟨hbij, -, he⟩ := Cobordism.firstHomologyMap_identity_ends g
  let φ : C(standardSurface g, standardSurface g) := ⟨B, B.continuous⟩
  let E : C((Cobordism.identity g).carrier, M.carrier) := ⟨e, e.continuous⟩
  have hE : Function.Bijective (integralH1.map E) :=
    CategoryTheory.ConcreteCategory.bijective_of_isIso
      (AlgebraicTopology.singularHomologyIsoOfHomeomorph (ModuleCat.of ℤ (ULift.{0} ℤ)) 1 e).hom
  let α : integralH1 (standardSurface g) := meridianClass i
  let c : integralH1 (modelSurface g g) :=
    integralH1.map (modelTop g g) α - integralH1.map (modelBottom g g) α
  have hc : ∀ N : Cobordism g g,
      integralH1.map N.param c = integralH1.map N.top α - integralH1.map N.bottom α := fun N => by
    rw [map_sub, ← integralH1.map_comp_apply, ← integralH1.map_comp_apply]
    rfl
  have he' : integralH1.map (Cobordism.identity g).top α =
      integralH1.map (Cobordism.identity g).bottom α := LinearMap.congr_fun he α
  refine ⟨M, fun k hk => ?_⟩
  have h0 := (hk.param_eq_zero_iff c).2 (by rw [hc, he', sub_self])
  rw [hc, sub_eq_zero] at h0
  have et : integralH1.map M.top α =
      integralH1.map E (integralH1.map (Cobordism.identity g).top (integralH1.map φ α)) := by
    rw [← integralH1.map_comp_apply, ← integralH1.map_comp_apply,
      show M.top = (E.comp (Cobordism.identity g).top).comp φ from ContinuousMap.ext ht]
  have eb : integralH1.map M.bottom α =
      integralH1.map E (integralH1.map (Cobordism.identity g).top α) := by
    rw [he', ← integralH1.map_comp_apply,
      show M.bottom = E.comp (Cobordism.identity g).bottom from ContinuousMap.ext hb]
  have hα : integralH1.map φ α = α := hbij.1 (hE.1 ((et.symm.trans h0).trans eb))
  have h1 := winding_bandTurn_meridianClass i hoff hband
  have h2 : winding ((alongMap i).comp φ) α = winding (alongMap i) α :=
    (winding_comp_apply _ φ _).trans (congrArg (winding (alongMap i)) hα)
  rw [winding_alongMap_eq_zero i
    (show α ∈ surfaceLagrangian g from firstHomologyMap_handlebodyInclusion_meridianClass i)] at h2
  exact one_ne_zero (h1.symm.trans h2)

end FiniteTypeFoundations
