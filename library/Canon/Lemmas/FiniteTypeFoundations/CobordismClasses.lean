/-
Equivalence of cobordisms and the homology of composites.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.BoundaryOrientation
import Canon.Lemmas.FiniteTypeFoundations.Topology.Composite
import Canon.Lemmas.FiniteTypeFoundations.Topology.LagrangianAlgebra
import Canon.Lemmas.FiniteTypeFoundations.Topology.SeamHomology

/-!
# Equivalence of cobordisms and composites of Lagrangian cobordisms

Equivalence is an equivalence relation, the Lagrangian conditions depend on the class alone, and
a composite of Lagrangian cobordisms is Lagrangian.

## Main results

* `FiniteTypeFoundations.Cobordism.equivalence_equivalent`.
* `FiniteTypeFoundations.Cobordism.IsLagrangian.of_equivalent`.
* `FiniteTypeFoundations.Cobordism.IsLagrangian.of_isComposite`.
-/

open Set SingularHomology

noncomputable section

namespace FiniteTypeFoundations

/-- The Lagrangian conditions survive a surjection of the homology of the manifold. -/
theorem lagrangian_map {R : Type*} [Ring R] {Hg Hf HM HN : Type*} [AddCommGroup Hg]
    [AddCommGroup Hf] [AddCommGroup HM] [AddCommGroup HN] [Module R Hg] [Module R Hf]
    [Module R HM] [Module R HN] {mp : Hg →ₗ[R] HM} {mm : Hf →ₗ[R] HM} {φ : HM →ₗ[R] HN}
    (hφ : Function.Surjective φ) {Ag : Submodule R Hg} {Af : Submodule R Hf}
    (h₁ : Af.map mm ⊔ LinearMap.range mp = ⊤) (h₂ : Ag.map mp ≤ Af.map mm) :
    Af.map (φ.comp mm) ⊔ LinearMap.range (φ.comp mp) = ⊤ ∧
      Ag.map (φ.comp mp) ≤ Af.map (φ.comp mm) := by
  rw [Submodule.map_comp, Submodule.map_comp, LinearMap.range_comp, ← Submodule.map_sup, h₁,
    Submodule.map_top]
  exact ⟨LinearMap.range_eq_top.2 hφ, Submodule.map_mono h₂⟩

namespace Cobordism

variable {g h f : ℕ}

theorem Equivalent.refl (M : Cobordism g f) : M.Equivalent M :=
  equivalent_of_homeomorph (Homeomorph.refl _) fun _ => rfl

theorem Equivalent.symm {M N : Cobordism g f} (e : M.Equivalent N) : N.Equivalent M := by
  obtain ⟨F, hF, -⟩ := e
  exact equivalent_of_homeomorph F.symm fun p => by rw [← hF, F.symm_apply_apply]

theorem Equivalent.trans {M N K : Cobordism g f} (e : M.Equivalent N) (e' : N.Equivalent K) :
    M.Equivalent K := by
  obtain ⟨F, hF, -⟩ := e
  obtain ⟨G, hG, -⟩ := e'
  exact equivalent_of_homeomorph (F.trans G) fun p => by rw [Homeomorph.trans_apply, hF, hG]

/-- **Equivalence of cobordisms is an equivalence relation.** -/
theorem equivalence_equivalent : Equivalence (Equivalent (g := g) (f := f)) :=
  ⟨Equivalent.refl, fun e => e.symm, fun e e' => e.trans e'⟩

/-- Two representatives of one class are equivalent. -/
theorem equivalent_of_mk_eq {M N : Cobordism g f}
    (e : Quot.mk Equivalent M = Quot.mk Equivalent N) : M.Equivalent N :=
  (equivalence_equivalent.quot_mk_eq_iff M N).1 e

/-- **Being Lagrangian is a property of the class.** -/
theorem IsLagrangian.of_equivalent {M N : Cobordism g f} (e : M.Equivalent N)
    (hM : M.IsLagrangian) : N.IsLagrangian := by
  obtain ⟨F, hF, -⟩ := e
  let Φ : C(M.carrier, N.carrier) := ⟨F, F.continuous⟩
  have ht : firstHomologyMap N.top = (integralH1.map Φ).comp (integralH1.map M.top) := by
    rw [← integralH1.map_comp]
    exact congrArg integralH1.map
      (ContinuousMap.ext fun x => (hF _).symm : N.top = Φ.comp M.top)
  have hb : firstHomologyMap N.bottom = (integralH1.map Φ).comp (integralH1.map M.bottom) := by
    rw [← integralH1.map_comp]
    exact congrArg integralH1.map
      (ContinuousMap.ext fun x => (hF _).symm : N.bottom = Φ.comp M.bottom)
  have hsurj : Function.Surjective (integralH1.map Φ) := by
    intro y
    refine ⟨integralH1.map ⟨F.symm, F.symm.continuous⟩ y, ?_⟩
    rw [← integralH1.map_comp_apply, show Φ.comp ⟨F.symm, F.symm.continuous⟩ =
      ContinuousMap.id N.carrier from ContinuousMap.ext F.apply_symm_apply, integralH1.map_id]
    rfl
  unfold IsLagrangian
  rw [ht, hb]
  exact lagrangian_map hsurj hM.1 hM.2

/-- **A composite of Lagrangian cobordisms is Lagrangian.** -/
theorem IsLagrangian.of_isComposite {M : Cobordism g h} {N : Cobordism h f} {P : Cobordism g f}
    (hP : IsComposite M N P) (hM : M.IsLagrangian) (hN : N.IsLagrangian) : P.IsLagrangian := by
  obtain ⟨i, j, hi, hj, hc, hm, ht, hb, -, -⟩ := hP
  have hs := isSeamGluing_of_isComposite hi hj hc hm
  have et : firstHomologyMap P.top = (integralH1.map i).comp (integralH1.map M.top) := by
    rw [← integralH1.map_comp]
    exact congrArg integralH1.map (ContinuousMap.ext ht : P.top = i.comp M.top)
  have eb : firstHomologyMap P.bottom = (integralH1.map j).comp (integralH1.map N.bottom) := by
    rw [← integralH1.map_comp]
    exact congrArg integralH1.map (ContinuousMap.ext hb : P.bottom = j.comp N.bottom)
  unfold IsLagrangian
  rw [et, eb]
  exact lagrangian_comp hs.range_sup_range_eq_top hs.map_glue hM.1 hM.2 hN.1 hN.2

end Cobordism

end FiniteTypeFoundations

end
