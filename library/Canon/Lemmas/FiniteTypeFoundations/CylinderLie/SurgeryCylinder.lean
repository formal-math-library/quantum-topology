/-
Surgery along a graph clasper and homology cylinders.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Cylinder
import Canon.Lemmas.FiniteTypeFoundations.Topology.YkSurgeryKernel

/-!
# Surgery along a graph clasper keeps homology cylinders

Surgery along a connected graph clasper keeps the kernel of the boundary in first homology and
whether the top face fills it, so it keeps homology cylinders.

## Main results

* `FiniteTypeFoundations.YkEquivalent.isHomologyCylinder`.
-/

open Set Metric Topology TopManifold AlgebraicTopology SingularHomology Clasper
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FiniteTypeFoundations

/-- **A cobordism joined to a homology cylinder by surgeries along connected graph claspers is a
homology cylinder.** -/
theorem YkEquivalent.isHomologyCylinder {g k : ℕ} {M N : Cobordism g g}
    (h : YkEquivalent k (Quot.mk _ M : CobordismClass g g) (Quot.mk _ N))
    (hM : M.IsHomologyCylinder) : N.IsHomologyCylinder := by
  have hd : ∀ (L : Cobordism g g) (a b : integralH1 (standardSurface g)),
      integralH1.map L.param (integralH1.map (modelTop g g) a -
        integralH1.map (modelBottom g g) b) =
      integralH1.map L.top a - integralH1.map L.bottom b := fun L a b => by
    rw [map_sub, ← integralH1.map_comp_apply, ← integralH1.map_comp_apply]
    rfl
  have hfill : ∀ A B : Cobordism g g, A.Equivalent B →
      Function.Surjective (integralH1.map A.top) → Function.Surjective (integralH1.map B.top) := by
    rintro A B ⟨F, hF, -⟩ hA
    have hb : B.top = (F : C(A.carrier, B.carrier)).comp A.top :=
      ContinuousMap.ext fun x => (hF _).symm
    have hF' : Function.Bijective (integralH1.map (F : C(A.carrier, B.carrier))) :=
      CategoryTheory.ConcreteCategory.bijective_of_isIso
        (AlgebraicTopology.singularHomologyIsoOfHomeomorph
          (ModuleCat.of ℤ (ULift.{0} ℤ)) 1 F).hom
    intro y
    obtain ⟨x, rfl⟩ := hF'.2 y
    obtain ⟨c, rfl⟩ := hA x
    exact ⟨c, by rw [hb, integralH1.map_comp_apply]⟩
  let fills : CobordismClass g g → Prop :=
    Quot.lift (fun A => Function.Surjective (integralH1.map A.top))
      fun A B hAB => propext ⟨hfill A B hAB, hfill B A
        (Cobordism.equivalent_of_mk_eq (Quot.sound hAB).symm)⟩
  have key : ∀ a b, YkEquivalent k a b → (fills a ↔ fills b) := by
    intro a b hab
    induction hab with
    | rel a b hab =>
      obtain ⟨A, B, rfl, rfl, hAB⟩ := hab
      exact (hAB.param_comp_iff (modelTop g g)).2.symm
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  obtain ⟨⟨hi, hs⟩, -, he⟩ := hM
  have he' : firstHomologyMap N.top = firstHomologyMap N.bottom := LinearMap.ext fun a => by
    have h1 := (h.param_eq_zero_iff _).1 (by
      rw [hd M a a]; exact sub_eq_zero.2 (LinearMap.congr_fun he a))
    rw [hd N a a] at h1
    exact sub_eq_zero.1 h1
  have ht : Function.Bijective (firstHomologyMap N.top) :=
    ⟨(injective_iff_map_eq_zero _).2 fun a ha => hi (by
      have h1 := (h.param_eq_zero_iff _).2 (by rw [hd N a 0, map_zero, sub_zero]; exact ha)
      rw [hd M a 0, map_zero, sub_zero] at h1
      rw [map_zero]; exact h1), (key _ _ h).1 hs⟩
  exact ⟨ht, he' ▸ ht, he'⟩

end FiniteTypeFoundations

end
