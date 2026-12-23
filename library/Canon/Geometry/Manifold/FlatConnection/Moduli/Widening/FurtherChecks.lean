import Canon.Geometry.Manifold.FlatConnection.Moduli
import Mathlib.GroupTheory.PresentedGroup


namespace FlatConnection.FurtherChecks

variable {G : Type*} [Group G]

theorem lift_surfaceWord {g : ℕ} (a : Fin g × Fin 2 → G) :
    FreeGroup.lift a (FreeGroup.mk (surfaceWord g)) =
      (List.ofFn fun i => a (i, 0) * a (i, 1) * (a (i, 0))⁻¹ * (a (i, 1))⁻¹).prod := by
  rw [FreeGroup.lift_mk, surfaceWord, List.ofFn_eq_map]
  generalize List.finRange g = L
  induction L with
  | nil => rfl
  | cons i L ih => simp [List.flatMap_cons, ih, mul_assoc]

theorem exists_equiv_wordVariety_hom {X : Type*} (w : FreeGroup X) :
    ∃ e : wordVariety w (ConjClasses.mk (1 : G)) ≃ (PresentedGroup {w} →* G),
      (∀ ρ x, e ρ (PresentedGroup.of x) = ρ.1 x) ∧
        ∀ (k : ConjAct G) ρ γ,
          e (k • ρ) γ = ConjAct.ofConjAct k * e ρ γ * (ConjAct.ofConjAct k)⁻¹ := by
  have hmem : ∀ ρ : X → G, ρ ∈ wordVariety w (ConjClasses.mk (1 : G)) ↔
      ∀ r ∈ ({w} : Set (FreeGroup X)), FreeGroup.lift ρ r = 1 := fun ρ => by
    simp only [Set.mem_singleton_iff, forall_eq]
    exact ConjClasses.mk_eq_mk_iff_isConj.trans isConj_one_left
  let e : wordVariety w (ConjClasses.mk (1 : G)) ≃ (PresentedGroup {w} →* G) :=
    { toFun ρ := PresentedGroup.toGroup ((hmem ρ.1).1 ρ.2)
      invFun φ := ⟨fun x => φ (PresentedGroup.of x), (hmem _).2 fun r hr => by
          rw [← FreeGroup.lift_unique (f := fun x => φ (PresentedGroup.of x))
            (φ.comp (PresentedGroup.mk _)) fun _ => rfl,
            MonoidHom.comp_apply, PresentedGroup.one_of_mem hr, map_one]⟩
      left_inv ρ := Subtype.ext (funext fun _ => PresentedGroup.toGroup.of _)
      right_inv φ := PresentedGroup.ext fun _ => PresentedGroup.toGroup.of _ }
  refine ⟨e, fun ρ x => PresentedGroup.toGroup.of ((hmem ρ.1).1 ρ.2), fun k ρ γ => ?_⟩
  have : e (k • ρ) = (MulAut.conj (ConjAct.ofConjAct k)).toMonoidHom.comp (e ρ) :=
    PresentedGroup.ext fun x => by
      simp only [e, Equiv.coe_fn_mk, PresentedGroup.toGroup.of, MonoidHom.comp_apply,
        MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply]
      rfl
  rw [this]
  rfl

end FlatConnection.FurtherChecks
