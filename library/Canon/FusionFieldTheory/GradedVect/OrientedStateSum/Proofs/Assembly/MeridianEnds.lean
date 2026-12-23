/-
The meridians under the reflection of the standard surface.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Assembly.MeridianTowers
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Assembly.StandardEnd

/-!
# Meridians and the ends of a handlebody

The reflection of `z` carries each meridian of the standard surface to itself run backwards, so
a map contracts a meridian after the reflection if and only if it does so before.  Hence a tower
whose first step kills the colours with one meridian that is not contracted gives the clause of
the zeros at that meridian, also when its surface goes to the end after the reflection.

## Main results

* `FusionFieldTheory.Handles.homotopic_map_meridian_reflect_iff`: **a reflected meridian.**
* `FusionFieldTheory.exists_killingFactor_of_meridian`: **the zeros at a meridian.**
-/

open CategoryTheory FiniteGauge FiniteGauge.PrincipalBundleB Manifold3 Set Surface.StandardModel

noncomputable section

namespace FusionFieldTheory.Handles

variable {g : ℕ}

/-- The reflection of `z` exchanges the two sheets of the standard surface. -/
theorem reflectZ_carrierUp (w : planarDomain g) :
    Tower.reflectZ (carrierUp g w : EuclideanSpace ℝ (Fin 3)) =
      (carrierDown g w : EuclideanSpace ℝ (Fin 3)) := by
  ext j
  fin_cases j <;> simp [carrierUp, carrierDown, sheet, Surface.coordFlip_apply]

/-- The reflection of `z` carries a meridian to itself run backwards. -/
theorem reflectZ_meridian (i : Fin g) {s : ℝ} (hs : |s| ≤ radius g) (t : unitInterval) :
    Tower.reflectZ (meridian i hs t : EuclideanSpace ℝ (Fin 3)) =
      ((meridian i hs).symm t : EuclideanSpace ℝ (Fin 3)) := by
  have hflip : ∀ q : EuclideanSpace ℝ (Fin 3), Tower.reflectZ (Tower.reflectZ q) = q := fun q => by
    ext j
    fin_cases j <;> simp [Surface.coordFlip_apply]
  have hdown : ∀ w : planarDomain g, Tower.reflectZ (carrierDown g w : EuclideanSpace ℝ (Fin 3)) =
      (carrierUp g w : EuclideanSpace ℝ (Fin 3)) := fun w => by
    rw [← reflectZ_carrierUp, hflip]
  have hU : ∀ w : planarDomain g, profile g (w : ℂ).re (w : ℂ).im = 0 →
      carrierUp g w = carrierDown g w := fun w h => carrierUp_eq_carrierDown_iff.2 h
  unfold meridian
  rw [Path.trans_symm]
  simp only [Path.trans_apply]
  split_ifs with h
  · simp only [Path.symm_apply, Path.cast_coe, Path.map_coe, Function.comp_apply,
      reflectZ_carrierUp, unitInterval.symm_symm]
  · simp only [Path.symm_apply, Path.cast_coe, Path.map_coe, Function.comp_apply, hdown]

/-- **A reflected meridian.** A map contracts a meridian after the reflection of `z` if and only if
it contracts it. -/
theorem homotopic_map_meridian_reflect_iff {B : Type*} [TopologicalSpace B]
    (R : C(carrier g, carrier g))
    (hR : ∀ q, (R q : EuclideanSpace ℝ (Fin 3)) = Tower.reflectZ (q : EuclideanSpace ℝ (Fin 3)))
    (f : C(carrier g, B)) (i : Fin g) {s : ℝ} (hs : |s| ≤ radius g) :
    ((meridian i hs).map (f.comp R).continuous).Homotopic (Path.refl _) ↔
      ((meridian i hs).map f.continuous).Homotopic (Path.refl _) := by
  have key : ∀ {x y : B} (p : Path x x) (q : Path y y), (∀ t, p t = q.symm t) →
      (p.Homotopic (Path.refl x) ↔ q.Homotopic (Path.refl y)) := by
    intro x y p q h
    obtain rfl : x = y := by simpa using h 0
    rw [show p = q.symm from Path.ext (funext h)]
    exact ⟨fun ⟨H⟩ => ⟨H.symm₂.cast (Path.symm_symm q) Path.refl_symm.symm⟩,
      fun ⟨H⟩ => ⟨H.symm₂.cast rfl Path.refl_symm.symm⟩⟩
  exact key _ _ fun t => congrArg f (Subtype.ext ((hR _).trans (reflectZ_meridian i hs t)))

end FusionFieldTheory.Handles

namespace FusionFieldTheory

variable {G : Type} [Group G] {g : ℕ} {k : Type} [Field k] {C : Type*} [Category C]
  [Preadditive C] [Linear k C] {one : C} {D : Type*} [Category D] (V : D ⥤ C)

/-- **The zeros at a meridian.** A tower whose first step kills the colours that do not contract
a meridian gives the clause of the zeros at it, whether its surface goes to the end by the given
identification or by that after the reflection of `z`. -/
theorem exists_killingFactor_of_meridian (hend : ∀ a : one ⟶ one, ∃ c : k, a = c • 𝟙 one)
    {B : Type} [TopologicalSpace B] (E : PrincipalBundleB G B) (i₀ : Fin g) {r : ℝ}
    (hr : |r| ≤ radius g)
    {L S S' : Type} [TopologicalSpace L] [TopologicalSpace S] [TopologicalSpace S'] {x x' z u : D}
    (i : V.obj u ≅ one) (up : z ⟶ u) (s : carrier g ≃ₜ L)
    (bL : BundleClass G L → (one ⟶ V.obj z))
    (σ : S ≃ₜ carrier g) (γ : S ≃ₜ L) (hγ : ∀ q, γ q = s (σ q))
    (vec : BundleClass G S → (one ⟶ V.obj x)) (P : x ≅ z)
    (hP : ∀ Q, vec Q ≫ V.map P.hom = bL (classPullback (γ.symm : C(L, S)) Q))
    (σ' : S' ≃ₜ carrier g) (γ' : S' ≃ₜ L)
    (hγ' : (∀ q, γ' q = s (σ' q)) ∨
      ∀ q, ∃ h, γ' q = s ⟨Handles.Tower.reflectZ (σ' q : EuclideanSpace ℝ (Fin 3)), h⟩)
    (vec' : BundleClass G S' → (one ⟶ V.obj x')) (P' : x' ≅ z)
    (hP' : ∀ Q, vec' Q ≫ V.map P'.hom = bL (classPullback (γ'.symm : C(L, S')) Q))
    {Y Z T : D} (m : Y ≅ x') (i₁ : V.obj T ≅ one) (step : Y ⟶ Z) (rest : Z ⟶ T)
    (hup : ∃ α : T ⟶ u, IsIso α ∧ m.hom ≫ P'.hom ≫ up = (step ≫ rest) ≫ α)
    (hkill : ∀ f : C(carrier g, B),
      ¬((Handles.meridian i₀ hr).map f.continuous).Homotopic (Path.refl _) →
      vec' (classPullback (σ' : C(S', carrier g)) (classPullback f ⟦E⟧)) ≫ V.map m.inv ≫
        V.map step = 0)
    (f : C(carrier g, B))
    (hf : ¬((Handles.meridian i₀ hr).map f.continuous).Homotopic (Path.refl _)) :
    ∃ (a : k) (X : C) (w : V.obj x ⟶ X) (p : X ⟶ one),
      V.map P.hom ≫ V.map up ≫ i.hom = a • (w ≫ p) ∧
        vec (classPullback (σ : C(S, carrier g)) (classPullback f ⟦E⟧)) ≫ w = 0 := by
  rcases hγ' with hγ' | hγ'
  · exact exists_killingFactor_of_tower V hend i up s bL σ γ hγ vec P hP σ' γ' hγ' vec' P' hP'
      m i₁ step rest hup _ (hkill f hf)
  let R : carrier g ≃ₜ carrier g := Handles.Tower.reflectZ.toHomeomorph.subtype
    fun q => (reflectZ_mem_carrier_iff g q).symm
  refine exists_killingFactor_of_tower V hend i up s bL σ γ hγ vec P hP (σ'.trans R) γ'
    (fun q => (hγ' q).2) vec' P' hP' m i₁ step rest hup _ ?_
  have h := hkill (f.comp (R : C(carrier g, carrier g)))
    (fun h => hf ((Handles.homotopic_map_meridian_reflect_iff
      (R : C(carrier g, carrier g)) (fun _ => rfl) f i₀ hr).1 h))
  rw [← classPullback_comp] at h
  rw [show ((σ'.trans R : S' ≃ₜ carrier g) : C(S', carrier g)) =
    (R : C(carrier g, carrier g)).comp (σ' : C(S', carrier g)) from rfl, ← classPullback_comp]
  exact h

end FusionFieldTheory
