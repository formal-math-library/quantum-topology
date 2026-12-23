/-
The clause of the zeros from towers that cut each meridian first.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Assembly.GenusPositive

/-!
# Towers that cut a meridian first

Let two levels, both the standard surface, go to the end of a bordism by morphisms that carry
their vectors to those of the same classes, and let the long side from the second be, up to an
isomorphism at the empty end, the cell of the reversed bordism.  If the first step of that side
takes the vector of a colour to zero, then the covector of the reversed bordism factors, at the
first level, through a morphism that takes the vector of this colour to zero: the clause of the
zeros of `FusionFieldTheory.exists_handleVectors_of_levels` at a meridian cut by that step.

## Main results

* `FusionFieldTheory.exists_killingFactor_of_tower`: **a meridian from its own tower.**
-/

open CategoryTheory FiniteGauge FiniteGauge.PrincipalBundleB Manifold3
open Surface.StandardModel (carrier)

noncomputable section

namespace FusionFieldTheory

variable {G : Type} [Group G] {g : ℕ} {k : Type} [Field k] {C : Type*} [Category C]
  [Preadditive C] [Linear k C] {one : C} {D : Type*} [Category D] (V : D ⥤ C)

omit [Preadditive C] in
/-- Vectors carried to the same classes of a space agree there. -/
theorem comp_map_eq_of_transport {L S : Type} [TopologicalSpace L] [TopologicalSpace S] {x z : D}
    (s : carrier g ≃ₜ L) (σ : S ≃ₜ carrier g) (γ : S ≃ₜ L) (hγ : ∀ q, γ q = s (σ q))
    (vec : BundleClass G S → (one ⟶ V.obj x)) (bL : BundleClass G L → (one ⟶ V.obj z))
    (P : x ⟶ z) (hP : ∀ Q, vec Q ≫ V.map P = bL (classPullback (γ.symm : C(L, S)) Q))
    (c : BundleClass G (carrier g)) :
    vec (classPullback (σ : C(S, carrier g)) c) ≫ V.map P =
      bL (classPullback (s.symm : C(L, carrier g)) c) := by
  rw [hP, classPullback_comp]
  refine congrArg (fun F => bL (classPullback F c)) (ContinuousMap.ext fun q => ?_)
  exact s.injective (((hγ _).symm.trans (γ.apply_symm_apply q)).trans (s.apply_symm_apply q).symm)

/-- **A meridian from its own tower.** See the module's doc. -/
theorem exists_killingFactor_of_tower (hend : ∀ a : one ⟶ one, ∃ c : k, a = c • 𝟙 one)
    {L S S' : Type} [TopologicalSpace L] [TopologicalSpace S] [TopologicalSpace S'] {x x' z u : D}
    (i : V.obj u ≅ one) (up : z ⟶ u) (s : carrier g ≃ₜ L)
    (bL : BundleClass G L → (one ⟶ V.obj z))
    (σ : S ≃ₜ carrier g) (γ : S ≃ₜ L) (hγ : ∀ q, γ q = s (σ q))
    (vec : BundleClass G S → (one ⟶ V.obj x)) (P : x ≅ z)
    (hP : ∀ Q, vec Q ≫ V.map P.hom = bL (classPullback (γ.symm : C(L, S)) Q))
    (σ' : S' ≃ₜ carrier g) (γ' : S' ≃ₜ L) (hγ' : ∀ q, γ' q = s (σ' q))
    (vec' : BundleClass G S' → (one ⟶ V.obj x')) (P' : x' ≅ z)
    (hP' : ∀ Q, vec' Q ≫ V.map P'.hom = bL (classPullback (γ'.symm : C(L, S')) Q))
    {Y Z T : D} (m : Y ≅ x') (i₁ : V.obj T ≅ one) (step : Y ⟶ Z) (rest : Z ⟶ T)
    (hup : ∃ α : T ⟶ u, IsIso α ∧ m.hom ≫ P'.hom ≫ up = (step ≫ rest) ≫ α)
    (c : BundleClass G (carrier g))
    (hkill : vec' (classPullback (σ' : C(S', carrier g)) c) ≫ V.map m.inv ≫ V.map step = 0) :
    ∃ (a : k) (X : C) (w : V.obj x ⟶ X) (p : X ⟶ one),
      V.map P.hom ≫ V.map up ≫ i.hom = a • (w ≫ p) ∧
        vec (classPullback (σ : C(S, carrier g)) c) ≫ w = 0 := by
  obtain ⟨α, hα, hup⟩ := hup
  obtain ⟨a, ha⟩ := exists_eq_smul_of_upper (P := m.hom ≫ P'.hom) hend V
    ((Category.assoc _ _ _).trans hup) i i₁
  refine exists_killingFactor (V.mapIso P) (V.mapIso P') (w := V.map m.inv ≫ V.map step)
    (p := V.map rest ≫ i₁.hom) ⟨a, ?_⟩ ?_ hkill
  · have h := congrArg (V.map m.inv ≫ ·) ha
    simpa [Linear.comp_smul] using h
  · exact (comp_map_eq_of_transport V s σ γ hγ vec bL P.hom hP c).trans
      (comp_map_eq_of_transport V s σ' γ' hγ' vec' bL P'.hom hP' c).symm

end FusionFieldTheory
