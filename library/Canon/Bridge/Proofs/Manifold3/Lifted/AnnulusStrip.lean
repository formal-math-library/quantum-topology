/-
The lifted strip of an annulus with essential core.
-/
import Canon.Bridge.Proofs.TorusTheorem.Homology.Deck
import Canon.Other.Proofs.Lemmas.Topology.CircleCollapse
import Canon.Other.Proofs.Lemmas.Topology.UniversalCover

/-!
# The strip over an annulus

A map of an annulus that is injective on fundamental groups lifts to a map of a strip to the
universal cover, and one turn of the strip is a deck transformation other than the identity.

## Main results

* `Canon.IsUniversalCover.exists_strip`
-/

noncomputable section

open Set Function Topology unitInterval
open scoped Real

namespace Canon.IsUniversalCover

variable {A : Type*} [TopologicalSpace A] {W : Type*} [TopologicalSpace W] {p : W → A}

/-- **The strip over an annulus.** An annulus that is injective on fundamental groups lifts to a
strip which a deck transformation other than the identity moves by one turn. -/
theorem exists_strip [LocallyPathConnectedSpace A] (hp : IsUniversalCover p)
    (e : C(Circle × I, A)) (hinj : Injective (FundamentalGroup.map e (1, 0))) :
    ∃ (G : C(ℝ × I, W)) (δ : deckTransformations p), δ ≠ 1 ∧
      (∀ x, p (G x) = e (Circle.exp x.1, x.2)) ∧
      ∀ x, δ • G x = G (x.1 + 2 * π, x.2) := by
  have := hp.simplyConnectedSpace
  have cov := hp.isCoveringMap
  have : LocallyPathConnectedSpace W :=
    locallyPathConnectedSpace_of_isLocalHomeomorph cov.isLocalHomeomorph
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  let F : C(ℝ × I, A) := ⟨fun x => e (Circle.exp x.1, x.2), by fun_prop⟩
  obtain ⟨w₀, hw₀⟩ := hp.surjective (F (0, 0))
  obtain ⟨G, ⟨hG0, hG⟩, -⟩ := cov.existsUnique_continuousMap_lifts F (0, 0) w₀ hw₀
  have hGp : ∀ x, p (G x) = F x := fun x => congrFun hG x
  have hper : ∀ x : ℝ × I, F (x.1 + 2 * π, x.2) = F x := fun x => by
    simp [F, Circle.exp_add]
  obtain ⟨δ, hδ⟩ := Canon.exists_deckTransformation_apply_eq cov
    (show p (G (2 * π, 0)) = p w₀ by
      rw [hGp, hw₀, ← hper (0, 0)]; simp)
  have hδp : ∀ y, p (δ • y) = p y := fun y => δ.2 y
  refine ⟨G, δ, fun h => ?_, hGp, ?_⟩
  · have hclosed : G (2 * π, 0) = G (0, 0) := by rw [← hδ, h, one_smul, hG0]
    let γ : Path ((1, 0) : Circle × I) (1, 0) :=
      { toFun := fun t => (Circle.exp (2 * π * (t : ℝ)), 0)
        continuous_toFun := by fun_prop
        source' := by simp
        target' := by simp [Circle.exp_two_pi] }
    let Γ : Path (G (0, 0)) (G (0, 0)) :=
      { toFun := fun t => G (2 * π * (t : ℝ), 0)
        continuous_toFun := by fun_prop
        source' := by simp
        target' := by simpa using hclosed }
    have h0 : e (1, 0) = p (G (0, 0)) := by rw [hGp]; simp [F]
    have hnull : (γ.map e.continuous).Homotopic (Path.refl _) := by
      have h1 := ((SimplyConnectedSpace.paths_homotopic Γ (Path.refl _)).map
        ⟨p, cov.continuous⟩).pathCast h0 h0
      convert h1 using 1
      · exact Path.ext (funext fun t => (hGp (2 * π * (t : ℝ), 0)).symm)
      · exact Path.ext (funext fun t => h0)
    have hγ : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = 1 := hinj (by
      rw [map_one]
      exact Path.Homotopic.Quotient.eq.2 hnull)
    have h1 := windingHom_of_lift (⟨Prod.fst, continuous_fst⟩ : C(Circle × I, Circle)) γ
      (k := 1) ⟨fun t : I => 2 * π * (t : ℝ), by fun_prop⟩ (fun t => rfl) (by simp)
    rw [hγ, map_one, eq_comm, ofAdd_eq_one] at h1
    exact one_ne_zero h1
  · let G₁ : C(ℝ × I, W) := ⟨fun x => δ • G x, δ.1.continuous.comp G.continuous⟩
    let G₂ : C(ℝ × I, W) := ⟨fun x => G (x.1 + 2 * π, x.2), by fun_prop⟩
    obtain ⟨_, -, huniq⟩ := cov.existsUnique_continuousMap_lifts F (0, 0) (δ • w₀)
      ((hδp w₀).trans hw₀)
    have h1 := huniq G₁ ⟨by simp [G₁, hG0], funext fun x => (hδp (G x)).trans (hGp x)⟩
    have h2 := huniq G₂ ⟨by simp [G₂, hδ], funext fun x => (hGp _).trans (hper x)⟩
    exact fun x => DFunLike.congr_fun (h1.trans h2.symm) x

end Canon.IsUniversalCover

end
