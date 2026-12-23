/-
The deck transformations of the loops of a space mapped into the base of a universal cover.
-/
import Canon.Bridge.Proofs.TorusTheorem.Homology.Deck
import Canon.Lemmas.Covering.SimplyConnectedCover

/-!
# Loops as deck transformations

A map into the base of a universal cover and a point over the image of the base point turn loops
into deck transformations. A loop that lifts to a path from that point to its image under `δ` goes
to `δ⁻¹`; along a lifted path nothing changes, and moving the point conjugates.

## Main definitions

* `Canon.IsUniversalCover.loopDeck`: the deck transformation of a loop.

## Main results

* `Canon.IsUniversalCover.loopDeck_of_lift`: the loop under a lifted path.
* `Canon.IsUniversalCover.loopDeck_conj`: the change along a path.
* `Canon.IsUniversalCover.loopDeck_smul`: the change of the point over the base point.
-/

noncomputable section

open Set Function Topology unitInterval
open Path.Homotopic.Quotient renaming mk → qmk

namespace Canon.IsUniversalCover

variable {M W Y : Type*} [TopologicalSpace M] [TopologicalSpace W] [TopologicalSpace Y]
  {p : W → M} (hp : IsUniversalCover p) [LocallyPathConnectedSpace W] (f : C(Y, M)) {y : Y}
  {w : W}

/-- The deck transformation of a loop, seen from a point over the image of its base point. -/
def loopDeck (h : f y = p w) : FundamentalGroup Y y →* deckTransformations p :=
  (TorusTheorem.deckLoopEquiv hp w).symm.toMonoidHom.comp (FundamentalGroup.mapOfEq f h)

include hp in
omit [LocallyPathConnectedSpace W] in
/-- Every path has a lift from a point over its start. -/
theorem exists_lifted_path {a b : Y} (γ : Path a b) (h : f a = p w) :
    ∃ (w' : W) (Γ : Path w w'), p w' = f b ∧ ∀ u, p (Γ u) = f (γ u) := by
  let c : C(I, M) := f.comp γ.toContinuousMap
  have hc : c 0 = p w := (congrArg f γ.source).trans h
  set L := hp.isCoveringMap.liftPath c w hc
  have hL : ∀ u, p (L u) = c u := congrFun (hp.isCoveringMap.liftPath_lifts c w hc)
  refine ⟨L 1, ⟨L, hp.isCoveringMap.liftPath_zero c w hc, rfl⟩, ?_, hL⟩
  rw [hL]
  exact congrArg f γ.target

/-- A loop that lifts to a path to the image under `δ` gives `δ⁻¹`. -/
theorem loopDeck_of_lift (h : f y = p w) (γ : Path y y) {δ : deckTransformations p}
    (Γ : Path w (δ • w)) (hΓ : ∀ u, p (Γ u) = f (γ u)) :
    hp.loopDeck f h (FundamentalGroup.fromPath (qmk γ)) = δ⁻¹ := by
  refine (TorusTheorem.deckLoopEquiv hp w).symm_apply_eq.2 ?_
  rw [map_inv, TorusTheorem.deckLoopEquiv_apply, deckLoop, inv_inv, hp.pathClass_eq Γ,
    ← Path.Homotopic.Quotient.mk_cast, FundamentalGroup.mapOfEq_apply]
  show (qmk (γ.map f.continuous)).cast h.symm h.symm = _
  rw [← Path.Homotopic.Quotient.mk_cast]
  exact congrArg qmk (Path.ext (funext fun u => (hΓ u).symm))

/-- Every loop lifts to a path to the image of its start. -/
theorem exists_lift_loop (h : f y = p w) (γ : Path y y) :
    ∃ (δ : deckTransformations p) (Γ : Path w (δ • w)), (∀ u, p (Γ u) = f (γ u)) ∧
      hp.loopDeck f h (FundamentalGroup.fromPath (qmk γ)) = δ⁻¹ := by
  have := hp.simplyConnectedSpace
  obtain ⟨w', Γ, hw', hΓ⟩ := hp.exists_lifted_path f γ h
  obtain ⟨δ, hδ⟩ := exists_deckTransformation_apply_eq hp.isCoveringMap (hw'.trans h)
  subst hδ
  exact ⟨δ, Γ, hΓ, hp.loopDeck_of_lift f h γ Γ hΓ⟩

/-- A loop lifts to a path between the point and its image under the transformation of the loop. -/
theorem exists_path_of_loopDeck (h : f y = p w) (γ : Path y y) :
    ∃ Γ : Path w ((hp.loopDeck f h (FundamentalGroup.fromPath (qmk γ)))⁻¹ • w),
      ∀ u, p (Γ u) = f (γ u) := by
  obtain ⟨δ, Γ, hΓ, hδ⟩ := hp.exists_lift_loop f h γ
  exact ⟨Γ.cast rfl (by rw [hδ, inv_inv]), hΓ⟩

/-- If the map is injective on loops at the base point, the loops inject. -/
theorem loopDeck_injective (h : f y = p w) (hf : Injective (FundamentalGroup.map f y)) :
    Injective (hp.loopDeck f h) :=
  (TorusTheorem.deckLoopEquiv hp w).symm.injective.comp fun a b hab => hf (by
    rw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply] at hab
    have h1 := congrArg
      (fun q : Path.Homotopic.Quotient (p w) (p w) => Path.Homotopic.Quotient.cast q h h) hab
    simp only [Path.Homotopic.Quotient.cast_cast, Path.Homotopic.Quotient.cast_rfl_rfl] at h1
    exact h1)

/-- Along a lifted path the transformation of a loop does not change. -/
theorem loopDeck_conj {y' : Y} {w' : W} (h : f y = p w) (h' : f y' = p w') (ρ : Path y y')
    (Γ : Path w w') (hΓ : ∀ u, p (Γ u) = f (ρ u)) (g : FundamentalGroup Y y') :
    hp.loopDeck f h (FundamentalGroup.fromPath (((qmk ρ).trans g.toPath).trans (qmk ρ).symm)) =
      hp.loopDeck f h' g := by
  induction g using Path.Homotopic.Quotient.ind with | mk γ => ?_
  obtain ⟨δ, Δ, hΔ, hδ⟩ := hp.exists_lift_loop f h' γ
  refine Eq.trans ?_ hδ.symm
  have hc : Continuous fun e : W => δ • e := δ.1.continuous
  let Λ : Path w (δ • w) := (Γ.trans Δ).trans (Γ.map hc).symm
  have hΛ : ∀ u, p (Λ u) = f (((ρ.trans γ).trans ρ.symm) u) := fun u => by
    simp only [Λ, Path.trans_apply, Path.symm_apply, Path.map_coe, comp_apply]
    split_ifs
    exacts [hΓ _, hΔ _, (δ.2 _).trans (hΓ _)]
  have := hp.loopDeck_of_lift f h ((ρ.trans γ).trans ρ.symm) Λ hΛ
  rwa [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm] at this

/-- Moving the point by a deck transformation conjugates. -/
theorem loopDeck_smul (h : f y = p w) (t : deckTransformations p) (h' : f y = p (t • w))
    (g : FundamentalGroup Y y) : hp.loopDeck f h' g = t * hp.loopDeck f h g * t⁻¹ := by
  induction g using Path.Homotopic.Quotient.ind with | mk γ => ?_
  obtain ⟨δ, Γ, hΓ, hδ⟩ := hp.exists_lift_loop f h γ
  have hc : Continuous fun e : W => t • e := t.1.continuous
  let Γ' : Path (t • w) ((t * δ * t⁻¹) • (t • w)) :=
    (Γ.map hc).cast rfl (by rw [mul_smul, mul_smul, inv_smul_smul])
  have := hp.loopDeck_of_lift f h' γ Γ' fun u => (t.2 _).trans (hΓ u)
  refine this.trans ?_
  rw [show hp.loopDeck f h (qmk γ) = δ⁻¹ from hδ]
  group

end Canon.IsUniversalCover

end
