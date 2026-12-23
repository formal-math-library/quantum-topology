/-
Deck groups of irreducible manifolds with boundary have no torsion.
-/
import Canon.Bridge.Proofs.Manifold3.CoverPushBall
import Canon.Lemmas.Port.Topology.DeckGroup
import Canon.Lemmas.Riemannian.Geometrisation.Proofs.TorsionFree
import Mathlib.Analysis.Convex.Contractible

/-!
# Torsion-free deck groups

The points over the interior of a compact connected orientable irreducible 3-manifold with
boundary in its simply connected cover are a space homeomorphic to ℝ³, on which a deck
transformation of finite order would act freely. So there is none but the identity.

## Main results

* `Manifold3.ColourPattern.eq_one_of_pow_eq_one_deckTransformations`: the deck group.
* `Manifold3.ColourPattern.exists_simplyConnected_cover`: the cover.
-/

noncomputable section

open Set Function Topology TopManifold

namespace Manifold3.ColourPattern

/-- Every map of a sphere into a real vector space is homotopic to a constant one. -/
private theorem subsingleton_piTwo_euclidean (x : EuclideanSpace ℝ (Fin 3)) :
    Subsingleton (π_ 2 (EuclideanSpace ℝ (Fin 3)) x) := by
  refine ⟨fun a b => Quotient.inductionOn₂ a b fun f g => Quotient.sound ?_⟩
  refine ⟨{ toFun := fun q => (1 - (q.1 : ℝ)) • f.1 q.2 + (q.1 : ℝ) • g.1 q.2
            continuous_toFun := by fun_prop
            map_zero_left := fun y => by simp
            map_one_left := fun y => by simp
            prop' := fun t y hy => ?_ }⟩
  show (1 - (t : ℝ)) • f.1 y + (t : ℝ) • g.1 y = f.1 y
  rw [g.2 y hy, f.2 y hy, ← add_smul, sub_add_cancel, one_smul]

variable {N W : Type} [TopologicalSpace N] [TopologicalSpace W] [CompactSpace N] [ConnectedSpace N]
  [SimplyConnectedSpace W] {p : W → N}

/-- **The deck group of the simply connected cover has no torsion.** -/
theorem eq_one_of_pow_eq_one_deckTransformations (hor : Canon.IsOrientableManifold 3 N)
    (hirr : IsIrreducible N) (hbd : (boundary 3 N).Nonempty) (hp : IsCoveringMap p)
    (hps : Surjective p) (δ : Port.deckTransformations p) (n : ℕ) (hn : n ≠ 0)
    (h : δ ^ n = 1) : δ = 1 := by
  obtain ⟨e⟩ := nonempty_homeomorph_preimage_compl_boundary
    (IsTopologicalManifold.ofOther hor.1) hor hirr hbd hp hps
  -- a deck transformation as a homeomorphism of space
  let res : Port.deckTransformations p →*
      (↥(p ⁻¹' (boundary 3 N)ᶜ) ≃ₜ ↥(p ⁻¹' (boundary 3 N)ᶜ)) :=
    { toFun := fun d => d.1.subtype fun w => by
        show p w ∈ (boundary 3 N)ᶜ ↔ p (d.1 w) ∈ (boundary 3 N)ᶜ
        rw [d.2 w]
      map_one' := Homeomorph.ext fun _ => rfl
      map_mul' := fun _ _ => Homeomorph.ext fun _ => rfl }
  let conj : Port.deckTransformations p →*
      (EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)) :=
    { toFun := fun d => (e.trans (res d)).trans e.symm
      map_one' := Homeomorph.ext fun y => by rw [map_one]; exact e.symm_apply_apply y
      map_mul' := fun a b => Homeomorph.ext fun y => by
        show e.symm (res (a * b) (e y)) = e.symm (res a (e (e.symm (res b (e y)))))
        rw [e.apply_symm_apply, map_mul]
        rfl }
  have hfix : ∀ (d : Port.deckTransformations p) (y : EuclideanSpace ℝ (Fin 3)),
      conj d y = y → d = 1 := fun d y hy => by
    have hy' : d.1 (e y).1 = (e y).1 := congrArg Subtype.val
      (e.symm.injective (show e.symm (res d (e y)) = e.symm (e y) by
        rw [e.symm_apply_apply]; exact hy))
    exact Subtype.ext (Homeomorph.ext (congrFun
      (hp.eq_of_comp_eq d.1.continuous continuous_id (funext d.2) (e y).1 hy')))
  have h1 : conj δ = 1 :=
    Geometrisation.eq_one_of_isOfFinOrder_of_free (subsingleton_piTwo_euclidean 0)
      (isOfFinOrder_iff_pow_eq_one.2 ⟨n, Nat.pos_of_ne_zero hn, by rw [← map_pow, h, map_one]⟩)
      fun k y hy => by
        rw [← map_pow] at hy ⊢
        rw [hfix _ y hy, map_one]
  exact hfix δ 0 (by rw [h1]; rfl)

omit [TopologicalSpace W] [SimplyConnectedSpace W] [CompactSpace N] in
/-- **The simply connected cover exists.** -/
theorem exists_simplyConnected_cover (hN : IsTopologicalManifold 3 N) :
    ∃ (E : Type) (_ : TopologicalSpace E) (q : E → N), IsCoveringMap q ∧ Surjective q ∧
      SimplyConnectedSpace E ∧ LocallyPathConnectedSpace E ∧ T2Space E := by
  have := hN.t2Space
  have := hN.locallyPathConnectedSpace
  have := hN.pathConnectedSpace
  obtain ⟨E, _, q, hq, hqs, _⟩ :=
    hN.semilocallySimplyConnected.exists_isCoveringMap_simplyConnectedSpace
  exact ⟨E, inferInstance, q, hq, hqs, inferInstance,
    hq.isLocalHomeomorph.locallyPathConnectedSpace, IsCoveringMap.t2Space hq⟩

end Manifold3.ColourPattern

end
