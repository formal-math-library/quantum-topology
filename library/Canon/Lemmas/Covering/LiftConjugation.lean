/-
Induced maps of the fundamental group read in the group of deck transformations.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Mathlib.Topology.Homotopy.Lifting

/-!
# Induced maps and lifts

On a simply connected quotient covering the fundamental group is the deck group.  A map with a
lift which conjugates the deck group by `θ` then induces, after any change of base point back, the
map `θ` up to one conjugation.

* `IsQuotientCoveringMap.deckEquiv`: the isomorphism with the deck group.
* `IsQuotientCoveringMap.exists_deckEquiv_map`: the induced map.
-/

open Topology unitInterval FundamentalGroup

namespace IsQuotientCoveringMap

variable {E X G : Type*} [TopologicalSpace E] [TopologicalSpace X] [Group G] [MulAction G E]
  {p : E → X} (hp : IsQuotientCoveringMap p G)

include hp in
/-- Monodromy commutes with lifts of maps. -/
theorem monodromy_map_lift {ψ : C(X, X)} {Ψ : E → E} (hΨc : Continuous Ψ)
    (hΨ : ∀ z, p (Ψ z) = ψ (p z)) {x y : X} (γ : Path.Homotopic.Quotient x y) (e : p ⁻¹' {x})
    (he : p (Ψ e.1) = ψ x) :
    (hp.isCoveringMap.monodromy (γ.map ψ) ⟨Ψ e.1, he⟩).1 =
      Ψ (hp.isCoveringMap.monodromy γ e).1 := by
  induction γ using Quotient.inductionOn with
  | h γ =>
    have hcov := hp.isCoveringMap
    have h := (hcov.eq_liftPath_iff' (γ := ((γ.map ψ.continuous) : C(I, X))) (e := Ψ e.1)
      (γ_0 := (γ.map ψ.continuous).source.trans he.symm)
      (Γ := ⟨Ψ ∘ hcov.liftPath γ e (γ.source.trans e.2.symm),
        hΨc.comp (hcov.liftPath γ e (γ.source.trans e.2.symm)).continuous⟩)).2
      ⟨funext fun t => (hΨ _).trans (congrArg ψ (congrFun (hcov.liftPath_lifts ..) t)),
        congrArg Ψ (hcov.liftPath_zero ..)⟩
    exact (congrArg (fun Γ : C(I, E) => Γ 1) h).symm

/-- The fundamental group of the base is the group of deck transformations, a class being sent
to the inverse of the transformation which its monodromy gives on the base point. -/
noncomputable def deckEquiv [SimplyConnectedSpace E] {x : X} (e : p ⁻¹' {x}) :
    FundamentalGroup X x ≃* G :=
  (hp.fundamentalGroupEquiv e).trans (MulEquiv.inv' G).symm

/-- The monodromy of a class is the inverse of its deck transformation. -/
theorem deckEquiv_eq_iff [SimplyConnectedSpace E] {x : X} {e : p ⁻¹' {x}}
    {b : FundamentalGroup X x} {g : G} :
    hp.deckEquiv e b = g ↔ (hp.isCoveringMap.monodromy b e).1 = g⁻¹ • e.1 := by
  show ((hp.fundamentalGroupToMulOpposite e b).unop)⁻¹ = g ↔ _
  rw [inv_eq_iff_eq_inv, ← hp.unop_fundamentalGroupToMulOpposite_smul]
  have := hp.isCancelSMul
  exact ⟨fun h => by rw [h], fun h => IsCancelSMul.right_cancel _ _ _ h⟩

/-- A map with a lift which conjugates the deck group by `θ` induces `θ` up to one conjugation,
whatever path is used to come back to the base point. -/
theorem exists_deckEquiv_map [SimplyConnectedSpace E] {ψ : C(X, X)} {Ψ : E → E}
    (hΨc : Continuous Ψ) (hΨ : ∀ z, p (Ψ z) = ψ (p z)) {θ : G →* G}
    (hθ : ∀ g z, Ψ (g • z) = θ g • Ψ z) {x : X} (e : p ⁻¹' {x}) (r : Path (ψ x) x) :
    ∃ δ : G, ∀ b, hp.deckEquiv e (fundamentalGroupMulEquivOfPath r (map ψ x b)) =
      δ * θ (hp.deckEquiv e b) * δ⁻¹ := by
  have hcov := hp.isCoveringMap
  have := hp.isCancelSMul
  have hsmul : ∀ {y z : X} (γ : Path.Homotopic.Quotient y z) (g : G) (w : p ⁻¹' {y}),
      (hcov.monodromy γ ⟨g • w.1, (hp.map_smul g).trans w.2⟩).1 =
        g • (hcov.monodromy γ w).1 := fun {y z} γ g w => by
    have h := congrArg Subtype.val (hp.monodromy_toPermFiber (g := g) (γ := γ) (e := w))
    rw [hp.toPermFiber_apply_apply_coe] at h
    rw [← h]
    congr 2
  let w₀ : p ⁻¹' {ψ x} := ⟨Ψ e.1, (hΨ _).trans (congrArg ψ e.2)⟩
  obtain ⟨δ, hδ⟩ := hp.apply_eq_iff_mem_orbit.1
    ((hcov.monodromy (.mk r) w₀).2.trans e.2.symm :
      p (hcov.monodromy (.mk r) w₀).1 = p e.1)
  replace hδ : δ • e.1 = (hcov.monodromy (.mk r) w₀).1 := hδ
  refine ⟨δ⁻¹, fun b => hp.deckEquiv_eq_iff.2 ?_⟩
  rw [fundamentalGroupMulEquivOfPath_apply]
  show (hcov.monodromy ((Path.Homotopic.Quotient.mk r.symm).trans
    ((Path.Homotopic.Quotient.map (b : Path.Homotopic.Quotient x x) ψ).trans (Path.Homotopic.Quotient.mk r))) e).1 = _
  rw [hcov.monodromy_trans_apply, hcov.monodromy_trans_apply]
  have hback : hcov.monodromy (.mk r.symm) e = ⟨δ⁻¹ • w₀.1, (hp.map_smul _).trans w₀.2⟩ := by
    have h : hcov.monodromy (.mk r) ⟨δ⁻¹ • w₀.1, (hp.map_smul _).trans w₀.2⟩ = e :=
      Subtype.ext (by rw [hsmul, ← hδ, inv_smul_smul])
    conv_lhs => rw [← h]
    rw [← hcov.monodromy_trans_apply, ← Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.eq.2 ⟨(Path.Homotopy.reflTransSymm r).symm⟩,
      Path.Homotopic.Quotient.mk_refl, hcov.monodromy_refl]
    rfl
  have hb : (hcov.monodromy b e).1 = (hp.deckEquiv e b)⁻¹ • e.1 := hp.deckEquiv_eq_iff.1 rfl
  have hmid : hcov.monodromy (Path.Homotopic.Quotient.map (b : Path.Homotopic.Quotient x x) ψ)
      ⟨δ⁻¹ • w₀.1, (hp.map_smul _).trans w₀.2⟩ =
        ⟨(δ⁻¹ * (θ (hp.deckEquiv e b))⁻¹) • w₀.1, (hp.map_smul _).trans w₀.2⟩ :=
    Subtype.ext <| by
      exact (hsmul _ _ w₀).trans (by
        rw [hp.monodromy_map_lift hΨc hΨ b e w₀.2, hb, hθ, map_inv, ← mul_smul])
  rw [hback, hmid, hsmul, ← hδ, ← mul_smul]
  simp [mul_inv_rev, mul_assoc]

end IsQuotientCoveringMap
