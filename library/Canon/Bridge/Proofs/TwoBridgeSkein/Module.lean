/-
The skein module of the complement of a two-bridge knot at `A = ±1` over its boundary torus.
-/
import Canon.Bridge.Proofs.Knot.ExteriorMarking
import Canon.Bridge.Proofs.TwoBridgeSkein.CollarTrace
import Canon.Bridge.Proofs.TwoBridgeSkein.Pair
import Canon.Bridge.Proofs.TwoBridgeSkein.PeripheralTorus
import Canon.Bridge.Proofs.TwoBridgeSkein.SkeinAlgebra
import Canon.Lemmas.Knot.ClaspCurve
import Canon.Lemmas.Knot.OrientedLongitude
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.CharacterVariety.GroupSkein
import Canon.Lemmas.Skein.TorusGenerators
import Canon.Lemmas.Skein.MeridianOperator.TubeCollar

/-!
# The skein module of a two-bridge knot at `A = ±1`

For a knot isotopic to one of bridge number two the skein module of the complement at `A = ±1`
has no torsion over the polynomials in the meridian, and the difference of the actions of the
curves of slopes `(1, 1)` and `(1, -1)` of a preferred tube has values in the image of the action
of `μ ^ 2 - 4`, `μ` the meridian.

## Main results

* `Skein.eq_zero_of_collarAction_aeval_twoBridge`
* `Skein.exists_collarAction_slope_sub_twoBridge`
-/

open scoped Manifold ContDiff
open Metric CharacterVariety

noncomputable section

namespace CharacterVariety.GroupSkeinAlgebra

variable {G : Type*} [Group G]

/-- A conjugate of a member of a commuting pair, or of its inverse, carries the other member with
it. -/
theorem exists_commute_of_isConj {a u v : G} (huv : Commute u v)
    (h : IsConj a u ∨ IsConj a u⁻¹) :
    ∃ c, Commute a c ∧ of ℂ a = of ℂ u ∧ of ℂ (a * c) = of ℂ (u * v) ∧
      of ℂ (a * c⁻¹) = of ℂ (u * v⁻¹) := by
  rcases h with h | h <;> obtain ⟨g, rfl⟩ := isConj_iff.1 h.symm
  · refine ⟨g * v * g⁻¹, huv.map (MulAut.conj g).toMonoidHom, of_conj .., ?_, ?_⟩
    · rw [show g * u * g⁻¹ * (g * v * g⁻¹) = g * (u * v) * g⁻¹ by group, of_conj]
    · rw [show g * u * g⁻¹ * (g * v * g⁻¹)⁻¹ = g * (u * v⁻¹) * g⁻¹ by group, of_conj]
  · refine ⟨g * v⁻¹ * g⁻¹, huv.inv_inv.map (MulAut.conj g).toMonoidHom, ?_, ?_, ?_⟩
    · rw [of_conj, of_inv]
    · rw [show g * u⁻¹ * g⁻¹ * (g * v⁻¹ * g⁻¹) = g * (v * u)⁻¹ * g⁻¹ by group, of_conj, of_inv,
        of_mul_comm]
    · rw [show g * u⁻¹ * g⁻¹ * (g * v⁻¹ * g⁻¹)⁻¹ = g * (v⁻¹ * u)⁻¹ * g⁻¹ by group, of_conj,
        of_inv, of_mul_comm]

/-- Signs in the product of two classes at the trivial representation. -/
theorem sign_eq_of_mul_eq {g h g' h' : G} {ε κ δ₁ δ₂ : ℤˣ} {A : ℂ} (hA : A = 1 ∨ A = -1)
    (he : (ε • of ℂ g) * (κ • of ℂ h) = A • (δ₁ • of ℂ g' + δ₂ • of ℂ h')) : δ₁ = δ₂ := by
  have hv := congrArg (traceHom (R := ℂ) (1 : G →* Matrix.SpecialLinearGroup (Fin 2) ℂ)) he
  simp only [map_mul, map_add, map_smul, Units.smul_def, traceHom_of,
    MonoidHom.one_apply, Matrix.SpecialLinearGroup.coe_one, Matrix.trace_one, Fintype.card_fin,
    smul_eq_mul, zsmul_eq_mul] at hv
  by_contra hne
  rcases Int.units_eq_one_or δ₁ with rfl | rfl <;> rcases Int.units_eq_one_or δ₂ with rfl | rfl <;>
    first
    | exact hne rfl
    | rcases hA with rfl | rfl <;> rcases Int.units_eq_one_or ε with rfl | rfl <;>
      rcases Int.units_eq_one_or κ with rfl | rfl <;> norm_num at hv

end CharacterVariety.GroupSkeinAlgebra

namespace Skein

section Slopes

variable {A : ℂˣ} {G : Type*} [Group G] {loop : ℤ → ℤ → G}
  {Θ : SkeinAlgebra Surface.torusOrientation ℂ A →ₐ[ℂ] GroupSkeinAlgebra ℂ G}

/-- A map of the skein algebra of the torus at `A = ±1` that sends slopes to classes up to sign
gives the slopes `(1, 1)` and `(1, -1)` the same sign. -/
theorem exists_map_slope_sub (hA : A = 1 ∨ A = -1)
    (hΘ : ∀ p q : ℤ, IsCoprime p q →
      ∃ δ : ℤˣ, Θ (torusThreaded ℂ A (p, q)) = δ • GroupSkeinAlgebra.of ℂ (loop p q)) :
    ∃ δ : ℤˣ, Θ (torusThreaded ℂ A (1, 1) - torusThreaded ℂ A (1, -1)) =
      δ • (GroupSkeinAlgebra.of ℂ (loop 1 1) - GroupSkeinAlgebra.of ℂ (loop 1 (-1))) := by
  obtain ⟨ε, hε⟩ := hΘ 1 0 isCoprime_one_left
  obtain ⟨δ₁, h₁⟩ := hΘ 1 1 isCoprime_one_left
  obtain ⟨δ₂, h₂⟩ := hΘ 1 (-1) isCoprime_one_left
  obtain ⟨κ, h₀⟩ := hΘ 0 1 isCoprime_one_right
  have hA' : A⁻¹ = A := by rcases hA with rfl | rfl <;> simp
  have hprod := congrArg Θ (torusThreaded_mul_eq (R := ℂ) (A := A) 1 0 0 1)
  rw [show ((1 : ℤ) * 1 - 0 * 0) = 1 by norm_num, zpow_one, zpow_neg_one, hA', ← smul_add,
    map_mul, map_smul, map_add] at hprod
  norm_num only at hprod
  rw [hε, h₀, h₁, h₂] at hprod
  refine ⟨δ₁, ?_⟩
  rw [map_sub, h₁, h₂, smul_sub, GroupSkeinAlgebra.sign_eq_of_mul_eq
    (hA.imp (fun e => by simp [e]) fun e => by simp [e]) hprod]

/-- The image of `μ ^ 2 - 4`, when that of `μ` is a class up to sign. -/
theorem map_sq_sub_four {z : SkeinAlgebra Surface.torusOrientation ℂ A} {ε : ℤˣ} {a : G}
    (hμ : Θ z = ε • GroupSkeinAlgebra.of ℂ a) :
    Θ (z ^ 2 - 4) = GroupSkeinAlgebra.of ℂ a ^ 2 - 4 := by
  rw [map_sub, map_pow, map_ofNat, hμ, smul_pow, Int.units_sq, one_smul]

end Slopes

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- The boundary torus of a zero-framed tube of a two-bridge knot: a meridian of a two-bridge pair
with a commuting element has the classes of the slopes. -/
theorem exists_twoBridge_boundaryTorus (hK : K.IsotopicB K₀.toSphere)
    (hb : Knot.bridgeNumber K₀ = 2) {T : Knot.Tube K} (hT : T.IsZeroFramed) :
    ∃ (F : C(Canon.Torus, K.complement)) (x : K.complement) (hx : F 1 = x) (l : List ℤ)
      (a b c : FundamentalGroup K.complement x),
      (∀ w, F w = tubeCollar T ((w.2, w.1), 0)) ∧
      Canon.CharacterVariety.IsTwoBridgePair l a b ∧ Odd (Canon.continuedFractionPair l).2 ∧
      Commute a c ∧ GroupSkeinAlgebra.of ℂ a =
        GroupSkeinAlgebra.of ℂ (FundamentalGroup.mapOfEq F hx (Canon.torusBaseClass 1 0)) ∧
      GroupSkeinAlgebra.of ℂ (a * c) =
        GroupSkeinAlgebra.of ℂ (FundamentalGroup.mapOfEq F hx (Canon.torusBaseClass 1 1)) ∧
      GroupSkeinAlgebra.of ℂ (a * c⁻¹) =
        GroupSkeinAlgebra.of ℂ (FundamentalGroup.mapOfEq F hx (Canon.torusBaseClass 1 (-1))) := by
  obtain ⟨F, x, hx, μ, ℓ, hF, hp, hμ, -⟩ := T.exists_isPeripheralPair_collar hT
  obtain ⟨l, a, b, hab, hd, hconj⟩ :=
    Knot.exists_isTwoBridgePair_of_bridgeNumber_eq_two hK hb hp
  obtain ⟨hcomm, hmul, hmul'⟩ := Knot.Tube.mapOfEq_torusBaseClass_eq F hx
  obtain ⟨c, hac, ha, h₁, h₂⟩ := GroupSkeinAlgebra.exists_commute_of_isConj hcomm
    (a := a) (by
      rcases hμ with e | e <;> simp only [e, inv_inv]
      · exact hconj
      · exact hconj.symm)
  exact ⟨F, x, hx, l, a, b, c, hF, hab, hd, hac, ha, hmul ▸ h₁, hmul' ▸ h₂⟩

variable (hK : K.IsotopicB K₀.toSphere)
  (hb : Knot.bridgeNumber K₀ = 2) {T : Knot.Tube K} (hT : T.IsZeroFramed)
  {o : Manifold.Orientation (𝓡 3) K.complement}
  (h : IsCollarOfEnd Surface.torusOrientation o (tubeCollar T)) {A : ℂˣ} (hA : A = 1 ∨ A = -1)

include hK hb hT h hA

/-- At `A = ±1` the torus acts on the skein module of the complement of a two-bridge knot through
its group: a meridian `a` of a two-bridge pair and an element `c` that commutes with it. -/
theorem exists_twoBridge_traceHom :
    ∃ (x : K.complement)
      (ψ : SkeinModule o ℂ A ≃ₗ[ℂ] GroupSkeinAlgebra ℂ (FundamentalGroup K.complement x))
      (Θ : SkeinAlgebra Surface.torusOrientation ℂ A →ₐ[ℂ]
        GroupSkeinAlgebra ℂ (FundamentalGroup K.complement x))
      (l : List ℤ) (a b c : FundamentalGroup K.complement x) (ε δ : ℤˣ),
      Canon.CharacterVariety.IsTwoBridgePair l a b ∧ Odd (Canon.continuedFractionPair l).2 ∧
        Commute a c ∧ (∀ z m, ψ (collarAction h ℂ A z m) = Θ z * ψ m) ∧
        Θ (torusThreaded ℂ A (1, 0)) = ε • GroupSkeinAlgebra.of ℂ a ∧
        Θ (torusThreaded ℂ A (1, 1) - torusThreaded ℂ A (1, -1)) =
          δ • (GroupSkeinAlgebra.of ℂ (a * c) - GroupSkeinAlgebra.of ℂ (a * c⁻¹)) := by
  have : ConnectedSpace K.complement :=
    have := K.pathConnectedSpace_complement_knot
    inferInstance
  obtain ⟨F, x, hx, l, a, b, c, hF, hab, hd, hac, ha, h₁, h₂⟩ :=
    exists_twoBridge_boundaryTorus hK hb hT
  obtain ⟨ψ, Θ, -, hact, hΘ⟩ := h.exists_traceHom finrank_euclideanSpace_fin F hF hx hA
  obtain ⟨ε, hε⟩ := hΘ 1 0 isCoprime_one_left
  obtain ⟨δ, hδ⟩ := exists_map_slope_sub (loop := fun p q =>
    FundamentalGroup.mapOfEq F hx (Canon.torusBaseClass p q)) hA hΘ
  exact ⟨x, ψ, Θ, l, a, b, c, ε, δ, hab, hd, hac, hact, hε.trans (by rw [ha]),
    hδ.trans (by rw [h₁, h₂])⟩

/-- At `A = ±1` no nonzero polynomial in the meridian kills a class of the skein module of the
complement of a two-bridge knot. -/
theorem eq_zero_of_collarAction_aeval_twoBridge {q : Polynomial ℂ} (hq : q ≠ 0)
    {m : SkeinModule o ℂ A}
    (hm : collarAction h ℂ A (Polynomial.aeval (torusThreaded ℂ A (1, 0)) q) m = 0) : m = 0 := by
  obtain ⟨x, ψ, Θ, l, a, b, c, ε, δ, hab, hd, -, hact, hμ, -⟩ :=
    exists_twoBridge_traceHom hK hb hT h hA
  refine ψ.injective ?_
  rw [map_zero]
  have h0 := congrArg ψ hm
  rw [map_zero ψ, hact, ← Polynomial.aeval_algHom_apply Θ, hμ] at h0
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact GroupSkeinAlgebra.eq_zero_of_aeval_mul hab hd hq (by simpa using h0)
  · refine GroupSkeinAlgebra.eq_zero_of_aeval_mul hab hd (q := q.comp (-Polynomial.X))
      (fun e => hq ?_) ?_
    · rw [← Polynomial.comp_neg_X_comp_neg_X q, e, Polynomial.zero_comp]
    · simpa [Polynomial.aeval_comp, Units.smul_def] using h0

/-- At `A = ±1` the difference of the actions of the slopes `(1, 1)` and `(1, -1)` on the skein
module of the complement of a two-bridge knot is divisible by `μ ^ 2 - 4`. -/
theorem exists_collarAction_slope_sub_twoBridge (m : SkeinModule o ℂ A) :
    ∃ m' : SkeinModule o ℂ A,
      collarAction h ℂ A (torusThreaded ℂ A (1, 0) ^ 2 - 4) m' =
        collarAction h ℂ A (torusThreaded ℂ A (1, 1) - torusThreaded ℂ A (1, -1)) m := by
  obtain ⟨x, ψ, Θ, l, a, b, c, ε, δ, hab, hd, hc, hact, hμ, hdiff⟩ :=
    exists_twoBridge_traceHom hK hb hT h hA
  obtain ⟨z, hz⟩ := GroupSkeinAlgebra.exists_sq_sub_four_mul_eq hab hd hc
  refine ⟨ψ.symm (δ • (z * ψ m)), ψ.injective ?_⟩
  rw [hact, hact, LinearEquiv.apply_symm_apply, hdiff, map_sq_sub_four hμ, ← hz,
    mul_smul_comm, smul_mul_assoc, mul_assoc]

end Skein

end
