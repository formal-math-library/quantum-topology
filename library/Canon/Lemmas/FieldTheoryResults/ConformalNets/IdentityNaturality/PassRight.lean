/-
The right identity pass of given operations.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.RightQuasi
import Canon.FieldTheoryResults.ConformalNets.Operations

/-!
# The right identity pass

For chosen operations the pass through right identities mirrors the one through left identities:
the bottom identity read through the twist of the lower identity sector, the right quasi-identity,
and the top identity read through the twist of the upper one. Given the three identifications it is
one unitary, it respects the two halves, and fused operators carry passes to passes.

## Main definitions

* `FieldTheoryResults.ConformalNets.IsRightPass`: the composite of the three units.

## Main results

* `FieldTheoryResults.ConformalNets.exists_isRightPass`, `FieldTheoryResults.ConformalNets.IsRightPass.unique`: it
  exists and is unique.
* `FieldTheoryResults.ConformalNets.IsRightPass.isBimoduleUnitary`: it respects the two halves.
* `FieldTheoryResults.ConformalNets.IsRightPass.natural`: it is natural.
* `FieldTheoryResults.ConformalNets.exists_rightPass`: every choice of operations has passes.
-/

open VonNeumannAlgebra ConformalNet ConformalNet.BiInterval

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

variable {O : Operations} {A A' B B' : FiniteNet} {D E : Defect A B} {D' E' : Defect A' B'}
  {H : DefectSector D E} {H' : DefectSector D' E'}
  {U₀ : (O.middle B).space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity B)).sector.space}
  {u : (O.standard D).space ≃ₗᵢ[ℂ] (O.rightUnit D).sector.space}
  {v : (O.standard (O.comp E (Defect.identity B))).space ≃ₗᵢ[ℂ] (O.rightUnit E).sector.space}
  {P : (O.vertical (O.whiskerRight H (Defect.identity B)) (O.rightUnit E)).sector.space ≃ₗᵢ[ℂ]
    (O.vertical (O.rightUnit D) H).sector.space}

/-- `P` is the right identity pass at `H` for the gap unit `U₀` and the twists `u` and `v`: after
the bottom identity and the quasi-identity it is the top identity. -/
def IsRightPass (O : Operations) (H : DefectSector D E)
    (U₀ : (O.middle B).space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity B)).sector.space)
    (u : (O.standard D).space ≃ₗᵢ[ℂ] (O.rightUnit D).sector.space)
    (v : (O.standard (O.comp E (Defect.identity B))).space ≃ₗᵢ[ℂ] (O.rightUnit E).sector.space)
    (P : (O.vertical (O.whiskerRight H (Defect.identity B)) (O.rightUnit E)).sector.space ≃ₗᵢ[ℂ]
      (O.vertical (O.rightUnit D) H).sector.space) : Prop :=
  ∃ Q Υ₁ Υ₂,
    IsSecondUnit (X := H.sector.firstBimodule)
      (Y := (O.vacuum (Defect.identity B)).sector.secondBimodule) U₀
      (O.rightFusion H (Defect.identity B)).product
      (O.rightFusion H (Defect.identity B)).iso Q ∧
    IsFirstUnit (X := (O.rightUnit D).sector.toBimodule) (Y := H.sector.toBimodule) u
      (O.verticalFusion (O.rightUnit D) H).product (O.verticalFusion (O.rightUnit D) H).iso Υ₁ ∧
    IsSecondUnit (X := (O.whiskerRight H (Defect.identity B)).sector.toBimodule)
      (Y := (O.rightUnit E).sector.toBimodule) v
      (O.verticalFusion (O.whiskerRight H (Defect.identity B)) (O.rightUnit E)).product
      (O.verticalFusion (O.whiskerRight H (Defect.identity B)) (O.rightUnit E)).iso Υ₂ ∧
    ∀ η, P (Υ₂ (Q η)) = Υ₁ η

/-- The right identity pass exists. -/
theorem exists_isRightPass (H : DefectSector D E)
    (hU₀ : ∀ n w, U₀ ((O.middle B).rep n w) =
      (O.vacuum (Defect.identity B)).sector.secondBimodule.left n (U₀ w))
    (hu : ∀ y w, u (((O.standard D).right y).unop w) =
      ((O.rightUnit D).sector.toBimodule.right y).unop (u w))
    (hv : ∀ n w, v ((O.standard (O.comp E (Defect.identity B))).rep n w) =
      (O.rightUnit E).sector.toBimodule.left n (v w)) : ∃ P, IsRightPass O H U₀ u v P := by
  obtain ⟨Q, hQ⟩ := exists_isSecondUnit (X := H.sector.firstBimodule) hU₀
    (O.rightFusion H (Defect.identity B)).product (O.rightFusion H (Defect.identity B)).iso
  obtain ⟨Υ₁, h₁⟩ := exists_isFirstUnit (Y := H.sector.toBimodule) hu
    (O.verticalFusion (O.rightUnit D) H).product (O.verticalFusion (O.rightUnit D) H).iso
  obtain ⟨Υ₂, h₂⟩ :=
    exists_isSecondUnit (X := (O.whiskerRight H (Defect.identity B)).sector.toBimodule) hv
      (O.verticalFusion (O.whiskerRight H (Defect.identity B)) (O.rightUnit E)).product
      (O.verticalFusion (O.whiskerRight H (Defect.identity B)) (O.rightUnit E)).iso
  exact ⟨Υ₂.symm.trans (Q.symm.trans Υ₁), Q, Υ₁, Υ₂, hQ, h₁, h₂, fun η => by
    exact congrArg Υ₁ ((congrArg Q.symm (Υ₂.symm_apply_apply (Q η))).trans
      (Q.symm_apply_apply η))⟩

/-- The right identity pass is unique. -/
theorem IsRightPass.unique
    {P₁ : (O.vertical (O.whiskerRight H (Defect.identity B)) (O.rightUnit E)).sector.space ≃ₗᵢ[ℂ]
      (O.vertical (O.rightUnit D) H).sector.space}
    (h : IsRightPass O H U₀ u v P) (h₁ : IsRightPass O H U₀ u v P₁)
    (hu : ∀ y w, u (((O.standard D).right y).unop w) =
      ((O.rightUnit D).sector.toBimodule.right y).unop (u w)) : P = P₁ := by
  obtain ⟨Q, Υ₁, Υ₂, hQ, hΥ₁, hΥ₂, e⟩ := h
  obtain ⟨Q', Υ₁', Υ₂', hQ', hΥ₁', hΥ₂', e'⟩ := h₁
  obtain rfl := hQ.unique hQ'
  obtain rfl := hΥ₁.unique hΥ₁' hu
  obtain rfl := hΥ₂.unique hΥ₂'
  ext z
  obtain ⟨q, rfl⟩ := Υ₂.surjective z
  obtain ⟨η, rfl⟩ := Q.surjective q
  exact (e η).trans (e' η).symm

/-- **The right identity pass respects the two halves**, when the gap unit and the twists read the
two collapses. -/
theorem IsRightPass.isBimoduleUnitary {c d : ℝ → ℝ} {hc : IsGapCollapse c} {hd : IsGapCollapse d}
    (hid : ∀ y, -(2 / 3) ≤ y → c y = y) (hid' : ∀ y, -(2 / 3) ≤ y → d y = y)
    (hU₀ : IsGapUnitRight c d (O.middle B) U₀)
    {α : NormalStarAlgHom ((O.comp D (Defect.identity B)).net.alg standard).alg
      (D.net.alg standard).alg}
    {β : NormalStarAlgHom ((O.comp E (Defect.identity B)).net.alg standard).alg
      (E.net.alg standard).alg}
    (hα : IsMirroredCollapseHom (O.fusion D (Defect.identity B)) hc α)
    (hβ : IsMirroredCollapseHom (O.fusion E (Defect.identity B)) hd β)
    (hu : ∀ y w, u (((O.standard D).right y).unop w) =
      ((O.rightUnit D).sector.toBimodule.right y).unop (u w))
    (hu' : ∀ x w, u ((O.standard D).rep (α x) w) =
      (O.rightUnit D).sector.toBimodule.left x (u w))
    (hv : ∀ n w, v (((O.standard (O.comp E (Defect.identity B))).right n).unop w) =
      ((O.rightUnit E).sector.toBimodule.right (β n)).unop (v w))
    (h : IsRightPass O H U₀ u v P) :
    IsBimoduleUnitary
      (O.vertical (O.whiskerRight H (Defect.identity B)) (O.rightUnit E)).sector.toBimodule
      (O.vertical (O.rightUnit D) H).sector.toBimodule P := by
  obtain ⟨Q, Υ₁, Υ₂, hQ, hΥ₁, hΥ₂, e⟩ := h
  obtain ⟨q₁, q₂⟩ := rightQuasiIdentity_intertwines hc hd hid hid' hU₀
    (H := H.sector) (C := O.rightFusion H (Defect.identity B)) hQ hα hβ
  have hj := (O.verticalFusion (O.rightUnit D) H).isBimoduleUnitary
  have hj' :=
    (O.verticalFusion (O.whiskerRight H (Defect.identity B)) (O.rightUnit E)).isBimoduleUnitary
  have hv₁ : ∀ w, v (((O.standard (O.comp E (Defect.identity B))).right 1).unop w) =
      ((O.rightUnit E).sector.toBimodule.right 1).unop (v w) := fun w => by
    simpa using hv 1 w
  refine ⟨fun x z => ?_, fun y z => ?_⟩
  · obtain ⟨q, rfl⟩ := Υ₂.surjective z
    obtain ⟨η, rfl⟩ := Q.surjective q
    refine (congrArg P ((hΥ₂.intertwines hj' hv₁ (Q η)).2 x).symm).trans
      ((congrArg (fun t => P (Υ₂ t)) (q₁ x η).symm).trans ((e _).trans
        (((hΥ₁.intertwines hu hj (hu' x) η).1).trans ?_)))
    exact congrArg _ (e η).symm
  · obtain ⟨q, rfl⟩ := Υ₂.surjective z
    obtain ⟨η, rfl⟩ := Q.surjective q
    obtain ⟨n, rfl⟩ := hβ.1.2 y
    refine (congrArg P ((hΥ₂.intertwines hj' (hv n) (Q η)).1).symm).trans
      ((congrArg (fun t => P (Υ₂ t)) (q₂ n η).symm).trans ((e _).trans
        (((hΥ₁.intertwines hu hj (hu' 1) η).2 (β n)).trans ?_)))
    exact congrArg _ (e η).symm

/-- **The right identity pass is natural**: operators that carry the three identifications to each
other, fused, carry the pass at `H` to the pass at `H'`. -/
theorem IsRightPass.natural
    {U₀' : (O.middle B').space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity B')).sector.space}
    {u' : (O.standard D').space ≃ₗᵢ[ℂ] (O.rightUnit D').sector.space}
    {v' : (O.standard (O.comp E' (Defect.identity B'))).space ≃ₗᵢ[ℂ] (O.rightUnit E').sector.space}
    {P' : (O.vertical (O.whiskerRight H' (Defect.identity B')) (O.rightUnit E')).sector.space ≃ₗᵢ[ℂ]
      (O.vertical (O.rightUnit D') H').sector.space}
    (h : IsRightPass O H U₀ u v P) (h' : IsRightPass O H' U₀' u' v' P')
    (hu : ∀ y w, u (((O.standard D).right y).unop w) =
      ((O.rightUnit D).sector.toBimodule.right y).unop (u w))
    (hu' : ∀ y w, u' (((O.standard D').right y).unop w) =
      ((O.rightUnit D').sector.toBimodule.right y).unop (u' w))
    {σ₀ : NormalStarAlgHom (B.net.alg gluingInterval).alg (B'.net.alg gluingInterval).alg}
    {σ₁ : NormalStarAlgHom (D.net.alg standard).alg (D'.net.alg standard).alg}
    {σ₂ : NormalStarAlgHom ((O.comp E (Defect.identity B)).net.alg standard).alg
      ((O.comp E' (Defect.identity B')).net.alg standard).alg}
    {W₀ : (O.middle B).space ≃ₗᵢ[ℂ] (O.middle B').space}
    {W₁ : (O.standard D).space ≃ₗᵢ[ℂ] (O.standard D').space}
    {W₂ : (O.standard (O.comp E (Defect.identity B))).space ≃ₗᵢ[ℂ]
      (O.standard (O.comp E' (Defect.identity B'))).space}
    {e₀ : (O.vacuum (Defect.identity B)).sector.space →L[ℂ]
      (O.vacuum (Defect.identity B')).sector.space}
    (he₀ : ∀ w, e₀ (U₀ w) = U₀' (W₀ w))
    {a : (O.rightUnit D).sector.space →L[ℂ] (O.rightUnit D').sector.space}
    (ha : ∀ w, a (u w) = u' (W₁ w))
    {b : (O.rightUnit E).sector.space →L[ℂ] (O.rightUnit E').sector.space}
    (hb : ∀ w, b (v w) = v' (W₂ w))
    {g : H.sector.space →L[ℂ] H'.sector.space}
    {T₀ : (O.whiskerRight H (Defect.identity B)).sector.space →L[ℂ]
      (O.whiskerRight H' (Defect.identity B')).sector.space}
    (hT₀ : IsFusedOperator σ₀ (O.rightFusion H (Defect.identity B)).product
      (O.rightFusion H' (Defect.identity B')).product W₀ g e₀
      (((O.rightFusion H' (Defect.identity B')).iso.symm.toContinuousLinearEquiv : _ →L[ℂ] _) ∘L
        T₀ ∘L ((O.rightFusion H (Defect.identity B)).iso.toContinuousLinearEquiv : _ →L[ℂ] _)))
    {T₁ : (O.vertical (O.rightUnit D) H).sector.space →L[ℂ]
      (O.vertical (O.rightUnit D') H').sector.space}
    (hT₁ : IsFusedOperator σ₁ (O.verticalFusion (O.rightUnit D) H).product
      (O.verticalFusion (O.rightUnit D') H').product W₁ a g
      (((O.verticalFusion (O.rightUnit D') H').iso.symm.toContinuousLinearEquiv : _ →L[ℂ] _) ∘L
        T₁ ∘L ((O.verticalFusion (O.rightUnit D) H).iso.toContinuousLinearEquiv : _ →L[ℂ] _)))
    {T₂ : (O.vertical (O.whiskerRight H (Defect.identity B)) (O.rightUnit E)).sector.space →L[ℂ]
      (O.vertical (O.whiskerRight H' (Defect.identity B')) (O.rightUnit E')).sector.space}
    (hT₂ : IsFusedOperator σ₂
      (O.verticalFusion (O.whiskerRight H (Defect.identity B)) (O.rightUnit E)).product
      (O.verticalFusion (O.whiskerRight H' (Defect.identity B')) (O.rightUnit E')).product W₂ T₀ b
      (((O.verticalFusion (O.whiskerRight H' (Defect.identity B'))
          (O.rightUnit E')).iso.symm.toContinuousLinearEquiv : _ →L[ℂ] _) ∘L
        T₂ ∘L ((O.verticalFusion (O.whiskerRight H (Defect.identity B))
          (O.rightUnit E)).iso.toContinuousLinearEquiv : _ →L[ℂ] _)))
    (z : (O.vertical (O.whiskerRight H (Defect.identity B)) (O.rightUnit E)).sector.space) :
    T₁ (P z) = P' (T₂ z) := by
  obtain ⟨Q, Υ₁, Υ₂, hQ, hΥ₁, hΥ₂, e⟩ := h
  obtain ⟨Q', Υ₁', Υ₂', hQ', hΥ₁', hΥ₂', e'⟩ := h'
  obtain ⟨q, rfl⟩ := Υ₂.surjective z
  obtain ⟨η, rfl⟩ := Q.surjective q
  exact (congrArg T₁ (e η)).trans ((hΥ₁.natural hΥ₁' hu hu' ha hT₁ η).trans
    ((e' (g η)).symm.trans (congrArg P'
      ((congrArg Υ₂' (hQ.natural hQ' he₀ hT₀ η).symm).trans
        (hΥ₂.natural hΥ₂' hb hT₂ (Q η)).symm))))

/-- **Every choice of operations has right identity passes**, for collapses and gap units that do
not depend on the sector. -/
theorem exists_rightPass (O : Operations) {A B : FiniteNet} {D E : Defect A B}
    (H : DefectSector D E) : ∃ U₀ u v P, IsRightPass O H U₀ u v P ∧ IsBimoduleUnitary
      (O.vertical (O.whiskerRight H (Defect.identity B)) (O.rightUnit E)).sector.toBimodule
      (O.vertical (O.rightUnit D) H).sector.toBimodule P := by
  obtain ⟨c, d, hc, hd, hid, hid', hex⟩ := exists_isGapUnitRight
  have hB := B.isConformal
  obtain ⟨U₀, hU₀⟩ := hex hB (V := (O.vacuum (Defect.identity B)).sector)
    ⟨O.standard (Defect.identity B), O.vacuumIso (Defect.identity B),
      O.isBimoduleUnitary_vacuumIso (Defect.identity B)⟩ (O.middle B)
  obtain ⟨α, hα⟩ := exists_isMirroredCollapseHom hB D.isDefect (exists_isVacuum D)
    (O.fusion D (Defect.identity B)) hc
  obtain ⟨β, hβ⟩ := exists_isMirroredCollapseHom hB E.isDefect (exists_isVacuum E)
    (O.fusion E (Defect.identity B)) hd
  obtain ⟨u, hu', hu⟩ := isTwistedStandard_of_mirroredCollapse
    (hasInnerCollapses_exchanged hB D.isDefect)
    (O.isRightIdentity_rightUnit D) hc hα (O.standard D)
  obtain ⟨w, hw', hw⟩ := isTwistedStandard_of_mirroredCollapse
    (hasInnerCollapses_exchanged hB E.isDefect)
    (O.isRightIdentity_rightUnit E) hd hβ (O.standard E)
  obtain ⟨Z, hZl, -, hZr, -⟩ :=
    (O.standard (O.comp E (Defect.identity B))).exists_unitary ((O.standard E).pullback β hβ.1)
  obtain ⟨P, hP⟩ := exists_isRightPass (v := Z.trans w) H hU₀.1 hu
    fun n z => (congrArg w (hZl n z)).trans (hw' n (Z z))
  exact ⟨U₀, u, Z.trans w, P, hP, hP.isBimoduleUnitary hid hid' hU₀ hα hβ hu hu'
    fun n z => (congrArg w (hZr n z)).trans (hw (β n) (Z z))⟩

end FieldTheoryResults.ConformalNets
