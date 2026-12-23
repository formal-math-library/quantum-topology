/-
The left identity pass of given operations.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality
import Canon.FieldTheoryResults.ConformalNets.Operations

/-!
# The left identity pass

For chosen operations the pass through left identities is a composite of three units: the bottom
identity read through the twist of the lower identity sector, the quasi-identity, and the top
identity read through the twist of the upper one. Given the three identifications it is one
unitary, it respects the two halves, and fused operators carry passes to passes.

## Main definitions

* `FieldTheoryResults.ConformalNets.IsLeftPass`: the composite of the three units.

## Main results

* `FieldTheoryResults.ConformalNets.exists_isLeftPass`, `FieldTheoryResults.ConformalNets.IsLeftPass.unique`: it
  exists and is unique.
* `FieldTheoryResults.ConformalNets.IsLeftPass.isBimoduleUnitary`: it respects the two halves.
* `FieldTheoryResults.ConformalNets.IsLeftPass.natural`: it is natural.
* `FieldTheoryResults.ConformalNets.exists_leftPass`: every choice of operations has passes.
-/

open VonNeumannAlgebra ConformalNet ConformalNet.BiInterval

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

variable {O : Operations} {A A' B B' : FiniteNet} {D E : Defect A B} {D' E' : Defect A' B'}
  {H : DefectSector D E} {H' : DefectSector D' E'}
  {U₀ : (O.middle A).space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity A)).sector.space}
  {u : (O.standard D).space ≃ₗᵢ[ℂ] (O.leftUnit D).sector.space}
  {v : (O.standard (O.comp (Defect.identity A) E)).space ≃ₗᵢ[ℂ] (O.leftUnit E).sector.space}
  {P : (O.vertical (O.whiskerLeft (Defect.identity A) H) (O.leftUnit E)).sector.space ≃ₗᵢ[ℂ]
    (O.vertical (O.leftUnit D) H).sector.space}

/-- `P` is the left identity pass at `H` for the gap unit `U₀` and the twists `u` and `v`: after
the bottom identity and the quasi-identity it is the top identity. -/
def IsLeftPass (O : Operations) (H : DefectSector D E)
    (U₀ : (O.middle A).space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity A)).sector.space)
    (u : (O.standard D).space ≃ₗᵢ[ℂ] (O.leftUnit D).sector.space)
    (v : (O.standard (O.comp (Defect.identity A) E)).space ≃ₗᵢ[ℂ] (O.leftUnit E).sector.space)
    (P : (O.vertical (O.whiskerLeft (Defect.identity A) H) (O.leftUnit E)).sector.space ≃ₗᵢ[ℂ]
      (O.vertical (O.leftUnit D) H).sector.space) : Prop :=
  ∃ Q Υ₁ Υ₂,
    IsFirstUnit (X := (O.vacuum (Defect.identity A)).sector.firstBimodule)
      (Y := H.sector.secondBimodule) U₀ (O.leftFusion (Defect.identity A) H).product
      (O.leftFusion (Defect.identity A) H).iso Q ∧
    IsFirstUnit (X := (O.leftUnit D).sector.toBimodule) (Y := H.sector.toBimodule) u
      (O.verticalFusion (O.leftUnit D) H).product (O.verticalFusion (O.leftUnit D) H).iso Υ₁ ∧
    IsSecondUnit (X := (O.whiskerLeft (Defect.identity A) H).sector.toBimodule)
      (Y := (O.leftUnit E).sector.toBimodule) v
      (O.verticalFusion (O.whiskerLeft (Defect.identity A) H) (O.leftUnit E)).product
      (O.verticalFusion (O.whiskerLeft (Defect.identity A) H) (O.leftUnit E)).iso Υ₂ ∧
    ∀ η, P (Υ₂ (Q η)) = Υ₁ η

/-- The left identity pass exists. -/
theorem exists_isLeftPass (H : DefectSector D E)
    (hU₀ : ∀ y w, U₀ (((O.middle A).right y).unop w) =
      ((O.vacuum (Defect.identity A)).sector.firstBimodule.right y).unop (U₀ w))
    (hu : ∀ y w, u (((O.standard D).right y).unop w) =
      ((O.leftUnit D).sector.toBimodule.right y).unop (u w))
    (hv : ∀ n w, v ((O.standard (O.comp (Defect.identity A) E)).rep n w) =
      (O.leftUnit E).sector.toBimodule.left n (v w)) : ∃ P, IsLeftPass O H U₀ u v P := by
  obtain ⟨Q, hQ⟩ := exists_isFirstUnit (Y := H.sector.secondBimodule) hU₀
    (O.leftFusion (Defect.identity A) H).product (O.leftFusion (Defect.identity A) H).iso
  obtain ⟨Υ₁, h₁⟩ := exists_isFirstUnit (Y := H.sector.toBimodule) hu
    (O.verticalFusion (O.leftUnit D) H).product (O.verticalFusion (O.leftUnit D) H).iso
  obtain ⟨Υ₂, h₂⟩ :=
    exists_isSecondUnit (X := (O.whiskerLeft (Defect.identity A) H).sector.toBimodule) hv
      (O.verticalFusion (O.whiskerLeft (Defect.identity A) H) (O.leftUnit E)).product
      (O.verticalFusion (O.whiskerLeft (Defect.identity A) H) (O.leftUnit E)).iso
  exact ⟨Υ₂.symm.trans (Q.symm.trans Υ₁), Q, Υ₁, Υ₂, hQ, h₁, h₂, fun η => by
    exact congrArg Υ₁ ((congrArg Q.symm (Υ₂.symm_apply_apply (Q η))).trans
      (Q.symm_apply_apply η))⟩

/-- The left identity pass is unique. -/
theorem IsLeftPass.unique
    {P₁ : (O.vertical (O.whiskerLeft (Defect.identity A) H) (O.leftUnit E)).sector.space ≃ₗᵢ[ℂ]
      (O.vertical (O.leftUnit D) H).sector.space}
    (h : IsLeftPass O H U₀ u v P) (h₁ : IsLeftPass O H U₀ u v P₁)
    (hU₀ : ∀ y w, U₀ (((O.middle A).right y).unop w) =
      ((O.vacuum (Defect.identity A)).sector.firstBimodule.right y).unop (U₀ w))
    (hu : ∀ y w, u (((O.standard D).right y).unop w) =
      ((O.leftUnit D).sector.toBimodule.right y).unop (u w)) : P = P₁ := by
  obtain ⟨Q, Υ₁, Υ₂, hQ, hΥ₁, hΥ₂, e⟩ := h
  obtain ⟨Q', Υ₁', Υ₂', hQ', hΥ₁', hΥ₂', e'⟩ := h₁
  obtain rfl := hQ.unique hQ' hU₀
  obtain rfl := hΥ₁.unique hΥ₁' hu
  obtain rfl := hΥ₂.unique hΥ₂'
  ext z
  obtain ⟨q, rfl⟩ := Υ₂.surjective z
  obtain ⟨η, rfl⟩ := Q.surjective q
  exact (e η).trans (e' η).symm

/-- **The left identity pass respects the two halves**, when the gap unit and the twists read the
two collapses. -/
theorem IsLeftPass.isBimoduleUnitary {c d : ℝ → ℝ} {hc : IsGapCollapse c} {hd : IsGapCollapse d}
    (hid : ∀ y, -(2 / 3) ≤ y → c y = y) (hid' : ∀ y, -(2 / 3) ≤ y → d y = y)
    (hU₀ : IsGapUnit c d (O.middle A) U₀)
    {α : NormalStarAlgHom ((O.comp (Defect.identity A) D).net.alg standard).alg
      (D.net.alg standard).alg}
    {β : NormalStarAlgHom ((O.comp (Defect.identity A) E).net.alg standard).alg
      (E.net.alg standard).alg}
    (hα : IsCollapseHom (O.fusion (Defect.identity A) D) hc α)
    (hβ : IsCollapseHom (O.fusion (Defect.identity A) E) hd β)
    (hu : ∀ y w, u (((O.standard D).right y).unop w) =
      ((O.leftUnit D).sector.toBimodule.right y).unop (u w))
    (hu' : ∀ x w, u ((O.standard D).rep (α x) w) =
      (O.leftUnit D).sector.toBimodule.left x (u w))
    (hv : ∀ n w, v (((O.standard (O.comp (Defect.identity A) E)).right n).unop w) =
      ((O.leftUnit E).sector.toBimodule.right (β n)).unop (v w))
    (h : IsLeftPass O H U₀ u v P) :
    IsBimoduleUnitary
      (O.vertical (O.whiskerLeft (Defect.identity A) H) (O.leftUnit E)).sector.toBimodule
      (O.vertical (O.leftUnit D) H).sector.toBimodule P := by
  obtain ⟨Q, Υ₁, Υ₂, hQ, hΥ₁, hΥ₂, e⟩ := h
  obtain ⟨q₁, q₂⟩ := quasiIdentity_intertwines hc hd hid hid' hU₀
    (H := H.sector) (C := O.leftFusion (Defect.identity A) H) hQ hα hβ
  have hj := (O.verticalFusion (O.leftUnit D) H).isBimoduleUnitary
  have hj' :=
    (O.verticalFusion (O.whiskerLeft (Defect.identity A) H) (O.leftUnit E)).isBimoduleUnitary
  have hv₁ : ∀ w, v (((O.standard (O.comp (Defect.identity A) E)).right 1).unop w) =
      ((O.leftUnit E).sector.toBimodule.right 1).unop (v w) := fun w => by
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

/-- **The left identity pass is natural**: operators that carry the three identifications to each
other, fused, carry the pass at `H` to the pass at `H'`. -/
theorem IsLeftPass.natural
    {U₀' : (O.middle A').space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity A')).sector.space}
    {u' : (O.standard D').space ≃ₗᵢ[ℂ] (O.leftUnit D').sector.space}
    {v' : (O.standard (O.comp (Defect.identity A') E')).space ≃ₗᵢ[ℂ] (O.leftUnit E').sector.space}
    {P' : (O.vertical (O.whiskerLeft (Defect.identity A') H') (O.leftUnit E')).sector.space ≃ₗᵢ[ℂ]
      (O.vertical (O.leftUnit D') H').sector.space}
    (h : IsLeftPass O H U₀ u v P) (h' : IsLeftPass O H' U₀' u' v' P')
    (hU₀ : ∀ y w, U₀ (((O.middle A).right y).unop w) =
      ((O.vacuum (Defect.identity A)).sector.firstBimodule.right y).unop (U₀ w))
    (hU₀' : ∀ y w, U₀' (((O.middle A').right y).unop w) =
      ((O.vacuum (Defect.identity A')).sector.firstBimodule.right y).unop (U₀' w))
    (hu : ∀ y w, u (((O.standard D).right y).unop w) =
      ((O.leftUnit D).sector.toBimodule.right y).unop (u w))
    (hu' : ∀ y w, u' (((O.standard D').right y).unop w) =
      ((O.leftUnit D').sector.toBimodule.right y).unop (u' w))
    {σ₀ : NormalStarAlgHom (A.net.alg gluingInterval).alg (A'.net.alg gluingInterval).alg}
    {σ₁ : NormalStarAlgHom (D.net.alg standard).alg (D'.net.alg standard).alg}
    {σ₂ : NormalStarAlgHom ((O.comp (Defect.identity A) E).net.alg standard).alg
      ((O.comp (Defect.identity A') E').net.alg standard).alg}
    {W₀ : (O.middle A).space ≃ₗᵢ[ℂ] (O.middle A').space}
    {W₁ : (O.standard D).space ≃ₗᵢ[ℂ] (O.standard D').space}
    {W₂ : (O.standard (O.comp (Defect.identity A) E)).space ≃ₗᵢ[ℂ]
      (O.standard (O.comp (Defect.identity A') E')).space}
    {e₀ : (O.vacuum (Defect.identity A)).sector.space →L[ℂ]
      (O.vacuum (Defect.identity A')).sector.space}
    (he₀ : ∀ w, e₀ (U₀ w) = U₀' (W₀ w))
    {a : (O.leftUnit D).sector.space →L[ℂ] (O.leftUnit D').sector.space}
    (ha : ∀ w, a (u w) = u' (W₁ w))
    {b : (O.leftUnit E).sector.space →L[ℂ] (O.leftUnit E').sector.space}
    (hb : ∀ w, b (v w) = v' (W₂ w))
    {g : H.sector.space →L[ℂ] H'.sector.space}
    {T₀ : (O.whiskerLeft (Defect.identity A) H).sector.space →L[ℂ]
      (O.whiskerLeft (Defect.identity A') H').sector.space}
    (hT₀ : IsFusedOperator σ₀ (O.leftFusion (Defect.identity A) H).product
      (O.leftFusion (Defect.identity A') H').product W₀ e₀ g
      (((O.leftFusion (Defect.identity A') H').iso.symm.toContinuousLinearEquiv : _ →L[ℂ] _) ∘L
        T₀ ∘L ((O.leftFusion (Defect.identity A) H).iso.toContinuousLinearEquiv : _ →L[ℂ] _)))
    {T₁ : (O.vertical (O.leftUnit D) H).sector.space →L[ℂ]
      (O.vertical (O.leftUnit D') H').sector.space}
    (hT₁ : IsFusedOperator σ₁ (O.verticalFusion (O.leftUnit D) H).product
      (O.verticalFusion (O.leftUnit D') H').product W₁ a g
      (((O.verticalFusion (O.leftUnit D') H').iso.symm.toContinuousLinearEquiv : _ →L[ℂ] _) ∘L
        T₁ ∘L ((O.verticalFusion (O.leftUnit D) H).iso.toContinuousLinearEquiv : _ →L[ℂ] _)))
    {T₂ : (O.vertical (O.whiskerLeft (Defect.identity A) H) (O.leftUnit E)).sector.space →L[ℂ]
      (O.vertical (O.whiskerLeft (Defect.identity A') H') (O.leftUnit E')).sector.space}
    (hT₂ : IsFusedOperator σ₂
      (O.verticalFusion (O.whiskerLeft (Defect.identity A) H) (O.leftUnit E)).product
      (O.verticalFusion (O.whiskerLeft (Defect.identity A') H') (O.leftUnit E')).product W₂ T₀ b
      (((O.verticalFusion (O.whiskerLeft (Defect.identity A') H')
          (O.leftUnit E')).iso.symm.toContinuousLinearEquiv : _ →L[ℂ] _) ∘L
        T₂ ∘L ((O.verticalFusion (O.whiskerLeft (Defect.identity A) H)
          (O.leftUnit E)).iso.toContinuousLinearEquiv : _ →L[ℂ] _)))
    (z : (O.vertical (O.whiskerLeft (Defect.identity A) H) (O.leftUnit E)).sector.space) :
    T₁ (P z) = P' (T₂ z) := by
  obtain ⟨Q, Υ₁, Υ₂, hQ, hΥ₁, hΥ₂, e⟩ := h
  obtain ⟨Q', Υ₁', Υ₂', hQ', hΥ₁', hΥ₂', e'⟩ := h'
  obtain ⟨q, rfl⟩ := Υ₂.surjective z
  obtain ⟨η, rfl⟩ := Q.surjective q
  exact (congrArg T₁ (e η)).trans ((hΥ₁.natural hΥ₁' hu hu' ha hT₁ η).trans
    ((e' (g η)).symm.trans (congrArg P'
      ((congrArg Υ₂' (hQ.natural hQ' hU₀ hU₀' he₀ hT₀ η).symm).trans
        (hΥ₂.natural hΥ₂' hb hT₂ (Q η)).symm))))

/-- **Every choice of operations has left identity passes**, for collapses and gap units that do not
depend on the sector. -/
theorem exists_leftPass (O : Operations) {A B : FiniteNet} {D E : Defect A B}
    (H : DefectSector D E) : ∃ U₀ u v P, IsLeftPass O H U₀ u v P ∧ IsBimoduleUnitary
      (O.vertical (O.whiskerLeft (Defect.identity A) H) (O.leftUnit E)).sector.toBimodule
      (O.vertical (O.leftUnit D) H).sector.toBimodule P := by
  obtain ⟨c, d, hc, hd, hid, hid', hex⟩ := exists_isGapUnit
  have hA := A.isConformal
  obtain ⟨U₀, hU₀⟩ := hex hA (V := (O.vacuum (Defect.identity A)).sector)
    ⟨O.standard (Defect.identity A), O.vacuumIso (Defect.identity A),
      O.isBimoduleUnitary_vacuumIso (Defect.identity A)⟩ (O.middle A)
  obtain ⟨α, hα⟩ := exists_isCollapseHom hA D.isDefect (exists_isVacuum D)
    (O.fusion (Defect.identity A) D) hc
  obtain ⟨β, hβ⟩ := exists_isCollapseHom hA E.isDefect (exists_isVacuum E)
    (O.fusion (Defect.identity A) E) hd
  obtain ⟨u, hu', hu⟩ := isTwistedStandard_of_collapse
    (hasInnerCollapses_of hA D.isDefect.locality_white D.isDefect.additivity_white)
    (O.isLeftIdentity_leftUnit D) hc hα (O.standard D)
  obtain ⟨w, hw', hw⟩ := isTwistedStandard_of_collapse
    (hasInnerCollapses_of hA E.isDefect.locality_white E.isDefect.additivity_white)
    (O.isLeftIdentity_leftUnit E) hd hβ (O.standard E)
  obtain ⟨Z, hZl, -, hZr, -⟩ :=
    (O.standard (O.comp (Defect.identity A) E)).exists_unitary ((O.standard E).pullback β hβ.1)
  obtain ⟨P, hP⟩ := exists_isLeftPass (v := Z.trans w) H hU₀.1 hu
    fun n z => (congrArg w (hZl n z)).trans (hw' n (Z z))
  exact ⟨U₀, u, Z.trans w, P, hP, hP.isBimoduleUnitary hid hid' hU₀ hα hβ hu hu'
    fun n z => (congrArg w (hZr n z)).trans (hw (β n) (Z z))⟩

end FieldTheoryResults.ConformalNets
