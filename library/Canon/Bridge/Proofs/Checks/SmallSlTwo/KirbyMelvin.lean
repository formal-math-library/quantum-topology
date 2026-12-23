/-
The invariant τ_ζ of the small quantum group of sl₂ is the SO(3) invariant of Kirby and Melvin.
-/
import Canon.Bridge.Proofs.Checks.SmallSlTwo.TangleValue
import Canon.Bridge.Proofs.Checks.WRT.PSUTwo
import Canon.Bridge.Proofs.HenningsSmall.Presentation
import Canon.Bridge.Proofs.LMO.Geometry
import Canon.Lemmas.SharedLemmasB.Proofs.SO3KirbyMelvinPair
import Canon.Lemmas.Checks.Proofs.WRT.KirbyMelvinSplitting
import Canon.Lemmas.Links3.Proofs.WRT.SO3Components
import Canon.QuantumGroup.SmallSlTwoInvariant

/-!
# The invariant `τ_ζ` of `u_ζ(sl₂)` and the `SO(3)` invariant of Kirby and Melvin

Let `ζ` be a complex root of unity of odd order `ℓ > 1`. The invariant `τ_ζ` of closed oriented
3-manifolds is made with the universal invariant of the small quantum group `u_ζ(sl₂)` and the
quantum trace in `ω = ∑ [2i + 1] V_{2i}`; the `SO(3)` invariant of Kirby and Melvin is made with the
Kauffman bracket. At a primitive `2ℓ`-th root of unity `a` with `a² = ζ⁻¹` they agree up to a power
of a constant whose exponent is the first Betti number. So `τ_ζ` has exactly one value on every
closed connected oriented 3-manifold.

## Main results

* `QuantumGroup.SmallSlTwo.isWRTValue_iff`
* `QuantumGroup.SmallSlTwo.existsUnique_isWRTValue`
-/

noncomputable section

open scoped Manifold ContDiff

namespace QuantumGroup.SmallSlTwo

open AlgebraicTopology (bettiNumber toNat_bettiNumber_congr)
open Canon (LinkDiagram SpatialFramedLink)
open Diagram.Sliced (bottomLinkingMatrix)

variable {ζ : ℂˣ} {ℓ : ℕ} [hodd : Fact (Odd ℓ)] [Fact (IsPrimitiveRoot (ζ : ℂ) ℓ)]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- **The formula on one presentation** is the surgery formula, with the sum of the even colours, of
a diagram of a framed link that presents the manifold. -/
theorem exists_wrtSurgeryValue_eq_oddColourValue (hℓ : 1 < ℓ) {w : List (List Diagram.Elementary)}
    {n : ℕ} {f : Fin n → ℤ} (h : Hennings.IsPresentation w f M o) {A : ℂˣ} (hA : A ^ 2 = ζ⁻¹)
    {T : Canon.ClosedOrientedManifold 3}
    (hT : o.Diffeomorphic (Manifold.Orientation.ofOther T.orientation)) :
    ∃ (F : SpatialFramedLink) (D : LinkDiagram), T.IsPresentedBy F ∧ D.RepresentsFramed F ∧
      wrtSurgeryValue ζ ℓ w f = D.oddColourValue ℓ A := by
  obtain ⟨hdiag, K, hK, hS⟩ := h
  obtain ⟨L, F, e, hKL, hl, hf, hF, hmat⟩ := hK.exists_framedClosure f
  have hfr : (fun i => K.framing i + f i) = f :=
    funext fun i => by rw [hK.2.1 i, hdiag i, zero_add]
  rw [hfr] at hKL
  obtain ⟨D, hD⟩ := F.exists_representsFramed
  refine ⟨F, D, hS.isPresentedBy_other hT hKL hl hf, hD, ?_⟩
  have hpos : ((bottomLinkingMatrix w n + Matrix.diagonal f).map (Int.cast : ℤ → ℝ)).posInertia =
      D.positiveIndex := by
    rw [← hmat]
    exact ((Matrix.posInertia_map_intCast_eq_of_equiv e _ F.linkingMatrix fun _ _ => rfl).trans
      (Canon.IntegralForm.posInertia_map_intCast F.isSymm_linkingMatrix)).trans
        hD.indices_eq_inertia.1.symm
  have hneg : ((bottomLinkingMatrix w n + Matrix.diagonal f).map (Int.cast : ℤ → ℝ)).negInertia =
      D.negativeIndex := by
    rw [← hmat]
    exact ((Matrix.negInertia_map_intCast_eq_of_equiv e _ F.linkingMatrix fun _ _ => rfl).trans
      (Canon.IntegralForm.negInertia_map_intCast F.isSymm_linkingMatrix)).trans
        hD.indices_eq_inertia.2.symm
  obtain ⟨h₁, h₂⟩ := omegaTrace_eq_bracketEval (ζ := ζ) (ℓ := ℓ) hA
  rw [wrtSurgeryValue, Hennings.surgeryValue, piTensorForm_eq_bracketEval hℓ hK f hA e hF hD, hpos,
    hneg, h₁, h₂, LinkDiagram.oddColourValue, Ring.inverse_eq_inv', ← mul_inv,
    mul_comm, div_eq_mul_inv]

/-- The values of the invariant of Kirby and Melvin of connected manifolds are carried along
orientation-preserving diffeomorphisms. -/
theorem isSO3KirbyMelvinValue_of_diffeomorphic {r : ℕ} {a : ℂˣ} {z : ℂ} [ConnectedSpace M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    [IsManifold I' ∞ M'] [T2Space M'] {o' : Manifold.Orientation I' M'}
    (h : Export.IsSO3KirbyMelvinValue r a M o z) (hd : o.Diffeomorphic o') :
    Export.IsSO3KirbyMelvinValue r a M' o' z := by
  obtain ⟨P, oP, f, ⟨n, L, hL, hS⟩, rfl⟩ := Checks.KirbyMelvinSplitting.exists_isSurgeryDiagram h
  obtain ⟨h3, hr, ha⟩ := h.1
  obtain ⟨φ, hφ⟩ := hd
  exact ((SharedLemmasB.SO3KirbyMelvin.isPairValue_empty_iff hr h3 ha).1
    ((SharedLemmasB.SO3KirbyMelvin.isPairValue_empty_iff_exists hr h3 ha).2
      ⟨P, oP, f, ⟨n, L, hL, hS.of_homeomorph φ.toHomeomorph φ.contMDiff hφ⟩, rfl⟩)).2

theorem three_le_of_odd (hℓ : 1 < ℓ) : 3 ≤ ℓ := by
  obtain ⟨c, hc⟩ := hodd.out
  omega

variable [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [BoundarylessManifold I M]

/-- A value of `τ_ζ`, times `η` to the first Betti number, is a value of the invariant of Kirby and
Melvin. -/
theorem IsWRTValue.isSO3KirbyMelvinValue {τ : ℂ} (h : IsWRTValue ζ ℓ M o τ)
    (hE : Module.finrank ℝ E = 3) {a : ℂˣ} (ha : IsPrimitiveRoot (a : ℂ) (2 * ℓ))
    (haζ : a ^ 2 = ζ⁻¹) :
    Export.IsSO3KirbyMelvinValue ℓ a M o (WRT.eta ℓ a ^ (bettiNumber 1 M).toNat * τ) := by
  obtain ⟨hℓ, -, -, n, w, f, hw, rfl⟩ := h
  have h3 := three_le_of_odd hℓ
  obtain ⟨T, hT⟩ := o.exists_otherCopy hE
  obtain ⟨Φ, hΦ⟩ := id hT
  obtain ⟨F, D, hF, hD, hv⟩ := exists_wrtSurgeryValue_eq_oddColourValue hℓ hw haζ hT
  obtain ⟨_, -, x, hx, e⟩ := Published2.Links.SurgeryInvariant.isSO3RTInvariant_iff_kirbyMelvin.1
    (⟨⟨h3, hodd.out, ha⟩, F, hF, D, hD, rfl⟩ : T.IsSO3RTInvariant ℓ a _)
  rw [Published3.Links.SO3.so3RTValue_eq_zpow_mul_oddColourValue D h3 hodd.out ha, ← hv,
    hD.represents.numComponents_eq, show D.positiveIndex = F.sigmaPos from hD.indices_eq_inertia.1,
    show D.negativeIndex = F.sigmaNeg from hD.indices_eq_inertia.2, ← sub_sub,
    Checks.PSUTwo.one_add_sub_sigma hF, ← toNat_bettiNumber_congr Φ.toHomeomorph 1, zpow_natCast,
    pow_add, pow_one, ← WRT.eta_eq_so3Eta, mul_assoc] at e
  rw [mul_left_cancel₀ (WRT.eta_eq_so3Eta ℓ a ▸ LinkDiagram.eta_ne_zero ha h3) e]
  exact isSO3KirbyMelvinValue_of_diffeomorphic hx ⟨Φ.symm, hΦ.diffeomorph_symm⟩

variable [ConnectedSpace M]

/-- The invariant of Kirby and Melvin has exactly one value on every closed connected oriented
3-manifold, over any model. -/
theorem existsUnique_isSO3KirbyMelvinValue (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) {r : ℕ} (h3 : 3 ≤ r) (hr : Odd r) {a : ℂˣ}
    (ha : IsPrimitiveRoot (a : ℂ) (2 * r)) : ∃! z, Export.IsSO3KirbyMelvinValue r a M o z := by
  obtain ⟨T, hT⟩ := o.exists_otherCopy hE
  obtain ⟨Φ, hΦ⟩ := id hT
  have : ConnectedSpace T.carrier := Φ.surjective.connectedSpace Φ.continuous
  obtain ⟨z, hz, huniq⟩ := Export.SO3Colours.existsUnique_kirbyMelvinValue
    (BordismB.ClosedOrientedManifold.ofOther T) r h3 hr a ha
  exact ⟨z, isSO3KirbyMelvinValue_of_diffeomorphic hz ⟨Φ.symm, hΦ.diffeomorph_symm⟩,
    fun y hy => huniq y (isSO3KirbyMelvinValue_of_diffeomorphic hy hT)⟩

/-- **The invariant `τ_ζ` is the `SO(3)` invariant of Kirby and Melvin.** Let `a` be a primitive
`2ℓ`-th root of unity with `a² = ζ⁻¹`. On every closed connected oriented 3-manifold `M` the value
of Kirby and Melvin's invariant at `a` is `η ^ b` times the value of `τ_ζ`, where `b` is the first
Betti number of `M` and `η = (a² - a⁻²) / (i √ℓ)`; on a rational homology sphere, where `b` is `0`,
they are equal. -/
theorem isWRTValue_iff (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3) (hℓ : 1 < ℓ)
    {a : ℂˣ} (ha : IsPrimitiveRoot (a : ℂ) (2 * ℓ)) (haζ : a ^ 2 = ζ⁻¹) (τ : ℂ) :
    IsWRTValue ζ ℓ M o τ ↔
      Export.IsSO3KirbyMelvinValue ℓ a M o (WRT.eta ℓ a ^ (bettiNumber 1 M).toNat * τ) := by
  refine ⟨fun h => h.isSO3KirbyMelvinValue hE ha haζ, fun h => ?_⟩
  have h3 := three_le_of_odd hℓ
  obtain ⟨-, -, -, ⟨_, _, -, hS⟩, -⟩ := Checks.KirbyMelvinSplitting.exists_isSurgeryDiagram h
  obtain ⟨n, w, f, hw⟩ := Hennings.exists_isPresentation_of_isSurgery hE hS
  have : NeZero ℓ := ⟨by omega⟩
  obtain ⟨h₁, h₂⟩ := omegaTrace_ribbonElement_pm_ne_zero (ζ := ζ) h3 two_ne_zero
  have hs : IsWRTValue ζ ℓ M o (wrtSurgeryValue ζ ℓ w f) := ⟨hℓ, h₁, h₂, n, w, f, hw, rfl⟩
  have e := (existsUnique_isSO3KirbyMelvinValue o hE h3 hodd.out ha).unique h
    (hs.isSO3KirbyMelvinValue hE ha haζ)
  have h0 : WRT.eta ℓ a ≠ 0 := WRT.eta_eq_so3Eta ℓ a ▸ LinkDiagram.eta_ne_zero ha h3
  rwa [mul_left_cancel₀ (pow_ne_zero _ h0) e]

/-- A root of unity of odd order `ℓ` is the inverse of the square of one of order `2ℓ`. -/
theorem exists_isPrimitiveRoot_sq_eq_inv :
    ∃ a : ℂˣ, IsPrimitiveRoot (a : ℂ) (2 * ℓ) ∧ a ^ 2 = ζ⁻¹ := by
  have hζ : IsPrimitiveRoot ζ ℓ := IsPrimitiveRoot.coe_units_iff.1 Fact.out
  obtain ⟨c, rfl⟩ := hodd.out
  refine ⟨-ζ ^ c, IsPrimitiveRoot.coe_units_iff.2 ?_, ?_⟩
  · have h1 : orderOf (ζ ^ c) = 2 * c + 1 := (hζ.pow_of_coprime c (by simp)).eq_orderOf.symm
    have h2 : orderOf (-1 : ℂˣ) = 2 := by
      rw [← orderOf_units, Units.val_neg, Units.val_one, orderOf_neg_one, ringChar.eq_zero,
        if_neg two_ne_zero.symm]
    have h := (Commute.all (-1) (ζ ^ c)).orderOf_mul_eq_mul_orderOf_of_coprime (by simp [h1, h2])
    rw [h1, h2, neg_one_mul] at h
    exact h ▸ .orderOf _
  · rw [neg_sq, ← pow_mul, mul_comm, eq_inv_iff_mul_eq_one, ← pow_succ, hζ.pow_eq_one]

/-- **The invariant `τ_ζ` is an invariant.** For every complex root of unity `ζ` of odd order
`ℓ > 1` it has exactly one value on every closed connected oriented 3-manifold. -/
theorem existsUnique_isWRTValue (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3)
    (hℓ : 1 < ℓ) : ∃! τ, IsWRTValue ζ ℓ M o τ := by
  have h3 := three_le_of_odd hℓ
  obtain ⟨a, ha, haζ⟩ := exists_isPrimitiveRoot_sq_eq_inv (ζ := ζ) (ℓ := ℓ)
  have h0 : WRT.eta ℓ a ^ (bettiNumber 1 M).toNat ≠ 0 :=
    pow_ne_zero _ (WRT.eta_eq_so3Eta ℓ a ▸ LinkDiagram.eta_ne_zero ha h3)
  obtain ⟨z, hz, huniq⟩ := existsUnique_isSO3KirbyMelvinValue o hE h3 hodd.out ha
  refine ⟨(WRT.eta ℓ a ^ (bettiNumber 1 M).toNat)⁻¹ * z, ?_, fun τ hτ => ?_⟩
  · exact (isWRTValue_iff o hE hℓ ha haζ _).2 (by rwa [mul_inv_cancel_left₀ h0])
  · rw [← huniq _ ((isWRTValue_iff o hE hℓ ha haζ τ).1 hτ), inv_mul_cancel_left₀ h0]

end QuantumGroup.SmallSlTwo

end
