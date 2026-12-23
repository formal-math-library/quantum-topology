/-
The triangle identities on the coevaluation, from those on the evaluation.
-/
import Canon.Lemmas.ConformalNet.Dual.CounitMirrored
import Canon.Lemmas.ConformalNet.Dual.FoldIso
import Canon.Lemmas.ConformalNet.Dual.FusionUnique
import Canon.Lemmas.ConformalNet.Dual.TriangleOfMirror
import Canon.Lemmas.ConformalNet.Dual.UnitMirrored
import Canon.Lemmas.ConformalNet.TrivialNet

/-!
# The triangle identities on the coevaluation

The mirror exchanges the evaluation and the coevaluation, fixes their fusions up to isomorphism
and, when the representation defining the unit is symmetric under it, the unit and the counit up
to unitary equivalence. So in either of the two adjunctions the triangle identity on the
coevaluation follows from the one on the evaluation.

## Main results

* `ConformalNet.Net.IsEvaluation.triangles_of_mirror`: the two implications.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

open BiInterval (standard)

namespace Net.IsEvaluation

variable {A T : Net} {τ : TensorProduct A A.reverse T} {r : BicolouredNet T trivial}
  {s : BicolouredNet trivial T} (hr : IsEvaluation τ r) (hs : IsCoevaluation τ.swap s)
  {ρ : TensorProduct T trivial T} {ρ' : TensorProduct trivial T T} {F : BicolouredNet T T}
  (tp : BicolouredNet.TensorProduct ρ ρ' r s F) (hA : A.IsConformal) (C : CircleRep A)
  (hu : UnitsStandard ρ ρ')

/-- **The triangle identities on the coevaluation follow from those on the evaluation.** -/
theorem triangles_of_mirror (hC : C.IsVacuum) (hT : T.IsConformal) (hF : F.IsDefect)
    {φ : BicolouredNet.Fusion r s F}
    (hφl : ∀ x, tp.iso standard (φ.left standard x) =
      leftFactor _ (r.map (standard.leftPartIncl BiInterval.third_le_standard_hi) x))
    (hφr : ∀ y, tp.iso standard (φ.right standard y) =
      rightFactor _ (s.map (standard.rightPartIncl BiInterval.standard_lo_le_third) y))
    {G : BicolouredNet trivial trivial} (hG : G.IsDefect) {ψ : BicolouredNet.Fusion s r G}
    {M : VonNeumannAlgCat.{0}}
    {θ' : ∀ I, (G.alg I).Elements →ₗ[ℂ] M.Elements}
    (hθ' : ∀ I : BiInterval, IsOrientedHom (I.positive = true) (θ' I))
    (hnat : ∀ {I J : BiInterval} (f : BiInterval.Emb I J) x, θ' J (G.map f x) = θ' I x)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : M.Elements →⋆ₐ[ℂ] (H →L[ℂ] H)) (hπ : IsNormalMap fun m => π m)
    {Θ : H ≃ₗᵢ⋆[ℂ] H} (hinv : ∀ v, Θ (Θ v) = v)
    (hl : ∀ (g : Interval.Emb standard.leftPart.mirrorBlack.oriented
        standard.rightPart.mirrorWhite.oriented), (∀ t, (g t : ℝ) = -t) → ∀ x y,
      hr.fold standard.rightPart y = A.map g (hs.fold standard.leftPart x) →
        transpose Θ (π (θ' standard (ψ.right standard y))) = π (θ' standard (ψ.left standard x)))
    (hrt : ∀ (g : Interval.Emb standard.rightPart.mirrorWhite.oriented
        standard.leftPart.mirrorBlack.oriented), (∀ t, (g t : ℝ) = -t) → ∀ x y,
      hs.fold standard.leftPart x = A.map g (hr.fold standard.rightPart y) →
        transpose Θ (π (θ' standard (ψ.left standard x))) = π (θ' standard (ψ.right standard y)))
    {j₀ : H ≃ₗᵢ⋆[ℂ] H} (hj₀ : ∀ v, j₀ (j₀ v) = v) {k : H ≃ₗᵢ⋆[ℂ] H} (hk : ∀ v, k (k v) = v)
    {k' : C.space ≃ₗᵢ⋆[ℂ] C.space} (hk' : ∀ v, k' (k' v) = v) :
    let η := (BicolouredNet.constantSector θ' hθ' π hnat hπ).turned (j := j₀) hj₀
    let ε := counitSector hr hs tp hA C hu
    (BicolouredNet.SatisfiesTriangle φ ψ η ε → BicolouredNet.SatisfiesTriangle' φ ψ η ε) ∧
      (BicolouredNet.SatisfiesTriangle' ψ φ (ε.turned (j := k') hk') (η.turned (j := k) hk) →
        BicolouredNet.SatisfiesTriangle ψ φ (ε.turned (j := k') hk') (η.turned (j := k) hk)) := by
  intro η ε
  obtain ⟨β₀⟩ := hs.nonempty_iso_exchanged hr
  obtain ⟨γ₀⟩ := hr.nonempty_iso_exchanged hs
  let β := β₀.symm
  let γ := γ₀.symm
  obtain ⟨κ₁, hκ₁l, hκ₁r⟩ :=
    φ.exists_iso isConformal_trivial (φ.exchanged.congr β γ (DefectIso.refl _))
  obtain ⟨κ₂, hκ₂l, hκ₂r⟩ := ψ.exists_iso hT (ψ.exchanged.congr γ β (DefectIso.refl _))
  have hβ := IsEvaluation.fold_iso_exchanged hA hr hs β
  have hγ := IsCoevaluation.fold_iso_exchanged hA hr hs γ
  obtain ⟨i, hi⟩ := exists_conjugation H
  obtain ⟨j, hj⟩ := exists_conjugation C.space
  obtain ⟨V, hV, hV'⟩ := exists_counit_mirrored hr hs tp hA C hu φ hC hφl hφr β γ hβ
    hγ κ₁ hκ₁l hκ₁r (j := j) hj
  have swapl : ∀ x, transpose Θ (π (θ' standard (ψ.right standard
      (r.map BiInterval.standardRightExchanged (γ.hom standard.leftPart x))))) =
        π (θ' standard (ψ.left standard x)) := fun x => by
    let k : Interval.Emb standard.leftPart.mirrorBlack.oriented
        standard.leftPart.exchanged.mirrorWhite.oriented :=
      Interval.Emb.incl
        (by norm_num [standard, BiInterval.leftPart, BiInterval.oriented, BiInterval.exchanged,
          BiInterval.mirrorWhite, BiInterval.mirrorBlack])
        (by norm_num [standard, BiInterval.leftPart, BiInterval.oriented, BiInterval.exchanged,
          BiInterval.mirrorWhite, BiInterval.mirrorBlack])
    refine hl (BiInterval.standardRightExchanged.whiteDouble.oriented.comp k) (fun t => ?_) x _
      ?_
    · show standard.rightPart.mirrorWhite.sign *
        (BiInterval.standardRightExchanged.whiteDouble.toFun
          (standard.leftPart.exchanged.mirrorWhite.ofOriented (k t)) : ℝ) = -(t : ℝ)
      refine (congrArg (fun u => standard.rightPart.mirrorWhite.sign * u)
        (BiInterval.Emb.apply_whiteDouble_incl BiInterval.standardRightExchanged (fun _ => rfl)
          _)).trans ?_
      show (1 : ℝ) * ((-1 : ℝ) * (t : ℝ)) = -(t : ℝ)
      ring
    · rw [← hγ standard.leftPart x]
      refine (hr.fold_map BiInterval.standardRightExchanged _).trans ?_
      refine (A.map_map_eq _ _ _ (fun t => ?_) _).symm
      rfl
  have swapr : ∀ y, transpose Θ (π (θ' standard (ψ.left standard
      (s.map BiInterval.standardLeftExchanged (s.map standard.rightPartExchanged
        (β.hom standard.rightPart y)))))) = π (θ' standard (ψ.right standard y)) := fun y => by
    let g : BiInterval.Emb standard.rightPart.exchanged standard.leftPart :=
      BiInterval.standardLeftExchanged.comp standard.rightPartExchanged
    let k : Interval.Emb standard.rightPart.mirrorWhite.oriented
        standard.rightPart.exchanged.mirrorBlack.oriented :=
      Interval.Emb.incl
        (by norm_num [standard, BiInterval.rightPart, BiInterval.oriented, BiInterval.exchanged,
          BiInterval.mirrorWhite, BiInterval.mirrorBlack])
        (by norm_num [standard, BiInterval.rightPart, BiInterval.oriented, BiInterval.exchanged,
          BiInterval.mirrorWhite, BiInterval.mirrorBlack])
    refine hrt (g.blackDouble.oriented.comp k) (fun t => ?_) _ y ?_
    · show standard.leftPart.mirrorBlack.sign * (g.blackDouble.toFun
        (standard.rightPart.exchanged.mirrorBlack.ofOriented (k t)) : ℝ) = -(t : ℝ)
      rw [BiInterval.Emb.apply_blackDouble_incl g fun _ => rfl]
      show (1 : ℝ) * ((-1 : ℝ) * (t : ℝ)) = -(t : ℝ)
      ring
    · rw [← hβ standard.rightPart y]
      refine ((congrArg (hs.fold standard.leftPart) (s.map_comp _ _ _).symm).trans
        (hs.fold_map g _)).trans ?_
      refine (A.map_map_eq _ _ _ (fun t => ?_) _).symm
      rfl
  obtain ⟨U, hU, hU'⟩ := BicolouredNet.exists_unit_mirrored ψ θ' hθ' hnat π hπ β γ κ₂ hκ₂l hκ₂r
    hinv swapl swapr hj₀ (j := i) hi
  exact ⟨fun h => BicolouredNet.satisfiesTriangle'_of_mirror (η := η) (ε := ε) β γ κ₁ κ₂ hκ₁l hκ₁r
      hκ₂l hκ₂r hi hj U hU hU' V hV hV' hT hF hG h,
    fun h => BicolouredNet.satisfiesTriangle_turned_of_mirror (η := η) (ε := ε) β γ κ₁ κ₂ hκ₁l hκ₁r
      hκ₂l hκ₂r hi hj U hU hU' V hV hV' hT hF hG hk hk' h⟩

end Net.IsEvaluation

end ConformalNet
