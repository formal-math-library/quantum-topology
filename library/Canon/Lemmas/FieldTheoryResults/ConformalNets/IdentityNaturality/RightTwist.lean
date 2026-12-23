/-
Right identity sectors are standard spaces read through mirrored collapses.
-/
import Canon.Lemmas.ConformalNet.Dual.RotatedBimodule
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.Right

/-!
# Right identity sectors and collapses

With the colours exchanged a collapse of the gap collapses a black segment. Two such differ by an
inner automorphism, so a right identity sector is a standard space read through any of them.

## Main definitions

* `FieldTheoryResults.ConformalNets.IsMirroredCollapseHom`: a bijection from the fused defect through one.

## Main results

* `FieldTheoryResults.ConformalNets.exists_isMirroredCollapseHom`: it exists.
* `FieldTheoryResults.ConformalNets.isTwistedStandard_of_mirroredCollapse`: right identity sectors.
-/

open VonNeumannAlgebra ConformalNet ConformalNet.BiInterval

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

variable {A B : Net} {D F : BicolouredNet A B}

/-- A bijection from the fused defect acting on its generators through a mirrored collapse. -/
def IsMirroredCollapseHom (φ : BicolouredNet.Fusion D (BicolouredNet.identity B) F) {c : ℝ → ℝ}
    (hc : IsGapCollapse c) (α : NormalStarAlgHom (F.alg standard).alg (D.alg standard).alg) :
    Prop :=
  Function.Bijective α.toStarAlgHom ∧
    (∀ x, α (φ.left standard x) = D.map (hc.1.mirror.standardEmb.comp standard.leftIncl) x) ∧
      ∀ y, α (φ.right standard y) =
        D.black (hc.1.mirror.standardEmb.compBlack standard.rightUnit) y

/-- Every collapse, mirrored, gives such a bijection. -/
theorem exists_isMirroredCollapseHom (hB : B.IsConformal) (hD : D.IsDefect)
    (hV : ∃ K : Sector D D, K.IsVacuum)
    (φ : BicolouredNet.Fusion D (BicolouredNet.identity B) F) {c : ℝ → ℝ} (hc : IsGapCollapse c) :
    ∃ α, IsMirroredCollapseHom φ hc α := by
  obtain ⟨κ, hκ₁, hκ₂⟩ := φ.exists_iso hB (BicolouredNet.rightUnitFusion hB hD hV)
  let σ : NormalStarAlgHom ((D.padded 0 unitGap).alg standard).alg (D.alg standard).alg :=
    (D.map_oriented hc.1.mirror.standardEmb).toNormalStarAlgHom rfl
  refine ⟨σ.comp (κ.hom standard), (hc.1.mirror.bijective_map D).comp (κ.bijective standard),
    fun x => ?_, fun y => ?_⟩
  · show D.map hc.1.mirror.standardEmb (κ.hom standard (φ.left standard x)) = _
    rw [hκ₁]
    exact (D.map_comp hc.1.mirror.standardEmb standard.leftIncl x).symm
  · show D.map hc.1.mirror.standardEmb (κ.hom standard (φ.right standard y)) = _
    rw [hκ₂]
    exact (D.map_black hc.1.mirror.standardEmb standard.rightUnit y).symm

/-- Two mirrored collapses differ by an inner automorphism. -/
theorem exists_inner_mirror (hD : HasInnerCollapses D.exchanged) {c d : ℝ → ℝ}
    (hc : IsGapCollapse c) (hd : IsGapCollapse d) :
    ∃ u ∈ unitary (D.alg standard).Elements, ∀ z, D.map hd.1.mirror.standardEmb z * u =
      u * D.map hc.1.mirror.standardEmb z := by
  obtain ⟨v, hv, hθ⟩ := hD hd hc
  have hm : ∀ x y : (D.alg standard.exchanged).Elements,
      D.map standardExchanged (x * y) = D.map standardExchanged y * D.map standardExchanged x :=
    (D.map_oriented standardExchanged).map_mul_rev not_isPreserving_standardExchanged
  have hs : ∀ x : (D.alg standard.exchanged).Elements,
      D.map standardExchanged (star x) = star (D.map standardExchanged x) :=
    (D.map_oriented standardExchanged).map_star
  have h₁ := (D.map_oriented standardExchanged).map_one
  let v' : (D.alg standard.exchanged).Elements := v
  refine ⟨D.map standardExchanged v', ⟨?_, ?_⟩, fun z => ?_⟩
  · exact ((congrArg (fun a => a * D.map standardExchanged v') (hs v').symm).trans
      (hm v' (star v')).symm).trans ((congrArg (D.map standardExchanged) hv.2).trans h₁)
  · exact ((congrArg (D.map standardExchanged v' * ·) (hs v').symm).trans
      (hm (star v') v').symm).trans ((congrArg (D.map standardExchanged) hv.1).trans h₁)
  · let e : Emb (standard.pad 0 unitGap) (standard.pad unitGap 0).exchanged :=
      Emb.incl (by simp [BiInterval.pad, BiInterval.exchanged, standard])
        (by simp [BiInterval.pad, BiInterval.exchanged, standard, add_comm])
    have he : ∀ {a : ℝ → ℝ} (ha : IsGapCollapse a), D.map standardExchanged
        (D.map ha.1.standardEmb.exchanged (D.map e z)) = D.map ha.1.mirror.standardEmb z :=
      fun ha => (congrArg (D.map standardExchanged) (D.map_comp _ e z).symm).trans
        ((D.map_comp standardExchanged _ z).symm.trans (congrArg (fun f => D.map f z)
          (Emb.ext (funext fun t => Subtype.ext rfl))))
    have h := congrArg (D.map standardExchanged) (hθ (D.map e z))
    refine ((congrArg (· * D.map standardExchanged v') (he hd).symm).trans
      (hm v' (D.map hd.1.standardEmb.exchanged (D.map e z))).symm).trans
        (h.symm.trans ((hm (D.map hc.1.standardEmb.exchanged (D.map e z)) v').trans
          (congrArg (D.map standardExchanged v' * ·) (he hc))))

/-- **A right identity sector is a standard space read through any mirrored collapse.** -/
theorem isTwistedStandard_of_mirroredCollapse (hD : HasInnerCollapses D.exchanged)
    {φ : BicolouredNet.Fusion D (BicolouredNet.identity B) F} {L : Sector F D}
    (h : L.IsRightIdentity φ) {c : ℝ → ℝ} (hc : IsGapCollapse c)
    {α : NormalStarAlgHom (F.alg standard).alg (D.alg standard).alg}
    (hα : IsMirroredCollapseHom φ hc α) (S : StandardForm (D.alg standard).alg) :
    L.toBimodule.IsTwistedStandard S α (NormalStarAlgHom.id _) := by
  obtain ⟨Φ, hΦ, H, U, l, r, hH, hl, hr, h₁, h₂, h₃⟩ := h
  have hΦg := isGapCollapse_of_isLeftCollapse hΦ
  obtain ⟨u, hu, hθ⟩ := exists_inner_mirror hD hΦg hc
  obtain ⟨G, hG, hgen, hmem⟩ := Sector.generators_fusion φ standard
  refine isTwistedStandard_of_inner hH U h₃ hu hG hgen (fun z hz v => ?_) S
  rcases hmem z hz with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · refine ⟨_, (congrArg (· * u) ((hα.2.1 x).trans
      (D.map_comp hc.1.mirror.standardEmb standard.leftIncl x))).trans
        (hθ (D.map standard.leftIncl x)), ?_⟩
    refine Eq.trans ?_ (h₁ x v)
    refine congrArg (fun e => U (H.upper _ isUpper_standard e v)) ((D.map_comp _ _ x).symm.trans
      (congrArg (fun e => D.map e x) (Emb.ext (funext fun t => Subtype.ext ?_))))
    refine Eq.trans ?_ (hl t).symm
    show - -Φ (-(-(t : ℝ) + 1 / 3)) = Φ ((t : ℝ) - 1 / 3)
    rw [neg_neg]
    congr 1
    ring
  · refine ⟨_, (congrArg (· * u) ((hα.2.2 y).trans
      (D.map_black hc.1.mirror.standardEmb standard.rightUnit y))).trans
        (hθ (D.black standard.rightUnit y)), ?_⟩
    refine Eq.trans ?_ (h₂ y v)
    refine congrArg (fun e => U (H.upper _ isUpper_standard e v)) ((D.map_black _ _ y).symm.trans
      (congrArg (fun e => D.black e y) (BlackEmb.ext (funext fun t => Subtype.ext ?_))))
    refine Eq.trans ?_ (hr t).symm
    show - -Φ (-(-(standard.rightPart.sign * (t : ℝ) + (unitGap : ℝ)) + 1 / 3)) =
      Φ ((t : ℝ) + 1 / 3)
    rw [neg_neg, show standard.rightPart.sign = (1 : ℝ) from rfl, coe_unitGap]
    congr 1
    ring

end FieldTheoryResults.ConformalNets
