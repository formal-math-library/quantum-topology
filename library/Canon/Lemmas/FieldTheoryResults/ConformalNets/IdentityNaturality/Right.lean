/-
Naturality of right identity sectors.
-/
import Canon.Lemmas.ConformalNet.Dual.FusionExchanged
import Canon.Lemmas.ConformalNet.Dual.HorizontalRotated
import Canon.Lemmas.ConformalNet.Dual.HorizontalTurned
import Canon.Lemmas.ConformalNet.Dual.IdentityExchanged
import Canon.Lemmas.ConformalNet.Dual.SectorConjugate
import Canon.Lemmas.ConformalNet.Reverse
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality

/-!
# Naturality of right identity sectors

The reflection that exchanges the colours carries right identity sectors to left ones and keeps
vertical and horizontal fusion, so the naturality of the right ones is that of the left ones for
the defects in the other direction.

## Main results

* `FieldTheoryResults.ConformalNets.hasInnerCollapses_exchanged`: collapses of exchanged defects.
* `FieldTheoryResults.ConformalNets.rightIdentity_natural_defectSector`: naturality.
-/

open Set VonNeumannAlgebra ConformalNet ConformalNet.BiInterval
open scoped Pointwise

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

variable {A B : Net} {D E F G : BicolouredNet A B}

/-- The points of a white embedding, read with the colours exchanged. -/
theorem range_whiteExchanged {K : Interval} {I : BiInterval} (g : WhiteEmb K I) :
    g.exchanged.toEmb.range = -g.toEmb.range := by
  ext y
  simp only [Interval.Emb.range, mem_neg, mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x, (neg_neg _).symm⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, show -(g.toEmb x : ℝ) = y by rw [hx, neg_neg]⟩

/-- Disjoint interiors stay disjoint after negation. -/
theorem disjoint_interior_neg {s t : Set ℝ} (h : Disjoint (interior s) (interior t)) :
    Disjoint (interior (-s)) (interior (-t)) := by
  have e : ∀ u : Set ℝ, interior (-u) = -interior u := fun u =>
    ((Homeomorph.neg ℝ).preimage_interior u).symm
  rw [e, e, disjoint_left]
  exact fun x hx hy => disjoint_left.1 h hx hy

/-- **Collapses of exchanged defects differ by inner automorphisms.** -/
theorem hasInnerCollapses_exchanged (hB : B.IsConformal) (hD : D.IsDefect) :
    HasInnerCollapses D.exchanged := by
  refine hasInnerCollapses_of hB (fun {I J K} f g h x y => ?_) fun {I K L} f g h => ?_
  · refine hD.locality_black f.exchanged g.exchanged ?_ x y
    rw [show f.exchanged.toEmb.range = -f.toEmb.range from Interval.Emb.range_reverse f.toEmb,
      range_whiteExchanged]
    exact disjoint_interior_neg h
  · refine hD.additivity_black f.exchanged g.exchanged ?_
    rw [show f.exchanged.toEmb.range = -f.toEmb.range from Interval.Emb.range_reverse f.toEmb,
      range_whiteExchanged, ← Set.union_neg, h]
    ext y
    show K.lo ≤ -y ∧ -y ≤ K.hi ↔ -K.hi ≤ y ∧ y ≤ -K.lo
    constructor <;> exact fun h => ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩

/-- The fusion with the black identity defect, in the other direction. -/
abbrev mirroredFusion (φ : BicolouredNet.Fusion D (BicolouredNet.identity B) F) :
    BicolouredNet.Fusion (BicolouredNet.identity B) D.exchanged F.exchanged :=
  φ.exchanged.congr (BicolouredNet.identityExchanged B).symm (DefectIso.refl _)
    (DefectIso.refl _)

/-- The points of a padded interval, with the colours exchanged. -/
def padExchanged : Emb (standard.exchanged.pad 0 unitGap) (standard.pad unitGap 0).exchanged :=
  Emb.incl (by simp [BiInterval.pad, BiInterval.exchanged, standard])
    (by simp [BiInterval.pad, BiInterval.exchanged, standard, coe_unitGap]; norm_num)

/-- The same points, back. -/
def padExchangedInv : Emb (standard.pad unitGap 0).exchanged (standard.exchanged.pad 0 unitGap) :=
  Emb.incl (by simp [BiInterval.pad, BiInterval.exchanged, standard])
    (by simp [BiInterval.pad, BiInterval.exchanged, standard, coe_unitGap]; norm_num)

/-- Every collapse gives a bijection from the exchanged fused defect. -/
theorem exists_isCollapseHom_exchanged (hB : B.IsConformal) (hD : D.IsDefect)
    (hV : ∃ K : Sector D D, K.IsVacuum)
    (φ : BicolouredNet.Fusion D (BicolouredNet.identity B) F) {c : ℝ → ℝ} (hc : IsGapCollapse c) :
    ∃ α, IsCollapseHom (mirroredFusion φ) hc α := by
  obtain ⟨κ, hκ₁, hκ₂⟩ := φ.exists_iso hB (BicolouredNet.rightUnitFusion hB hD hV)
  let ι : NormalStarAlgHom ((D.padded 0 unitGap).alg standard.exchanged).alg
      (D.alg (standard.pad unitGap 0).exchanged).alg :=
    (D.map_oriented padExchanged).toNormalStarAlgHom rfl
  let σ : NormalStarAlgHom (D.exchanged.alg (standard.pad unitGap 0)).alg
      (D.exchanged.alg standard).alg :=
    (D.exchanged.map_oriented hc.1.standardEmb).toNormalStarAlgHom rfl
  refine ⟨σ.comp (ι.comp (κ.hom standard.exchanged)), (hc.1.bijective_map D.exchanged).comp
    ((Function.bijective_iff_has_inverse.2 ⟨D.map padExchangedInv,
      fun x => show D.map padExchangedInv (D.map padExchanged x) = x from
        (D.map_comp _ _ x).symm.trans (D.map_id _ x),
      fun x => show D.map padExchanged (D.map padExchangedInv x) = x from
        (D.map_comp _ _ x).symm.trans (D.map_id _ x)⟩).comp
      (κ.bijective standard.exchanged)), fun x => ?_, fun y => ?_⟩
  · let g : Interval.Emb standard.leftPart.oriented standard.exchanged.rightPart.oriented :=
      Interval.Emb.incl
        (by norm_num [BiInterval.oriented, standard, leftPart, rightPart, BiInterval.exchanged])
        (by norm_num [BiInterval.oriented, standard, leftPart, rightPart, BiInterval.exchanged])
    show D.map hc.1.standardEmb.exchanged (D.map padExchanged (κ.hom standard.exchanged
      (φ.right standard.exchanged ((BicolouredNet.identityExchanged B).symm.hom standard.leftPart
        x)))) = _
    refine ((congrArg (fun z => D.map hc.1.standardEmb.exchanged (D.map padExchanged z))
      (hκ₂ _ _)).trans (congrArg (fun z => D.map hc.1.standardEmb.exchanged
        (D.map padExchanged (D.black standard.exchanged.rightUnit z)))
          (BicolouredNet.identityExchanged_symm_apply B standard.leftPart x g fun _ => rfl))).trans
            ?_
    show D.map hc.1.standardEmb.exchanged (D.map padExchanged
      (D.black standard.exchanged.rightUnit (B.map g x))) =
        D.black (hc.1.standardEmb.compWhite standard.leftUnit).exchanged x
    refine (congrArg (fun z => D.map hc.1.standardEmb.exchanged (D.map padExchanged z))
      (D.black_comp standard.exchanged.rightUnit g x).symm).trans ?_
    refine (congrArg (D.map hc.1.standardEmb.exchanged) (D.map_black padExchanged _ x).symm).trans
      ((D.map_black hc.1.standardEmb.exchanged _ x).symm.trans (congrArg (fun e => D.black e x)
        (BlackEmb.ext (funext fun t => Subtype.ext (congrArg Neg.neg (congrArg c ?_))))))
    show -(standard.exchanged.rightPart.sign * (t : ℝ) + (unitGap : ℝ)) =
      standard.leftPart.sign * (t : ℝ) + -(unitGap : ℝ)
    rw [show standard.exchanged.rightPart.sign = (-1 : ℝ) from rfl,
      show standard.leftPart.sign = (1 : ℝ) from rfl]
    ring
  · show D.map hc.1.standardEmb.exchanged (D.map padExchanged (κ.hom standard.exchanged
      (φ.left standard.exchanged (D.map standard.rightPartExchanged y)))) = _
    refine (congrArg (fun z => D.map hc.1.standardEmb.exchanged (D.map padExchanged z))
      (hκ₁ _ _)).trans ?_
    show D.map hc.1.standardEmb.exchanged (D.map padExchanged
      (D.map standard.exchanged.leftIncl (D.map standard.rightPartExchanged y))) =
        D.map (hc.1.standardEmb.comp standard.rightIncl).exchanged y
    refine (congrArg (fun z => D.map hc.1.standardEmb.exchanged (D.map padExchanged z))
      (D.map_comp standard.exchanged.leftIncl standard.rightPartExchanged y).symm).trans
      ((congrArg (D.map hc.1.standardEmb.exchanged) (D.map_comp padExchanged _ y).symm).trans
        ((D.map_comp hc.1.standardEmb.exchanged _ y).symm.trans ?_))
    exact congrArg (fun e => D.map e y) (Emb.ext (funext fun t => Subtype.ext rfl))

/-- Bimodules are equivalent when the mirrored sectors are. -/
theorem isUnitarilyEquivalent_of_mirrored {X Y : Sector D E} {i : X.space ≃ₗᵢ⋆[ℂ] X.space}
    (hi : ∀ v, i (i v) = v) {j : Y.space ≃ₗᵢ⋆[ℂ] Y.space} (hj : ∀ v, j (j v) = v)
    (h : (X.rotated.turned hi).toBimodule.IsUnitarilyEquivalent
      (Y.rotated.turned hj).toBimodule) :
    X.toBimodule.IsUnitarilyEquivalent Y.toBimodule := by
  have eX := Sector.turned_toBimodule X.rotated (j := i) hi
  have eY := Sector.turned_toBimodule Y.rotated (j := j) hj
  obtain ⟨U, hl, hr⟩ : (X.rotated.toBimodule.conjugate i hi).IsUnitarilyEquivalent
      (Y.rotated.toBimodule.conjugate j hj) := eY ▸ eX ▸ h
  let T : X.space ≃ₗᵢ[ℂ] Y.space := (i.trans U).trans j
  have hsD : ∀ z, D.map standardExchanged (star z) = star (D.map standardExchanged z) :=
    (D.map_oriented standardExchanged).map_star
  have hsE : ∀ z, E.map standardExchanged (star z) = star (E.map standardExchanged z) :=
    (E.map_oriented standardExchanged).map_star
  refine ⟨T, fun x v => ?_, fun y v => ?_⟩
  · obtain ⟨z, hz⟩ := D.bijective_map_standardExchanged.2 (star x)
    have key : ∀ (Z : Sector D E) {k : Z.space ≃ₗᵢ⋆[ℂ] Z.space} (hk : ∀ u, k (k u) = u) u,
        (Z.rotated.toBimodule.conjugate k hk).left z u = k (Z.toBimodule.left x (k u)) := by
      intro Z k hk u
      refine (Z.rotated.toBimodule.conjugate_left_apply k hk z u).trans (congrArg k ?_)
      refine (DFunLike.congr_fun (Z.rotated_toBimodule_right (star z)) (k u)).trans ?_
      exact congrArg (fun a => Z.toBimodule.left a (k u))
        ((hsD z).trans ((congrArg star hz).trans (star_star x)))
    have e := (congrArg U ((key X hi (i v)).trans (congrArg (fun w => i (X.toBimodule.left x w))
      (hi v)))).symm.trans ((hl z (i v)).trans (key Y hj (U (i v))))
    exact (congrArg j e).trans (hj _)
  · obtain ⟨z, hz⟩ := E.bijective_map_standardExchanged.2 (star y)
    have key : ∀ (Z : Sector D E) {k : Z.space ≃ₗᵢ⋆[ℂ] Z.space} (hk : ∀ u, k (k u) = u) u,
        ((Z.rotated.toBimodule.conjugate k hk).right z).unop u =
          k ((Z.toBimodule.right y).unop (k u)) := by
      intro Z k hk u
      refine (Z.rotated.toBimodule.conjugate_right_apply k hk z u).trans (congrArg k ?_)
      refine (DFunLike.congr_fun (Z.rotated_toBimodule_left (star z)) (k u)).trans ?_
      exact congrArg (fun a => (Z.toBimodule.right a).unop (k u))
        ((hsE z).trans ((congrArg star hz).trans (star_star y)))
    have e := (congrArg U ((key X hi (i v)).trans
      (congrArg (fun w => i ((X.toBimodule.right y).unop w)) (hi v)))).symm.trans
        ((hr z (i v)).trans (key Y hj (U (i v))))
    exact (congrArg j e).trans (hj _)

/-- **Right identity sectors are natural.** -/
theorem rightIdentity_natural (hB : B.IsConformal) (hD : D.IsDefect) (hE : E.IsDefect)
    (hD₀ : ∃ K : Sector D D, K.IsVacuum) (hE₀ : ∃ K : Sector E E, K.IsVacuum)
    {φ : BicolouredNet.Fusion D (BicolouredNet.identity B) F}
    {ψ : BicolouredNet.Fusion E (BicolouredNet.identity B) G}
    {V : Sector (BicolouredNet.identity B) (BicolouredNet.identity B)} (hV : V.IsVacuum)
    {H : Sector D E} {W : Sector F G} (hW : Sector.IsHorizontalFusion φ ψ H V W)
    {R : Sector F D} (hR : R.IsRightIdentity φ) {R' : Sector G E} (hR' : R'.IsRightIdentity ψ)
    {X Y : Sector F E} (hX : Sector.IsVerticalFusion R H X)
    (hY : Sector.IsVerticalFusion W R' Y) :
    X.toBimodule.IsUnitarilyEquivalent Y.toBimodule := by
  obtain ⟨iv, hiv⟩ := exists_conjugation V.space
  obtain ⟨ih, hih⟩ := exists_conjugation H.space
  obtain ⟨iw, hiw⟩ := exists_conjugation W.space
  obtain ⟨ir, hir⟩ := exists_conjugation R.space
  obtain ⟨ir', hir'⟩ := exists_conjugation R'.space
  obtain ⟨ix, hix⟩ := exists_conjugation X.space
  obtain ⟨iy, hiy⟩ := exists_conjugation Y.space
  obtain ⟨K, hK⟩ := id hE₀
  have hW' := (hW.rotated.turned hiv hih hiw).congr (BicolouredNet.identityExchanged B).symm
    (BicolouredNet.identityExchanged B).symm (DefectIso.refl _)
    (DefectIso.refl _) (κ₁ := DefectIso.refl _)
    (κ₁' := DefectIso.refl _) (κ₂ := DefectIso.refl _)
    (κ₂' := DefectIso.refl _) (fun _ _ => rfl) fun _ _ => rfl
  refine isUnitarilyEquivalent_of_mirrored hix hiy
    (leftIdentity_natural_of_collapses hB (hasInnerCollapses_exchanged hB hD)
      (hasInnerCollapses_exchanged hB hE)
      (fun hc => exists_isCollapseHom_exchanged hB hD hD₀ φ hc)
      (fun hc => exists_isCollapseHom_exchanged hB hE hE₀ ψ hc) (E.exchangedStandard hK.choose)
      ((hV.rotated.turned hiv).congr (BicolouredNet.identityExchanged B).symm) hW'
      (hR.mirrored hir) (hR'.mirrored hir') ?_ ?_)
  · exact Sector.IsVerticalFusion.turned (H := H.rotated) (j := ih) hih hX.rotated (k := ir) hir
      (l := ix) hix
  · exact Sector.IsVerticalFusion.turned (H := R'.rotated) (j := ir') hir' hY.rotated (k := iw) hiw
      (l := iy) hiy

/-- Right identity sectors are natural between finite nets. -/
theorem rightIdentity_natural_defectSector {A B : FiniteNet} {D E F G : Defect A B}
    {φ : BicolouredNet.Fusion D.net (BicolouredNet.identity B.net) F.net}
    {ψ : BicolouredNet.Fusion E.net (BicolouredNet.identity B.net) G.net}
    {V : Sector (BicolouredNet.identity B.net) (BicolouredNet.identity B.net)} (hV : V.IsVacuum)
    {H : DefectSector D E} {W : DefectSector F G}
    (hW : Sector.IsHorizontalFusion φ ψ H.sector V W.sector) {R : DefectSector F D}
    (hR : R.sector.IsRightIdentity φ) {R' : DefectSector G E} (hR' : R'.sector.IsRightIdentity ψ)
    {X Y : DefectSector F E} (hX : Sector.IsVerticalFusion R.sector H.sector X.sector)
    (hY : Sector.IsVerticalFusion W.sector R'.sector Y.sector) :
    X.sector.toBimodule.IsUnitarilyEquivalent Y.sector.toBimodule :=
  rightIdentity_natural B.isConformal D.isDefect E.isDefect (exists_isVacuum D) (exists_isVacuum E)
    hV hW hR hR' hX hY

end FieldTheoryResults.ConformalNets
