/-
Unit laws of the fusion of defects between finite nets.
-/
import Canon.Lemmas.ConformalNet.Dual.IdentitySectorInvertible
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SeparableTriangle
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VerticalExistence

/-!
# Unit laws of the fusion of defects between finite nets

A defect on separable spaces padded on the white side is a fusion with the identity defect of the
white net, and a separable vacuum sector read through a left collapse is an identity sector over
it. An identity sector is a twisted standard space, so its conjugate is an inverse on the same
space, with separable vacuum sectors as the two composites. The black side is the mirror.

## Main results

* `FieldTheoryResults.ConformalNets.exists_leftUnit`, `FieldTheoryResults.ConformalNets.exists_rightUnit`: fusions
  with identity defects among separable defects, with invertible identity sectors.
* `FieldTheoryResults.ConformalNets.exists_leftIdentity`, `FieldTheoryResults.ConformalNets.exists_rightIdentity`:
  separable identity sectors over any such fusion.
* `FieldTheoryResults.ConformalNets.exists_inverse_leftIdentity`,
  `FieldTheoryResults.ConformalNets.exists_inverse_rightIdentity`: their separable inverses.
-/

open TopologicalSpace VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open BiInterval (standard)

variable {A B : FiniteNet} {D E F : Defect A B}

/-- A separable sector that is a standard space twisted by isomorphisms above and below has a
separable inverse, both composites being separable vacuum sectors. -/
theorem exists_inverse_of_isTwistedStandard {K : Type} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {N : VonNeumannAlgebra K} {L : DefectSector D E}
    {S : StandardForm N} {α : NormalStarAlgHom (D.net.alg standard).alg N}
    {β : NormalStarAlgHom (E.net.alg standard).alg N} (hα : Function.Bijective α.toStarAlgHom)
    (hβ : Function.Bijective β.toStarAlgHom) (hL : L.sector.toBimodule.IsTwistedStandard S α β)
    {V : Sector D.net D.net} (hV : V.IsVacuum) {W : Sector E.net E.net} (hW : W.IsVacuum) :
    ∃ (M : DefectSector E D) (V' : DefectSector D D) (W' : DefectSector E E),
      (Sector.IsVerticalFusion L.sector M.sector V'.sector ∧ V'.sector.IsVacuum) ∧
        Sector.IsVerticalFusion M.sector L.sector W'.sector ∧ W'.sector.IsVacuum := by
  have := D.separable standard
  have := E.separable standard
  obtain ⟨j, hj⟩ := exists_conjugation (H := L.sector.space)
  have hM : (L.sector.turned hj).toBimodule.IsTwistedStandard S β α := by
    rw [Sector.turned_toBimodule]
    have key : ∀ (T : L.sector.space →L[ℂ] L.sector.space) (v : L.sector.space),
        j (T (j (j v))) = j (T v) := fun T v => congrArg (fun w => j (T w)) (hj v)
    refine hL.conjugate (X' := L.sector.toBimodule.conjugate j hj) j (fun y v => ?_)
      fun x v => ?_
    · exact (L.sector.toBimodule.conjugate_left_apply ..).trans (key _ v)
    · exact (L.sector.toBimodule.conjugate_right_apply ..).trans (key _ v)
  obtain ⟨S₁, R₁, h₁⟩ := hL.exists_fusion hβ hM
  obtain ⟨S₂, R₂, h₂⟩ := hM.exists_fusion hα hL
  have sV := separableSpace_of_isVacuum hV
  have sW := separableSpace_of_isVacuum hW
  obtain ⟨T₁, hT₁⟩ := hV
  obtain ⟨T₂, hT₂⟩ := hW
  exact ⟨⟨L.sector.turned hj, L.separable⟩, ⟨V, sV⟩, ⟨W, sW⟩,
    ⟨⟨S₁, R₁, h₁.isUnitarilyEquivalent_standard hα T₁ hT₁⟩, T₁, hT₁⟩,
    ⟨S₂, R₂, h₂.isUnitarilyEquivalent_standard hβ T₂ hT₂⟩, T₂, hT₂⟩

/-- **A left identity sector has a separable inverse.** -/
theorem exists_inverse_leftIdentity
    {φ : BicolouredNet.Fusion (BicolouredNet.identity A.net) D.net F.net} {L : DefectSector F D}
    (h : L.sector.IsLeftIdentity φ) :
    ∃ (M : DefectSector D F) (V : DefectSector F F) (W : DefectSector D D),
      (Sector.IsVerticalFusion L.sector M.sector V.sector ∧ V.sector.IsVacuum) ∧
        Sector.IsVerticalFusion M.sector L.sector W.sector ∧ W.sector.IsVacuum := by
  obtain ⟨W, hW⟩ : ∃ W : Sector D.net D.net, W.IsVacuum := by
    obtain ⟨-, -, H, -, -, -, hH, -⟩ := h
    exact ⟨H, hH⟩
  obtain ⟨⟨ρ, hρ, hL⟩, V, hV⟩ := h.exists_twisted A.isConformal D.isDefect hW.choose
  exact exists_inverse_of_isTwistedStandard hρ Function.bijective_id hL hV hW

/-- **A right identity sector has a separable inverse.** -/
theorem exists_inverse_rightIdentity
    {φ : BicolouredNet.Fusion D.net (BicolouredNet.identity B.net) F.net} {L : DefectSector F D}
    (h : L.sector.IsRightIdentity φ) :
    ∃ (M : DefectSector D F) (V : DefectSector F F) (W : DefectSector D D),
      (Sector.IsVerticalFusion L.sector M.sector V.sector ∧ V.sector.IsVacuum) ∧
        Sector.IsVerticalFusion M.sector L.sector W.sector ∧ W.sector.IsVacuum := by
  obtain ⟨W, hW⟩ : ∃ W : Sector D.net D.net, W.IsVacuum := by
    obtain ⟨-, -, H, -, -, -, hH, -⟩ := h
    exact ⟨H, hH⟩
  obtain ⟨⟨ρ, hρ, hL⟩, V, hV⟩ := h.exists_twisted B.isConformal D.isDefect hW.choose
  exact exists_inverse_of_isTwistedStandard hρ Function.bijective_id hL hV hW

/-- Every defect between finite nets has a vacuum sector. -/
theorem exists_isVacuum (D : Defect A B) : ∃ H : Sector D.net D.net, H.IsVacuum := by
  have := D.separable standard
  obtain ⟨S⟩ := nonempty_standardForm (D.net.alg standard).alg
  obtain ⟨V, u, hu⟩ := exists_defectSector_vacuum S
  obtain ⟨U, hU⟩ := exists_unitary_of_iso u hu
  exact ⟨V.sector, S, U,
    fun x v => by rw [hU, hU]; exact DFunLike.congr_fun (u.hom.comp_left x) v,
    fun y v => by rw [hU, hU]; exact DFunLike.congr_fun (u.hom.comp_right y) v⟩

/-- **A separable left identity sector over any fusion with the identity defect.** -/
theorem exists_leftIdentity
    (φ : BicolouredNet.Fusion (BicolouredNet.identity A.net) D.net F.net) :
    ∃ L : DefectSector F D, L.sector.IsLeftIdentity φ := by
  obtain ⟨H, hH⟩ := exists_isVacuum D
  obtain ⟨c, hc⟩ := Sector.exists_isLeftCollapse
  have h₀ := BicolouredNet.isLeftIdentity_collapsed A.isConformal D.isDefect ⟨H, hH⟩ hH hc
  obtain ⟨κ, hκ₁, hκ₂⟩ := (BicolouredNet.leftUnitFusion A.isConformal D.isDefect
    ⟨H, hH⟩).exists_iso A.isConformal φ
  obtain ⟨Φ, hΦ, H', U, l, r, hH', hl, hr, h₁, h₂, h₃⟩ := isLeftIdentity_congr_fusion h₀ κ
  let L := (H.collapsed (isPadCollapse_of_isLeftCollapse hc)).congrUpper κ.symm
  have hL : L.IsLeftIdentity φ := ⟨Φ, hΦ, H', U, l, r, hH', hl, hr,
    fun x v => (h₁ x v).trans (congrArg (fun z => L.upper _ BiInterval.isUpper_standard z (U v))
      (hκ₁ standard x)),
    fun y v => (h₂ y v).trans (congrArg (fun z => L.upper _ BiInterval.isUpper_standard z (U v))
      (hκ₂ standard y)), h₃⟩
  have := D.separable standard
  exact ⟨⟨L, separableSpace_of_isLeftIdentity hL⟩, hL⟩

/-- **A separable right identity sector over any fusion with the identity defect.** -/
theorem exists_rightIdentity
    (φ : BicolouredNet.Fusion D.net (BicolouredNet.identity B.net) F.net) :
    ∃ L : DefectSector F D, L.sector.IsRightIdentity φ := by
  obtain ⟨H, hH⟩ := exists_isVacuum D
  obtain ⟨c, hc⟩ := Sector.exists_isRightCollapse
  have h₀ := BicolouredNet.isRightIdentity_collapsed B.isConformal D.isDefect ⟨H, hH⟩ hH hc
  obtain ⟨κ, hκ₁, hκ₂⟩ := (BicolouredNet.rightUnitFusion B.isConformal D.isDefect
    ⟨H, hH⟩).exists_iso B.isConformal φ
  obtain ⟨Φ, hΦ, H', U, l, r, hH', hl, hr, h₁, h₂, h₃⟩ := isRightIdentity_congr_fusion h₀ κ
  let L := (H.collapsed (isPadCollapse_of_isRightCollapse hc)).congrUpper κ.symm
  have hL : L.IsRightIdentity φ := ⟨Φ, hΦ, H', U, l, r, hH', hl, hr,
    fun x v => (h₁ x v).trans (congrArg (fun z => L.upper _ BiInterval.isUpper_standard z (U v))
      (hκ₁ standard x)),
    fun y v => (h₂ y v).trans (congrArg (fun z => L.upper _ BiInterval.isUpper_standard z (U v))
      (hκ₂ standard y)), h₃⟩
  have := D.separable standard
  exact ⟨⟨L, separableSpace_of_isRightIdentity hL⟩, hL⟩

/-- **The left unit law.** A defect between finite nets has a fusion with the identity defect of
its white net that is such a defect, with an identity sector and a separable inverse of it. -/
theorem exists_leftUnit (D : Defect A B) :
    ∃ (F : Defect A B) (φ : BicolouredNet.Fusion (BicolouredNet.identity A.net) D.net F.net)
      (L : DefectSector F D) (M : DefectSector D F) (V : DefectSector F F)
      (W : DefectSector D D), L.sector.IsLeftIdentity φ ∧
        (Sector.IsVerticalFusion L.sector M.sector V.sector ∧ V.sector.IsVacuum) ∧
          Sector.IsVerticalFusion M.sector L.sector W.sector ∧ W.sector.IsVacuum := by
  let F : Defect A B := ⟨D.net.padded unitGap 0, isDefect_padded D.isDefect _ _,
    fun I => D.separable (I.pad unitGap 0)⟩
  let φ : BicolouredNet.Fusion (BicolouredNet.identity A.net) D.net F.net :=
    BicolouredNet.leftUnitFusion A.isConformal D.isDefect (exists_isVacuum D)
  obtain ⟨L, hL⟩ := exists_leftIdentity φ
  obtain ⟨M, V, W, h⟩ := exists_inverse_leftIdentity hL
  exact ⟨F, φ, L, M, V, W, hL, h⟩

/-- **The right unit law.** A defect between finite nets has a fusion with the identity defect of
its black net that is such a defect, with an identity sector and a separable inverse of it. -/
theorem exists_rightUnit (D : Defect A B) :
    ∃ (F : Defect A B) (φ : BicolouredNet.Fusion D.net (BicolouredNet.identity B.net) F.net)
      (L : DefectSector F D) (M : DefectSector D F) (V : DefectSector F F)
      (W : DefectSector D D), L.sector.IsRightIdentity φ ∧
        (Sector.IsVerticalFusion L.sector M.sector V.sector ∧ V.sector.IsVacuum) ∧
          Sector.IsVerticalFusion M.sector L.sector W.sector ∧ W.sector.IsVacuum := by
  let F : Defect A B := ⟨D.net.padded 0 unitGap, isDefect_padded D.isDefect _ _,
    fun I => D.separable (I.pad 0 unitGap)⟩
  let φ : BicolouredNet.Fusion D.net (BicolouredNet.identity B.net) F.net :=
    BicolouredNet.rightUnitFusion B.isConformal D.isDefect (exists_isVacuum D)
  obtain ⟨L, hL⟩ := exists_rightIdentity φ
  obtain ⟨M, V, W, h⟩ := exists_inverse_rightIdentity hL
  exact ⟨F, φ, L, M, V, W, hL, h⟩

end FieldTheoryResults.ConformalNets
