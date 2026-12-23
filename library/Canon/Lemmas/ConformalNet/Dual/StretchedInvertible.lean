/-
The stretched identity defect is equivalent to the identity defect.
-/
import Canon.ConformalNet.Dual
import Canon.Lemmas.ConformalNet.Dual.ReadSector
import Canon.Lemmas.ConformalNet.Dual.TwistedStandard

/-!
# An invertible sector to the identity defect

The vacuum representation, read along the coordinate of the circle whose upper half is longer by
the segment put in, is a sector from the stretched identity defect to the identity; read along the
mirror coordinate it is one in the other direction. Both are twisted standard bimodules with the
same pair of isomorphisms, so their two fusions are vacuum sectors.

## Main results

* `ConformalNet.Net.CircleRep.IsVacuum.isVacuum_identitySector`: the vacuum sector of the
  identity defect, every interval acting in its place.
* `ConformalNet.Net.IsConformal.exists_isInvertible_stretched`: the invertible sector.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

namespace Net

variable {A : Net}

/-- A sector read from a vacuum circle is a twisted standard bimodule when its halves end at the
cuts of the vacuum halves. -/
theorem CircleRep.isTwistedStandard_readSector {C : CircleRep A} {D E : BicolouredNet A A}
    {S : StandardForm (A.alg upperHalf).alg} {U : S.space ≃ₗᵢ[ℂ] C.space}
    (hU : ∀ x v, U (S.rep x v) = C.act upperHalf upperHalf_length x (U v))
    (hR : ∀ x v, U ((S.right x).unop v) =
      C.act lowerHalf lowerHalf_length (A.map toLowerHalf x) (U v))
    (φ : CircleCoordinate) (u : UpperReading D) (l : LowerReading E)
    (hp : φ.period = 4 + u.width + l.width)
    (g : Interval.Emb (BiInterval.standard.upperArc u.width_nonneg) upperHalf)
    (hg : ∀ t, (g t : ℝ) = φ.toFun t)
    (g' : Interval.Emb (BiInterval.standard.reverse.lowerArc l.width_nonneg) lowerHalf)
    (hg' : ∀ t, (g' t : ℝ) = φ.toFun (t + (2 + u.width)))
    (α : NormalStarAlgHom (D.alg BiInterval.standard).alg (A.alg upperHalf).alg)
    (hα : ∀ x, α x = A.map g (u.hom BiInterval.standard rfl x))
    (β : NormalStarAlgHom (E.alg BiInterval.standard).alg (A.alg upperHalf).alg)
    (hβ : ∀ y, A.map toLowerHalf (β y) =
      A.map g' (l.hom BiInterval.standard.reverse rfl (E.map BiInterval.standard.flip y))) :
    (C.readSector φ u l hp).toBimodule.IsTwistedStandard S α β := by
  refine ⟨U, fun x v => ?_, fun y v => ?_⟩
  · rw [C.readSector_upper_standard φ u l hp g hg, ← hα]
    exact hU _ v
  · rw [C.readSector_lower_standard φ u l hp g' hg', ← hβ]
    exact hR _ v

namespace CircleRep

/-- The sector of the identity defect on a circle representation: each interval acts in its
place. -/
def identitySector (C : CircleRep A) : Sector (BicolouredNet.identity A) (BicolouredNet.identity
    A) :=
  C.readSector CircleCoordinate.id (UpperReading.identity A) (LowerReading.identity A)
    (by norm_num [CircleCoordinate.id, UpperReading.identity, LowerReading.identity])

/-- An interval around the upper defect point acts in its place. -/
theorem identitySector_upper (C : CircleRep A) (I : BiInterval) (h : I.IsUpper)
    (hI : I.oriented.hi - I.oriented.lo < 4) (x : (A.alg I.oriented).Elements) :
    C.identitySector.upper I h x = C.act I.oriented hI x :=
  ((C.readAct_map_eq (φ := CircleCoordinate.id) (ψ := CircleCoordinate.id) hI
    (BiInterval.length_upperArc_lt h (UpperReading.identity A).width_nonneg
      (LowerReading.identity A).width_nonneg
      (by norm_num [CircleCoordinate.id, UpperReading.identity, LowerReading.identity]))
    _ (fun _ => rfl) x).trans
      (C.act_map_eq_readAct hI hI (Interval.Emb.id _) (fun _ => rfl) x).symm).trans
      (congrArg _ (A.map_id _ x))

/-- A white interval acts in its place. -/
theorem identitySector_white (C : CircleRep A) (J : Interval) (h : J.IsWhite)
    (hJ : J.hi - J.lo < 4) (x : (A.alg J).Elements) :
    C.identitySector.white J h x = C.act J hJ x :=
  ((C.act_map_eq_readAct (φ := CircleCoordinate.id) hJ hJ (Interval.Emb.id J) (fun _ => rfl)
    x).symm).trans (congrArg _ (A.map_id _ x))

/-- A black interval acts in its place. -/
theorem identitySector_black (C : CircleRep A) (J : Interval) (h : J.IsBlack)
    (hJ : J.hi - J.lo < 4) (x : (A.alg J).Elements) :
    C.identitySector.black J h x = C.act J hJ x :=
  (C.act_map_eq_readAct (φ := CircleCoordinate.id.translate (UpperReading.identity A).width)
    hJ hJ (Interval.Emb.id J) (fun t => (add_zero (t : ℝ)).symm) x).symm.trans
      (congrArg _ (A.map_id _ x))

/-- On a vacuum circle it is a vacuum sector. -/
theorem IsVacuum.isVacuum_identitySector {C : CircleRep A} (hC : C.IsVacuum)
    (hA : A.IsConformal) : C.identitySector.IsVacuum := by
  obtain ⟨S, U, hU, hR⟩ := hC
  let uI := UpperReading.identity A
  let lI := LowerReading.identity A
  let e : Interval.Emb BiInterval.standard.oriented upperHalf := CircleCoordinate.id.embTo
    (by norm_num [CircleCoordinate.id, BiInterval.oriented, BiInterval.standard, upperHalf])
    (by norm_num [CircleCoordinate.id, BiInterval.oriented, BiInterval.standard, upperHalf])
  let δ : NormalStarAlgHom ((BicolouredNet.identity A).alg BiInterval.standard).alg
      (A.alg upperHalf).alg := A.normalMapHom e (CircleCoordinate.id.isPreserving_embTo _ _)
  refine (?_ : C.identitySector.toBimodule.IsTwistedStandard S δ δ).exists_standard ⟨A.map_injective e,
    hA.map_surjective_of_range e (CircleCoordinate.id.isPreserving_embTo _ _)
      (CircleCoordinate.id.range_embTo _ _)⟩
  refine CircleRep.isTwistedStandard_readSector hU hR CircleCoordinate.id uI lI _
    (CircleCoordinate.id.embTo ?_ ?_) (fun _ => rfl)
    ((CircleCoordinate.id.translate (2 + uI.width)).embTo ?_ ?_) (fun _ => rfl)
    δ (fun x => ?_) δ fun y => ?_
  · norm_num [CircleCoordinate.id, BiInterval.upperArc, BiInterval.standard, upperHalf]
  · norm_num [CircleCoordinate.id, BiInterval.upperArc, BiInterval.standard, upperHalf, uI,
      UpperReading.identity]
  · norm_num [CircleCoordinate.id, CircleCoordinate.translate, BiInterval.lowerArc,
      BiInterval.standard, BiInterval.reverse, lowerHalf, uI, UpperReading.identity]
  · norm_num [CircleCoordinate.id, CircleCoordinate.translate, BiInterval.lowerArc,
      BiInterval.standard, BiInterval.reverse, lowerHalf, uI, lI, UpperReading.identity,
      LowerReading.identity]
  · exact (A.map_map_eq _ _ _ (fun _ => rfl) x).symm
  · refine (A.map_comp _ _ y).symm.trans (Eq.trans ?_ (congrArg (A.map _) (A.map_comp _ _ y)))
    refine Eq.trans ?_ (A.map_comp _ _ y)
    refine A.map_congr (fun t => ?_) y
    show 2 - (t : ℝ) =
      BiInterval.standard.reverse.sign * (BiInterval.standard.sign * (t : ℝ)) + (2 + 0)
    simp only [BiInterval.sign, BiInterval.standard, BiInterval.reverse]
    norm_num
    ring

end CircleRep

/-- **An invertible sector from the stretched identity defect to the identity defect.** -/
theorem IsConformal.exists_isInvertible_stretched (hA : A.IsConformal) :
    ∃ H : Sector (BicolouredNet.identity A).stretched (BicolouredNet.identity A), H.IsInvertible
        := by
  obtain ⟨S₀, -⟩ := hA.vacuumSectorLo upperHalf (m := 0) (by norm_num [upperHalf])
    (by norm_num [upperHalf])
  obtain ⟨C, hC⟩ := hA.exists_vacuum S₀
  obtain ⟨S, U, hU, hR⟩ := hC
  let φ := CircleCoordinate.stretchUpper
  let ψ := CircleCoordinate.stretchUpper.mirror
  let ω := CircleCoordinate.affineHalf
  have φa : φ.toFun (-1) = -1 := CircleCoordinate.stretchUpper_neg_one
  have φb : φ.toFun 3 = 1 := CircleCoordinate.stretchUpper_three
  have φc : φ.toFun 5 = 3 := by
    rw [show (5 : ℝ) = -1 + φ.period by norm_num [φ, CircleCoordinate.stretchUpper], φ.periodic,
      φa]
    norm_num
  have ψa : ψ.toFun (-1) = -1 := by
    show 2 - φ.toFun (4 - -1) = -1
    norm_num [φc]
  have ψb : ψ.toFun 1 = 1 := by
    show 2 - φ.toFun (4 - 1) = 1
    norm_num [φb]
  have ψc : ψ.toFun 5 = 3 := by
    show 2 - φ.toFun (4 - 5) = 3
    norm_num [φa]
  let F := (BicolouredNet.identity A).stretched
  let uF := UpperReading.stretchedIdentity A
  let uI := UpperReading.identity A
  let lF := LowerReading.stretchedIdentity A
  let lI := LowerReading.identity A
  -- the two isomorphisms of the halves with the upper half
  let a : Interval.Emb BiInterval.standard.stretch.oriented upperHalf := φ.embTo
    (by norm_num [BiInterval.oriented, BiInterval.stretch, BiInterval.standard, upperHalf, φa])
    (by norm_num [BiInterval.oriented, BiInterval.stretch, BiInterval.standard, upperHalf, φb])
  let b : Interval.Emb BiInterval.standard.oriented upperHalf := ψ.embTo
    (by norm_num [BiInterval.oriented, BiInterval.standard, upperHalf, ψa])
    (by norm_num [BiInterval.oriented, BiInterval.standard, upperHalf, ψb])
  let α : NormalStarAlgHom (F.alg BiInterval.standard).alg (A.alg upperHalf).alg :=
    A.normalMapHom a (φ.isPreserving_embTo _ _)
  let β : NormalStarAlgHom ((BicolouredNet.identity A).alg BiInterval.standard).alg
      (A.alg upperHalf).alg := A.normalMapHom b (ψ.isPreserving_embTo _ _)
  have hα : Function.Bijective α.toStarAlgHom := ⟨A.map_injective a,
    hA.map_surjective_of_range a (φ.isPreserving_embTo _ _) (φ.range_embTo _ _)⟩
  have hβ : Function.Bijective β.toStarAlgHom := ⟨A.map_injective b,
    hA.map_surjective_of_range b (ψ.isPreserving_embTo _ _) (ψ.range_embTo _ _)⟩
  -- the sector, its inverse and the two vacuum sectors
  let H := C.readSector φ uF lI (by norm_num [φ, uF, lI, CircleCoordinate.stretchUpper,
    UpperReading.stretchedIdentity, LowerReading.identity])
  let K := C.readSector ψ uI lF (by norm_num [ψ, uI, lF, CircleCoordinate.stretchUpper,
    CircleCoordinate.mirror, UpperReading.identity, LowerReading.stretchedIdentity])
  let V := C.readSector ω uF lF (by norm_num [ω, uF, lF, CircleCoordinate.affineHalf,
    UpperReading.stretchedIdentity, LowerReading.stretchedIdentity])
  let W := C.identitySector
  have hH : H.toBimodule.IsTwistedStandard S α β := by
    refine CircleRep.isTwistedStandard_readSector hU hR φ uF lI _
      (φ.embTo ?_ ?_) (fun _ => rfl) ((φ.translate (2 + uF.width)).embTo ?_ ?_) (fun _ => rfl)
      α (fun x => ?_) β fun y => ?_
    · norm_num [BiInterval.upperArc, BiInterval.standard, upperHalf, φa]
    · norm_num [BiInterval.upperArc, BiInterval.standard, upperHalf, uF,
        UpperReading.stretchedIdentity, φb]
    · norm_num [CircleCoordinate.translate, BiInterval.lowerArc, BiInterval.standard,
        BiInterval.reverse, lowerHalf, uF, UpperReading.stretchedIdentity, φb]
    · norm_num [CircleCoordinate.translate, BiInterval.lowerArc, BiInterval.standard,
        BiInterval.reverse, lowerHalf, uF, lI, UpperReading.stretchedIdentity,
        LowerReading.identity, φc]
    · exact (A.map_map_eq _ _ _ (fun _ => rfl) x).symm
    · refine (A.map_comp _ _ y).symm.trans (Eq.trans ?_ (congrArg (A.map _) (A.map_comp _ _ y)))
      refine Eq.trans ?_ (A.map_comp _ _ y)
      refine A.map_congr (fun t => ?_) y
      show 2 - (2 - φ.toFun (4 - (t : ℝ))) =
        φ.toFun (BiInterval.standard.reverse.sign * (BiInterval.standard.sign * (t : ℝ)) + (2 + 2))
      simp only [BiInterval.sign, BiInterval.standard, BiInterval.reverse]
      norm_num
      ring_nf
  have hK : K.toBimodule.IsTwistedStandard S β α := by
    refine CircleRep.isTwistedStandard_readSector hU hR ψ uI lF _
      (ψ.embTo ?_ ?_) (fun _ => rfl) ((ψ.translate (2 + uI.width)).embTo ?_ ?_) (fun _ => rfl)
      β (fun x => ?_) α fun y => ?_
    · norm_num [BiInterval.upperArc, BiInterval.standard, upperHalf, ψa]
    · norm_num [BiInterval.upperArc, BiInterval.standard, upperHalf, uI,
        UpperReading.identity, ψb]
    · norm_num [CircleCoordinate.translate, BiInterval.lowerArc, BiInterval.standard,
        BiInterval.reverse, lowerHalf, uI, UpperReading.identity, ψb]
    · norm_num [CircleCoordinate.translate, BiInterval.lowerArc, BiInterval.standard,
        BiInterval.reverse, lowerHalf, uI, lF, UpperReading.identity,
        LowerReading.stretchedIdentity, ψc]
    · exact (A.map_map_eq _ _ _ (fun _ => rfl) x).symm
    · refine (A.map_comp _ _ y).symm.trans (Eq.trans ?_ (congrArg (A.map _) (A.map_comp _ _ y)))
      refine Eq.trans ?_ (A.map_comp _ _ y)
      refine A.map_congr (fun t => ?_) y
      show 2 - φ.toFun (t : ℝ) = 2 - φ.toFun (4 - (BiInterval.standard.reverse.stretch.sign *
        (BiInterval.standard.flip.stretch.toFun (BiInterval.standard.stretch.ofOriented t) : ℝ) +
          2 + (2 + 0)))
      rw [BiInterval.Emb.stretch_toFun_of_forall_eq (f := BiInterval.standard.flip) fun _ => rfl]
      show _ = 2 - φ.toFun (4 - (BiInterval.standard.reverse.stretch.sign *
        (BiInterval.standard.stretch.sign * (t : ℝ)) + 2 + (2 + 0)))
      simp only [BiInterval.sign, BiInterval.stretch, BiInterval.standard, BiInterval.reverse]
      norm_num
      ring_nf
  let ωa : Interval.Emb BiInterval.standard.stretch.oriented upperHalf := ω.embTo
    (by norm_num [ω, CircleCoordinate.affineHalf, BiInterval.oriented, BiInterval.stretch,
      BiInterval.standard, upperHalf])
    (by norm_num [ω, CircleCoordinate.affineHalf, BiInterval.oriented, BiInterval.stretch,
      BiInterval.standard, upperHalf])
  let γ : NormalStarAlgHom (F.alg BiInterval.standard).alg (A.alg upperHalf).alg :=
    A.normalMapHom ωa (ω.isPreserving_embTo _ _)
  have hV : V.IsVacuum := by
    refine (?_ : V.toBimodule.IsTwistedStandard S γ γ).exists_standard ⟨A.map_injective ωa,
      hA.map_surjective_of_range ωa (ω.isPreserving_embTo _ _) (ω.range_embTo _ _)⟩
    refine CircleRep.isTwistedStandard_readSector hU hR ω uF lF _
      (ω.embTo ?_ ?_) (fun _ => rfl) ((ω.translate (2 + uF.width)).embTo ?_ ?_) (fun _ => rfl)
      γ (fun x => ?_) γ fun y => ?_
    · norm_num [ω, CircleCoordinate.affineHalf, BiInterval.upperArc, BiInterval.standard,
        upperHalf]
    · norm_num [ω, CircleCoordinate.affineHalf, BiInterval.upperArc, BiInterval.standard,
        upperHalf, uF, UpperReading.stretchedIdentity]
    · norm_num [ω, CircleCoordinate.affineHalf, CircleCoordinate.translate, BiInterval.lowerArc,
        BiInterval.standard, BiInterval.reverse, lowerHalf, uF, UpperReading.stretchedIdentity]
    · norm_num [ω, CircleCoordinate.affineHalf, CircleCoordinate.translate, BiInterval.lowerArc,
        BiInterval.standard, BiInterval.reverse, lowerHalf, uF, lF,
        UpperReading.stretchedIdentity, LowerReading.stretchedIdentity]
    · exact (A.map_map_eq _ _ _ (fun _ => rfl) x).symm
    · refine (A.map_comp _ _ y).symm.trans (Eq.trans ?_ (congrArg (A.map _) (A.map_comp _ _ y)))
      refine Eq.trans ?_ (A.map_comp _ _ y)
      refine A.map_congr (fun t => ?_) y
      show 2 - ((t : ℝ) - 1) / 2 = (BiInterval.standard.reverse.stretch.sign *
        (BiInterval.standard.flip.stretch.toFun (BiInterval.standard.stretch.ofOriented t) : ℝ) +
          2 + (2 + 2) - 1) / 2
      rw [BiInterval.Emb.stretch_toFun_of_forall_eq (f := BiInterval.standard.flip) fun _ => rfl]
      show _ = (BiInterval.standard.reverse.stretch.sign *
        (BiInterval.standard.stretch.sign * (t : ℝ)) + 2 + (2 + 2) - 1) / 2
      simp only [BiInterval.sign, BiInterval.stretch, BiInterval.standard, BiInterval.reverse]
      norm_num
      ring
  have hW : W.IsVacuum := CircleRep.IsVacuum.isVacuum_identitySector ⟨S, U, hU, hR⟩ hA
  obtain ⟨S₁, R₁, h₁⟩ := hH.exists_fusion hβ hK
  obtain ⟨S₂, R₂, h₂⟩ := hK.exists_fusion hα hH
  obtain ⟨T₁, hT₁⟩ := hV
  obtain ⟨T₂, hT₂⟩ := hW
  exact ⟨H, K, V, W,
    ⟨⟨S₁, R₁, h₁.isUnitarilyEquivalent_standard hα T₁ hT₁⟩, T₁, hT₁⟩,
    ⟨S₂, R₂, h₂.isUnitarilyEquivalent_standard hβ T₂ hT₂⟩, T₂, hT₂⟩

end Net

end ConformalNet
