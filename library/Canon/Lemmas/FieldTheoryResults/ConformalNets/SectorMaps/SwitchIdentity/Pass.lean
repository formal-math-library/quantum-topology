/-
The right pass read by slices through a translation collapse.
-/
import Canon.Lemmas.ConformalNet.MuIndexFinite
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.RightPassIso
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.FusionTransfer
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.IdentityTwistRight
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.SwitchIdentity.Bands

/-!
# The slices of the right pass

The quasi-identity of a right gap unit reads both halves through a collapse that fixes the gluing
interval. Where elements of the two defects convert that collapse into one that translates the
identity segment, the quasi-identity moved by them reads both halves through the latter, and so
respects the black gluing interval. Through it the slices of a right pass are slices.

## Main definitions

* `FieldTheoryResults.ConformalNets.IsTranslatedQuasi`: the quasi-identity moved by the two elements.

## Main results

* `FieldTheoryResults.ConformalNets.conversion_of_twists`: the elements that compare two twists.
* `FieldTheoryResults.ConformalNets.exists_movedUnitary`, `FieldTheoryResults.ConformalNets.moved_intertwines`:
  unitaries moved by two elements.
* `FieldTheoryResults.ConformalNets.exists_translatedQuasi`,
  `FieldTheoryResults.ConformalNets.IsTranslatedQuasi.commutesFirst`: the moved quasi-identity.
* `FieldTheoryResults.ConformalNets.exists_passSlice`: the slices of the pass.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.StandardForm ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open BiInterval (standard isUpper_standard isLower_standard_reverse)

variable {O : Operations} {A B : FiniteNet} {D D' : Defect A B} {c d : ℝ → ℝ}
  {hc : IsGapCollapse c} {hd : IsGapCollapse d}
  {U₀ : (O.middle B).space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity B)).sector.space}
  {x : (D.net.alg standard).Elements} {x' : (D'.net.alg standard).Elements}
  {α γ : NormalStarAlgHom ((O.comp D (Defect.identity B)).net.alg standard).alg
    (D.net.alg standard).alg}
  {β δ : NormalStarAlgHom ((O.comp D' (Defect.identity B)).net.alg standard).alg
    (D'.net.alg standard).alg}

/-- The adjoint of a unitary element undoes it on the right. -/
theorem right_star_right {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} (X : Bimodule M N) {u : N.toStarSubalgebra}
    (hu : u ∈ unitary N.toStarSubalgebra) (w : X.space) :
    (X.right (star u)).unop ((X.right u).unop w) = w :=
  DFunLike.congr_fun (show (X.right (star u)).unop * (X.right u).unop = 1 by
    rw [← MulOpposite.unop_mul, ← map_mul, Unitary.mul_star_self_of_mem hu, map_one,
      MulOpposite.unop_one]) w

/-- **Two twists of one sector differ by a unitary element** that converts the homomorphism
through which the one reads the upper half into that of the other. -/
theorem conversion_of_twists {F G : Defect A B} {K : DefectSector F G}
    {α' γ' : NormalStarAlgHom (F.net.alg standard).alg (D.net.alg standard).alg}
    {u t : (O.standard D).space ≃ₗᵢ[ℂ] K.sector.space}
    (hu : ∀ z w, u ((O.standard D).rep (α' z) w) = K.sector.toBimodule.left z (u w))
    (ht : ∀ z w, t ((O.standard D).rep (γ' z) w) = K.sector.toBimodule.left z (t w))
    (hx : ∀ w, u w = t ((O.standard D).rep x w)) :
    x ∈ unitary (D.net.alg standard).Elements ∧ ∀ z, x * α' z = γ' z * x := by
  let S := O.standard D
  let W : S.space ≃ₗᵢ[ℂ] S.space := u.trans t.symm
  have hW : S.rep x = (W : S.space →L[ℂ] S.space) := ContinuousLinearMap.ext fun w =>
    ((congrArg t.symm (hx w)).trans (t.symm_apply_apply _)).symm
  have hW' : S.rep (star x) = (W.symm : S.space →L[ℂ] S.space) := by
    rw [map_star, hW, ContinuousLinearMap.star_eq_adjoint]
    exact W.adjoint_eq_symm
  refine ⟨Unitary.mem_iff.2 ⟨S.rep_injective ?_, S.rep_injective ?_⟩, fun z =>
    S.rep_injective (ContinuousLinearMap.ext fun w => t.injective ?_)⟩
  · rw [map_mul, map_one, hW, hW']
    exact ContinuousLinearMap.ext W.symm_apply_apply
  · rw [map_mul, map_one, hW, hW']
    exact ContinuousLinearMap.ext W.apply_symm_apply
  · rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, ← hx, hu, ht, ← hx]

/-- **A unitary onto another space, moved by two unitary elements.** -/
theorem exists_movedUnitary {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    (H : DefectSector D D') (Q : H.sector.space ≃ₗᵢ[ℂ] Y)
    (hx : x ∈ unitary (D.net.alg standard).Elements)
    (hx' : x' ∈ unitary (D'.net.alg standard).Elements) :
    ∃ Ψ : Y ≃ₗᵢ[ℂ] H.sector.space, ∀ η, Ψ (Q η) = H.sector.upper _ isUpper_standard x
      ((H.sector.toBimodule.right (star x')).unop η) := by
  let R : H.sector.space →L[ℂ] H.sector.space := (H.sector.toBimodule.right (star x')).unop
  have hR : R ∈ unitary (H.sector.space →L[ℂ] H.sector.space) :=
    apply_mem_unitary (H.sector.lower _ isLower_standard_reverse)
      (u := D'.net.map standard.flip (star x')) ?_
  · exact ⟨Q.symm.trans ((Unitary.linearIsometryEquiv ⟨R, hR⟩).trans
      (Unitary.linearIsometryEquiv
        ⟨_, apply_mem_unitary (H.sector.upper _ isUpper_standard) hx⟩)),
      fun η => congrArg (fun w => H.sector.upper _ isUpper_standard x (R w))
        (Q.symm_apply_apply η)⟩
  · obtain ⟨e₁, e₂⟩ := Unitary.mem_iff.1 hx'
    have hneg : ¬ standard.flip.IsPreserving := standard.not_isPreserving_flip
    have hstar : ∀ z, star (D'.net.map standard.flip z) = D'.net.map standard.flip (star z) :=
      fun z => ((D'.net.map_oriented standard.flip).map_star z).symm
    have hmul : ∀ z w, D'.net.map standard.flip (z * w) =
        D'.net.map standard.flip w * D'.net.map standard.flip z :=
      fun z w => (D'.net.map_oriented standard.flip).map_mul_rev hneg z w
    refine Unitary.mem_iff.2 ⟨?_, ?_⟩ <;>
      rw [hstar, ← hmul, star_star] <;>
      simp [e₁, e₂, (D'.net.map_oriented standard.flip).map_one]

/-- **A moved unitary reads both halves through the converted homomorphisms.** -/
theorem moved_intertwines {F G : Defect A B} {H : DefectSector D D'} {W : DefectSector F G}
    {α' γ' : NormalStarAlgHom (F.net.alg standard).alg (D.net.alg standard).alg}
    {β' δ' : NormalStarAlgHom (G.net.alg standard).alg (D'.net.alg standard).alg}
    {Q : H.sector.space ≃ₗᵢ[ℂ] W.sector.space} {Ψ : W.sector.space ≃ₗᵢ[ℂ] H.sector.space}
    (q₁ : ∀ z η, Q (H.sector.toBimodule.left (α' z) η) = W.sector.toBimodule.left z (Q η))
    (q₂ : ∀ y η, Q ((H.sector.toBimodule.right (β' y)).unop η) =
      (W.sector.toBimodule.right y).unop (Q η))
    (hΨ : ∀ η, Ψ (Q η) = H.sector.upper _ isUpper_standard x
      ((H.sector.toBimodule.right (star x')).unop η))
    (hxα : ∀ z, x * α' z = γ' z * x) (hx' : x' ∈ unitary (D'.net.alg standard).Elements)
    (hxβ : ∀ z, x' * β' z = δ' z * x') :
    (∀ z v, Ψ (W.sector.upper _ isUpper_standard z v) =
        H.sector.upper _ isUpper_standard (γ' z) (Ψ v)) ∧
      ∀ y v, Ψ ((W.sector.toBimodule.right y).unop v) =
        (H.sector.toBimodule.right (δ' y)).unop (Ψ v) := by
  let R : (D'.net.alg standard).Elements → H.sector.space →L[ℂ] H.sector.space := fun y =>
    (H.sector.toBimodule.right y).unop
  have hRR : ∀ y y' v, R y (R y' v) = R (y' * y) v := fun y y' v => by
    show _ = (H.sector.toBimodule.right (y' * y)).unop v
    rw [map_mul]
    rfl
  have hLR : ∀ z y v, R y (H.sector.upper _ isUpper_standard z v) =
      H.sector.upper _ isUpper_standard z (R y v) := fun z y v =>
    (DFunLike.congr_fun (H.sector.toBimodule.left_right_comm z y) v).symm
  have hU : ∀ z z' v, H.sector.upper _ isUpper_standard z (H.sector.upper _ isUpper_standard z' v) =
      H.sector.upper _ isUpper_standard (z * z') v := fun z z' v => by
    rw [map_mul]
    rfl
  refine ⟨fun z v => ?_, fun y v => ?_⟩ <;> obtain ⟨η, rfl⟩ := Q.surjective v
  · refine (congrArg Ψ (q₁ z η).symm).trans ((hΨ _).trans ?_)
    rw [hΨ]
    exact (congrArg _ (hLR (α' z) (star x') η)).trans ((hU x (α' z) _).trans
      ((congrArg (fun a => H.sector.upper _ isUpper_standard a (R (star x') η)) (hxα z)).trans
        (hU (γ' z) x _).symm))
  · refine (congrArg Ψ (q₂ y η).symm).trans ((hΨ _).trans ?_)
    rw [hΨ]
    refine Eq.trans ?_ (hLR x (δ' y) _).symm
    refine congrArg (H.sector.upper _ isUpper_standard x) ((hRR _ _ η).trans
      (Eq.trans (congrArg (fun a => R a η) ?_) (hRR _ _ η).symm))
    calc β' y * star x' = star x' * (x' * β' y) * star x' := by
          rw [← mul_assoc, Unitary.star_mul_self_of_mem hx', one_mul]
      _ = star x' * δ' y := by
          rw [hxβ, ← mul_assoc, mul_assoc _ x', Unitary.mul_star_self_of_mem hx', mul_one]

/-- `Ψ` is the quasi-identity of the gap unit at `H`, moved by `x` above and by `x'` below. -/
def IsTranslatedQuasi (U₀ : (O.middle B).space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity B)).sector.space)
    (x : (D.net.alg standard).Elements) (x' : (D'.net.alg standard).Elements)
    (H : DefectSector D D')
    (Ψ : (O.whiskerRight H (Defect.identity B)).sector.space ≃ₗᵢ[ℂ] H.sector.space) : Prop :=
  ∃ Q, IsSecondUnit (X := H.sector.firstBimodule)
      (Y := (O.vacuum (Defect.identity B)).sector.secondBimodule) U₀
      (O.rightFusion H (Defect.identity B)).product
      (O.rightFusion H (Defect.identity B)).iso Q ∧
    ∀ η, Ψ (Q η) = H.sector.upper _ isUpper_standard x
      ((H.sector.toBimodule.right (star x')).unop η)

/-- **The moved quasi-identity exists.** -/
theorem exists_translatedQuasi
    (hU₀ : ∀ n w, U₀ ((O.middle B).rep n w) =
      (O.vacuum (Defect.identity B)).sector.secondBimodule.left n (U₀ w))
    (hx : x ∈ unitary (D.net.alg standard).Elements)
    (hx' : x' ∈ unitary (D'.net.alg standard).Elements) (H : DefectSector D D') :
    ∃ Ψ, IsTranslatedQuasi U₀ x x' H Ψ := by
  obtain ⟨Q, hQ⟩ := exists_isSecondUnit (X := H.sector.firstBimodule) hU₀
    (O.rightFusion H (Defect.identity B)).product (O.rightFusion H (Defect.identity B)).iso
  obtain ⟨Ψ, hΨ⟩ := exists_movedUnitary H Q hx hx'
  exact ⟨Ψ, Q, hQ, hΨ⟩

/-- **The moved quasi-identity reads both halves through the translating collapse.** -/
theorem IsTranslatedQuasi.intertwines {H : DefectSector D D'}
    {Ψ : (O.whiskerRight H (Defect.identity B)).sector.space ≃ₗᵢ[ℂ] H.sector.space}
    (hid : ∀ y, -(2 / 3) ≤ y → c y = y) (hU₀ : IsGapUnitRight c c (O.middle B) U₀)
    (hα : IsMirroredCollapseHom (O.fusion D (Defect.identity B)) hc α)
    (hβ : IsMirroredCollapseHom (O.fusion D' (Defect.identity B)) hc β)
    (hxα : ∀ z, x * α z = γ z * x) (hx' : x' ∈ unitary (D'.net.alg standard).Elements)
    (hxβ : ∀ z, x' * β z = δ z * x') (h : IsTranslatedQuasi U₀ x x' H Ψ) :
    (∀ z v, Ψ ((O.whiskerRight H (Defect.identity B)).sector.upper _ isUpper_standard z v) =
        H.sector.upper _ isUpper_standard (γ z) (Ψ v)) ∧
      ∀ y v, Ψ (((O.whiskerRight H (Defect.identity B)).sector.toBimodule.right y).unop v) =
        (H.sector.toBimodule.right (δ y)).unop (Ψ v) := by
  obtain ⟨Q, hQ, hΨ⟩ := h
  obtain ⟨q₁, q₂⟩ := rightQuasiIdentity_intertwines hc hc hid hid hU₀
    (H := H.sector) (C := O.rightFusion H (Defect.identity B)) hQ hα hβ
  exact moved_intertwines q₁ q₂ hΨ hxα hx' hxβ

/-- **The moved quasi-identity respects the black gluing interval.** -/
theorem IsTranslatedQuasi.commutesFirst {H : DefectSector D D'}
    {Ψ : (O.whiskerRight H (Defect.identity B)).sector.space ≃ₗᵢ[ℂ] H.sector.space}
    (hid : ∀ y, -(2 / 3) ≤ y → c y = y) (hU₀ : IsGapUnitRight c c (O.middle B) U₀)
    (hα : IsMirroredCollapseHom (O.fusion D (Defect.identity B)) hc α)
    (hβ : IsMirroredCollapseHom (O.fusion D' (Defect.identity B)) hc β)
    (hγ : IsMirroredCollapseHom (O.fusion D (Defect.identity B)) hd γ)
    (hδ : IsMirroredCollapseHom (O.fusion D' (Defect.identity B)) hd δ)
    (hshift : ∀ y ≤ (-1 : ℝ), d y = y + 2 / 3)
    (hxα : ∀ z, x * α z = γ z * x) (hx' : x' ∈ unitary (D'.net.alg standard).Elements)
    (hxβ : ∀ z, x' * β z = δ z * x') (h : IsTranslatedQuasi U₀ x x' H Ψ) :
    CommutesFirst (O.whiskerRight H (Defect.identity B)).sector H.sector
      (Ψ : (O.whiskerRight H (Defect.identity B)).sector.space →L[ℂ] H.sector.space) := by
  obtain ⟨h₁, h₂⟩ := h.intertwines hid hU₀ hα hβ hxα hx' hxβ
  exact fun n => comp_black_of_mirroredCollapse B.isConformal hγ hshift hδ hshift
    (fun z => ContinuousLinearMap.ext (h₁ z)) (fun y => ContinuousLinearMap.ext (h₂ y))
    (B.net.map toGluingBlack n)

/-- **The slices of a right pass.** There is one map of the lower identity sector that commutes
with the continued upper half and whose slices are those of the pass, behind the moved
quasi-identity. -/
theorem exists_passSlice {H : DefectSector D D'}
    {p : O.VacuumPresentation D' (Defect.identity B)}
    {u t : (O.standard D).space ≃ₗᵢ[ℂ] (O.rightUnit D).sector.space}
    {u' t' : (O.standard D').space ≃ₗᵢ[ℂ] (O.rightUnit D').sector.space}
    (hid : ∀ y, -(2 / 3) ≤ y → c y = y) (hU₀ : IsGapUnitRight c c (O.middle B) U₀)
    (hu : ∀ y w, u (((O.standard D).right y).unop w) =
      ((O.rightUnit D).sector.toBimodule.right y).unop (u w))
    (hx : ∀ w, u w = t ((O.standard D).rep x w))
    (hx' : ∀ w, u' w = t' ((O.standard D').rep x' w))
    (hβ : IsMirroredCollapseHom (O.fusion D' (Defect.identity B)) hc β)
    (hu' : ∀ z w, u' ((O.standard D').rep (β z) w) =
      (O.rightUnit D').sector.toBimodule.left z (u' w))
    (hu'r : ∀ y w, u' (((O.standard D').right y).unop w) =
      ((O.rightUnit D').sector.toBimodule.right y).unop (u' w))
    (hδ : IsMirroredCollapseHom (O.fusion D' (Defect.identity B)) hd δ)
    (hshift : ∀ y ≤ (-1 : ℝ), d y = y + 2 / 3)
    (ht' : ∀ z w, t' ((O.standard D').rep (δ z) w) =
      (O.rightUnit D').sector.toBimodule.left z (t' w))
    (ht'r : IsRightTwist O hd ((O.vacuumIso D').symm.trans t'))
    {P} (hP : IsRightPassIso O H U₀ p u u' P)
    {Ψ : (O.whiskerRight H (Defect.identity B)).sector.space ≃ₗᵢ[ℂ] H.sector.space}
    (hΨ : IsTranslatedQuasi U₀ x x' H Ψ) :
    ∃ (Ψ₀ : (O.whiskerRight (O.vacuum D') (Defect.identity B)).sector.space ≃ₗᵢ[ℂ]
        (O.vacuum D').sector.space)
      (R₀ : (O.vacuum (O.comp D' (Defect.identity B))).sector.space ≃ₗᵢ[ℂ]
        (O.whiskerRight (O.vacuum D') (Defect.identity B)).sector.space)
      (b : (O.rightUnit D').sector.space →L[ℂ]
        (O.vacuum (O.comp D' (Defect.identity B))).sector.space),
      IsTranslatedQuasi U₀ x' x' (O.vacuum D') Ψ₀ ∧
      IsPairMap p (O.rightFusion (O.vacuum D') (Defect.identity B))
        (ContinuousLinearMap.id ℂ _) (ContinuousLinearMap.id ℂ _)
        (R₀ : _ →L[ℂ] (O.whiskerRight (O.vacuum D') (Defect.identity B)).sector.space) ∧
      IsBlackEndMap (O.rightUnit D').sector (O.vacuum (O.comp D' (Defect.identity B))).sector b ∧
      (∀ v, b (t' ((O.vacuumIso D').symm (Ψ₀ (R₀ v)))) = v) ∧
      ∀ {a : H.sector.space →L[ℂ] (O.vacuum D).sector.space},
        IsBlackEndMap H.sector (O.vacuum D).sector a →
        ∀ {Va : (O.vertical (O.rightUnit D) H).sector.space →L[ℂ] (O.rightUnit D).sector.space},
        IsSlice (O.verticalFusion (O.rightUnit D) H) (O.vacuumIso D) a Va →
        ∀ {W}, IsSlice (O.verticalFusion (O.whiskerRight H (Defect.identity B))
            (O.rightUnit D')) (O.vacuumIso (O.comp D' (Defect.identity B))) b W →
        ∀ v, Va (SectorHom.toCLM P.hom v) = t ((O.vacuumIso D).symm (a (Ψ (W v)))) := by
  obtain ⟨-, -, v, P', hv, ⟨Q, Υ₁, Υ₂, hQ, hΥ₁, hΥ₂, hPΥ⟩, hPv⟩ := hP
  obtain ⟨Qv, hQv, hvu⟩ := hv
  obtain ⟨v₁, hv₁, hv₁l, -⟩ := exists_isRightExpandedTwist hid hid hU₀ p hβ hβ hu'r hu'
  obtain rfl : v = v₁ := IsRightExpandedTwist.unique ⟨Qv, hQv, hvu⟩ hv₁
  obtain ⟨hx'u, hx'β⟩ := conversion_of_twists hu' ht' hx'
  obtain ⟨Ψ₀, hΨ₀⟩ := exists_translatedQuasi hU₀.1 hx'u hx'u (O.vacuum D')
  have hΨ₀f := hΨ₀.commutesFirst hid hU₀ hβ hβ hδ hδ hshift hx'β hx'u hx'β
  obtain ⟨R₀, hR₀⟩ := exists_fusionTransfer p (O.rightFusion (O.vacuum D') (Defect.identity B))
    (a := LinearIsometryEquiv.refl ℂ _) (b := LinearIsometryEquiv.refl ℂ _) (fun _ _ => rfl)
    fun _ _ => rfl
  let u₀ := O.vacuumIso (O.comp D' (Defect.identity B))
  let V := (O.vacuum D').sector
  -- the quasi-identity at the vacuum sector
  obtain ⟨Q₀, hQ₀, hΨQ₀⟩ := hΨ₀
  have hRQ : ∀ η, R₀ (Qv η) = Q₀ η := fun η => DFunLike.congr_fun
    (StandardForm.ext_boundedRange (T := O.middle B) (X := V.firstBimodule)
      (A := R₀.toLinearIsometry.toContinuousLinearMap ∘L Qv.toLinearIsometry.toContinuousLinearMap)
      (B := Q₀.toLinearIsometry.toContinuousLinearMap)
      fun ξ w => (congrArg R₀ (hQv ξ w)).trans ((hR₀ ξ ξ _ fun _ => rfl).trans (hQ₀ ξ w).symm)) η
  let b' : (O.rightUnit D').sector.space ≃ₗᵢ[ℂ]
      (O.vacuum (O.comp D' (Defect.identity B))).sector.space :=
    (t'.symm.trans (O.vacuumIso D')).trans (Ψ₀.symm.trans R₀.symm)
  have hb' : ∀ v, b' (t' ((O.vacuumIso D').symm (Ψ₀ (R₀ v)))) = v := fun v => by
    show R₀.symm (Ψ₀.symm (O.vacuumIso D' (t'.symm (t' ((O.vacuumIso D').symm (Ψ₀ (R₀ v))))))) = v
    rw [t'.symm_apply_apply, (O.vacuumIso D').apply_symm_apply, Ψ₀.symm_apply_apply,
      R₀.symm_apply_apply]
  -- its value on the expanded twist
  obtain ⟨hl', hr'⟩ := O.isBimoduleUnitary_vacuumIso D'
  obtain ⟨hl₀, hr₀⟩ := O.isBimoduleUnitary_vacuumIso (O.comp D' (Defect.identity B))
  obtain ⟨q₁, q₂⟩ := rightQuasiIdentity_intertwines hc hc hid hid hU₀
    (H := V) (C := p) hQv hβ hβ
  obtain ⟨n, hn⟩ := hβ.1.2 x'
  have hbv : ∀ z, b' (v z) =
      u₀ (((O.standard (O.comp D' (Defect.identity B))).right n).unop z) := fun z => by
    obtain ⟨η, hη⟩ : ∃ η, u₀ z = Qv (O.vacuumIso D' η) :=
      ⟨(O.vacuumIso D').symm (Qv.symm (u₀ z)), ((congrArg Qv
        ((O.vacuumIso D').apply_symm_apply (Qv.symm (u₀ z)))).trans (Qv.apply_symm_apply _)).symm⟩
    show R₀.symm (Ψ₀.symm (O.vacuumIso D' (t'.symm (v z)))) = _
    rw [hvu z η hη, hx', t'.symm_apply_apply]
    refine (congrArg (fun w => R₀.symm (Ψ₀.symm w)) (hl' x' η)).trans ?_
    refine Eq.trans ?_ ((hr₀ n z).trans (congrArg _ hη)).symm
    refine Eq.trans ?_ ((congrArg (fun a => Qv ((V.toBimodule.right a).unop (O.vacuumIso D' η)))
      hn.symm).trans (q₂ n _))
    refine R₀.symm_apply_eq.2 ((Ψ₀.symm_apply_eq.2 ?_).trans (hRQ _).symm)
    refine ((hΨQ₀ _).trans (congrArg (V.upper _ isUpper_standard x') ?_)).symm
    exact right_star_right V.toBimodule hx'u _
  have hb'u : ∀ z r, b' ((O.rightUnit D').sector.upper _ isUpper_standard z r) =
      (O.vacuum (O.comp D' (Defect.identity B))).sector.upper _ isUpper_standard z (b' r) := by
    intro z r
    obtain ⟨w, rfl⟩ := v.surjective r
    refine (congrArg b' (hv₁l z w).symm).trans ((hbv _).trans (Eq.trans ?_
      (congrArg _ (hbv w)).symm))
    refine (congrArg u₀ (DFunLike.congr_fun
      ((O.standard (O.comp D' (Defect.identity B))).toBimodule.left_right_comm z n) w).symm).trans
      ?_
    exact hl₀ z _
  refine ⟨Ψ₀, R₀, b', ⟨Q₀, hQ₀, hΨQ₀⟩, ?_, ?_, hb', fun {a} ha {Va} hVa {W} hW w => ?_⟩
  · intro ξ ξ' η e
    refine ((O.rightFusion (O.vacuum D') (Defect.identity B)).iso.symm_apply_eq).2 ?_
    exact hR₀ ξ' ξ η fun v => (DFunLike.congr_fun e v).symm
  · refine comp_toBlackEnd (O.comp D' (Defect.identity B)).isDefect
      (fun z => ContinuousLinearMap.ext (hb'u z)) fun z => ?_
    obtain ⟨k, rfl⟩ := B.net.map_surjective_of_inverse toGluingBlack
      (Interval.Emb.reflect 1 (by norm_num [gluingInterval, gluingBlack])
        (by norm_num [gluingInterval, gluingBlack]))
      (Interval.Emb.ext (funext fun t => Subtype.ext
        (show (1 : ℝ) - (1 - (t : ℝ)) = (t : ℝ) by ring))) z
    refine ContinuousLinearMap.ext fun r => ?_
    obtain ⟨s, rfl⟩ : ∃ s, t' ((O.vacuumIso D').symm (Ψ₀ (R₀ s))) = r :=
      ⟨b' r, b'.injective (hb' _)⟩
    show b' (((O.rightUnit D').sector.firstBimodule.right k).unop
        (t' ((O.vacuumIso D').symm (Ψ₀ (R₀ s))))) =
      ((O.vacuum (O.comp D' (Defect.identity B))).sector.firstBimodule.right k).unop
        (b' (t' ((O.vacuumIso D').symm (Ψ₀ (R₀ s)))))
    rw [hb']
    have e₁ := ht'r.comp_right hshift k (Ψ₀ (R₀ s))
    have e₂ : ((O.vacuum D').sector.firstBimodule.right k).unop (Ψ₀ (R₀ s)) =
        Ψ₀ (((O.whiskerRight (O.vacuum D') (Defect.identity B)).sector.firstBimodule.right
          k).unop (R₀ s)) := (DFunLike.congr_fun (hΨ₀f k) (R₀ s)).symm
    refine ((congrArg b' (e₁.symm.trans
      (congrArg (fun z => t' ((O.vacuumIso D').symm z)) e₂))).trans ?_)
    have e₃ :
        R₀ (((O.vacuum (O.comp D' (Defect.identity B))).sector.firstBimodule.right k).unop s) =
        ((O.whiskerRight (O.vacuum D') (Defect.identity B)).sector.firstBimodule.right k).unop
          (R₀ s) := by
      have hP₀ : IsPairMap p (O.rightFusion (O.vacuum D') (Defect.identity B))
          (ContinuousLinearMap.id ℂ _) (ContinuousLinearMap.id ℂ _)
          (R₀ : _ →L[ℂ] (O.whiskerRight (O.vacuum D') (Defect.identity B)).sector.space) :=
        fun ξ ξ' η e => ((O.rightFusion (O.vacuum D')
          (Defect.identity B)).iso.symm_apply_eq).2
            (hR₀ ξ' ξ η fun v => (DFunLike.congr_fun e v).symm)
      exact DFunLike.congr_fun (hP₀.commutesFirst B.isConformal
        (O.comp D' (Defect.identity B)).isDefect (commutesFirst_id _) (fun _ => rfl)
        (fun _ => rfl) (fun _ => rfl) k) s
    exact (congrArg (fun w => b' (t' ((O.vacuumIso D').symm (Ψ₀ w)))) e₃.symm).trans (hb' _)
  · obtain ⟨q, rfl⟩ := Υ₂.surjective w
    obtain ⟨η, rfl⟩ := Q.surjective q
    obtain ⟨Qh, hQh, hΨQ⟩ := hΨ
    obtain rfl := hQh.unique hQ
    rw [hPv, hPΥ]
    refine (congrArg Va (hΥ₁.apply hu η)).trans ((hVa _ η).trans ?_)
    show u ((O.vacuumIso D).symm (a η)) = _
    rw [hx]
    refine congrArg t ((O.vacuumIso D).injective ?_)
    refine ((O.isBimoduleUnitary_vacuumIso D).1 x _).trans ((congrArg
      ((O.vacuum D).sector.toBimodule.left x) ((O.vacuumIso D).apply_symm_apply (a η))).trans
      (Eq.trans ?_ ((O.vacuumIso D).apply_symm_apply _).symm))
    obtain ⟨qH₁, qH₂⟩ := rightQuasiIdentity_intertwines hc hc hid hid hU₀
      (H := H.sector) (C := O.rightFusion H (Defect.identity B)) hQh
      (exists_isMirroredCollapseHom B.isConformal D.isDefect (exists_isVacuum D)
        (O.fusion D (Defect.identity B)) hc).choose_spec hβ
    have hWq : W (Υ₂ (Qh η)) =
        ((O.whiskerRight H (Defect.identity B)).sector.toBimodule.right n).unop (Qh η) := by
      refine DFunLike.congr_fun (StandardForm.ext_boundedRange
        (T := O.standard (O.comp D' (Defect.identity B)))
        (X := (O.whiskerRight H (Defect.identity B)).sector.toBimodule)
        (A := W ∘L Υ₂.toLinearIsometry.toContinuousLinearMap)
        (B := ((O.whiskerRight H (Defect.identity B)).sector.toBimodule.right n).unop)
        fun ξ z => ?_) (Qh η)
      show W (Υ₂ (ξ.1 z)) = _
      rw [hΥ₂ ξ z, hW]
      show ξ.1 (u₀.symm (b' (v z))) = _
      rw [hbv, u₀.symm_apply_apply]
      exact DFunLike.congr_fun (mem_boundedVectors.1 ξ.2 n) z
    rw [hWq]
    refine Eq.trans ?_ (congrArg (fun w => a (Ψ w))
      ((congrArg (fun e => Qh ((H.sector.toBimodule.right e).unop η)) hn.symm).trans (qH₂ n η)))
    exact (DFunLike.congr_fun (IsBlackEndMap.comp_upper ha x) η).symm.trans (congrArg a
      ((hΨQ _).trans (congrArg (H.sector.upper _ isUpper_standard x)
        (right_star_right H.sector.toBimodule hx'u η))).symm)

end FieldTheoryResults.ConformalNets

end
