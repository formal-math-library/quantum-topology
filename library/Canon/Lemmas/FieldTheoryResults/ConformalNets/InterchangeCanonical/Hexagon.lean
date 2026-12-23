/-
The canonical interchange and the associators of vertical fusion.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.InterchangeCanonical.Natural
import Canon.Lemmas.FieldTheoryResults.ConformalNets.InterchangeCanonical.Relaxed

/-!
# The hexagon of the canonical interchange

For two columns of three vertically composable sectors the two ways of interchanging step by step,
first the upper pair or first the lower pair, agree up to the associators of vertical fusion. Both
are read through the slices of the composite by maps of the lowest sectors into vacuum sectors:
the slices pass the associators, and on the first two rows the interchange is natural in the
slices of the last two.

## Main results

* `FieldTheoryResults.ConformalNets.IsInterchange.hexagon`: the hexagon.
-/

open VonNeumannAlgebra VonNeumannAlgebra.StandardForm ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

open BiInterval

section

variable {A B C : Net} {P Q R R' : BicolouredNet A B} {P' Q' O O' : BicolouredNet B C}
  {S : StandardForm (B.alg gluingInterval).alg} {X : Sector P Q} {X' : Sector P' Q'}
  {Y : Sector R R'} {Y' : Sector O O'}
  {c : RelativeTensorProduct S X.firstBimodule X'.secondBimodule}
  {d : RelativeTensorProduct S Y.firstBimodule Y'.secondBimodule}

/-- A fused map is fused over the identity of the standard space. -/
theorem IsFusedPair.isFusedOperator {f : X.space →L[ℂ] Y.space} {g : X'.space →L[ℂ] Y'.space}
    {m : c.toBimodule.space →L[ℂ] d.toBimodule.space} (hf : CommutesFirst X Y f)
    (hg : CommutesSecond X' Y' g) (h : IsFusedPair c d f g m) :
    IsFusedOperator (NormalStarAlgHom.id _) c d (LinearIsometryEquiv.refl ℂ S.space) f g m :=
  isFusedOperator_of_linear hf hg fun ξ ξ' η e => h ξ ξ' η (ContinuousLinearMap.ext e)

end

variable {A B C : Net} {D₁ E₁ G₁ N₁ : BicolouredNet A B} {D₂ E₂ G₂ N₂ : BicolouredNet B C}
  {FD FE FG FN : BicolouredNet A C} {φD : BicolouredNet.Fusion D₁ D₂ FD}
  {φE : BicolouredNet.Fusion E₁ E₂ FE} {φG : BicolouredNet.Fusion G₁ G₂ FG}
  {φN : BicolouredNet.Fusion N₁ N₂ FN}
  {S : StandardForm (B.alg gluingInterval).alg}
  {S₁ : StandardForm (E₁.alg standard).alg} {S₂ : StandardForm (E₂.alg standard).alg}
  {S₀ : StandardForm (FE.alg standard).alg}
  {T₁ : StandardForm (G₁.alg standard).alg} {T₂ : StandardForm (G₂.alg standard).alg}
  {T₀ : StandardForm (FG.alg standard).alg}
  {H : Sector D₁ E₁} {H' : Sector E₁ G₁} {H'' : Sector G₁ N₁}
  {K : Sector D₂ E₂} {K' : Sector E₂ G₂} {K'' : Sector G₂ N₂}
  {L : Sector FD FE} {L' : Sector FE FG} {L'' : Sector FG FN}
  {V₁₂ : Sector D₁ G₁} {V₂₃ : Sector E₁ N₁} {V V' : Sector D₁ N₁}
  {W₁₂ : Sector D₂ G₂} {W₂₃ : Sector E₂ N₂} {W W' : Sector D₂ N₂}
  {X₁₂ Y₁₂ : Sector FD FG} {X₂₃ Y₂₃ : Sector FE FN} {X X' Y Y' Z Z' : Sector FD FN}
  {H₀ : Sector E₁ E₁} {K₀ : Sector E₂ E₂} {L₀ : Sector FE FE}
  {G₀ : Sector G₁ G₁} {J₀ : Sector G₂ G₂} {M₀ : Sector FG FG}
  {cV₁₂ : VerticalFusion S₁ H H' V₁₂} {cV₂₃ : VerticalFusion T₁ H' H'' V₂₃}
  {cV : VerticalFusion T₁ V₁₂ H'' V} {cV' : VerticalFusion S₁ H V₂₃ V'}
  {cW₁₂ : VerticalFusion S₂ K K' W₁₂} {cW₂₃ : VerticalFusion T₂ K' K'' W₂₃}
  {cW : VerticalFusion T₂ W₁₂ K'' W} {cW' : VerticalFusion S₂ K W₂₃ W'}
  {cL : HorizontalFusion S φD φE H K L} {cL' : HorizontalFusion S φE φG H' K' L'}
  {cL'' : HorizontalFusion S φG φN H'' K'' L''}
  {cX₁₂ : VerticalFusion S₀ L L' X₁₂} {cX₂₃ : VerticalFusion T₀ L' L'' X₂₃}
  {cX : VerticalFusion T₀ X₁₂ L'' X} {cX' : VerticalFusion S₀ L X₂₃ X'}
  {cY₁₂ : HorizontalFusion S φD φG V₁₂ W₁₂ Y₁₂} {cY₂₃ : HorizontalFusion S φE φN V₂₃ W₂₃ Y₂₃}
  {cY : HorizontalFusion S φD φN V W Y} {cY' : HorizontalFusion S φD φN V' W' Y'}
  {cZ : VerticalFusion T₀ Y₁₂ L'' Z} {cZ' : VerticalFusion S₀ L Y₂₃ Z'}
  {cE : HorizontalFusion S φE φE H₀ K₀ L₀} {cG : HorizontalFusion S φG φG G₀ J₀ M₀}
  {u₁ : S₁.space ≃ₗᵢ[ℂ] H₀.space} {u₂ : S₂.space ≃ₗᵢ[ℂ] K₀.space}
  {u₀ : S₀.space ≃ₗᵢ[ℂ] L₀.space} {v₁ : T₁.space ≃ₗᵢ[ℂ] G₀.space}
  {v₂ : T₂.space ≃ₗᵢ[ℂ] J₀.space} {v₀ : T₀.space ≃ₗᵢ[ℂ] M₀.space}
  {U₁₂ : Y₁₂.space ≃ₗᵢ[ℂ] X₁₂.space} {U₂₃ : Y₂₃.space ≃ₗᵢ[ℂ] X₂₃.space}
  {Ua : Y.space ≃ₗᵢ[ℂ] Z.space} {Ub : Y'.space ≃ₗᵢ[ℂ] Z'.space}

/-- A map after a map onto its source commutes with the gluing interval when both composites
do. -/
theorem commutesFirst_of_comp {a : V.space →L[ℂ] V'.space} {b : V'.space →L[ℂ] V₁₂.space}
    (ha : CommutesFirst V V' a) (hs : Function.Surjective a)
    (hba : CommutesFirst V V₁₂ (b ∘L a)) : CommutesFirst V' V₁₂ b := fun y =>
  ContinuousLinearMap.ext fun v => by
    obtain ⟨w, rfl⟩ := hs v
    exact (congrArg b (DFunLike.congr_fun (ha y) w).symm).trans (DFunLike.congr_fun (hba y) w)

/-- **The hexagon.** Interchanging the upper pair and then the third row is, up to the
associators, interchanging the lower pair and then the first row. -/
theorem IsInterchange.hexagon (hB : B.IsConformal)
    (hE₁ : E₁.IsDefect) (hE₂ : E₂.IsDefect) (hG₁ : G₁.IsDefect) (hG₂ : G₂.IsDefect)
    (hH₀ : H₀.IsVacuum) (hK₀ : K₀.IsVacuum) (hG₀ : G₀.IsVacuum) (hJ₀ : J₀.IsVacuum)
    (hu₁ : IsBimoduleUnitary S₁.toBimodule H₀.toBimodule u₁)
    (hu₂ : IsBimoduleUnitary S₂.toBimodule K₀.toBimodule u₂)
    (hu₀ : IsBimoduleUnitary S₀.toBimodule L₀.toBimodule u₀)
    (hv₁ : IsBimoduleUnitary T₁.toBimodule G₀.toBimodule v₁)
    (hv₂ : IsBimoduleUnitary T₂.toBimodule J₀.toBimodule v₂)
    (hv₀ : IsBimoduleUnitary T₀.toBimodule M₀.toBimodule v₀)
    (h₁₂ : IsInterchange cV₁₂ cW₁₂ cL cL' cX₁₂ cY₁₂ cE u₁ u₂ u₀ U₁₂)
    (h₂₃ : IsInterchange cV₂₃ cW₂₃ cL' cL'' cX₂₃ cY₂₃ cG v₁ v₂ v₀ U₂₃)
    (ha : IsInterchange cV cW cY₁₂ cL'' cZ cY cG v₁ v₂ v₀ Ua)
    (hb : IsInterchange cV' cW' cL cY₂₃ cZ' cY' cE u₁ u₂ u₀ Ub)
    {g₁ : Z.space →L[ℂ] X.space}
    (hg₁ : IsFusedOperator (NormalStarAlgHom.id _) cZ.product cX.product
      (LinearIsometryEquiv.refl ℂ T₀.space) (U₁₂ : Y₁₂.space →L[ℂ] X₁₂.space)
      (ContinuousLinearMap.id ℂ L''.space)
      ((cX.iso.symm : X.space →L[ℂ] cX.product.toBimodule.space) ∘L g₁ ∘L
        (cZ.iso : cZ.product.toBimodule.space →L[ℂ] Z.space)))
    {g₂ : Z'.space →L[ℂ] X'.space}
    (hg₂ : ∀ ξ η, g₂ (cZ'.iso (cZ'.product.tmul ξ η)) = cX'.iso (cX'.product.tmul ξ (U₂₃ η)))
    {αX : X.space ≃L[ℂ] X'.space} {αV : V.space →L[ℂ] V'.space} {αW : W.space →L[ℂ] W'.space}
    (hαX : IsVerticalAssociator (V := X₁₂.toBimodule) (V' := X₂₃.toBimodule) cX₁₂.product
      cX₁₂.iso cX₂₃.product cX₂₃.iso cX.product cX'.product
      ((cX'.iso.symm : X'.space →L[ℂ] cX'.product.toBimodule.space) ∘L
        (αX : X.space →L[ℂ] X'.space) ∘L (cX.iso : cX.product.toBimodule.space →L[ℂ] X.space)))
    (hαV : IsVerticalAssociator (V := V₁₂.toBimodule) (V' := V₂₃.toBimodule) cV₁₂.product
      cV₁₂.iso cV₂₃.product cV₂₃.iso cV.product cV'.product
      ((cV'.iso.symm : V'.space →L[ℂ] cV'.product.toBimodule.space) ∘L αV ∘L
        (cV.iso : cV.product.toBimodule.space →L[ℂ] V.space)))
    (hαW : IsVerticalAssociator (V := W₁₂.toBimodule) (V' := W₂₃.toBimodule) cW₁₂.product
      cW₁₂.iso cW₂₃.product cW₂₃.iso cW.product cW'.product
      ((cW'.iso.symm : W'.space →L[ℂ] cW'.product.toBimodule.space) ∘L αW ∘L
        (cW.iso : cW.product.toBimodule.space →L[ℂ] W.space)))
    (hαV₁ : CommutesFirst V V' αV) (hαW₁ : CommutesSecond W W' αW)
    (hαV₂ : Function.Surjective αV) (hαW₂ : Function.Surjective αW)
    {T : Y.space →L[ℂ] Y'.space} (hT : IsPairMap cY cY' αV αW T) (w : Y.space) :
    αX (g₁ (Ua w)) = g₂ (Ub (T w)) := by
  obtain ⟨ι, Ta, hTa, hTau⟩ :=
    exists_resolution_blackEnd H'' hG₀ hB hG₁ isUpper_toBlackEnd_standard
  obtain ⟨ι', Tb, hTb, hTbu⟩ :=
    exists_resolution_whiteEnd K'' hJ₀ hB hG₂ isUpper_toWhiteEnd_standard
  obtain ⟨M, hM, hMres⟩ := exists_isPairMap_resolution cL'' cG
    (fun i y => comp_black_of_upper isUpper_toBlackEnd_standard (hTau i) isBlack_gluingBlack
      le_rfl (B.map toGluingBlack y))
    (fun j n => comp_white_of_upper isUpper_toWhiteEnd_standard (hTbu j) isWhite_gluingWhite
      (show -(5 / 3 : ℝ) ≤ -5 / 3 by norm_num) (B.map toGluingWhite n))
  have hMu : ∀ p z, M p ∘L L''.upper _ isUpper_standard z =
      M₀.upper _ isUpper_standard z ∘L M p := fun p z =>
    (hM p).comp_upper (fun y => comp_black_of_upper isUpper_toBlackEnd_standard (hTau p.1)
      isBlack_gluingBlack le_rfl (B.map toGluingBlack y))
      (IsBlackEndMap.comp_leftPart (hTau p.1)) (IsWhiteEndMap.comp_rightPart (hTbu p.2)) z
  obtain ⟨SX, hSX, hSXres⟩ := exists_isSlice_resolution (c := cX) hv₀ hMu
  refine αX.symm.injective ((αX.symm_apply_apply _).trans
    ((hSXres (hMres hTa hTb)).ext fun p => ?_))
  -- the two tests at the map
  obtain ⟨ta, hta, -⟩ := exists_test_resolution (cV := cV) (cW := cW) (cL := cY₁₂) (cL' := cL'')
    (cX := cZ) (cY := cY) (c₀ := cG) hB hv₁ hv₂ hv₀ (T := fun _ : Unit => Ta p.1)
    (T' := fun _ : Unit => Tb p.2) (fun _ => hTau p.1) fun _ => hTbu p.2
  let a := ta ((), ())
  obtain ⟨(haa : a.a = Ta p.1), (hab : a.b = Tb p.2)⟩ := hta ((), ())
  obtain ⟨tb, htb, -⟩ := exists_test_resolution (cV := cV₂₃) (cW := cW₂₃) (cL := cL') (cL' := cL'')
    (cX := cX₂₃) (cY := cY₂₃) (c₀ := cG) hB hv₁ hv₂ hv₀ (T := fun _ : Unit => Ta p.1)
    (T' := fun _ : Unit => Tb p.2) (fun _ => hTau p.1) fun _ => hTbu p.2
  let b := tb ((), ())
  obtain ⟨(hba : b.a = Ta p.1), (hbb : b.b = Tb p.2)⟩ := htb ((), ())
  have hMa : a.M = M p := a.isPairMap.unique a.commutesFirst (by rw [haa, hab]; exact hM p)
  have hMb : b.M = M p := b.isPairMap.unique b.commutesFirst (by rw [hba, hbb]; exact hM p)
  -- the slices behind the associators
  obtain ⟨RX, hRX⟩ := exists_fusedSecond cX' cX₁₂ b.isSlice.comp_upper
  obtain ⟨RV, hRV⟩ := exists_fusedSecond cV' cV₁₂ b.isSlice_first.comp_upper
  obtain ⟨RW, hRW⟩ := exists_fusedSecond cW' cW₁₂ b.isSlice_second.comp_upper
  have eX : RX ∘L (αX : X.space →L[ℂ] X'.space) = SX p :=
    (hSX p).comp_associator (hMb ▸ b.isSlice) hαX hRX
  have eV : RV ∘L αV = a.Va :=
    (haa ▸ a.isSlice_first).comp_associator (hba ▸ b.isSlice_first) hαV hRV
  have eW : RW ∘L αW = a.Wb :=
    (hab ▸ a.isSlice_second).comp_associator (hbb ▸ b.isSlice_second) hαW hRW
  -- the left side
  have hr : ∀ y, (U₁₂ : Y₁₂.space →L[ℂ] X₁₂.space) ∘L (Y₁₂.toBimodule.right y).unop =
      (X₁₂.toBimodule.right y).unop ∘L (U₁₂ : Y₁₂.space →L[ℂ] X₁₂.space) := fun y =>
    ContinuousLinearMap.ext fun v =>
      (h₁₂.isBimoduleUnitary hB hE₁ hE₂ hH₀ hK₀ hu₁ hu₂ hu₀).2 y v
  have left : SX p ∘L g₁ = (U₁₂ : Y₁₂.space →L[ℂ] X₁₂.space) ∘L a.Q :=
    a.isSlice.natural (T₂ := M p) (hSX p) (e := ContinuousLinearMap.id ℂ M₀.space) (fun _ => rfl)
      (fun η => by rw [hMa]; rfl) hg₁
  -- the right side
  have hVc : CommutesFirst V' V₁₂ RV :=
    commutesFirst_of_comp hαV₁ hαV₂ (eV.symm ▸ a.commutesFirst_slice hB hv₁)
  have hWc : CommutesSecond W' W₁₂ RW := fun n => ContinuousLinearMap.ext fun v => by
    obtain ⟨z, rfl⟩ := hαW₂ v
    exact (congrArg RW (DFunLike.congr_fun (hαW₁ n) z).symm).trans
      ((DFunLike.congr_fun eW _).trans ((DFunLike.congr_fun (a.commutesSecond_slice hB hv₂ n)
        z).trans (congrArg _ (DFunLike.congr_fun eW z).symm)))
  obtain ⟨fY, hfY⟩ := exists_isPairMap cY' cY₁₂ hVc hWc
  have hbV := b.isSlice_first.comp_toBlackEnd hB hE₁ hv₁ b.isBlackEndMap
  have hbW := b.isSlice_second.comp_toWhiteEnd hB hE₂ hv₂ b.isWhiteEndMap
  have hbP := b.isPairMap_slices.comp_upper (b.commutesFirst_slice hB hv₁)
    (comp_upper_incl isUpper_toBlackEnd_standard hbV isUpper_leftPart (le_refl _)
      (show (1 / 3 : ℝ) ≤ 5 / 3 by norm_num))
    (comp_upper_incl isUpper_toWhiteEnd_standard hbW isUpper_rightPart
      (show (-(5 / 3) : ℝ) ≤ -(1 / 3) by norm_num) (le_refl _))
  have key : ∀ v, U₁₂ (fY v) = RX (g₂ (Ub v)) := fun v =>
    hb.natural (cLt := cL) (cLt' := cL') (fX := RX ∘L g₂) hB hB hE₁ hE₂ hH₀ hK₀ hu₁ hu₂ hu₀ hu₁
      hu₂ hu₀ h₁₂ (Z := LinearIsometryEquiv.refl ℂ S.space)
      (Z₁ := LinearIsometryEquiv.refl ℂ S₁.space) (Z₂ := LinearIsometryEquiv.refl ℂ S₂.space)
      (Z₀ := LinearIsometryEquiv.refl ℂ S₀.space) (e₁ := ContinuousLinearMap.id ℂ H₀.space)
      (e₂ := ContinuousLinearMap.id ℂ K₀.space) (e₀ := ContinuousLinearMap.id ℂ L₀.space)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (isFusedOperator_of_linear (fun _ => rfl) (fun _ => rfl) fun ξ ξ' η e => by
        rw [show ξ' = ξ from Subtype.ext (ContinuousLinearMap.ext e)]
        exact cE.iso.symm_apply_apply _)
      (isFusedOperator_of_tmul cV' cV₁₂ b.isSlice_first.comp_upper hRV)
      (isFusedOperator_of_tmul cW' cW₁₂ b.isSlice_second.comp_upper hRW)
      (fL := ContinuousLinearMap.id ℂ L.space) (fL' := b.P)
      (isFusedOperator_of_linear (fun _ => rfl) (fun _ => rfl) fun ξ ξ' η e => by
        rw [show ξ' = ξ from Subtype.ext (ContinuousLinearMap.ext e)]
        exact cL.iso.symm_apply_apply _)
      (IsFusedPair.isFusedOperator (b.commutesFirst_slice hB hv₁)
        (b.commutesSecond_slice hB hv₂) b.isPairMap_slices)
      (isFusedOperator_of_tmul cZ' cX₁₂ hbP fun ξ η =>
        (congrArg RX (hg₂ ξ η)).trans ((hRX ξ _).trans
          (congrArg (fun z => cX₁₂.iso (cX₁₂.product.tmul ξ z)) (h₂₃ b η))))
      (IsFusedPair.isFusedOperator hVc hWc hfY)
      (fun a' h' => ⟨a' ∘L b.Va, fun z => ContinuousLinearMap.ext fun x =>
        (congrArg a' (DFunLike.congr_fun (hbV z) x)).trans
            (DFunLike.congr_fun (h' z) (b.Va x)), rfl⟩)
      (fun b' h' => ⟨b' ∘L b.Wb, fun z => ContinuousLinearMap.ext fun x =>
        (congrArg b' (DFunLike.congr_fun (hbW z) x)).trans
            (DFunLike.congr_fun (h' z) (b.Wb x)), rfl⟩) v
  have hP : fY ∘L T = a.P := cY.ext_tmul fun ξ η => by
    let ξα := S.boundedVectorsComp (X := V.firstBimodule) (X' := V'.firstBimodule) αV hαV₁ ξ
    let ξR := S.boundedVectorsComp (X := V'.firstBimodule) (X' := V₁₂.firstBimodule) RV hVc ξα
    show fY (T (cY.iso (cY.product.tmul ξ η))) = a.P (cY.iso (cY.product.tmul ξ η))
    rw [hT.apply ξ ξα η rfl, hfY.apply ξα ξR _ rfl,
      a.isPairMap_slices.apply ξ ξR η (by rw [← eV]; rfl)]
    exact congrArg (fun z => cY₁₂.iso (cY₁₂.product.tmul ξR z)) (DFunLike.congr_fun eW η)
  refine (DFunLike.congr_fun left (Ua w)).trans ?_
  refine (congrArg U₁₂ (ha a w)).trans ((congrArg U₁₂ (DFunLike.congr_fun hP w).symm).trans ?_)
  refine (key (T w)).trans ?_
  exact ((DFunLike.congr_fun eX (αX.symm (g₂ (Ub (T w))))).symm.trans
    (congrArg RX (αX.apply_symm_apply _))).symm

end FieldTheoryResults.ConformalNets

end
