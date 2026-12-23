/-
Fusion of defects over the trivial net.
-/
import Canon.ConformalNet.Fusion
import Canon.Lemmas.ConformalNet.FusionActions
import Canon.Lemmas.ConformalNet.TensorDefect
import Canon.Lemmas.ConformalNet.TensorUnit
import Canon.Lemmas.VonNeumann.ConnesFusion.TensorProduct

/-!
# Fusion over the trivial net

When the continuation does not enlarge a defect into the trivial net nor one out of it, the fusion
of the two is their tensor product: over scalars Connes fusion is the Hilbert tensor product.

## Main results

* `ConformalNet.BicolouredNet.exists_scalarFusion`: this fusion.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

namespace BicolouredNet

variable {A B : Net} {D : BicolouredNet A Net.trivial} {E : BicolouredNet Net.trivial B}

/-- **Fusion over the trivial net**, on any tensor product of the two defects. -/
theorem exists_scalarFusion_of_tensorProduct {F : BicolouredNet A B}
    (tp : BicolouredNet.TensorProduct (TensorUnit.unitRight A) (TensorUnit.unitLeft B) D E F)
    (ι : ∀ I, NormalStarAlgHom (D.alg I.leftPart).alg (D.alg I).alg)
    (hιs : ∀ I, Function.Surjective (ι I))
    (hιn : ∀ {I J : BiInterval} (f : BiInterval.Emb I J)
      (f' : BiInterval.Emb I.leftPart J.leftPart), BiInterval.IsLeftContinuation f f' →
        ∀ x, ι J (D.map f' x) = D.map f (ι I x))
    (hιw : ∀ {J : Interval} {I : BiInterval} (g : BiInterval.WhiteEmb J I)
      (g' : BiInterval.WhiteEmb J I.leftPart), (∀ u, (g'.toFun u : ℝ) = g.toFun u) →
        ∀ x, ι I (D.white g' x) = D.white g x)
    (hι0 : ∀ x, ι BiInterval.standard x =
      D.map (BiInterval.Emb.incl (I := BiInterval.standard.leftPart) (J := BiInterval.standard)
        le_rfl (by norm_num [BiInterval.standard, BiInterval.leftPart])) x)
    (κ : ∀ I, NormalStarAlgHom (E.alg I.rightPart).alg (E.alg I).alg)
    (hκs : ∀ I, Function.Surjective (κ I))
    (hκn : ∀ {I J : BiInterval} (f : BiInterval.Emb I J)
      (f' : BiInterval.Emb I.rightPart J.rightPart), BiInterval.IsRightContinuation f f' →
        ∀ x, κ J (E.map f' x) = E.map f (κ I x))
    (hκb : ∀ {J : Interval} {I : BiInterval} (g : BiInterval.BlackEmb J I)
      (g' : BiInterval.BlackEmb J I.rightPart), (∀ u, (g'.toFun u : ℝ) = g.toFun u) →
        ∀ x, κ I (E.black g' x) = E.black g x)
    (hκ0 : ∀ x, κ BiInterval.standard x =
      E.map (BiInterval.Emb.incl (I := BiInterval.standard.rightPart) (J := BiInterval.standard)
        (by norm_num [BiInterval.standard, BiInterval.rightPart]) le_rfl) x)
    {H : Sector D D} (hH : H.IsVacuum) {K : Sector E E} (hK : K.IsVacuum)
    (G₀ : Sector.Gluing H K) :
    ∃ φ : Fusion D E F,
      (∀ I x, tp.iso I (φ.left I x) = leftFactor _ (ι I x)) ∧
        ∀ I y, tp.iso I (φ.right I y) = rightFactor _ (κ I y) := by
  choose σ hσ₁ hσ₂ using fun I => (tp.iso I).exists_inverse (tp.bijective I)
  have hσi : ∀ I z, σ I (tp.iso I z) = z := fun I z => congrArg (fun g => g z) (hσ₁ I)
  have hiσ : ∀ I w, tp.iso I (σ I w) = w := fun I w => congrArg (fun g => g w) (hσ₂ I)
  let lf : ∀ I, NormalStarAlgHom (D.alg I.leftPart).alg (F.alg I).alg := fun I =>
    (σ I).comp ((leftFactorHom (D.alg I).alg (E.alg I).alg).comp (ι I))
  let rf : ∀ I, NormalStarAlgHom (E.alg I.rightPart).alg (F.alg I).alg := fun I =>
    (σ I).comp ((rightFactorHom (D.alg I).alg (E.alg I).alg).comp (κ I))
  have hlf : ∀ I x, tp.iso I (lf I x) = leftFactor _ (ι I x) := fun I x => hiσ I _
  have hrf : ∀ I y, tp.iso I (rf I y) = rightFactor _ (κ I y) := fun I y => hiσ I _
  have hgen : ∀ I, (F.alg I).alg.IsGeneratedBy
      (Set.range (fun x => (lf I x).1) ∪ Set.range fun y => (rf I y).1) := by
    refine fun I => ⟨?_, fun N hN z hz => ?_⟩
    · rintro _ (⟨x, rfl⟩ | ⟨y, rfl⟩)
      · exact (lf I x).2
      · exact (rf I y).2
    · have key := IsNormalMap.apply_mem_of_generators le_rfl (σ I).rep (σ I).isNormalMap_rep N
        (by
          rintro _ (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
          · refine (hιs I ⟨a, ha⟩).elim fun x hx => ?_
            exact ⟨leftFactor _ ⟨a, ha⟩, rfl, hN (Or.inl ⟨x,
              congrArg (fun w => (σ I (leftFactor _ w)).1) hx⟩)⟩
          · refine (hκs I ⟨b, hb⟩).elim fun y hy => ?_
            exact ⟨rightFactor _ ⟨b, hb⟩, rfl, hN (Or.inr ⟨y,
              congrArg (fun w => (σ I (rightFactor _ w)).1) hy⟩)⟩)
        (tp.iso I ⟨z, hz⟩)
      exact (show (σ I (tp.iso I ⟨z, hz⟩)).1 = z from congrArg Subtype.val (hσi I ⟨z, hz⟩)) ▸ key
  -- the representation on the gluing
  have : Nontrivial (Net.trivial.alg gluingInterval).space := TensorUnit.nontrivial_scalarAlgebra
  obtain ⟨v, hv⟩ := IsScalar.exists_norm_eq_one G₀.std
  refine (IsScalar.exists_fusionEquiv TensorUnit.isScalar_scalarAlgebra G₀.product hv).elim
    fun e he => ?_
  let ρ := H.upper _ BiInterval.isUpper_standard
  let μ := K.upper _ BiInterval.isUpper_standard
  have hρn : IsNormalMap fun x => ρ x := H.upper_normal _ _
  have hμn : IsNormalMap fun x => μ x := K.upper_normal _ _
  refine ((IsNormalMap.toRange ρ hρn).exists_tensor (IsNormalMap.toRange μ hμn)).elim
    fun Φ hΦ => ?_
  have hΦi : Function.Injective Φ :=
    NormalStarAlgHom.injective_of_factors _ _
      (fun x y h => hH.left_injective (congrArg Subtype.val h))
      (fun x y h => hK.left_injective (congrArg Subtype.val h)) Φ hΦ.1 hΦ.2
  let R := spatialTensor (IsNormalMap.range ρ hρn) (IsNormalMap.range μ hμn)
  let Ψ := Φ.comp (tp.iso BiInterval.standard)
  let π : (F.alg BiInterval.standard).Elements →⋆ₐ[ℂ] (G₀.space →L[ℂ] G₀.space) :=
    (conjRep R e.symm).comp Ψ.toStarAlgHom
  have hπi : Function.Injective π := fun a b h => (tp.bijective _).1 <| hΦi <| Subtype.ext <|
    ContinuousLinearMap.ext fun w => e.symm.injective (by
      have h' := congrArg (fun T : G₀.space →L[ℂ] G₀.space => T (e.symm w)) h
      change e.symm ((Φ (tp.iso _ a)).1 (e (e.symm w))) =
        e.symm ((Φ (tp.iso _ b)).1 (e (e.symm w))) at h'
      exact (congrArg (fun u => e.symm ((Φ (tp.iso _ a)).1 u)) (e.apply_symm_apply w)).symm.trans
        (h'.trans (congrArg (fun u => e.symm ((Φ (tp.iso _ b)).1 u)) (e.apply_symm_apply w))))
  have hπl : ∀ x, G₀.ActsOnFirst (H.upper _ BiInterval.isUpper_leftPart x)
      (π (lf BiInterval.standard x)) := by
    intro x ξ ξ' η hξ
    show e.symm ((Φ (tp.iso _ (lf _ x))).1 (e.symm.symm (G₀.product.tmul ξ η))) = _
    rw [hlf, hΦ.1]
    refine e.injective ((e.apply_symm_apply _).trans ?_)
    refine (congrArg (leftAmp _) (he.1 ξ η)).trans (Eq.trans ?_ (he.1 ξ' η).symm)
    refine (leftAmp_tensorVector _ _ _).trans (congrArg (tensorVector · η) ?_)
    show H.upper _ BiInterval.isUpper_standard (ι _ x) (ξ.1 v) = ξ'.1 v
    rw [hξ, hι0]
    exact congrArg (fun T => T (ξ.1 v))
      (H.upper_incl BiInterval.isUpper_leftPart BiInterval.isUpper_standard _ _ x)
  have hπr : ∀ y, G₀.ActsOnSecond (K.upper _ BiInterval.isUpper_rightPart y)
      (π (rf BiInterval.standard y)) := by
    intro y ξ η
    show e.symm ((Φ (tp.iso _ (rf _ y))).1 (e.symm.symm (G₀.product.tmul ξ η))) = _
    rw [hrf, hΦ.2]
    refine e.injective ((e.apply_symm_apply _).trans ?_)
    refine (congrArg (rightAmp _) (he.1 ξ η)).trans (Eq.trans ?_ (he.1 ξ _).symm)
    refine (rightAmp_tensorVector _ _ _).trans (congrArg (tensorVector _) ?_)
    show K.upper _ BiInterval.isUpper_standard (κ _ y) η = _
    rw [hκ0]
    exact congrArg (fun T => T η)
      (K.upper_incl BiInterval.isUpper_rightPart BiInterval.isUpper_standard _ _ y)
  let φ : Fusion D E F :=
    { left := lf
      right := rf
      left_natural := fun {I J} f f' hf x => (tp.bijective J).1 <| by
        show tp.iso J (lf J (D.map f' x)) = tp.iso J (F.map f (lf I x))
        rw [hlf, tp.map_left f _ _ (hlf I x), hιn f f' hf]
      right_natural := fun {I J} f f' hf x => (tp.bijective J).1 <| by
        show tp.iso J (rf J (E.map f' x)) = tp.iso J (F.map f (rf I x))
        rw [hrf, tp.map_right f _ _ (hrf I x), hκn f f' hf]
      left_white := fun {J I} g g' hg x => (tp.bijective I).1 <| by
        show tp.iso I (lf I (D.white g' x)) = tp.iso I (F.white g x)
        rw [hlf, tp.white_left g x x rfl, hιw g g' hg]
      right_black := fun {J I} g g' hg x => (tp.bijective I).1 <| by
        show tp.iso I (rf I (E.black g' x)) = tp.iso I (F.black g x)
        rw [hrf, tp.black_right g x x rfl, hκb g g' hg]
      generate := hgen
      realised := ⟨H, K, hH, hK, G₀, π, hπi,
        (isNormalMap_conjRep R e.symm).comp Ψ, hπl, hπr⟩ }
  exact ⟨φ, hlf, hrf⟩

/-- **Fusion over the trivial net.** -/
theorem exists_scalarFusion
    (ι : ∀ I, NormalStarAlgHom (D.alg I.leftPart).alg (D.alg I).alg)
    (hιs : ∀ I, Function.Surjective (ι I))
    (hιn : ∀ {I J : BiInterval} (f : BiInterval.Emb I J)
      (f' : BiInterval.Emb I.leftPart J.leftPart), BiInterval.IsLeftContinuation f f' →
        ∀ x, ι J (D.map f' x) = D.map f (ι I x))
    (hιw : ∀ {J : Interval} {I : BiInterval} (g : BiInterval.WhiteEmb J I)
      (g' : BiInterval.WhiteEmb J I.leftPart), (∀ u, (g'.toFun u : ℝ) = g.toFun u) →
        ∀ x, ι I (D.white g' x) = D.white g x)
    (hι0 : ∀ x, ι BiInterval.standard x =
      D.map (BiInterval.Emb.incl (I := BiInterval.standard.leftPart) (J := BiInterval.standard)
        le_rfl (by norm_num [BiInterval.standard, BiInterval.leftPart])) x)
    (κ : ∀ I, NormalStarAlgHom (E.alg I.rightPart).alg (E.alg I).alg)
    (hκs : ∀ I, Function.Surjective (κ I))
    (hκn : ∀ {I J : BiInterval} (f : BiInterval.Emb I J)
      (f' : BiInterval.Emb I.rightPart J.rightPart), BiInterval.IsRightContinuation f f' →
        ∀ x, κ J (E.map f' x) = E.map f (κ I x))
    (hκb : ∀ {J : Interval} {I : BiInterval} (g : BiInterval.BlackEmb J I)
      (g' : BiInterval.BlackEmb J I.rightPart), (∀ u, (g'.toFun u : ℝ) = g.toFun u) →
        ∀ x, κ I (E.black g' x) = E.black g x)
    (hκ0 : ∀ x, κ BiInterval.standard x =
      E.map (BiInterval.Emb.incl (I := BiInterval.standard.rightPart) (J := BiInterval.standard)
        (by norm_num [BiInterval.standard, BiInterval.rightPart]) le_rfl) x)
    {H : Sector D D} (hH : H.IsVacuum) {K : Sector E E} (hK : K.IsVacuum)
    (G₀ : Sector.Gluing H K) :
    ∃ (F : BicolouredNet A B)
      (tp : BicolouredNet.TensorProduct (TensorUnit.unitRight A) (TensorUnit.unitLeft B) D E F)
      (φ : Fusion D E F),
      (∀ I x, tp.iso I (φ.left I x) = leftFactor _ (ι I x)) ∧
        ∀ I y, tp.iso I (φ.right I y) = rightFactor _ (κ I y) :=
  (exists_tensorProduct (TensorUnit.unitRight A) (TensorUnit.unitLeft B) D E).elim fun F hF =>
    hF.elim fun tp => ⟨F, tp, exists_scalarFusion_of_tensorProduct tp ι hιs hιn hιw hι0 κ hκs
      hκn hκb hκ0 hH hK G₀⟩

end BicolouredNet

end ConformalNet
