/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DModule.DirectImageCriterion
import Canon.Lemmas.ClassicalLanglands.DModule.OpenDirectImage
import Canon.Lemmas.ClassicalLanglands.SixOperations.ChartTensor
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferFormCoefficients
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferLeftSheaf

/-!
# The direct image of a complex on a chart

Let `f : X ⟶ Y`, let `V` be a chart of `Y` and `A` a chart of `X` inside its preimage. For
modules `N` on `X` that are summands of finite sums of the free module on `A`, the sections of
`D_{Y←X} ⊗ N` split on `A`, and the direct image of its extension from `A` is a quasi-coherent
D-module, localizing on `V` and determined there.

## Main definitions

* `ClassicalLanglands.chartImage`: `N ↦ f_* (j_* j^* (D_{Y←X} ⊗ N))`.

## Main results

* `ClassicalLanglands.hasSplitSections_chartTensor`
* `ClassicalLanglands.isQuasicoherentDModule_chartImage`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry Limits TopologicalSpace Opposite
  SheafOfModules

namespace ClassicalLanglands

/-- Restriction to an equal open and back. -/
theorem OperatorSetting.restrict_restrict_self {k : Type u} [CommRing k] {X Y : TopCat.{u}}
    {f : X ⟶ Y} {S : OperatorSetting f k} {U U' : Opens X} (h : U ≤ U') (h' : U' ≤ U)
    (φ : S.operators U) : S.restrict h (S.restrict h' φ) = φ :=
  OperatorSetting.operators_ext fun _ _ => rfl

namespace RelativeBimodule

open LanglandsStatement

variable {X : TopCat.{u}} {S R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  (T : RelativeBimodule (𝟙 X) S.obj R.obj) {U W : Opens X} (h : W ≤ U)

/-- The identification below `U` is linear for the left action. -/
theorem freeOnTensorSection_smul (s : S.obj.obj (op W)) (t : T.carrier.obj (op W)) :
    T.freeOnTensorSection (R := R) h (s • t) =
      (show (T.sheafTensorOnSheaves.obj (freeOn R U)).val.obj (op W) from
        s • (show (T.sheafTensorOnSheaves.obj (freeOn R U)).val.obj (op W) from
          T.freeOnTensorSection h t)) :=
  (congrArg (T.tensorSection (freeOn R U) W) (T.smul_tmul (openNhds W) s t _).symm).trans
    ((T.tensorSection (freeOn R U) W).map_smul s _)

end RelativeBimodule

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom]

omit [CharZero k] [Smooth X.hom] in
/-- A summand of a quasi-coherent D-module is quasi-coherent. -/
theorem isQuasicoherentDModule_of_retract {M N : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (r : Retract M N) (hN : isQuasicoherentDModule X N) : isQuasicoherentDModule X M :=
  (isQuasicoherentDModule X).prop_of_iso
    (show kernel (𝟙 N - r.r ≫ r.i) ≅ M from
      { hom := kernel.ι _ ≫ r.r
        inv := kernel.lift _ r.i (by simp)
        hom_inv_id := by
          rw [← cancel_mono (kernel.ι (𝟙 N - r.r ≫ r.i)), Category.assoc, Category.id_comp,
            Category.assoc, kernel.lift_ι]
          have h := kernel.condition (𝟙 N - r.r ≫ r.i)
          rw [Preadditive.comp_sub, Category.comp_id, sub_eq_zero] at h
          exact h.symm
        inv_hom_id := by rw [kernel.lift_ι_assoc, r.retract] })
    (isQuasicoherentDModule_kernel _ hN hN)

variable (f : X ⟶ Y) {V : Y.left.Opens} (hV : IsAffineOpen V) {n : ℕ}
  (c : CoordinateSystem k Γ(Y.left, V) (Fin n)) (hn : V ≤ dimensionLocus Y n)
  {A : X.left.Opens} (hA : IsAffineOpen A) {d : ℕ}
  (cA : CoordinateSystem k Γ(X.left, A) (Fin d)) (hd : A ≤ dimensionLocus X d)
  (hAV : A ≤ f.left ⁻¹ᵁ V)

variable (A) in
/-- The direct image of the extension from `A` of the tensor product with `D_{Y←X}`. -/
abbrev chartImage : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf Y) :=
  (transferBimoduleLeft f).sheafTensorOnSheaves ⋙
    extendFromOpen A (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj) ⋙
      pushforwardModules f

include hAV

/-- The sections of the direct image from the chart are those over `V`. -/
theorem bijective_map_chartImage (N : SheafOfModules.{u} (differentialOperatorSheaf X))
    (W : Y.left.Opens) :
    Function.Bijective (((chartImage f A).obj N).val.map
      (homOfLE (inf_le_left : W ⊓ V ≤ W)).op) :=
  have e : A ⊓ f.left ⁻¹ᵁ (W ⊓ V) = A ⊓ f.left ⁻¹ᵁ W :=
    le_antisymm (inf_le_inf_left A (f.left.preimage_mono inf_le_left))
      (le_inf inf_le_left fun _ hx => ⟨hx.2, hAV hx.1⟩)
  ConcreteCategory.bijective_of_isIso
    ((((transferBimoduleLeft f).sheafTensorOnSheaves.obj N).val.presheaf).map
      (eqToHom e).op)

/-- A function on an open of `Y` acts on the direct image from the chart through the action of
`D_Y` on `D_{Y←X}`. -/
theorem smul_freeOnTensorSection_chartImage {W : Y.left.Opens} (hW : W ≤ V) (b : Γ(Y.left, V))
    (φ : (formSetting f).operators (A ⊓ f.left ⁻¹ᵁ W)) :
    (show Γ((forgetAction Y).obj ((chartImage f A).obj (freeOn (differentialOperatorSheaf X) A)), W)
      from Y.left.presheaf.map (homOfLE hW).op b •
        (show Γ((forgetAction Y).obj
            ((chartImage f A).obj (freeOn (differentialOperatorSheaf X) A)), W) from
          (transferBimoduleLeft f).freeOnTensorSection
            (inf_le_left : A ⊓ f.left ⁻¹ᵁ W ≤ A) φ)) =
      (transferBimoduleLeft f).freeOnTensorSection (inf_le_left : A ⊓ f.left ⁻¹ᵁ W ≤ A)
        (formPrecompose f (inf_le_left.trans hAV) (mulOn Y V b) φ) := by
  refine ((transferBimoduleLeft f).freeOnTensorSection_smul _ _ φ).symm.trans ?_
  refine congrArg _ ((congrArg (fun s => (formRelativeAction f).smul s φ) ?_).trans
    ((formRelativeAction f).smul_toGerms (inf_le_left.trans hAV) (mulOn Y V b) φ))
  refine Subtype.ext (funext fun x => ?_)
  refine (congrArg (germHom (differentialOperatorSheaf Y).obj (f.left.base x.1) x.2.2)
    (restrictOperators_mulOn hW b).symm).trans ?_
  exact TopCat.Presheaf.germ_res_apply' (differentialOperatorSheaf Y).obj (homOfLE hW).op
    (f.left.base x.1) x.2.2 (mulOn Y V b)

include hV c hn hA cA hd

set_option backward.isDefEq.respectTransparency false in
/-- **On the chart the tensor product with a free module has split sections.** -/
theorem hasSplitSections_chartTensor {W : Scheme.{u}} (g : A.toScheme ⟶ W)
    {N : SheafOfModules.{u} (differentialOperatorSheaf X)} {m : ℕ}
    [HasBiproduct fun _ : Fin m => freeOn (differentialOperatorSheaf X) A]
    (r : Retract N (⨁ fun _ : Fin m => freeOn (differentialOperatorSheaf X) A)) :
    HasSplitSections (X := A.toScheme) g
      ((restrictModules A (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj)).obj
        ((transferBimoduleLeft f).sheafTensorOnSheaves.obj N)) := by
  let S := inverseImageRing f.left.base (differentialOperatorSheaf Y).obj
  let G := (transferBimoduleLeft f).sheafTensorOnSheaves ⋙ restrictModules A S
  have hG : G.Additive := ⟨fun {M N φ ψ} => by
    show (restrictModules A S).map ((transferBimoduleLeft f).sheafTensorOnSheaves.map (φ + ψ)) = _
    rw [Functor.map_add, Functor.map_add]
    rfl⟩
  refine @hasSplitSections_of_retract A.toScheme W _ _ _ (restrictSheafRing A S) g G hG
    _ _ _ _ _ r ?_
  refine hasSplitSections_restrictModules A g fun W hW hWA a b hab s => ?_
  have hT := isSheaf_transferBimoduleLeft f
  have ha : X.left.basicOpen a ≤ A := (X.left.basicOpen_le a).trans hWA
  have hb : X.left.basicOpen b ≤ A := (X.left.basicOpen_le b).trans hWA
  let T := transferBimoduleLeft f
  obtain ⟨φ, rfl⟩ := (T.bijective_freeOnTensorSection (R := differentialOperatorSheaf X)
    (inf_le_left.trans ha : X.left.basicOpen a ⊓ X.left.basicOpen b ≤ A) hT).2 s
  obtain ⟨x, y, hxy⟩ :=
    exists_restrict_sub_restrict_eq f hV c hn hA cA hd hAV hW hWA hab φ
  refine ⟨T.freeOnTensorSection ha x, T.freeOnTensorSection hb y, ?_⟩
  have h₁ : resHom (T.sheafTensorOnSheaves.obj (freeOn (differentialOperatorSheaf X) A))
      (inf_le_left : X.left.basicOpen a ⊓ X.left.basicOpen b ≤ X.left.basicOpen a)
      (T.freeOnTensorSection ha x) = T.freeOnTensorSection (inf_le_left.trans ha)
        ((formSetting f).restrict inf_le_left x) :=
    T.map_freeOnTensorSection ha (homOfLE inf_le_left) x
  have h₂ : resHom (T.sheafTensorOnSheaves.obj (freeOn (differentialOperatorSheaf X) A))
      (inf_le_right : X.left.basicOpen a ⊓ X.left.basicOpen b ≤ X.left.basicOpen b)
      (T.freeOnTensorSection hb y) = T.freeOnTensorSection (inf_le_left.trans ha)
        ((formSetting f).restrict inf_le_right y) :=
    T.map_freeOnTensorSection hb (homOfLE inf_le_right) y
  exact (congrArg₂ (· - ·) h₁ h₂).trans
    ((map_sub (T.freeOnTensorSection (inf_le_left.trans ha)) _ _).symm.trans (congrArg _ hxy))

omit hAV hV c hn hA cA hd in
/-- Composition with an operator of `Y` may be done over an equal open. -/
theorem formPrecompose_eq_restrict {U U' : X.left.Opens} (h : U ≤ U') (h' : U' ≤ U)
    {h₀ : U ≤ f.left ⁻¹ᵁ V} {h₀' : U' ≤ f.left ⁻¹ᵁ V} (P : differentialOperatorsOn Y V)
    (φ : (formSetting f).operators U) : formPrecompose f h₀ P φ =
      (formSetting f).restrict h (formPrecompose f h₀' P ((formSetting f).restrict h' φ)) :=
  ((congrArg (formPrecompose f h₀ P) (OperatorSetting.restrict_restrict_self h h' φ)).symm.trans
    ((formRelativeAction f).act_res (homOfLE h) h₀' P ((formSetting f).restrict h' φ)).symm)

/-- **The direct image from the chart of the tensor product with the free module is localizing on
`V`.** -/
theorem isLocalizingOn_chartImage_freeOn :
    Scheme.Modules.IsLocalizingOn
      ((forgetAction Y).obj ((chartImage f A).obj (freeOn (differentialOperatorSheaf X) A))) V := by
  have hT := isSheaf_transferBimoduleLeft f
  let T := transferBimoduleLeft f
  refine ⟨fun g s => ?_, fun g t ht => ?_⟩
  all_goals
    let D : X.left.Opens := A ⊓ f.left ⁻¹ᵁ Y.left.basicOpen g
    have hD : D = X.left.basicOpen (pullbackSections f hAV g) := by
      show A ⊓ f.left ⁻¹ᵁ Y.left.basicOpen g = _
      rw [Scheme.preimage_basicOpen, ← X.left.basicOpen_res _ (homOfLE hAV).op]
      rfl
    have hA' : A ⊓ f.left ⁻¹ᵁ V ≤ A := inf_le_left
    have hAA : A ≤ A ⊓ f.left ⁻¹ᵁ V := le_inf le_rfl hAV
  · obtain ⟨φ, rfl⟩ := (T.bijective_freeOnTensorSection (R := differentialOperatorSheaf X)
      (inf_le_left : D ≤ A) hT).2 s
    obtain ⟨e, ψ, hψ⟩ := exists_restrict_eq_formPrecompose_pow f hV c hn hA cA hd hAV g hD
      inf_le_left φ
    refine ⟨e, T.freeOnTensorSection hA' ((formSetting f).restrict hA' ψ), ?_⟩
    rw [← map_pow]
    refine Eq.trans ?_ (smul_freeOnTensorSection_chartImage f hAV
      (Y.left.basicOpen_le g) (g ^ e) φ).symm
    refine (T.map_freeOnTensorSection hA'
      (homOfLE (inf_le_inf_left A (f.left.preimage_mono (Y.left.basicOpen_le g)))) _).trans ?_
    exact congrArg _ hψ
  · obtain ⟨φ, rfl⟩ := (T.bijective_freeOnTensorSection (R := differentialOperatorSheaf X)
      hA' hT).2 t
    obtain ⟨e, he⟩ := exists_formPrecompose_pow_eq_zero f hV c hn hA cA hd hAV g hD inf_le_left
      ((formSetting f).restrict hAA φ) (by
        refine (T.bijective_freeOnTensorSection (R := differentialOperatorSheaf X)
          (inf_le_left : D ≤ A) hT).1 ?_
        refine Eq.trans ?_ (map_zero (T.freeOnTensorSection (inf_le_left : D ≤ A))).symm
        exact (T.map_freeOnTensorSection hA' (homOfLE (inf_le_inf_left A
          (f.left.preimage_mono (Y.left.basicOpen_le g)))) φ).symm.trans ht)
    refine ⟨e, ?_⟩
    have hφ : formPrecompose f (inf_le_left.trans hAV) (mulOn Y V (g ^ e)) φ = 0 :=
      (formPrecompose_eq_restrict f hA' hAA (mulOn Y V (g ^ e)) φ).trans
        ((congrArg _ he).trans (map_zero ((formSetting f).restrict hA')))
    refine Eq.trans ?_ ((smul_freeOnTensorSection_chartImage f hAV le_rfl (g ^ e) φ).trans
      ((congrArg _ hφ).trans (map_zero (T.freeOnTensorSection hA'))))
    exact congrArg (fun r => r • (show Γ((forgetAction Y).obj
      ((chartImage f A).obj (freeOn (differentialOperatorSheaf X) A)), V) from
        T.freeOnTensorSection hA' φ)) (restrictSections_self Y V (g ^ e)).symm

/-- **The direct image from the chart is quasi-coherent on chart summands.** -/
theorem isQuasicoherentDModule_chartImage
    {N : SheafOfModules.{u} (differentialOperatorSheaf X)} {m : ℕ}
    [HasBiproduct fun _ : Fin m => freeOn (differentialOperatorSheaf X) A]
    (r : Retract N (⨁ fun _ : Fin m => freeOn (differentialOperatorSheaf X) A)) :
    isQuasicoherentDModule Y ((chartImage f A).obj N) := by
  let G := chartImage f A
  have hG : G.Additive := ⟨fun {M N φ ψ} => by
    show (pushforwardModules f).map ((extendFromOpen A _).map
      ((transferBimoduleLeft f).sheafTensorOnSheaves.map (φ + ψ))) = _
    rw [Functor.map_add, Functor.map_add, Functor.map_add]
    rfl⟩
  refine isQuasicoherentDModule_of_retract (r.map G) ?_
  refine (isQuasicoherentDModule Y).prop_of_iso
    ((biproduct.isoProduct _).symm ≪≫ (G.mapBiproduct _).symm)
    ((isQuasicoherentDModule Y).prop_limit (Discrete.functor _) fun _ => ?_)
  let M := (forgetAction Y).obj (G.obj (freeOn (differentialOperatorSheaf X) A))
  have : QuasiCompact V.ι := by
    refine quasiCompact_iff_forall_isAffineOpen.2 fun U hU => ?_
    rw [V.ι.isOpenEmbedding.isCompact_iff, ← Scheme.Hom.coe_image,
      V.ι.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    rw [inf_comm]
    exact isCompact_inf_of_smooth hU V
  have : IsAffine V.toScheme := hV
  have : (M.restrict V.ι).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_of_isLocalizingOn _ (fun _ : PUnit.{u + 1} => ⊤)
      (fun _ => isAffineOpen_top _) (by simp) fun _ =>
        Scheme.Modules.IsLocalizingOn.restrict V.ι (by
          rw [V.ι.image_top_eq_opensRange, Scheme.Opens.opensRange_ι]
          exact isLocalizingOn_chartImage_freeOn f hV c hn hA cA hd hAV)
  exact Scheme.Modules.isQuasicoherent_of_isQuasicoherent_restrict (M := M) (W := V)
    fun W => bijective_map_chartImage f hAV _ W

end ClassicalLanglands
