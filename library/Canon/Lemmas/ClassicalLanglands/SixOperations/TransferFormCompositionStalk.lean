import Canon.Lemmas.ClassicalLanglands.DModule.ChartDimension
import Canon.Lemmas.ClassicalLanglands.LocalFrame.CoordinateCount
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferCompositionStalk
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferFormBimoduleHom
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferFormStalk

/-!
# The composition map of the left transfer bimodules on stalks

For maps `g : X ⟶ Z` and `p : Z ⟶ Y` of smooth schemes the composition map
`g⁻¹D_{Y←Z} ⊗ D_{Z←X} ⟶ D_{Y←X}` is bijective on stalks: in frames of top forms it is the
composition `D_{X→Z} ⊗ g⁻¹D_{Z→Y} ⟶ D_{X→Y}` with the two factors exchanged along the
transposition of operators on `Z`.

## Main results

* `ClassicalLanglands.bijective_stalkMap_formCompositionHom`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry

namespace BalancedTensorProduct

/-- Exchanging the factors along a surjective antihomomorphism of rings, by bijective semilinear
maps, gives a bijection of balanced tensor products. -/
theorem exists_bijective_of_antilinear {A A' : Type*} [Ring A] [Ring A'] {M N M' N' : Type*}
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup M'] [AddCommGroup N'] [Module Aᵐᵒᵖ M]
    [Module A N] [Module A'ᵐᵒᵖ M'] [Module A' N'] {σ : A →+* A'ᵐᵒᵖ} (hσ : Function.Surjective σ)
    (u : M ≃+ N') (v : N ≃+ M') (hu : ∀ a m, u (MulOpposite.op a • m) = (σ a).unop • u m)
    (hv : ∀ a n, v (a • n) = σ a • v n) :
    ∃ F : BalancedTensorProduct A M N →+ BalancedTensorProduct A' M' N',
      Function.Bijective F ∧ ∀ m n, F (tmul A m n) = tmul A' (v n) (u m) := by
  let F : BalancedTensorProduct A M N →+ BalancedTensorProduct A' M' N' :=
    lift (AddMonoidHom.mk' (fun m => ((tmulHom A' M' N').flip (u m)).comp v.toAddMonoidHom)
      fun m m' => by rw [map_add, map_add, AddMonoidHom.add_comp])
      fun m a n => by
        show tmulHom A' M' N' (v n) (u (MulOpposite.op a • m)) =
          tmulHom A' M' N' (v (a • n)) (u m)
        rw [hu, hv, ← MulOpposite.op_unop (σ a)]
        exact (tmulHom_balanced _ _ _).symm
  let G : BalancedTensorProduct A' M' N' →+ BalancedTensorProduct A M N :=
    lift (AddMonoidHom.mk'
      (fun m => ((tmulHom A M N).flip (v.symm m)).comp u.symm.toAddMonoidHom)
      fun m m' => by rw [map_add, map_add, AddMonoidHom.add_comp])
      fun m a' n => by
        obtain ⟨a, ha⟩ := hσ (MulOpposite.op a')
        have ha' : (σ a).unop = a' := congrArg MulOpposite.unop ha
        have h₁ : v.symm (MulOpposite.op a' • m) = a • v.symm m :=
          v.symm_apply_eq.2 (by rw [hv, ha, AddEquiv.apply_symm_apply])
        have h₂ : u.symm (a' • n) = MulOpposite.op a • u.symm n :=
          u.symm_apply_eq.2 (by rw [hu, ha', AddEquiv.apply_symm_apply])
        show tmulHom A M N (u.symm n) (v.symm (MulOpposite.op a' • m)) =
          tmulHom A M N (u.symm (a' • n)) (v.symm m)
        rw [h₁, h₂]
        exact (tmulHom_balanced _ _ _).symm
  refine ⟨F, (F.toAddEquiv G (addHom_ext fun m n => ?_) (addHom_ext fun m n => ?_)).bijective,
    fun m n => rfl⟩
  · show tmulHom A M N (u.symm (u m)) (v.symm (v n)) = tmulHom A M N m n
    rw [u.symm_apply_apply, v.symm_apply_apply]
  · show tmulHom A' M' N' (v (v.symm m)) (u (u.symm n)) = tmulHom A' M' N' m n
    rw [u.apply_symm_apply, v.apply_symm_apply]

end BalancedTensorProduct

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

open DerivedTensor (moduleGerm ringStalk stalkObj)

variable {k : Type u} [Field k] [CharZero k] {X Z Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Z.hom] [Smooth Y.hom] (g : X ⟶ Z) (p : Z ⟶ Y)

omit [Smooth X.hom] in
/-- The composition map of the transfer bimodules, on balanced tensor products of stalks, is
bijective. -/
theorem bijective_transferCompositionStalk (x : X.left) :
    Function.Bijective (transferCompositionStalk g p x) :=
  (bijective_rightStalkMap_transferComposition g p x).comp
    ((transferBimodule g).stalkTensorEquiv x (transferBimodule p).carrier).symm.bijective

/-- The germs along `g` of a section of `D_{Y←Z}`, on an open mapping into its domain. -/
def transferGermsOf {V : Z.left.Opens} {U : X.left.Opens} (h : U ≤ g.left ⁻¹ᵁ V)
    (φ : (formSetting p).operators V) : TransferGerms g p U :=
  moduleGermRestrict g.left.base
    ((transferBimoduleLeft p).leftSheaf (isSheaf_transferBimoduleLeft p)) h
    (moduleToGerms g.left.base
      ((transferBimoduleLeft p).leftSheaf (isSheaf_transferBimoduleLeft p)) le_rfl φ)

omit [Smooth X.hom] in
theorem stalkMap_inverseImageUnit_formGerm {x : X.left} {V : Z.left.Opens} {U : X.left.Opens}
    (h : U ≤ g.left ⁻¹ᵁ V) (hx : x ∈ U) (φ : (formSetting p).operators V) :
    ((transferBimoduleLeft p).inverseImageUnit g.left.base
        (isSheaf_transferBimoduleLeft p)).stalkMap x
        (moduleGerm (transferBimoduleLeft p).carrier V (g.left x) (h hx) φ) =
      (transferGermsBimodule g p).rightGerm U x hx (transferGermsOf g p h φ) :=
  (((transferBimoduleLeft p).inverseImageUnit g.left.base
      (isSheaf_transferBimoduleLeft p)).stalkMap_germ (x := x) (h hx) φ).trans
    ((transferGermsBimodule g p).rightGerm_res (homOfLE h) hx
      (moduleToGerms g.left.base
        ((transferBimoduleLeft p).leftSheaf (isSheaf_transferBimoduleLeft p)) le_rfl φ)).symm

/-- The composite with the germs of one section is the composite with it. -/
theorem formComposite_transferGermsOf {V : Z.left.Opens} {U : X.left.Opens}
    (h : U ≤ g.left ⁻¹ᵁ V) (φ : (formSetting p).operators V) (ψ : (formSetting g).operators U) :
    formComposite g p U (transferGermsOf g p h φ) ψ = composeFormOperators h ψ φ :=
  restrict_formComposite (W₀ := U) (s := transferGermsOf g p h φ)
    ⟨le_rfl, h, fun _ _ => rfl⟩ le_rfl h ψ

/-- The composition map on germs of elementary tensors. -/
theorem stalkMap_formCompositionHom_tensorGerm {x : X.left} {U : X.left.Opens} (hx : x ∈ U)
    (s : TransferGerms g p U) (ψ : (formSetting g).operators U) :
    (formCompositionHom g p).stalkMap x
        ((transferGermsBimodule g p).tensorGerm (transferBimoduleLeft g).carrier U x hx
          ((transferGermsBimodule g p).tmul (M := (transferBimoduleLeft g).carrier) ⟨U, le_rfl⟩
            s ψ)) =
      moduleGerm (transferBimoduleLeft (g ≫ p)).carrier U x hx (formComposite g p U s ψ) :=
  ((formCompositionHom g p).stalkMap_germ (x := x) hx _).trans
    (congrArg (moduleGerm (transferBimoduleLeft (g ≫ p)).carrier U x hx)
      (formCompositionApp_tmul g p ⟨U, le_rfl⟩ s ψ))

/-- The composition map on tensors of germs of sections. -/
theorem stalkMap_formCompositionHom_germ {x : X.left} {V : Z.left.Opens} {U : X.left.Opens}
    (h : U ≤ g.left ⁻¹ᵁ V) (hxV : g.left x ∈ V) (hx : x ∈ U) (φ : (formSetting p).operators V)
    (ψ : (formSetting g).operators U) :
    (formCompositionHom g p).stalkMap x
        (((transferGermsBimodule g p).stalkTensorEquiv x (transferBimoduleLeft g).carrier).symm
          ((transferGermsBimodule g p).stalkTmul
            (((transferBimoduleLeft p).inverseImageUnit g.left.base
              (isSheaf_transferBimoduleLeft p)).stalkMap x
                (moduleGerm (transferBimoduleLeft p).carrier V (g.left x) hxV φ))
            (moduleGerm (transferBimoduleLeft g).carrier U x hx ψ))) =
      moduleGerm (transferBimoduleLeft (g ≫ p)).carrier U x hx (composeFormOperators h ψ φ) := by
  let T := transferGermsBimodule g p
  let M := (transferBimoduleLeft g).carrier
  refine (congrArg (fun a => (formCompositionHom g p).stalkMap x ((T.stalkTensorEquiv x M).symm
    (T.stalkTmul a (moduleGerm M U x hx ψ))))
      (stalkMap_inverseImageUnit_formGerm g p h hx φ)).trans ?_
  refine (congrArg ((formCompositionHom g p).stalkMap x)
    ((AddEquiv.symm_apply_eq _).2 (T.stalkTensorEquiv_germ M U hx ⟨U, le_rfl⟩
      (transferGermsOf g p h φ) ψ).symm)).trans ?_
  refine (stalkMap_formCompositionHom_tensorGerm g p hx (transferGermsOf g p h φ) ψ).trans ?_
  exact congrArg (moduleGerm (transferBimoduleLeft (g ≫ p)).carrier U x hx)
    (formComposite_transferGermsOf g p h φ ψ)

section Frames

variable {nX nY nZ : ℕ} {WX : X.left.Opens} (hWX : IsAffineOpen WX)
  (cX : CoordinateSystem k Γ(X.left, WX) (Fin nX)) (hnX : WX ≤ dimensionLocus X nX)
  {WZ : Z.left.Opens} (hWZ : IsAffineOpen WZ) (cZ : CoordinateSystem k Γ(Z.left, WZ) (Fin nZ))
  (hnZ : WZ ≤ dimensionLocus Z nZ) {WY : Y.left.Opens} (hWY : IsAffineOpen WY)
  (cY : CoordinateSystem k Γ(Y.left, WY) (Fin nY)) (hnY : WY ≤ dimensionLocus Y nY)

/-- **In frames the composite of operators on forms is the composite of operators on
functions.** -/
theorem transferFormEquiv_composeFormOperators {U : X.left.Opens} {V : Z.left.Opens}
    (h : U ≤ g.left ⁻¹ᵁ V) (hU : U ≤ WX) (hUZ : U ≤ g.left ⁻¹ᵁ WZ) (hV : V ≤ WZ)
    (hVY : V ≤ p.left ⁻¹ᵁ WY) (hUY : U ≤ (g ≫ p).left ⁻¹ᵁ WY)
    (ψ : (formSetting g).operators U) (φ : (formSetting p).operators V) :
    transferFormEquiv (g ≫ p) hWX cX hnX hWY cY hnY hU hUY (composeFormOperators h ψ φ) =
      composeOperators h (transferFormEquiv g hWX cX hnX hWZ cZ hnZ hU hUZ ψ)
        (transferFormEquiv p hWZ cZ hnZ hWY cY hnY hV hVY φ) := by
  refine OperatorSetting.operators_ext fun q m => ?_
  have hr : (middleRight (V₀ := V) q).1.2 ≤ p.left ⁻¹ᵁ (q.1.1 ⊓ WY) := fun y hy =>
    ⟨(middleRight (V₀ := V) q).2.2 hy, hVY hy.1⟩
  refine (transferFormEquiv_apply (g ≫ p) hWX cX hnX hWY cY hnY hU hUY _ q m).trans ?_
  refine (congrArg (formCoordEquiv hWX cX hnX (q.2.1.trans hU))
    (composeFormOperators_apply_of_le h ψ φ (OperatorSetting.shrink hUY q)
      (V := (middleRight (V₀ := V) q).1.2) inf_le_left hr (middleLeft h q).2.2 _)).trans ?_
  refine Eq.trans ?_ (transferFormEquiv_apply_of_le g hWX cX hnX hWZ cZ hnZ hU hUZ ψ
    (middleLeft h q) (inf_le_left.trans hV)
    ((transferFormEquiv p hWZ cZ hnZ hWY cY hnY hV hVY φ).1 (middleRight q) m)).symm
  refine congrArg (fun η => formCoordEquiv hWX cX hnX (q.2.1.trans hU) (ψ.1 (middleLeft h q) η)) ?_
  refine Eq.trans ?_ (congrArg (formCoordEquiv hWZ cZ hnZ (inf_le_left.trans hV)).symm
    (transferFormEquiv_apply p hWZ cZ hnZ hWY cY hnY hV hVY φ (middleRight q) m)).symm
  exact ((formCoordEquiv hWZ cZ hnZ (inf_le_left.trans hV)).symm_apply_apply _).symm

/-- On germs of sections the composition map is, in frames, the composite of operators on
functions. -/
theorem stalk_formComposition_tmul {x : X.left} (hxX : x ∈ WX) (hxZ : g.left x ∈ WZ)
    (hxY : p.left (g.left x) ∈ WY) {V : Z.left.Opens} (hVA : V ≤ WZ ⊓ p.left ⁻¹ᵁ WY)
    {U : X.left.Opens} (hUA : U ≤ WX ⊓ g.left ⁻¹ᵁ V) (hxV : g.left x ∈ V) (hx : x ∈ U)
    (φ : (formSetting p).operators V) (ψ : (formSetting g).operators U) :
    formStalkEquiv (g ≫ p) hWX cX hnX hWY cY hnY hxX hxY
        ((formCompositionHom g p).stalkMap x
          (((transferGermsBimodule g p).stalkTensorEquiv x (transferBimoduleLeft g).carrier).symm
            ((transferGermsBimodule g p).stalkTmul
              (((transferBimoduleLeft p).inverseImageUnit g.left.base
                (isSheaf_transferBimoduleLeft p)).stalkMap x
                  (moduleGerm (transferBimoduleLeft p).carrier V (g.left x) hxV φ))
              (moduleGerm (transferBimoduleLeft g).carrier U x hx ψ)))) =
      transferCompositionStalk g p x ((transferBimodule g).stalkTmul
        (formStalkEquiv g hWX cX hnX hWZ cZ hnZ hxX hxZ
          (moduleGerm (transferBimoduleLeft g).carrier U x hx ψ))
        (formStalkEquiv p hWZ cZ hnZ hWY cY hnY hxZ hxY
          (moduleGerm (transferBimoduleLeft p).carrier V (g.left x) hxV φ))) := by
  have hU : U ≤ WX := hUA.trans inf_le_left
  have hle : U ≤ g.left ⁻¹ᵁ V := hUA.trans inf_le_right
  have hV : V ≤ WZ := hVA.trans inf_le_left
  have hVY : V ≤ p.left ⁻¹ᵁ WY := hVA.trans inf_le_right
  have hUZ : U ≤ g.left ⁻¹ᵁ WZ := fun y hy => hV (hle hy)
  have hUY : U ≤ (g ≫ p).left ⁻¹ᵁ WY := fun y hy => hVY (hle hy)
  refine (congrArg (formStalkEquiv (g ≫ p) hWX cX hnX hWY cY hnY hxX hxY)
    (stalkMap_formCompositionHom_germ g p hle hxV hx φ ψ)).trans ?_
  refine (formStalkEquiv_germ (g ≫ p) hWX cX hnX hWY cY hnY hxX hxY hU hUY hx
    (composeFormOperators hle ψ φ)).trans ?_
  refine (congrArg (transferGerm (g ≫ p) hx) (transferFormEquiv_composeFormOperators g p hWX cX hnX
    hWZ cZ hnZ hWY cY hnY hle hU hUZ hV hVY hUY ψ φ)).trans ?_
  refine (transferCompositionStalk_tmul g p hx hle
    (transferFormEquiv g hWX cX hnX hWZ cZ hnZ hU hUZ ψ)
    (transferFormEquiv p hWZ cZ hnZ hWY cY hnY hV hVY φ)).symm.trans ?_
  refine congrArg (transferCompositionStalk g p x) ?_
  exact congrArg₂ (fun a b => (transferBimodule g).stalkTmul
    (N := stalkObj (transferBimodule p).carrier (g.left x)) a b)
    (formStalkEquiv_germ g hWX cX hnX hWZ cZ hnZ hxX hxZ hU hUZ hx ψ).symm
    (formStalkEquiv_germ p hWZ cZ hnZ hWY cY hnY hxZ hxY hV hVY hxV φ).symm

include hWX cX hnX hWZ cZ hnZ hWY cY hnY in
/-- The composition map is bijective on stalks at a point of the charts. -/
theorem bijective_stalkMap_formCompositionHom_of_chart {x : X.left} (hxX : x ∈ WX)
    (hxZ : g.left x ∈ WZ) (hxY : p.left (g.left x) ∈ WY) :
    Function.Bijective ((formCompositionHom g p).stalkMap x) := by
  let T := transferGermsBimodule g p
  let M := (transferBimoduleLeft g).carrier
  let eu := AddEquiv.ofBijective _ (RelativeBimodule.bijective_stalkMap_inverseImageUnit
    g.left.base (transferBimoduleLeft p) (isSheaf_transferBimoduleLeft p) x)
  let ep := formStalkEquiv p hWZ cZ hnZ hWY cY hnY hxZ hxY
  let eg := formStalkEquiv g hWX cX hnX hWZ cZ hnZ hxX hxZ
  let egp := formStalkEquiv (g ≫ p) hWX cX hnX hWY cY hnY hxX hxY
  let um : T.RightStalk (x := x) ≃+ TransferStalk p (g.left x) := eu.symm.trans ep
  let vn : stalkObj M ((𝟙 X.left.toTopCat : X.left.toTopCat ⟶ X.left.toTopCat) x) ≃+
      (transferBimodule g).RightStalk x := eg
  let ι := inverseImageStalkEquiv g.left.base (differentialOperatorSheaf Z).obj x
  let τ := (stalkFrame Z hWZ cZ hxZ).transposeEquiv
  let σ : ringStalk (inverseImageRing g.left.base (differentialOperatorSheaf Z).obj).obj
      ((𝟙 X.left.toTopCat : X.left.toTopCat ⟶ X.left.toTopCat) x) →+*
      (OperatorStalk Z (g.left x))ᵐᵒᵖ := τ.toRingHom.comp ι.toRingHom
  have hu : ∀ a m, um (MulOpposite.op a • m) = (σ a).unop • um m := fun a m => by
    have h₁ : eu (RelativeBimodule.pointAct (transferBimoduleLeft p) (g.left x) (ι a) (eu.symm m)) =
        MulOpposite.op a • m := by
      refine ((RelativeBimodule.SquareHom.stalkMap_smul ((transferBimoduleLeft p).inverseImageUnit
        g.left.base (isSheaf_transferBimoduleLeft p)) (x := x) (ι a) (eu.symm m)).trans ?_)
      refine congrArg₂ (fun (b : ringStalk (inverseImageRing g.left.base
          (differentialOperatorSheaf Z).obj).obj
            ((𝟙 X.left.toTopCat : X.left.toTopCat ⟶ X.left.toTopCat) x))
        (s : T.RightStalk (x := x)) => MulOpposite.op b • s) ?_ (eu.apply_symm_apply m)
      exact (RelativeBimodule.scalarStalk_inverseImageRingHom g.left.base x (ι a)).trans
        (ι.symm_apply_apply a)
    refine (congrArg ep (eu.symm_apply_eq.2 h₁.symm)).trans ?_
    exact formStalkEquiv_pointAct p hWZ cZ hnZ hWY cY hnY hxZ hxY (ι a) (eu.symm m)
  have hv : ∀ a n, vn (a • n) = σ a • vn n := fun a n => by
    have e : a = ι.symm (ι a) := (ι.symm_apply_apply a).symm
    refine (congrArg (fun b => vn (b • n)) e).trans ?_
    exact formStalkEquiv_smul g hWX cX hnX hWZ cZ hnZ hxX hxZ (ι a) n
  have hσ : Function.Surjective σ := τ.surjective.comp ι.surjective
  have h₀ := BalancedTensorProduct.exists_bijective_of_antilinear hσ um vn hu hv
  obtain ⟨F, hF, hFt⟩ := h₀
  let E := T.stalkTensorEquiv x M
  have key : (egp.toAddMonoidHom.comp ((formCompositionHom g p).stalkMap x)).comp
      E.symm.toAddMonoidHom = (transferCompositionStalk g p x).comp F :=
    T.stalkTensor_ext fun t n => by
      obtain ⟨s, rfl⟩ := eu.surjective t
      have h₁ := exists_formGerm_eq p (show g.left x ∈ WZ ⊓ p.left ⁻¹ᵁ WY from ⟨hxZ, hxY⟩) s
      obtain ⟨V, hVA, hxV, φ, rfl⟩ := h₁
      have h₂ := exists_formGerm_eq g (show x ∈ WX ⊓ g.left ⁻¹ᵁ V from ⟨hxX, hxV⟩) n
      obtain ⟨U, hUA, hx, ψ, rfl⟩ := h₂
      refine (stalk_formComposition_tmul g p hWX cX hnX hWZ cZ hnZ hWY cY hnY hxX hxZ hxY
        hVA hUA hxV hx φ ψ).trans ?_
      refine congrArg (transferCompositionStalk g p x) ((hFt _ _).trans ?_).symm
      exact congrArg (fun a => BalancedTensorProduct.tmul _ (vn _) (ep a))
        (eu.symm_apply_apply _)
  have hb : Function.Bijective
      ((egp.toAddMonoidHom.comp ((formCompositionHom g p).stalkMap x)).comp
        E.symm.toAddMonoidHom) := by
    rw [key]
    exact (bijective_transferCompositionStalk g p x).comp hF
  exact (Function.Bijective.of_comp_iff' egp.bijective _).1
    ((Function.Bijective.of_comp_iff _ E.symm.bijective).1 hb)

end Frames

/-- **The composition map `g⁻¹D_{Y←Z} ⊗ D_{Z←X} ⟶ D_{Y←X}` is bijective on stalks.** -/
theorem bijective_stalkMap_formCompositionHom (x : X.left) :
    Function.Bijective ((formCompositionHom g p).stalkMap x) := by
  have hX := exists_isAffineOpen_coordinateSystem (X := X) x
  have hZ := exists_isAffineOpen_coordinateSystem (X := Z) (g.left x)
  have hY := exists_isAffineOpen_coordinateSystem (X := Y) (p.left (g.left x))
  obtain ⟨WX, hxX, hWX, nX, ⟨cX⟩⟩ := hX
  obtain ⟨WZ, hxZ, hWZ, nZ, ⟨cZ⟩⟩ := hZ
  obtain ⟨WY, hxY, hWY, nY, ⟨cY⟩⟩ := hY
  have := smooth_sections hWX
  have := smooth_sections hWZ
  have := smooth_sections hWY
  exact bijective_stalkMap_formCompositionHom_of_chart g p hWX cX
    (le_dimensionLocus_of_coordinateSystem hWX cX) hWZ cZ
    (le_dimensionLocus_of_coordinateSystem hWZ cZ) hWY cY
    (le_dimensionLocus_of_coordinateSystem hWY cY) hxX hxZ hxY

end ClassicalLanglands
