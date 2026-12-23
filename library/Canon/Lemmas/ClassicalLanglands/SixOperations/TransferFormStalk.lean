import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferFormCoefficients
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferFormLinear
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferStalkInduced

/-!
# The stalks of the left transfer bimodule in frames

Let `f : X ⟶ Y` and let `x` be a point of a chart of `X` whose image lies in a chart of `Y`. In
the frames of top forms the stalk of `D_{Y←X}` at `x` is the stalk of `D_{X→Y}`, the operators of
`Y` and of `X` acting through the transpositions of the stalks of `D_Y` and `D_X`. To compare two
actions of a stalk of differential operators it is enough to compare them on the operators on one
affine chart.

## Main results

* `DifferentialFrame.IsFrameLocalization.intertwines`
* `ClassicalLanglands.formStalkEquiv`, with `ClassicalLanglands.formStalkEquiv_smul` and
  `ClassicalLanglands.formStalkEquiv_pointAct`.
-/

noncomputable section

universe u v w

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry

namespace DifferentialFrame.IsFrameLocalization

open DifferentialFrame

variable {R R' : Type u} {D D' : Type v} [CommRing R] [CommRing R'] [Ring D] [Ring D'] {n : ℕ}
  {S : Submonoid R} [Algebra R R'] {Φ : DifferentialFrame R D n}
  {Ψ : DifferentialFrame R' D' n} {ψ : D →+* D'}

/-- A map of frames takes monomials to monomials. -/
theorem map_opMonomial (h : IsFrameLocalization S Φ Ψ ψ) (α : Fin n →₀ ℕ) :
    ψ (Φ.opMonomial α) = Ψ.opMonomial α := by
  have e := h.map_nf (MvPolynomial.monomial α 1)
  rwa [MvPolynomial.map_monomial, nf_monomial, nf_monomial, map_one, map_one, one_mul, map_one,
    one_mul] at e

/-- A map of frames commutes with the transpositions. -/
theorem map_transposeEquiv (h : IsFrameLocalization S Φ Ψ ψ) (P : D) :
    ψ (Φ.transposeEquiv P).unop = (Ψ.transposeEquiv (ψ P)).unop := by
  induction P using Φ.operator_induction with
  | add P Q hP hQ => simp only [map_add, MulOpposite.unop_add, hP, hQ]
  | mono a m =>
    simp only [map_mul, MulOpposite.unop_mul, transposeEquiv_coeff,
      DerivedGeometry.DifferentialFrame.transposeEquiv_opMonomial, MulOpposite.unop_op,
      map_zsmul, h.map_coeff, h.map_opMonomial]

/-- A map intertwines two actions of a localised frame if it intertwines those of the frame. -/
theorem intertwines (h : IsFrameLocalization S Φ Ψ ψ) {M N : Type*} [AddCommGroup M]
    [AddCommGroup N] (ρ : D' →+* AddMonoid.End M) (σ : D' →+* AddMonoid.End N) (e : M →+ N)
    (he : ∀ P m, e (ρ (ψ P) m) = σ (ψ P) (e m)) (P : D') (m : M) :
    e (ρ P m) = σ P (e m) := by
  have := h.isLocalization
  induction P using Ψ.operator_induction generalizing m with
  | add P Q hP hQ =>
    rw [map_add, map_add]
    exact (map_add e (ρ P m) (ρ Q m)).trans (congrArg₂ (· + ·) (hP m) (hQ m))
  | mono b α =>
    have hm : ∀ m, e (ρ (Ψ.opMonomial α) m) = σ (Ψ.opMonomial α) (e m) := fun m => by
      rw [← h.map_opMonomial]
      exact he _ m
    have hc : ∀ m, e (ρ (Ψ.coeff b) m) = σ (Ψ.coeff b) (e m) := fun m => by
      obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj S b
      obtain ⟨v, hv⟩ := (IsLocalization.map_units R' s).map Ψ.coeff
      have hv' : (v : D') = ψ (Φ.coeff s) := hv.trans (h.map_coeff s).symm
      have hs' : Ψ.coeff b * v = ψ (Φ.coeff a) := by
        rw [hv, ← map_mul, hs, h.map_coeff]
      obtain ⟨m, rfl⟩ : ∃ m', ρ v m' = m := ⟨ρ ↑v⁻¹ m, by
        change (ρ v * ρ ↑v⁻¹) m = m
        rw [← map_mul, v.mul_inv, map_one]
        rfl⟩
      change e ((ρ (Ψ.coeff b) * ρ v) m) = _
      rw [← map_mul, hs', he, show e (ρ v m) = σ v (e m) by rw [hv']; exact he _ m, ← hs',
        map_mul]
      rfl
    rw [map_mul, map_mul]
    exact (hc _).trans (congrArg (σ (Ψ.coeff b)) (hm m))

end DifferentialFrame.IsFrameLocalization

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

open DerivedTensor (moduleGerm stalkDesc)

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] (f : X ⟶ Y) {nX nY : ℕ} {WX : X.left.Opens}
  (hWX : IsAffineOpen WX) (cX : CoordinateSystem k Γ(X.left, WX) (Fin nX))
  (hnX : WX ≤ dimensionLocus X nX) {WY : Y.left.Opens} (hWY : IsAffineOpen WY)
  (cY : CoordinateSystem k Γ(Y.left, WY) (Fin nY)) (hnY : WY ≤ dimensionLocus Y nY)

/-- The stalk of `D_{Y←X}` at a point. -/
abbrev FormStalk (x : X.left) : Type u :=
  DerivedTensor.stalkObj (transferBimoduleLeft f).carrier x

/-- The germ at a point of a section of `D_{Y←X}`, read in the frames. -/
def formFrameGerm {x : X.left} (hxX : x ∈ WX) (hxY : f.left x ∈ WY) (U : X.left.Opens)
    (hx : x ∈ U) : (formSetting f).operators U →+ TransferStalk f x :=
  (transferGerm f (W := U ⊓ (WX ⊓ f.left ⁻¹ᵁ WY)) ⟨hx, hxX, hxY⟩).comp
    ((transferFormEquiv f hWX cX hnX hWY cY hnY (U := U ⊓ (WX ⊓ f.left ⁻¹ᵁ WY))
        (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right)).toAddMonoidHom.comp
      ((formSetting f).restrict inf_le_left))

/-- On an open inside both charts the germ is that of the section read in the frames. -/
theorem formFrameGerm_of_le {x : X.left} (hxX : x ∈ WX) (hxY : f.left x ∈ WY) {U : X.left.Opens}
    (hU : U ≤ WX) (hUY : U ≤ f.left ⁻¹ᵁ WY) (hx : x ∈ U) (φ : (formSetting f).operators U) :
    formFrameGerm f hWX cX hnX hWY cY hnY hxX hxY U hx φ =
      transferGerm f hx (transferFormEquiv f hWX cX hnX hWY cY hnY hU hUY φ) := by
  refine (congrArg (transferGerm f _) (transferFormEquiv_restrict f hWX cX hnX hWY cY hnY hU hUY
    (inf_le_left : U ⊓ (WX ⊓ f.left ⁻¹ᵁ WY) ≤ U) φ).symm).trans ?_
  exact transferGerm_restrict f _ _ _

theorem formFrameGerm_restrict {x : X.left} (hxX : x ∈ WX) (hxY : f.left x ∈ WY)
    {U U' : X.left.Opens} (h : U' ≤ U) (hx : x ∈ U') (φ : (formSetting f).operators U) :
    formFrameGerm f hWX cX hnX hWY cY hnY hxX hxY U' hx ((formSetting f).restrict h φ) =
      formFrameGerm f hWX cX hnX hWY cY hnY hxX hxY U (h hx) φ := by
  have hx' : x ∈ U' ⊓ (WX ⊓ f.left ⁻¹ᵁ WY) := ⟨hx, hxX, hxY⟩
  refine Eq.trans ?_ (transferGerm_restrict f (inf_le_inf_right _ h) hx'
    (transferFormEquiv f hWX cX hnX hWY cY hnY (inf_le_right.trans inf_le_left)
      (inf_le_right.trans inf_le_right) ((formSetting f).restrict inf_le_left φ)))
  exact congrArg (transferGerm f hx')
    (transferFormEquiv_restrict f hWX cX hnX hWY cY hnY _ _ (inf_le_inf_right _ h)
      ((formSetting f).restrict inf_le_left φ)).symm

/-- The stalk of `D_{Y←X}` read in the frames, additively. -/
def formStalkHom {x : X.left} (hxX : x ∈ WX) (hxY : f.left x ∈ WY) :
    FormStalk f x →+ TransferStalk f x :=
  stalkDesc (P := (transferBimoduleLeft f).carrier.presheaf)
    (formFrameGerm f hWX cX hnX hWY cY hnY hxX hxY)
    fun _ _ _ hx' h φ => formFrameGerm_restrict f hWX cX hnX hWY cY hnY hxX hxY h hx' φ

theorem formStalkHom_germ {x : X.left} (hxX : x ∈ WX) (hxY : f.left x ∈ WY) {U : X.left.Opens}
    (hU : U ≤ WX) (hUY : U ≤ f.left ⁻¹ᵁ WY) (hx : x ∈ U) (φ : (formSetting f).operators U) :
    formStalkHom f hWX cX hnX hWY cY hnY hxX hxY
        (moduleGerm (transferBimoduleLeft f).carrier U x hx φ) =
      transferGerm f hx (transferFormEquiv f hWX cX hnX hWY cY hnY hU hUY φ) :=
  (DerivedTensor.stalkDesc_germ (P := (transferBimoduleLeft f).carrier.presheaf) _ _ U hx φ).trans
    (formFrameGerm_of_le f hWX cX hnX hWY cY hnY hxX hxY hU hUY hx φ)

/-- Germs of `D_{Y←X}` are germs of sections over opens inside a given one. -/
theorem exists_formGerm_eq {x : X.left} {A : X.left.Opens} (hxA : x ∈ A) (t : FormStalk f x) :
    ∃ (U : X.left.Opens) (_ : U ≤ A) (hx : x ∈ U) (φ : (formSetting f).operators U),
      moduleGerm (transferBimoduleLeft f).carrier U x hx φ = t := by
  have h₀ := DerivedTensor.exists_moduleGerm_eq t
  obtain ⟨U, hx, φ, rfl⟩ := h₀
  exact ⟨U ⊓ A, inf_le_right, ⟨hx, hxA⟩, (formSetting f).restrict inf_le_left φ,
    DerivedTensor.moduleGerm_res (M := (transferBimoduleLeft f).carrier)
      (inf_le_left : U ⊓ A ≤ U) ⟨hx, hxA⟩ φ⟩

theorem bijective_formStalkHom {x : X.left} (hxX : x ∈ WX) (hxY : f.left x ∈ WY) :
    Function.Bijective (formStalkHom f hWX cX hnX hWY cY hnY hxX hxY) := by
  have hA : x ∈ WX ⊓ f.left ⁻¹ᵁ WY := ⟨hxX, hxY⟩
  refine ⟨(injective_iff_map_eq_zero _).2 fun t ht => ?_, fun t => ?_⟩
  · have h₀ := exists_formGerm_eq f hA t
    obtain ⟨U, hUA, hx, φ, rfl⟩ := h₀
    have h₁ := exists_transferRestrict_eq_zero f hx ((formStalkHom_germ f hWX cX hnX hWY cY hnY
      hxX hxY (hUA.trans inf_le_left) (hUA.trans inf_le_right) hx φ).symm.trans ht)
    obtain ⟨W, hW, hxW, hW0⟩ := h₁
    have e : (formSetting f).restrict hW φ = 0 :=
      (transferFormEquiv f hWX cX hnX hWY cY hnY (hW.trans (hUA.trans inf_le_left))
        (hW.trans (hUA.trans inf_le_right))).map_eq_zero_iff.1
        ((transferFormEquiv_restrict f hWX cX hnX hWY cY hnY _ _ hW φ).symm.trans hW0)
    refine (DerivedTensor.moduleGerm_res (M := (transferBimoduleLeft f).carrier) hW hxW
      φ).symm.trans ?_
    exact (congrArg (moduleGerm (transferBimoduleLeft f).carrier W x hxW) e).trans (map_zero _)
  · have h₀ := exists_transferGerm_eq f t
    obtain ⟨U, hx, ψ, rfl⟩ := h₀
    have hU : U ⊓ (WX ⊓ f.left ⁻¹ᵁ WY) ≤ U := inf_le_left
    let E := transferFormEquiv f hWX cX hnX hWY cY hnY (U := U ⊓ (WX ⊓ f.left ⁻¹ᵁ WY))
      (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right)
    refine ⟨moduleGerm (transferBimoduleLeft f).carrier _ x (show x ∈ U ⊓ (WX ⊓ f.left ⁻¹ᵁ WY)
      from ⟨hx, hA⟩) (E.symm ((functionSetting f).restrict hU ψ)), ?_⟩
    refine (formStalkHom_germ f hWX cX hnX hWY cY hnY hxX hxY
      (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right) ⟨hx, hA⟩ _).trans ?_
    exact (congrArg (transferGerm f _) (E.apply_symm_apply _)).trans (transferGerm_restrict f _ _ _)

/-- **In frames the stalk of `D_{Y←X}` is that of `D_{X→Y}`.** -/
def formStalkEquiv {x : X.left} (hxX : x ∈ WX) (hxY : f.left x ∈ WY) :
    FormStalk f x ≃+ TransferStalk f x :=
  AddEquiv.ofBijective _ (bijective_formStalkHom f hWX cX hnX hWY cY hnY hxX hxY)

theorem formStalkEquiv_germ {x : X.left} (hxX : x ∈ WX) (hxY : f.left x ∈ WY) {U : X.left.Opens}
    (hU : U ≤ WX) (hUY : U ≤ f.left ⁻¹ᵁ WY) (hx : x ∈ U) (φ : (formSetting f).operators U) :
    formStalkEquiv f hWX cX hnX hWY cY hnY hxX hxY
        (moduleGerm (transferBimoduleLeft f).carrier U x hx φ) =
      transferGerm f hx (transferFormEquiv f hWX cX hnX hWY cY hnY hU hUY φ) :=
  formStalkHom_germ f hWX cX hnX hWY cY hnY hxX hxY hU hUY hx φ

/-- **An operator of `Y` acts through its transpose, from the right.** -/
theorem formStalkEquiv_smul {x : X.left} (hxX : x ∈ WX) (hxY : f.left x ∈ WY)
    (P : OperatorStalk Y (f.left x)) (t : FormStalk f x) :
    formStalkEquiv f hWX cX hnX hWY cY hnY hxX hxY
        ((inverseImageStalkEquiv f.left.base (differentialOperatorSheaf Y).obj x).symm P • t) =
      transferStalkRight f x ((stalkFrame Y hWY cY hxY).transposeEquiv P).unop
        (formStalkEquiv f hWX cX hnX hWY cY hnY hxX hxY t) := by
  let e := formStalkEquiv f hWX cX hnX hWY cY hnY hxX hxY
  let ρ := (Module.toAddMonoidEnd (DerivedTensor.ringStalk
      (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj).obj x) (FormStalk f x)).comp
    (inverseImageStalkEquiv f.left.base (differentialOperatorSheaf Y).obj x).symm.toRingHom
  let σ := (Module.toAddMonoidEnd (OperatorStalk Y (f.left x))ᵐᵒᵖ
    ((transferBimodule f).RightStalk x)).comp
      (stalkFrame Y hWY cY hxY).transposeEquiv.toRingHom
  let := stalkAlgebra Y hxY
  have h := isFrameLocalization_operatorGerm Y hWY cY hxY
  refine h.intertwines ρ σ e.toAddMonoidHom (fun Q t => ?_) P t
  have h₀ := exists_formGerm_eq f (show x ∈ WX ⊓ f.left ⁻¹ᵁ WY from ⟨hxX, hxY⟩) t
  obtain ⟨U, hUA, hx, φ, rfl⟩ := h₀
  have hU := hUA.trans inf_le_left
  have hUY := hUA.trans inf_le_right
  refine (congrArg e ((formRelativeAction f).germ_act x hUY hx Q φ).symm).trans ?_
  refine (formStalkEquiv_germ f hWX cX hnX hWY cY hnY hxX hxY hU hUY hx _).trans ?_
  refine (congrArg (transferGerm f hx)
    (transferFormEquiv_formPrecompose f hWX cX hnX hWY cY hnY hU hUY Q φ)).trans ?_
  refine (transferStalkRight_germ f hxY _ hUY hx _).symm.trans ?_
  exact congrArg₂ (fun a b => transferStalkRight f x a b)
    (h.map_transposeEquiv Q)
    (formStalkEquiv_germ f hWX cX hnX hWY cY hnY hxX hxY hU hUY hx φ).symm

/-- **An operator of `X` acting from the right acts through its transpose, from the left.** -/
theorem formStalkEquiv_pointAct {x : X.left} (hxX : x ∈ WX) (hxY : f.left x ∈ WY)
    (Q : OperatorStalk X x) (t : FormStalk f x) :
    formStalkEquiv f hWX cX hnX hWY cY hnY hxX hxY
        (RelativeBimodule.pointAct (transferBimoduleLeft f) x Q t) =
      ((stalkFrame X hWX cX hxX).transposeEquiv Q).unop •
        formStalkEquiv f hWX cX hnX hWY cY hnY hxX hxY t := by
  let e := formStalkEquiv f hWX cX hnX hWY cY hnY hxX hxY
  let τ := (stalkFrame X hWX cX hxX).transposeEquiv
  let := stalkAlgebra X hxX
  have hloc := isFrameLocalization_operatorGerm X hWX cX hxX
  let ρ : OperatorStalk X x →+* AddMonoid.End (FormStalk f x) :=
    (Module.toAddMonoidEnd (DerivedTensor.ringStalk (differentialOperatorSheaf X).obj
        ((𝟙 X.left.toTopCat : X.left.toTopCat ⟶ X.left.toTopCat) x))ᵐᵒᵖ
      ((transferBimoduleLeft f).RightStalk (x := x))).comp τ.toRingHom
  let σ := Module.toAddMonoidEnd (OperatorStalk X x) (TransferStalk f x)
  suffices h : ∀ P t, e.toAddMonoidHom (ρ P t) = σ P (e t) by
    refine Eq.trans ?_ (h (τ Q).unop t)
    exact congrArg (fun R => e (RelativeBimodule.pointAct (transferBimoduleLeft f) x R t))
      (DifferentialFrame.transposeEquiv_unop_transposeEquiv _ Q).symm
  refine hloc.intertwines ρ σ e.toAddMonoidHom fun P t => ?_
  have h₀ := exists_formGerm_eq f (show x ∈ WX ⊓ f.left ⁻¹ᵁ WY from ⟨hxX, hxY⟩) t
  obtain ⟨U, hUA, hx, φ, rfl⟩ := h₀
  have hU := hUA.trans inf_le_left
  have hUY := hUA.trans inf_le_right
  let R := ((differentialFrameOn X hWX cX).transposeEquiv P).unop
  have eR : (τ (operatorGerm X x hxX P)).unop = operatorGerm X x hxX R :=
    (hloc.map_transposeEquiv P).symm
  refine (congrArg (fun S => e (RelativeBimodule.pointAct (transferBimoduleLeft f) x S
    (moduleGerm (transferBimoduleLeft f).carrier U x hx φ))) eR).trans ?_
  refine (congrArg e (RelativeBimodule.pointAct_germ (transferBimoduleLeft f) (y := x) (V := WX)
    hU hx R φ)).trans ?_
  refine (formStalkEquiv_germ f hWX cX hnX hWY cY hnY hxX hxY hU hUY hx _).trans ?_
  refine (congrArg (fun ψ => transferGerm f hx (transferFormEquiv f hWX cX hnX hWY cY hnY hU hUY
    ψ)) (transferBimoduleLeft_act_eq (p := f) hU R φ)).trans ?_
  refine (congrArg (transferGerm f hx)
    (transferFormEquiv_formPostcompose f hWX cX hnX hWY cY hnY hU hUY R φ)).trans ?_
  refine (transferGerm_smul f hx _ _).trans ?_
  refine congrArg₂ (fun (a : OperatorStalk X x) (b : TransferStalk f x) => a • b) ?_
    (formStalkEquiv_germ f hWX cX hnX hWY cY hnY hxX hxY hU hUY hx φ).symm
  refine (operatorGerm_restrict X x hxX hU hx _).trans (congrArg (operatorGerm X x hxX) ?_)
  exact DifferentialFrame.transposeEquiv_unop_transposeEquiv _ P

end ClassicalLanglands
