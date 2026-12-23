/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferSections
import Canon.Lemmas.ClassicalLanglands.TopForm.FrameEquiv

/-!
# The left transfer bimodule in frames of top forms

Semilinear maps on the opens inside a fixed open of the target and of the source carry
differential operators `f⁻¹M → N` to differential operators `f⁻¹M' → N'`.  In charts of `Y` and
`X` top forms are functions, so on an open `U` of the chart of `X` mapping into the chart of `Y`
the operators `f⁻¹ω_Y → ω_X` are the operators `f⁻¹O_Y → O_X`, the two actions through transposes
becoming composition with the transpositions of the frames.

## Main results

* `ClassicalLanglands.transferFormEquiv`: the identification with `f⁻¹O_Y → O_X`.
* `ClassicalLanglands.transferFormEquiv_formPrecompose`: the action of `D_Y`.
* `ClassicalLanglands.transferFormEquiv_formPostcompose`: the action of `D_X`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace DerivedGeometry

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

/-- Composing on both sides with maps semilinear along `ρ` does not raise the order. -/
lemma IsOrderLE.conj {k A A' M M' N N' : Type*} [CommRing k] [CommRing A] [Algebra k A]
    [CommRing A'] [Algebra k A'] [AddCommGroup M] [Module k M] [AddCommGroup M'] [Module k M']
    [AddCommGroup N] [Module k N] [AddCommGroup N'] [Module k N'] {qM : A →ₐ[k] Module.End k M}
    {qN : A →ₐ[k] Module.End k N} {qM' : A' →ₐ[k] Module.End k M'}
    {qN' : A' →ₐ[k] Module.End k N'} (ρ : A' → A) (a : M' →ₗ[k] M) (b : N →ₗ[k] N')
    (ha : ∀ r m, a (qM' r m) = qM (ρ r) (a m)) (hb : ∀ r x, b (qN (ρ r) x) = qN' r (b x))
    {n : ℕ} {φ : M →ₗ[k] N} (hφ : IsOrderLE qM qN n φ) : IsOrderLE qM' qN' n (b ∘ₗ φ ∘ₗ a) := by
  induction n generalizing φ with
  | zero =>
    refine isOrderLE_zero_iff.2 fun r m => ?_
    simp only [LinearMap.comp_apply, ha, isOrderLE_zero_iff.1 hφ, hb]
  | succ n ih =>
    refine isOrderLE_succ_iff.2 fun r => ?_
    rw [show (b ∘ₗ φ ∘ₗ a) ∘ₗ qM' r - qN' r ∘ₗ b ∘ₗ φ ∘ₗ a =
        b ∘ₗ (φ ∘ₗ qM (ρ r) - qN (ρ r) ∘ₗ φ) ∘ₗ a from
      LinearMap.ext fun m => by simp [ha, hb]]
    exact ih (isOrderLE_succ_iff.1 hφ (ρ r))

namespace OperatorSetting

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {k : Type u} [CommRing k] (S S' : OperatorSetting f k)

/-- Maps of the modules of one setting to those of another on the opens inside `V₀` and `U`,
semilinear and commuting with restriction. -/
structure Comparison (U : Opens X) (V₀ : Opens Y) where
  /-- The algebras of the second setting as those of the first. -/
  ρ (V : Opens Y) : S'.A V → S.A V
  /-- The maps on the target. -/
  a (V : {V : Opens Y // V ≤ V₀}) : S'.M V.1 →ₗ[k] S.M V.1
  /-- The maps on the source. -/
  b (U' : {U' : Opens X // U' ≤ U}) : S.N U'.1 →ₗ[k] S'.N U'.1
  a_res (V V' : {V : Opens Y // V ≤ V₀}) (h : V'.1 ≤ V.1) (m : S'.M V.1) :
    S.resM h (a V m) = a V' (S'.resM h m)
  a_smul (V : {V : Opens Y // V ≤ V₀}) (r : S'.A V.1) (m : S'.M V.1) :
    a V (S'.qM V.1 r m) = S.qM V.1 (ρ V.1 r) (a V m)
  b_res (U' U'' : {U' : Opens X // U' ≤ U}) (h : U''.1 ≤ U'.1) (x : S.N U'.1) :
    S'.resN h (b U' x) = b U'' (S.resN h x)
  b_smul {V : Opens Y} (U' : {U' : Opens X // U' ≤ U}) (h : U'.1 ≤ (Opens.map f).obj V)
    (r : S'.A V) (x : S.N U'.1) : b U' (S.qN h (ρ V r) x) = S'.qN h r (b U' x)

variable {S S'} {U : Opens X} {V₀ : Opens Y} (h₀ : U ≤ (Opens.map f).obj V₀)
  (hres : ∀ {V V' V'' : Opens Y} (h : V' ≤ V) (h' : V'' ≤ V') (m : S'.M V),
    S'.resM h' (S'.resM h m) = S'.resM (h'.trans h) m)

/-- Differential operators composed with a comparison on both sides. -/
def conjugate (E : Comparison S S' U V₀) : S.operators U →+ S'.operators U :=
  AddMonoidHom.mk' (fun φ =>
    ⟨fun p => E.b ⟨p.1.2, p.2.1⟩ ∘ₗ φ.1 (shrink h₀ p) ∘ₗ
        E.a ⟨p.1.1 ⊓ V₀, inf_le_right⟩ ∘ₗ S'.resM inf_le_left,
      fun p q hV hU m => by
        simp only [LinearMap.comp_apply]
        rw [E.b_res ⟨p.1.2, p.2.1⟩ ⟨q.1.2, q.2.1⟩ hU,
          φ.2.1 (shrink h₀ p) (shrink h₀ q) (inf_le_inf_right _ hV) hU,
          E.a_res ⟨p.1.1 ⊓ V₀, inf_le_right⟩ ⟨q.1.1 ⊓ V₀, inf_le_right⟩ (inf_le_inf_right _ hV),
          hres, hres],
      fun x hx => by
        obtain ⟨W, hW, n, hn⟩ := φ.2.2 x hx
        refine ⟨W, hW, n, fun p hp => ?_⟩
        have h := IsOrderLE.comp_restriction (qM := S'.qM p.1.1) (qN := S'.qN p.2.2)
          (S'.resM (inf_le_left : p.1.1 ⊓ V₀ ≤ p.1.1)) (S'.resA inf_le_left)
          (S'.resM_smul inf_le_left)
          (fun r => S'.qN_res (le_inf p.2.2 (p.2.1.trans h₀)) inf_le_left r)
          (IsOrderLE.conj (E.ρ _) (E.a ⟨p.1.1 ⊓ V₀, inf_le_right⟩) (E.b ⟨p.1.2, p.2.1⟩)
            (E.a_smul _) (E.b_smul _ _) (hn (shrink h₀ p) hp))
        exact h⟩)
    fun φ ψ => operators_ext fun p m => map_add (E.b ⟨p.1.2, p.2.1⟩) _ _

variable (hresN : ∀ {U : Opens X} (n : S.N U), S.resN le_rfl n = n)
  (E : Comparison S S' U V₀)

include hresN in
/-- The composite, on sections over an open inside `V₀`. -/
lemma conjugate_apply_of_le (φ : S.operators U) (p : OperatorIndex f U) (hp : p.1.1 ≤ V₀)
    (m : S'.M p.1.1) :
    (conjugate h₀ hres E φ).1 p m = E.b ⟨p.1.2, p.2.1⟩ (φ.1 p (E.a ⟨p.1.1, hp⟩ m)) :=
  (congrArg (fun x => E.b ⟨p.1.2, p.2.1⟩ (φ.1 (shrink h₀ p) x))
    (E.a_res ⟨p.1.1, hp⟩ ⟨p.1.1 ⊓ V₀, inf_le_right⟩ inf_le_left m).symm).trans
    (congrArg (E.b ⟨p.1.2, p.2.1⟩) (apply_shrink φ h₀ p _ @hresN))

/-- Conjugation carries composition with operators on the source to composition with operators
that correspond to them. -/
lemma conjugate_precompose {E : Comparison S S' U V₀}
    {P : ∀ V : {V : Opens Y // V ≤ V₀}, Module.End k (S.M V.1)}
    {P' : ∀ V : {V : Opens Y // V ≤ V₀}, Module.End k (S'.M V.1)}
    {hP : ∀ (V V' : {V : Opens Y // V ≤ V₀}) (h : V'.1 ≤ V.1) (m : S.M V.1),
      S.resM h (P V m) = P V' (S.resM h m)}
    {hP' : ∀ (V V' : {V : Opens Y // V ≤ V₀}) (h : V'.1 ≤ V.1) (m : S'.M V.1),
      S'.resM h (P' V m) = P' V' (S'.resM h m)}
    {hn : ∀ y ∈ V₀, ∃ W : Opens Y, y ∈ W ∧ ∃ n, ∀ V : {V : Opens Y // V ≤ V₀}, V.1 ≤ W →
      IsOrderLE (S.qM V.1) (S.qM V.1) n (P V)}
    {hn' : ∀ y ∈ V₀, ∃ W : Opens Y, y ∈ W ∧ ∃ n, ∀ V : {V : Opens Y // V ≤ V₀}, V.1 ≤ W →
      IsOrderLE (S'.qM V.1) (S'.qM V.1) n (P' V)}
    {hresM : ∀ {V V' V'' : Opens Y} (h : V' ≤ V) (h' : V'' ≤ V') (m : S.M V),
      S.resM h' (S.resM h m) = S.resM (h'.trans h) m}
    {hresN : ∀ {U : Opens X} (n : S.N U), S.resN le_rfl n = n}
    {hresN' : ∀ {U : Opens X} (n : S'.N U), S'.resN le_rfl n = n}
    (hE : ∀ V m, E.a V (P' V m) = P V (E.a V m)) (φ : S.operators U) :
    conjugate h₀ hres E (S.precompose h₀ P hP hn hresM hresN φ) =
      S'.precompose h₀ P' hP' hn' hres hresN' (conjugate h₀ hres E φ) :=
  operators_ext fun p m => by
    refine Eq.trans ?_ (conjugate_apply_of_le h₀ @hres @hresN E φ (shrink h₀ p) inf_le_right _).symm
    refine congrArg (E.b ⟨p.1.2, p.2.1⟩) ?_
    refine Eq.trans ?_ (congrArg (φ.1 (shrink h₀ p))
      (hE ⟨p.1.1 ⊓ V₀, inf_le_right⟩ (S'.resM inf_le_left m)).symm)
    exact (congrArg (φ.1 (shrink h₀ (shrink h₀ p))) (hP ⟨p.1.1 ⊓ V₀, inf_le_right⟩
      ⟨p.1.1 ⊓ V₀ ⊓ V₀, inf_le_right⟩ inf_le_left _).symm).trans
        (apply_shrink φ h₀ (shrink h₀ p) _ @hresN)

include hresN in
/-- Conjugating twice, by maps with inverses, gives the operator back. -/
lemma conjugate_leftInverse (E' : Comparison S' S U V₀)
    (hres₀ : ∀ {V V' V'' : Opens Y} (h : V' ≤ V) (h' : V'' ≤ V') (m : S.M V),
      S.resM h' (S.resM h m) = S.resM (h'.trans h) m)
    (haa : ∀ V m, E.a V (E'.a V m) = m) (hbb : ∀ U' x, E'.b U' (E.b U' x) = x) :
    Function.LeftInverse (conjugate h₀ hres₀ E') (conjugate h₀ hres E) :=
  fun φ => operators_ext fun p m => by
    change E'.b ⟨p.1.2, p.2.1⟩ ((conjugate h₀ hres E φ).1 (shrink h₀ p)
      (E'.a ⟨p.1.1 ⊓ V₀, inf_le_right⟩ (S.resM inf_le_left m))) = _
    rw [conjugate_apply_of_le h₀ @hres @hresN E φ (shrink h₀ p) inf_le_right, haa, hbb]
    exact apply_shrink φ h₀ p m @hresN

end OperatorSetting

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] (f : X ⟶ Y) {nX nY : ℕ} {WX : X.left.Opens}
  (hWX : IsAffineOpen WX) (cX : CoordinateSystem k Γ(X.left, WX) (Fin nX))
  (hnX : WX ≤ dimensionLocus X nX) {WY : Y.left.Opens} (hWY : IsAffineOpen WY)
  (cY : CoordinateSystem k Γ(Y.left, WY) (Fin nY)) (hnY : WY ≤ dimensionLocus Y nY)
  {U : X.left.Opens} (hU : U ≤ WX) (hUY : U ≤ f.left ⁻¹ᵁ WY)

/-- Functions to top forms through the frames. -/
def formFrameComparison :
    OperatorSetting.Comparison (formSetting f) (functionSetting f) U WY where
  ρ _ := id
  a V := (formCoordEquiv hWY cY hnY V.2).symm.toLinearMap.restrictScalars k
  b W := (formCoordEquiv hWX cX hnX (W.2.trans hU)).toLinearMap.restrictScalars k
  a_res V _ h m := formCoordEquiv_symm_restrict hWY cY hnY V.2 h m
  a_smul V r m := (formCoordEquiv hWY cY hnY V.2).symm.map_smul r m
  b_res W _ h x := (formCoordEquiv_restrict hWX cX hnX (W.2.trans hU) h x).symm
  b_smul W _ _ x := (formCoordEquiv hWX cX hnX (W.2.trans hU)).map_smul _ x

/-- Top forms to functions through the frames. -/
def functionFrameComparison :
    OperatorSetting.Comparison (functionSetting f) (formSetting f) U WY where
  ρ _ := id
  a V := (formCoordEquiv hWY cY hnY V.2).toLinearMap.restrictScalars k
  b W := (formCoordEquiv hWX cX hnX (W.2.trans hU)).symm.toLinearMap.restrictScalars k
  a_res V _ h m := (formCoordEquiv_restrict hWY cY hnY V.2 h m).symm
  a_smul V r m := (formCoordEquiv hWY cY hnY V.2).map_smul r m
  b_res W _ h x := formCoordEquiv_symm_restrict hWX cX hnX (W.2.trans hU) h x
  b_smul W _ _ x := (formCoordEquiv hWX cX hnX (W.2.trans hU)).symm.map_smul _ x

/-- **In frames of top forms the operators `f⁻¹ω_Y → ω_X` are those `f⁻¹O_Y → O_X`.** -/
def transferFormEquiv : (formSetting f).operators U ≃+ (functionSetting f).operators U where
  toFun := OperatorSetting.conjugate hUY
    (fun h h' m => restrictSections_restrictSections Y h h' m)
    (formFrameComparison f hWX cX hnX hWY cY hnY hU)
  invFun := OperatorSetting.conjugate hUY (fun _ _ _ => rfl)
    (functionFrameComparison f hWX cX hnX hWY cY hnY hU)
  left_inv := OperatorSetting.conjugate_leftInverse hUY _ (fun _ => rfl) _ _ _
    (fun _ m => LinearEquiv.symm_apply_apply _ m) fun _ x => LinearEquiv.symm_apply_apply _ x
  right_inv := OperatorSetting.conjugate_leftInverse hUY _
    (fun n => restrictSections_self X _ n) _ _ _
    (fun _ m => LinearEquiv.apply_symm_apply _ m) fun _ x => LinearEquiv.apply_symm_apply _ x
  map_add' := map_add _

/-- The identification on sections. -/
lemma transferFormEquiv_apply (φ : (formSetting f).operators U)
    (p : OperatorIndex f.left.base U) (m : Γ(Y.left, p.1.1)) :
    (transferFormEquiv f hWX cX hnX hWY cY hnY hU hUY φ).1 p m =
      formCoordEquiv hWX cX hnX (p.2.1.trans hU) (φ.1 (OperatorSetting.shrink hUY p)
        ((formCoordEquiv hWY cY hnY inf_le_right).symm (restrictSections Y inf_le_left m))) :=
  rfl

/-- The identification on sections over an open inside the chart of the target. -/
lemma transferFormEquiv_apply_of_le (φ : (formSetting f).operators U)
    (p : OperatorIndex f.left.base U) (hp : p.1.1 ≤ WY) (m : Γ(Y.left, p.1.1)) :
    (transferFormEquiv f hWX cX hnX hWY cY hnY hU hUY φ).1 p m =
      formCoordEquiv hWX cX hnX (p.2.1.trans hU)
        (φ.1 p ((formCoordEquiv hWY cY hnY hp).symm m)) :=
  OperatorSetting.conjugate_apply_of_le hUY
    (fun h h' m => restrictSections_restrictSections Y h h' m) (fun _ => rfl)
    (formFrameComparison f hWX cX hnX hWY cY hnY hU) φ p hp m

/-- The identification commutes with restriction. -/
lemma transferFormEquiv_restrict {U' : X.left.Opens} (h : U' ≤ U)
    (φ : (formSetting f).operators U) :
    (functionSetting f).restrict h (transferFormEquiv f hWX cX hnX hWY cY hnY hU hUY φ) =
      transferFormEquiv f hWX cX hnX hWY cY hnY (h.trans hU) (h.trans hUY)
        ((formSetting f).restrict h φ) :=
  rfl

/-- **The action of an operator on the chart of `Y` is composition on the right with its
transposition.** -/
theorem transferFormEquiv_formPrecompose (P : differentialOperatorsOn Y WY)
    (φ : (formSetting f).operators U) :
    transferFormEquiv f hWX cX hnX hWY cY hnY hU hUY (formPrecompose f hUY P φ) =
      transferPrecompose f hUY ((differentialFrameOn Y hWY cY).transposeEquiv P).unop
        (transferFormEquiv f hWX cX hnX hWY cY hnY hU hUY φ) :=
  OperatorSetting.conjugate_precompose hUY _ (hresM := fun _ _ _ => rfl) (hresN := fun _ => rfl)
    (fun V m => by
      refine (formCoordEquiv hWY cY hnY V.2).symm_apply_eq.2 (Eq.trans ?_
        (formCoord_transpose hWY cY hnY P V _).symm)
      exact congrArg _ (LinearEquiv.apply_symm_apply (formCoordEquiv hWY cY hnY V.2) m).symm) φ

omit [CharZero k] in
/-- An operator of `X` acting on the left of a family of operators on functions. -/
lemma transferLeftAction_apply {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)
    {U : X.left.Opens} (Q : differentialOperatorsOn X U) (ψ : (functionSetting f).operators U)
    (p : OperatorIndex f.left.base U) (m : Γ(Y.left, p.1.1)) :
    (transferLeftAction f U Q ψ).1 p m = Q.1 ⟨p.1.2, p.2.1⟩ (ψ.1 p m) :=
  rfl

omit [Smooth Y.hom] in
/-- An operator of `X` acting on the right of a family of operators on forms. -/
lemma formPostcompose_apply {V : X.left.Opens} (h : U ≤ V) (Q : differentialOperatorsOn X V)
    (φ : (formSetting f).operators U) (p : OperatorIndex f.left.base U) (η : TopForm Y p.1.1) :
    (formPostcompose f (transposeOn h Q) φ).1 p η =
      (transpose X V Q).unop.1 ⟨p.1.2, p.2.1.trans h⟩ (φ.1 p η) :=
  rfl

/-- **The action of an operator on the chart of `X` is composition on the left with its
transposition.** -/
theorem transferFormEquiv_formPostcompose (Q : differentialOperatorsOn X WX)
    (φ : (formSetting f).operators U) :
    transferFormEquiv f hWX cX hnX hWY cY hnY hU hUY (formPostcompose f (transposeOn hU Q) φ) =
      transferLeftAction f U
        (restrictOperators X hU ((differentialFrameOn X hWX cX).transposeEquiv Q).unop)
        (transferFormEquiv f hWX cX hnX hWY cY hnY hU hUY φ) := by
  refine OperatorSetting.operators_ext fun p m => ?_
  refine (transferFormEquiv_apply f hWX cX hnX hWY cY hnY hU hUY _ p m).trans ?_
  refine Eq.trans ?_ (transferLeftAction_apply f _ _ p m).symm
  refine (congrArg (formCoordEquiv hWX cX hnX (p.2.1.trans hU))
    (formPostcompose_apply f hU Q φ (OperatorSetting.shrink hUY p) _)).trans ?_
  refine (formCoord_transpose hWX cX hnX Q ⟨p.1.2, p.2.1.trans hU⟩ _).trans ?_
  exact congrArg (((differentialFrameOn X hWX cX).transposeEquiv Q).unop.1
    ⟨p.1.2, p.2.1.trans hU⟩) (transferFormEquiv_apply f hWX cX hnX hWY cY hnY hU hUY φ p m).symm

end ClassicalLanglands
