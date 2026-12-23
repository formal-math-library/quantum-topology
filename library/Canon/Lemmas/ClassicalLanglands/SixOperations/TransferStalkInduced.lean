import Canon.Lemmas.ClassicalLanglands.DerivedTensor.StalkTorAcyclic
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferStalk
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferTorStalk

/-!
# The stalk of the transfer bimodule is induced

Let `f : X ⟶ Y` and let `x` be a point of `X`.  With the frame of the stalk of `D_Y` given by
coordinates near `f x`, the stalk of `D_{X→Y}` at `x` is induced on the right from the stalk of
`O_X`, and the stalk of `D_{Y→Z}` at `f x` is flat over the functions.  So the transfer bimodules
of composable maps of smooth varieties have no higher Tor.

## Main results

* `ClassicalLanglands.isInducedRight_transferStalk`: `D_{X→Y,x} = O_{X,x} ⊗ D_{Y,f x}`.
* `ClassicalLanglands.isFlatLeft_transferStalk`: the stalk is flat over the functions.
* `ClassicalLanglands.isTorAcyclicAt_transferBimodule`: no higher Tor along a composition.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry MvPolynomial

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

section Action

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y) {x : X.left}

/-- The germ at a point of the pullback of functions. -/
def transferStalkUnit (x : X.left) : TransferStalk f x :=
  transferGerm f (x := x) (W := ⊤) trivial (pullbackOperator f ⊤)

/-- The stalk of `D_Y` at the image acting from the right, on the stalk as a left module. -/
def transferStalkRight (x : X.left) (P : OperatorStalk Y (f.left x)) :
    TransferStalk f x →+ TransferStalk f x :=
  DistribSMul.toAddMonoidHom ((transferBimodule f).RightStalk x) (MulOpposite.op P)

theorem transferStalkRight_germ {V : Y.left.Opens} (hx : f.left x ∈ V)
    (P : differentialOperatorsOn Y V) {U : X.left.Opens} (hU : U ≤ f.left ⁻¹ᵁ V) (hxU : x ∈ U)
    (φ : (functionSetting f).operators U) :
    transferStalkRight f x (operatorGerm Y (f.left x) hx P) (transferGerm f hxU φ) =
      transferGerm f hxU (transferPrecompose f hU P φ) :=
  (transferBimodule f).op_ringGerm_smul hx P hU hxU φ

theorem transferStalkRight_mul (P Q : OperatorStalk Y (f.left x)) (t : TransferStalk f x) :
    transferStalkRight f x (P * Q) t = transferStalkRight f x Q (transferStalkRight f x P t) :=
  mul_smul (β := (transferBimodule f).RightStalk x) (MulOpposite.op Q) (MulOpposite.op P) t

/-- The two actions on the stalk commute. -/
theorem transferStalkRight_smul (P : OperatorStalk Y (f.left x)) (Q : OperatorStalk X x)
    (t : TransferStalk f x) :
    transferStalkRight f x P (Q • t) = Q • transferStalkRight f x P t := by
  obtain ⟨U, hU, φ, rfl⟩ := exists_transferGerm_eq f t
  obtain ⟨W, hW, R, rfl⟩ := exists_operatorGerm_eq X x Q
  obtain ⟨V, hV, r, rfl⟩ := exists_operatorGerm_eq Y (f.left x) P
  let O : X.left.Opens := U ⊓ W ⊓ f.left ⁻¹ᵁ V
  have hO : x ∈ O := ⟨⟨hU, hW⟩, hV⟩
  let φ' := (functionSetting f).restrict
    (inf_le_left.trans inf_le_left : O ≤ U) φ
  let R' := restrictOperators X (inf_le_left.trans inf_le_right : O ≤ W) R
  have e : transferGerm f hO φ' = transferGerm f hU φ := transferGerm_restrict f _ hO φ
  have e' : operatorGerm X x hO R' = operatorGerm X x hW R := operatorGerm_restrict X x hW _ hO R
  rw [← e, ← e']
  refine ((congrArg (transferStalkRight f x _) (transferGerm_smul f hO R' φ').symm).trans
    (transferStalkRight_germ f hV r inf_le_right hO _)).trans (Eq.symm ?_)
  refine ((congrArg (_ • ·) (transferStalkRight_germ f hV r inf_le_right hO φ')).trans
    (transferGerm_smul f hO R' _).symm).trans (congrArg (transferGerm f hO) ?_)
  exact OperatorSetting.operators_ext fun _ _ => rfl

/-- The germ of the pullback of functions followed by the action of an operator near the image. -/
def transferStalkAct (x : X.left) : OperatorStalk Y (f.left x) →+ TransferStalk f x :=
  AddMonoidHom.mk' (fun P => transferStalkRight f x P (transferStalkUnit f x)) fun P Q =>
    add_smul (M := (transferBimodule f).RightStalk x) (MulOpposite.op P) (MulOpposite.op Q)
      (transferStalkUnit f x)

theorem transferStalkAct_mul (P Q : OperatorStalk Y (f.left x)) :
    transferStalkAct f x (P * Q) = transferStalkRight f x Q (transferStalkAct f x P) :=
  transferStalkRight_mul f P Q _

theorem transferStalkAct_germ {V : Y.left.Opens} (hx : f.left x ∈ V)
    (P : differentialOperatorsOn Y V) :
    transferStalkAct f x (operatorGerm Y (f.left x) hx P) =
      transferGerm f (x := x) (W := f.left ⁻¹ᵁ V) hx
        (transferPrecompose f le_rfl P (pullbackOperator f (f.left ⁻¹ᵁ V))) := by
  refine (congrArg (transferStalkRight f x _)
    (transferGerm_restrict f (le_top : f.left ⁻¹ᵁ V ≤ ⊤) (x := x) hx _).symm).trans ?_
  exact transferStalkRight_germ f hx P le_rfl hx _

/-- Functions near the image pass through the germ of the pullback by pullback. -/
theorem transferStalkAct_coeff (a : Y.left.presheaf.stalk (f.left x)) :
    transferStalkAct f x (stalkCoeff Y (f.left x) a) =
      stalkCoeff X x ((f.left.stalkMap x).hom a) • transferStalkAct f x 1 := by
  obtain ⟨V, hV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq Y.left.presheaf a
  rw [stalkCoeff_germ, ← map_one (operatorGerm Y (f.left x) hV), transferStalkAct_germ,
    transferStalkAct_germ, transferPrecompose_mulOn_pullbackOperator]
  refine (transferGerm_smul f (W := f.left ⁻¹ᵁ V) hV _ _).trans (congrArg₂ (· • ·) ?_ ?_)
  · refine (stalkCoeff_germ X x (V := f.left ⁻¹ᵁ V) hV _).symm.trans (congrArg _ ?_)
    rw [show pullbackSections f (le_refl (f.left ⁻¹ᵁ V)) s = (f.left.app V).hom s by
      rw [Scheme.Hom.app_eq_appLE]; rfl]
    exact (ConcreteCategory.congr_hom (f.left.germ_stalkMap V x hV) s).symm
  · refine congrArg (transferGerm f (W := f.left ⁻¹ᵁ V) hV) ?_
    exact (transferPrecompose_one f le_rfl _).symm

theorem transferStalkAct_coeff_mul (a : Y.left.presheaf.stalk (f.left x))
    (P : OperatorStalk Y (f.left x)) :
    transferStalkAct f x (stalkCoeff Y (f.left x) a * P) =
      stalkCoeff X x ((f.left.stalkMap x).hom a) • transferStalkAct f x P := by
  rw [transferStalkAct_mul, transferStalkAct_coeff, transferStalkRight_smul]
  refine congrArg (_ • ·) ((transferStalkAct_mul f 1 P).symm.trans ?_)
  rw [one_mul]

/-- The functions near a point as a module over those near its image, by pullback. -/
@[implicit_reducible]
def stalkPullbackModule (x : X.left) :
    Module (Y.left.presheaf.stalk (f.left x)) (X.left.presheaf.stalk x) :=
  Module.compHom _ (f.left.stalkMap x).hom

/-- The functions near a point as the generators of the stalk of the transfer bimodule. -/
def transferStalkGenerator (x : X.left) :
    X.left.presheaf.stalk x →+ (transferBimodule f).RightStalk x :=
  AddMonoidHom.mk' (fun b => (stalkCoeff X x b • transferStalkAct f x 1 : TransferStalk f x))
    fun b b' => by
      show stalkCoeff X x (b + b') • transferStalkAct f x 1 = _
      rw [map_add, add_smul]
      rfl

theorem transferStalkRight_generator (P : OperatorStalk Y (f.left x))
    (b : X.left.presheaf.stalk x) :
    transferStalkRight f x P (transferStalkGenerator f x b) =
      stalkCoeff X x b • transferStalkAct f x P := by
  refine (transferStalkRight_smul f P _ _).trans (congrArg (stalkCoeff X x b • ·) ?_)
  rw [← transferStalkAct_mul, one_mul]

end Action

/-- Sums of monomials are bijective if the map they give on polynomials is. -/
theorem bijective_liftAddHom_of_monomial {σ R : Type*} [CommRing R] {κ N : Type*} [AddCommGroup N]
    (F : κ → R →+ N) (S : MvPolynomial σ R →+ N) (hS : Function.Bijective S)
    (e : κ ≃ (σ →₀ ℕ)) (h : ∀ i b, F i b = S (monomial (e i) b)) :
    Function.Bijective (Finsupp.liftAddHom F) := by
  let g := (Finsupp.domCongr e : (κ →₀ R) ≃+ ((σ →₀ ℕ) →₀ R)).trans
    AddMonoidAlgebra.coeffAddEquiv.symm
  have key : Finsupp.liftAddHom F = S.comp g.toAddMonoidHom := Finsupp.addHom_ext fun i b => by
    refine (Finsupp.liftAddHom_apply_single F i b).trans ((h i b).trans (congrArg S ?_))
    exact congrArg AddMonoidAlgebra.coeffAddEquiv.symm (Finsupp.equivMapDomain_single e i b).symm
  rw [key]
  exact hS.comp g.bijective

section Coordinates

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)
  {V : Y.left.Opens} (hV : IsAffineOpen V) {n : ℕ}
  (c : CoordinateSystem k Γ(Y.left, V) (Fin n)) {x : X.left} (hx : f.left x ∈ V)

attribute [local instance] stalkPullbackModule

theorem operatorGerm_opMonomial (m : Fin n →₀ ℕ) :
    operatorGerm Y (f.left x) hx ((differentialFrameOn Y hV c).opMonomial m) =
      (stalkFrame Y hV c hx).opMonomial m :=
  DifferentialFrame.map_monomialHom (D := differentialOperatorsOn Y V)
    (E := OperatorStalk Y (f.left x)) (operatorGerm Y (f.left x) hx)
    (differentialFrameOn Y hV c).op (differentialFrameOn Y hV c).op_commute
    (Multiplicative.ofAdd m)

/-- **The stalk of `D_{X→Y}` is induced on the right from the functions near the point.** -/
theorem isInducedRight_transferStalk :
    (stalkFrame Y hV c hx).IsInducedRight (transferStalkGenerator f x) where
  map_smul r b := by
    refine Eq.trans ?_ (transferStalkRight_generator f (stalkCoeff Y (f.left x) r) b).symm
    show stalkCoeff X x ((f.left.stalkMap x).hom r * b) • transferStalkAct f x 1 = _
    rw [transferStalkAct_coeff, smul_smul, ← map_mul, mul_comm]
  bijective := bijective_liftAddHom_of_monomial _ (transferStalkSection f hV c hx)
    (transferStalkSection_bijective f hV c hx) (Equiv.refl _) fun m b => by
      refine Eq.trans ?_ (transferStalkSection_monomial f hV c hx m b).symm
      refine (transferStalkRight_generator f _ b).trans (congrArg (stalkCoeff X x b • ·) ?_)
      rw [← operatorGerm_opMonomial f hV c hx m]
      exact transferStalkAct_germ f hx _

end Coordinates

section Composition

variable {k : Type u} [Field k] [CharZero k] {X Y Z : Over (Spec (CommRingCat.of k))}
  (f : X ⟶ Y) (g : Y ⟶ Z)

/-- The stalk of `D_{Y→Z}` is flat over the functions near the point. -/
theorem isFlatLeft_transferStalk {V : Y.left.Opens} (hV : IsAffineOpen V) {n : ℕ}
    (c : CoordinateSystem k Γ(Y.left, V) (Fin n)) {y : Y.left} (hy : y ∈ V) {W : Z.left.Opens}
    (hW : IsAffineOpen W) {p : ℕ} (c' : CoordinateSystem k Γ(Z.left, W) (Fin p))
    (hyW : g.left y ∈ W) :
    (stalkFrame Y hV c hy).IsFlatLeft
      (DerivedTensor.stalkObj (transferBimodule g).carrier y) := by
  refine DifferentialFrame.isFlatLeft_of_bijective _ (κ := ULift.{u} (Fin p →₀ ℕ))
    (fun m => transferGerm g (x := y) (W := g.left ⁻¹ᵁ W) hyW
      (transferMonomial g hW c' _ le_rfl m.down)) ?_
  exact bijective_liftAddHom_of_monomial _ (transferStalkSection g hW c' hyW)
    (transferStalkSection_bijective g hW c' hyW) Equiv.ulift fun m b =>
      (transferStalkSection_monomial g hW c' hyW m.down b).symm

variable [Smooth Y.hom] [Smooth Z.hom]

/-- **The transfer bimodules of composable maps have no higher Tor.** -/
theorem isTorAcyclicAt_transferBimodule (x : X.left) :
    (transferBimodule f).IsTorAcyclicAt x
      (DerivedTensor.stalkObj (transferBimodule g).carrier (f.left x)) := by
  obtain ⟨V, hxV, hV, n, ⟨c⟩⟩ := exists_isAffineOpen_coordinateSystem (X := Y) (f.left x)
  obtain ⟨W, hxW, hW, p, ⟨c'⟩⟩ := exists_isAffineOpen_coordinateSystem (X := Z) (g.left (f.left x))
  let _ := stalkPullbackModule f x
  exact (transferBimodule f).isTorAcyclicAt_of_isInducedRight
    (isInducedRight_transferStalk f hV c hxV) _ (isFlatLeft_transferStalk g hV c hxV hW c' hxW)

end Composition

end ClassicalLanglands
