import Canon.Lemmas.ClassicalLanglands.DModule.ChartDimension
import Canon.Lemmas.ClassicalLanglands.LocalFrame.CoordinateCount
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferFormFrame
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferLeftFibreChart
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferStalkInduced

/-!
# The stalk of `D_{Y←X}` is flat over the functions on `X`

In frames of top forms near a point `x` and near its image the stalk at `x` of `D_{Y←X}` is that of
`D_{X→Y}`, a function on `X` acting from the right becoming the same function acting from the
left. So it is flat over the functions near `x`, and has no higher Tor with the modules induced
from them.

## Main results

* `ClassicalLanglands.exists_transferStalkEquiv`: the identification of the stalks.
* `ClassicalLanglands.isFlatRight_transferLeftStalk`: flatness.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry

namespace ClassicalLanglands

open DerivedTensor (ringStalk stalkDesc stalkDesc_germ)

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] (f : X ⟶ Y)

section Frames

variable {nX nY : ℕ} {WX : X.left.Opens} (hWX : IsAffineOpen WX)
  (cX : CoordinateSystem k Γ(X.left, WX) (Fin nX)) (hnX : WX ≤ dimensionLocus X nX)
  {WY : Y.left.Opens} (hWY : IsAffineOpen WY) (cY : CoordinateSystem k Γ(Y.left, WY) (Fin nY))
  (hnY : WY ≤ dimensionLocus Y nY) {U V : X.left.Opens} (hU : U ≤ WX)
  (hUY : U ≤ f.left ⁻¹ᵁ WY)

/-- A function acting from the right on operators on forms is, in frames, the function acting from
the left. -/
theorem transferFormEquiv_formPostcompose_mulOn (hV : U ≤ V) (b : Γ(X.left, V))
    (φ : (formSetting f).operators U) :
    transferFormEquiv f hWX cX hnX hWY cY hnY hU hUY
        (formPostcompose f (transposeOn hV (mulOn X V b)) φ) =
      transferLeftAction f U (restrictOperators X hV (mulOn X V b))
        (transferFormEquiv f hWX cX hnX hWY cY hnY hU hUY φ) := by
  refine OperatorSetting.operators_ext fun p m => ?_
  refine (transferFormEquiv_apply f hWX cX hnX hWY cY hnY hU hUY _ p m).trans ?_
  refine Eq.trans ?_ (transferLeftAction_apply f _ _ p m).symm
  refine Eq.trans (congrArg (formCoordEquiv hWX cX hnX _) (formPostcompose_apply f hV _ _ _ _)) ?_
  rw [transpose_mulOn]
  exact map_smul (formCoordEquiv hWX cX hnX _) _ _

end Frames

/-- **In frames of top forms the stalk of `D_{Y←X}` is that of `D_{X→Y}`**, the functions of `X`
acting from the right becoming functions acting from the left. -/
theorem exists_transferStalkEquiv (x : X.left) :
    ∃ E : (transferBimoduleLeft f).RightStalk x ≃+ TransferStalk f x,
      ∀ (a : X.left.presheaf.stalk x) (t : (transferBimoduleLeft f).RightStalk x),
        E (MulOpposite.op (α := ringStalk (differentialOperatorSheaf X).obj
          ((𝟙 X.left.toTopCat : X.left.toTopCat ⟶ X.left.toTopCat) x)) (stalkCoeff X x a) • t) =
            stalkCoeff X x a • E t := by
  obtain ⟨WY, hyW, hWY, nY, ⟨cY⟩⟩ := exists_isAffineOpen_coordinateSystem (X := Y) (f.left x)
  obtain ⟨W₀, hxW₀, hW₀, nX, ⟨c₀⟩⟩ := exists_isAffineOpen_coordinateSystem (X := X) x
  obtain ⟨g, hgW, hxg⟩ := hW₀.exists_basicOpen_le (V := f.left ⁻¹ᵁ WY) ⟨x, hyW⟩ hxW₀
  obtain ⟨WX, hxW, hWXY, hWX, ⟨cX⟩⟩ : ∃ WX : X.left.Opens, x ∈ WX ∧ WX ≤ f.left ⁻¹ᵁ WY ∧
      IsAffineOpen WX ∧ Nonempty (CoordinateSystem k Γ(X.left, WX) (Fin nX)) :=
    ⟨_, hxg, hgW, hW₀.basicOpen g, ⟨basicOpenCoordinates X hW₀ g c₀⟩⟩
  have := smooth_sections (X := Y) hWY
  have := smooth_sections (X := X) hWX
  have hnY := le_dimensionLocus_of_coordinateSystem hWY cY
  have hnX := le_dimensionLocus_of_coordinateSystem hWX cX
  let e (U : X.left.Opens) (hU : U ≤ WX) :=
    transferFormEquiv f hWX cX hnX hWY cY hnY hU (hU.trans hWXY)
  let F : (transferBimoduleLeft f).RightStalk x →+ TransferStalk f x :=
    stalkDesc (P := (transferBimoduleLeft f).carrier.presheaf)
      (fun U hU => (transferGerm f (W := U ⊓ WX) ⟨hU, hxW⟩).comp
        ((e (U ⊓ WX) inf_le_right).toAddMonoidHom.comp
          ((formSetting f).restrict (inf_le_left : U ⊓ WX ≤ U))))
      (fun U U' _ hU' h φ => by
        refine Eq.trans ?_ (transferGerm_restrict f (inf_le_inf_right WX h) ⟨hU', hxW⟩
          (e _ inf_le_right ((formSetting f).restrict (inf_le_left : U ⊓ WX ≤ U) φ)))
        rfl)
  have hF : ∀ (U : X.left.Opens) (hx : x ∈ U) (hU : U ≤ WX) φ,
      F ((transferBimoduleLeft f).rightGerm U x hx φ) = transferGerm f hx (e U hU φ) :=
    fun U hx hU φ => (stalkDesc_germ (P := (transferBimoduleLeft f).carrier.presheaf) _ _ U hx
      φ).trans (transferGerm_restrict f (inf_le_left : U ⊓ WX ≤ U) ⟨hx, hxW⟩ (e U hU φ))
  have hrep : ∀ t, ∃ (U : X.left.Opens) (hx : x ∈ U) (_ : U ≤ WX) (φ : _),
      (transferBimoduleLeft f).rightGerm U x hx φ = t := fun t => by
    obtain ⟨U, hx, φ, rfl⟩ := (transferBimoduleLeft f).exists_rightGerm_eq t
    exact ⟨U ⊓ WX, ⟨hx, hxW⟩, inf_le_right, _,
      (transferBimoduleLeft f).rightGerm_res (homOfLE inf_le_left) ⟨hx, hxW⟩ φ⟩
  have hinj : ∀ t, F t = 0 → t = 0 := fun t ht => by
    obtain ⟨U, hx, hU, φ, rfl⟩ := hrep t
    rw [hF U hx hU] at ht
    obtain ⟨U', hU', hx', h0⟩ := exists_transferRestrict_eq_zero f hx ht
    replace h0 : e U' (hU'.trans hU) ((formSetting f).restrict hU' φ) = 0 :=
      (transferFormEquiv_restrict f hWX cX hnX hWY cY hnY hU (hU.trans hWXY) hU' φ).symm.trans h0
    refine ((transferBimoduleLeft f).rightGerm_res (homOfLE hU') hx' φ).symm.trans ?_
    rw [show (transferBimoduleLeft f).res (homOfLE hU') φ = (formSetting f).restrict hU' φ from rfl,
      (AddEquiv.map_eq_zero_iff _).1 h0]
    exact map_zero _
  have hsurj : Function.Surjective F := fun s => by
    obtain ⟨U, hx, ψ, rfl⟩ := exists_transferGerm_eq f s
    refine ⟨(transferBimoduleLeft f).rightGerm (U ⊓ WX) x ⟨hx, hxW⟩
      ((e _ inf_le_right).symm ((functionSetting f).restrict inf_le_left ψ)), ?_⟩
    refine ((hF _ _ inf_le_right _).trans (congrArg (transferGerm f _)
      (AddEquiv.apply_symm_apply _ _))).trans ?_
    exact transferGerm_restrict f inf_le_left ⟨hx, hxW⟩ ψ
  have hlin : ∀ (U : X.left.Opens) (hx : x ∈ U) (hU : U ≤ WX) φ (V : X.left.Opens) (hxV : x ∈ V)
      (b : Γ(X.left, V)) (hO : x ∈ U ⊓ V),
      F ((transferBimoduleLeft f).rightGerm (U ⊓ V) x hO
        ((transferBimoduleLeft f).act (U := U ⊓ V) (V := V) inf_le_right
          (MulOpposite.op (mulOn X V b))
          ((transferBimoduleLeft f).res (homOfLE (inf_le_left : U ⊓ V ≤ U)) φ))) =
        operatorGerm X x hxV (mulOn X V b) •
          F ((transferBimoduleLeft f).rightGerm U x hx φ) := fun U hx hU φ V hxV b hO => by
    have h₂ := (congrArg F ((transferBimoduleLeft f).rightGerm_res
      (homOfLE (inf_le_left : U ⊓ V ≤ U)) hO φ).symm).trans
      (hF _ hO (inf_le_left.trans hU) _)
    refine (hF _ hO (inf_le_left.trans hU) _).trans ?_
    refine Eq.trans ?_ (congrArg (fun z : TransferStalk f x =>
      operatorGerm X x hxV (mulOn X V b) • z) h₂).symm
    refine Eq.trans ?_ (congrArg (fun Q : OperatorStalk X x => Q • transferGerm f hO
      (e (U ⊓ V) (inf_le_left.trans hU)
        ((transferBimoduleLeft f).res (homOfLE (inf_le_left : U ⊓ V ≤ U)) φ)))
      (operatorGerm_restrict X x hxV (inf_le_right : U ⊓ V ≤ V) hO (mulOn X V b)))
    refine Eq.trans (congrArg (transferGerm f hO) ?_) (transferGerm_smul f hO _ _)
    refine (congrArg (e (U ⊓ V) (inf_le_left.trans hU))
      (transferBimoduleLeft_act_eq_formPostcompose (f := f) inf_le_right inf_le_right
        (MulOpposite.op (mulOn X V b)) _)).trans ?_
    exact transferFormEquiv_formPostcompose_mulOn f hWX cX hnX hWY cY hnY (inf_le_left.trans hU)
      ((inf_le_left.trans hU).trans hWXY) inf_le_right b
      ((transferBimoduleLeft f).res (homOfLE (inf_le_left : U ⊓ V ≤ U)) φ)
  refine ⟨AddEquiv.ofBijective F ⟨(injective_iff_map_eq_zero F).2 hinj, hsurj⟩, fun a t => ?_⟩
  obtain ⟨U, hx, hU, φ, ht⟩ := hrep t
  obtain ⟨V, hxV, b, hb⟩ := TopCat.Presheaf.exists_germ_eq X.left.presheaf a
  have hO : x ∈ U ⊓ V := ⟨hx, hxV⟩
  subst ht hb
  rw [stalkCoeff_germ]
  let T := transferBimoduleLeft f
  let r : ringStalk (differentialOperatorSheaf X).obj
      ((𝟙 X.left.toTopCat : X.left.toTopCat ⟶ X.left.toTopCat) x) :=
    operatorGerm X x hxV (mulOn X V b)
  have h₁ : (MulOpposite.op r • T.rightGerm U x hx φ : T.RightStalk x) =
      T.rightGerm (U ⊓ V) x hO (T.act (U := U ⊓ V) (V := V) inf_le_right
        (MulOpposite.op (mulOn X V b)) (T.res (homOfLE (inf_le_left : U ⊓ V ≤ U)) φ)) :=
    (congrArg (fun z : T.RightStalk x => MulOpposite.op r • z)
      (T.rightGerm_res (homOfLE (inf_le_left : U ⊓ V ≤ U)) hO φ).symm).trans
      (T.op_ringGerm_smul hxV (mulOn X V b) (U := U ⊓ V) inf_le_right hO _)
  exact (congrArg F h₁).trans (hlin U hx hU φ V hxV b hO)

/-- **The stalk of `D_{Y←X}` is flat over the functions near the point.** -/
theorem isFlatRight_transferLeftStalk {V : X.left.Opens} (hV : IsAffineOpen V) {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, V) (Fin n)) {x : X.left} (hx : x ∈ V) :
    (stalkFrame X hV c (x := (𝟙 X.left.toTopCat : X.left.toTopCat ⟶ X.left.toTopCat) x)
      hx).IsFlatRight ((transferBimoduleLeft f).RightStalk x) := by
  obtain ⟨W, hxW, hW, p, ⟨c'⟩⟩ := exists_isAffineOpen_coordinateSystem (X := Y) (f.left x)
  obtain ⟨E, hE⟩ := exists_transferStalkEquiv f x
  have h := isFlatLeft_transferStalk f hV c hx hW c' hxW
  let x₁ : X.left := (𝟙 X.left.toTopCat : X.left.toTopCat ⟶ X.left.toTopCat) x
  let : Module (X.left.presheaf.stalk x₁) (TransferStalk f x) :=
    Module.compHom _ (stalkCoeff X x)
  let : Module (X.left.presheaf.stalk x₁) ((transferBimoduleLeft f).RightStalk x) :=
    Module.compHom _ (stalkFrame X hV c (x := x₁) hx).coeffOp
  have : Module.Flat (X.left.presheaf.stalk x₁) (TransferStalk f x) := h
  exact Module.Flat.of_linearEquiv (M := TransferStalk f x)
    { E with map_smul' := fun a t => hE a t }

end ClassicalLanglands

end
