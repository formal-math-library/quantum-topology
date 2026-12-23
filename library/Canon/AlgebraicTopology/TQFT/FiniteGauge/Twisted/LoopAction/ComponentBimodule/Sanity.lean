import Canon.AlgebraicTopology.TQFT.FiniteGauge.Twisted.LoopAction.ComponentBimodule
import Canon.AlgebraicTopology.FundamentalGroupoid.Circle

noncomputable section

namespace HomotopyGaugeTheory.ComponentBimoduleSanity

open HomotopyGaugeTheory GroupoidRing
open scoped Classical

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The correspondence `pt → X × Y` at the point `q`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
abbrev ptCorr (q : X × Y) : C(Unit, X × Y) := ContinuousMap.const Unit q

/-- The point of the homotopy fibre of `ptCorr q` over `q` given by the constant path.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
abbrev basePt (q : X × Y) : hofib (ptCorr q) q := hofibMk (ptCorr q) q () (Path.refl q)

/-- The function `δ` on `π₀ F`: `1` at the component of the constant path, `0` elsewhere.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
abbrev delta (q : X × Y) : ComponentFunctions ℤ (hofib (ptCorr q) q) :=
  Pi.single (⟦basePt q⟧ : ZerothHomotopy (hofib (ptCorr q) q)) 1

/-- `δ` is `1` at the component of the constant path.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem delta_self (q : X × Y) : delta q ⟦basePt q⟧ = 1 :=
  Pi.single_eq_same _ _

/-- With a point as apex, two points of the homotopy fibre in one path component have homotopic
paths (rel end points): a path in `F` is a homotopy of paths.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem homotopic_of_joined {x₀ p : X × Y} {γ γ' : Path x₀ p}
    (h : Joined (hofibMk (ContinuousMap.const Unit x₀) p () γ)
      (hofibMk (ContinuousMap.const Unit x₀) p () γ')) : γ.Homotopic γ' := by
  obtain ⟨r⟩ := h
  refine ⟨{ toFun := fun st => (r st.1).1.1 st.2
            continuous_toFun := ?_
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · exact continuous_eval.comp ((continuous_fst.comp (continuous_subtype_val.comp
      (r.continuous.comp continuous_fst))).prodMk continuous_snd)
  · intro x
    show (r 0).1.1 x = γ x
    rw [r.source]
    rfl
  · intro x
    show (r 1).1.1 x = γ' x
    rw [r.target]
    rfl
  · intro t x hx
    rcases hx with rfl | hx
    · exact (r t).2.1.trans γ.source.symm
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      exact (r t).2.2.trans γ.target.symm

/-- The action of `π₁(X × Y, q)` on `π₀` of the fibre of a point is free at the constant path:
if `g` fixes its component then `g = 1`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem eq_one_of_smul_basePt (q : X × Y) (g : FundamentalGroup (X × Y) q)
    (h : (hofibComponentAction (ptCorr q) q).smul g ⟦basePt q⟧ = ⟦basePt q⟧) : g = 1 := by
  obtain ⟨ℓ, hℓ⟩ := Quotient.exists_rep (FundamentalGroup.toPath g)
  have hg : g = FundamentalGroup.fromPath ⟦ℓ⟧ := by rw [hℓ]
  rw [hg] at h ⊢
  have h' : (⟦hofibLoopAct (ptCorr q) q (basePt q) ℓ⟧ : ZerothHomotopy (hofib (ptCorr q) q)) =
      ⟦basePt q⟧ := h
  have hj := homotopic_of_joined (Quotient.exact h')
  exact Quotient.sound ((Path.Homotopic.symm ⟨Path.Homotopy.reflTrans ℓ⟩).trans hj)

/-- The representation on `R_0(F)`, at the function `δ` and the constant path: the value is `1`
for `g = 1` and `0` for every other `g` (the trivial representation would give `1` always).
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem hofibComponentRep_delta (q : X × Y) (g : FundamentalGroup (X × Y) q) :
    hofibComponentRep ℤ (ptCorr q) q g (delta q) ⟦basePt q⟧ = if g = 1 then 1 else 0 := by
  let _ := hofibComponentAction (ptCorr q) q
  change delta q (g⁻¹ • (show ZerothHomotopy (hofib (ptCorr q) q) from ⟦basePt q⟧)) = _
  by_cases hg : g = 1
  · rw [if_pos hg, hg, inv_one, one_smul, delta_self]
  · rw [if_neg hg]
    exact Pi.single_eq_of_ne (fun h => hg (inv_eq_one.mp (eq_one_of_smul_basePt q g⁻¹ h))) _

/-- The loops of `X` at `q.1` as loops `(ℓ, 1)` of `X × Y` at `q`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
abbrev inl (q : X × Y) : FundamentalGroup X q.1 →* FundamentalGroup (X × Y) q :=
  FundamentalGroup.map ((ContinuousMap.id X).prodMk (ContinuousMap.const X q.2)) q.1

/-- The loops of `Y` at `q.2` as loops `(1, m)` of `X × Y` at `q`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
abbrev inr (q : X × Y) : FundamentalGroup Y q.2 →* FundamentalGroup (X × Y) q :=
  FundamentalGroup.map ((ContinuousMap.const Y q.1).prodMk (ContinuousMap.id Y)) q.2

/-- A loop `ℓ` of `X` at `q.1` is trivial as soon as the loop `(ℓ, 1)` of `X × Y` is.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem eq_one_of_map_inl (q : X × Y) (g : FundamentalGroup X q.1) (h : inl q g = 1) :
    g = 1 := by
  induction g using Quotient.inductionOn with | h ℓ => ?_
  have h' : (ℓ.map ((ContinuousMap.id X).prodMk (ContinuousMap.const X q.2)).continuous).Homotopic
      (Path.refl q) := Quotient.exact h
  exact Quotient.sound (h'.map ContinuousMap.fst)

/-- A loop `m` of `Y` at `q.2` is trivial as soon as the loop `(1, m)` of `X × Y` is.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem eq_one_of_map_inr (q : X × Y) (g : FundamentalGroup Y q.2) (h : inr q g = 1) :
    g = 1 := by
  induction g using Quotient.inductionOn with | h m => ?_
  have h' : (m.map ((ContinuousMap.const Y q.1).prodMk (ContinuousMap.id Y)).continuous).Homotopic
      (Path.refl q) := Quotient.exact h
  exact Quotient.sound (h'.map ContinuousMap.snd)

/-- The left action of a loop `ℓ` of `X` on `δ`, at the constant path: `1` if `ℓ` is trivial,
`0` otherwise.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem hofibLeftAction_delta (q : X × Y) (g : FundamentalGroup X q.1) :
    hofibLeftAction ℤ (ptCorr q) q (MonoidAlgebra.of ℤ _ g) (delta q) ⟦basePt q⟧ =
      if g = 1 then 1 else 0 := by
  rw [hofibLeftAction, MonoidAlgebra.lift_of]
  refine (hofibComponentRep_delta q (inl q g)).trans ?_
  by_cases hg : g = 1
  · rw [if_pos hg, if_pos (by rw [hg, map_one])]
  · rw [if_neg hg, if_neg (fun h => hg (eq_one_of_map_inl q g h))]

/-- The right action of a loop `m` of `Y` on `δ`, at the constant path: `1` if `m` is trivial,
`0` otherwise.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem hofibRightAction_delta (q : X × Y) (g : FundamentalGroup Y q.2) :
    (hofibRightAction ℤ (ptCorr q) q (MonoidAlgebra.of ℤ _ g)).unop (delta q) ⟦basePt q⟧ =
      if g = 1 then 1 else 0 := by
  rw [hofibRightAction, MonoidAlgebra.lift_of]
  refine (hofibComponentRep_delta q (inr q g⁻¹)).trans ?_
  by_cases hg : g = 1
  · rw [if_pos hg, if_pos (by rw [hg, inv_one, map_one])]
  · rw [if_neg hg, if_neg (fun h => hg (inv_eq_one.mp (eq_one_of_map_inr q g⁻¹ h)))]

/-- The class of the loop winding once around the circle is not trivial.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem generator_ne_one :
    Circle.fundamentalGroupEquivZMultiples.symm
      (MulOpposite.op (Multiplicative.ofAdd ⟨2 * Real.pi, AddSubgroup.mem_zmultiples _⟩)) ≠ 1 := by
  intro h
  have h' := congrArg Circle.fundamentalGroupEquivZMultiples h
  rw [MulEquiv.apply_symm_apply, map_one, MulOpposite.op_eq_one_iff, ofAdd_eq_one] at h'
  have h'' := congrArg Subtype.val h'
  simp [Real.pi_ne_zero] at h''

/-- At every point of the circle there is a non-trivial loop class.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem exists_ne_one (x₀ : Circle) : ∃ g : FundamentalGroup Circle x₀, g ≠ 1 :=
  ⟨FundamentalGroup.fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath 1 x₀)
      (Circle.fundamentalGroupEquivZMultiples.symm
        (MulOpposite.op (Multiplicative.ofAdd ⟨2 * Real.pi, AddSubgroup.mem_zmultiples _⟩))),
    fun h => generator_ne_one ((MulEquiv.map_eq_one_iff _).mp h)⟩

/-- On the circle, the representation of `π₁(S¹ × S¹, q)` on `R_0(F)` is not trivial: some `g`
moves `δ`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem hofibComponentRep_circle_ne (q : Circle × Circle) :
    ∃ g, hofibComponentRep ℤ (ptCorr q) q g (delta q) ≠ delta q := by
  obtain ⟨g, hg⟩ := exists_ne_one q.1
  refine ⟨inl q g, fun h => ?_⟩
  have h1 := (hofibComponentRep_delta q (inl q g)).symm.trans (congrFun h ⟦basePt q⟧)
  rw [if_neg (fun h' => hg (eq_one_of_map_inl q g h')), delta_self] at h1
  exact zero_ne_one h1

/-- On the circle, at the base points of any two components, some loop class `g` at the base
point of `c_X`, as the element `Pi.single c_X [g]` of `R_1(S¹)`, moves `δ` under the left action.
Under the augmentation action that element acts as the identity: this action is not that one.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem componentBimoduleLeft_circle_ne (cX cY : ZerothHomotopy Circle) :
    ∃ g : FundamentalGroup Circle (basepoint cX),
      componentBimoduleLeft ℤ cX cY (ptCorr (basepoint cX, basepoint cY))
        (Pi.single cX (MonoidAlgebra.of ℤ _ g))
        (delta (basepoint cX, basepoint cY)) ≠ delta (basepoint cX, basepoint cY) := by
  obtain ⟨g, hg⟩ := exists_ne_one (basepoint cX)
  refine ⟨g, fun h => ?_⟩
  rw [componentBimoduleLeft, AlgHom.comp_apply, Pi.evalAlgHom_apply, Pi.single_eq_same] at h
  have h1 := (hofibLeftAction_delta (basepoint cX, basepoint cY) g).symm.trans
    (congrFun h ⟦basePt (basepoint cX, basepoint cY)⟧)
  rw [if_neg hg, delta_self] at h1
  exact zero_ne_one h1

/-- On the circle, at the base points of any two components, some loop class `g` at the base
point of `c_Y`, as the element `Pi.single c_Y [g]` of `R_1(S¹)`, moves `δ` under the right action.
Under the augmentation action that element acts as the identity: this action is not that one.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem componentBimoduleRight_circle_ne (cX cY : ZerothHomotopy Circle) :
    ∃ g : FundamentalGroup Circle (basepoint cY),
      (componentBimoduleRight ℤ cX cY (ptCorr (basepoint cX, basepoint cY))
        (Pi.single cY (MonoidAlgebra.of ℤ _ g))).unop
        (delta (basepoint cX, basepoint cY)) ≠ delta (basepoint cX, basepoint cY) := by
  obtain ⟨g, hg⟩ := exists_ne_one (basepoint cY)
  refine ⟨g, fun h => ?_⟩
  rw [componentBimoduleRight, AlgHom.comp_apply, Pi.evalAlgHom_apply, Pi.single_eq_same] at h
  have h1 := (hofibRightAction_delta (basepoint cX, basepoint cY) g).symm.trans
    (congrFun h ⟦basePt (basepoint cX, basepoint cY)⟧)
  rw [if_neg hg, delta_self] at h1
  exact zero_ne_one h1

/-- Other factors act by zero on the left: an element of `R_1(X)` that lives in the factor of a
component `c` other than `c_X` acts on `R_0(F)` as zero.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem componentBimoduleLeft_single_of_ne {C : Type*} [TopologicalSpace C]
    (cX cX' : ZerothHomotopy X) (cY : ZerothHomotopy Y) (h : cX ≠ cX') (c : C(C, X × Y))
    (a : MonoidAlgebra ℤ (FundamentalGroup X (basepoint cX'))) :
    componentBimoduleLeft ℤ cX cY c (Pi.single cX' a) = 0 := by
  rw [componentBimoduleLeft, AlgHom.comp_apply, Pi.evalAlgHom_apply, Pi.single_eq_of_ne h,
    map_zero]

/-- Other factors act by zero on the right: an element of `R_1(Y)` that lives in the factor of a
component `c` other than `c_Y` acts on `R_0(F)` as zero.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem componentBimoduleRight_single_of_ne {C : Type*} [TopologicalSpace C]
    (cX : ZerothHomotopy X) (cY cY' : ZerothHomotopy Y) (h : cY ≠ cY') (c : C(C, X × Y))
    (b : MonoidAlgebra ℤ (FundamentalGroup Y (basepoint cY'))) :
    componentBimoduleRight ℤ cX cY c (Pi.single cY' b) = 0 := by
  rw [componentBimoduleRight, AlgHom.comp_apply, Pi.evalAlgHom_apply, Pi.single_eq_of_ne h,
    map_zero]

/-- The path component of `b` in the two-point discrete space `Bool`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
def boolComp (b : Bool) : ZerothHomotopy Bool := ⟦b⟧

/-- `Bool` has two path components: a path in a discrete space is constant.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem boolComp_true_ne_false : boolComp true ≠ boolComp false := by
  intro h
  obtain ⟨γ⟩ := Quotient.exact h
  have := PreconnectedSpace.constant inferInstance γ.continuous (x := 0) (y := 1)
  simp at this

/-- The function `δ` is not zero.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem delta_ne_zero (q : X × Y) : delta q ≠ 0 := fun h => by
  have := delta_self q
  rw [h] at this
  exact zero_ne_one this

/-- On `X = Y = Bool` (two components; the loop groups are trivial, so this theorem tests only the
vanishing of other factors): with `c_X` the component of `true`, the element `1` of the factor of
`false` kills the non-zero `δ`, while the unit of `R_1(Bool)` fixes it.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem componentBimoduleLeft_bool (cY : ZerothHomotopy Bool) :
    componentBimoduleLeft ℤ (boolComp true) cY (ptCorr (basepoint (boolComp true), basepoint cY))
        (Pi.single (boolComp false) 1) (delta (basepoint (boolComp true), basepoint cY)) = 0 ∧
      componentBimoduleLeft ℤ (boolComp true) cY
        (ptCorr (basepoint (boolComp true), basepoint cY)) 1
        (delta (basepoint (boolComp true), basepoint cY)) =
        delta (basepoint (boolComp true), basepoint cY) ∧
      delta (basepoint (boolComp true), basepoint cY) ≠ 0 := by
  refine ⟨?_, by rw [map_one]; rfl, delta_ne_zero _⟩
  rw [componentBimoduleLeft_single_of_ne _ _ _ boolComp_true_ne_false]
  rfl

/-- On `X = Y = Bool`, with `c_Y` the component of `true`: the element `1` of the factor of
`false` acts on the right by killing the non-zero `δ`, while the unit of `R_1(Bool)` fixes it.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem componentBimoduleRight_bool (cX : ZerothHomotopy Bool) :
    (componentBimoduleRight ℤ cX (boolComp true)
        (ptCorr (basepoint cX, basepoint (boolComp true)))
        (Pi.single (boolComp false) 1)).unop (delta (basepoint cX, basepoint (boolComp true))) =
        0 ∧
      (componentBimoduleRight ℤ cX (boolComp true)
        (ptCorr (basepoint cX, basepoint (boolComp true))) 1).unop
        (delta (basepoint cX, basepoint (boolComp true))) =
        delta (basepoint cX, basepoint (boolComp true)) ∧
      delta (basepoint cX, basepoint (boolComp true)) ≠ 0 := by
  refine ⟨?_, by rw [map_one]; rfl, delta_ne_zero _⟩
  rw [componentBimoduleRight_single_of_ne _ _ _ boolComp_true_ne_false]
  rfl

/-- The sliding path runs backwards along `δ`: at `s = 1/2`, time `1/4`, it is at
`c (δ (3/8))` (running forwards, `c (δ (s t))`, would give `c (δ (1/8))`).
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem slideBack_value {C : Type*} [TopologicalSpace C] (c : C(C, X × Y)) {x x' : C}
    (δ : Path x x') :
    slideBack c δ ⟨1 / 2, by norm_num, by norm_num⟩ ⟨1 / 4, by norm_num, by norm_num⟩ =
      c (δ ⟨3 / 8, by norm_num, by norm_num⟩) := by
  change c (δ (_ * unitInterval.symm _)) = _
  refine congrArg c (congrArg δ (Subtype.ext ?_))
  show (1 / 2 : ℝ) * (1 - 1 / 4) = 3 / 8
  norm_num

/-- For the point correspondence, `π₀ F` is `π₁(X × Y, q)`: the orbit map
`g ↦ g · ⟦const⟧` is a bijection (free by `eq_one_of_smul_basePt`, onto by the transitivity of
the action). This is `(π₁X × π₁Y)/π₁(pt)`, the printed anti-diagonal quotient on components.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem orbit_bijective (q : X × Y) :
    Function.Bijective fun g : FundamentalGroup (X × Y) q =>
      (hofibComponentAction (ptCorr q) q).smul g ⟦basePt q⟧ := by
  let _ := hofibComponentAction (ptCorr q) q
  constructor
  · intro g h hgh
    have hgh' : g • (show ZerothHomotopy (hofib (ptCorr q) q) from ⟦basePt q⟧) =
        h • (show ZerothHomotopy (hofib (ptCorr q) q) from ⟦basePt q⟧) := hgh
    have h1 : (h⁻¹ * g) • (show ZerothHomotopy (hofib (ptCorr q) q) from ⟦basePt q⟧) =
        ⟦basePt q⟧ := by
      rw [mul_smul, hgh', inv_smul_smul]
    exact (inv_mul_eq_one.mp (eq_one_of_smul_basePt q _ h1)).symm
  · intro z
    induction z using Quotient.inductionOn with | h F => ?_
    exact hofibComponentAction_exists_smul_eq (ptCorr q) q F (basePt q)

end HomotopyGaugeTheory.ComponentBimoduleSanity
