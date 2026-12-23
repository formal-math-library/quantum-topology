import Canon.AlgebraicTopology.Spectrum.Diagram.Linear
import Mathlib.Topology.Homotopy.Affine

universe u

open CategoryTheory Topology unitInterval ContinuousMap PointedTop

noncomputable section

namespace ContinuousMap.LinearSanity

/-- A map between subsingletons out of a nonempty type is bijective. -/
theorem bijective_of_subsingleton {α β : Sort*} [Subsingleton α] [Subsingleton β] [Nonempty α]
    (e : α → β) : Function.Bijective e :=
  ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨Classical.arbitrary α, Subsingleton.elim _ _⟩⟩

/-- In a discrete space, points joined by a path are equal. -/
theorem eq_of_joined {Z : Type*} [TopologicalSpace Z] [DiscreteTopology Z] {a b : Z}
    (h : Joined a b) : a = b := by
  obtain ⟨γ⟩ := h
  have := PreconnectedSpace.constant inferInstance γ.continuous (x := 0) (y := 1)
  simpa only [Path.source, Path.target] using this

/-- A retract of `ℝ` has trivial homotopy groups (straight-line homotopy in `ℝ`). -/
theorem subsingleton_homotopyGroup_of_retract {Z : Type*} [TopologicalSpace Z] (φ : C(Z, ℝ))
    (ψ : C(ℝ, Z)) (h : ∀ z, ψ (φ z) = z) (n : ℕ) (z : Z) : Subsingleton (π_ n Z z) := by
  refine ⟨fun a b => Quotient.inductionOn₂ a b fun p q => Quotient.sound ?_⟩
  let H : (φ.comp p.1).HomotopyRel (φ.comp q.1) (Cube.boundary (Fin n)) :=
    { toHomotopy := Homotopy.affine _ _
      prop' := fun t y hy => by simp [GenLoop.boundary p y hy, GenLoop.boundary q y hy] }
  have H' := H.compContinuousMap ψ
  rw [show ψ.comp (φ.comp p.1) = p.1 from ContinuousMap.ext fun _ => h _,
    show ψ.comp (φ.comp q.1) = q.1 from ContinuousMap.ext fun _ => h _] at H'
  exact Nonempty.intro H'

/-- Every map from a nonempty retract of `ℝ` to a subsingleton is a weak equivalence. -/
theorem isWeakHomotopyEquiv_of_retract {Z W : Type*} [TopologicalSpace Z] [TopologicalSpace W]
    [Nonempty Z] (hW : Subsingleton W) (φ : C(Z, ℝ)) (ψ : C(ℝ, Z)) (h : ∀ z, ψ (φ z) = z)
    (e : C(Z, W)) : e.IsWeakHomotopyEquiv := by
  have : Subsingleton (ZerothHomotopy Z) := ⟨fun a b => Quotient.inductionOn₂ a b fun x y =>
    Quotient.sound (show Joined x y by
      simpa only [h] using (PathConnectedSpace.joined (φ x) (φ y)).map ψ.continuous)⟩
  have : Subsingleton (ZerothHomotopy W) :=
    ⟨fun a b => Quotient.inductionOn₂ a b fun x y => congrArg _ (Subsingleton.elim x y)⟩
  refine ⟨bijective_of_subsingleton _, fun n z => ?_⟩
  have h1 : Subsingleton (π_ n Z z) := subsingleton_homotopyGroup_of_retract φ ψ h n z
  have h2 : Subsingleton (π_ n W (e z)) := ⟨fun a b => Quotient.inductionOn₂ a b fun _ _ =>
    congrArg _ (Subtype.ext (ContinuousMap.ext fun _ => Subsingleton.elim _ _))⟩
  exact @bijective_of_subsingleton _ _ h1 h2 ⟨Quotient.mk _ GenLoop.const⟩ _

/-- The one-point space is a retract of `ℝ`. -/
theorem isWeakHomotopyEquiv_of_subsingleton {Z W : Type*} [TopologicalSpace Z]
    [TopologicalSpace W] (z₀ : Z) (hZ : Subsingleton Z) (hW : Subsingleton W) (e : C(Z, W)) :
    e.IsWeakHomotopyEquiv :=
  have : Nonempty Z := ⟨z₀⟩
  isWeakHomotopyEquiv_of_retract hW (const Z 0) (const ℝ z₀) (fun _ => Subsingleton.elim _ _) e

/-- The double mapping cylinder of the point, `∗ ∪ I ∪ ∗`. -/
abbrev cylPt : Type := DoubleMappingCylinder (ContinuousMap.id PUnit.{1}) (ContinuousMap.id PUnit)

/-- `∗ ∪ I ∪ ∗ → ℝ`: `0`, `t`, `1`. -/
def cylPtToReal : C(cylPt, ℝ) :=
  ⟨Quot.lift (Sum.elim (fun _ => 0) (Sum.elim (fun p => (p.2 : ℝ)) (fun _ => 1))) (by
      rintro _ _ (⟨z, rfl, rfl⟩ | ⟨z, rfl, rfl⟩) <;> simp),
    continuous_quot_lift _ (continuous_const.sumElim
      ((continuous_subtype_val.comp continuous_snd).sumElim continuous_const))⟩

/-- `ℝ → ∗ ∪ I ∪ ∗`, `r ↦ (∗, clamp r)`. -/
def realToCylPt : C(ℝ, cylPt) :=
  ⟨fun r => Quot.mk _ (.inr (.inl (PUnit.unit, Set.projIcc 0 1 zero_le_one r))),
    continuous_quot_mk.comp (continuous_inr.comp (continuous_inl.comp
      (continuous_const.prodMk continuous_projIcc)))⟩

/-- Test (strict pushout of the cofibration `id : ∗ → ∗`): the square of points is homotopy
cocartesian; `M(id, id) = ∗ ∪ I ∪ ∗ ≃ ∗`.
Catalogue: ht-def-homotopy-pushout-square-and-homotopy-pullback-square. -/
theorem isHomotopyPushout_punit :
    IsHomotopyPushout (ContinuousMap.id PUnit.{1}) (ContinuousMap.id PUnit.{1})
      (ContinuousMap.id PUnit.{1}) (ContinuousMap.id PUnit.{1}) := by
  refine ⟨rfl, isWeakHomotopyEquiv_of_retract (Z := cylPt) inferInstance cylPtToReal
    realToCylPt ?_ _⟩
  · intro m
    induction m using Quot.ind with
    | mk m =>
      rcases m with ⟨⟩ | ⟨⟨⟩, t⟩ | ⟨⟩
      · show Quot.mk _ (Sum.inr (Sum.inl (PUnit.unit, Set.projIcc (0 : ℝ) 1 zero_le_one 0))) = _
        rw [Set.projIcc_left]
        exact Quot.sound (Or.inl ⟨PUnit.unit, rfl, rfl⟩)
      · show Quot.mk _ (Sum.inr (Sum.inl (PUnit.unit, Set.projIcc (0 : ℝ) 1 zero_le_one t))) = _
        rw [Set.projIcc_val]
      · show Quot.mk _ (Sum.inr (Sum.inl (PUnit.unit, Set.projIcc (0 : ℝ) 1 zero_le_one 1))) = _
        rw [Set.projIcc_right]
        exact Quot.sound (Or.inr ⟨PUnit.unit, rfl, rfl⟩)

/-- The square `∗ → ∗`, `∗ → ∗`, both `∗ → S⁰ = Bool` at `true`. -/
abbrev constTrue : C(PUnit.{1}, Bool) := const PUnit true

/-- Non-instance: the square `∗ = ∗`, `∗ → Bool ← ∗` (both at `true`) is not homotopy cocartesian:
`M = ∗ ∪ I ∪ ∗` misses the component `false` of `Bool`.
Catalogue: ht-def-homotopy-pushout-square-and-homotopy-pullback-square. -/
theorem not_isHomotopyPushout_constTrue :
    ¬ IsHomotopyPushout (ContinuousMap.id PUnit.{1}) (ContinuousMap.id PUnit.{1}) constTrue
      constTrue := by
  rintro ⟨h, ⟨-, hs⟩, -⟩
  obtain ⟨c, hc⟩ := hs (ZerothHomotopy.mk false)
  induction c using ZerothHomotopy.rec with
  | mk m =>
    have hm : DoubleMappingCylinder.desc _ _ _ _ h m = true := by
      induction m using Quot.ind with
      | mk m => rcases m with ⟨⟩ | ⟨⟨⟩, t⟩ | ⟨⟩ <;> rfl
    have := eq_of_joined (Quotient.exact hc : Joined _ false)
    exact absurd (hm.symm.trans this) (by decide)

/-- Test (strict pullback of the fibration `∗ → Bool` along itself): the square `∗ = ∗`,
`∗ → Bool ← ∗` (both at `true`) is homotopy cartesian: `P = ΩBool` at `true` is a point.
Catalogue: ht-def-homotopy-pushout-square-and-homotopy-pullback-square. -/
theorem isHomotopyPullback_constTrue :
    IsHomotopyPullback (ContinuousMap.id PUnit.{1}) (ContinuousMap.id PUnit.{1}) constTrue
      constTrue := by
  refine ⟨rfl, isWeakHomotopyEquiv_of_subsingleton PUnit.unit inferInstance ⟨fun p q => ?_⟩ _⟩
  have key : ∀ (γ : C(I, Bool)) (t : I), γ 0 = true → γ t = true := fun γ t h0 =>
    (PreconnectedSpace.constant inferInstance γ.continuous (x := t) (y := 0)).trans h0
  refine Subtype.ext (Prod.ext (ContinuousMap.ext fun t => ?_)
    (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)))
  rw [key _ t p.2.1, key _ t q.2.1]

/-- The empty apex `∅ → ∗`. -/
abbrev fromEmpty : C(Empty, PUnit.{1}) := ⟨fun e => e.elim, continuous_of_discreteTopology⟩

/-- Non-instance (strict pullback that is not a homotopy pullback): `∅ → ∗`, `∅ → ∗`,
`0 : ∗ → I`, `1 : ∗ → I` is not homotopy cartesian: `P(0, 1)` contains the path `id`.
Catalogue: ht-def-homotopy-pushout-square-and-homotopy-pullback-square. -/
theorem not_isHomotopyPullback_empty :
    ¬ IsHomotopyPullback fromEmpty fromEmpty (const PUnit.{1} (0 : I)) (const PUnit.{1} 1) := by
  rintro ⟨h, ⟨-, hs⟩, -⟩
  obtain ⟨c, -⟩ := hs (ZerothHomotopy.mk ⟨(ContinuousMap.id I, PUnit.unit, PUnit.unit), rfl, rfl⟩)
  induction c using ZerothHomotopy.rec with
  | mk e => exact e.elim

end ContinuousMap.LinearSanity

namespace PointedTop.LinearSanity

open ContinuousMap.LinearSanity

/-- The constant W-space at the point (the zero W-space). -/
def ptFunctor : ContinuousFunctorOn.{0, 0} IsFiniteCW where
  toFunctor := (Functor.const _).obj ⟨PUnit, PUnit.unit⟩
  continuous_map _ _ _ _ _ _ _ _ :=
    continuous_of_const fun _ _ => Subsingleton.elim (α := PUnit) _ _
  map_const _ _ := Subtype.ext (ContinuousMap.ext fun _ => Subsingleton.elim (α := PUnit) _ _)

/-- Degenerate case: the zero W-space `A ↦ ∗` is linear.
Catalogue: ht-def-linear-functor-excisive-functor-goodwillie-calculus-sense. -/
theorem isLinear_ptFunctor : ptFunctor.IsLinear := fun _ _ _ _ _ _ _ _ _ =>
  ⟨ContinuousMap.ext fun _ => Subsingleton.elim (α := PUnit) _ _,
    isWeakHomotopyEquiv_of_subsingleton PUnit.unit ⟨fun _ _ => Subsingleton.elim (α := PUnit) _ _⟩
      ⟨fun _ _ => Subtype.ext (Prod.ext (ContinuousMap.ext fun _ => Subsingleton.elim (α := PUnit) _ _)
        (Prod.ext (Subsingleton.elim (α := PUnit) _ _) (Subsingleton.elim (α := PUnit) _ _)))⟩ _⟩

/-- A finite discrete based space carries a finite CW structure. -/
theorem isFiniteCW_of_discrete (Z : PointedTop.{0}) [DiscreteTopology Z] [Finite Z] :
    IsFiniteCW Z := by
  refine ⟨inferInstance, CWComplex.ofDiscreteTopology, ?_⟩
  refine { eventually_isEmpty_cell := Filter.eventually_atTop.2 ⟨1, fun n hn => ?_⟩,
           finite_cell := fun n => ?_ }
  · cases n with
    | zero => omega
    | succ m => exact (inferInstance : IsEmpty PEmpty.{1})
  · cases n with
    | zero => exact (inferInstance : Finite (Set.univ : Set Z))
    | succ m => exact (inferInstance : Finite PEmpty.{1})

/-- The inclusion `W → T` as a W-space. -/
def inclusion : ContinuousFunctorOn.{0, 0} IsFiniteCW where
  toFunctor := ObjectProperty.ι _
  continuous_map _ _ _ _ _ _ _ hf := hf
  map_const _ _ := rfl

/-- The tree square of discrete spaces: `A = {0, 1, 2}`, `X = B = Bool`, `Y = ∗`,
`i = (false, true, false)`, `f = (false, false, true)`; `M(i, f)` is the path
`true_X — false_B — false_X — true_B` of three edges. -/
abbrev iT : C(Fin 3, Bool) := ⟨![false, true, false], continuous_of_discreteTopology⟩

/-- The second leg of the tree square. -/
abbrev fT : C(Fin 3, Bool) := ⟨![false, false, true], continuous_of_discreteTopology⟩

/-- The double mapping cylinder of the tree square. -/
abbrev cylT : Type := DoubleMappingCylinder iT fT

/-- `M(iT, fT) → ℝ`, parametrising the path by `[0, 3]`. -/
def cylTToReal : C(cylT, ℝ) :=
  ⟨Quot.lift (Sum.elim (fun x : Bool => if x then 0 else 2)
      (Sum.elim (fun p : Fin 3 × I => ![2 - (p.2 : ℝ), p.2, 2 + p.2] p.1)
        (fun b : Bool => if b then 3 else 1))) (by
      rintro _ _ (⟨a, rfl, rfl⟩ | ⟨a, rfl, rfl⟩) <;> fin_cases a <;> norm_num),
    continuous_quot_lift _ (continuous_of_discreteTopology.sumElim
      ((continuous_prod_of_discrete_left.2 fun a => by
        fin_cases a <;> simp <;> fun_prop).sumElim continuous_of_discreteTopology))⟩

/-- The cylinder of `a ∈ A` at the clamped parameter `r`. -/
def cT (a : Fin 3) : C(ℝ, cylT) :=
  ⟨fun r => Quot.mk _ (.inr (.inl (a, Set.projIcc 0 1 zero_le_one r))),
    continuous_quot_mk.comp (continuous_inr.comp (continuous_inl.comp
      (continuous_const.prodMk continuous_projIcc)))⟩

theorem cT_coe (a : Fin 3) (t : I) : cT a t = Quot.mk _ (.inr (.inl (a, t))) := by
  show Quot.mk _ (Sum.inr (Sum.inl (a, Set.projIcc (0 : ℝ) 1 zero_le_one t))) = _
  rw [Set.projIcc_val]

theorem cT_zero (a : Fin 3) : cT a 0 = Quot.mk _ (.inl (iT a)) := by
  rw [show (0 : ℝ) = ((0 : I) : ℝ) from rfl, cT_coe]
  exact Quot.sound (Or.inl ⟨a, rfl, rfl⟩)

theorem cT_one (a : Fin 3) : cT a 1 = Quot.mk _ (.inr (.inr (fT a))) := by
  rw [show (1 : ℝ) = ((1 : I) : ℝ) from rfl, cT_coe]
  exact Quot.sound (Or.inr ⟨a, rfl, rfl⟩)

/-- `ℝ → M(iT, fT)`: edge `1` on `r ≤ 1`, edge `0` reversed on `[1, 2]`, edge `2` on `r ≥ 2`. -/
def realToCylT : C(ℝ, cylT) :=
  ⟨fun r => if r ≤ 1 then cT 1 r else if r ≤ 2 then cT 0 (2 - r) else cT 2 (r - 2), by
    refine Continuous.if_le (cT 1).continuous (Continuous.if_le
      ((cT 0).continuous.comp (by fun_prop)) ((cT 2).continuous.comp (by fun_prop))
      continuous_id continuous_const ?_) continuous_id continuous_const ?_
    · intro r (hr : r = 2)
      subst hr
      norm_num [cT_zero]
      rfl
    · intro r (hr : r = 1)
      subst hr
      norm_num [cT_one]⟩

theorem realToCylT_apply (r : ℝ) : realToCylT r =
    if r ≤ 1 then cT 1 r else if r ≤ 2 then cT 0 (2 - r) else cT 2 (r - 2) := rfl

theorem realToCylT_cylTToReal (m : cylT) : realToCylT (cylTToReal m) = m := by
  induction m using Quot.ind with
  | mk m =>
    rcases m with x | ⟨a, t⟩ | b
    · cases x
      · show realToCylT 2 = _
        rw [realToCylT_apply]
        norm_num [cT_zero]
      · show realToCylT 0 = _
        rw [realToCylT_apply]
        norm_num [cT_zero]
    · have h0 : (0 : ℝ) ≤ t := t.2.1
      have h1 : (t : ℝ) ≤ 1 := t.2.2
      fin_cases a
      · show realToCylT (2 - t) = _
        rw [realToCylT_apply]
        by_cases ht : (t : ℝ) = 1
        · have : t = 1 := Subtype.ext ht
          subst this
          norm_num [cT_one]
          symm
          exact Quot.sound (Or.inr ⟨0, rfl, rfl⟩)
        · rw [if_neg (fun h => ht (by linarith)), if_pos (by linarith), sub_sub_cancel, cT_coe]
          rfl
      · show realToCylT t = _
        rw [realToCylT_apply, if_pos h1, cT_coe]
        rfl
      · show realToCylT (2 + t) = _
        rw [realToCylT_apply, if_neg (by linarith)]
        by_cases ht : (t : ℝ) = 0
        · have : t = 0 := Subtype.ext ht
          subst this
          norm_num [cT_zero]
          symm
          exact Quot.sound (Or.inl ⟨2, rfl, rfl⟩)
        · rw [if_neg (fun h => ht (by linarith)), add_sub_cancel_left, cT_coe]
          rfl
    · cases b
      · show realToCylT 1 = _
        rw [realToCylT_apply]
        norm_num [cT_one]
      · show realToCylT 3 = _
        rw [realToCylT_apply]
        norm_num [cT_one]
        rfl

/-- The tree square is homotopy cocartesian: `M(iT, fT)` is an interval. -/
theorem isHomotopyPushout_tree :
    IsHomotopyPushout iT fT (ContinuousMap.const Bool (PUnit.unit : PUnit.{1})) (ContinuousMap.const Bool PUnit.unit) :=
  ⟨rfl, isWeakHomotopyEquiv_of_retract inferInstance cylTToReal realToCylT
    realToCylT_cylTToReal _⟩

/-- Non-instance: the inclusion `W → T` is not linear: the homotopy cocartesian tree square
(`A` three points, `X = B = S⁰`, `Y = ∗`) is not homotopy cartesian, as `A → P ≃ S⁰ × S⁰` misses
the component of `(true, true)`.
Catalogue: ht-def-linear-functor-excisive-functor-goodwillie-calculus-sense. -/
theorem not_isLinear_inclusion : ¬ inclusion.IsLinear := by
  intro hE
  have hA : IsFiniteCW (⟨Fin 3, 0⟩ : PointedTop.{0}) := isFiniteCW_of_discrete _
  have hX : IsFiniteCW (⟨Bool, false⟩ : PointedTop.{0}) := isFiniteCW_of_discrete _
  have hY : IsFiniteCW (⟨PUnit, PUnit.unit⟩ : PointedTop.{0}) := isFiniteCW_of_discrete _
  obtain ⟨_, ⟨-, hs⟩, -⟩ := hE (A := ⟨_, hA⟩) (X := ⟨_, hX⟩) (B := ⟨_, hX⟩) (Y := ⟨_, hY⟩)
    ⟨iT, rfl⟩ ⟨fT, rfl⟩ ⟨ContinuousMap.const Bool PUnit.unit, rfl⟩ ⟨ContinuousMap.const Bool PUnit.unit, rfl⟩
    isHomotopyPushout_tree
  obtain ⟨c, hc⟩ := hs (ZerothHomotopy.mk ⟨(ContinuousMap.const I PUnit.unit, true, true), rfl, rfl⟩)
  induction c using ZerothHomotopy.rec with
  | mk a =>
    have hp := eq_of_joined (Z := Bool × Bool) ((Quotient.exact hc : Joined _ _).map
      (f := fun p => ((p.1.2.1 : Bool), (p.1.2.2 : Bool))) (by fun_prop))
    have key : ∀ b : Fin 3, iT b = true → fT b = true → False := by decide
    exact key a (congrArg Prod.fst hp) (congrArg Prod.snd hp)

end PointedTop.LinearSanity

end
