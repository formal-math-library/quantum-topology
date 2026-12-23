/-
One even residual coordinate with a quadratic weight.
-/
import Canon.FieldTheory.BVBFV.BVPushforward.Sanity
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeriesPushforward.AcyclicPair

/-!
# One even residual coordinate

One component with one residual field of form degree one has a coordinate `z` of degree zero and
its odd conjugate.  The integral of `exp ((i/ħ) a z² / 2)` over the Lagrangian line of `z` is the
Fresnel integral, an odd power of `√ħ`.

## Main results

* `FieldTheoryResults.BVBFV.FresnelLine.gaussianIntegral_fresnel`: the Gaussian integral.
* `FieldTheoryResults.BVBFV.FresnelLine.comap_weight`: the restriction of the weight to the line.
-/

open scoped Manifold ContDiff
open Module

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV.FresnelLine

open _root_.BVBFV QuantisationTheory.BVBFV

/-- The form degree of the only residual field, so that its coordinate `z` has degree zero. -/
abbrev deg (_ : Unit) : ℕ := 1

/-- The unit vector of `z`. -/
def e (_ : Fin 1) : Bool × Unit × Unit → ℝ := Pi.single (true, (), ()) 1

/-- The vector dual to it. -/
def f (_ : Fin 1) : Bool × Unit × Unit → ℝ := Pi.single (false, (), ()) (-1)

/-- The Lagrangian line of `z`. -/
def line : Submodule ℝ (Bool × Unit × Unit → ℝ) := Submodule.span ℝ (Set.range e)

/-- The image of a space without residual coordinates. -/
def noImage {ρ' : Type} [IsEmpty ρ'] : Bool × Unit × ρ' → Bool × Unit × Unit → ℝ :=
  fun x => isEmptyElim x.2.2

theorem coordinatePairing_eq (n : ℕ) (v w : Bool × Unit × Unit → ℝ) :
    coordinatePairing n deg v w = -(v (false, (), ()) * w (true, (), ()) +
      v (true, (), ()) * w (false, (), ())) := by
  simp [coordinatePairing, koszulSign]

/-- The graded space of the residual coordinates. -/
private abbrev CoordinateSpace (κ : Type) {ρ : Type} (deg : ρ → ℕ) (k : ℤ) : Type :=
  {y : Bool × κ × ρ // coordinateDegree deg y = k} → ℝ

/-- The graded basis of the unit vectors. -/
private def unitBasis {ρ : Type} [Fintype ρ] (deg : ρ → ℕ) (κ : Type) [Fintype κ] :
    GradedBasis (CoordinateSpace κ deg) :=
  fun k => (Pi.basisFun ℝ {y : Bool × κ × ρ // coordinateDegree deg y = k}).reindex
    ((Pi.basisFun ℝ {y : Bool × κ × ρ // coordinateDegree deg y = k}).indexEquiv
      (Module.finBasis ℝ (CoordinateSpace κ deg k)))

section

variable {ρ' : Type} [IsEmpty ρ']

theorem isLagrangianFrame (n : ℕ) :
    IsLagrangianFrame n deg (noImage (ρ' := ρ')) line ![0] e f := by
  refine ⟨rfl, fun r y => ⟨fun h => ?_, fun h => ?_⟩, fun r x => isEmptyElim x.2.2,
    fun r s => ?_, ?_⟩
  · refine Pi.single_eq_of_ne (fun hy => h ?_) _
    rw [hy]; fin_cases r; simp [coordinateDegree]
  · refine Pi.single_eq_of_ne (fun hy => h ?_) _
    rw [hy]; fin_cases r; simp [coordinateDegree]
  · rw [coordinatePairing_eq, coordinatePairing_eq]
    simp [e, f, Subsingleton.elim r s]
  · refine eq_top_iff.2 fun v _ => ?_
    have hv : v = v (true, (), ()) • e 0 + (-v (false, (), ())) • f 0 := by
      funext ⟨b, ⟨⟩, ⟨⟩⟩
      cases b <;> simp [e, f]
    rw [hv]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl (Or.inr ⟨0, rfl⟩))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨0, rfl⟩)))

/-- The frame matched with the coordinates. -/
def frame : (Bool × Unit × ρ') ⊕ Fin 1 ⊕ Fin 1 ≃ Bool × Unit × Unit where
  toFun := Sum.elim (fun x => isEmptyElim x.2.2) (Sum.elim (fun _ => (true, (), ()))
    fun _ => (false, (), ()))
  invFun y := if y.1 then Sum.inr (Sum.inl 0) else Sum.inr (Sum.inr 0)
  left_inv := by
    rintro (x | r | r)
    · exact isEmptyElim x.2.2
    all_goals fin_cases r; simp
  right_inv := by rintro ⟨_ | _, ⟨⟩, ⟨⟩⟩ <;> simp

/-- **The line and its dual are a graded basis** with the Berezinian one. -/
theorem exists_gradedBasis [Fintype ρ'] (deg' : ρ' → ℕ) :
    ∃ v : GradedBasis (CoordinateSpace Unit deg),
      (∀ k, Set.range (v k) = (fun x => Sum.elim noImage (Sum.elim e f) x ∘ Subtype.val) ''
        {x | frameDegree deg' ![0] x = k}) ∧ |berezinian (unitBasis deg Unit) v| = 1 := by
  have hu (k : ℤ) : Set.range (unitBasis deg Unit k) =
      Set.range (Pi.basisFun ℝ {y : Bool × Unit × Unit // coordinateDegree deg y = k}) := by
    first
      | exact Basis.range_reindex _ _
      | (simp [unitBasis]; done)
      | (unfold unitBasis; rw [Basis.range_reindex])
  let s (k : ℤ) : ℝˣ := if k = 0 then 1 else -1
  have hs (k : ℤ) : |((s k : ℝˣ) : ℝ)| = 1 := by
    simp only [s]
    split_ifs <;> simp
  have hfr (x : (Bool × Unit × ρ') ⊕ Fin 1 ⊕ Fin 1) :
      coordinateDegree deg (frame x) = frameDegree deg' ![0] x := by
    rcases x with x | r | r
    · exact isEmptyElim x.2.2
    all_goals
      fin_cases r
      simp [frame, frameDegree, coordinateDegree]
  have hv (k : ℤ) (x : (Bool × Unit × ρ') ⊕ Fin 1 ⊕ Fin 1)
      (hx : coordinateDegree deg (frame x) = k) :
      (Sum.elim (noImage (ρ' := ρ')) (Sum.elim e f) x ∘ Subtype.val :
        {y : Bool × Unit × Unit // coordinateDegree deg y = k} → ℝ) = ((s k : ℝˣ) : ℝ) •
          Pi.basisFun ℝ {y : Bool × Unit × Unit // coordinateDegree deg y = k} ⟨frame x, hx⟩ := by
    funext ⟨⟨b, ⟨⟩, ⟨⟩⟩, hb⟩
    rw [Pi.smul_apply, Pi.basisFun_apply, Pi.single_apply, smul_eq_mul, Function.comp_apply]
    simp only [Subtype.mk.injEq]
    subst hx
    rcases x with x | r | r
    · exact isEmptyElim x.2.2
    all_goals cases b <;> simp [s, frame, e, f, coordinateDegree, Pi.single_apply]
  have hw (k : ℤ) (i) : (unitBasis deg Unit k).unitsSMul (fun _ => s k) i =
      ((s k : ℝˣ) : ℝ) • unitBasis deg Unit k i := Basis.unitsSMul_apply i
  refine ⟨fun k => (unitBasis deg Unit k).unitsSMul fun _ => s k, fun k => ?_, ?_⟩
  · refine Set.ext fun y => ⟨?_, ?_⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨⟨z, hz⟩, hi⟩ := (Set.ext_iff.1 (hu k) (unitBasis deg Unit k i)).1 ⟨i, rfl⟩
      obtain ⟨x, rfl⟩ := (frame (ρ' := ρ')).surjective z
      exact ⟨x, (hfr x).symm.trans hz, (hv k x hz).trans ((congrArg
        (fun w : {y : Bool × Unit × Unit // coordinateDegree deg y = k} → ℝ =>
          ((s k : ℝˣ) : ℝ) • w) hi).trans (hw k i).symm)⟩
    · rintro ⟨x, hx, rfl⟩
      have hz : coordinateDegree deg (frame x) = k := (hfr x).trans hx
      obtain ⟨i, hi⟩ := (Set.ext_iff.1 (hu k) _).2 ⟨⟨frame x, hz⟩, rfl⟩
      exact ⟨i, (hw k i).trans ((congrArg
        (fun w : {y : Bool × Unit × Unit // coordinateDegree deg y = k} → ℝ =>
          ((s k : ℝˣ) : ℝ) • w) hi).trans (hv k x hz).symm)⟩
  · have hd (k : ℤ) : |(unitBasis deg Unit k).det
        ((unitBasis deg Unit k).unitsSMul fun _ => s k)| = 1 := by
      rw [Basis.det_unitsSMul_self, Finset.abs_prod]
      exact Finset.prod_eq_one fun _ _ => hs k
    have hp {α : Type} (g : α → ℝ) (hg : ∀ a, |g a| = 1) : |∏ᶠ a, g a| = 1 :=
      finprod_induction (fun x : ℝ => |x| = 1) abs_one
        (fun x y hx hy => by simp only [abs_mul, hx, hy, one_mul]) hg
    unfold berezinian
    first
      | exact hp _ fun k => by simp only [abs_zpow, hd, one_zpow]
      | exact hp _ fun k => by split_ifs <;> simp only [abs_inv, hd, inv_one]
      | rw [abs_div, hp _ fun k => hd _, hp _ fun k => hd _, div_one]
      | rw [hd]

end

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {aPart : Set N} (a : ℝ)

/-- The coefficient of the action. -/
def coefficient (x y : Bool × Unit × Unit) : ℝ := if x.1 ∧ y.1 then a else 0

/-- The action `(i/ħ) a z² / 2`. -/
def action : List (compositeSpace n N Unit Unit aPart deg).Point → StateRing
  | [⟨Sum.inl x, v⟩, ⟨Sum.inl y, w⟩] => PowerSeries.C (hbarMonomial
      (Complex.I * ((show ℝ from v) * (show ℝ from w) * coefficient a x y : ℝ)) (-1))
  | _ => 0

theorem coefficient_spec (x y : Bool × Unit × Unit) :
    coefficient a x y = koszulSign ℝ (coordinateDegree deg x) (coordinateDegree deg y) *
        coefficient a y x ∧
      (coefficient a x y ≠ 0 → coordinateDegree deg x + coordinateDegree deg y = 0) := by
  obtain ⟨b, ⟨⟩, ⟨⟩⟩ := x
  obtain ⟨b', ⟨⟩, ⟨⟩⟩ := y
  cases b <;> cases b' <;> simp [coefficient, coordinateDegree, koszulSign]

theorem action_eq_zero (l : List (compositeSpace n N Unit Unit aPart deg).Point)
    (hl : l.length ≠ 2) : action (aPart := aPart) a l = 0 := by
  unfold action
  split
  · simp at hl
  · rfl

theorem action_nil :
    action a ([] : List (compositeSpace n N Unit Unit aPart deg).Point) = 0 := rfl

theorem action_mem : action (aPart := aPart) a ∈
    formalFunctions (compositeSpace n N Unit Unit aPart deg) StateRing := by
  have h : ∀ x y (v w : ℝ), action (n := n) (aPart := aPart) a [⟨Sum.inl x, v⟩, ⟨Sum.inl y, w⟩] =
      actionCoeff (v * w * coefficient a x y) := fun x y v w => (actionCoeff_apply _).symm
  have hadd : ∀ x y (v v' w : ℝ), action (n := n) (aPart := aPart) a
      [⟨Sum.inl x, (v + v' : ℝ)⟩, ⟨Sum.inl y, w⟩] = action a [⟨Sum.inl x, v⟩, ⟨Sum.inl y, w⟩] +
        action a [⟨Sum.inl x, v'⟩, ⟨Sum.inl y, w⟩] := fun x y v v' w => by
    rw [h, h, h, ← map_add]
    ring_nf
  have hsmul : ∀ x y (c v w : ℝ), action (n := n) (aPart := aPart) a
      [⟨Sum.inl x, (c * v : ℝ)⟩, ⟨Sum.inl y, w⟩] =
        c • action a [⟨Sum.inl x, v⟩, ⟨Sum.inl y, w⟩] := fun x y c v w => by
    rw [h, h, ← map_smul, smul_eq_mul]
    ring_nf
  have hswap : ∀ x y (v w : ℝ), action (n := n) (aPart := aPart) a
      [⟨Sum.inl x, v⟩, ⟨Sum.inl y, w⟩] =
        koszulSign StateRing (coordinateDegree deg x) (coordinateDegree deg y) *
          action a [⟨Sum.inl y, w⟩, ⟨Sum.inl x, v⟩] := fun x y v w => by
    rw [h, h, ← koszulSign_smul_actionCoeff]
    congr 1
    rw [(coefficient_spec a x y).1]
    ring
  refine mem_formalFunctionals_of_pairs (action_eq_zero a) ?_ ?_ ?_
  · rintro (x | x) v v' ⟨y | y, w⟩
    · exact hadd x y v v' w
    all_goals exact (add_zero (0 : StateRing)).symm
  · rintro (x | x) c v ⟨y | y, w⟩
    · exact hsmul x y c v w
    all_goals exact (smul_zero (M := ℝ) (A := StateRing) c).symm
  · rintro ⟨x | x, v⟩ ⟨y | y, w⟩
    · exact hswap x y v w
    all_goals exact (mul_zero _).symm

theorem twist_action (b : ℤ) :
    twist b (action (n := n) (N := N) (aPart := aPart) a) = action a := by
  refine twist_eq_self_of_hasDegree (hasDegree_zero_of_pairs
    (action_eq_zero (n := n) (N := N) (aPart := aPart) a) ?_) b
  rintro ⟨x | x, v⟩ ⟨y | y, w⟩ h
  · have h0 : coefficient a x y = 0 := by_contra fun h' => h ((coefficient_spec a x y).2 h')
    show PowerSeries.C (hbarMonomial (Complex.I * (_ * coefficient a x y : ℝ)) (-1)) = 0
    rw [h0]
    simp [hbarMonomial]
  all_goals rfl

/-- The weight `exp ((i/ħ) a z² / 2)`. -/
def weight : List (compositeSpace n N Unit Unit aPart deg).Point → StateRing :=
  exponential (action a) (action_nil a)

theorem weight_mem :
    weight a ∈ formalFunctions (compositeSpace n N Unit Unit aPart deg) StateRing := by
  rw [weight, exponential_eq_exp]
  exact exp_mem (action_mem a)

variable {ρ' : Type} [IsEmpty ρ'] {deg' : ρ' → ℕ}

/-- The residual coordinate of the line. -/
def lineIndex : (Bool × Unit × ρ') ⊕ Fin 1 → Bool × Unit × Unit
  | Sum.inl x => isEmptyElim x.2.2
  | Sum.inr _ => (true, (), ())

theorem coordinateDegree_lineIndex (r : Fin 1) :
    coordinateDegree deg (lineIndex (ρ' := ρ') (Sum.inr r)) = ![(0 : ℤ)] r := by
  fin_cases r
  simp [lineIndex, coordinateDegree]

/-- **The weight restricts to the Gaussian weight.** -/
theorem comap_weight :
    (frameMap n aPart deg deg' noImage ![0] e).comap (weight a) =
      exponential (quadraticExponent ![0] !![a] _) (quadraticExponent_nil _ _ _) := by
  funext l
  rw [comap_frameMap_single (κ := lineIndex) (fun x => isEmptyElim x.2.2)
    (fun r => by unfold e lineIndex; congr; exact Subsingleton.elim _ _)
    (fun x => isEmptyElim x.2.2) coordinateDegree_lineIndex (weight_mem a), weight,
    exponential_eq_exp, exponential_eq_exp,
    exp_comp_map _ (degree_frameVariable (fun x => isEmptyElim x.2.2) coordinateDegree_lineIndex)
      (twist_action a)]
  refine congrArg (fun S => exp S l) (funext fun l => ?_)
  by_cases hl : l.length = 2
  · obtain ⟨⟨(x | x) | r, v⟩, ⟨(y | y) | s, w⟩, rfl⟩ := List.length_eq_two.1 hl
    all_goals first
      | exact isEmptyElim x.2.2
      | exact isEmptyElim y.2.2
      | rfl
      | skip
    refine congrArg (fun t : ℝ => PowerSeries.C (hbarMonomial
      (Complex.I * ((show ℝ from v) * (show ℝ from w) * t : ℝ)) (-1))) ?_
    exact (congrArg₂ (!![a] : Matrix (Fin 1) (Fin 1) ℝ) (Subsingleton.elim (α := Fin 1) r 0)
      (Subsingleton.elim (α := Fin 1) s 0)).symm
  · refine (action_eq_zero a _ (by simpa using hl)).trans ?_
    unfold quadraticExponent
    split
    · simp at hl
    · rfl

/-- **The Gaussian integral over the line** is an odd power of `√ħ`. -/
theorem gaussianIntegral_fresnel {a ħ : ℝ} (ha : a ≠ 0) (hħ : 0 < ħ) :
    gaussianIntegral ![0] !![a] ħ = √(2 * Real.pi / |a|) *
      Complex.exp (Complex.I * Real.pi / 4 * ((SignType.sign a : SignType) : ℤ)) *
        (√ħ : ℂ) ^ (1 : ℤ) := by
  have h2 : ((2 * Real.pi * ħ : ℝ) : ℂ) ^ ((1 : ℂ) / 2) = (√(2 * Real.pi * ħ) : ℝ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    norm_num
  rw [BVPushforwardSanity.gaussianIntegral_one ha hħ, h2, Real.sqrt_div (by positivity),
    Real.sqrt_mul (by positivity), zpow_one]
  push_cast
  ring

/-- The expectation value of one is one. -/
theorem expectationValue_one {m : ℕ} (de : Fin m → ℤ) (q : GL (Fin m) ℝ) {W : GradedSpace.{0}}
    (l : List W.Point) :
    expectationValue de q W (one : _ → StateRing) l = PowerSeries.C (one l) := by
  have h1 : ∀ k, (wickContraction de (q : Matrix (Fin m) (Fin m) ℝ) W)^[k + 1]
      (one : _ → StateRing) = 0 := fun k => by
    induction k with
    | zero =>
      funext l
      simp [wickContraction, one]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      funext l
      simp [wickContraction]
  refine PowerSeries.ext fun k => ?_
  rw [expectationValue, PowerSeries.coeff_mk, PowerSeries.coeff_C]
  rcases k with _ | k
  · simp [one]
  · rw [h1, if_neg k.succ_ne_zero]
    simp

end FieldTheoryResults.BVBFV.FresnelLine
