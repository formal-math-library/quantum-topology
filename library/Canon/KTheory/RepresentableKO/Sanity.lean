/-
Tests for real K-theory by families of Fredholm operators.
-/
import Canon.KTheory.RepresentableKO
import Canon.Lemmas.KTheory.FredholmIndex
import Canon.Lemmas.FurtherNotions.FredholmPaths.CircleClasses
import Canon.Lemmas.FurtherNotions.FredholmPaths.Parity
import Canon.Lemmas.FurtherNotions.FredholmPaths.PathClasses
import Canon.Lemmas.FurtherNotions.FredholmPaths.PointClasses
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Tests for `FredholmFamily` and `KOClasses`

* `KO⁰` of a point is `ℤ`, by the index; in degrees not divisible by eight the index is zero.
* In degree `-1` the families over a point are paths between two invertible operators, which may
  be different; there are two classes, whereas complex K-theory has one.
* The identity and the left shift of `ℓ²` are families over any space, with indices zero and one, so
  a kernel can have real dimension one; the index is an invariant of the class; over a segment with
  invertible ends it vanishes.
* Classes pull back functorially and homotopic maps pull them back alike; different invertible
  families are identified; the degree enters modulo eight.
* A class over a disjoint union is a pair of classes, and the empty space has one class; over the
  circle two different classes agree at every point.
-/

noncomputable section

section Tests

open unitInterval Filter
open scoped Topology

namespace KTheory.RepresentableKOSanity

variable {q : ℕ} {X : Type} [TopologicalSpace X]

/-- A Fredholm operator as a constant family over `X × B⁰`. -/
def constFamily (X : Type) [TopologicalSpace X] {q : ℕ} (hq : q = 0)
    (u : RealHilbert →L[ℝ] RealHilbert) (hu : u.IsFredholm) : FredholmFamily q X where
  toMap := ContinuousMap.const _ u
  isFredholm _ := hu
  isUnit_of_norm_eq_one z h := by
    subst hq
    simp [Subsingleton.elim (z.2 : EuclideanSpace ℝ (Fin 0)) 0] at h

/-- The centre of the ball. -/
def centre (q : ℕ) : Metric.closedBall (0 : EuclideanSpace ℝ (Fin q)) 1 :=
  ⟨0, by simp⟩

/-- The index of a family along a connected space of parameters is constant. -/
theorem index_eq_of_connected {Z : Type*} [TopologicalSpace Z] [PreconnectedSpace Z]
    (f : C(Z, RealHilbert →L[ℝ] RealHilbert)) (hf : ∀ z, (f z).IsFredholm) (a b : Z) :
    index (f a) = index (f b) := by
  have h : IsLocallyConstant fun z => index (f z) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr fun z =>
      f.continuous.continuousAt.eventually (eventually_index_eq (hf z))
  exact h.apply_eq_of_preconnectedSpace a b

/-- The index at a point is an invariant of the class. -/
theorem homotopic_index : ∀ {q : ℕ} {F₀ F₁ : FredholmFamily q PUnit.{1}}, F₀.Homotopic F₁ →
    index (F₀.toMap (PUnit.unit, centre q)) = index (F₁.toMap (PUnit.unit, centre q)) := by
  rintro q F₀ F₁ ⟨F, rfl, rfl⟩
  exact index_eq_of_connected ⟨fun t : I => F.toMap ((PUnit.unit, t), centre q), by fun_prop⟩
    (fun t => F.isFredholm _) 0 1

/-- The invariant on classes over the point. -/
def classIndex {n : ℤ} : KOClasses n PUnit.{1} → ℤ :=
  Quot.lift (fun F => index (F.toMap (PUnit.unit, centre _))) fun _ _ h => homotopic_index h

theorem koShift_zero : koShift 0 = 0 := rfl

/-- The class of the left shift is not that of the identity. -/
theorem exists_ne : ∃ a b : KOClasses 0 PUnit.{1}, a ≠ b := by
  refine ⟨Quot.mk _ (constFamily _ koShift_zero leftShift isFredholm_leftShift),
    Quot.mk _ (constFamily _ koShift_zero 1 (ContinuousLinearMap.IsFredholm.of_isQuasiInverse
      (v := 1) ⟨by simp [LinearMap.IsLeftQuasiInverse]; rfl,
        by simp [LinearMap.IsRightQuasiInverse]; rfl⟩)), fun h => ?_⟩
  have e : index leftShift = index (1 : RealHilbert →L[ℝ] RealHilbert) := congrArg classIndex h
  rw [index_leftShift, index_of_isUnit isUnit_one] at e
  exact one_ne_zero e

/-- **`KO⁰` of a point is `ℤ`**: every integer is the index of exactly one class. -/
theorem exists_equiv_int : ∃ e : KOClasses 0 PUnit.{1} ≃ ℤ,
    ∀ (F : FredholmFamily (koShift 0) PUnit.{1}) z, e (Quot.mk _ F) = index (F.toMap z) :=
  FurtherNotions.exists_koClasses_equiv_int

/-- The period is eight: in a degree not divisible by eight all classes of a point consist of
operators of index zero. -/
theorem index_eq_zero_of_not_dvd : ∀ n : ℤ, ¬ 8 ∣ n → ∀ (c : KOClasses n PUnit.{1})
    (F : FredholmFamily (koShift n) PUnit.{1}), Quot.mk _ F = c → ∀ z, index (F.toMap z) = 0 := by
  intro n hn _ F _ z
  have hq : 0 < koShift n := by
    rw [koShift]
    omega
  let e : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (koShift n))) 1 :=
    ⟨EuclideanSpace.single ⟨0, hq⟩ 1, by simp⟩
  have : PreconnectedSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (koShift n))) 1) :=
    Subtype.preconnectedSpace (convex_closedBall _ _).isPreconnected
  rw [index_eq_of_connected F.toMap F.isFredholm z (PUnit.unit, e),
    index_of_isUnit (F.isUnit_of_norm_eq_one _ (by simp [e]))]

/-- The projection of `ℓ²` to its first coordinate. -/
def firstCoordinate : RealHilbert →L[ℝ] RealHilbert :=
  lp.singleContinuousLinearMap ℝ (fun _ : ℕ => ℝ) 2 0 ∘L lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 0

theorem firstCoordinate_mul_self : firstCoordinate * firstCoordinate = firstCoordinate := by
  ext x : 1
  show (lp.single 2 0 ((lp.single 2 0 (x 0) : RealHilbert) 0) : RealHilbert) = lp.single 2 0 (x 0)
  rw [lp.single_apply_self]

/-- The operator that multiplies the first coordinate by `t` and keeps the others. -/
def stretch (t : ℝ) : RealHilbert →L[ℝ] RealHilbert :=
  1 + (t - 1) • firstCoordinate

theorem isFredholm_one : (1 : RealHilbert →L[ℝ] RealHilbert).IsFredholm :=
  .of_isQuasiInverse (v := 1)
    ⟨by simp [LinearMap.IsLeftQuasiInverse]; rfl, by simp [LinearMap.IsRightQuasiInverse]; rfl⟩

theorem isFredholm_stretch (t : ℝ) : (stretch t).IsFredholm := by
  refine FurtherNotions.isFredholm_of_equiv isFredholm_one
    (LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.2 ?_)
  have h : (stretch t).toLinearMap - (1 : RealHilbert →L[ℝ] RealHilbert).toLinearMap =
      ((t - 1) • firstCoordinate).toLinearMap := LinearMap.ext fun x => add_sub_cancel_left _ _
  rw [h]
  refine (Submodule.fg_span_singleton (lp.single 2 0 1 : RealHilbert)).of_le ?_
  rintro _ ⟨x, rfl⟩
  refine Submodule.mem_span_singleton.2 ⟨(t - 1) * x 0, ?_⟩
  show _ = (t - 1) • (lp.single 2 0 (x 0) : RealHilbert)
  rw [← lp.single_smul, ← lp.single_smul, smul_eq_mul, smul_eq_mul, mul_one]

theorem isUnit_stretch {t : ℝ} (ht : |t| = 1) : IsUnit (stretch t) := by
  have h : stretch t * stretch t = 1 + (|t| * |t| - 1) • firstCoordinate := by
    rw [abs_mul_abs_self]
    simp only [stretch, mul_add, add_mul, mul_one, one_mul, smul_mul_smul_comm,
      firstCoordinate_mul_self]
    module
  rw [ht, mul_one, sub_self, zero_smul, add_zero] at h
  exact ⟨⟨_, _, h, h⟩, rfl⟩

theorem stretch_injective : Function.Injective stretch := fun s t h => by
  have e : ∀ r : ℝ, (stretch r (lp.single 2 0 1) : RealHilbert) 0 = r := fun r => by
    show ((lp.single 2 0 1 : RealHilbert) +
      (r - 1) • (lp.single 2 0 ((lp.single 2 0 1 : RealHilbert) 0) : RealHilbert) :
        RealHilbert) 0 = r
    rw [lp.single_apply_self, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
      lp.single_apply_self, smul_eq_mul, mul_one, add_sub_cancel]
  rw [← e s, h, e]

/-- In degree `-1` a family over a point is a path of operators that is invertible at its two ends,
and some class has a family with different ends. -/
theorem exists_path_class : ∃ (c : KOClasses (-1) PUnit.{1})
    (F : FredholmFamily (koShift (-1)) PUnit.{1}), Quot.mk _ F = c ∧
      {u | ∃ z, ‖(z.2 : EuclideanSpace ℝ (Fin (koShift (-1))))‖ = 1 ∧ F.toMap z = u}.ncard = 2 := by
  have hn : ∀ v : EuclideanSpace ℝ (Fin 1), ‖v‖ = |v 0| := fun v => by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs]
  let F : FredholmFamily 1 PUnit.{1} :=
    { toMap := ⟨fun z => stretch ((z.2 : EuclideanSpace ℝ (Fin 1)) 0), by
        unfold stretch
        fun_prop⟩
      isFredholm := fun z => isFredholm_stretch _
      isUnit_of_norm_eq_one := fun z h => isUnit_stretch ((hn _).symm.trans h) }
  refine ⟨_, F, rfl, ?_⟩
  have : {u | ∃ z, ‖(z.2 : EuclideanSpace ℝ (Fin 1))‖ = 1 ∧ F.toMap z = u} =
      {stretch 1, stretch (-1)} := by
    ext u
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [hn] at hz
      rcases abs_eq zero_le_one |>.1 hz with h | h
      · exact .inl (congrArg stretch h)
      · exact .inr (congrArg stretch h)
    · rintro (rfl | rfl)
      · exact ⟨(PUnit.unit, ⟨EuclideanSpace.single 0 1, by simp⟩), by simp, by simp [F]⟩
      · exact ⟨(PUnit.unit, ⟨EuclideanSpace.single 0 (-1), by simp⟩), by simp, by simp [F]⟩
  refine (congrArg Set.ncard this).trans (Set.ncard_pair fun h => ?_)
  have := stretch_injective h
  norm_num at this

/-- **`KO⁻¹` of a point is not trivial**, which tells it from complex K-theory. -/
theorem exists_ne_neg_one : ∃ a b : KOClasses (-1) PUnit.{1}, a ≠ b :=
  FurtherNotions.exists_ne_koClasses_neg_one

/-- **`KO⁻¹` of a point has exactly two classes.** -/
theorem card_neg_one : Nat.card (KOClasses (-1) PUnit.{1}) = 2 :=
  FurtherNotions.card_koClasses_neg_one

/-- Over the circle two different classes agree at every point, as a Möbius band and an annulus
do. -/
theorem exists_ne_circle : ∃ a b : KOClasses 0 UnitAddCircle, a ≠ b ∧
    ∀ g : C(PUnit.{1}, UnitAddCircle), a.pullback g = b.pullback g :=
  FurtherNotions.exists_ne_koClasses_circle

/-- No operator of a family is zero. -/
theorem toMap_ne_zero : ∀ (F : FredholmFamily 0 PUnit.{1}) z, F.toMap z ≠ 0 := by
  intro F z h
  have hk := (F.isFredholm z).finite_ker
  rw [h] at hk
  have hk' : (0 : RealHilbert →L[ℝ] RealHilbert).ker = ⊤ := by ext; simp
  rw [hk'] at hk
  have hfin : FiniteDimensional ℝ RealHilbert := Module.Finite.equiv (LinearEquiv.ofTop ⊤ rfl)
  have he := index_leftShift
  rw [index] at he
  have := (leftShift : RealHilbert →L[ℝ] RealHilbert).toLinearMap.finrank_range_add_finrank_ker
  have hr : LinearMap.range (leftShift : RealHilbert →L[ℝ] RealHilbert).toLinearMap = ⊤ :=
    leftShift_range
  rw [hr, finrank_top] at this
  rw [leftShift_range] at he
  simp [Module.finrank_zero_of_subsingleton] at he
  omega

/-- The kernel of an operator of a family can have real dimension one: the operators are real and
not complex. -/
theorem exists_finrank_ker_eq_one : ∃ F : FredholmFamily 0 PUnit.{1}, ∀ z,
    Module.finrank ℝ (F.toMap z).ker = 1 := by
  refine ⟨constFamily _ rfl leftShift isFredholm_leftShift, fun _ => ?_⟩
  have he := index_leftShift
  rw [index, leftShift_range] at he
  change Module.finrank ℝ (leftShift : RealHilbert →L[ℝ] RealHilbert).ker = 1
  simp only [Module.finrank_zero_of_subsingleton] at he
  omega

/-- A family over a segment that is invertible at the ends has index zero throughout. -/
theorem index_segment : ∀ (F : FredholmFamily 1 PUnit.{1}) z, index (F.toMap z) = 0 := by
  intro F z
  let e : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  have : PreconnectedSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
    Subtype.preconnectedSpace (convex_closedBall _ _).isPreconnected
  rw [index_eq_of_connected F.toMap F.isFredholm z (PUnit.unit, e),
    index_of_isUnit (F.isUnit_of_norm_eq_one _ (by simp [e]))]

/-- Classes on two points restrict to each point separately. -/
theorem pullback_separates : ∃ (c : KOClasses 0 Bool) (g g' : C(PUnit.{1}, Bool)),
    KOClasses.pullback g c ≠ KOClasses.pullback g' c := by
  let m : C(Bool × Metric.closedBall (0 : EuclideanSpace ℝ (Fin (koShift 0))) 1,
      RealHilbert →L[ℝ] RealHilbert) :=
    ⟨fun z => if z.1 then leftShift else 1,
      (continuous_of_discreteTopology
        (f := fun b : Bool => if b then leftShift else (1 : RealHilbert →L[ℝ] RealHilbert))).comp
          continuous_fst⟩
  have h1 : (1 : RealHilbert →L[ℝ] RealHilbert).IsFredholm :=
    ContinuousLinearMap.IsFredholm.of_isQuasiInverse (v := 1)
      ⟨by simp [LinearMap.IsLeftQuasiInverse]; rfl, by simp [LinearMap.IsRightQuasiInverse]; rfl⟩
  let F : FredholmFamily (koShift 0) Bool :=
    { toMap := m
      isFredholm := fun z => by
        rcases z with ⟨_ | _, _⟩
        · exact h1
        · exact isFredholm_leftShift
      isUnit_of_norm_eq_one := fun z h => by
        rw [Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) z.2.1 0] at h
        exact absurd (norm_zero.symm.trans h) zero_ne_one }
  refine ⟨Quot.mk _ F, ⟨fun _ => true, continuous_const⟩, ⟨fun _ => false, continuous_const⟩,
    fun h => ?_⟩
  have e : index leftShift = index (1 : RealHilbert →L[ℝ] RealHilbert) := congrArg classIndex h
  rw [index_leftShift, index_of_isUnit isUnit_one] at e
  exact one_ne_zero e

/-- Over the empty space there is one class. -/
theorem card_empty (n : ℤ) : Nat.card (KOClasses n Empty) = 1 := by
  refine Nat.card_eq_one_iff_exists.2 ⟨Quot.mk _ ⟨⟨fun z => z.1.elim, ?_⟩, fun z => z.1.elim,
    fun z => z.1.elim⟩, ?_⟩
  · exact continuous_of_const fun z => z.1.elim
  · rintro ⟨F⟩
    exact congrArg _ (FredholmFamily.ext (ContinuousMap.ext fun z => z.1.elim))

/-- The family over a disjoint union that is given on the two parts. -/
def sumFamily {Y : Type} [TopologicalSpace Y] (F : FredholmFamily q X) (G : FredholmFamily q Y) :
    FredholmFamily q (X ⊕ Y) where
  toMap := ⟨fun z => Sum.elim F.toMap G.toMap (Homeomorph.sumProdDistrib z), by fun_prop⟩
  isFredholm := by
    rintro ⟨_ | _, v⟩
    exacts [F.isFredholm _, G.isFredholm _]
  isUnit_of_norm_eq_one := by
    rintro ⟨_ | _, v⟩ h
    exacts [F.isUnit_of_norm_eq_one _ h, G.isUnit_of_norm_eq_one _ h]

/-- A class over a disjoint union is a pair of classes, one on each part. -/
theorem bijective_pullback_sum (n : ℤ) (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] :
    Function.Bijective fun c : KOClasses n (X ⊕ Y) =>
      (c.pullback (⟨Sum.inl, continuous_inl⟩ : C(X, X ⊕ Y)),
        c.pullback (⟨Sum.inr, continuous_inr⟩ : C(Y, X ⊕ Y))) := by
  let d : C((X ⊕ Y) × I, X × I ⊕ Y × I) := ⟨Homeomorph.sumProdDistrib, by fun_prop⟩
  refine Function.bijective_iff_has_inverse.2 ⟨fun c => Quot.map₂ sumFamily ?_ ?_ c.1 c.2, ?_, ?_⟩
  · rintro F _ _ ⟨K, rfl, rfl⟩
    refine ⟨(sumFamily (F.pullback ⟨Prod.fst, by fun_prop⟩) K).pullback d, ?_, ?_⟩ <;>
      (ext ⟨_ | _, v⟩ : 2 <;> rfl)
  · rintro _ _ G ⟨K, rfl, rfl⟩
    refine ⟨(sumFamily K (G.pullback ⟨Prod.fst, by fun_prop⟩)).pullback d, ?_, ?_⟩ <;>
      (ext ⟨_ | _, v⟩ : 2 <;> rfl)
  · rintro ⟨F⟩
    refine congrArg (Quot.mk _) ?_
    ext ⟨_ | _, v⟩ : 2 <;> rfl
  · rintro ⟨⟨F⟩, ⟨G⟩⟩
    rfl

/-- Pullback is functorial. -/
theorem pullback_functorial : ∀ {n : ℤ} {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (g : C(Y, X)) (h : C(Z, Y)) (c : KOClasses n X),
    KOClasses.pullback (ContinuousMap.id X) c = c ∧
      KOClasses.pullback h (KOClasses.pullback g c) = KOClasses.pullback (g.comp h) c := by
  intro n X Y Z _ _ _ g h c
  induction c using Quot.ind
  exact ⟨rfl, rfl⟩

/-- Homotopic maps pull back classes alike. -/
theorem pullback_eq_of_homotopic : ∀ {n : ℤ} {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] {g g' : C(Y, X)}, g.Homotopic g' →
    ∀ c : KOClasses n X, KOClasses.pullback g c = KOClasses.pullback g' c := by
  intro n X Y _ _ g g' ⟨H⟩ c
  induction c using Quot.ind with
  | mk F =>
    refine Quot.sound ⟨F.pullback ⟨fun p => H (p.2, p.1), by fun_prop⟩, ?_, ?_⟩ <;>
      (ext z : 2; obtain ⟨y, v⟩ := z; simp [FredholmFamily.pullback])

/-- Two different invertible families, the identity and its double, have one class. -/
theorem exists_identified : ∃ F₀ F₁ : FredholmFamily (koShift 0) PUnit.{1}, F₀ ≠ F₁ ∧
    (Quot.mk _ F₀ : KOClasses 0 PUnit.{1}) = Quot.mk _ F₁ := by
  have hu : ∀ t : ℝ, 0 ≤ t → IsUnit ((1 + t) • (1 : RealHilbert →L[ℝ] RealHilbert)) := fun t ht =>
    (isUnit_one).smul (Units.mk0 (1 + t) (by positivity))
  have hf : ∀ u : RealHilbert →L[ℝ] RealHilbert, IsUnit u → u.IsFredholm := by
    rintro u ⟨v, rfl⟩
    exact ContinuousLinearMap.IsFredholm.of_isQuasiInverse (v := ↑v⁻¹)
      ⟨by
        show LinearMap.IsLeftQuasiInverse _ _
        unfold LinearMap.IsLeftQuasiInverse
        rw [← ContinuousLinearMap.toLinearMap_comp]
        rw [← ContinuousLinearMap.mul_def, v.inv_mul]
        rfl,
       by
        show LinearMap.IsRightQuasiInverse _ _
        unfold LinearMap.IsRightQuasiInverse
        rw [← ContinuousLinearMap.toLinearMap_comp]
        rw [← ContinuousLinearMap.mul_def, v.mul_inv]
        rfl⟩
  refine ⟨constFamily _ koShift_zero _ (hf _ (hu 0 le_rfl)),
    constFamily _ koShift_zero _ (hf _ (hu 1 zero_le_one)), fun h => ?_, Quot.sound ?_⟩
  · have e := congrArg (fun F => F.toMap (PUnit.unit, centre _) (lp.single 2 0 1) 0) h
    simp [constFamily] at e
  · refine ⟨{ toMap := ⟨fun z => (1 + (z.1.2 : ℝ)) • 1, by fun_prop⟩
              isFredholm := fun z => hf _ (hu _ z.1.2.2.1)
              isUnit_of_norm_eq_one := fun z _ => hu _ z.1.2.2.1 }, ?_, ?_⟩ <;>
      (ext z : 2; simp [FredholmFamily.pullback, constFamily])

/-- The degree enters modulo eight, and `KO^{-q}` lives on the `q`-ball. -/
theorem koShift_spec : (∀ n, koShift (n + 8) = koShift n) ∧ koShift (-1) = 1 ∧ koShift (-4) = 4 ∧
    koShift 1 = 7 := by
  refine ⟨fun n => ?_, rfl, rfl, rfl⟩
  simp only [koShift]
  congr 1
  omega

end KTheory.RepresentableKOSanity

end Tests

end
