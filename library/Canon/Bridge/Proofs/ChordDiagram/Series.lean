import Canon.Bridge.Proofs.ChordDiagram.Deframe
import Canon.Lemmas.Kontsevich.FramedLift
import Canon.Other.Proofs.Lemmas.FiniteType.Deframe.Circle
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.FramedLink

/-!
# Series of chord diagrams in the two parts of the library

A series of chord diagrams on circles of the other part of the library, read degree by degree, is a series of
this library. Products, connected sums along a circle, deframing and the exponential of a multiple
of `Θ` correspond.

## Main definitions

* `ChordDiagram.Space.Completed.ofFramedTerms`, `ChordDiagram.Completed.ofUnframedTerms`.
-/

noncomputable section

open Canon.FiniteType (Skeleton FramedChordSpace ChordSpace CircleChordSeries UnframedCircleSeries)

namespace ChordDiagram

variable {k : ℕ} {R : Type*} [CommRing R]

/-- The series with the given terms of the other part of the library, framed. -/
def Space.Completed.ofFramedTerms (Y : ∀ m, FramedChordSpace R (Skeleton.circles k) m) :
    Space.Completed R k :=
  fun m => ⟨Space.ofFramed k m R (Y m), Space.ofFramed_mem_degree k m R (Y m)⟩

/-- The series with the given terms of the other part of the library, unframed. -/
def Completed.ofUnframedTerms (Y : ∀ m, ChordSpace R (Skeleton.circles k) m) : Completed R k :=
  fun m => ⟨Space.ofUnframed k m R (Y m), Space.ofUnframed_mem_degree k m R (Y m)⟩

/-- A series on the circle of the other part of the library, framed. -/
def Space.Completed.ofCircleSeries (z : CircleChordSeries R) : Space.Completed R 1 :=
  Space.Completed.ofFramedTerms (k := 1) fun m => CircleChordSeries.component R m z

/-- A series on the circle of the other part of the library, unframed. -/
def Completed.ofCircleSeries (z : UnframedCircleSeries R) : Completed R 1 :=
  Completed.ofUnframedTerms (k := 1) fun m => UnframedCircleSeries.component R m z

/-- Terms made into a series on the circle. -/
theorem Completed.ofCircleSeries_mk (Y : ∀ m, ChordSpace R Skeleton.circle m) :
    Completed.ofCircleSeries (UnframedCircleSeries.mk Y) = Completed.ofUnframedTerms (k := 1) Y :=
  congrArg (Completed.ofUnframedTerms (k := 1))
    (funext fun m => UnframedCircleSeries.component_mk Y m)

/-- The action of a framed series at a component is the connected sum along that circle. -/
theorem Space.Completed.ofFramedTerms_connectSumAt (c : Fin k) (z : CircleChordSeries R)
    (Y : ∀ m, FramedChordSpace R (Skeleton.circles k) m) :
    Space.Completed.ofFramedTerms (CircleChordSeries.connectSumAt (Sum.inl c) z Y) =
      Space.Completed.connectedSum c (Space.Completed.ofCircleSeries z)
        (Space.Completed.ofFramedTerms Y) := by
  funext m
  apply Subtype.ext
  rw [Space.Completed.connectedSum_apply, ← Finset.Nat.sum_antidiagonal_swap, ← Finset.sum_attach]
  show Space.ofFramed k m R (CircleChordSeries.connectSumAt (Sum.inl c) z Y m) = _
  rw [CircleChordSeries.connectSumAt, map_sum]
  exact Finset.sum_congr rfl fun p _ => Space.ofFramed_connectSumAt R c _ _ _

/-- The action of an unframed series at a component is the connected sum along that circle. -/
theorem Completed.ofUnframedTerms_connectSumAt (c : Fin k) (z : UnframedCircleSeries R)
    (Y : ∀ m, ChordSpace R (Skeleton.circles k) m) :
    Completed.ofUnframedTerms (UnframedCircleSeries.connectSumAt (Sum.inl c) z Y) =
      Completed.connectedSum c (Completed.ofCircleSeries z) (Completed.ofUnframedTerms Y) := by
  funext m
  apply Subtype.ext
  rw [Completed.connectedSum_apply, ← Finset.Nat.sum_antidiagonal_swap, ← Finset.sum_attach]
  show Space.ofUnframed k m R (UnframedCircleSeries.connectSumAt (Sum.inl c) z Y m) = _
  rw [UnframedCircleSeries.connectSumAt, map_sum]
  exact Finset.sum_congr rfl fun p _ => Space.ofUnframed_connectSumAt R c _ _ _

/-- The circle without chords is the unit. -/
theorem Space.ofFramed_circleOne :
    Space.ofFramed 1 0 R (FramedChordSpace.circleOne (R := R)) = 1 := by
  let v : Canon.FiniteType.ChordWord (Skeleton.circles 1) (Fin 0) :=
    ⟨fun _ => [], fun a => a.elim0⟩
  have h1 : Space.ofFramed 1 0 R (FramedChordSpace.ofDiagram R (.mk v)) = 1 := by
    rw [Space.ofFramed_ofDiagram, Space.one_eq_of, OnCircles.ofOther_mk]
    rfl
  have h := Space.ofFramed_connectSumAt R (k := 1) (d := 0) 0 (add_zero 0)
    (FramedChordSpace.ofDiagram R (.mk v)) FramedChordSpace.circleOne
  rw [FramedChordSpace.connectSumAt_circleOne, h1, ← Space.mul_eq_connectedSum, mul_one] at h
  exact h.symm

/-- The unit series. -/
theorem Space.Completed.ofCircleSeries_one :
    Space.Completed.ofCircleSeries (1 : CircleChordSeries R) = 1 := by
  funext m
  apply Subtype.ext
  rw [Space.Completed.one_apply]
  show Space.ofFramed 1 m R (CircleChordSeries.component R m 1) = _
  rw [CircleChordSeries.component, LinearMap.comp_apply,
    Canon.GradedCompletion.component_one]
  split_ifs with hm
  · subst hm
    refine Eq.trans (congrArg _ ?_) Space.ofFramed_circleOne
    exact DirectSum.component.lof_self R (M := fun n => FramedChordSpace R Skeleton.circle n) 0 _
  · rw [map_zero]
    exact map_zero _

/-- The product of series is the product. -/
theorem Space.Completed.ofCircleSeries_mul (x y : CircleChordSeries R) :
    Space.Completed.ofCircleSeries (x * y) =
      Space.Completed.ofCircleSeries x * Space.Completed.ofCircleSeries y := by
  have h : Space.Completed.ofFramedTerms (k := 1)
      (CircleChordSeries.connectSumAt (Sum.inl 0) y fun m => CircleChordSeries.component R m x) =
      Space.Completed.ofCircleSeries (x * y) := by
    refine congrArg (Space.Completed.ofFramedTerms (k := 1)) (funext fun m => ?_)
    rw [CircleChordSeries.component_mul']
    rfl
  rw [← h, Space.Completed.ofFramedTerms_connectSumAt, mul_comm,
    Space.Completed.mul_eq_connectedSum]
  rfl

/-- Powers of series are powers. -/
theorem Space.Completed.ofCircleSeries_pow (x : CircleChordSeries R) (n : ℕ) :
    Space.Completed.ofCircleSeries (x ^ n) = Space.Completed.ofCircleSeries x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, Space.Completed.ofCircleSeries_one]
  | succ n ih => rw [pow_succ, pow_succ, Space.Completed.ofCircleSeries_mul, ih]

/-- The unit series, unframed. -/
theorem Completed.ofCircleSeries_one :
    Completed.ofCircleSeries (1 : UnframedCircleSeries R) = 1 := by
  funext m
  apply Subtype.ext
  rw [Completed.one_apply]
  show Space.ofUnframed 1 m R (UnframedCircleSeries.component R m 1) = _
  rw [UnframedCircleSeries.component, LinearMap.comp_apply,
    Canon.GradedCompletion.component_one]
  split_ifs with hm
  · subst hm
    have e : Space.ofUnframed 1 0 R (ChordSpace.circleOne (R := R)) = 1 :=
      (Space.ofUnframed_ofFramed 1 0 R _).trans
        ((congrArg _ Space.ofFramed_circleOne).trans (Space.toReduced_one R))
    refine Eq.trans (congrArg _ ?_) e
    exact DirectSum.component.lof_self R (M := fun n => ChordSpace R Skeleton.circle n) 0 _
  · rw [map_zero]
    exact map_zero _

/-- The product of unframed series is the product. -/
theorem Completed.ofCircleSeries_mul (x y : UnframedCircleSeries R) :
    Completed.ofCircleSeries (x * y) =
      Completed.ofCircleSeries x * Completed.ofCircleSeries y := by
  have h : Completed.ofUnframedTerms (k := 1)
      (UnframedCircleSeries.connectSumAt (Sum.inl 0) y
        fun m => UnframedCircleSeries.component R m x) = Completed.ofCircleSeries (x * y) := by
    refine congrArg (Completed.ofUnframedTerms (k := 1)) (funext fun m => ?_)
    rw [UnframedCircleSeries.component_mul']
    rfl
  rw [← h, Completed.ofUnframedTerms_connectSumAt, mul_comm, Completed.mul_eq_connectedSum]
  rfl

/-- Powers of unframed series are powers. -/
theorem Completed.ofCircleSeries_pow (x : UnframedCircleSeries R) (n : ℕ) :
    Completed.ofCircleSeries (x ^ n) = Completed.ofCircleSeries x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, Completed.ofCircleSeries_one]
  | succ n ih => rw [pow_succ, pow_succ, Completed.ofCircleSeries_mul, ih]

end ChordDiagram

namespace Kontsevich

open ChordDiagram

variable {k : ℕ}

/-- Deframing on components is the lift of series of unframed diagrams. -/
theorem framedIntegral.toFramed_ofUnframedTerms
    (Y : ∀ m, ChordSpace ℂ (Skeleton.circles k) m) :
    Space.Completed.ofFramedTerms (fun m => ChordSpace.deframeOnComponents (Y m)) =
      framedIntegral.toFramed (Completed.ofUnframedTerms Y) :=
  funext fun m => Subtype.ext (Space.unframedSection_ofUnframed ℂ (Y m)).symm

/-- Deframing a series on the circle is its lift. -/
theorem framedIntegral.toFramed_ofCircleSeries (z : UnframedCircleSeries ℂ) :
    Space.Completed.ofCircleSeries z.deframe =
      framedIntegral.toFramed (Completed.ofCircleSeries z) := by
  rw [Space.Completed.ofCircleSeries, Completed.ofCircleSeries, ← toFramed_ofUnframedTerms]
  refine congrArg (Space.Completed.ofFramedTerms (k := 1)) (funext fun m => ?_)
  rw [UnframedCircleSeries.deframe, CircleChordSeries.component_mk]
  exact (ChordSpace.deframeOnComponents_eq_deframe _).symm

/-- The framing factor is the exponential of half the framing times `Θ`. -/
theorem framedIntegral.ofCircleSeries_framingFactor (w : ℤ) :
    Space.Completed.ofCircleSeries (Canon.FiniteType.framingFactor w) =
      framedIntegral.expTheta ((w : ℂ) / 2) := by
  have hθ : ∀ m, (Space.Completed.ofCircleSeries Canon.FiniteType.thetaSeries m : Space ℂ 1) =
      if m = 1 then Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)) else 0 := by
    intro m
    show Space.ofFramed 1 m ℂ (CircleChordSeries.component ℂ m _) = _
    rw [Canon.FiniteType.thetaSeries, CircleChordSeries.component_mk]
    split_ifs with hm
    · subst hm
      rw [Pi.single_eq_same, Canon.FiniteType.ChordDiagram.theta,
        Space.ofFramed_ofDiagram, OnCircles.ofOther_mk]
      refine congrArg (Space.of ℂ) (Subtype.ext (congrArg codes (funext fun c => ?_)))
      obtain rfl := Subsingleton.elim c (0 : Fin 1)
      rfl
    · rw [Pi.single_eq_of_ne hm]
      exact map_zero _
  have hpow : ∀ m n, ((Space.Completed.ofCircleSeries Canon.FiniteType.thetaSeries ^ n) m :
      Space ℂ 1) = if m = n then Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)) ^ n else 0 := by
    intro m n
    induction n generalizing m with
    | zero => rw [pow_zero, Space.Completed.one_apply, pow_zero]
    | succ n ih =>
      rw [pow_succ, Space.Completed.mul_apply]
      simp only [ih, hθ, ite_mul, zero_mul, mul_ite, mul_zero, pow_succ]
      by_cases hm : m = n + 1
      · subst hm
        rw [if_pos rfl, Finset.sum_eq_single (n, 1)]
        · simp
        · rintro ⟨a, b⟩ hab hne
          have := Finset.mem_antidiagonal.1 hab
          split_ifs with h1 h2 <;> first | rfl | exact absurd (Prod.ext h2 h1) hne
        · simp
      · rw [if_neg hm]
        refine Finset.sum_eq_zero fun p hp => ?_
        have := Finset.mem_antidiagonal.1 hp
        split_ifs <;> first | rfl | omega
  funext m
  apply Subtype.ext
  show Space.ofFramed 1 m ℂ (CircleChordSeries.component ℂ m _) = _
  rw [Canon.FiniteType.component_framingFactor, map_smul]
  refine congrArg _ ?_
  refine Eq.trans ?_ ((hpow m m).trans (if_pos rfl))
  rw [← Space.Completed.ofCircleSeries_pow]
  rfl

end Kontsevich

end
