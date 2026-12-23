/-
The labels of the generators of a surgered diagram.
-/
import Canon.Lemmas.FloerAnalysis.HAT.Differential
import Canon.Lemmas.FloerAnalysis.SURG.CircleLabel

/-!
# Labels of generators from circle lifts

Let `f` be a map of the surface to the circle that is `1` on the curves `a`, and `H j` lifts of it
along the curves `c` whose degrees are multiples of `N`.  At a crossing with `a` a lift is a whole
number of turns, well defined modulo `N`.  The sum over the points of a generator is its label.
A Whitney disc between two generators keeps the label, and so does the hat differential.

## Main definitions

* `FloerAnalysis.Surgery.turnLabel`: the turns of a lift at a point of a curve, modulo `N`.
* `FloerAnalysis.Surgery.torusParam`: the parameters of a point of the torus of a curve family.
* `FloerAnalysis.Surgery.surgeryLabel`: the label of a point of the torus.
* `FloerAnalysis.Surgery.generatorEquiv`: generators as tuples of parameters.

## Main results

* `FloerAnalysis.Surgery.surgeryLabel_eq_of_whitneyClass`: discs keep the label.
* `FloerAnalysis.Surgery.surgeryLabel_eq_of_differential_ne_zero`: so does the differential.
-/

open Set Function Metric HeegaardFloer SymmetricProductSpace
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.Surgery

/-- The number of turns of the lift `H` at the angle of `u`, rounded and taken modulo `N`. -/
def turnLabel (N : ℕ) (H : ℝ → ℝ) (u : Circle) : ZMod N :=
  (round (H (Complex.arg u) / (2 * π)) : ℤ)

/-- Where a lift is a whole number of turns, that number gives the label, whatever the angle
chosen, when the degree is a multiple of `N`. -/
theorem turnLabel_exp {N : ℕ} {H : ℝ → ℝ} {n : ℤ} (hn : ∀ θ, H (θ + 2 * π) = H θ + n * (2 * π))
    (hN : (n : ZMod N) = 0) {θ : ℝ} {k : ℤ} (hk : H θ = k * (2 * π)) :
    turnLabel N H (Circle.exp θ) = k := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp θ))
  rw [turnLabel, hm, IsCircleLift.add_int_mul hn, hk]
  have : ((k : ℝ) * (2 * π) + ((m * n : ℤ) : ℝ) * (2 * π)) / (2 * π) = ((k + m * n : ℤ) : ℝ) := by
    push_cast
    field_simp
  rw [this, round_intCast, Int.cast_add, Int.cast_mul, hN, mul_zero, add_zero]

variable {S : Type*} [TopologicalSpace S] {d : ℕ}

/-- The parameters on the curves `c` of a point of their torus. -/
def torusParam (c : Fin d → Circle → S) : SymmetricProductSpace S d → Fin d → Circle :=
  invFun fun σ : Fin d → Circle => SymmetricProductSpace.mk fun j => c j (σ j)

/-- The label of a point of the torus of `c`: the sum of the labels of its parameters. -/
def surgeryLabel (N : ℕ) (c : Fin d → Circle → S) (H : Fin d → ℝ → ℝ)
    (x : SymmetricProductSpace S d) : ZMod N :=
  ∑ j, turnLabel N (H j) (torusParam c x j)

/-- The tuple of parameters `σ` has one point on each of the sets `A`. -/
def IsCrossingTuple (A : Fin d → Set S) (c : Fin d → Circle → S) (σ : Fin d → Circle) : Prop :=
  ∃ e : Equiv.Perm (Fin d), ∀ j, c j (σ j) ∈ A (e j)

/-- A tuple of points of the curves lies on the torus of `A` exactly when it is a crossing
tuple. -/
theorem mk_mem_torus_iff {A : Fin d → Set S} {c : Fin d → Circle → S} {σ : Fin d → Circle} :
    SymmetricProductSpace.mk (fun j => c j (σ j)) ∈ torus A ↔ IsCrossingTuple A c σ := by
  constructor
  · rintro ⟨p, hp, he⟩
    obtain ⟨e, he⟩ := (mk_eq_mk_iff p _).1 he
    exact ⟨e, fun j => by rw [congrFun he j]; exact hp (e j)⟩
  · rintro ⟨e, he⟩
    exact ⟨fun i => c (e.symm i) (σ (e.symm i)), fun i => by simpa using he (e.symm i),
      (mk_eq_mk_iff _ _).2 ⟨e, funext fun j => by simp⟩⟩

/-- A tuple of points of the curves lies on their torus. -/
theorem mk_mem_torus (c : Fin d → Circle → S) (σ : Fin d → Circle) :
    SymmetricProductSpace.mk (fun j => c j (σ j)) ∈ torus (range ∘ c) :=
  ⟨_, fun j => mem_range_self (σ j), rfl⟩

/-- A point of the torus is the tuple of its parameters. -/
theorem mk_torusParam {c : Fin d → Circle → S} {x : SymmetricProductSpace S d}
    (hx : x ∈ torus (range ∘ c)) :
    SymmetricProductSpace.mk (fun j => c j (torusParam c x j)) = x := by
  obtain ⟨p, hp, rfl⟩ := hx
  choose σ hσ using hp
  exact invFun_eq (f := fun σ : Fin d → Circle => SymmetricProductSpace.mk fun j => c j (σ j))
    ⟨σ, congrArg _ (funext hσ)⟩

variable [ChartedSpace ℂ S] [T2Space S] {c : Fin d → Circle → S}

/-- The parameters of a tuple are the tuple. -/
theorem torusParam_mk (hc : CurveFamily.IsCurveFamily c) (σ : Fin d → Circle) :
    torusParam c (SymmetricProductSpace.mk fun j => c j (σ j)) = σ :=
  leftInverse_invFun (isClosedEmbedding_mk_curves hc).injective σ

/-- Generators are the crossing tuples of parameters on the curves of the second family. -/
def generatorEquiv (hc : CurveFamily.IsCurveFamily c) (A : Fin d → Set S) :
    ↥(torus A ∩ torus (range ∘ c)) ≃ {σ : Fin d → Circle // IsCrossingTuple A c σ} where
  toFun x := ⟨torusParam c x, mk_mem_torus_iff.1 (by rw [mk_torusParam x.2.2]; exact x.2.1)⟩
  invFun σ := ⟨_, mk_mem_torus_iff.2 σ.2, mk_mem_torus c σ.1⟩
  left_inv x := Subtype.ext (mk_torusParam x.2.2)
  right_inv σ := Subtype.ext (torusParam_mk hc σ)

variable {N : ℕ} {a : Fin d → Circle → S} {f : C(S, Circle)} {H : Fin d → ℝ → ℝ} {n : Fin d → ℤ}

/-- At an angle that gives a generator, the label is the sum of the turns there. -/
theorem surgeryLabel_eq_sum (hc : CurveFamily.IsCurveFamily c) (hn : ∀ j θ, H j (θ + 2 * π) = H j θ + n j * (2 * π))
    (hN : ∀ j, (n j : ZMod N) = 0) {θ : Fin d → ℝ} {k : Fin d → ℤ}
    (hk : ∀ j, H j (θ j) = k j * (2 * π)) :
    surgeryLabel N c H (SymmetricProductSpace.mk fun j => c j (Circle.exp (θ j))) =
      ∑ j, (k j : ZMod N) := by
  rw [surgeryLabel, torusParam_mk hc]
  exact Finset.sum_congr rfl fun j _ => turnLabel_exp (hn j) (hN j) (hk j)

/-- **Whitney discs keep the label.** -/
theorem surgeryLabel_eq_of_whitneyClass (ha : CurveFamily.IsCurveFamily a)
    (hc : CurveFamily.IsCurveFamily c) (hfa : ∀ i u, f (a i u) = 1)
    (hH : ∀ j, IsCircleLift f (c j) (H j)) (hn : ∀ j θ, H j (θ + 2 * π) = H j θ + n j * (2 * π))
    (hN : ∀ j, (n j : ZMod N) = 0) {x y : SymmetricProductSpace S d}
    (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) x y) :
    surgeryLabel N c H y = surgeryLabel N c H x := by
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.exists_rep φ
  obtain ⟨hx, hy, h3, h4⟩ := hu
  have hmem : ∀ t : ℝ, Complex.exp (t * Complex.I) ∈ closedBall (0 : ℂ) 1 := fun t => by
    simp [Complex.norm_exp_ofReal_mul_I]
  have hext : ∀ t : ℝ,
      diskExtension u (Complex.exp (t * Complex.I)) = u ⟨_, hmem t⟩ := fun t => dif_pos (hmem t)
  have hre : ∀ t : ℝ, (Complex.exp (t * Complex.I)).re = Real.cos t :=
    Complex.exp_ofReal_mul_I_re
  obtain ⟨v₀, hv₀⟩ := exists_isBoundaryLift ha (u := u) (t₀ := -(π / 2)) (t₁ := π / 2)
    fun t ht => by
      rw [hext]
      exact h3 _ (Complex.norm_exp_ofReal_mul_I t)
        (by rw [hre]; exact Real.cos_nonneg_of_mem_Icc ht)
  obtain ⟨v₁, hv₁⟩ := exists_isBoundaryLift hc (u := u) (t₀ := π / 2) (t₁ := 3 * π / 2)
    fun t ht => by
      rw [hext]
      exact h4 _ (Complex.norm_exp_ofReal_mul_I t) (by
        rw [hre]
        exact Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2]))
  have hπ := Real.pi_pos
  have key := sum_circleLift_increase_eq_zero f u (m := 2) (t := fun i => -(π / 2) + i * π)
    (fun i _ => by push_cast; linarith) (by push_cast; ring)
    (c := fun i => if i = 0 then a else c) (v := fun i => if i = 0 then v₀ else v₁)
    (fun i hi => by
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · convert hv₀ using 1 <;> simp; ring
      · convert hv₁ using 1 <;> simp <;> ring)
    (H := fun i => if i = 0 then fun _ => 0 else H) (fun i hi k => by
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · simpa using isCircleLift_zero (hfa k)
      · simpa using hH k)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, if_true, one_ne_zero, if_false,
    Pi.zero_apply, sub_zero, Finset.sum_const_zero, zero_add] at key
  rw [show -(π / 2) + ((1 + 1 : ℕ) : ℝ) * π = 3 * π / 2 by push_cast; ring,
    show -(π / 2) + ((1 : ℕ) : ℝ) * π = π / 2 by push_cast; ring] at key
  -- the two ends of the arc on `c`
  have hey : SymmetricProductSpace.mk (fun k => c k (Circle.exp (v₁ k (π / 2)))) = y := by
    rw [hv₁.2 _ ⟨le_rfl, by linarith⟩, hext]
    refine hy _ ?_
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  have hex : SymmetricProductSpace.mk (fun k => c k (Circle.exp (v₁ k (3 * π / 2)))) = x := by
    rw [hv₁.2 _ ⟨by linarith, le_rfl⟩, hext]
    refine hx _ ?_
    push_cast
    rw [show (3 : ℂ) * (π : ℂ) / 2 * Complex.I = (π : ℂ) / 2 * Complex.I + π * Complex.I by ring,
      Complex.exp_add, Complex.exp_pi_div_two_mul_I, Complex.exp_pi_mul_I]
    ring
  -- the curves of the first family carry the value one
  have hone : ∀ z : SymmetricProductSpace S d, z ∈ torus (range ∘ a) → ∀ θ : Fin d → ℝ,
      SymmetricProductSpace.mk (fun k => c k (Circle.exp (θ k))) = z →
      ∀ k, ∃ m : ℤ, H k (θ k) = m * (2 * π) := by
    rintro z hz θ rfl k
    obtain ⟨σ, hσ⟩ := mk_mem_torus_iff.1 hz
    obtain ⟨s, hs⟩ := hσ k
    exact (hH k).exists_eq_int_mul (hs ▸ hfa (σ k) s)
  have hpt : ∀ t ∈ ({π / 2, 3 * π / 2} : Set ℝ),
      SymmetricProductSpace.mk (fun k => c k (Circle.exp (v₁ k t))) ∈ torus (range ∘ a) := by
    rintro t (rfl | rfl)
    · rw [hey, ← hy ⟨Complex.I, by simp⟩ rfl]
      exact h3 _ (by simp) (by simp)
    · rw [hex, ← hx ⟨-Complex.I, by simp⟩ rfl]
      exact h3 _ (by simp) (by simp)
  choose k₁ hk₁ using fun k => hone _ (hpt _ (Or.inl rfl)) _ rfl k
  choose k₂ hk₂ using fun k => hone _ (hpt _ (Or.inr rfl)) _ rfl k
  have hsum : ∑ k, ((k₂ k : ℝ) - k₁ k) = 0 := by
    have : (∑ k, ((k₂ k : ℝ) - k₁ k)) * (2 * π) = 0 := by
      rw [← key, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by rw [hk₁, hk₂]; ring
    exact (mul_eq_zero.1 this).resolve_right (by positivity)
  have hint : ∑ k, (k₂ k - k₁ k) = 0 := by exact_mod_cast hsum
  rw [← hey, ← hex, surgeryLabel_eq_sum hc hn hN hk₁, surgeryLabel_eq_sum hc hn hN hk₂]
  have := congrArg (Int.cast (R := ZMod N)) hint
  push_cast at this
  rw [Finset.sum_sub_distrib, sub_eq_zero] at this
  exact this.symm

variable [RiemannSurface S] [Nonempty S]

omit [T2Space S] in
/-- **The hat differential keeps the label.** -/
theorem surgeryLabel_eq_of_differential_ne_zero {k : ℕ} {w : Fin k → S}
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    [Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ a) ∩
      torus.model SymmetricProductSpace.mk (range ∘ c))]
    (ha : CurveFamily.IsCurveFamily a) (hc : CurveFamily.IsCurveFamily c)
    (hfa : ∀ i u, f (a i u) = 1) (hH : ∀ j, IsCircleLift f (c j) (H j))
    (hn : ∀ j θ, H j (θ + 2 * π) = H j θ + n j * (2 * π)) (hN : ∀ j, (n j : ZMod N) = 0)
    (x y : ↥(torus.model SymmetricProductSpace.mk (range ∘ a) ∩
      torus.model SymmetricProductSpace.mk (range ∘ c)))
    (h : hatFloerDifferential SymmetricProductSpace.mk (range ∘ a) (range ∘ c) w w J
      (Finsupp.single x 1) y ≠ 0) :
    surgeryLabel N c H y = surgeryLabel N c H x := by
  rw [HatDifferential.single_apply] at h
  obtain ⟨φ, -⟩ := HatDifferential.exists_class_of_diskCount_ne_zero h
  exact surgeryLabel_eq_of_whitneyClass ha hc hfa hH hn hN φ

end FloerAnalysis.Surgery
