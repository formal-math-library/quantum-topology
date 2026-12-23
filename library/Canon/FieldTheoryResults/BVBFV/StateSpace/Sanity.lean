/-
Tests for the space of states of a BF-like theory.
-/
import Canon.FieldTheoryResults.BVBFV.StateSpace
import Canon.FieldTheory.BVBFV.GaugeEquivalence
import Canon.FieldTheory.BVBFV.ConfigurationIntegral.Sanity
import Canon.FieldTheory.BVBFV.RegularFunctional.Sanity
import Canon.Lemmas.FieldTheory.BVBFV.PointPowerIntegral
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.WedgeList
import Canon.Lemmas.FieldTheoryResults.BVBFV.FiniteStates
import Canon.Lemmas.QuantisationTheory.BVBFV.CompactManifold.EveryPoint
import Canon.Lemmas.QuantisationTheory.BVBFV.FreePoints.Needed
import Canon.Lemmas.QuantisationTheory.BVBFV.FreePoints.NotClosed
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.PointPushforward
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.NonExample
import Canon.Lemmas.QuantisationTheory.BVBFV.PairTerm
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularPrimitive.DiagonalValue
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.Equivalence
import Canon.Lemmas.QuantisationTheory.BVBFV.ResidualTensor
import Canon.Lemmas.QuantisationTheory.BVBFV.StateMembers

/-!
# Tests for spaces of states

A constant is a state on every closed manifold, and so is the integral of a field over it. On a
point the value of a field is a state, the product of the values of two fields is a regular function
of both, and a function that is not linear is none. A functional that orders the letters of a
composite field is none either. On a circle neither the value of a field at a point nor an integral
against a kernel that is not smooth is regular, nor that of two fields against a bounded kernel that
oscillates at the diagonal. On finitely many points every formal functional symmetric in the letters
is a state.

Whether a form is smooth on the compactified configurations is seen in any one embedding. On one
point these are the smooth forms of the manifold. On two points of the circle their direction is
one, though it has no continuous extension to the diagonal, and so is their distance, but neither
the root of the distance nor its logarithm. The ratio of the distances of three points is one, also
where all three meet. They are not closed under integrating a point out, so points without fields
are kept. With these integrated out, the regular functionals are those of the source, in which every
point carries a field.

The integrals of a term converge. It has the value that the source gives it for one field against a
smooth form, which the values determine, for two fields against a smooth form on pairs of points,
for no field, where the point is integrated out, and on finitely many points. Forms linear in the
residual coordinates give states, and the derivation by the differential of the fields maps regular
functionals to regular ones.
-/

noncomputable section

namespace FieldTheoryResults.BVBFV.StateSpaceSanity

open scoped Manifold ContDiff
open _root_.BVBFV MeasureTheory Topology

set_option maxSynthPendingDepth 3

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  {ι ρ : Type} {aPart : Set N} {deg : ρ → ℕ}

/-! ### Terms -/

/-- A constant form is smooth on the compactified configurations. -/
theorem isSmoothOnCompactification_constant {m : ℕ} (r : ℝ) :
    IsSmoothOnCompactification fun _ : Fin m → N =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (PowerVector n m) (Fin 0) r := fun _ _ _ _ _ =>
  ⟨fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) r, contDiff_const,
    fun _ _ _ => rfl⟩

variable (n N) in
/-- The term of `k` fields placed at `m` points with the constant form `1`, times `z`. -/
def constantTerm (z : ℂ) {k m : ℕ} (place : Fin k → Fin m) : ConfigurationTerm n N k :=
  ⟨z, m, place, 0, _, isSmoothOnCompactification_constant 1⟩

/-- The clusters of two points are as large as their distance over `√2`. -/
theorem clusterScale_pair {D : ℕ} (x : Fin 2 → EuclideanSpace ℝ (Fin D)) :
    clusterScale x Finset.univ = ‖x 0 - x 1‖ / Real.sqrt 2 :=
  QuantisationTheory.BVBFV.clusterScale_two x

/-- Passing the integral and the form costs a sign: on a curve an even parameter none, an odd
parameter of a second field that has passed a one-form and the integral none, and an odd parameter
that passes the integral alone one. -/
theorem parameterExponent_circle :
    ((constantTerm 1 Circle 1 (fun _ : Fin 2 => (0 : Fin 1))).parameterExponent
        (fun _ => (true, ⟨[()], List.cons_ne_nil _ _⟩)) ![1, 0]).negOnePow = 1 ∧
      ((constantTerm 1 Circle 1 (fun _ : Fin 2 => (0 : Fin 1))).parameterExponent
        (fun _ => (true, ⟨[()], List.cons_ne_nil _ _⟩)) ![0, 1]).negOnePow = -1 := by
  simp [ConfigurationTerm.parameterExponent, constantTerm, Fin.sum_univ_two, compositeDegree,
    Finset.sum_filter, Int.negOnePow_even]

variable [IsManifold (𝓡 n) ∞ N]

/-- Symmetry in the letters is the one of the boundary operator's functionals. -/
theorem isLetterSymmetric_iff {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
    (G : GaugeData n M N) (F : List (G.variables ι).Point → StateRing) :
    IsLetterSymmetric (aPart := G.aPart) (deg := G.deg) F ↔ IsWordSymmetric G F :=
  Iff.rfl

variable [T2Space N] [CompactSpace N]

/-- The exponent of the sign in front of `∫ u v [𝔸 𝔸]` in the product `∫ u 𝔸 • ∫ v 𝔸`, for letters
of degree `a` on a boundary of dimension `n` and coefficients of degrees `u` and `v`. -/
def bulletExponent (n : ℕ) (a u v : ℤ) : ℤ :=
  a * (n + v) + u * n

/-- **Letters are exchanged so that the product `•` is graded commutative**: the composite field of
two letters enters `∫ u 𝔸ⁱ • ∫ v 𝔸ʲ` and `∫ v 𝔸ʲ • ∫ u 𝔸ⁱ` equally, up to the Koszul signs of these
integrals, of degrees `u + a - n` and `v + a - n`, and of `u` and `v`. -/
theorem bullet_comm_of_mem_stateSpace {oN : Manifold.Orientation (𝓡 n) N}
    {F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ}
    (hF : F ∈ stateSpace ι aPart ρ deg oN) (inA : Bool) (i j : ι) (q : ℕ)
    (α : sideForms n N (bif inA then aPart else aPartᶜ) q) (u v : ℤ) :
    let a := compositeDegree n inA 1
    ((bulletExponent n a u v).negOnePow : ℤ) • F [⟨Sum.inr (inA, ⟨[i, j], by simp⟩, q), α⟩] =
      (((u + a - n) * (v + a - n) + u * v + bulletExponent n a v u).negOnePow : ℤ) •
        F [⟨Sum.inr (inA, ⟨[j, i], by simp⟩, q), α⟩] := by
  intro a
  have h := hF.2.1 [] [] inA [] [] i j q α
  simp only [List.nil_append] at h
  set k : ℤ := (if inA then (n : ℤ) - 1 else 1) * (if inA then (n : ℤ) - 1 else 1) with hk
  have hn : Even ((n : ℤ) * (n - 1)) := Int.even_mul_pred_self n
  have hka : Even (k - a * a - n) := by
    cases inA
    · rw [show k - a * a - n = -((n : ℤ) * (n - 1)) by simp [hk, a, compositeDegree]; ring]
      exact hn.neg
    · rw [show k - a * a - n = (n : ℤ) * (n - 1) - 2 * n by simp [hk, a, compositeDegree]; ring]
      exact hn.sub (even_two_mul _)
  have hsign : (bulletExponent n a u v + k).negOnePow =
      ((u + a - n) * (v + a - n) + u * v + bulletExponent n a v u).negOnePow := by
    rw [Int.negOnePow_eq_iff, show bulletExponent n a u v + k -
      ((u + a - n) * (v + a - n) + u * v + bulletExponent n a v u) = k - a * a - n -
        (n : ℤ) * (n - 1) + 2 * (u * n - u * v - u * a + a * n) by simp only [bulletExponent]; ring]
    exact (hka.sub hn).add (even_two_mul _)
  rw [h, ← hsign, Int.negOnePow_add, koszulSign, ← hk, Units.val_mul, mul_smul]
  simp [zsmul_eq_mul]

/-- In dimension `d = n + 1` two letters of a composite field `[𝔸ⁱ 𝔸ʲ]` are exchanged with the
sign `(-1) ^ d`. -/
theorem exchange_letters_of_inA {oN : Manifold.Orientation (𝓡 n) N}
    {F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ}
    (hF : F ∈ stateSpace ι aPart ρ deg oN) (i j : ι) (q : ℕ) (α : sideForms n N aPart q) :
    F [⟨Sum.inr (true, ⟨[i, j], by simp⟩, q), α⟩] =
      (-1) ^ (n + 1) * F [⟨Sum.inr (true, ⟨[j, i], by simp⟩, q), α⟩] := by
  have h := hF.2.1 [] [] true [] [] i j q α
  have hn : Even ((n : ℤ) - 1) ↔ Even (n + 1) := by
    rw [Int.even_sub_one, Nat.even_add_one, Int.even_coe_nat]
  rcases Nat.even_or_odd (n + 1) with he | he
  · have hk : ((((n : ℤ) - 1) * (n - 1)).negOnePow : ℤˣ) = 1 :=
      Int.negOnePow_even _ ((hn.2 he).mul_left _)
    simpa [koszulSign, hk, he.neg_one_pow] using h
  · have ho : Odd ((n : ℤ) - 1) := Int.not_even_iff_odd.1 fun h => Nat.not_even_iff_odd.2 he (hn.1 h)
    have hk : ((((n : ℤ) - 1) * (n - 1)).negOnePow : ℤˣ) = -1 := Int.negOnePow_odd _ (ho.mul ho)
    simpa [koszulSign, hk, he.neg_one_pow] using h

/-- Two letters of a composite field `[𝔹ᵢ 𝔹ⱼ]` are exchanged with the sign `-1`. -/
theorem exchange_letters_of_not_inA {oN : Manifold.Orientation (𝓡 n) N}
    {F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ}
    (hF : F ∈ stateSpace ι aPart ρ deg oN) (i j : ι) (q : ℕ) (α : sideForms n N aPartᶜ q) :
    F [⟨Sum.inr (false, ⟨[i, j], by simp⟩, q), α⟩] =
      -F [⟨Sum.inr (false, ⟨[j, i], by simp⟩, q), α⟩] := by
  simpa [koszulSign] using hF.2.1 [] [] false [] [] i j q α

/-- A constant factor such as `T_M`, which is not zero, does not change the space of states. -/
theorem smul_mem_stateSpace_iff {oN : Manifold.Orientation (𝓡 n) N} {T : LaurentSeries ℂ}
    (hT : T ≠ 0) {F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ} :
    T • F ∈ stateSpace ι aPart ρ deg oN ↔ F ∈ stateSpace ι aPart ρ deg oN :=
  Submodule.smul_mem_iff _ hT

/-! ### Constants -/

/-- **A constant is a state** on every closed manifold. -/
theorem one_mem_stateSpace (oN : Manifold.Orientation (𝓡 n) N) :
    one ∈ stateSpace ι aPart ρ deg oN := by
  refine ⟨⟨fun pre post i v v' => by simp [one], fun pre post i c v => by
      simp only [one, List.length_append, List.length_cons, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, if_false]
      rw [Algebra.smul_def, mul_zero],
    fun pre post x y => by simp [one]⟩, fun pre post inA u v a b q α => by simp [one],
    fun r k c => ⟨⟨0, fun e he q β => ?_⟩, fun e => ?_⟩⟩
  · simp only [orderCoefficient, one]
    split_ifs
    · rw [HahnSeries.coeff_one, if_neg he.ne]
    · rfl
  · by_cases hz : r = [] ∧ k = 0 ∧ e = 0
    · obtain ⟨rfl, rfl, rfl⟩ := hz
      refine ⟨[constantTerm n N 1 id], fun q β => ?_⟩
      simp only [orderCoefficient, variableList, one, List.map_singleton, List.sum_singleton,
        ConfigurationTerm.value]
      erw [configurationIntegral_no_points]
      simp only [constantTerm, ConfigurationTerm.integrand, ConfigurationTerm.parameterExponent,
        List.ofFn_zero, Finset.univ_eq_empty, Finset.sum_empty]
      erw [wedgeValue_cons_scalar (V := Fin 0 → EuclideanSpace ℝ (Fin n)), List.ofFn_zero]
      simp [wedgeValue, degreeSum, wedgeList]
      show (1 : ℂ) = ((1 : ℝ) : ℂ)
      simp
    · refine ⟨[], fun q β => ?_⟩
      simp only [orderCoefficient, variableList, one, List.length_append, List.length_map,
        List.length_ofFn, List.map_nil, List.sum_nil]
      split_ifs with hl
      · rw [HahnSeries.coeff_one, if_neg fun he => hz ⟨List.length_eq_zero_iff.1 (by omega),
          by omega, he⟩]
      · rfl

/-- A regular function of one field vanishes on the zero field. -/
theorem IsConfigurationSum.eq_zero_of_field {oN : Manifold.Orientation (𝓡 n) N}
    {c : Fin 1 → WordKind ι} {Φ : FieldFunction n N aPart c} (h : IsConfigurationSum oN c Φ)
    (q : Fin 1 → ℕ) : Φ q (fun _ => 0) = 0 := by
  obtain ⟨ts, hv⟩ := h
  rw [hv]
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hx
  have h0 : t.integrand (fun a => (c a).inDegree (q a))
      (fun _ => (0 : KindForms n N aPart _)) = fun _ _ _ => 0 := by
    funext x y w
    rw [ConfigurationTerm.integrand]
    refine Complex.ofReal_eq_zero.2 (wedgeValue_eq_zero_of_mem (q := q 0)
      (List.mem_cons_of_mem _ ?_) _)
    rw [List.mem_ofFn']
    exact ⟨0, Sigma.ext rfl (heq_of_eq (by ext v; rfl))⟩
  simp [ConfigurationTerm.value, h0, configurationIntegral, configurationIntegrand]

/-! ### A point -/

/-- The manifold of one point. -/
abbrev Pt : Type :=
  EuclideanSpace ℝ (Fin 0)

/-- The positive point. -/
abbrev oPt : Manifold.Orientation (𝓡 0) Pt :=
  Manifold.Orientation.euclidean 0

/-- The word of one letter, for a `𝔹`-field. -/
abbrev bLetter : WordKind Unit :=
  (false, ⟨[()], List.cons_ne_nil _ _⟩)

/-- The product of the values of the fields at the point. -/
def pointProduct {k : ℕ} (c : Fin k → WordKind ι) :
    FieldFunction 0 Pt (∅ : Set Pt) c := fun _ β =>
  ((∏ a, (β a).1 0 fun _ => 0 : ℝ) : ℂ)

/-- A product of forms on no vectors is the product of their values. -/
theorem wedgeValue_ofFn_no_vectors {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}
    (q : Fin k → ℕ) (f : ∀ a, V [⋀^Fin (q a)]→L[ℝ] ℝ) (w : Fin 0 → V) :
    wedgeValue (List.ofFn fun a => (⟨q a, f a⟩ : HomForm V)) w = ∏ a, f a fun _ => 0 := by
  have head : ∀ (p : ℕ) (g : V [⋀^Fin p]→L[ℝ] ℝ) (l : List (HomForm V)),
      wedgeValue (⟨p, g⟩ :: l) w = (g fun _ => 0) * wedgeValue l w := by
    intro p g l
    rcases p with _ | p
    · rw [wedgeValue_cons_scalar]
      exact congrArg (· * _) (congrArg g (funext fun a => a.elim0))
    · rw [wedgeValue_of_degreeSum_ne (by simp [degreeSum]),
        g.map_coord_zero (0 : Fin (p + 1)) rfl, zero_mul]
  induction k with
  | zero =>
    rw [List.ofFn_zero]
    simp [wedgeValue, degreeSum, wedgeList]
    rfl
  | succ k ih =>
    rw [List.ofFn_succ, Fin.prod_univ_succ, head, ih (fun a => q a.succ) fun a => f a.succ]

/-- **The product of the values of fields at one point is regular**: one point carries them all. -/
theorem isConfigurationSum_pointProduct {k : ℕ} (c : Fin (k + 1) → WordKind ι) :
    IsConfigurationSum oPt c (pointProduct c) := by
  refine ⟨[constantTerm 0 Pt 1 fun _ => (0 : Fin 1)], fun q β => ?_⟩
  simp only [List.map_singleton, List.sum_singleton, ConfigurationTerm.value]
  erw [configurationIntegral_point]
  simp only [constantTerm, ConfigurationTerm.integrand, one_mul]
  erw [wedgeValue_cons_scalar (V := Fin 1 → EuclideanSpace ℝ (Fin 0)),
    wedgeValue_ofFn_no_vectors (V := Fin 1 → EuclideanSpace ℝ (Fin 0)) q fun a =>
    (show EuclideanSpace ℝ (Fin 0) [⋀^Fin (q a)]→L[ℝ] ℝ from
      (β a).1 0).compContinuousLinearMap (ContinuousLinearMap.proj 0)]
  have hs : Manifold.frameSign (oPt.toFun 0)
      (fun a => (Fin.cast finrank_euclideanSpace_fin a : Fin 0).elim0) = 1 :=
    IntervalModel.pointSign_euclidean 0
  rw [hs]
  simp only [pointProduct, Complex.ofReal_one, one_mul]
  have he : (∏ a, ((show EuclideanSpace ℝ (Fin 0) [⋀^Fin (q a)]→L[ℝ] ℝ from
      (β a).1 0).compContinuousLinearMap (ContinuousLinearMap.proj (0 : Fin 1)))
        (fun _ => (0 : PowerVector 0 1))) = ∏ a, (β a).1 0 fun _ => 0 := rfl
  by_cases hq : ∀ a, q a = 0
  · rw [he]
    simp [ConfigurationTerm.parameterExponent, hq]
  · push Not at hq
    obtain ⟨a, ha⟩ := hq
    rw [Finset.prod_eq_zero (Finset.mem_univ a)
        ((β a).1 0 |>.map_coord_zero (⟨0, Nat.pos_of_ne_zero ha⟩ : Fin _) rfl), he,
      Finset.prod_eq_zero (Finset.mem_univ a)
        ((β a).1 0 |>.map_coord_zero (⟨0, Nat.pos_of_ne_zero ha⟩ : Fin _) rfl)]
    simp

/-- **A function that is not linear is not regular.** -/
theorem not_isConfigurationSum_const :
    ¬ IsConfigurationSum (aPart := (∅ : Set Pt)) oPt (fun _ : Fin 1 => bLetter) fun _ _ => 1 :=
  fun h => one_ne_zero (IsConfigurationSum.eq_zero_of_field h 0)

open scoped Classical in
/-- The functional that is `φ` on one field of the kind `i` and zero on all other lists. -/
def oneField (i : FieldKind ι) (φ : KindForms n N aPart i →ₗ[ℝ] ℂ) :
    List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ
  | [⟨Sum.inr j, α⟩] => if h : j = i then HahnSeries.single 0
      (φ (h ▸ (show KindForms n N aPart j from α))) else 0
  | _ => 0

variable {i : FieldKind ι} {φ : KindForms n N aPart i →ₗ[ℝ] ℂ}

omit [T2Space N] [CompactSpace N] in
theorem oneField_self (α : KindForms n N aPart i) :
    oneField (ρ := ρ) (deg := deg) i φ [⟨Sum.inr i, α⟩] = HahnSeries.single 0 (φ α) := by
  simp [oneField]

omit [T2Space N] [CompactSpace N] in
theorem oneField_of_ne {j : FieldKind ι} (h : j ≠ i) (α : KindForms n N aPart j) :
    oneField (ρ := ρ) (deg := deg) i φ [⟨Sum.inr j, α⟩] = 0 := by
  simp [oneField, h]

omit [T2Space N] [CompactSpace N] in
theorem oneField_of_length {l : List (compositeSpace n N ι ρ aPart deg).Point}
    (h : l.length ≠ 1) : oneField i φ l = 0 := by
  rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩
  · rfl
  · exact absurd rfl h
  · obtain ⟨_ | _, a⟩ := x <;> rfl

omit [T2Space N] [CompactSpace N] in
theorem oneField_mem :
    oneField i φ ∈ formalFunctions (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ) := by
  have hlen : ∀ pre post x, pre ≠ [] ∨ post ≠ [] →
      oneField (ρ := ρ) (deg := deg) i φ (pre ++ x :: post) = 0 :=
    fun pre post x h => oneField_of_length (by
      rcases h with h | h <;> have := List.length_pos_of_ne_nil h <;> (simp; omega))
  refine ⟨fun pre post j v v' => ?_, fun pre post j r v => ?_, fun pre post x y => ?_⟩
  · by_cases h : pre ≠ [] ∨ post ≠ []
    · simp [hlen _ _ _ h]
    push Not at h
    obtain ⟨rfl, rfl⟩ := h
    rcases j with j | j
    · exact (add_zero _).symm
    by_cases hj : j = i
    · subst hj
      refine (oneField_self _).trans ?_
      ext e
      simp only [HahnSeries.coeff_add, List.nil_append]
      erw [oneField_self v, oneField_self v']
      simp only [HahnSeries.coeff_single]
      split_ifs
      · exact φ.map_add v v'
      · simp
    · simp [oneField, hj]
  · by_cases h : pre ≠ [] ∨ post ≠ []
    · rw [hlen _ _ _ h, hlen _ _ _ h, Algebra.smul_def, mul_zero]
    push Not at h
    obtain ⟨rfl, rfl⟩ := h
    rw [Algebra.smul_def]
    rcases j with j | j
    · exact (mul_zero _).symm
    by_cases hj : j = i
    · subst hj
      refine (oneField_self _).trans ?_
      erw [oneField_self v, φ.map_smul]
      simp [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.C_apply,
        HahnSeries.single_mul_single]
    · simp [oneField, hj]
  · rw [oneField_of_length (by simp; omega), oneField_of_length (by simp; omega)]
    simp

/-- The value at the point. -/
def valueAtPoint (c : FieldKind ι) : KindForms 0 Pt (∅ : Set Pt) c →ₗ[ℝ] ℂ where
  toFun α := ((α.1 0 fun _ => 0 : ℝ) : ℂ)
  map_add' _ _ := Complex.ofReal_add _ _
  map_smul' _ _ := Complex.ofReal_mul _ _

/-- The value at the point of a `𝔹`-field of one letter, as a functional. -/
def fieldValue : List (boundarySpace 0 Pt Unit (∅ : Set Pt)).Point → LaurentSeries ℂ :=
  oneField (bLetter.inDegree 0) (valueAtPoint _)

/-- **The value of a field at the point is a state.** -/
theorem fieldValue_mem_stateSpace :
    fieldValue ∈ stateSpace Unit (∅ : Set Pt) Empty Empty.elim oPt := by
  have : Finite Pt := Finite.of_subsingleton
  refine (mem_stateSpace_iff_of_dim_zero oPt).2 ⟨oneField_mem, fun pre post inA u v a b q α => ?_⟩
  obtain rfl : a = b := rfl
  by_cases h : pre ≠ [] ∨ post ≠ []
  · rw [fieldValue, oneField_of_length, mul_zero]
    rcases h with h | h <;> have := List.length_pos_of_ne_nil h <;> simp <;> omega
  push Not at h
  obtain ⟨rfl, rfl⟩ := h
  have hne : ∀ x y : Unit, ∀ h, ((inA, ⟨u ++ x :: y :: v, h⟩, q) : FieldKind Unit) ≠
      bLetter.inDegree 0 := fun x y h e => by
    have := congrArg (fun z : FieldKind Unit => z.2.1.1.length) e
    simp at this
    omega
  simp only [List.nil_append, fieldValue]
  erw [oneField_of_ne (hne a a _)]
  simp

/-- The functional `1` on every list is not regular: it is not linear in a field. -/
theorem not_isRegularState_constant :
    ¬ IsRegularState oPt
      (fun _ : List (boundarySpace 0 Pt Unit (∅ : Set Pt)).Point => (1 : LaurentSeries ℂ)) := by
  intro h
  refine not_isConfigurationSum_const ?_
  convert (h [] 1 fun _ => bLetter).2 0 using 1
  funext q β
  simp [orderCoefficient]

/-! ### The order of letters -/

/-- The word of two letters, for a `𝔹`-field in degree zero. -/
abbrev twoLetters (a b : Bool) : FieldKind Bool :=
  (false, ⟨[a, b], List.cons_ne_nil _ _⟩, 0)

/-- The value at the point of a field of the word of the letters `a`, `b`. -/
def twoLetterValue (a b : Bool) :
    List (boundarySpace 0 Pt Bool (∅ : Set Pt)).Point → LaurentSeries ℂ :=
  oneField (twoLetters a b) (valueAtPoint _)

/-- A field that is one at the point. -/
def pointUnit : sideForms 0 Pt (∅ : Set Pt)ᶜ 0 :=
  ⟨fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 0) y) (Fin 0) 1,
    fun _ => contDiffOn_const.congr fun u _ => congrArg _ (Subsingleton.elim u 0),
    fun y hy => absurd (Set.notMem_empty y) hy⟩

/-- The antisymmetrised value of two letters is symmetric for the Koszul sign of odd letters. -/
theorem isLetterSymmetric_antisymmetrised :
    IsLetterSymmetric fun l => twoLetterValue true false l - twoLetterValue false true l := by
  intro pre post inA u v a b q α
  by_cases h : pre ≠ [] ∨ post ≠ []
  · simp only [twoLetterValue]
    rw [oneField_of_length, oneField_of_length, oneField_of_length, oneField_of_length]
    · simp
    all_goals rcases h with h | h <;> have := List.length_pos_of_ne_nil h <;> simp <;> omega
  push Not at h
  obtain ⟨rfl, rfl⟩ := h
  by_cases hk : inA = false ∧ u = [] ∧ v = [] ∧ q = 0
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := hk
    simp only [twoLetterValue, List.nil_append]
    cases a <;> cases b
    · erw [oneField_of_ne (i := twoLetters true false) (j := twoLetters false false) (by decide),
        oneField_of_ne (i := twoLetters false true) (j := twoLetters false false) (by decide)]
      simp
    · erw [oneField_self, oneField_of_ne (i := twoLetters true false) (j := twoLetters false true)
        (by decide), oneField_self, oneField_of_ne (i := twoLetters false true)
        (j := twoLetters true false) (by decide)]
      simp [koszulSign]
      rfl
    · erw [oneField_self, oneField_of_ne (i := twoLetters false true) (j := twoLetters true false)
        (by decide), oneField_self, oneField_of_ne (i := twoLetters true false)
        (j := twoLetters false true) (by decide)]
      simp [koszulSign]
      rfl
    · erw [oneField_of_ne (i := twoLetters true false) (j := twoLetters true true) (by decide),
        oneField_of_ne (i := twoLetters false true) (j := twoLetters true true) (by decide)]
      simp
  · have hne : ∀ x y x' y' : Bool, ∀ h, ((inA, ⟨u ++ x :: y :: v, h⟩, q) : FieldKind Bool) ≠
        twoLetters x' y' := fun x y x' y' h e => hk (by
      simp only [Prod.ext_iff, Subtype.ext_iff] at e
      obtain ⟨h1, h2, h3⟩ := e
      rcases u with _ | ⟨u₀, _ | ⟨u₁, u⟩⟩
      · exact ⟨h1, rfl, by simpa using (List.cons.inj (List.cons.inj h2).2).2, h3⟩
      · simp at h2
      · simp at h2)
    simp only [twoLetterValue, List.nil_append]
    erw [oneField_of_ne (hne a b _ _ _), oneField_of_ne (hne a b _ _ _),
      oneField_of_ne (hne b a _ _ _), oneField_of_ne (hne b a _ _ _)]
    simp

/-- **A functional that orders the letters is not a state.** -/
theorem ordered_not_mem_stateSpace :
    twoLetterValue true false ∉ stateSpace Bool (∅ : Set Pt) Empty Empty.elim oPt := by
  rintro ⟨-, h, -⟩
  have h1 := h [] [] false [] [] true false 0 pointUnit
  simp only [twoLetterValue, List.nil_append] at h1
  erw [oneField_self, oneField_of_ne (i := twoLetters true false) (j := twoLetters false true)
    (by decide)] at h1
  simp [valueAtPoint, pointUnit] at h1

/-! ### The circle -/

section Circle

open Manifold RegularFunctionalSanity DiscModel QuantisationTheory.BVBFV

variable {p d : ℕ} {Q : PolarisedManifold (p + d)}

/-- A multiple of a kernel has the multiple of its form. -/
theorem kernelForm_add_smul {n q : ℕ} {P : PolarisedManifold n}
    (γ γ' : (Fin 1 → P.N) → PowerVector n 1 [⋀^Fin q]→L[ℝ] ℝ) (r : ℝ) :
    kernelForm (γ + r • γ') = kernelForm γ + r • kernelForm γ' := by
  funext x
  ext v
  rfl

/-- A regular function of one field of degree `d` on a boundary is given by smooth kernels on one
point of the complementary degree. -/
theorem exists_kernels_of_isConfigurationSum {I : {I : List Unit // I ≠ []}}
    {Φ : FieldFunction (p + d) Q.N Q.aPart fun _ : Fin 1 => ((true, I) : WordKind Unit)}
    (h : IsConfigurationSum Q.boundaryOrientation _ Φ) :
    ∃ γ γ' : (Fin 1 → Q.N) → PowerVector (p + d) 1 [⋀^Fin p]→L[ℝ] ℝ,
      IsSmoothKernel γ ∧ IsSmoothKernel γ' ∧
      ∀ α : KindForms (p + d) Q.N Q.aPart (WordKind.inDegree (true, I) d),
        Φ (fun _ => d) (fun _ => α) =
          ((integral (𝓡 (p + d)) Q.boundaryOrientation
              (wedgeForms (kernelForm γ) α.1) : ℝ) : ℂ) +
            Complex.I * ((integral (𝓡 (p + d)) Q.boundaryOrientation
              (wedgeForms (kernelForm γ') α.1) : ℝ) : ℂ) := by
  obtain ⟨ts, hts, hv⟩ := isLogSum_of_isConfigurationSum h
  suffices key : ∃ γ γ' : (Fin 1 → Q.N) → PowerVector (p + d) 1 [⋀^Fin p]→L[ℝ] ℝ,
      IsSmoothKernel γ ∧ IsSmoothKernel γ' ∧
      ∀ α : KindForms (p + d) Q.N Q.aPart (WordKind.inDegree (true, I) d),
        (ts.map fun t => t.value Q.boundaryOrientation (fun _ => ((true, I) : WordKind Unit))
            (fun _ => d) fun _ => α).sum =
          ((integral (𝓡 (p + d)) Q.boundaryOrientation
              (wedgeForms (kernelForm γ) α.1) : ℝ) : ℂ) +
            Complex.I * ((integral (𝓡 (p + d)) Q.boundaryOrientation
              (wedgeForms (kernelForm γ') α.1) : ℝ) : ℂ) by
    obtain ⟨γ, γ', h1, h2, h3⟩ := key
    exact ⟨γ, γ', h1, h2, fun α => (hv _ _).trans (h3 α)⟩
  clear hv
  induction ts with
  | nil =>
    refine ⟨0, 0, isSmoothKernel_zero, isSmoothKernel_zero, fun α => ?_⟩
    have hz : kernelForm (P := Q) (0 : (Fin 1 → Q.N) → PowerVector (p + d) 1 [⋀^Fin p]→L[ℝ] ℝ) =
        0 := by funext x; ext v; rfl
    have hw : wedgeForms (0 : (x : Q.N) → TangentSpace (𝓡 (p + d)) x [⋀^Fin p]→L[ℝ] ℝ) α.1 = 0 := by
      rw [← zero_smul ℝ (0 : (x : Q.N) → TangentSpace (𝓡 (p + d)) x [⋀^Fin p]→L[ℝ] ℝ),
        LocalCohomology.wedgeForms_smul_left, zero_smul]
    simp [hz, hw, CechDeRham.integral_zero]
  | cons t ts ih =>
    obtain ⟨γ, γ', hγ, hγ', hs⟩ := ih fun u hu => hts u (List.mem_cons_of_mem _ hu)
    obtain ⟨w, m, place, surj, deg, K⟩ := t
    have hK := (hts _ List.mem_cons_self).1
    obtain rfl : m = 1 := le_antisymm (by simpa using Fintype.card_le_of_surjective place surj)
      (place 0).pos
    obtain rfl : place = fun _ => 0 := funext fun _ => Subsingleton.elim _ _
    by_cases hd : deg = p
    · subst deg
      have hK' : IsSmoothKernel (P := Q) K := fun c =>
        (hK c).mono fun u hu => ⟨hu, Function.injective_of_subsingleton _⟩
      set a : ℂ := w * ((((⟨w, 1, fun _ => 0, surj, p, K⟩ : CornerTerm (p + d) Q.N 1)
        |>.parameterExponent (fun _ => ((true, I) : WordKind Unit)) fun _ => d).negOnePow : ℤˣ) : ℤ)
      refine ⟨γ + a.re • K, γ' + a.im • K, fun c => (hγ c).add ((hK' c).const_smul a.re),
        fun c => (hγ' c).add ((hK' c).const_smul a.im), fun α => ?_⟩
      rw [List.map_cons, List.sum_cons, hs α]
      have hone : configurationIntegral (emptyOrientation (p + d)) Q.boundaryOrientation
          ((⟨w, 1, fun _ => 0, surj, p, K⟩ : CornerTerm (p + d) Q.N 1).integrand
            (aPart := Q.aPart) (fun _ => WordKind.inDegree (true, I) d) fun _ => α) =
          ((integral (𝓡 (p + d)) Q.boundaryOrientation
            (wedgeForms (kernelForm (P := Q) K) α.1) : ℝ) : ℂ) := by
        refine Eq.trans (congrArg _ (funext fun x => funext fun y => funext fun v =>
          congrArg Complex.ofReal ?_)) (configurationIntegral_onlyPoint (emptyOrientation (p + d))
            Q.boundaryOrientation (0 : Fin 1) rfl rfl (IsSmoothForm.continuousInCharts _
              (WedgeAlgebra.isSmoothForm_wedgeForms (isSmoothForm_kernelForm hK') α.2.1)))
        rw [List.ofFn_succ, List.ofFn_zero]
        erw [wedgeValue_oneEntry _ _ (show p + d = 0 * (p + d + 1) + 1 * (p + d) by simp)]
        have hy : y = fun _ => y 0 := funext fun k => congrArg y (Subsingleton.elim k 0)
        rw [hy]
        rfl
      have hsm : ∀ {γ : (Fin 1 → Q.N) → PowerVector (p + d) 1 [⋀^Fin p]→L[ℝ] ℝ},
          IsSmoothKernel γ → IsSmoothForm (𝓡 (p + d)) (wedgeForms (kernelForm γ) α.1) :=
        fun h => WedgeAlgebra.isSmoothForm_wedgeForms (isSmoothForm_kernelForm h) α.2.1
      have hlin : ∀ (γ : (Fin 1 → Q.N) → PowerVector (p + d) 1 [⋀^Fin p]→L[ℝ] ℝ),
          IsSmoothKernel γ → ∀ r : ℝ,
          integral (𝓡 (p + d)) Q.boundaryOrientation
              (wedgeForms (kernelForm (γ + r • K)) α.1) =
            integral (𝓡 (p + d)) Q.boundaryOrientation (wedgeForms (kernelForm γ) α.1) +
              r * integral (𝓡 (p + d)) Q.boundaryOrientation
                (wedgeForms (kernelForm (P := Q) K) α.1) := fun γ hγ r => by
        rw [kernelForm_add_smul, show wedgeForms (kernelForm γ + r • kernelForm (P := Q) K) α.1 =
          wedgeForms (kernelForm γ) α.1 + r • wedgeForms (kernelForm (P := Q) K) α.1 from
            funext fun x => (WedgeAlgebra.wedgeAt_add_left _ _ _).trans
              (congrArg _ (WedgeAlgebra.wedgeAt_smul_left _ _ _))]
        exact CechDeRham.integral_add_smul _ (hsm hγ) (hsm hK') r
      rw [hlin γ hγ, hlin γ' hγ', CornerTerm.value]
      erw [hone]
      push_cast
      linear_combination (((integral (𝓡 (p + d)) Q.boundaryOrientation
        (wedgeForms (kernelForm (P := Q) K) α.1) : ℝ) : ℂ)) * (Complex.re_add_im a).symm
    · refine ⟨γ, γ', hγ, hγ', fun α => ?_⟩
      rw [List.map_cons, List.sum_cons, hs α]
      have h0 : (⟨w, 1, fun _ => 0, surj, deg, K⟩ : CornerTerm (p + d) Q.N 1).integrand
          (aPart := Q.aPart) (fun _ => WordKind.inDegree (true, I) d) (fun _ => α) =
            fun _ _ _ => 0 := by
        funext x y v
        simp only [CornerTerm.integrand]
        rw [List.ofFn_succ, List.ofFn_zero]
        refine Complex.ofReal_eq_zero.2 (wedgeValue_of_degreeSum_ne ?_ _)
        simp [degreeSum]
        omega
      simp [CornerTerm.value, h0, configurationIntegral, configurationIntegrand]

/-- A regular function of one field on a boundary gives a functional with smooth kernels. -/
theorem isRegular_singleField_of_isConfigurationSum {I : {I : List Unit // I ≠ []}}
    {Φ : FieldFunction (p + d) Q.N Q.aPart fun _ : Fin 1 => ((true, I) : WordKind Unit)}
    (h : IsConfigurationSum Q.boundaryOrientation _ Φ)
    (φ : (boundaryFields Q).space (aKind Q d) →ₗ[ℝ] ℂ)
    (hφ : ∀ α : formsOn Q Q.aPart d, φ α = Φ (fun _ => d) fun _ => α) :
    _root_.BVBFV.IsRegular (singleField noFields (aKind Q d) φ) := by
  obtain ⟨γ, γ', hγ, hγ', hv⟩ := exists_kernels_of_isConfigurationSum h
  refine RegularFunctionalSanity.isRegular_singleField _ _ ⟨p, γ, γ', hγ, hγ', fun β => ?_⟩
  refine ((hφ _).trans (hv (β 0))).trans (finsum_setIntegral_oneBoundaryPoint_complex _ _
    (IsSmoothForm.continuousInCharts _
      (WedgeAlgebra.isSmoothForm_wedgeForms (isSmoothForm_kernelForm hγ) (β 0).2.1))
    (IsSmoothForm.continuousInCharts _
      (WedgeAlgebra.isSmoothForm_wedgeForms (isSmoothForm_kernelForm hγ') (β 0).2.1))
    _ fun x y w => ?_).symm
  rw [List.ofFn_succ, List.ofFn_zero]
  erw [wedgeValue_oneEntry _ _ (by simp), wedgeValue_oneEntry _ _ (by simp)]
  rw [show y = fun _ => y 0 from funext fun k => congrArg y (Subsingleton.elim k 0)]
  rfl

/-- The word of one letter, for an `𝔸`-field. -/
abbrev aLetter : WordKind Unit :=
  (true, ⟨[()], List.cons_ne_nil _ _⟩)

/-- The function of a field on the circle that is its value at a point. -/
def pointEvaluation : FieldFunction 1 disc.N disc.aPart fun _ : Fin 1 => aLetter := fun _ β =>
  (((β 0).1 basePoint fun _ => 0 : ℝ) : ℂ)

/-- **The value at a point of the circle is not regular**: on one point of a curve there are
integrals only. -/
theorem not_isConfigurationSum_pointEvaluation :
    ¬ IsConfigurationSum disc.boundaryOrientation _ pointEvaluation := fun h =>
  not_isRegular_pointValue (isRegular_singleField_of_isConfigurationSum (p := 1) (d := 0) h
    circleValue fun α => congrArg (fun v => (((α.1 basePoint) v : ℝ) : ℂ))
      (Subsingleton.elim _ _))

/-- The integral against the kernel that is not smooth of a form of degree one, zero in other
degrees. -/
def roughValue : (m : ℕ) → sideForms 1 disc.N disc.aPart m → ℂ
  | 1, α => absIntegral α
  | _, _ => 0

/-- The function of a field on the circle that integrates it against a kernel that is not
smooth. -/
def roughIntegral : FieldFunction 1 disc.N disc.aPart fun _ : Fin 1 => aLetter := fun q β =>
  roughValue (q 0) (β 0)

/-- **An integral against a kernel that is not smooth is not regular**, integrable as it is. -/
theorem not_isConfigurationSum_roughIntegral :
    ¬ IsConfigurationSum disc.boundaryOrientation _ roughIntegral := fun h =>
  not_isRegular_absIntegral (isRegular_singleField_of_isConfigurationSum (p := 0) (d := 1) h
    absIntegral fun _ => rfl)

end Circle

/-! ### The integral of a field -/

section FieldIntegral

open Manifold Module Set

/-- The integral of a field of top degree, as a linear map. -/
def integralValue (oN : Manifold.Orientation (𝓡 n) N) :
    KindForms n N (∅ : Set N) (bLetter.inDegree n) →ₗ[ℝ] ℂ where
  toFun α := ((integral (𝓡 n) oN α.1 : ℝ) : ℂ)
  map_add' α β := by
    simp only [Submodule.coe_add, CechDeRham.integral_add oN α.2.1 β.2.1, Complex.ofReal_add]
  map_smul' r α := by
    simp only [Submodule.coe_smul, CechDeRham.integral_smul oN α.2.1, Complex.ofReal_mul,
      RingHom.id_apply, Complex.real_smul]

/-- The integral of a `𝔹`-field of one letter over the manifold, as a functional. -/
def fieldIntegral (oN : Manifold.Orientation (𝓡 n) N) :
    List (boundarySpace n N Unit (∅ : Set N)).Point → LaurentSeries ℂ :=
  oneField (bLetter.inDegree n) (integralValue oN)

/-- The value of a field of top degree at one point with the constant form is the integral of the
field. -/
theorem constantTerm_onePoint (oN : Manifold.Orientation (𝓡 n) N) (z : ℂ)
    (γ : KindForms n N (∅ : Set N) (bLetter.inDegree n)) :
    configurationIntegral (emptyOrientation n) oN
      ((constantTerm n N z fun _ : Fin 1 => (0 : Fin 1)).integrand
        (fun _ => bLetter.inDegree n) fun _ => γ) = integralValue oN γ := by
  let α : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin n]→L[ℝ] ℂ := fun y =>
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (1 : ℂ)).compContinuousAlternatingMap (γ.1 y)
  have hF : (constantTerm n N z fun _ : Fin 1 => (0 : Fin 1)).integrand
        (fun _ => bLetter.inDegree n) (fun _ => γ) =
      fun _ (y : Fin 1 → N) (w : Fin (0 * (n + 1) + 1 * n) → ConfigurationVector n 0 1) =>
        α (y 0) fun a => (w (Fin.cast (by simp) a)).2 0 := by
    funext x y w
    simp only [ConfigurationTerm.integrand, constantTerm]
    erw [List.ofFn_succ, List.ofFn_zero]
    erw [wedgeValue_oneEntry _ _ (show 0 + n = 0 * (n + 1) + 1 * n by simp),
      LocalCohomology.wedgeAt_degree_zero]
    refine (Complex.ofReal_mul _ _).trans ?_
    show ((1 : ℝ) : ℂ) * _ = _
    rw [Complex.ofReal_one, one_mul]
    simp [α]
    refine Eq.trans ?_ ((Complex.real_smul ..).trans (mul_one _)).symm
    rfl
  have hα : ContinuousInCharts (𝓡 n) α := fun c v =>
    (ContinuousLinearMap.continuous _).comp_continuousOn (γ.2.1.continuousInCharts _ c v)
  rw [hF]
  erw [configurationIntegral_oneBoundaryPoint _ _ hα, integral_smulRight]
  simp [integralValue]

omit [T2Space N] [CompactSpace N] in
/-- A field of another degree at one point with the constant form gives nothing. -/
theorem constantTerm_onePoint_of_ne (z : ℂ) {m : ℕ}
    (hm : m ≠ n) (γ : KindForms n N (∅ : Set N) (bLetter.inDegree m)) :
    (constantTerm n N z fun _ : Fin 1 => (0 : Fin 1)).integrand
      (fun _ => bLetter.inDegree m) (fun _ => γ) = fun _ _ _ => 0 := by
  funext x y w
  simp only [ConfigurationTerm.integrand, constantTerm]
  erw [List.ofFn_succ, List.ofFn_zero]
  refine Complex.ofReal_eq_zero.2
    (wedgeValue_of_degreeSum_ne (V := Fin 1 → EuclideanSpace ℝ (Fin n)) ?_ _)
  simp [degreeSum, hm]

/-- **The integral of a field over the manifold is a state**, in every dimension. -/
theorem fieldIntegral_mem_stateSpace (oN : Manifold.Orientation (𝓡 n) N) :
    fieldIntegral oN ∈ stateSpace Unit (∅ : Set N) Empty Empty.elim oN := by
  refine ⟨oneField_mem, fun pre post inA u v a b q α => ?_,
    fun r k c => ⟨⟨0, fun e he q β => ?_⟩, fun e => ?_⟩⟩
  · obtain rfl : a = b := rfl
    by_cases h : pre ≠ [] ∨ post ≠ []
    · rw [fieldIntegral, oneField_of_length, mul_zero]
      rcases h with h | h <;> have := List.length_pos_of_ne_nil h <;> simp <;> omega
    push Not at h
    obtain ⟨rfl, rfl⟩ := h
    have hne : ∀ h, ((inA, ⟨u ++ a :: a :: v, h⟩, q) : FieldKind Unit) ≠ bLetter.inDegree n :=
      fun h e => by
        have := congrArg (fun z : FieldKind Unit => z.2.1.1.length) e
        simp at this
        omega
    simp only [List.nil_append, fieldIntegral]
    erw [oneField_of_ne (hne _)]
    simp
  · simp only [orderCoefficient, fieldIntegral]
    generalize variableList r (fun a => (c a).inDegree (q a)) β = l
    unfold oneField
    split <;> (try split_ifs) <;> simp [he.ne]
  · obtain rfl : r = [] := by
      rcases r with _ | ⟨⟨⟨_, _, z⟩, _⟩, _⟩
      · rfl
      · exact z.elim
    by_cases hk : k = 1 ∧ e = 0
    · obtain ⟨rfl, rfl⟩ := hk
      by_cases hc : c = fun _ => bLetter
      · subst hc
        refine ⟨[constantTerm n N ((-1) ^ n) fun _ : Fin 1 => (0 : Fin 1)], fun q β => ?_⟩
        obtain ⟨m, rfl⟩ : ∃ m, q = fun _ => m :=
          ⟨q 0, funext fun a => by rw [Fin.fin_one_eq_zero a]⟩
        obtain ⟨γ, rfl⟩ : ∃ γ : KindForms n N (∅ : Set N) (bLetter.inDegree m), β = fun _ => γ :=
          ⟨β 0, funext fun a => by obtain rfl := Fin.fin_one_eq_zero a; rfl⟩
        simp only [orderCoefficient, variableList, List.map_nil, List.nil_append, List.ofFn_succ,
          List.ofFn_zero, List.map_singleton, List.sum_singleton, ConfigurationTerm.value,
          fieldIntegral]
        by_cases hm : m = n
        · subst hm
          erw [constantTerm_onePoint oN ((-1) ^ m) γ]
          erw [oneField_self]
          have hx : (constantTerm m N ((-1 : ℂ) ^ m) fun _ : Fin 1 => (0 : Fin 1)).parameterExponent
              (fun _ : Fin 1 => bLetter) (fun _ => m) = -(m : ℤ) := by
            simp [ConfigurationTerm.parameterExponent, constantTerm, compositeDegree]
          rw [hx]
          simp [constantTerm, Int.negOnePow_def, ← mul_pow]
        · erw [constantTerm_onePoint_of_ne ((-1) ^ n) hm γ,
            oneField_of_ne (fun e => hm (congrArg (fun z : FieldKind Unit => z.2.2) e))]
          simp [configurationIntegral, configurationIntegrand]
      · refine ⟨[], fun q β => ?_⟩
        simp only [orderCoefficient, variableList, List.map_nil, List.sum_nil, List.nil_append,
          List.ofFn_succ, List.ofFn_zero, fieldIntegral]
        erw [oneField_of_ne fun e => hc (funext fun a => by
          rw [Fin.fin_one_eq_zero a]
          exact congrArg (fun z : FieldKind Unit => (z.1, z.2.1)) e)]
        simp
    · refine ⟨[], fun q β => ?_⟩
      simp only [orderCoefficient, fieldIntegral, List.map_nil, List.sum_nil]
      by_cases hl : k = 1
      · subst hl
        simp only [variableList, List.map_nil, List.nil_append, List.ofFn_succ, List.ofFn_zero]
        by_cases hh : ((c 0).inDegree (q 0) : FieldKind Unit) = bLetter.inDegree n
        · generalize β 0 = γ
          revert γ
          rw [hh]
          intro γ
          erw [oneField_self]
          rw [HahnSeries.coeff_single]
          split_ifs with he
          · exact absurd ⟨rfl, he⟩ hk
          · rfl
        · erw [oneField_of_ne hh]
          simp
      · rw [oneField_of_length (by simpa [variableList] using hl)]
        simp

end FieldIntegral

/-! ### Smooth forms on the compactified configurations -/

section Compactification

open Filter QuantisationTheory.BVBFV

/-- **One embedding shows it**: whether a form is smooth on the compactified configurations does
not depend on the embedding. -/
theorem isSmoothOnCompactification_iff {m q D : ℕ} {ε : N → EuclideanSpace ℝ (Fin D)}
    (h₁ : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε) (h₂ : Function.Injective ε)
    (h₃ : ∀ y, Function.Injective (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε y))
    (κ : (Fin m → N) → PowerVector n m [⋀^Fin q]→L[ℝ] ℝ) :
    IsSmoothOnCompactification κ ↔
      ∃ Θ : BlowupSpace D m → BlowupSpace D m [⋀^Fin q]→L[ℝ] ℝ, ContDiff ℝ ∞ Θ ∧
        ∀ y, Function.Injective y → ∀ w, κ y w = blowupPullback ε Θ y w := by
  refine ⟨fun h => h D ε h₁ (h₁.continuous.isClosedEmbedding h₂).isEmbedding h₃,
    fun ⟨Θ, hΘ, hκ⟩ D' ε' h₁' h₂' h₃' => ?_⟩
  obtain ⟨Θ', hΘ', h⟩ := exists_blowupPullback_eq h₁ h₂ h₃ h₁' h₂'.injective h₃' hΘ
  exact ⟨Θ', hΘ', fun y hy w => (hκ y hy w).trans (h y hy w)⟩

/-- **On one point they are the smooth forms of the manifold.** -/
theorem isSmoothOnCompactification_onePoint {p : ℕ}
    {γ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ} :
    IsSmoothOnCompactification (pointForm (0 : Fin 1) γ) ↔ Manifold.IsSmoothForm (𝓡 n) γ :=
  ⟨fun h => RegularPrimitive.isSmoothForm_of_isLogForm (isLogForm_of_isSmoothOnCompactification h),
    isSmoothOnCompactification_pointForm 0⟩

/-- A function of two points of the circle, as a form. -/
def pairFunction (f : (Fin 2 → Circle) → ℝ) (y : Fin 2 → Circle) :
    PowerVector 1 2 [⋀^Fin 0]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) (f y)

/-- A function of two points of the circle is smooth on their compactified configurations if it is
a smooth function of the positions and the normalised clusters in the plane. -/
theorem isSmoothOnCompactification_pairFunction_iff {f : (Fin 2 → Circle) → ℝ} :
    IsSmoothOnCompactification (n := 1) (pairFunction f) ↔
      ∃ φ : BlowupSpace 2 2 → ℝ, ContDiff ℝ ∞ φ ∧
        ∀ y, Function.Injective y → f y = φ (blowupMap (circleInPlane ∘ y)) := by
  rw [isSmoothOnCompactification_iff contMDiff_circleInPlane
    (Complex.orthonormalBasisOneI.repr.injective.comp Subtype.val_injective)
    injective_mfderiv_circleInPlane]
  constructor
  · rintro ⟨Θ, hΘ, h⟩
    refine ⟨fun z => Θ z fun _ => 0, ((ContinuousAlternatingMap.apply ℝ (BlowupSpace 2 2) ℝ
      (fun _ : Fin 0 => 0)).contDiff).comp hΘ, fun y hy => (h y hy fun _ => 0).trans ?_⟩
    exact congrArg (Θ _) (Subsingleton.elim _ _)
  · rintro ⟨φ, hφ, h⟩
    exact ⟨fun z => ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) (φ z),
      (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ (BlowupSpace 2 2) ℝ
        (Fin 0)).toContinuousLinearEquiv.contDiff.comp hφ, fun y hy w => h y hy⟩

/-- The normalised cluster of two points is their direction over `√2`. -/
theorem cluster_pair {D : ℕ} (x : Fin 2 → EuclideanSpace ℝ (Fin D)) :
    (blowupMap x).2 Finset.univ 0 = (Real.sqrt 2 * ‖x 0 - x 1‖)⁻¹ • (x 0 - x 1) := by
  have h0 : centredPositions x Finset.univ 0 = (2 : ℝ)⁻¹ • (x 0 - x 1) := by
    simp [centredPositions, Fin.sum_univ_two]
    module
  have h2 := Real.mul_self_sqrt (zero_le_two (α := ℝ))
  show (clusterScale x Finset.univ)⁻¹ • centredPositions x Finset.univ 0 = _
  rw [clusterScale_pair, h0, smul_smul]
  congr 1
  rw [inv_div, mul_inv, div_mul_eq_mul_div, div_eq_mul_inv]
  congr 1
  field_simp
  linarith

/-- The distance of two points of the circle. -/
def chord (y : Fin 2 → Circle) : ℝ :=
  ‖(y 0 : ℂ) - y 1‖

/-- The distance in the plane. -/
theorem norm_circleInPlane_sub (y : Fin 2 → Circle) :
    ‖circleInPlane (y 0) - circleInPlane (y 1)‖ = chord y := by
  rw [circleInPlane, circleInPlane, ← map_sub, LinearIsometryEquiv.norm_map, chord]

/-- The height of the direction from the second of two points of the circle to the first. -/
def direction (y : Fin 2 → Circle) : ℝ :=
  ((y 0 : ℂ) - y 1).im / chord y

/-- **The direction of two points is smooth on the compactified configurations**, where it tells
apart the ways in which points meet. -/
theorem isSmoothOnCompactification_direction :
    IsSmoothOnCompactification (n := 1) (pairFunction direction) := by
  refine isSmoothOnCompactification_pairFunction_iff.2
    ⟨fun z => Real.sqrt 2 * z.2 Finset.univ 0 1, by fun_prop, fun y hy => ?_⟩
  simp only [cluster_pair, Function.comp_apply, norm_circleInPlane_sub]
  simp [direction, circleInPlane]
  field_simp

/-- The direction has no continuous extension to pairs of points that agree. -/
theorem not_continuous_direction :
    ¬ ∃ g : (Fin 2 → Circle) → ℝ, Continuous g ∧ ∀ y, Function.Injective y → direction y = g y := by
  rintro ⟨g, hg, h⟩
  let y : ℝ → Fin 2 → Circle := fun t => ![Circle.exp t, Circle.exp (-t)]
  have hy : Continuous y := continuous_pi fun i => by
    fin_cases i
    · exact Circle.exp.continuous
    · exact Circle.exp.continuous.comp continuous_neg
  have hsub : ∀ t, ((y t 0 : ℂ) - y t 1) = (2 * Real.sin t : ℝ) * Complex.I := fun t => by
    have h2 := Complex.two_sin t
    simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one, Circle.coe_exp]
    push_cast
    linear_combination (Complex.exp (t * Complex.I) - Complex.exp (-t * Complex.I)) * Complex.I_sq -
      Complex.I * h2
  have hd : ∀ t, Real.sin t ≠ 0 → g (y t) = Real.sin t / |Real.sin t| := fun t ht => by
    have hne : (y t 0 : ℂ) ≠ y t 1 := sub_ne_zero.1 (by
      rw [hsub]
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 (mul_ne_zero two_ne_zero ht)) Complex.I_ne_zero)
    rw [← h _ (fun i j hij => by
        fin_cases i <;> fin_cases j <;> first | rfl | exact absurd (congrArg _ hij) hne |
          exact absurd (congrArg _ hij.symm) hne),
      direction, chord, hsub, norm_mul, Complex.norm_I, Complex.norm_real, mul_one,
      Complex.im_ofReal_mul, Complex.I_im, mul_one, Real.norm_eq_abs, abs_mul, abs_two,
      mul_div_mul_left _ _ two_ne_zero]
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < Real.sin t :=
    eventually_of_mem (Ioo_mem_nhdsGT Real.pi_pos) fun t ht =>
      Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have h1 : Tendsto (fun t => g (y t)) (𝓝[>] 0) (𝓝 1) :=
    tendsto_const_nhds.congr' (hpos.mono fun t ht => by
      dsimp only
      rw [hd t ht.ne', abs_of_pos ht, div_self ht.ne'])
  have h2 : Tendsto (fun t => g (y (-t))) (𝓝[>] 0) (𝓝 (-1)) :=
    tendsto_const_nhds.congr' (hpos.mono fun t ht => by
      dsimp only
      rw [hd (-t) (by simpa using ht.ne'), Real.sin_neg, abs_neg, abs_of_pos ht, neg_div,
        div_self ht.ne'])
  have h3 := tendsto_nhds_unique h1 (((hg.comp hy).tendsto 0).mono_left nhdsWithin_le_nhds)
  have h4 := tendsto_nhds_unique h2
    (((hg.comp (hy.comp continuous_neg)).tendsto 0).mono_left nhdsWithin_le_nhds)
  simp only [Function.comp_apply, neg_zero] at h3 h4
  linarith

/-- **The distance of two points is smooth on the compactified configurations.** -/
theorem isSmoothOnCompactification_chord :
    IsSmoothOnCompactification (n := 1) (pairFunction chord) := by
  refine isSmoothOnCompactification_pairFunction_iff.2
    ⟨fun z => Real.sqrt 2 * inner ℝ (z.1 0 - z.1 1) (z.2 Finset.univ 0),
      contDiff_const.mul (ContDiff.inner ℝ (by fun_prop) (by fun_prop)), fun y hy => ?_⟩
  simp only [cluster_pair, real_inner_smul_right]
  simp only [blowupMap, real_inner_self_eq_norm_sq, Function.comp_apply, norm_circleInPlane_sub]
  field_simp

/-- A function of two points that is smooth on their compactified configurations is smooth up to
the end as the points meet. -/
theorem exists_contDiff_circlePair {f : (Fin 2 → Circle) → ℝ}
    (hf : IsSmoothOnCompactification (n := 1) (pairFunction f)) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ h, 0 < h → h < 1 → f (circlePair h) = g h := by
  obtain ⟨φ, hφ, h⟩ := isSmoothOnCompactification_pairFunction_iff.1 hf
  refine ⟨φ ∘ pairPath, hφ.comp contDiff_pairPath, fun t h0 h1 => ?_⟩
  rw [h _ (injective_circlePair h0 h1), circleInPlane_comp_circlePair,
    blowupMap_pair h0 (by linarith [Real.pi_gt_three])]
  rfl

/-- The distance of the points at the angles `0` and `h`. -/
theorem chord_circlePair {h : ℝ} (h0 : 0 < h) (h1 : h < 1) :
    chord (circlePair h) = 2 * Real.sin (h / 2) := by
  have := circleInPlane_comp_circlePair h
  rw [← norm_circlePoint_sub h0 h1, ← norm_circleInPlane_sub,
    ← show circleInPlane (circlePair h 0) = circlePoint 0 from congrFun this 0,
    ← show circleInPlane (circlePair h 1) = circlePoint h from congrFun this 1]

/-- **The root of the distance is not smooth on the compactified configurations**, though
continuous. -/
theorem not_isSmoothOnCompactification_sqrt_chord :
    ¬ IsSmoothOnCompactification (n := 1) (pairFunction fun y => Real.sqrt (chord y)) := by
  intro H
  obtain ⟨g, hg, h⟩ := exists_contDiff_circlePair H
  have hs : (fun t => g t ^ 2) =ᶠ[𝓝[>] 0] fun t => 2 * Real.sin (t / 2) :=
    eventually_small_angle.mono fun t ht => by
      have hp : 0 ≤ Real.sin (t / 2) := (Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1])
        (by linarith [Real.pi_gt_three, ht.2])).le
      dsimp only
      rw [← h t ht.1 ht.2, chord_circlePair ht.1 ht.2, Real.sq_sqrt (by positivity)]
  have hsin : HasDerivAt (fun t : ℝ => 2 * Real.sin (t / 2)) 1 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).div_const 2).sin).const_mul 2
  have hg0 : g 0 ^ 2 = 2 * Real.sin (0 / 2) := tendsto_nhds_unique
    ((((hg.continuous.pow 2).tendsto 0).mono_left nhdsWithin_le_nhds).congr' hs)
    ((hsin.continuousAt.tendsto).mono_left nhdsWithin_le_nhds)
  have hd : HasDerivAt (fun t => g t ^ 2) 0 0 := by
    have hz : g 0 = 0 := by simpa using hg0
    simpa [hz] using ((hg.differentiable (by simp)) 0).hasDerivAt.fun_pow 2
  exact zero_ne_one ((uniqueDiffWithinAt_Ioi (0 : ℝ)).eq_deriv _ hd.hasDerivWithinAt
    (hsin.hasDerivWithinAt.congr_of_eventuallyEq hs hg0))

/-- **The logarithm of the distance is not smooth on the compactified configurations.** -/
theorem not_isSmoothOnCompactification_log_chord :
    ¬ IsSmoothOnCompactification (n := 1) (pairFunction fun y => Real.log (chord y)) := by
  intro H
  obtain ⟨g, hg, h⟩ := exists_contDiff_circlePair H
  have hs : Tendsto (fun t : ℝ => 2 * Real.sin (t / 2)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_small_angle.mono fun t ht => mul_pos two_pos
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [Real.pi_gt_three, ht.2]))⟩
    have : Continuous fun t : ℝ => 2 * Real.sin (t / 2) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine not_tendsto_nhds_of_tendsto_atBot ((Real.tendsto_log_nhdsGT_zero.comp hs).congr'
    (eventually_small_angle.mono fun t ht => ?_)) (g 0)
    ((hg.continuous.tendsto 0).mono_left nhdsWithin_le_nhds)
  rw [← h t ht.1 ht.2, chord_circlePair ht.1 ht.2]
  rfl

/-- The share of the first two of three points of the circle in the sum of the squares of their
distances. -/
def chordShare (y : Fin 3 → Circle) : ℝ :=
  ‖(y 0 : ℂ) - y 1‖ ^ 2 /
    (‖(y 0 : ℂ) - y 1‖ ^ 2 + ‖(y 1 : ℂ) - y 2‖ ^ 2 + ‖(y 0 : ℂ) - y 2‖ ^ 2)

/-- The square of the scale of three points is a third of the sum of the squares of their
distances. -/
theorem clusterScale_triple_sq {D : ℕ} (x : Fin 3 → EuclideanSpace ℝ (Fin D)) :
    clusterScale x Finset.univ ^ 2 =
      (‖x 0 - x 1‖ ^ 2 + ‖x 1 - x 2‖ ^ 2 + ‖x 0 - x 2‖ ^ 2) / 3 := by
  rw [clusterScale, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  have h0 : centredPositions x Finset.univ 0 =
      (3 : ℝ)⁻¹ • ((2 : ℝ) • (x 0 - x 1) + (x 1 - x 2)) := by
    simp [centredPositions, Fin.sum_univ_three]
    module
  have h1 : centredPositions x Finset.univ 1 = (3 : ℝ)⁻¹ • ((x 1 - x 2) - (x 0 - x 1)) := by
    simp [centredPositions, Fin.sum_univ_three]
    module
  have h2 : centredPositions x Finset.univ 2 =
      -(3 : ℝ)⁻¹ • ((x 0 - x 1) + (2 : ℝ) • (x 1 - x 2)) := by
    simp [centredPositions, Fin.sum_univ_three]
    module
  rw [Fin.sum_univ_three, h0, h1, h2, ← sub_add_sub_cancel (x 0) (x 1) (x 2)]
  simp only [norm_smul, mul_pow, norm_add_sq_real, norm_sub_sq_real, inner_smul_right,
    real_inner_comm (x 1 - x 2)]
  norm_num
  ring

/-- **The ratio of the distances of three points is smooth on their compactified configurations**,
also where all three meet. -/
theorem isSmoothOnCompactification_chordShare :
    IsSmoothOnCompactification (n := 1) fun y : Fin 3 → Circle =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (PowerVector 1 3) (Fin 0) (chordShare y) := by
  rw [isSmoothOnCompactification_iff contMDiff_circleInPlane
    (Complex.orthonormalBasisOneI.repr.injective.comp Subtype.val_injective)
    injective_mfderiv_circleInPlane]
  refine ⟨fun z => ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0)
    (‖z.2 Finset.univ 0 - z.2 Finset.univ 1‖ ^ 2 / 3),
    (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ (BlowupSpace 2 3) ℝ
      (Fin 0)).toContinuousLinearEquiv.contDiff.comp
        ((ContDiff.norm_sq ℝ (by fun_prop)).div_const 3), fun y _ w => ?_⟩
  have hn : ∀ i j, ‖circleInPlane (y i) - circleInPlane (y j)‖ = ‖(y i : ℂ) - y j‖ := fun i j => by
    rw [circleInPlane, circleInPlane, ← map_sub, LinearIsometryEquiv.norm_map]
  have hd : (blowupMap (circleInPlane ∘ y)).2 Finset.univ 0 -
      (blowupMap (circleInPlane ∘ y)).2 Finset.univ 1 =
        (clusterScale (circleInPlane ∘ y) Finset.univ)⁻¹ •
          (circleInPlane (y 0) - circleInPlane (y 1)) := by
    simp [blowupMap, centredPositions, ← smul_sub]
  show chordShare y = ‖(blowupMap (circleInPlane ∘ y)).2 Finset.univ 0 -
      (blowupMap (circleInPlane ∘ y)).2 Finset.univ 1‖ ^ 2 / 3
  rw [hd, norm_smul, mul_pow, norm_inv, inv_pow, Real.norm_eq_abs, sq_abs, clusterScale_triple_sq]
  simp only [Function.comp_apply, hn, chordShare]
  field_simp

end Compactification

/-! ### Forms that vary -/

section Forms

open Manifold QuantisationTheory.BVBFV

/-- **The integrals of every term converge**, whatever the fields are. -/
theorem isConfigurationIntegrable_integrand (oN : Manifold.Orientation (𝓡 n) N) {k : ℕ}
    (t : ConfigurationTerm n N k) (c : Fin k → FieldKind ι)
    (β : ∀ a, KindForms n N aPart (c a)) :
    IsConfigurationIntegrable (emptyOrientation n) oN (t.integrand c β) :=
  isConfigurationIntegrable_placed t.place (isLogForm_of_isSmoothOnCompactification t.isSmooth) c β

/-- The term of `k` fields at one point with the form `γ` of the manifold, times `z`. -/
def onePointTerm (z : ℂ) (k : ℕ) {p : ℕ} {γ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ}
    (hγ : IsSmoothForm (𝓡 n) γ) : ConfigurationTerm n N k :=
  ⟨z, 1, fun _ => 0, p, fun y =>
    (show EuclideanSpace ℝ (Fin n) [⋀^Fin p]→L[ℝ] ℝ from γ (y 0)).compContinuousLinearMap
      (ContinuousLinearMap.proj 0), isSmoothOnCompactification_pointForm 0 hγ⟩

/-- **A point without a field is integrated out**: a term of no fields may have a point, and its
value is the integral of its form over the manifold. -/
theorem exists_term_no_fields (oN : Manifold.Orientation (𝓡 n) N)
    {γ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin n]→L[ℝ] ℝ} (hγ : IsSmoothForm (𝓡 n) γ) :
    ∃ t : ConfigurationTerm n N 0, t.points = 1 ∧ ∀ (c : Fin 0 → WordKind ι) (q : Fin 0 → ℕ)
      (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))),
      t.value oN c q β = (integral (𝓡 n) oN γ : ℝ) := by
  refine ⟨onePointTerm 1 0 hγ, rfl, fun c q β => ?_⟩
  have key : ∀ {M : ℕ} (f : PowerVector n 1 [⋀^Fin n]→L[ℝ] ℝ) (h : n = M)
      (w : Fin M → PowerVector n 1), wedgeValue [(⟨n, f⟩ : HomForm (PowerVector n 1))] w =
        f (w ∘ Fin.cast h) := by
    rintro M f rfl w
    exact wedgeValue_singleton_apply f w
  rw [ConfigurationTerm.value, ← configurationIntegral_onlyPoint (emptyOrientation n) oN (0 : Fin 1)
    rfl rfl (hγ.continuousInCharts _)]
  refine (congrArg₂ (· * ·) (by simp [ConfigurationTerm.parameterExponent, onePointTerm])
    (congrArg _ (funext fun x => funext fun y => funext fun w => congrArg Complex.ofReal ?_))).trans
      (one_mul _)
  exact key _ (by simp [onePointTerm]) _

/-- **One field against any smooth form of the manifold**: the value is the integral of the form
wedged with the field, with the sign of moving the parameter of the field past both. -/
theorem onePointTerm_value (oN : Manifold.Orientation (𝓡 n) N) (z : ℂ) {p : ℕ}
    {γ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ} (hγ : IsSmoothForm (𝓡 n) γ)
    (c : Fin 1 → WordKind ι) (q : Fin 1 → ℕ)
    (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))) :
    (onePointTerm z 1 hγ).value oN c q β =
      z * (((compositeDegree n (c 0).1 (c 0).2.1.length - q 0) * (n + p : ℕ)).negOnePow : ℤˣ) *
        (integral (𝓡 n) oN (wedgeForms γ (β 0).1) : ℝ) := by
  rw [ConfigurationTerm.value]
  refine congrArg₂ (· * ·) ?_ ?_
  · simp [ConfigurationTerm.parameterExponent, onePointTerm]
  · refine Eq.trans (congrArg _ (funext fun x => funext fun y => funext fun w => ?_))
      (configurationIntegral_onePointTerm (oN := oN) hγ ((c 0).inDegree (q 0)) (β 0))
    rfl

/-- **The form of a term is seen by its values**: smooth forms of complementary degree with the
same values on all fields agree. -/
theorem onePointTerm_unique (oN : Manifold.Orientation (𝓡 n) N) {p q : ℕ} (h : p + q = n)
    {γ γ' : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ} (hγ : IsSmoothForm (𝓡 n) γ)
    (hγ' : IsSmoothForm (𝓡 n) γ')
    (hv : ∀ α : KindForms n N (∅ : Set N) (bLetter.inDegree q),
      (onePointTerm 1 1 hγ).value oN (fun _ => bLetter) (fun _ => q) (fun _ => α) =
        (onePointTerm 1 1 hγ').value oN (fun _ => bLetter) (fun _ => q) fun _ => α) : γ = γ' := by
  refine sub_eq_zero.1 (eq_zero_of_forall_formPairing_eq_zero oN (by omega : q + p = n)
    (hγ.sub hγ') fun α hα => ?_)
  have h₁ := hv ⟨α, hα, fun y hy => absurd (Set.notMem_empty y) hy⟩
  rw [onePointTerm_value oN 1 hγ (fun _ => bLetter) (fun _ => q) _,
    onePointTerm_value oN 1 hγ' (fun _ => bLetter) (fun _ => q) _] at h₁
  have h₂ : formPairing oN γ α = formPairing oN γ' α :=
    Complex.ofReal_injective (mul_left_cancel₀ (by simp) h₁)
  rw [RegularPrimitive.formPairing_sub oN hα hγ hγ',
    RegularPrimitive.formPairing_comm oN (β := α) (α := γ),
    RegularPrimitive.formPairing_comm oN (β := α) (α := γ'), h₂, sub_self]

/-- The term of two fields at two points with the form `K` on pairs of points. -/
def twoPointTerm {k : ℕ} {K : (z : N × N) → TangentSpace ((𝓡 n).prod (𝓡 n)) z [⋀^Fin k]→L[ℝ] ℝ}
    (hK : IsSmoothForm ((𝓡 n).prod (𝓡 n)) K) : ConfigurationTerm n N 2 :=
  ⟨1, 2, id, k, fun y =>
    (show (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) [⋀^Fin k]→L[ℝ] ℝ from
      K (y 0, y 1)).compContinuousLinearMap
        ((ContinuousLinearMap.proj 0).prod (ContinuousLinearMap.proj 1)),
    RegularPrimitive.isSmoothOnCompactification_pairReading hK⟩

/-- The integral over pairs of points of `K` wedged with `α` at the first and `β` at the second. -/
def pairIntegral (oN : Manifold.Orientation (𝓡 n) N) {k p q : ℕ}
    (K : (z : N × N) → TangentSpace ((𝓡 n).prod (𝓡 n)) z [⋀^Fin k]→L[ℝ] ℝ)
    (α : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ)
    (β : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ) : ℝ :=
  integral ((𝓡 n).prod (𝓡 n)) (oN.prod oN)
    (wedgeForms K (wedgeForms (pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.fst α)
      (pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.snd β)))

/-- **Two fields at two points of a boundary against any smooth form on pairs of points**: the value
is the integral over pairs of the form wedged with the two fields, up to the sign of the
parameters. -/
theorem twoPointTerm_value (hn : n ≠ 0) {P : PolarisedManifold n} {k : ℕ}
    {K : (z : P.N × P.N) → TangentSpace ((𝓡 n).prod (𝓡 n)) z [⋀^Fin k]→L[ℝ] ℝ}
    (hK : IsSmoothForm ((𝓡 n).prod (𝓡 n)) K) (c : Fin 2 → WordKind ι) (q : Fin 2 → ℕ)
    (β : ∀ a, KindForms n P.N P.aPart ((c a).inDegree (q a))) :
    (twoPointTerm hK).value P.boundaryOrientation c q β =
      (((twoPointTerm hK).parameterExponent c q).negOnePow : ℤˣ) *
        (pairIntegral P.boundaryOrientation K (β 0).1 (β 1).1 : ℝ) := by
  rw [ConfigurationTerm.value, pairIntegral, ← configurationIntegral_pairTerm hn hK]
  exact congrArg (· * _) (one_mul _)

open scoped Classical in
/-- The residual coordinate `j`, as a functional. -/
def residualCoordinate (j : Bool × ι × ρ) :
    List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ
  | [⟨Sum.inl i, x⟩] => if i = j then HahnSeries.C ((show ℝ from x : ℝ) : ℂ) else 0
  | _ => 0

omit [T2Space N] [CompactSpace N] in
theorem residualCoordinate_of_length (j : Bool × ι × ρ)
    (l : List (compositeSpace n N ι ρ aPart deg).Point) (h : l.length ≠ 1) :
    residualCoordinate j l = 0 := by
  rcases l with _ | ⟨⟨_ | _, _⟩, _ | ⟨y, l⟩⟩
  exacts [rfl, absurd rfl h, rfl, rfl, rfl]

omit [T2Space N] [CompactSpace N] in
/-- It is a formal functional. -/
theorem residualCoordinate_mem (j : Bool × ι × ρ) :
    residualCoordinate j ∈
      formalFunctions (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ) := by
  classical
  refine mem_formalFunctionals_of_length (residualCoordinate_of_length j) (fun i v v' => ?_)
    fun i r v => ?_
  · rcases i with i | i
    · by_cases h : i = j
      · simp only [residualCoordinate, if_pos h, ← map_add]
        exact congrArg _ (Complex.ofReal_add _ _)
      · simp [residualCoordinate, h]
    · exact (add_zero _).symm
  · rw [Algebra.smul_def, PointFunctional.algebraMap_eq_single, ← HahnSeries.C_apply]
    rcases i with i | i
    · by_cases h : i = j
      · simp only [residualCoordinate, if_pos h, ← map_mul]
        exact congrArg _ (Complex.ofReal_mul _ _)
      · simp [residualCoordinate, h]
    · exact (mul_zero _).symm

omit [T2Space N] [CompactSpace N] in
theorem residualCoordinate_eq_zero (j : Bool × ι × ρ)
    (l : List (compositeSpace n N ι ρ aPart deg).Point)
    (h : ∃ x ∈ l, CompositeIndex.block? x.1 ≠ none) : residualCoordinate j l = 0 := by
  obtain ⟨x, hx, h⟩ := h
  rcases l with _ | ⟨⟨i | i, v⟩, _ | ⟨y, l⟩⟩
  · rfl
  · exact absurd (by rw [List.mem_singleton.1 hx]; rfl) h
  · rfl
  · rfl
  · rfl

open scoped Classical in
/-- The integral of `b` wedged with an `𝔸`-field of one letter, where `b` is the sum of the
forms `χ t` times the residual coordinates `z⁺`. -/
def residualPairing [Fintype ρ] (oN : Manifold.Orientation (𝓡 n) N) {p : ℕ}
    (χ : ρ → (y : N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ) :
    List (compositeSpace n N Unit ρ aPart deg).Point → LaurentSeries ℂ :=
  ∑ t, withResidual (residualCoordinate (false, (), t))
    (singleFunctional oN (fun c => if c = aLetter then 1 else 0) (χ t))

/-- On the residual coordinate `x` of index `t` its form is `x • χ t`. -/
theorem residualPairing_apply [Fintype ρ] (oN : Manifold.Orientation (𝓡 n) N) {p q : ℕ}
    (χ : ρ → (y : N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ) (t : ρ) (x : ℝ)
    (α : KindForms n N aPart (aLetter.inDegree q)) :
    residualPairing (deg := deg) oN χ
        (variableList [((false, (), t), x)] (fun _ : Fin 1 => aLetter.inDegree q) fun _ => α) =
      HahnSeries.C ((integral (𝓡 n) oN (wedgeForms (x • χ t) α.1) : ℝ) : ℂ) := by
  classical
  have hx : integral (𝓡 n) oN (wedgeForms (x • χ t) α.1) = x * formPairing oN (χ t) α.1 := by
    rw [LocalCohomology.wedgeForms_smul_left]
    by_cases h : p + q = n
    · exact LocalCohomology.integral_smul_form oN _ _ (h.trans finrank_euclideanSpace_fin.symm)
    · rw [formPairing_of_degree_ne oN h, mul_zero, Manifold.integral, dif_neg (by simpa using h)]
  rw [residualPairing, Finset.sum_apply, Finset.sum_eq_single t (fun s _ hs => ?_) (by simp),
    variableList_eq_append, withResidual_append (residualCoordinate_eq_zero _), hx]
  · rw [Complex.ofReal_mul, map_mul]
    refine congrArg₂ (· * ·) (if_pos rfl) ?_
    simp only [variableList, List.map_nil, List.nil_append, List.ofFn_succ, List.ofFn_zero]
    simp only [singleFunctional, if_true, one_mul]
  · rw [variableList_eq_append, withResidual_append (residualCoordinate_eq_zero _)]
    exact mul_eq_zero_of_left (if_neg fun h => hs (congrArg (fun z => z.2.2) h).symm) _

/-- **The form may depend on the residual fields**: the integral of `b ∧ 𝔸` with `b` linear in the
residual coordinates is a state, whose form on the residual coordinate `x` of index `t` is
`x • χ t`. -/
theorem residualPairing_mem_stateSpace [Fintype ρ]
    (oN : Manifold.Orientation (𝓡 n) N) {p : ℕ}
    {χ : ρ → (y : N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ}
    (hχ : ∀ t, IsSmoothForm (𝓡 n) (χ t)) :
    residualPairing oN χ ∈ stateSpace Unit aPart ρ deg oN ∧
      ∀ (t : ρ) (x : ℝ) {q : ℕ} (α : KindForms n N aPart (aLetter.inDegree q)),
        residualPairing (deg := deg) oN χ (variableList [((false, (), t), x)]
            (fun _ : Fin 1 => aLetter.inDegree q) fun _ => α) =
          HahnSeries.C ((integral (𝓡 n) oN (wedgeForms (x • χ t) α.1) : ℝ) : ℂ) := by
  refine ⟨Submodule.sum_mem _ fun t _ => withResidual_mem_stateSpace (residualCoordinate_mem _)
    (residualCoordinate_eq_zero _)
    (singleFunctional_mem_stateSpace (fun inA u v a b => ?_) (hχ t)),
    fun t x q α => residualPairing_apply oN χ t x α⟩
  have hne : ∀ (x y : Unit) (h : u ++ x :: y :: v ≠ []),
      ((inA, ⟨u ++ x :: y :: v, h⟩) : WordKind Unit) ≠ aLetter := fun x y h e => by
    have := congrArg (fun z : WordKind Unit => z.2.1.length) e
    simp at this
    omega
  simp only [hne, if_false, mul_zero]

end Forms

/-! ### The differential of the fields -/

open QuantisationTheory.BVBFV in
/-- **The derivation by the de Rham differential of the fields**, the free part of `Ω`, maps regular
functionals to regular ones. -/
theorem isRegularState_fieldDerivation (hA : IsClopen aPart) {oN : Manifold.Orientation (𝓡 n) N}
    {F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ}
    (h : IsRegularState oN F) : IsRegularState oN (fieldDerivation F) := by
  intro r k c
  obtain ⟨⟨e₀, he⟩, hs⟩ := h r k c
  refine ⟨⟨e₀, fun e hlt q β => ?_⟩, fun e => ?_⟩
  · rw [orderCoefficient_fieldDerivation, show orderCoefficient F r c e = fun _ _ => 0 from
      funext₂ (he e hlt)]
    simp [functionDerivation, replaceField]
  · rw [orderCoefficient_fieldDerivation]
    exact (isConfigurationSum_functionDerivation hA (hs e)).const_mul _

/-! ### Finitely many points -/

/-- **On finitely many points the states are all formal functionals symmetric in the letters**:
regularity is no condition there. -/
theorem mem_stateSpace_finitePoints {N : Type} [TopologicalSpace N] [DiscreteTopology N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) N] [IsManifold (𝓡 0) ∞ N] [T2Space N]
    [CompactSpace N] [Finite N] {ι : Type} {aPart : Set N} (oN : Manifold.Orientation (𝓡 0) N)
    (F : List (boundarySpace 0 N ι aPart).Point → LaurentSeries ℂ) :
    F ∈ stateSpace ι aPart Empty Empty.elim oN ↔
      F ∈ formalFunctions (boundarySpace 0 N ι aPart) (LaurentSeries ℂ) ∧
        IsLetterSymmetric F :=
  mem_stateSpace_iff_of_dim_zero oN

/-- **On finitely many points** the value of a term on functions is its coefficient times the sum,
over the tuples of distinct points, of the signs of the points times the form times the values of
the functions where they sit. -/
theorem value_finitePoints {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) N] [IsManifold (𝓡 0) ∞ N] [T2Space N] [CompactSpace N]
    [Fintype N] [DecidableEq N] {aPart : Set N} (oN : Manifold.Orientation (𝓡 0) N) {k : ℕ}
    (t : ConfigurationTerm 0 N k) (c : Fin k → WordKind ι)
    (β : ∀ a, KindForms 0 N aPart ((c a).inDegree 0)) :
    t.value oN c (fun _ => 0) β =
      t.weight * ∑ y : Fin t.points → N, if Function.Injective y then
        (((∏ v, pointSign oN (y v)) * ((t.kernel y fun _ => 0) *
          ∏ a, (β a).1 (y (t.place a)) fun _ => 0) : ℝ) : ℂ) else 0 := by
  rw [ConfigurationTerm.value, configurationIntegral_eq_sum_injective, mul_assoc, Finset.mul_sum]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun y _ => ?_)
  have hw : t.integrand (fun a => (c a).inDegree 0) β Fin.elim0 y 0 =
      (((t.kernel y fun _ => 0) * ∏ a, (β a).1 (y (t.place a)) fun _ => 0 : ℝ) : ℂ) := by
    refine congrArg Complex.ofReal ((wedgeValue_cons_no_vectors _ _ _).trans (congrArg (_ * ·) ?_))
    exact wedgeValue_ofFn_no_vectors (V := PowerVector 0 t.points) (fun _ => 0) (fun a =>
      (show EuclideanSpace ℝ (Fin 0) [⋀^Fin 0]→L[ℝ] ℝ from
        (β a).1 (y (t.place a))).compContinuousLinearMap
          (ContinuousLinearMap.proj (t.place a))) _
  rw [hw]
  split_ifs
  · by_cases hd : t.degree = 0
    · simp [ConfigurationTerm.parameterExponent, hd]
    · rw [show (t.kernel y fun _ => 0) = 0 from
        (t.kernel y).map_coord_zero (⟨0, Nat.pos_of_ne_zero hd⟩ : Fin _) rfl]
      simp
  · rw [mul_zero]

/-- **The form may depend on the points**: the product of the values of the fields at given points
is regular. -/
theorem isConfigurationSum_valuesAt {ι N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) N] [IsManifold (𝓡 0) ∞ N] [T2Space N] [CompactSpace N]
    [Finite N] {aPart : Set N} (oN : Manifold.Orientation (𝓡 0) N) {k : ℕ} (c : Fin k → WordKind ι)
    (y : Fin k → N) :
    IsConfigurationSum (aPart := aPart) oN c fun _ β =>
      ((∏ a, (β a).1 (y a) fun _ => 0 : ℝ) : ℂ) := by
  have := Fintype.ofFinite N
  simpa using isConfigurationSum_tupleValue (aPart := aPart) oN c y 1

open QuantisationTheory.BVBFV in
/-- **Smoothness where points meet is needed:** two fields on the circle against the cosine of the
reciprocal distance give no regular functional, though this form is smooth at distinct points and
its integrals converge. -/
theorem not_isConfigurationSum_oscillating (oN : Manifold.Orientation (𝓡 1) Circle) :
    ¬ IsConfigurationSum (aPart := (∅ : Set Circle)) oN (fun _ : Fin 2 => bLetter) fun q β =>
      (⟨1, 2, id, Function.surjective_id, 0, pairFunction oscillatingKernel⟩ :
        CornerTerm 1 Circle 2).value oN (fun _ : Fin 2 => bLetter) q β :=
  fun h => not_isLogSum_oscillatingKernel oN (fun _ => bLetter.2) (isLogSum_of_isConfigurationSum h)

/-! ### The regular functionals of the source -/

section Source

open Function Manifold TopologicalSpace Published3 Published3.DeRhamForms
open QuantisationTheory.BVBFV

/-- **The regular functionals are those of the source**, in which every point carries a field: the
combinations of the integrals over products of the compactified configuration spaces of the two
parts `U` and `V` of the boundary of a form `L` times the fields, the fields `𝔸` pulled back from
points of `U`, the fields `𝔹` from points of `V`.  The form `L` is a smooth form on configurations
of more points, with these further points integrated out. -/
theorem isConfigurationSum_iff_field_at_every_point {U V : Opens N} [CompactSpace U]
    [CompactSpace V] (e : EuclideanEmbedding n N) (hUV : (V : Set N) = (U : Set N)ᶜ)
    {oN : Manifold.Orientation (𝓡 n) N} {k : ℕ} {c : Fin k → WordKind ι}
    {Φ : FieldFunction n N (U : Set N) c} :
    IsConfigurationSum oN c Φ ↔ Φ ∈ Submodule.span ℂ {Ψ : FieldFunction n N (U : Set N) c |
      ∃ (m₁ m₂ r : ℕ) (p : Fin k → Fin (m₁ + m₂)) (L : (z : JoinedConfigurations e U V m₁ m₂) →
          TangentSpace (joinedModel n m₁ m₂) z [⋀^Fin r]→L[ℝ] ℝ),
        Surjective p ∧ (∀ a, (p a : ℕ) < m₁ ↔ (c a).1 = true) ∧ IsPointIntegral oN L ∧ ∀ q β,
          Ψ q β = (((∑ a, (compositeDegree n (c a).1 (c a).2.1.length - q a) *
            ((m₁ + m₂) * n + r + ∑ b with b < a, q b : ℕ)).negOnePow : ℤ) *
              integral _ (joinedOrientation oN) (wedgeForms L ((List.ofFn fun a =>
                DeRhamForms.pullback (joinedPoint e U V (p a))
                  (of (𝓡 n) N (q a) (fieldForm (β a)))).prod (∑ a, q a)).1) : ℝ)} :=
  isConfigurationSum_iff_mem_span_surjective e hUV

/-- **The further points are needed**: with smooth forms alone and a field at every point there are
fewer functionals, on every closed manifold of positive dimension. -/
theorem exists_isConfigurationSum_without_surjective_terms
    (oN : Manifold.Orientation (𝓡 n) N) (hn : n ≠ 0) (hA : IsClopen aPart) {c : Fin 2 → WordKind ι}
    {x : N} (hx : ∀ a, x ∈ bif (c a).1 then aPart else aPartᶜ) :
    ∃ Φ : FieldFunction n N aPart c, IsConfigurationSum oN c Φ ∧
      ∀ ts : List (ConfigurationTerm n N 2), (∀ t ∈ ts, Surjective t.place) →
        Φ ≠ fun q β => (ts.map fun t => t.value oN c q β).sum :=
  exists_isConfigurationSum_ne_of_surjective_place oN hn hA hx

/-- **The regular functionals are the smallest class** that contains those with smooth forms and a
field at every point and admits the operators `∫ θ δ/δ[𝔸^I]`, which put a form in the place of a
field. -/
theorem isConfigurationSum_iff_forall_operator {oN : Manifold.Orientation (𝓡 n) N}
    (hA : IsClopen aPart) {k : ℕ} {c : Fin k → WordKind ι} {Φ : FieldFunction n N aPart c} :
    IsConfigurationSum oN c Φ ↔
      ∀ P : ∀ (k : ℕ) (c : Fin k → WordKind ι), Submodule ℂ (FieldFunction n N aPart c),
        (∀ (k : ℕ) (c : Fin k → WordKind ι), smoothSpan oN c ≤ P k c) →
        (∀ (k : ℕ) (c₀ : WordKind ι) (c : Fin k → WordKind ι) (r : ℕ)
          (θ : KindForms n N aPart (c₀.inDegree r)), ∀ Ψ ∈ P (k + 1) (Fin.cons c₀ c),
            fieldDerivative θ Ψ ∈ P k c) → Φ ∈ P k c :=
  isConfigurationSum_iff_forall_fieldDerivative hA

end Source

end FieldTheoryResults.BVBFV.StateSpaceSanity

end
