/-
Changes of complex frames with a square root of the determinant.
-/
import Canon.Lemmas.NegativeDefiniteFilling.ChernClass.TangentPlanes
import Canon.Lemmas.NegativeDefiniteFilling.PlaneFamily.DeterminantClass
import Canon.Lemmas.Topology.ContinuousLog
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Rooted changes of frames

A rooted change between two independent pairs of tangent vectors at one point of an almost complex
pair is a non-zero complex number whose square is the determinant of the one pair in the other.
Rooted changes compose, and from the identity a path of rooted changes leads to every other one.

## Main definitions

* `ComparisonTheorems.QuadraticLinking.IsRootedChange S s s' w`.

## Main results

* `ComparisonTheorems.QuadraticLinking.IsRootedChange.trans`: the composite.
* `ComparisonTheorems.QuadraticLinking.exists_path_sq_eq_coordDet`: invertible matrices with a root of the
  determinant are connected to the identity.
-/

open scoped Manifold ContDiff Bundle
open Set FloerAnalysis

noncomputable section

namespace ComparisonTheorems.QuadraticLinking

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X} (S : AlmostComplexPair oX)

/-- Combinations of combinations. -/
theorem complexComb_comb {x : X} (hx : x ∉ S.punctures) (v w : TangentSpace (𝓡∂ 4) x)
    (z : (ℂ × ℂ) × (ℂ × ℂ)) (y : ℂ × ℂ) :
    S.complexComb (S.complexComb v w z.1) (S.complexComb v w z.2) y =
      S.complexComb v w (y.1 • z.1 + y.2 • z.2) := by
  have h : ∀ (a : ℂ) (u : ℂ × ℂ), a.re • S.complexComb v w u + a.im • S.J x (S.complexComb v w u) =
      S.complexComb v w (a • u) := fun a u => by
    rw [S.J_complexComb hx, ← map_smul, ← map_smul, ← map_add]
    congr 1
    refine Prod.ext ?_ ?_ <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Complex.real_smul,
        smul_eq_mul]
    · linear_combination u.1 * Complex.re_add_im a
    · linear_combination u.2 * Complex.re_add_im a
  rw [map_add, ← h, ← h]
  simp only [combThrough, LinearMap.coe_mk, AddHom.coe_mk]
  abel

/-- A pair is independent when no combination of it with coefficients other than zero vanishes. -/
theorem mem_independentPairs_iff_injective (p : S.Pairs) :
    p ∈ S.independentPairs ↔ Function.Injective (S.complexComb p.1.2.1 p.1.2.2) := by
  refine ⟨fun h => (injective_iff_map_eq_zero _).2 fun z hz => ?_, fun h =>
    Fintype.linearIndependent_iff.2 fun g hg => ?_⟩
  · have h' := Fintype.linearIndependent_iff.1 h ![z.1.re, z.1.im, z.2.re, z.2.im]
      (by simpa [combThrough, Fin.sum_univ_four] using hz)
    exact Prod.ext (Complex.ext (h' 0) (h' 1)) (Complex.ext (h' 2) (h' 3))
  · have hz : ((⟨g 0, g 1⟩, ⟨g 2, g 3⟩) : ℂ × ℂ) = 0 := h <| by
      rw [map_zero]
      simpa [combThrough, Fin.sum_univ_four] using hg
    intro j
    fin_cases j
    exacts [congrArg (fun z : ℂ × ℂ => z.1.re) hz, congrArg (fun z : ℂ × ℂ => z.1.im) hz,
      congrArg (fun z : ℂ × ℂ => z.2.re) hz, congrArg (fun z : ℂ × ℂ => z.2.im) hz]

/-- The pair of combinations of a pair of tangent vectors by a matrix. -/
def changePair (s : S.Pairs) (z : (ℂ × ℂ) × (ℂ × ℂ)) : S.Pairs :=
  S.pairsAt s.1.proj s.2
    (S.complexComb s.1.2.1 s.1.2.2 z.1, S.complexComb s.1.2.1 s.1.2.2 z.2)

/-- The pair of combinations depends continuously on the matrix. -/
theorem continuous_changePair (s : S.Pairs) : Continuous (changePair S s) := by
  have : T2Space (TangentSpace (𝓡∂ 4) s.1.proj) :=
    inferInstanceAs (T2Space (EuclideanSpace ℝ (Fin 4)))
  have h : Continuous (S.complexComb s.1.2.1 s.1.2.2) := LinearMap.continuous_of_finiteDimensional _
  exact (S.pairsAt s.1.proj s.2).continuous.comp
    ((h.comp continuous_fst).prodMk (h.comp continuous_snd))

/-- The identity matrix changes nothing. -/
theorem changePair_one (s : S.Pairs) : changePair S s ((1, 0), (0, 1)) = s := by
  obtain ⟨⟨x, v, w⟩, hx⟩ := s
  refine congrArg (S.pairsAt x hx) (Prod.ext ?_ ?_) <;> simp [combThrough]

/-- An invertible matrix changes independent pairs to independent ones. -/
theorem changePair_mem {s : S.Pairs} (hs : s ∈ S.independentPairs) {z : (ℂ × ℂ) × (ℂ × ℂ)}
    (hz : coordDet z ≠ 0) : changePair S s z ∈ S.independentPairs := by
  rw [mem_independentPairs_iff_injective] at hs ⊢
  refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
  have h : S.complexComb s.1.2.1 s.1.2.2 (y.1 • z.1 + y.2 • z.2) = 0 := by
    rw [← complexComb_comb S s.2]
    exact hy
  have h0 := hs (h.trans (map_zero _).symm)
  have e1 : y.1 * z.1.1 + y.2 * z.2.1 = 0 := congrArg Prod.fst h0
  have e2 : y.1 * z.1.2 + y.2 * z.2.2 = 0 := congrArg Prod.snd h0
  have hz' : z.1.1 * z.2.2 - z.1.2 * z.2.1 ≠ 0 := hz
  refine Prod.ext ?_ ?_
  · exact (mul_eq_zero.1 (show y.1 * (z.1.1 * z.2.2 - z.1.2 * z.2.1) = 0 by
      linear_combination z.2.2 * e1 - z.2.1 * e2)).resolve_right hz'
  · exact (mul_eq_zero.1 (show y.2 * (z.1.1 * z.2.2 - z.1.2 * z.2.1) = 0 by
      linear_combination z.1.1 * e2 - z.1.2 * e1)).resolve_right hz'

/-- The number `w` is not zero and its square is the determinant of the pair `s'` in the
independent pair `s` at the same point. -/
def IsRootedChange (s s' : S.Pairs) (w : ℂ) : Prop :=
  s ∈ S.independentPairs ∧ w ≠ 0 ∧
    ∃ z : (ℂ × ℂ) × (ℂ × ℂ), coordDet z = w ^ 2 ∧ changePair S s z = s'

variable {S}

/-- The second pair of a rooted change is independent. -/
theorem IsRootedChange.mem {s s' : S.Pairs} {w : ℂ} (h : IsRootedChange S s s' w) :
    s' ∈ S.independentPairs := by
  obtain ⟨hs, hw, z, hz, rfl⟩ := h
  exact changePair_mem S hs (hz ▸ pow_ne_zero 2 hw)

/-- The two pairs of a rooted change are over one point. -/
theorem IsRootedChange.proj_eq {s s' : S.Pairs} {w : ℂ} (h : IsRootedChange S s s' w) :
    s'.1.proj = s.1.proj := by
  obtain ⟨-, -, z, -, rfl⟩ := h
  rfl

/-- The trivial rooted change. -/
theorem IsRootedChange.refl {s : S.Pairs} (hs : s ∈ S.independentPairs) :
    IsRootedChange S s s 1 :=
  ⟨hs, one_ne_zero, ((1, 0), (0, 1)), by simp [coordDet], changePair_one S s⟩

/-- The opposite root. -/
theorem IsRootedChange.neg {s s' : S.Pairs} {w : ℂ} (h : IsRootedChange S s s' w) :
    IsRootedChange S s s' (-w) := by
  obtain ⟨hs, hw, z, hz, hs'⟩ := h
  exact ⟨hs, neg_ne_zero.2 hw, z, by rw [hz, neg_sq], hs'⟩

/-- The change by a matrix after a change. -/
theorem IsRootedChange.changePair {s s' : S.Pairs} {w : ℂ} (h : IsRootedChange S s s' w)
    {y : (ℂ × ℂ) × (ℂ × ℂ)} {u : ℂ} (hu : u ≠ 0) (hy : coordDet y = u ^ 2) :
    IsRootedChange S s (changePair S s' y) (w * u) := by
  obtain ⟨hs, hw, z, hz, rfl⟩ := h
  refine ⟨hs, mul_ne_zero hw hu, (y.1.1 • z.1 + y.1.2 • z.2, y.2.1 • z.1 + y.2.2 • z.2), ?_, ?_⟩
  · rw [mul_pow, ← hz, ← hy]
    simp only [coordDet, ContinuousMap.coe_mk, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    ring
  · exact congrArg (S.pairsAt s.1.proj s.2)
      (Prod.ext (complexComb_comb S s.2 _ _ z y.1).symm (complexComb_comb S s.2 _ _ z y.2).symm)

/-- Rooted changes compose. -/
theorem IsRootedChange.trans {s s' s'' : S.Pairs} {w w' : ℂ} (h : IsRootedChange S s s' w)
    (h' : IsRootedChange S s' s'' w') : IsRootedChange S s s'' (w * w') := by
  obtain ⟨-, hw', y, hy, rfl⟩ := h'
  exact h.changePair hw' hy

/-- A matrix with a root of its determinant is joined to the identity. -/
theorem exists_path_sq_eq_coordDet {z : (ℂ × ℂ) × (ℂ × ℂ)} {w : ℂ} (hw : w ≠ 0)
    (hz : coordDet z = w ^ 2) :
    ∃ (y : unitInterval → (ℂ × ℂ) × (ℂ × ℂ)) (u : unitInterval → ℂ), Continuous y ∧ Continuous u ∧
      (∀ t, u t ≠ 0 ∧ coordDet (y t) = u t ^ 2) ∧ y 0 = ((1, 0), (0, 1)) ∧ u 0 = 1 ∧ y 1 = z ∧
        u 1 = w := by
  -- the determinant along the complex line through the identity and the matrix
  let m : ℂ → (ℂ × ℂ) × (ℂ × ℂ) := fun a => (1 - a) • ((1, 0), (0, 1)) + a • z
  have hm : Continuous m := by fun_prop
  let P : Polynomial ℂ := (1 + Polynomial.C (z.1.1 - 1) * Polynomial.X) *
      (1 + Polynomial.C (z.2.2 - 1) * Polynomial.X) -
    Polynomial.C (z.1.2 * z.2.1) * Polynomial.X ^ 2
  have hP : ∀ a, coordDet (m a) = P.eval a := fun a => by
    simp only [m, P, coordDet, ContinuousMap.coe_mk, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
    ring
  have hmz : m 0 = ((1, 0), (0, 1)) ∧ m 1 = z := by simp [m, Prod.ext_iff]
  have hP0 : P.eval 0 = 1 := by simp [P]
  have hP1 : P.eval 1 = w ^ 2 := by rw [← hP, ← hz, hmz.2]
  have hPne : P ≠ 0 := fun h => by simp [h] at hP0
  have hc : {a : ℂ | P.eval a = 0}.Countable := by
    refine (P.roots.toFinset.finite_toSet.subset fun a ha => ?_).countable
    simpa [hPne] using ha
  obtain ⟨γ, hγ⟩ := (hc.isPathConnected_compl_of_one_lt_rank (by
    rw [Complex.rank_real_complex]; norm_num)).joinedIn (0 : ℂ) (by simp [hP0]) 1
      (by simp [hP1, hw])
  have hγ0 : ∀ t, coordDet (m (γ t)) ≠ 0 := fun t => by rw [hP]; exact hγ t
  obtain ⟨L, hL, hLe, hL0⟩ := Complex.exists_continuous_log_path
    (g := fun t => coordDet (m (γ t))) (coordDet.continuous.comp (hm.comp γ.continuous)) hγ0
    (u := 0) (by rw [γ.source, hP, hP0, Complex.exp_zero])
  have hexp : ∀ t, Complex.exp (L t / 2) ^ 2 = coordDet (m (γ t)) := fun t => by
    rw [← hLe, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hm0 : m (γ 0) = ((1, 0), (0, 1)) := by rw [γ.source, hmz.1]
  have hm1 : m (γ 1) = z := by rw [γ.target, hmz.2]
  have hsq : Complex.exp (L 1 / 2) ^ 2 = w ^ 2 := by rw [hexp, hm1, hz]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
  · exact ⟨fun t => m (γ t), fun t => Complex.exp (L t / 2), hm.comp γ.continuous, by fun_prop,
      fun t => ⟨Complex.exp_ne_zero _, (hexp t).symm⟩, hm0, by simp [hL0], hm1, h⟩
  -- one more turn of the first vector changes the sign of the root
  · let r : unitInterval → ℂ := fun t => Complex.exp ((t : ℝ) * (Real.pi * Complex.I))
    have hr : Continuous r := by fun_prop
    have hr0 : r 0 = 1 := by simp [r]
    have hr1 : r 1 = -1 := by simp [r, Complex.exp_pi_mul_I]
    refine ⟨fun t => (r t ^ 2 • (m (γ t)).1, (m (γ t)).2), fun t => r t * Complex.exp (L t / 2),
      ((hr.pow 2).smul (hm.comp γ.continuous).fst).prodMk (hm.comp γ.continuous).snd, by fun_prop,
      fun t => ⟨mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _), ?_⟩, ?_, ?_, ?_, ?_⟩
    · rw [mul_pow, hexp]
      simp only [coordDet, ContinuousMap.coe_mk, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    · simp [hr0, hmz.1]
    · simp [hr0, hL0]
    · simp [hr1, hmz.2]
    · simp [hr1, h]

end ComparisonTheorems.QuadraticLinking

end
