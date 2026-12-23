/-
A coordinate at a point of the surface of a complex curve field.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.Complex.Topology
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Coordinates on the surface

Let `π` be a uniformiser at `x` and `θ`, regular where `π` is finite, be one at `x` and vanish to
high order at the other zeros of `π`.  In a basis `v` of the elements regular where `π` is finite
the values of `(v, θ)` at a place over `c` are an eigenvector and eigenvalue of a matrix of
polynomials in `c`, and near `c = 0` the normalised solution is unique and analytic by the implicit
function theorem.  So `π` is a coordinate near `x` in which every element is analytic.

## Main results

* `CurveField.Complex.exists_chart`.
-/

open Filter Set Metric Polynomial AlgebraicSet
open scoped Topology ContDiff

noncomputable section

namespace CurveField.Complex

variable {K : Type*} [Field K] [Algebra ℂ K] [IsCurveField ℂ K]

/-- An element regular where `t` is finite, one at a given place over a value of `t`, and at the
other places over the value vanishing at least to the order of `t` less the value. -/
theorem exists_separator {t : K} (ht : Transcendental ℂ t) {y : Surface K}
    (hy : t ∈ y.place.ring) :
    ∃ η : K, (∀ x : Surface K, t ∈ x.place.ring → η ∈ x.place.ring) ∧
      (η - 1 = 0 ∨
        ord y.place (t - algebraMap ℂ K (value y t)) ≤ ord y.place (η - 1)) ∧
      ∀ x : Surface K, x ≠ y → t ∈ x.place.ring → value x t = value y t →
        η = 0 ∨ ord x.place (t - algebraMap ℂ K (value y t)) ≤ ord x.place η := by
  classical
  set c := value y t
  have htc : Transcendental ℂ (t - algebraMap ℂ K c) := fun h =>
    ht (by simpa using h.add (isAlgebraic_algebraMap c))
  have hne : t - algebraMap ℂ K c ≠ 0 := fun h => htc (h ▸ isAlgebraic_zero)
  obtain ⟨f, hf, hf'⟩ := exists_strong_approximation ht
    (((finite_setOf_ord_pos htc).inter_of_left {x : Place ℂ K | t ∈ x.ring}).toFinset ∪ {y.place})
    (fun x hx => by
      rcases Finset.mem_union.1 hx with h | h
      · exact ((Set.Finite.mem_toFinset _).1 h).2
      · exact (Finset.mem_singleton.1 h) ▸ hy)
    fun x => if x = y.place then (t - algebraMap ℂ K c)⁻¹ else 0
  refine ⟨(t - algebraMap ℂ K c) * f, fun x hx => ?_, ?_, fun x hxy hx hxc => ?_⟩
  · by_cases hs : x.place ∈
        ((finite_setOf_ord_pos htc).inter_of_left {x : Place ℂ K | t ∈ x.ring}).toFinset ∪ {y.place}
    · have := hf _ hs
      have h2 : (t - algebraMap ℂ K c) *
          (if x.place = y.place then (t - algebraMap ℂ K c)⁻¹ else 0) ∈ x.place.ring := by
        split_ifs
        · rw [mul_inv_cancel₀ hne]; exact one_mem _
        · rw [mul_zero]; exact zero_mem _
      have h3 := add_mem (mul_mem (sub_mem hx (x.place.algebraMap_mem c)) this) h2
      rwa [← mul_add, sub_add_cancel] at h3
    · exact mul_mem (sub_mem hx (x.place.algebraMap_mem c)) (hf' _ hx hs)
  · have := hf y.place (Finset.mem_union_right _ (Finset.mem_singleton_self _))
    rw [if_pos rfl] at this
    rw [show (t - algebraMap ℂ K c) * f - 1 =
      (t - algebraMap ℂ K c) * (f - (t - algebraMap ℂ K c)⁻¹) by
      rw [mul_sub, mul_inv_cancel₀ hne]]
    rcases eq_or_ne (f - (t - algebraMap ℂ K c)⁻¹) 0 with h | h
    · exact Or.inl (by rw [h, mul_zero])
    · refine Or.inr ?_
      rw [ord_mul _ hne h]
      have := (mem_ring_iff _ h).1 this
      omega
  · have hpos : 0 < ord x.place (t - algebraMap ℂ K c) := by
      have h0 : value x (t - algebraMap ℂ K c) = 0 := by
        rw [value_sub hx (x.place.algebraMap_mem c), value_algebraMap, hxc, sub_self]
      exact ((value_eq_zero_iff (sub_mem hx (x.place.algebraMap_mem c))).1 h0).resolve_left hne
    have := hf x.place (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 ⟨hpos, hx⟩))
    rw [if_neg (show ¬ x.place = y.place from hxy), sub_zero] at this
    rcases eq_or_ne f 0 with h | h
    · exact Or.inl (by rw [h, mul_zero])
    · refine Or.inr ?_
      rw [ord_mul _ hne h]
      have := (mem_ring_iff _ h).1 this
      omega

/-- The value of a separator. -/
theorem value_eq_one {y : Surface K} {η u : K} (hη : η ∈ y.place.ring) (hu : 0 < ord y.place u)
    (h : η - 1 = 0 ∨ ord y.place u ≤ ord y.place (η - 1)) : value y η = 1 := by
  have h0 : value y (η - 1) = 0 := (value_eq_zero_iff (sub_mem hη (one_mem _))).2
    (h.imp id fun h' => hu.trans_le h')
  rw [value_sub hη (one_mem _), ← map_one (algebraMap ℂ K), value_algebraMap] at h0
  exact sub_eq_zero.1 h0

/-- Where a function is finite its shift by the value vanishes. -/
theorem ord_sub_value_pos {t : K} (ht : Transcendental ℂ t) {y : Surface K}
    (hy : t ∈ y.place.ring) : 0 < ord y.place (t - algebraMap ℂ K (value y t)) := by
  refine ((value_eq_zero_iff (sub_mem hy (y.place.algebraMap_mem _))).1 ?_).resolve_left fun h => ?_
  · rw [value_sub hy (y.place.algebraMap_mem _), value_algebraMap, sub_self]
  · rw [sub_eq_zero.1 h] at ht
    exact ht (isAlgebraic_algebraMap _)

/-- The equations satisfied by the values: an eigenvector and its eigenvalue, normalised. -/
def chartEquation {n : ℕ} (A : Fin n → Fin n → ℂ[X]) (u : Fin n → ℂ[X])
    (p : ℂ × ((Fin n → ℂ) × ℂ)) : (Fin n → ℂ) × ℂ :=
  (fun i => ∑ j, (A i j).eval p.1 * p.2.1 j - p.2.2 * p.2.1 i,
    ∑ j, (u j).eval p.1 * p.2.1 j - 1)

omit [Field K] in
/-- Near a point the equations have one, analytic, solution. -/
theorem exists_solution {n : ℕ} (A : Fin n → Fin n → ℂ[X]) (u : Fin n → ℂ[X]) (V a : Fin n → ℂ)
    (hA : ∀ i j, (A i j).eval 0 = V i * a j) (ha : ∑ j, a j * V j = 1)
    (hu : ∑ j, (u j).eval 0 * V j = 1) :
    ∃ ψ : ℂ → (Fin n → ℂ) × ℂ, ψ 0 = (V, 1) ∧ (∀ᶠ c in 𝓝 0, AnalyticAt ℂ ψ c) ∧
      (∀ᶠ c in 𝓝 0, chartEquation A u (c, ψ c) = 0) ∧
      ∀ᶠ p in 𝓝 ((0 : ℂ), ((V, 1) : (Fin n → ℂ) × ℂ)),
        chartEquation A u p = 0 → ψ p.1 = p.2 := by
  set u₀ : ℂ × ((Fin n → ℂ) × ℂ) := (0, (V, 1)) with hu₀
  have hev : ∀ p : ℂ[X], ContDiff ℂ ω fun q : ℂ × ((Fin n → ℂ) × ℂ) => p.eval q.1 := fun p => by
    have := (Polynomial.contDiff_aeval (R := ℂ) (𝕜 := ℂ) p ω).comp
      (contDiff_fst (𝕜 := ℂ) (E := ℂ) (F := (Fin n → ℂ) × ℂ))
    simpa [Function.comp_def] using this
  have hV : ∀ j, ContDiff ℂ ω fun q : ℂ × ((Fin n → ℂ) × ℂ) => q.2.1 j := fun j =>
    (contDiff_apply ℂ ℂ j).comp (contDiff_fst.comp contDiff_snd)
  have hr : ContDiff ℂ ω fun q : ℂ × ((Fin n → ℂ) × ℂ) => q.2.2 := contDiff_snd.comp contDiff_snd
  have hΦ : ContDiff ℂ ω (chartEquation A u) :=
    (contDiff_pi.2 fun i => (ContDiff.sum fun j _ => (hev (A i j)).mul (hV j)).sub
      (hr.mul (hV i))).prodMk ((ContDiff.sum fun j _ => (hev (u j)).mul (hV j)).sub contDiff_const)
  have h0 : chartEquation A u u₀ = 0 := by
    refine Prod.ext (funext fun i => ?_) ?_
    · simp only [chartEquation, hA, hu₀, mul_assoc, ← Finset.mul_sum, ha, Prod.fst_zero,
        Pi.zero_apply]
      ring
    · simp [chartEquation, hu₀, hu]
  set L := fderiv ℂ (chartEquation A u) u₀ ∘L .inr ℂ ℂ ((Fin n → ℂ) × ℂ)
  have hL : ∀ W s, L (W, s) =
      (fun i => V i * ∑ j, a j * W j - W i - s * V i, ∑ j, (u j).eval 0 * W j) := fun W s => by
    set dir : (Fin n → ℂ) × ℂ := (W, s)
    have hline : HasDerivAt (fun τ : ℂ => u₀ + τ • (((0 : ℂ), dir) : ℂ × ((Fin n → ℂ) × ℂ)))
        ((0, dir)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const
        (((0 : ℂ), dir) : ℂ × ((Fin n → ℂ) × ℂ))).const_add u₀
    have h1 : HasDerivAt (fun τ : ℂ => chartEquation A u
        (u₀ + τ • (((0 : ℂ), dir) : ℂ × ((Fin n → ℂ) × ℂ)))) (L dir) 0 := by
      have hd : HasFDerivAt (chartEquation A u) (fderiv ℂ (chartEquation A u) u₀)
          (u₀ + (0 : ℂ) • (((0 : ℂ), dir) : ℂ × ((Fin n → ℂ) × ℂ))) := by
        rw [zero_smul, add_zero]
        exact ((hΦ.differentiable (by simp)) u₀).hasFDerivAt
      exact hd.comp_hasDerivAt (0 : ℂ) hline
    refine h1.unique ?_
    have h2 : HasDerivAt (fun τ : ℂ => ((fun i => ∑ j, (A i j).eval 0 * (V j + τ * W j) -
        (1 + τ * s) * (V i + τ * W i)), ∑ j, (u j).eval 0 * (V j + τ * W j) - 1))
        ((fun i => V i * ∑ j, a j * W j - W i - s * V i), ∑ j, (u j).eval 0 * W j) 0 := by
      refine HasDerivAt.prodMk (hasDerivAt_pi.2 fun i => ?_) ?_
      · have e1 : ∀ j, HasDerivAt (fun τ : ℂ => V j + τ * W j) (W j) 0 := fun j => by
          simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (W j)).const_add (V j)
        have e2 : HasDerivAt (fun τ : ℂ => 1 + τ * s) s 0 := by
          simpa using ((hasDerivAt_id (0 : ℂ)).mul_const s).const_add 1
        refine ((HasDerivAt.fun_sum fun j _ => (e1 j).const_mul ((A i j).eval 0)).sub
          (e2.mul (e1 i))).congr_deriv ?_
        simp only [hA, mul_assoc, ← Finset.mul_sum, zero_mul, add_zero]
        ring
      · refine ((HasDerivAt.fun_sum fun j _ => ?_).sub_const 1).congr_deriv rfl
        simpa using (((hasDerivAt_id (0 : ℂ)).mul_const (W j)).const_add (V j)).const_mul
          ((u j).eval 0)
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_)
    simp [chartEquation, hu₀, dir]
  have hinj : Function.Injective (L : (Fin n → ℂ) × ℂ →ₗ[ℂ] (Fin n → ℂ) × ℂ) := by
    refine (injective_iff_map_eq_zero _).2 fun ⟨W, s⟩ h => ?_
    rw [ContinuousLinearMap.coe_coe, hL, Prod.mk_eq_zero] at h
    obtain ⟨h1, h2⟩ := h
    have hW : ∀ i, W i = (∑ j, a j * W j - s) * V i := fun i => by
      have := congrFun h1 i
      simp only [Pi.zero_apply] at this
      linear_combination -this
    have hlam : ∑ j, a j * W j - s = 0 := by
      have : (∑ j, a j * W j - s) * ∑ j, (u j).eval 0 * V j = ∑ j, (u j).eval 0 * W j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [hW j]; ring
      rwa [hu, mul_one, h2] at this
    have hW0 : W = 0 := funext fun i => by rw [hW, hlam, zero_mul, Pi.zero_apply]
    refine Prod.ext hW0 ?_
    simpa [hW0] using hlam
  have hinv : L.IsInvertible :=
    ⟨(LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun _ => rfl⟩
  have hcd : ContDiffAt ℂ ω (chartEquation A u) u₀ := hΦ.contDiffAt
  refine ⟨hcd.implicitFunction (by simp) hinv, hcd.implicitFunction_apply_self (by simp) hinv,
    (hcd.contDiffAt_implicitFunction (by simp) hinv).analyticAt.eventually_analyticAt, ?_, ?_⟩
  · filter_upwards [hcd.eventually_apply_implicitFunction (by simp) hinv] with c hc
    rw [hc, h0]
  · filter_upwards [hcd.eventually_apply_eq_iff_implicitFunction (by simp) hinv] with p hp h
    exact hp.1 (h.trans h0.symm)

/-- The value of a combination with polynomial coefficients. -/
theorem value_combination {n : ℕ} {t : K} {v : Fin n → K} {y : Surface K}
    (hy : t ∈ y.place.ring) (hv : ∀ i, v i ∈ y.place.ring) (p : Fin n → ℂ[X]) :
    value y (∑ i, aeval t (p i) * v i) = ∑ i, (p i).eval (value y t) * value y (v i) := by
  rw [value_sum _ fun i _ => mul_mem (aeval_mem_ring y.place hy _) (hv i)]
  exact Finset.sum_congr rfl fun i _ => by
    rw [value_mul (aeval_mem_ring y.place hy _) (hv i), value_aeval hy]

/-- A positive order of the shift determines the value. -/
theorem value_eq_of_ord_pos {y : Surface K} {t : K} {c : ℂ}
    (h : 0 < ord y.place (t - algebraMap ℂ K c)) : value y t = c := by
  have hmem := mem_ring_of_ord_nonneg y.place h.le
  have ht : t ∈ y.place.ring := by simpa using add_mem hmem (y.place.algebraMap_mem c)
  have h0 : value y (t - algebraMap ℂ K c) = 0 := (value_eq_zero_iff hmem).2 (Or.inr h)
  rw [value_sub ht (y.place.algebraMap_mem c), value_algebraMap] at h0
  exact sub_eq_zero.1 h0

/-- An element regular at one place over a value, times a separator, times a polynomial not
vanishing there, is regular where `t` is finite. -/
theorem exists_polynomial_multiple {t : K} (ht : Transcendental ℂ t) {c : ℂ} {f : K}
    (hf : ∀ x : Surface K, t ∈ x.place.ring → value x t = c → f ∈ x.place.ring) :
    ∃ q : ℂ[X], q.eval c ≠ 0 ∧
      ∀ x : Surface K, t ∈ x.place.ring → aeval t q * f ∈ x.place.ring := by
  classical
  set s := ((finite_setOf_notMem (k := ℂ) f).inter_of_left {x | t ∈ x.ring}).toFinset
  obtain ⟨q, -, hroot, hq⟩ := exists_aeval_mul_mem ht s
    (fun x hx => ((Set.Finite.mem_toFinset _).1 hx).2) f 0
  refine ⟨q, fun h => ?_, fun x hx => ?_⟩
  · obtain ⟨x, hxs, hxc⟩ := hroot c h
    obtain ⟨hxf, hxt⟩ := (Set.Finite.mem_toFinset _).1 hxs
    exact hxf (hf x hxt (value_eq_of_ord_pos (y := (x : Surface K)) hxc))
  · by_cases h : f ∈ x.place.ring
    · exact mul_mem (aeval_mem_ring x.place hx q) h
    · exact (hq x.place ((Set.Finite.mem_toFinset _).2 ⟨h, hx⟩)).1

/-- The bound of a value cuts out a closed set. -/
theorem isClosed_setOf_value_mem (t : K) {B : Set ℂ} (hB : IsCompact B) :
    IsClosed {y : Surface K | t ∈ y.place.ring ∧ value y t ∈ B} := by
  have : {y : Surface K | t ∈ y.place.ring ∧ value y t ∈ B} =
      (fun y => sphereValue y t) ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' B) := by
    ext y
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨_, h2, (sphereValue_of_mem h1).symm⟩
    · rintro ⟨z, hz, hzy⟩
      obtain ⟨h1, rfl⟩ := sphereValue_eq_coe_iff.1 hzy.symm
      exact ⟨h1, hz⟩
  rw [this]
  exact (hB.image OnePoint.continuous_coe).isClosed.preimage (continuous_sphereValue t)

/-- **A coordinate.** A uniformiser is a coordinate near the point, in which every element is
analytic where it is regular. -/
theorem exists_chart (x : Surface K) {π : K} (hπ : ord x.place π = 1) :
    ∃ e : OpenPartialHomeomorph (Surface K) ℂ, x ∈ e.source ∧ e x = 0 ∧
      (∀ y ∈ e.source, π ∈ y.place.ring ∧ e y = value y π) ∧
      ∀ y ∈ e.source, ∀ g : K, g ∈ y.place.ring →
        AnalyticAt ℂ (fun c => value (e.symm c) g) (e y) := by
  classical
  have hπ0 : π ≠ 0 := fun h => by simp [h] at hπ
  have ht : Transcendental ℂ π := by
    intro halg
    have : Algebra.IsAlgebraic ℂ (IntermediateField.adjoin ℂ {π}) :=
      IntermediateField.isAlgebraic_adjoin_simple halg.isIntegral
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1
      ((IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (IntermediateField.adjoin ℂ {π})) ▸
        IntermediateField.mem_adjoin_simple_self ℂ π)
    rw [← hc, ord_algebraMap] at hπ
    omega
  have hπx : π ∈ x.place.ring := mem_ring_of_ord_nonneg x.place (by omega)
  have hvx : value x π = 0 := (value_eq_zero_iff hπx).2 (Or.inr (by omega))
  obtain ⟨n, v, hv, hindep, hspan⟩ := exists_polynomial_basis (k := ℂ) ht
  have hvmem : ∀ i (y : Surface K), π ∈ y.place.ring → v i ∈ y.place.ring := fun i y hy =>
    hv i y.place hy
  have hspan' : ∀ g : K, (∀ y : Surface K, π ∈ y.place.ring → g ∈ y.place.ring) →
      ∃ p : Fin n → ℂ[X], g = ∑ i, aeval π (p i) * v i := fun g hg => hspan g fun y hy => hg y hy
  obtain ⟨θ, hθ, hθx, hθz⟩ := exists_separator ht hπx
  rw [hvx, map_zero, sub_zero] at hθx hθz
  have hθ1 : value x θ = 1 := value_eq_one (hθ x hπx) (by omega) hθx
  choose A hA using fun i => hspan' (θ * v i) fun y hy => mul_mem (hθ y hy) (hvmem i y hy)
  obtain ⟨u, hu⟩ := hspan' 1 fun y _ => one_mem _
  obtain ⟨a, ha⟩ := hspan' θ hθ
  set V : Fin n → ℂ := fun i => value x (v i)
  -- near the point the matrix has rank one
  have hA0 : ∀ i j, (A i j).eval 0 = V i * (a j).eval 0 := fun i j => by
    obtain ⟨p, hp⟩ := hspan' ((θ * (v i - algebraMap ℂ K (V i))) * π⁻¹) fun y hy => by
      have hvi : v i - algebraMap ℂ K (V i) ∈ y.place.ring :=
        sub_mem (hvmem i y hy) (y.place.algebraMap_mem _)
      rcases eq_or_ne (θ * (v i - algebraMap ℂ K (V i))) 0 with h | h
      · rw [h, zero_mul]; exact zero_mem _
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
      refine mem_ring_of_ord_nonneg y.place ?_
      rw [ord_mul _ h (inv_ne_zero hπ0), ord_mul _ h1 h2, ord_inv]
      have e1 := (mem_ring_iff y.place h1).1 (hθ y hy)
      have e2 := (mem_ring_iff y.place h2).1 hvi
      rcases eq_or_ne (value y π) 0 with hz | hz
      · rcases eq_or_ne y x with hyx | hyx
        · rw [hyx] at e1 e2 hvi ⊢
          have : 0 < ord x.place (v i - algebraMap ℂ K (V i)) :=
            ((value_eq_zero_iff hvi).1 (by
              rw [value_sub (hvmem i x hπx) (x.place.algebraMap_mem _), value_algebraMap,
                sub_self])).resolve_left h2
          omega
        · have := (hθz y hyx hy hz).resolve_left h1
          omega
      · have : ord y.place π ≤ 0 := by
          by_contra hpos
          exact hz ((value_eq_zero_iff hy).2 (Or.inr (not_le.1 hpos)))
        omega
    have hkey := congrFun (hindep (fun j => A i j - C (V i) * a j - X * p j) ?_) j
    · have := congrArg (eval 0) hkey
      simp only [Pi.zero_apply, eval_sub, eval_mul, eval_C, eval_X, zero_mul, sub_zero,
        eval_zero] at this
      exact sub_eq_zero.1 this
    · simp only [map_sub, map_mul, aeval_C, aeval_X, sub_mul, Finset.sum_sub_distrib, mul_assoc,
        ← Finset.mul_sum, ← hA, ← ha, ← hp]
      field_simp
      ring
  have ha0 : ∑ j, (a j).eval 0 * V j = 1 := by
    rw [← hθ1, ha, value_combination hπx (fun i => hvmem i x hπx), hvx]
  have hu0 : ∑ j, (u j).eval 0 * V j = 1 := by
    have := congrArg (value x) hu
    rwa [← map_one (algebraMap ℂ K), value_algebraMap,
      value_combination hπx (fun i => hvmem i x hπx), hvx, eq_comm] at this
  obtain ⟨ψ, hψ0, hψa, hψe, hψu⟩ := exists_solution A u V (fun j => (a j).eval 0) hA0 ha0 hu0
  set vec : Surface K → (Fin n → ℂ) × ℂ := fun y => (fun i => value y (v i), value y θ)
  have hvec : ∀ y : Surface K, π ∈ y.place.ring →
      chartEquation A u (value y π, vec y) = 0 := fun y hy => by
    refine Prod.ext (funext fun i => ?_) ?_
    · have := congrArg (value y) (hA i)
      rw [value_mul (hθ y hy) (hvmem i y hy), value_combination hy (fun i => hvmem i y hy)] at this
      simp [chartEquation, vec, ← this]
    · have := congrArg (value y) hu
      rw [← map_one (algebraMap ℂ K), value_algebraMap,
        value_combination hy (fun i => hvmem i y hy)] at this
      simp [chartEquation, vec, ← this]
  obtain ⟨N, hNsub, hNo, hN0⟩ := _root_.eventually_nhds_iff.1 (hψu.and
    (((continuous_snd.comp continuous_snd).tendsto _).eventually (ball_mem_nhds (1 : ℂ) one_half_pos)))
  set D : Set (Surface K) := {y | π ∈ y.place.ring}
  have hD : IsOpen D := isOpen_setOf_mem π
  have hvalc : ∀ g : K, (∀ y : Surface K, π ∈ y.place.ring → g ∈ y.place.ring) →
      ContinuousOn (fun y => value y g) D := fun g hg => (continuousOn_value g).mono fun y hy => hg y hy
  have hvecc : ContinuousOn (fun y => (value y π, vec y)) D :=
    (hvalc π fun _ => id).prodMk ((continuousOn_pi.2 fun i => hvalc (v i) (hvmem i)).prodMk
      (hvalc θ hθ))
  set U : Set (Surface K) := D ∩ (fun y => (value y π, vec y)) ⁻¹' N
  have hU : IsOpen U := hvecc.isOpen_inter_preimage hD hNo
  have hxU : x ∈ U := ⟨hπx, by
    show (value x π, vec x) ∈ N
    rwa [hvx, show vec x = (V, 1) from Prod.ext rfl hθ1]⟩
  have hUvec : ∀ y ∈ U, ψ (value y π) = vec y ∧ value y θ ∈ ball (1 : ℂ) (1 / 2) := fun y hy =>
    ⟨(hNsub _ hy.2).1 (hvec y hy.1), (hNsub _ hy.2).2⟩
  -- away from `U` the uniformiser stays away from zero where `θ` is near one
  set Zc : Set (Surface K) := ({y | π ∈ y.place.ring ∧ value y π ∈ closedBall 0 1} ∩
    {y | θ ∈ y.place.ring ∧ value y θ ∈ closedBall 1 (1 / 2)}) \ U
  have hCc : IsCompact Zc := ((isClosed_setOf_value_mem π (isCompact_closedBall _ _)).inter
    (isClosed_setOf_value_mem θ (isCompact_closedBall _ _))).sdiff hU |>.isCompact
  have hCπ : (0 : ℂ) ∉ (fun y => value y π) '' Zc := by
    rintro ⟨y, ⟨⟨⟨hy, -⟩, -, hyθ⟩, hyU⟩, hy0⟩
    have hyx : y ≠ x := fun h => hyU (h ▸ hxU)
    have hθ0 : value y θ = 0 := (value_eq_zero_iff (hθ y hy)).2 <|
      (hθz y hyx hy hy0).imp id fun h => lt_of_lt_of_le
        (((value_eq_zero_iff hy).1 hy0).resolve_left hπ0) h
    rw [hθ0, mem_closedBall, dist_zero_left, norm_one] at hyθ
    norm_num at hyθ
  have hCim : IsClosed ((fun y => value y π) '' Zc) :=
    (hCc.image_of_continuousOn ((hvalc π fun _ => id).mono fun y hy => hy.1.1.1)).isClosed
  have hψc : ContinuousAt ψ 0 := hψa.self_of_nhds.continuousAt
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
    (inter_mem (ball_mem_nhds (0 : ℂ) one_pos) (inter_mem (hCim.isOpen_compl.mem_nhds hCπ)
      (inter_mem hψa (inter_mem hψe
        ((continuousAt_id.prodMk hψc).preimage_mem_nhds (hNo.mem_nhds
          (by rw [id_eq, hψ0]; exact hN0)))))))
  have hUC : ∀ y : Surface K, π ∈ y.place.ring → value y π ∈ ball 0 δ →
      value y θ ∈ closedBall (1 : ℂ) (1 / 2) → y ∈ U := fun y hy hyπ hyθ => by
    by_contra hyU
    exact (hball hyπ).2.1 ⟨y, ⟨⟨⟨hy, ball_subset_closedBall (hball hyπ).1⟩, hθ y hy, hyθ⟩, hyU⟩, rfl⟩
  -- existence over a small value
  have hexist : ∀ c ∈ ball (0 : ℂ) δ, ∃ y ∈ U, value y π = c := fun c hc => by
    obtain ⟨hc1, -, -, hce, hcN⟩ := hball hc
    set r := (ψ c).2
    have hr : r ∈ ball (1 : ℂ) (1 / 2) := (hNsub _ hcN).2
    suffices h : ∃ y : Surface K, π ∈ y.place.ring ∧ value y π = c ∧ value y θ = r by
      obtain ⟨y, hy, rfl, hyθ⟩ := h
      exact ⟨y, hUC y hy hc (hyθ ▸ ball_subset_closedBall hr), rfl⟩
    have hπc : π - algebraMap ℂ K c ≠ 0 := fun h => by
      rw [sub_eq_zero.1 h] at ht
      exact ht (isAlgebraic_algebraMap c)
    rcases eq_or_ne (θ - algebraMap ℂ K r) 0 with h0 | h0
    · obtain ⟨y, hy⟩ := exists_notMem_ring (k := ℂ) (t := (π - algebraMap ℂ K c)⁻¹) fun h =>
        ht (by simpa using h.inv.add (isAlgebraic_algebraMap c))
      have hord : 0 < ord y (π - algebraMap ℂ K c) := by
        have := ord_neg_of_notMem y hy
        rw [ord_inv] at this
        omega
      have hmem := mem_ring_of_ord_nonneg y hord.le
      have hy' : π ∈ y.ring := by simpa using add_mem hmem (y.algebraMap_mem c)
      refine ⟨y, hy', value_eq_of_ord_pos (y := (y : Surface K)) hord, ?_⟩
      rw [sub_eq_zero.1 h0]
      exact value_algebraMap (K := K) y r
    by_contra! hno
    obtain ⟨q, hq, hqg⟩ := exists_polynomial_multiple (f := (θ - algebraMap ℂ K r)⁻¹) ht (c := c)
      fun y hy hyc => mem_ring_of_ord_nonneg y.place (by
        rw [ord_inv, neg_nonneg]
        by_contra hpos
        have h1 : value y (θ - algebraMap ℂ K r) = 0 :=
          (value_eq_zero_iff (sub_mem (hθ y hy) (y.place.algebraMap_mem r))).2
            (Or.inr (not_le.1 hpos))
        rw [value_sub (hθ y hy) (y.place.algebraMap_mem r), value_algebraMap] at h1
        exact hno y hy hyc (sub_eq_zero.1 h1))
    obtain ⟨p, hp⟩ := hspan' _ hqg
    have key : ∀ j, q * u j = ∑ i, p i * A i j - C r * p j := fun j => by
      refine sub_eq_zero.1 (congrFun (hindep
        (fun j => q * u j - (∑ i, p i * A i j - C r * p j)) ?_) j)
      have hAθ : ∑ j, (∑ i, aeval π (p i) * aeval π (A i j)) * v j =
          θ * ∑ i, aeval π (p i) * v i := by
        simp only [Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum, ← hA i]
        ring
      simp only [map_sub, map_mul, map_sum, aeval_C, sub_mul, Finset.sum_sub_distrib, mul_assoc,
        ← Finset.mul_sum, ← hu, hAθ, ← hp]
      field_simp
      ring
    refine hq ?_
    have hV : ∀ i, ∑ j, (A i j).eval c * (ψ c).1 j = r * (ψ c).1 i := fun i =>
      sub_eq_zero.1 (congrFun (congrArg Prod.fst hce) i)
    have huV : ∑ j, (u j).eval c * (ψ c).1 j = 1 := sub_eq_zero.1 (congrArg Prod.snd hce)
    calc q.eval c = q.eval c * ∑ j, (u j).eval c * (ψ c).1 j := by rw [huV, mul_one]
      _ = ∑ j, (q * u j).eval c * (ψ c).1 j := by
          simp only [Finset.mul_sum, eval_mul, mul_assoc]
      _ = ∑ j, (∑ i, (p i).eval c * (A i j).eval c - r * (p j).eval c) * (ψ c).1 j :=
          Finset.sum_congr rfl fun j _ => by
            rw [key j, eval_sub, eval_finsetSum]
            simp only [eval_mul, eval_C]
      _ = ∑ i, (p i).eval c * (∑ j, (A i j).eval c * (ψ c).1 j - r * (ψ c).1 i) := by
          simp only [sub_mul, Finset.sum_mul, Finset.sum_sub_distrib, mul_sub, Finset.mul_sum]
          rw [Finset.sum_comm]
          congr 1
          · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          · exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by simp [hV]
  have huniq : ∀ y ∈ U, ∀ y' ∈ U, value y π = value y' π → y = y' := fun y hy y' hy' h => by
    by_contra hne
    obtain ⟨η, hη, hηy, hηy'⟩ := exists_separator ht hy.1
    obtain ⟨p, hp⟩ := hspan' η hη
    have hsame : vec y = vec y' := by rw [← (hUvec y hy).1, h, (hUvec y' hy').1]
    have h1 : value y η = 1 := value_eq_one (hη y hy.1) (ord_sub_value_pos ht hy.1) hηy
    have h2 : value y' η = 0 := (value_eq_zero_iff (hη y' hy'.1)).2 <|
      (hηy' y' (Ne.symm hne) hy'.1 h.symm).imp id fun h' => lt_of_lt_of_le
        (h ▸ ord_sub_value_pos ht hy'.1) h'
    rw [hp, value_combination hy.1 (fun i => hvmem i y hy.1)] at h1
    rw [hp, value_combination hy'.1 (fun i => hvmem i y' hy'.1), ← h] at h2
    simp only [funext_iff, Prod.mk.injEq, vec] at hsame
    simp only [hsame.1] at h1
    exact one_ne_zero (h1.symm.trans h2)
  choose inv hinvU hinvπ using hexist
  let F : ℂ → Surface K := fun c => if h : c ∈ ball (0 : ℂ) δ then inv c h else x
  have hF : ∀ c ∈ ball (0 : ℂ) δ, F c ∈ U ∧ value (F c) π = c := fun c hc => by
    simp only [F, dif_pos hc]
    exact ⟨hinvU c hc, hinvπ c hc⟩
  set S : Set (Surface K) := U ∩ (fun y => value y π) ⁻¹' ball 0 δ
  have hS : IsOpen S :=
    ((hvalc π fun _ => id).mono inter_subset_left).isOpen_inter_preimage hU isOpen_ball
  have hFcont : ContinuousOn F (ball 0 δ) := fun c₀ hc₀ => by
    refine ContinuousAt.continuousWithinAt ?_
    obtain ⟨δ', h1, h2⟩ := exists_between (mem_ball_zero_iff.1 hc₀)
    have hT : IsCompact ({y : Surface K | π ∈ y.place.ring ∧ value y π ∈ closedBall 0 δ'} ∩
        {y | θ ∈ y.place.ring ∧ value y θ ∈ closedBall 1 (1 / 2)}) :=
      ((isClosed_setOf_value_mem π (isCompact_closedBall _ _)).inter
        (isClosed_setOf_value_mem θ (isCompact_closedBall _ _))).isCompact
    refine hT.tendsto_nhds_of_unique_mapClusterPt ?_ fun y hy hcl => ?_
    · filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h1 : c₀ ∈ ball (0 : ℂ) δ')]
        with c hc
      obtain ⟨hcU, hcπ⟩ := hF c (ball_subset_ball h2.le hc)
      exact ⟨⟨hcU.1, by rw [hcπ]; exact ball_subset_closedBall hc⟩, hθ _ hcU.1,
        ball_subset_closedBall (hUvec _ hcU).2⟩
    · have hyπ : value y π ∈ ball (0 : ℂ) δ := closedBall_subset_ball h2 hy.1.2
      have hyU : y ∈ U := hUC y hy.1.1 hyπ hy.2.2
      obtain ⟨hU0, hπ0'⟩ := hF c₀ hc₀
      refine huniq _ hyU _ hU0 ?_
      rw [hπ0']
      have hcm := hcl.tendsto_comp ((hvalc π fun _ => id).continuousAt (hD.mem_nhds hy.1.1))
      have hl : Tendsto ((fun y => value y π) ∘ F) (𝓝 c₀) (𝓝 c₀) :=
        tendsto_id.congr' ((isOpen_ball.eventually_mem hc₀).mono fun c hc => ((hF c hc).2).symm)
      exact eq_of_nhds_neBot (ClusterPt.mono hcm hl)
  refine ⟨⟨⟨⟨fun y => value y π, F, S, ball 0 δ, fun y hy => hy.2,
      fun c hc => ⟨(hF c hc).1, by rw [mem_preimage, (hF c hc).2]; exact hc⟩,
      fun y hy => huniq _ (hF _ hy.2).1 _ hy.1 (hF _ hy.2).2, fun c hc => (hF c hc).2⟩,
      (hvalc π fun _ => id).mono fun y hy => hy.1.1, hFcont⟩, hS, isOpen_ball⟩,
    ⟨hxU, by simp [hvx, hδ]⟩, hvx, fun y hy => ⟨hy.1.1, rfl⟩, fun y hy g hg => ?_⟩
  show AnalyticAt ℂ (fun c => value (F c) g) (value y π)
  set c₀ := value y π with hc₀def
  have hc₀ : c₀ ∈ ball (0 : ℂ) δ := hy.2
  have hFy : F c₀ = y := huniq _ (hF _ hc₀).1 _ hy.1 (hF _ hc₀).2
  obtain ⟨η, hη, hηy, hηz⟩ := exists_separator ht hy.1.1
  have hη1 : value y η = 1 := value_eq_one (hη y hy.1.1) (ord_sub_value_pos ht hy.1.1) hηy
  -- a power of the separator kills the poles over the value
  obtain ⟨N', hN'⟩ : ∃ N' : ℕ, ∀ z : Surface K, z ≠ y → π ∈ z.place.ring → value z π = c₀ →
      -ord z.place g ≤ (N' : ℤ) := by
    refine ⟨∑ z ∈ (finite_setOf_notMem (k := ℂ) g).toFinset, (ord z g).natAbs, fun z _ _ _ => ?_⟩
    by_cases hgz : g ∈ z.place.ring
    · rcases eq_or_ne g 0 with rfl | hg0
      · simp
      · have := (mem_ring_iff z.place hg0).1 hgz
        omega
    · have := Finset.single_le_sum (f := fun z => (ord z g).natAbs) (fun _ _ => Nat.zero_le _)
        ((Set.Finite.mem_toFinset _).2 hgz : z.place ∈ (finite_setOf_notMem (k := ℂ) g).toFinset)
      omega
  have hG : ∀ z : Surface K, π ∈ z.place.ring → value z π = c₀ → g * η ^ N' ∈ z.place.ring :=
    fun z hz hzc => by
    rcases eq_or_ne z y with rfl | hzy
    · exact mul_mem hg (pow_mem (hη z hz) N')
    rcases eq_or_ne (g * η ^ N') 0 with h | h
    · rw [h]; exact zero_mem _
    obtain ⟨hg0, hη0⟩ := mul_ne_zero_iff.1 h
    refine mem_ring_of_ord_nonneg z.place ?_
    rw [ord_mul _ hg0 hη0, ord_pow]
    rcases Nat.eq_zero_or_pos N' with hN0' | hNpos
    · have := hN' z hzy hz hzc
      simp [hN0'] at this ⊢
      omega
    have hη0' : η ≠ 0 := fun h' => hη0 (by rw [h', zero_pow hNpos.ne'])
    have h1 := (hηz z hzy hz hzc).resolve_left hη0'
    have h2 : 0 < ord z.place (π - algebraMap ℂ K c₀) := hzc ▸ ord_sub_value_pos ht hz
    have h3 := hN' z hzy hz hzc
    rw [← hc₀def] at h1
    have : (N' : ℤ) ≤ N' * ord z.place η := le_mul_of_one_le_right (by positivity) (by omega)
    omega
  obtain ⟨q, hq, hqG⟩ := exists_polynomial_multiple ht hG
  obtain ⟨p, hp⟩ := hspan' _ hqG
  obtain ⟨b, hb⟩ := hspan' η hη
  have hψV : ∀ j, AnalyticAt ℂ (fun c => (ψ c).1 j) c₀ := fun j =>
    ((((ContinuousLinearMap.proj j : (Fin n → ℂ) →L[ℂ] ℂ).comp
      (ContinuousLinearMap.fst ℂ (Fin n → ℂ) ℂ)).analyticAt _).comp (hball hc₀).2.2.1)
  have hpoly : ∀ f : Fin n → ℂ[X], AnalyticAt ℂ (fun c => ∑ i, (f i).eval c * (ψ c).1 i) c₀ :=
    fun f => Finset.analyticAt_fun_sum _ fun i _ =>
      ((AnalyticOnNhd.eval_polynomial (f i) c₀ trivial).mul (hψV i))
  have hcomb : ∀ (f : Fin n → ℂ[X]) (c : ℂ), c ∈ ball (0 : ℂ) δ →
      value (F c) (∑ i, aeval π (f i) * v i) = ∑ i, (f i).eval c * (ψ c).1 i := fun f c hc => by
    obtain ⟨hcU, hcπ⟩ := hF c hc
    rw [value_combination hcU.1 (fun i => hvmem i _ hcU.1), hcπ]
    have := (hUvec _ hcU).1
    rw [hcπ] at this
    simp [this, vec]
  have hden : q.eval c₀ * (∑ i, (b i).eval c₀ * (ψ c₀).1 i) ^ N' ≠ 0 := by
    rw [← hcomb b c₀ hc₀, ← hb, hFy, hη1, one_pow, mul_one]
    exact hq
  refine (((hpoly p)).div ((AnalyticOnNhd.eval_polynomial q c₀ trivial).mul ((hpoly b).pow N')) hden).congr ?_
  have hnear : ∀ᶠ c in 𝓝 c₀, c ∈ ball (0 : ℂ) δ ∧ g ∈ (F c).place.ring ∧
      q.eval c * (∑ i, (b i).eval c * (ψ c).1 i) ^ N' ≠ 0 := by
    refine (isOpen_ball.eventually_mem hc₀).and (((hFcont.continuousAt
      (isOpen_ball.mem_nhds hc₀)).eventually_mem ((isOpen_setOf_mem g).mem_nhds (by
        rw [hFy]; exact hg))).and ?_)
    exact ((AnalyticOnNhd.eval_polynomial q c₀ trivial).mul ((hpoly b).pow N')).continuousAt.eventually_ne hden
  filter_upwards [hnear] with c ⟨hc, hgc, hdc⟩
  obtain ⟨hcU, hcπ⟩ := hF c hc
  have hval := congrArg (value (F c)) hp
  rw [hcomb p c hc, value_mul (aeval_mem_ring _ hcU.1 q) (mul_mem hgc (pow_mem (hη _ hcU.1) N')),
    value_aeval hcU.1, hcπ, value_mul hgc (pow_mem (hη _ hcU.1) N')] at hval
  have hpow : value (F c) (η ^ N') = (∑ i, (b i).eval c * (ψ c).1 i) ^ N' := by
    have hpow' : ∀ m : ℕ, value (F c) (η ^ m) = value (F c) η ^ m := fun m => by
      induction m with
      | zero => rw [pow_zero, pow_zero, ← map_one (algebraMap ℂ K), value_algebraMap]
      | succ m ih => rw [pow_succ, value_mul (pow_mem (hη _ hcU.1) m) (hη _ hcU.1), ih, pow_succ]
    rw [hpow', ← hcomb b c hc, ← hb]
  rw [hpow] at hval
  simp only [Pi.div_apply, Pi.mul_apply, Pi.pow_apply]
  rw [div_eq_iff hdc, ← hval]
  ring

end CurveField.Complex
