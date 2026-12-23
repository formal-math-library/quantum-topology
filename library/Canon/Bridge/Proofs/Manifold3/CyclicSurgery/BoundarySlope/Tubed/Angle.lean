/-
The angle that a map of the torus to the circle makes with the two coordinates.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Turning
import Canon.Lemmas.Topology.CircleDegree
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Maps of the torus to the circle

A map of the torus to the circle is, up to a real function on the torus, a monomial in the two
coordinates.  If it is null-homotopic on a monomial circle, the monomial vanishes there; if it has a
section, its two exponents are coprime.  So the core angle of a solid torus, read on the boundary
in coordinates along and across a slope, has the distance to the meridian as first exponent, up
to sign, and a coprime second one.

## Main results

* `CyclicSurgery.exists_angle_eq`: the exponents and the function.
* `CyclicSurgery.angle_exponents_eq_zero`, `CyclicSurgery.angle_exponents_coprime`.
-/

open Set Real Topology
open scoped unitInterval

noncomputable section

namespace CyclicSurgery

/-- A real function with values in the multiples of a period is constant on a connected space. -/
theorem eq_of_forall_exists_int {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {g : X → ℝ}
    (hg : Continuous g) {c : ℝ} (hc : 0 < c) (h : ∀ x, ∃ k : ℤ, g x = k * c) (x y : X) :
    g x = g y := by
  by_contra hne
  wlog hlt : g x < g y generalizing x y
  · exact this y x (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  obtain ⟨i, hi⟩ := h x
  obtain ⟨j, hj⟩ := h y
  have hij : i < j := by
    have : (i : ℝ) < j := lt_of_mul_lt_mul_right (by rw [← hi, ← hj]; exact hlt) hc.le
    exact_mod_cast this
  have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
  obtain ⟨z, hz⟩ := intermediate_value_univ x y hg
    (show (i + 1 / 2 : ℝ) * c ∈ Icc (g x) (g y) by
      rw [hi, hj]; constructor <;> nlinarith)
  obtain ⟨k, hk⟩ := h z
  have h2 : ((2 * k : ℤ) : ℝ) = ((2 * i + 1 : ℤ) : ℝ) := by
    push_cast
    exact mul_right_cancel₀ hc.ne' (by linear_combination (2 : ℝ) * hz - (2 : ℝ) * hk)
  have := Int.cast_injective h2
  omega

/-- Two real lifts of one map of a connected space to the circle differ by a constant. -/
theorem sub_eq_of_exp_eq {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {A B : X → ℝ}
    (hA : Continuous A) (hB : Continuous B) (h : ∀ x, Circle.exp (A x) = Circle.exp (B x))
    (x y : X) : A x - B x = A y - B y :=
  eq_of_forall_exists_int (g := fun x => A x - B x) (hA.sub hB) two_pi_pos (fun x => by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (h x)
    exact ⟨k, by linarith⟩) x y

/-- A map of the torus to the circle is a monomial times the exponential of a real function. -/
theorem exists_angle_eq (w : C(Circle × Circle, Circle)) :
    ∃ (α β : ℤ) (f : C(Circle × Circle, ℝ)), ∀ x b : ℝ, w (Circle.exp x, Circle.exp b) =
      Circle.exp (α * x + β * b + f (Circle.exp x, Circle.exp b)) := by
  let W : C(ℝ × ℝ, Circle) := ⟨fun p => w (Circle.exp p.1, Circle.exp p.2), by fun_prop⟩
  obtain ⟨e, he⟩ := Circle.exp_surjective (W 0)
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts W 0 e he
  have hexp : ∀ p, Circle.exp (L p) = W p := congrFun hL
  have hper : ∀ v : ℝ × ℝ, (∀ p, W (p + v) = W p) →
      ∃ k : ℤ, ∀ p, L (p + v) = L p + k * (2 * π) := by
    intro v hv
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1
      (show Circle.exp (L (0 + v)) = Circle.exp (L 0) by rw [hexp, hexp, hv])
    refine ⟨k, fun p => ?_⟩
    have := sub_eq_of_exp_eq (A := fun p => L (p + v)) (B := fun p => L p) (by fun_prop) (by fun_prop)
      (fun p => by rw [hexp, hexp, hv]) p 0
    linarith
  obtain ⟨α, hα⟩ := hper (2 * π, 0) fun p => by simp [W, Circle.exp_add]
  obtain ⟨β, hβ⟩ := hper (0, 2 * π) fun p => by simp [W, Circle.exp_add]
  let g : C(ℝ × ℝ, ℝ) := ⟨fun p => L p - α * p.1 - β * p.2, by fun_prop⟩
  have hg1 : ∀ p, g (p + (2 * π, 0)) = g p := fun p => by
    simp only [g, ContinuousMap.coe_mk, hα, Prod.fst_add, Prod.snd_add]; ring
  have hg2 : ∀ p, g (p + (0, 2 * π)) = g p := fun p => by
    simp only [g, ContinuousMap.coe_mk, hβ, Prod.fst_add, Prod.snd_add]; ring
  have hinv : ∀ x x' b b' : ℝ, Circle.exp x = Circle.exp x' → Circle.exp b = Circle.exp b' →
      g (x, b) = g (x', b') := by
    intro x x' b b' hx hb
    obtain ⟨n, rfl⟩ := Circle.exp_eq_exp.1 hx
    obtain ⟨k, rfl⟩ := Circle.exp_eq_exp.1 hb
    have p1 : Function.Periodic (fun t => g (t, b' + k * (2 * π))) (2 * π) := fun t => by
      simpa using hg1 (t, b' + k * (2 * π))
    have p2 : Function.Periodic (fun t => g (x', t)) (2 * π) := fun t => by
      simpa using hg2 (x', t)
    have e1 := p1.int_mul n x'
    have e2 := p2.int_mul k b'
    exact e1.trans e2
  let E : ℝ × ℝ → Circle × Circle := Prod.map Circle.exp Circle.exp
  have hE : IsQuotientMap E :=
    (Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.prodMap
      Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap).isQuotientMap
        (by fun_prop) (Circle.exp_surjective.prodMap Circle.exp_surjective)
  let f : Circle × Circle → ℝ := g ∘ Function.surjInv hE.surjective
  have hf : f ∘ E = g := funext fun p => by
    have h := Function.surjInv_eq hE.surjective (E p)
    exact hinv _ _ _ _ (congrArg Prod.fst h) (congrArg Prod.snd h)
  refine ⟨α, β, ⟨f, hE.continuous_iff.2 (hf ▸ g.continuous)⟩, fun x b => ?_⟩
  have e1 : f (Circle.exp x, Circle.exp b) = g (x, b) := congrFun hf (x, b)
  show W (x, b) = _
  rw [← hexp]
  exact congrArg Circle.exp (by
    show L (x, b) = α * x + β * b + f (Circle.exp x, Circle.exp b)
    rw [e1]; simp only [g, ContinuousMap.coe_mk]; ring)

variable {w : C(Circle × Circle, Circle)} {α β : ℤ} {f : C(Circle × Circle, ℝ)}
  (hw : ∀ x b : ℝ, w (Circle.exp x, Circle.exp b) =
    Circle.exp (α * x + β * b + f (Circle.exp x, Circle.exp b)))

include hw in
/-- Constant on a monomial circle, the map has exponents that vanish on it. -/
theorem angle_exponents_eq_zero {a b : ℤ}
    (h : (w.comp ⟨fun u : Circle => (u ^ a, u ^ b), by fun_prop⟩).Nullhomotopic) :
    α * a + β * b = 0 := by
  obtain ⟨φ, hφ⟩ :=
    Circle.exists_eq_exp_comp_of_degree_eq_zero (Circle.degree_eq_zero_iff_nullhomotopic.2 h)
  let A : ℝ → ℝ := fun t =>
    α * (a * t) + β * (b * t) + f (Circle.exp (a * t), Circle.exp (b * t))
  have := sub_eq_of_exp_eq (A := A) (B := fun t => φ (Circle.exp t)) (by fun_prop) (by fun_prop)
    (fun t => by
      rw [← hw, Circle.exp_intCast_mul, Circle.exp_intCast_mul]
      exact hφ (Circle.exp t)) (2 * π) 0
  simp only [A, Circle.exp_int_mul_two_pi, mul_zero, Circle.exp_zero, Circle.exp_two_pi] at this
  have h0 : ((α * a + β * b : ℤ) : ℝ) * (2 * π) = 0 := by push_cast; linarith
  exact_mod_cast (mul_eq_zero.1 h0).resolve_right two_pi_pos.ne'

include hw in
/-- With a section the exponents are coprime. -/
theorem angle_exponents_coprime (γ : C(Circle, Circle × Circle)) (hγ : ∀ u, w (γ u) = u) :
    IsCoprime α β := by
  have cov := Circle.isCoveringMap_exp
  have lift : ∀ c : C(ℝ, Circle), ∃ l : C(ℝ, ℝ), ∀ t, Circle.exp (l t) = c t := fun c => by
    obtain ⟨e, he⟩ := Circle.exp_surjective (c 0)
    obtain ⟨l, ⟨-, hl⟩, -⟩ := cov.existsUnique_continuousMap_lifts c 0 e he
    exact ⟨l, congrFun hl⟩
  obtain ⟨l₁, h₁⟩ := lift ⟨fun t => (γ (Circle.exp t)).1, by fun_prop⟩
  obtain ⟨l₂, h₂⟩ := lift ⟨fun t => (γ (Circle.exp t)).2, by fun_prop⟩
  have hq : ∀ t, (Circle.exp (l₁ t), Circle.exp (l₂ t)) = γ (Circle.exp t) := fun t =>
    Prod.ext (h₁ t) (h₂ t)
  have hp : γ (Circle.exp (2 * π)) = γ (Circle.exp 0) := by simp
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1
    (show Circle.exp (l₁ (2 * π)) = Circle.exp (l₁ 0) by rw [h₁, h₁]; simp)
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1
    (show Circle.exp (l₂ (2 * π)) = Circle.exp (l₂ 0) by rw [h₂, h₂]; simp)
  let A : ℝ → ℝ := fun t => α * l₁ t + β * l₂ t + f (γ (Circle.exp t))
  have := sub_eq_of_exp_eq (A := A) (B := fun t => t) (by fun_prop) (by fun_prop)
    (fun t => by simp only [A]; rw [← hq, ← hw, hq, hγ]) (2 * π) 0
  simp only [A, hn, hk, hp] at this
  have h1 : ((α * n + β * k : ℤ) : ℝ) * (2 * π) = 1 * (2 * π) := by push_cast; linarith
  have h2 : α * n + β * k = 1 := by exact_mod_cast mul_right_cancel₀ two_pi_pos.ne' h1
  exact ⟨n, k, by linarith⟩

end CyclicSurgery
