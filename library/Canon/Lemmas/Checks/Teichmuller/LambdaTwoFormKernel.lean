/-
The kernel of the exchange two-form of an ideal triangulation.
-/
import Canon.Lemmas.Surface.CentralLattice
import Canon.Lemmas.Surface.IdealTriangulationCount
import Canon.Lemmas.Teichmuller.LambdaTwoForm
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The kernel of the exchange two-form

Gekhtman, Shapiro and Vainshtein (p. 12) obtain the two-form of an ideal triangulation of a surface
with `s` punctures by pulling back the Weil–Petersson form along the map from Penner coordinates
to shear coordinates.  It is degenerate, of corank `s`: its kernel at a point consists of the
directions in which the horocycles at the punctures are rescaled.  `Teichmuller.lambdaTwoForm`
has these properties for every ideal triangulation, folded triangles included.

## Main results

* `Checks.LambdaTwoForm.lambdaTwoForm_single`: against one coordinate the form is the derivative
  of the shear coordinate.
* `Checks.LambdaTwoForm.forall_lambdaTwoForm_eq_zero_iff`: the kernel.
* `Checks.LambdaTwoForm.finrank_eq`: the corank is the number of punctures.
-/

open Surface Surface.IdealRealization Teichmuller

namespace Checks.LambdaTwoForm

variable {S : Type*} [TopologicalSpace S] {F E : Type*} [Fintype F] [Fintype E] [DecidableEq E]
  {T : IdealTriangulation S F E} {y : E → ℝ}

/-- The form as a sum over the sides: each side is paired with the difference of the sides before
and after it. -/
theorem lambdaTwoForm_eq_sum_sides (T : IdealTriangulation S F E) (y v w : E → ℝ) :
    lambdaTwoForm T y v w = ∑ p : F × Fin 3, w (T.side p.1 p.2) / y (T.side p.1 p.2) *
      (v (T.side p.1 (p.2 + 2)) / y (T.side p.1 (p.2 + 2)) -
        v (T.side p.1 (p.2 + 1)) / y (T.side p.1 (p.2 + 1))) := by
  rw [lambdaTwoForm_eq_sum_side_wedges, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [Fin.sum_univ_three, show (0 : Fin 3) + 1 = 1 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
    show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 2 = 1 from rfl]
  ring

/-- **The shear coordinate.**  Against the direction in which the logarithm of the coordinate of the
edge of a side grows with speed one, the form gives the speed of the shear coordinate
`log y₁ - log y₂ + log y₃ - log y₄` of that edge: `y₁` and `y₃` belong to the sides before the two
sides of the edge, `y₂` and `y₄` to the sides after them. -/
theorem lambdaTwoForm_single (hb : ∀ f k, ¬ IsBoundarySide T.side f k) (hy : ∀ e, y e ≠ 0)
    (v : E → ℝ) {p q : F × Fin 3} (hpq : p ≠ q) (h : T.side p.1 p.2 = T.side q.1 q.2) :
    lambdaTwoForm T y v (Pi.single (T.side p.1 p.2) (y (T.side p.1 p.2))) =
      v (T.side p.1 (p.2 + 2)) / y (T.side p.1 (p.2 + 2)) -
        v (T.side p.1 (p.2 + 1)) / y (T.side p.1 (p.2 + 1)) +
      v (T.side q.1 (q.2 + 2)) / y (T.side q.1 (q.2 + 2)) -
        v (T.side q.1 (q.2 + 1)) / y (T.side q.1 (q.2 + 1)) := by
  obtain rfl : q = partner T.side p.1 p.2 :=
    (eq_or_eq_partner_of_side_eq T.side_le_two h.symm).resolve_left hpq.symm
  rw [lambdaTwoForm_eq_sum_sides, add_sub_assoc, ← sum_ite_side_eq T.side_le_two hb p fun q =>
    v (T.side q.1 (q.2 + 2)) / y (T.side q.1 (q.2 + 2)) -
      v (T.side q.1 (q.2 + 1)) / y (T.side q.1 (q.2 + 1))]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Pi.single_apply]
  split_ifs with hr
  · rw [hr, div_self (hy _), one_mul]
  · rw [zero_div, zero_mul]

/-- **The kernel.**  A direction is in the kernel of the form at `y` exactly when it rescales the
horocycles: there are speeds `a` of the vertices such that the logarithm of the coordinate of each
edge grows with the sum of the speeds of its two ends. -/
theorem forall_lambdaTwoForm_eq_zero_iff (hb : ∀ f k, ¬ IsBoundarySide T.side f k)
    (hy : ∀ e, y e ≠ 0) (v : E → ℝ) :
    (∀ w, lambdaTwoForm T y v w = 0) ↔ ∃ a : T.Vertex → ℝ, ∀ f k,
      v (T.side f k) = (a (T.vertex f k) + a (T.vertex f (k + 1))) * y (T.side f k) := by
  constructor
  · intro h
    refine ⟨Quot.lift (fun p : F × Fin 3 => (v (T.side p.1 p.2) / y (T.side p.1 p.2) +
      v (T.side p.1 (p.2 + 2)) / y (T.side p.1 (p.2 + 2)) -
        v (T.side p.1 (p.2 + 1)) / y (T.side p.1 (p.2 + 1))) / 2) ?_, fun f k => ?_⟩
    · rintro ⟨f, k⟩ ⟨g, m⟩ ⟨hne, he⟩
      have h1 := lambdaTwoForm_single hb hy v (p := (f, k)) (q := (g, m + 2)) hne he
      rw [h, show m + 2 + 2 = m + 1 from by fin_cases m <;> rfl,
        show m + 2 + 1 = m from by fin_cases m <;> rfl] at h1
      simp only at he ⊢
      rw [he] at *
      linarith
    · change _ = ((v (T.side f k) / y (T.side f k) + v (T.side f (k + 2)) / y (T.side f (k + 2)) -
          v (T.side f (k + 1)) / y (T.side f (k + 1))) / 2 +
        (v (T.side f (k + 1)) / y (T.side f (k + 1)) +
          v (T.side f (k + 1 + 2)) / y (T.side f (k + 1 + 2)) -
          v (T.side f (k + 1 + 1)) / y (T.side f (k + 1 + 1))) / 2) * _
      rw [show k + 1 + 2 = k from by fin_cases k <;> rfl,
        show k + 1 + 1 = k + 2 from by fin_cases k <;> rfl]
      field_simp [hy (T.side f k)]
      ring
  · rintro ⟨a, ha⟩ w
    have h1 : ∀ f k, v (T.side f k) / y (T.side f k) = a (T.vertex f k) + a (T.vertex f (k + 1)) :=
      fun f k => by rw [ha, mul_div_cancel_right₀ _ (hy _)]
    have h2 : ∀ p : F × Fin 3, v (T.side p.1 (p.2 + 2)) / y (T.side p.1 (p.2 + 2)) -
        v (T.side p.1 (p.2 + 1)) / y (T.side p.1 (p.2 + 1)) =
          a (T.vertex p.1 p.2) - a (T.vertex p.1 (p.2 + 1)) := fun p => by
      rw [h1, h1, show p.2 + 2 + 1 = p.2 from by obtain ⟨f, k⟩ := p; fin_cases k <;> rfl,
        show p.2 + 1 + 1 = p.2 + 2 from by obtain ⟨f, k⟩ := p; fin_cases k <;> rfl]
      ring
    have h3 : ∀ p : F × Fin 3, w (T.side p.1 p.2) / y (T.side p.1 p.2) * a (T.vertex p.1 p.2) =
        w (T.side (partner T.side p.1 p.2).1 (partner T.side p.1 p.2).2) /
          y (T.side (partner T.side p.1 p.2).1 (partner T.side p.1 p.2).2) *
            a (T.vertex (partner T.side p.1 p.2).1 ((partner T.side p.1 p.2).2 + 1)) := fun p => by
      rw [side_partner hb]
      exact congrArg _ (congrArg a (mk_partner_add_one T.side_le_two hb p).symm)
    rw [lambdaTwoForm_eq_sum_sides]
    simp only [h2, mul_sub]
    rw [Finset.sum_sub_distrib, sub_eq_zero, Finset.sum_congr rfl fun p _ => h3 p]
    exact Equiv.sum_comp (partnerPerm T.side_le_two hb) fun p : F × Fin 3 =>
      w (T.side p.1 p.2) / y (T.side p.1 p.2) * a (T.vertex p.1 (p.2 + 1))

/-- **The corank.**  On a surface with `s` punctures the kernel of the form at a point has
dimension `s`. -/
theorem finrank_eq {g s : ℕ} (hS : IsOfType S g 0 s) (hy : ∀ e, y e ≠ 0)
    {K : Submodule ℝ (E → ℝ)} (hK : ∀ v, v ∈ K ↔ ∀ w, lambdaTwoForm T y v w = 0) :
    Module.finrank ℝ K = s := by
  have hb := T.not_isBoundarySide_of_isOfType hS
  have : Finite T.Vertex := inferInstanceAs (Finite (Quot (CornerGlued T.side)))
  have := Fintype.ofFinite T.Vertex
  choose f k hfk using T.side_surjective
  let c : T.Vertex → (T.Vertex → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj
  let L : (T.Vertex → ℝ) →ₗ[ℝ] E → ℝ := LinearMap.pi fun e =>
    y e • (c (T.vertex (f e) (k e)) + c (T.vertex (f e) (k e + 1)))
  have hL : ∀ a g m, L a (T.side g m) =
      (a (T.vertex g m) + a (T.vertex g (m + 1))) * y (T.side g m) := by
    intro a g m
    change y _ * (a (T.vertex (f (T.side g m)) (k (T.side g m))) +
      a (T.vertex (f (T.side g m)) (k (T.side g m) + 1))) = _
    rw [mul_comm]
    congr 1
    rcases eq_or_eq_partner_of_side_eq T.side_le_two (p := (g, m))
      (q := (f (T.side g m), k (T.side g m))) (hfk _) with h | h
    · rw [Prod.ext_iff] at h
      rw [show f (T.side g m) = g from h.1, show k (T.side g m) = m from h.2]
    · have h1 := mk_partner T.side_le_two hb (g, m)
      have h2 := mk_partner_add_one T.side_le_two hb (g, m)
      rw [← h] at h1 h2
      rw [add_comm]
      exact congrArg₂ (fun u v => a u + a v) h2 h1
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    have h1 : ∀ g m, a (T.vertex g m) + a (T.vertex g (m + 1)) = 0 := fun g m => by
      have := hL a g m
      rw [ha, Pi.zero_apply, eq_comm, mul_eq_zero] at this
      exact this.resolve_right (hy _)
    funext u
    obtain ⟨⟨g, m⟩, rfl⟩ := Quot.exists_rep u
    have h2 := h1 g m
    have h3 := h1 g (m + 1)
    have h4 := h1 g (m + 2)
    rw [show m + 1 + 1 = m + 2 from by fin_cases m <;> rfl] at h3
    rw [show m + 2 + 1 = m from by fin_cases m <;> rfl] at h4
    change a (T.vertex g m) = 0
    linarith
  have hrange : LinearMap.range L = K := by
    ext v
    rw [hK, forall_lambdaTwoForm_eq_zero_iff hb hy, LinearMap.mem_range]
    refine exists_congr fun a => ⟨?_, fun h => funext fun e => ?_⟩
    · rintro rfl g m
      exact hL a g m
    · obtain ⟨g, m, rfl⟩ := T.side_surjective e
      rw [hL, h]
  rw [← hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card,
    ← Nat.card_eq_fintype_card]
  exact T.card_vertices_of_isOfType hS

end Checks.LambdaTwoForm
