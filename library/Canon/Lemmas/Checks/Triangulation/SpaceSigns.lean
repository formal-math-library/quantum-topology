/-
The signs of an ordered gluing and of the corners of its tetrahedra, seen in space.
-/
import Canon.Topology.Triangulation.NormalPath
import Mathlib.Analysis.Convex.Side
import Mathlib.Data.Sign.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Signs of tetrahedra and corners in space

Signs orient an ordered gluing exactly when they compare the orders of the vertices with one
orientation near every triangle: two tetrahedra glued along a triangle can be placed in space on
its two sides, and then one orientation of space gives both signs. The sign of a corner tells
whether the edge there is passed counterclockwise as viewed from the vertex.

## Main results

* `Checks.OrderedGluing.isOrientation_iff_orderSign`
* `Checks.OrderedGluing.cornerSign_orderSign`
-/

open Matrix

namespace Checks.OrderedGluing

/-- The determinant of three vectors in space. -/
noncomputable def frameDet (u v w : Fin 3 → ℝ) : ℝ :=
  det (of ![u, v, w])

/-- The determinant of three vectors, written out in their coordinates. -/
theorem frameDet_eq (u v w : Fin 3 → ℝ) : frameDet u v w =
    u 0 * v 1 * w 2 - u 0 * v 2 * w 1 - u 1 * v 0 * w 2 + u 1 * v 2 * w 0 + u 2 * v 0 * w 1 -
      u 2 * v 1 * w 0 := by
  simp [frameDet, det_fin_three]

/-- The sign with which the order of the four vertices of a tetrahedron in space gives the standard
orientation: that of the frame of the edge vectors from the first vertex to the others. -/
noncomputable def orderSign (p : Fin 4 → Fin 3 → ℝ) : ℤ :=
  SignType.sign (frameDet (p 1 - p 0) (p 2 - p 0) (p 3 - p 0))

/-- Six times the signed volume, computed from the vertex `i`. -/
theorem frameDet_eq_apex (p : Fin 4 → Fin 3 → ℝ) (i : Fin 4) :
    frameDet (p 1 - p 0) (p 2 - p 0) (p 3 - p 0) = -(-1) ^ (i : ℕ) *
      frameDet (p i - p (i.succAbove 0)) (p (i.succAbove 1) - p (i.succAbove 0))
        (p (i.succAbove 2) - p (i.succAbove 0)) := by
  rw [frameDet_eq, frameDet_eq]
  fin_cases i <;> simp [Fin.succAbove] <;> ring

/-- The determinant vanishes on the plane of a triangle. -/
theorem frameDet_eq_zero_of_mem (a : Fin 3 → Fin 3 → ℝ) {x : Fin 3 → ℝ}
    (hx : x ∈ affineSpan ℝ (Set.range a)) :
    frameDet (x - a 0) (a 1 - a 0) (a 2 - a 0) = 0 := by
  refine affineSpan_induction (p := fun x => frameDet (x - a 0) (a 1 - a 0) (a 2 - a 0) = 0) hx
    ?_ fun c u v w hu hv hw => ?_
  · rintro _ ⟨k, rfl⟩
    rw [frameDet_eq]
    fin_cases k <;> simp <;> ring
  · simp only [frameDet_eq, vsub_eq_sub, vadd_eq_add, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at *
    linear_combination c * hu - c * hv + hw

/-- On the two sides of the plane of a triangle the determinant has opposite signs. -/
theorem sign_frameDet_of_sOppSide (a : Fin 3 → Fin 3 → ℝ) {x y : Fin 3 → ℝ}
    (h : (affineSpan ℝ (Set.range a)).SOppSide x y) :
    SignType.sign (frameDet (y - a 0) (a 1 - a 0) (a 2 - a 0)) =
      -SignType.sign (frameDet (x - a 0) (a 1 - a 0) (a 2 - a 0)) := by
  obtain ⟨⟨u, hu, v, hv, hr⟩, hx, hy⟩ := h
  have hu' := frameDet_eq_zero_of_mem a hu
  have hv' := frameDet_eq_zero_of_mem a hv
  obtain ⟨r₁, r₂, h₁, h₂, e⟩ := hr.exists_pos (fun e => hx (by rwa [vsub_eq_zero_iff_eq.1 e]))
    (fun e => hy (by rwa [← vsub_eq_zero_iff_eq.1 e]))
  have key : r₁ * frameDet (x - a 0) (a 1 - a 0) (a 2 - a 0) =
      -(r₂ * frameDet (y - a 0) (a 1 - a 0) (a 2 - a 0)) := by
    have e' := fun k => congrFun e k
    simp only [frameDet_eq, vsub_eq_sub, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at *
    have e0 := e' 0
    have e1 := e' 1
    have e2 := e' 2
    linear_combination r₁ * hu' + r₂ * hv' +
      (((a 1 1 - a 0 1) * (a 2 2 - a 0 2) - (a 1 2 - a 0 2) * (a 2 1 - a 0 1))) * e0 -
      ((a 1 0 - a 0 0) * (a 2 2 - a 0 2) - (a 1 2 - a 0 2) * (a 2 0 - a 0 0)) * e1 +
      ((a 1 0 - a 0 0) * (a 2 1 - a 0 1) - (a 1 1 - a 0 1) * (a 2 0 - a 0 0)) * e2
  have := congrArg SignType.sign key
  rw [Left.sign_neg, sign_mul, sign_mul, sign_pos h₁, sign_pos h₂, one_mul, one_mul] at this
  rw [this, neg_neg]

/-- The sign of the order, computed from the vertex `i` and the triangle opposite to it. -/
theorem orderSign_eq_apex (p : Fin 4 → Fin 3 → ℝ) (i : Fin 4) :
    orderSign p = -(-1) ^ (i : ℕ) * SignType.sign
      (frameDet (p i - (p ∘ i.succAbove) 0) ((p ∘ i.succAbove) 1 - (p ∘ i.succAbove) 0)
        ((p ∘ i.succAbove) 2 - (p ∘ i.succAbove) 0)) := by
  have h : ∀ x : ℝ, ((SignType.sign (-(-1) ^ (i : ℕ) * x) : SignType) : ℤ) =
      -(-1) ^ (i : ℕ) * (SignType.sign x : SignType) := fun x => by
    fin_cases i <;> simp [Left.sign_neg, pow_succ]
  rw [orderSign, frameDet_eq_apex p i, h]
  rfl

/-- **Signs orient an ordered gluing exactly when they compare the orders of the vertices with one
orientation across every triangle.** Let the tetrahedra `p` and `q` in space be those on the two
sides of a triangle of the gluing, with this triangle in common and the fourth vertices on
different sides of it. Then the orders of their vertices give, with the signs of the tetrahedra,
one and the same orientation of space. -/
theorem isOrientation_iff_orderSign (K : OrderedGluing) (ε : Fin K.numTet → ℤ) :
    K.IsOrientation ε ↔ (∀ t, ε t = 1 ∨ ε t = -1) ∧
      ∀ (f : Fin K.numTet × Fin 4) (p q : Fin 4 → Fin 3 → ℝ),
        (∀ k, q ((K.partner f).2.succAbove k) = p (f.2.succAbove k)) →
        (affineSpan ℝ (Set.range (p ∘ f.2.succAbove))).SOppSide (p f.2) (q (K.partner f).2) →
          ε f.1 * orderSign p = ε (K.partner f).1 * orderSign q := by
  refine and_congr_right fun _ => ⟨fun h f p q hq ho => ?_, fun h f => ?_⟩
  · have hc : q ∘ (K.partner f).2.succAbove = p ∘ f.2.succAbove := funext hq
    rw [orderSign_eq_apex p f.2, orderSign_eq_apex q (K.partner f).2, hc,
      sign_frameDet_of_sOppSide _ ho]
    push_cast
    linear_combination (-(SignType.sign (frameDet (p f.2 - (p ∘ f.2.succAbove) 0)
      ((p ∘ f.2.succAbove) 1 - (p ∘ f.2.succAbove) 0)
        ((p ∘ f.2.succAbove) 2 - (p ∘ f.2.succAbove) 0)) : ℤ)) * h f
  · let p : Fin 4 → Fin 3 → ℝ := ![0, ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
    let a : Fin 3 → Fin 3 → ℝ := p ∘ f.2.succAbove
    let q : Fin 4 → Fin 3 → ℝ := (K.partner f).2.insertNth (a 0 + (a 0 - p f.2)) a
    have hp : orderSign p = 1 := by simp [orderSign, frameDet_eq, p]
    have hq : q ∘ (K.partner f).2.succAbove = a := funext fun k => by simp [q]
    have hq' : a 0 - q (K.partner f).2 = p f.2 - a 0 := by simp [q]
    have ha : a 0 ∈ affineSpan ℝ (Set.range a) := subset_affineSpan ℝ _ ⟨0, rfl⟩
    have hpa : p f.2 ∉ affineSpan ℝ (Set.range a) := fun h' => by
      rw [orderSign_eq_apex p f.2, frameDet_eq_zero_of_mem a h'] at hp
      simp at hp
    have ho : (affineSpan ℝ (Set.range a)).SOppSide (p f.2) (q (K.partner f).2) := by
      refine ⟨⟨a 0, ha, a 0, ha, ?_⟩, hpa, fun h' => hpa ?_⟩
      · rw [vsub_eq_sub, vsub_eq_sub, hq']
        exact SameRay.rfl
      · simpa [hq'] using AffineSubspace.smul_vsub_vadd_mem _ (1 : ℝ) ha h' ha
    have e := h f p q (fun k => congrFun hq k) ho
    rw [orderSign_eq_apex q (K.partner f).2, hq, sign_frameDet_of_sOppSide a ho, hp] at e
    rw [orderSign_eq_apex p f.2] at hp
    push_cast at e
    linear_combination (-1) ^ (f.2 : ℕ) * e -
      ε (K.partner f).1 * (-1) ^ ((K.partner f).2 : ℕ) * hp

/-- The determinant of the edge vectors from the first vertex as one of the four points. -/
theorem frameDet_eq_det (p : Fin 4 → Fin 3 → ℝ) :
    frameDet (p 1 - p 0) (p 2 - p 0) (p 3 - p 0) =
      det (of fun k => ![1, p k 0, p k 1, p k 2]) := by
  rw [frameDet_eq]
  simp [det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- In another order of the vertices the determinant changes by the sign of the permutation. -/
theorem frameDet_perm (p : Fin 4 → Fin 3 → ℝ) (σ : Equiv.Perm (Fin 4)) :
    frameDet (p (σ 1) - p (σ 0)) (p (σ 2) - p (σ 0)) (p (σ 3) - p (σ 0)) =
      ((σ.sign : ℤ) : ℝ) * frameDet (p 1 - p 0) (p 2 - p 0) (p 3 - p 0) := by
  rw [frameDet_eq_det p, ← det_permute]
  exact frameDet_eq_det (p ∘ σ)

/-- **The sign of a corner.** Let a tetrahedron in space have its vertices at `p`, and let a path
cross it from the point `x` of the triangle opposite to `i` to the point `y` of that opposite to
`j`, so that it passes the edge from `a` to the fourth vertex `c`. The sign is `1` if the turn from
`x` to `y` round this edge is counterclockwise as viewed from `a`, and `-1` if it is clockwise: the
vectors from `a` to `x`, from `a` to `y` and towards the viewer, from `c` to `a`, are a frame of
this sign. -/
theorem cornerSign_orderSign (p : Fin 4 → Fin 3 → ℝ) {a i j c : Fin 4}
    (h : Function.Injective ![a, i, j, c]) {x y : Fin 4 → ℝ} (hx : x i = 0) (hy : y j = 0)
    (hxj : 0 < x j) (hyi : 0 < y i) (hxs : ∑ k, x k = 1) (hys : ∑ k, y k = 1) :
    OrderedGluing.cornerSign (orderSign p) a i j = SignType.sign
      (frameDet (∑ k, x k • p k - p a) (∑ k, y k • p k - p a) (p a - p c)) := by
  let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 h)
  have hσ : ∀ τ : Equiv.Perm (Fin 4), OrderedGluing.cornerSign 1 (τ 0) (τ 1) (τ 2) = τ.sign := by
    decide
  have hs : OrderedGluing.cornerSign (orderSign p) a i j = orderSign p * σ.sign := by
    rw [← hσ σ]
    simp [OrderedGluing.cornerSign, σ]
  have key : frameDet (∑ k, x k • p k - p a) (∑ k, y k • p k - p a) (p a - p c) =
      x j * y i * (((σ.sign : ℤ) : ℝ) * frameDet (p 1 - p 0) (p 2 - p 0) (p 3 - p 0)) := by
    rw [← frameDet_perm, ← Equiv.sum_comp σ (fun k => x k • p k),
      ← Equiv.sum_comp σ (fun k => y k • p k)]
    rw [← Equiv.sum_comp σ] at hxs hys
    simp only [Fin.sum_univ_four, σ, Equiv.ofBijective_apply, cons_val, hx, hy, frameDet_eq,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hxs hys ⊢
    rw [show x a = 1 - x j - x c by linarith, show y a = 1 - y i - y c by linarith]
    ring
  rw [hs, key, sign_mul, sign_pos (mul_pos hxj hyi), one_mul, orderSign]
  rcases Int.units_eq_one_or σ.sign with e | e <;> simp [e, Left.sign_neg]

end Checks.OrderedGluing
