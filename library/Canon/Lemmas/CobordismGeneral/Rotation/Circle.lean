import Canon.Lemmas.CobordismGeneral.Rotation.ArcFamily
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The circle as an arc and as a level set

The circle `c² + x² = 1/16`, with `x` the first time, is framed by the linear maps
`v ↦ (4 (v_x + x v₁), -4 (v_c + c v₁), v₂, …)`. Over boxes which miss the height of the two ends
of a window of length `2π`, it is the graph of the arc `a ↦ (-cos a / 4, sin a / 4)` turned by
the angle `-a`.

## Main definitions

* `CobordismGeneral.Rotation.circleGraph I`: the graph of the framed circle over the intervals.

## Main results

* `CobordismGeneral.Rotation.ArcFamily.graph_eq_circleGraph`: the arc is the circle.
* `CobordismGeneral.Rotation.circleGraph_inter_box`: the circle over selected intervals.
* `CobordismGeneral.Rotation.reindex_eq_tuple`: a part of the circle as a tuple of one arc.
-/

open CategoryTheory Bundle HigherBord

noncomputable section

namespace CobordismGeneral.Rotation

variable {n l r : ℕ} {k k' : Fin (n + 2) → ℕ} {I : ∀ i, IntSimplex (k i) l}

/-- A plane rotation applied to a vector, by coordinates. -/
theorem planeRotation_apply (n : ℕ) (θ : ℝ) (v : Fin (n + 2) → ℝ) (i : Fin (n + 2)) :
    orthogonalLinearEquiv (planeRotation n θ) (WithLp.toLp 2 v) i =
      if i = 0 then Real.cos θ * v 0 - Real.sin θ * v 1
      else if i = 1 then Real.sin θ * v 0 + Real.cos θ * v 1 else v i := by
  rw [orthogonalLinearEquiv_apply]
  obtain ⟨i, rfl⟩ := (firstTwoEquiv n).surjective i
  have e0 : (0 : Fin (n + 2)) = firstTwoEquiv n (.inl 0) := rfl
  have e1 : (1 : Fin (n + 2)) = firstTwoEquiv n (.inl 1) := rfl
  show Matrix.mulVec _ v (firstTwoEquiv n i) = _
  simp only [planeRotation, planeRotationMatrix, Matrix.mulVec, dotProduct, e0, e1,
    (firstTwoEquiv n).injective.eq_iff]
  rw [← (firstTwoEquiv n).sum_comp]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Fintype.sum_sum_type, Fin.sum_univ_two]
  obtain i | i := i
  · fin_cases i
    · simp
      ring
    · simp
  · simp [Matrix.one_apply]

/-- The value of the framing of the circle at a point `(c, x)` on a tangent vector. -/
def circleValue (c : ℝ) (t : Fin (n + 2) → ℝ) (vc : ℝ) (w : Fin (n + 2) → ℝ) :
    EuclideanSpace ℝ (Fin (n + 2)) :=
  WithLp.toLp 2 fun i => if i = 0 then 4 * (w 0 + t 0 * w 1)
    else if i = 1 then -4 * (vc + c * w 1) else w i

/-- The graph of the framed circle over intervals: a point `(c, t)` on the circle, a tangent
vector `(vc, w)` and its value. -/
def circleGraph (I : ∀ i, IntSimplex (k i) l) :
    Set (GraphInf (EuclideanSpace ℝ (Fin (n + 2)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 2)))) (n + 2) l) :=
  {z | ∃ (c vc : ℝ) (t w : Fin (n + 2) → ℝ) (s : ExtSimplex l),
    (t, s) ∈ boxFamily I ∧ c ^ 2 + t 0 ^ 2 = 1 / 16 ∧ c * vc + t 0 * w 0 = 0 ∧
      z = (((extendZero 1 (fun _ => c), t, s), (extendZero 1 (fun _ => vc), w)),
        TotalSpace.mk' (EuclideanSpace ℝ (Fin (n + 2))) PUnit.unit (circleValue c t vc w))}

/-- Over selected intervals the circle is the circle over those intervals. -/
theorem circleGraph_inter_box (I : ∀ i, IntSimplex (k i) l)
    (g : ∀ i : Fin (n + 2), Fin (k' i + 1) →o Fin (k i + 1)) :
    circleGraph I ∩ {z | z.1.1.2 ∈ boxFamily fun i => (I i).reindex (g i)} =
      circleGraph fun i => (I i).reindex (g i) := by
  ext z
  constructor
  · rintro ⟨⟨c, vc, t, w, s, -, h1, h2, rfl⟩, hz⟩
    exact ⟨c, vc, t, w, s, hz, h1, h2, rfl⟩
  · rintro ⟨c, vc, t, w, s, hb, h1, h2, rfl⟩
    exact ⟨⟨c, vc, t, w, s, boxFamily_reindex_subset I g hb, h1, h2, rfl⟩, hb⟩

/-- The triples of the framed circle, by points of `ℝ × ℝ^(n+2)` over the simplex. -/
theorem mem_circleGraph_iff (z : GraphInf (EuclideanSpace ℝ (Fin (n + 2)))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 2)))) (n + 2) l) :
    z ∈ circleGraph I ↔
      ∃ (x : HigherBord.Total 1 (n + 2) l) (u : (Fin 1 → ℝ) × (Fin (n + 2) → ℝ)),
        (x.1 0 ^ 2 + x.2.1 0 ^ 2 - 1 / 16 = 0 ∧ x.2 ∈ boxFamily I) ∧
          2 * x.1 0 * u.1 0 + 2 * x.2.1 0 * u.2 0 = 0 ∧
            z = ((x.toInf, (extendZero 1 u.1, u.2)),
              ⟨PUnit.unit, circleValue (x.1 0) x.2.1 (u.1 0) u.2⟩) := by
  constructor
  · rintro ⟨c, vc, t, w, s, hb, h1, h2, rfl⟩
    exact ⟨(fun _ => c, t, s), (fun _ => vc, w), ⟨sub_eq_zero.2 h1, hb⟩, by linarith, rfl⟩
  · rintro ⟨⟨c, t, s⟩, ⟨vc, w⟩, ⟨h1, hb⟩, h2, rfl⟩
    have e1 : (fun _ => c 0) = c := funext fun i => by rw [Fin.fin_one_eq_zero i]
    have e2 : (fun _ => vc 0) = vc := funext fun i => by rw [Fin.fin_one_eq_zero i]
    refine ⟨c 0, vc 0, t, w, s, hb, sub_eq_zero.1 h1, by simp only at h2; linarith, ?_⟩
    rw [e1, e2]
    rfl

/-- A vector of `ℝ^2` with second coordinate zero extended by zero is its first coordinate
extended by zero. -/
theorem extendZero_two_eq (c : ℝ) :
    extendZero 2 (![c, 0] : Fin 2 → ℝ) = extendZero 1 (fun _ => c) := by
  funext j
  rcases j with _ | _ | j <;> simp [extendZero]

/-- The velocity of the circle, turned back by its angle, is the framing of the circle. -/
theorem circleValue_eq_planeRotation (a τ : ℝ) (t w : Fin (n + 2) → ℝ)
    (ht : t 0 = Real.sin a / 4) (hw : w 0 = τ * (Real.cos a / 4)) :
    orthogonalLinearEquiv (planeRotation n (-a)) (WithLp.toLp 2 (Function.update w 0 τ)) =
      circleValue (-(Real.cos a / 4)) t (τ * (Real.sin a / 4)) w := by
  ext i
  rw [planeRotation_apply]
  show _ = if i = 0 then 4 * (w 0 + t 0 * w 1)
    else if i = 1 then -4 * (τ * (Real.sin a / 4) + -(Real.cos a / 4) * w 1) else w i
  rw [ht, hw, Function.update_self, Function.update_of_ne (show (1 : Fin (n + 2)) ≠ 0 by simp)]
  simp only [Real.cos_neg, Real.sin_neg]
  split_ifs with h0 h1
  · ring
  · ring
  · exact Function.update_of_ne h0 _ _

/-- Two numbers on the circle are the position of an angle in a given window of one period. -/
theorem exists_angle {c x : ℝ} (h : c ^ 2 + x ^ 2 = 1 / 16) (θ : ℝ) :
    ∃ a ∈ Set.Ico θ (θ + 2 * Real.pi), c = -(Real.cos a / 4) ∧ x = Real.sin a / 4 := by
  have hp : (⟨-4 * c, 4 * x⟩ : ℂ) ≠ 0 := by
    intro h'
    simp [Complex.ext_iff] at h'
    obtain ⟨h1, h2⟩ := h'
    subst h1 h2
    norm_num at h
  have hn : ‖(⟨-4 * c, 4 * x⟩ : ℂ)‖ = 1 := by
    have e : (-4 * c) * (-4 * c) + 4 * x * (4 * x) = 1 := by linarith
    rw [Complex.norm_def, Complex.normSq_mk, e, Real.sqrt_one]
  refine ⟨toIcoMod Real.two_pi_pos θ (Complex.arg ⟨-4 * c, 4 * x⟩),
    toIcoMod_mem_Ico _ _ _, ?_⟩
  have e : toIcoMod Real.two_pi_pos θ (Complex.arg ⟨-4 * c, 4 * x⟩) =
      Complex.arg ⟨-4 * c, 4 * x⟩ -
        toIcoDiv Real.two_pi_pos θ (Complex.arg ⟨-4 * c, 4 * x⟩) * (2 * Real.pi) := by
    rw [toIcoMod, zsmul_eq_mul]
  rw [e, Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi, Complex.cos_arg hp,
    Complex.sin_arg, hn]
  constructor <;> ring

/-- The derivative of the position of the circle. -/
theorem deriv_circlePos (a : ℝ) :
    deriv (fun b => (![-(Real.cos b / 4), 0] : Fin 2 → ℝ)) a = ![Real.sin a / 4, 0] := by
  refine (hasDerivAt_pi.2 fun i => ?_).deriv
  fin_cases i
  · exact ((Real.hasDerivAt_cos a).div_const 4).neg.congr_deriv (by simp [neg_div])
  · exact hasDerivAt_const a 0

namespace ArcFamily

/-- **An arc round the circle is the circle.** When its window is one period and the height of
its ends is outside the box, the arc `a ↦ (-cos a / 4, sin a / 4)` turned by `-a` up to whole turns
has the graph of the framed circle. -/
theorem graph_eq_circleGraph (A : ArcFamily I 2) {θ : ℝ}
    (hwin : A.window = Set.Ioo θ (θ + 2 * Real.pi))
    (hpos : ∀ a (s : ExtSimplex l), A.pos (a, s.1) = ![-(Real.cos a / 4), 0])
    (hheight : ∀ a (s : ExtSimplex l), A.height (a, s.1) = Real.sin a / 4)
    (hangle : ∀ a ∈ A.window, ∀ s, planeRotation n (A.angle (a, s)) = planeRotation n (-a))
    (hend : ∀ t s, (t, s) ∈ boxFamily I → t 0 ≠ Real.sin θ / 4) :
    A.graph = circleGraph I := by
  have hd1 : ∀ a (s : ExtSimplex l), deriv (fun b => A.pos (b, s.1)) a = ![Real.sin a / 4, 0] :=
    fun a s => by rw [show (fun b => A.pos (b, s.1)) = fun b => ![-(Real.cos b / 4), 0] from
      funext fun b => hpos b s, deriv_circlePos]
  have hd2 : ∀ a (s : ExtSimplex l), deriv (fun b => A.height (b, s.1)) a = Real.cos a / 4 :=
    fun a s => by rw [show (fun b => A.height (b, s.1)) = fun b => Real.sin b / 4 from
      funext fun b => hheight b s]; exact ((Real.hasDerivAt_sin a).div_const 4).deriv
  have he : ∀ c : ℝ, ∀ a : ℝ, extendZero 2 (c • (![Real.sin a / 4, 0] : Fin 2 → ℝ)) =
      extendZero 1 (fun _ => c * (Real.sin a / 4)) := fun c a => by
    rw [← extendZero_two_eq]
    congr 1
    ext i
    fin_cases i <;> simp
  ext z
  constructor
  · rintro ⟨a, ha, t, w, s, τ, hb, ht, hw, rfl⟩
    rw [hheight] at ht
    rw [hd2] at hw
    refine ⟨-(Real.cos a / 4), τ * (Real.sin a / 4), t, w, s, hb, ?_, ?_, ?_⟩
    · rw [ht]; linear_combination (1 / 16 : ℝ) * Real.sin_sq_add_cos_sq a
    · rw [ht, hw]; ring
    · rw [hpos, hd1, he, extendZero_two_eq, hangle a ha,
        circleValue_eq_planeRotation a τ t w ht hw]
  · rintro ⟨c, vc, t, w, s, hb, h1, h2, rfl⟩
    obtain ⟨a, ⟨ha1, ha2⟩, hc, hx⟩ := exists_angle h1 θ
    rcases eq_or_lt_of_le ha1 with rfl | ha1
    · exact absurd hx (hend t s hb)
    have ha : a ∈ A.window := hwin ▸ ⟨ha1, ha2⟩
    rw [hc, hx] at h2
    have hw : w 0 = (4 * (vc * Real.sin a + w 0 * Real.cos a)) * (Real.cos a / 4) := by
      linear_combination (4 * Real.sin a) * h2 - w 0 * Real.sin_sq_add_cos_sq a
    have hv : vc = (4 * (vc * Real.sin a + w 0 * Real.cos a)) * (Real.sin a / 4) := by
      linear_combination (-4 * Real.cos a) * h2 - vc * Real.sin_sq_add_cos_sq a
    refine ⟨a, ha, t, w, s, 4 * (vc * Real.sin a + w 0 * Real.cos a), hb,
      hx.trans (hheight a s).symm, ?_, ?_⟩
    · rw [hd2]
      exact hw
    · rw [hpos, hd1, he, extendZero_two_eq, hangle a ha,
        circleValue_eq_planeRotation a _ t w hx hw, ← hv, ← hc]

end ArcFamily

/-- A framed circle over selected intervals, on which one arc goes round it, is that arc. -/
theorem reindex_eq_tuple {p : StableStrTuple (EuclideanSpace ℝ (Fin (n + 2)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 2)))) (n + 2) (n + 2) 1 k l}
    (hp : ∀ β, p.1.2 β = circleGraph p.1.1)
    (g : ∀ i : Fin (n + 2), Fin (k' i + 1) →o Fin (k i + 1))
    (A : ArcFamily (fun i => (p.1.1 i).reindex (g i)) 2)
    (hA : A.graph = circleGraph fun i => (p.1.1 i).reindex (g i))
    (hd : ArcFamily.AreDisjoint fun _ : Fin 1 => A) :
    p.reindex g = ArcFamily.tuple (fun _ : Fin 1 => A) hd :=
  Subtype.ext (Prod.ext rfl (funext fun β =>
    (congrArg (· ∩ _) (hp β)).trans ((circleGraph_inter_box p.1.1 g).trans hA.symm)))

end CobordismGeneral.Rotation

end
