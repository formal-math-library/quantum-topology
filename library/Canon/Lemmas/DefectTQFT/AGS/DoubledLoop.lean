import Canon.Lemmas.DefectTQFT.AGS.TorusShear
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# A doubled loop of the torus is not simple

A path in the plane that returns to itself translated by `w + w` has a chord equal to `w`: the
difference `z (t + u) - z t - w` has no argument that is continuous on all of the plane of `(t, u)`,
as the substitution `(t, u) ↦ (t + u, 1 - u)` changes its sign.  So a loop of the torus whose turns
are twice those of a loop that is not contractible passes twice through some point.

## Main results

* `DefectTQFT.AGS.exists_chord`: the chord.
* `DefectTQFT.AGS.not_injOn_of_turns_double`: the loops of the torus.
-/

open Set Topology unitInterval FundamentalGroup

noncomputable section

namespace DefectTQFT.AGS

open Manifold (FlatTorus)

/-- A path of the plane with `z (t + 1) = z t + (w + w)` has a chord equal to `w`. -/
theorem exists_chord {z : ℝ → ℂ} (hz : Continuous z) {w : ℂ}
    (hp : ∀ t, z (t + 1) = z t + (w + w)) : ∃ s t, z s - z t = w := by
  by_contra h
  simp only [not_exists] at h
  let G : ℝ × ℝ → ℂ := fun q => z (q.1 + q.2) - z q.1 - w
  have hG : ∀ q, G q ≠ 0 := fun q => sub_ne_zero.2 (h _ _)
  have hGc : Continuous G := by fun_prop
  let N : C(ℝ × ℝ, Circle) :=
    ⟨fun q => ⟨G q / ‖G q‖, mem_sphere_zero_iff_norm.2 (by simp [hG q])⟩,
      (hGc.div (Complex.continuous_ofReal.comp hGc.norm)
        fun q => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hG q))).subtype_mk _⟩
  have hsymm : ∀ t u, G (t + u, 1 - u) = -G (t, u) := fun t u => by
    show z (t + u + (1 - u)) - z (t + u) - w = -(z (t + u) - z t - w)
    rw [show t + u + (1 - u) = t + 1 by ring, hp]
    ring
  have hN : ∀ t u, (N (t + u, 1 - u) : ℂ) = -(N (t, u) : ℂ) := fun t u => by
    show G (t + u, 1 - u) / ‖G (t + u, 1 - u)‖ = -(G (t, u) / ‖G (t, u)‖)
    rw [hsymm, norm_neg, neg_div]
  obtain ⟨a, ha⟩ := Circle.exp_surjective (N 0)
  obtain ⟨H, ⟨-, hH⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts N 0 a ha
  have hH' : ∀ q, (Circle.exp (H q) : ℂ) = N q := fun q =>
    congrArg Subtype.val (congrFun hH q)
  have hπ : (Circle.exp Real.pi : ℂ) = -1 := by simp [Circle.coe_exp]
  -- the change of the argument under the substitution is one constant
  let D : ℝ × ℝ → ℝ := fun q => H (q.1 + q.2, 1 - q.2) - H q - Real.pi
  have hD : ∀ q r, D q = D r := by
    have he : ∀ q, Circle.exp (D q) = 1 := fun q => Subtype.ext (by
      simp only [D, Circle.exp_sub, Circle.coe_div, Circle.coe_one, hH', hN, hπ]
      have : (N q : ℂ) ≠ 0 := Circle.coe_ne_zero _
      field_simp)
    exact fun q r => Circle.isCoveringMap_exp.const_of_comp (g := D) (by fun_prop)
      (fun x y => (he x).trans (he y).symm) q r
  -- the argument does not change along the line `u = 0`
  have h0 : H (1, 0) = H (0, 0) := Circle.isCoveringMap_exp.const_of_comp
    (g := fun t : ℝ => H (t, 0)) (by fun_prop)
    (fun x y => Subtype.ext (by
      rw [hH', hH']
      show G (x, 0) / ‖G (x, 0)‖ = G (y, 0) / ‖G (y, 0)‖
      simp [G])) 1 0
  have h1 := hD (0, 0) (0, 1)
  simp only [D, add_zero, zero_add, sub_zero, sub_self] at h1
  have h2 : H (0, 1) = H (0, 0) := by linarith [hD (0, 0) (0, 1)]
  have h3 : (N (0, 1) : ℂ) = N (0, 0) := by rw [← hH', ← hH', h2]
  have h4 := hN 0 0
  rw [add_zero, sub_zero, h3] at h4
  exact Circle.coe_ne_zero _ (self_eq_neg.1 h4)

/-- A loop of the torus whose turns are twice a vector other than zero is not simple. -/
theorem not_injOn_of_turns_double {x : FlatTorus 2} (γ : Path x x) {u : Fin 2 → ℤ}
    (hu : u ≠ 0) (h : ∀ i, turnsHom x i (Concat.mk γ) = Multiplicative.ofAdd (u i + u i)) :
    ¬ InjOn γ (Ico 0 1) := fun hinj => by
  choose Γ hΓ hΓ1 using fun i => exists_lift_turnsHom i γ
  simp only [h, toAdd_ofAdd] at hΓ1
  let e : Fin 2 → ℝ → ℝ := fun i s => Γ i (projIcc 0 1 zero_le_one s) - ((u i + u i : ℤ) : ℝ) * s
  let Z : Fin 2 → ℝ → ℝ := fun i t => e i (Int.fract t) + ((u i + u i : ℤ) : ℝ) * t
  have hZc : ∀ i, Continuous (Z i) := fun i => by
    refine Continuous.add (ContinuousOn.comp_fract'' (f := e i) ?_ ?_)
      (continuous_const.mul continuous_id)
    · exact ((Γ i).continuous.comp continuous_projIcc).continuousOn.sub (by fun_prop)
    · simp [e, hΓ1 i]
  have hZ : ∀ i t, (Z i t : AddCircle (1 : ℝ)) =
      γ (projIcc 0 1 zero_le_one (Int.fract t)) i := fun i t => by
    rw [← hΓ i, QuotientAddGroup.eq_iff_sub_mem]
    exact ⟨(u i + u i) * ⌊t⌋, by
      simp only [Z, e, ← Int.self_sub_fract, zsmul_eq_mul, Int.cast_mul]
      push_cast
      ring⟩
  let z : ℝ → ℂ := fun t => (Z 0 t : ℂ) + (Z 1 t : ℂ) * Complex.I
  let w : ℂ := (u 0 : ℂ) + (u 1 : ℂ) * Complex.I
  have hp : ∀ t, z (t + 1) = z t + (w + w) := fun t => by
    simp only [z, w, Z, Int.fract_add_one]
    push_cast
    ring
  obtain ⟨s, t, hst⟩ := exists_chord (z := z) (by fun_prop) hp
  have hc : ∀ i, Z i s - Z i t = u i := fun i => by
    have h0 := congrArg Complex.re hst
    have h1 := congrArg Complex.im hst
    fin_cases i <;> simp [z, w] at h0 h1 ⊢ <;> assumption
  have hP : ∀ r : ℝ, projIcc 0 1 zero_le_one (Int.fract r) ∈ Ico (0 : I) 1 := fun r => by
    rw [projIcc_of_mem _ ⟨Int.fract_nonneg r, (Int.fract_lt_one r).le⟩]
    exact ⟨Int.fract_nonneg r, Int.fract_lt_one r⟩
  have he : Int.fract s = Int.fract t := by
    have := congrArg Subtype.val (hinj (hP s) (hP t) (funext fun i => by
      rw [← hZ, ← hZ, ← sub_eq_zero, ← AddCircle.coe_sub, hc]
      exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨u i, by simp⟩))
    rwa [projIcc_of_mem _ ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩,
      projIcc_of_mem _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩] at this
  obtain ⟨n, hn⟩ := Int.fract_eq_fract.1 he
  refine hu (funext fun i => ?_)
  have h2 := hc i
  simp only [Z, he] at h2
  have h3 : (((u i + u i) * n - u i : ℤ) : ℝ) = 0 := by
    push_cast
    rw [← hn]
    push_cast at h2
    linarith
  have h4 : u i * (2 * n - 1) = 0 := by linarith [Int.cast_eq_zero.1 h3]
  exact (mul_eq_zero.1 h4).resolve_right (by omega)

end DefectTQFT.AGS
