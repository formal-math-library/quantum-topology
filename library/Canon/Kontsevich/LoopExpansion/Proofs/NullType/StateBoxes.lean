/-
Finitely many links of space as tangles without arcs in one box.
-/
import Canon.Kontsevich.LoopExpansion.Proofs.NullType.SpaceMotion
import Canon.Lemmas.Kontsevich.Combinatorial.LinkBox

/-!
# Finitely many links in one box

A translation along the first and the third axis and a positive scaling of the second one is a
motion, so finitely many links of `ℝ³` are moved by one such map into one box, as the closed
components of tangles without arcs with the same width and height, keeping their isotopy classes.

## Main results

* `SkeinStructure.NullType.isMotion_boxMap`: the map is a motion.
* `SkeinStructure.NullType.exists_boxTangle_family`: the tangles.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace SkeinStructure.NullType

/-- The map into the box: the translation by `R` along the first and the third axis, with the
second coordinate multiplied by `c`. -/
def boxMap (R c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p 0 + R, c * p 1, p 2 + R]

/-- The map into the box is smooth in all arguments. -/
theorem contDiff_boxMap {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {R c : X → ℝ}
    {p : X → EuclideanSpace ℝ (Fin 3)} (hR : ContDiff ℝ ∞ R) (hc : ContDiff ℝ ∞ c)
    (hp : ContDiff ℝ ∞ p) : ContDiff ℝ ∞ fun x => boxMap (R x) (c x) (p x) := by
  have h : ∀ j, ContDiff ℝ ∞ fun x => p x j := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hp
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j
  · exact (h 0).add hR
  · exact hc.mul (h 1)
  · exact (h 2).add hR

/-- **The map into the box is a motion.** -/
theorem isMotion_boxMap (R : ℝ) {c : ℝ} (hc : 0 < c) : IsMotion (boxMap R c) := by
  have hpos : ∀ u, 0 < 1 + Real.smoothTransition u * (c - 1) := fun u => by
    rcases le_or_gt 1 c with h | h
    · nlinarith [Real.smoothTransition.nonneg u]
    · nlinarith [Real.smoothTransition.le_one u]
  refine ⟨fun u => boxMap (Real.smoothTransition u * R) (1 + Real.smoothTransition u * (c - 1)),
    contDiff_boxMap ((Real.smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const)
      (contDiff_const.add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const))
      contDiff_snd, fun x => ?_, ?_, fun u => ?_, fun u => ?_⟩
  · ext j
    fin_cases j <;> simp [boxMap]
  · funext x
    ext j
    fin_cases j <;> simp [boxMap]
  all_goals
    set R' := Real.smoothTransition u * R
    set c' := 1 + Real.smoothTransition u * (c - 1)
    have hleft : LeftInverse
        (fun q : EuclideanSpace ℝ (Fin 3) => boxMap (-R') c'⁻¹ q) (boxMap R' c') := fun q => by
      ext j
      fin_cases j <;> simp [boxMap, (hpos u).ne', c']
  · exact hleft.injective
  · exact fun x => injective_fderiv_of_leftInverse
      ((contDiff_boxMap contDiff_const contDiff_const contDiff_id).differentiable (by simp))
      ((contDiff_boxMap contDiff_const contDiff_const contDiff_id).differentiable (by simp))
      hleft x

/-- **Finitely many links in one box.** One translation along the first and the third axis and one
scaling of the second one carry finitely many links into one box, in which they are the closed
components of tangles without arcs isotopic to them; the box reaches beyond `± a`. -/
theorem exists_boxTangle_family {J : Type*} [Finite J] {k : J → ℕ}
    (L : ∀ j, Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (k j)) (a : ℝ) :
    ∃ (T : ∀ j, TangleB 0 (k j)) (R : ℝ), 0 < R ∧ a < R ∧
      (∀ j, (T j).width = 2 * R ∧ (T j).height = 2 * R) ∧
      (∀ j i t, |L j i t 0| < R ∧ |L j i t 1| < R ∧ |L j i t 2| < R) ∧
      (∀ j i t, (T j).circle i t = (L j i (2 * Real.pi * t) 0 + R,
        R⁻¹ * L j i (2 * Real.pi * t) 1, L j i (2 * Real.pi * t) 2 + R)) ∧
      ∀ j, (Kontsevich.circleLink3 (T j)).IsotopicB (L j) := by
  have := Fintype.ofFinite J
  choose r hr hb using fun j => Kontsevich.exists_norm_le (L j)
  obtain ⟨R, hR, ha, hsum⟩ : ∃ R : ℝ, 0 < R ∧ a < R ∧ ∀ j, r j ≤ R :=
    ⟨|a| + 1 + ∑ j, r j, add_pos_of_pos_of_nonneg (by positivity)
      (Finset.sum_nonneg fun j _ => (hr j).le),
      by linarith [le_abs_self a, Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => (hr j).le],
      fun j => by linarith [abs_nonneg a,
        Finset.single_le_sum (fun j _ => (hr j).le) (Finset.mem_univ j)]⟩
  have hcoord : ∀ j i t d, |L j i t d| < R := fun j i t d =>
    ((PiLp.norm_apply_le (L j i t) d).trans_lt (hb j i t)).trans_le (hsum j)
  choose L' hL' hiso using fun j => (isMotion_boxMap R (inv_pos.2 hR)).exists_link (L j)
  let Q : ∀ j, Knot.Link 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) (k j) := fun j =>
    (L' j).map Kontsevich.toBoxSpace Kontsevich.toBoxSpace.contDiff.contMDiff
      Kontsevich.toBoxSpace_injective fun x => by
        rw [mfderiv_eq_fderiv, Kontsevich.toBoxSpace.fderiv]
        exact Kontsevich.toBoxSpace_injective
  have hQ : ∀ j i t, Q j i t = (L j i t 0 + R, R⁻¹ * L j i t 1, L j i t 2 + R) := fun j i t => by
    show Kontsevich.toBoxSpace (L' j i t) = _
    rw [hL' j i t]
    simp [boxMap]
  have hbox : ∀ j i t, Q j i t ∈ TangleB.openBox (2 * R) (2 * R) := fun j i t => by
    rw [hQ]
    have h0 := abs_lt.1 (hcoord j i t 0)
    have h1 := abs_lt.1 (hcoord j i t 1)
    have h2 := abs_lt.1 (hcoord j i t 2)
    refine ⟨by dsimp only; linarith, by dsimp only; linarith, ?_, ?_, by dsimp only; linarith,
      by dsimp only; linarith⟩
    · show -1 < R⁻¹ * L j i t 1
      rw [inv_mul_eq_div, lt_div_iff₀ hR]
      linarith
    · show R⁻¹ * L j i t 1 < 1
      rw [inv_mul_eq_div, div_lt_iff₀ hR]
      linarith
  refine ⟨fun j => TangleB.ofLink (2 * R) (2 * R) (by linarith) (by linarith) (Q j) (hbox j), R,
    hR, ha, fun j => ⟨rfl, rfl⟩, fun j i t => ⟨hcoord j i t 0, hcoord j i t 1, hcoord j i t 2⟩,
    fun j i t => hQ j i (2 * Real.pi * t), fun j => ?_⟩
  refine Knot.Link.IsotopicB.trans (.of_eq ?_) (hiso j).symm
  refine Knot.Link.ext fun i t => ?_
  rw [Kontsevich.circleLink3_apply]
  show Kontsevich.ofBoxSpace
    (Kontsevich.toBoxSpace (L' j i (2 * Real.pi * (t / (2 * Real.pi))))) = L' j i t
  rw [show 2 * Real.pi * (t / (2 * Real.pi)) = t by field_simp]
  ext d
  fin_cases d <;> simp

end SkeinStructure.NullType

end
