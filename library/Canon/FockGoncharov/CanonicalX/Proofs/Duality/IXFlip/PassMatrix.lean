import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IXFlip.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The transport along corresponding passes before and after a flip

In frames adapted to the hole on the left, corresponding paths between two oriented edges off a
flipped edge have the same matrix at a point of the `A`-space and at its coordinates in the
flipped chart: this is the Ptolemy relation.
-/

namespace ConjectureProofs.FGDuality.IXFlip

open FockGoncharov FockGoncharov.TrivalentRibbonGraph

section Algebra

variable {K : Type*} [Field K]

/-- The Ptolemy relation as six identities between products of the matrices of turns. -/
theorem turn_products {P Q R T x y : K} (hP : P ≠ 0) (hQ : Q ≠ 0) (hR : R ≠ 0) (hT : T ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (h : y * x = P * R + Q * T) :
    !![1, 0; Q / (P * x), 1] * !![1, 0; R / (x * T), 1] = !![1, 0; y / (P * T), 1] ∧
    !![1, 0; Q / (P * x), 1] * !![x / R, T; 0, R / x] =
      !![P / y, T; 0, y / P] * !![1, 0; Q / (y * R), 1] ∧
    !![P / Q, x; 0, Q / P] = !![P / y, T; 0, y / P] * !![y / Q, R; 0, Q / y] ∧
    !![1, 0; x / (Q * P), 1] = !![1, 0; R / (Q * y), 1] * !![1, 0; T / (y * P), 1] ∧
    !![Q / x, P; 0, x / Q] * !![1, 0; R / (x * T), 1] =
      !![1, 0; R / (Q * y), 1] * !![y / T, P; 0, T / y] ∧
    !![Q / x, P; 0, x / Q] * !![x / R, T; 0, R / x] = !![Q / R, y; 0, R / Q] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;>
    first
      | linear_combination h
      | linear_combination -h

end Algebra

variable {E K : Type*} [DecidableEq E] [Field K] (Γ : TrivalentRibbonGraph E) (k : E) (a : E → K)

/-- The flip of the coordinates changes only the coordinate of the flipped edge. -/
theorem aFlip_fst_of_ne (d : E × Bool) (hd : d.1 ≠ k) : aFlip Γ k a d.1 = a d.1 := by
  unfold aFlip
  split_ifs
  · rfl
  · exact Function.update_of_ne hd _ _

/-- The Ptolemy relation, read from either end of the flipped edge. -/
theorem aFlip_ptolemy {u : E × Bool} (hu : u.1 = k) (h : ¬ Γ.IsLoop k) (hk : a k ≠ 0) :
    aFlip Γ k a k * a k = a (Γ.rot u).1 * a (Γ.rot (otherEnd u)).1 +
      a (Γ.rot (Γ.rot u)).1 * a (Γ.rot (Γ.rot (otherEnd u))).1 := by
  obtain ⟨e, b⟩ := u
  obtain rfl : e = k := hu
  rw [aFlip, if_neg h, Function.update_self, div_mul_cancel₀ _ hk]
  cases b
  · rfl
  · simp only [show otherEnd (e, true) = (e, false) from rfl]
    ring

/-- **Corresponding passes have the same matrix.** The product of the matrices of the turns
along a pass is the same before the flip at the coordinates `a` and after it at the flipped
coordinates. -/
theorem pathMatrix_pass {d e : E × Bool} {ρ ρ' : List (E × Bool)} (hρ : Pass Γ k d e ρ ρ')
    (h : ¬ Γ.IsLoop k) (ha : ∀ e, a e ≠ 0) (hk : aFlip Γ k a k ≠ 0) :
    pathMatrix (Γ.flip k) (aLeftStep (Γ.flip k) (aFlip Γ k a))
        (aRightStep (Γ.flip k) (aFlip Γ k a)) ρ' =
      pathMatrix Γ (aLeftStep Γ a) (aRightStep Γ a) ρ := by
  have main : ∀ u : E × Bool, u.1 = k →
      ((Γ.left (otherEnd (Γ.rot u)) = u ∧ Γ.right (otherEnd (Γ.rot u)) = Γ.rot (Γ.rot u) ∧
        Γ.left (otherEnd (Γ.rot (Γ.rot u))) = Γ.rot u ∧
        Γ.right (otherEnd (Γ.rot (Γ.rot u))) = u ∧
        Γ.left u = Γ.rot (Γ.rot (otherEnd u)) ∧ Γ.right u = Γ.rot (otherEnd u)) ∧
      ((Γ.flip k).left (otherEnd (Γ.rot u)) = Γ.rot (Γ.rot (otherEnd u)) ∧
        (Γ.flip k).right (otherEnd (Γ.rot u)) = otherEnd u ∧
        (Γ.flip k).left (otherEnd (Γ.rot (Γ.rot u))) = u ∧
        (Γ.flip k).right (otherEnd (Γ.rot (Γ.rot u))) = Γ.rot (otherEnd u) ∧
        (Γ.flip k).left u = Γ.rot u ∧ (Γ.flip k).right u = Γ.rot (Γ.rot (otherEnd u)) ∧
        (Γ.flip k).left (otherEnd u) = Γ.rot (otherEnd u) ∧
        (Γ.flip k).right (otherEnd u) = Γ.rot (Γ.rot u))) := by
    intro u hu
    obtain ⟨⟨f1, f2, f3⟩, f4, f5, f6⟩ := flip_vertices Γ k hu h
    have t1 := turns_of_rot Γ (rfl : Γ.rot u = _) (rfl : Γ.rot (Γ.rot u) = _)
    have t2 := turns_of_rot Γ (rfl : Γ.rot (Γ.rot u) = _) (Γ.rot_rot_rot u)
    have t3 := turns_of_rot Γ (Γ.rot_rot_rot (otherEnd u)) (rfl : Γ.rot (otherEnd u) = _)
    rw [otherEnd_otherEnd_eq] at t3
    have s1 := turns_of_rot (Γ.flip k) f5 f6
    have s2 := turns_of_rot (Γ.flip k) f1 f2
    have s3 := turns_of_rot (Γ.flip k) f6 f4
    rw [otherEnd_otherEnd_eq] at s3
    have s4 := turns_of_rot (Γ.flip k) f3 f1
    exact ⟨⟨t1.1, t1.2, t2.1, t2.2, t3.1, t3.2⟩,
      s1.1, s1.2, s2.1, s2.2, s3.1, s3.2, s4.1, s4.2⟩
  have ho : ∀ b : E × Bool, (otherEnd b).1 = b.1 := fun _ => rfl
  induction hρ with
  | away d e hd hy he =>
    obtain ⟨hl, hr, kl, kr⟩ := turns_away Γ k hd hy
    have e1 : aLeftStep (Γ.flip k) (aFlip Γ k a) d = aLeftStep Γ a d := by
      simp only [aLeftStep, hl, hr, aFlip_fst_of_ne Γ k a _ hd, aFlip_fst_of_ne Γ k a _ kl,
        aFlip_fst_of_ne Γ k a _ kr]
    have e2 : aRightStep (Γ.flip k) (aFlip Γ k a) d = aRightStep Γ a d := by
      simp only [aRightStep, hl, hr, aFlip_fst_of_ne Γ k a _ hd, aFlip_fst_of_ne Γ k a _ kl,
        aFlip_fst_of_ne Γ k a _ kr]
    simp only [pathMatrix, e1, e2, hl]
  | pt u hu | pr u hu | pq u hu | qp u hu | qt u hu | qr u hu =>
    obtain ⟨⟨a1, a2, a3, a4, a5, a6⟩, b1, b2, b3, b4, b5, b6, b7, b8⟩ := main u hu
    obtain ⟨⟨hpq, hpr, hpt, hqr, hqt, hrt⟩, kp, kq, kr, kt⟩ := ends_ne Γ k hu h
    have nq : Γ.rot (Γ.rot u) ≠ u := rot_rot_ne Γ u
    have np : u ≠ Γ.rot u := (Γ.rot_ne u).symm
    have nt : otherEnd u ≠ Γ.rot (Γ.rot (otherEnd u)) := (rot_rot_ne Γ _).symm
    have nr : Γ.rot (otherEnd u) ≠ u := fun e => kr ((congrArg Prod.fst e).trans hu)
    obtain ⟨m1, m2, m3, m4, m5, m6⟩ := turn_products (ha (Γ.rot u).1) (ha (Γ.rot (Γ.rot u)).1)
      (ha (Γ.rot (otherEnd u)).1) (ha (Γ.rot (Γ.rot (otherEnd u))).1) (ha k) hk
      (aFlip_ptolemy Γ k a hu h (ha k))
    simp only [pathMatrix, a1, a3, a5, b1, b3, b5, b7, nq, np, nr, nt, hqr, hrt,
      hpt.symm, ↓reduceIte, mul_one]
    simp only [aLeftStep, aRightStep, a1, a2, a3, a4, a5, a6, b1, b2, b3, b4, b5, b6, b7, b8,
      ho, hu, aFlip_fst_of_ne Γ k a _ kp, aFlip_fst_of_ne Γ k a _ kq, aFlip_fst_of_ne Γ k a _ kr,
      aFlip_fst_of_ne Γ k a _ kt]
    first
      | exact m1.symm
      | exact m2.symm
      | exact m3.symm
      | exact m4.symm
      | exact m5.symm
      | exact m6.symm

end ConjectureProofs.FGDuality.IXFlip
