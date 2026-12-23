/-
Local L∞ algebras on a point whose only bracket is linear.
-/
import Canon.FieldTheory.BV.LocalLInfinity
import Canon.Lemmas.FieldTheory.BV.Koszul
import Canon.Lemmas.FieldTheory.BV.Point
import Canon.Lemmas.FieldTheory.BV.PolyOperator

/-!
# Linear theories on a point

A square-zero matrix of degree one that is skew for a pairing is a classical theory on the point
in terms of brackets.  The examples are one scalar with a mass and two scalars of mass one.
-/

namespace BVTheory.PointModel

open scoped Manifold ContDiff Matrix
open MeasureTheory Finset

noncomputable section

variable {N : ℕ} {deg : Fin N → ℤ}

/-- The Taylor sequence of a coordinate on the fields of a point. -/
def coord (a : Fin N) : Jet (bundle deg) :=
  fun k => ofCoeff fun α => if k = 1 ∧ ∀ i, α i = a then 1 else 0

theorem coord_eq_zero (a : Fin N) {k : ℕ} (hk : k ≠ 1) :
    coord (deg := deg) a k = 0 := by
  funext s
  simp [coord, ofCoeff, hk]

theorem coord_one (a : Fin N) (s : Kernel (bundle deg) 1) :
    coord a 1 s = s (origin 1) fun _ => a := by
  simp only [coord, ofCoeff]
  rw [Finset.sum_eq_single fun _ => a]
  · simp
  · intro β _ hβ
    simp [show ¬∀ i, β i = a from fun h => hβ (funext h)]
  · simp

theorem isSmoothKernel_point {k : ℕ} (s : Kernel (bundle deg) k) : IsSmoothKernel s :=
  (PointModel.isTestKernel s).1

/-- A matrix as the only bracket. -/
def linearBracket (A : Matrix (Fin N) (Fin N) ℝ) : (k : ℕ) → MultiOp (bundle deg) k
  | 1 => fun s x a => ∑ c, A a c * s (fun _ => x) (fun _ => c)
  | _ => 0

theorem linearBracket_eq_zero (A : Matrix (Fin N) (Fin N) ℝ) {k : ℕ} (hk : k ≠ 1) :
    linearBracket (deg := deg) A k = 0 := by
  rcases k with _ | _ | k <;> first | rfl | exact absurd rfl hk

/-- The linear theory of a square-zero matrix of degree one, skew for the pairing `om`. -/
def linearTheory (deg : Fin N → ℤ) (om inv A : Matrix (Fin N) (Fin N) ℝ)
    (hom : ∀ a b, deg a + deg b ≠ 1 → om a b = 0) (hswap : ∀ a b, om b a = -om a b)
    (hinv : ∀ a c, ∑ b, (-1 : ℝ) ^ deg a * inv a b * om b c = (1 : Matrix (Fin N) (Fin N) ℝ) a c)
    (hA : ∀ a c, A a c ≠ 0 → deg c + 1 = deg a) (h2 : A * A = 0)
    (hskew : ∀ a b, ∑ c, om c b * A c a = (-1 : ℝ) ^ (deg a * deg b) * ∑ c, om c a * A c b) :
    LInfinityTheory 0 Pt where
  bundle := bundle deg
  density := volume
  isSmoothPositiveDensity := PointModel.isSmoothPositiveDensity_volume
  pairing _ := om
  coevaluation _ := inv
  contMDiff_pairing _ _ := contMDiff_const
  contMDiff_coevaluation _ _ := contMDiff_const
  pairing_eq _ := by simp
  coevaluation_eq _ := by simp
  pairing_eq_zero _ := hom
  pairing_swap _ a b := by
    by_cases h : deg a + deg b = 1
    · have he : Even (deg a * deg b) := by
        rcases Int.even_or_odd (deg a) with he | ho
        · exact he.mul_right _
        · obtain ⟨t, ht⟩ := ho
          exact (show Even (deg b) from ⟨-t, by omega⟩).mul_left _
      simp [hswap a b, he.neg_one_zpow]
    · simp [hom a b h, hom b a (by omega)]
  coevaluation_pairing _ := hinv
  bracket := linearBracket A
  bracket_zero := rfl
  isPolyDifferentialOperator k := by
    refine HasFiniteOrder.isPolyDifferentialOperator
      ⟨fun s y a => if k = 1 then ∑ c, A a c * s y (fun _ => c) else 0,
      ⟨0, fun u _ => PointModel.contMDiff_pow _, ?_, ?_, ?_⟩, fun s _ x => ?_⟩
    · intro u v _ _
      funext y a
      by_cases hk : k = 1 <;> simp [hk, mul_add, Finset.sum_add_distrib]
    · intro r u _
      funext y a
      by_cases hk : k = 1 <;> simp [hk, Finset.mul_sum, mul_left_comm]
    · intro fs hlen _ u _
      obtain ⟨f, rfl⟩ := List.length_eq_one_iff.mp hlen
      funext y a
      by_cases hk : k = 1 <;>
        simp [iteratedCommutator, commutator, hk, Finset.mul_sum, mul_left_comm]
    · by_cases hk : k = 1
      · subst hk
        funext a
        simp [linearBracket]
      · funext a
        simp [linearBracket_eq_zero A hk, hk]
  bracket_projectKernel k s _ := by rw [PointModel.projectKernel_eq]
  projectField_bracket k s _ := by
    funext x a
    simp [FieldBundle.projectField]
  bracket_eq_zero k s _ x a h := by
    by_cases hk : k = 1
    · subst hk
      refine Finset.sum_eq_zero fun c _ => ?_
      by_cases hc : A a c = 0
      · simp [hc]
      · exact mul_eq_zero_of_right _ (h _ _ (by simp [FieldBundle.wordDegree, hA a c hc]))
    · simp [linearBracket_eq_zero A hk]
  bracket_reindex k π s _ := by
    by_cases hk : k = 1
    · subst hk
      obtain rfl : π = 1 := Subsingleton.elim _ _
      rw [BVTheory.reindex_one]
    · simp [linearBracket_eq_zero A hk]
  coderivationSquare_eq_zero m s _ := by
    funext x a
    simp only [coderivationSquare, Finset.sum_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun π _ => ?_
    by_cases hl : p.1.2 = 0
    · by_cases hk : p.1.1 = 1
      · obtain ⟨⟨k, l⟩, hp⟩ := p
        dsimp only at hk hl ⊢
        subst hk hl
        show ∑ c, A a c * (∑ d, A c d * _) = 0
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun d _ => ?_
        have h := congrFun (congrFun h2 a) d
        simp only [Matrix.mul_apply, Matrix.zero_apply] at h
        simp only [← mul_assoc]
        refine Eq.trans (Finset.sum_congr rfl fun c _ =>
          congrArg (A a c * A c d * ·) (congrArg
            (reindex π (castKernel (Finset.mem_antidiagonal.mp hp).symm s) _)
            (congrArg (Fin.append _) (funext fun i => i.elim0 :
              _ = (Fin.elim0 : Fin 0 → Fin N))))) ?_
        exact (Finset.sum_mul _ _ _).symm.trans (mul_eq_zero_of_left h _)
      · rw [linearBracket_eq_zero A hk]
        obtain ⟨⟨k, l⟩, hp⟩ := p
        dsimp only at hl ⊢
        subst hl
        simp [linearBracket, applyFirst]
    · simp [linearBracket_eq_zero (deg := deg) A (show 1 + p.1.2 ≠ 1 by omega)]
  isEllipticComplex := by
    have e : (linearBracket A 1).toFieldOp = matOp (deg := deg) A := by
      funext u x a
      rfl
    exact e ▸ isEllipticComplex_matOp A hA h2
  isSymmetric_pairing k π s _ := by
    by_cases hk : k = 1
    · subst hk
      have key : ∀ t : Kernel (bundle deg) 2,
          pairingFunctional (E := bundle deg) volume (fun _ => om) (linearBracket A 1) t =
            ∑ c, ∑ b, (∑ a, om a b * A a c) * t (origin 2) ![c, b] := by
        intro t
        rw [pairingFunctional, integral_point]
        simp only [linearBracket, applyFirst, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm (γ := Fin N)]
        refine Eq.trans (Finset.sum_congr rfl fun b _ => Finset.sum_comm) ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun a _ => ?_
        have ha : Fin.append ![a] ![b] (Fin.castAdd 1 0) = a := by rw [Fin.append_left]; rfl
        have hb : Fin.append (fun _ : Fin 1 => c)
            (Fin.append ![a] ![b] ∘ Fin.natAdd 1) = ![c, b] := by
          funext i; fin_cases i <;> rfl
        rw [ha, hb, mul_assoc]
        exact congrArg _ (congrArg _ (congrArg (t · _) (Subsingleton.elim _ _)))
      show pairingFunctional (E := bundle deg) volume (fun _ => om) _ _ =
        pairingFunctional (E := bundle deg) volume (fun _ => om) _ _
      rw [key, key]
      have hπ : π = 1 ∨ π = Equiv.swap (0 : Fin 2) 1 := by revert π; decide
      rcases hπ with rfl | rfl
      · rw [BVTheory.reindex_one]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
        have hr : reindex (Equiv.swap (0 : Fin 2) 1) s (origin 2) ![c, b] =
            (-1 : ℝ) ^ (deg b * deg c) * s (origin 2) ![b, c] := by
          simp only [reindex]
          rw [show origin 2 ∘ ⇑(Equiv.swap (0 : Fin 2) 1) = origin 2 from Subsingleton.elim _ _,
            show (![c, b] : Fin 2 → Fin N) ∘ ⇑(Equiv.swap (0 : Fin 2) 1) = ![b, c] by
              funext i; fin_cases i <;> rfl]
          simp [koszulSign, Fin.prod_univ_two]
        rw [hr, hskew c b, mul_comm (deg c)]
        rcases Int.even_or_odd (deg b * deg c) with he | ho
        · simp [he.neg_one_zpow]
        · simp [ho.neg_one_zpow]
    · simp [pairingFunctional, applyFirst, linearBracket_eq_zero A hk]

/-- A field with quadratic action and its antifield. -/
def oneScalar (q : ℝ) : LInfinityTheory 0 Pt :=
  linearTheory ![0, 1] !![(0 : ℝ), 1; -1, 0] !![(0 : ℝ), -1; -1, 0] !![0, 0; q, 0]
    (fun a b h => by fin_cases a <;> fin_cases b <;> simp at h ⊢)
    (fun a b => by fin_cases a <;> fin_cases b <;> simp)
    (fun a c => by
      fin_cases a <;> fin_cases c <;>
        simp [Fin.sum_univ_two])
    (fun a c h => by fin_cases a <;> fin_cases c <;> simp at h ⊢)
    (by
      ext a c
      fin_cases a <;> fin_cases c <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two])
    (fun a b => by
      fin_cases a <;> fin_cases b <;>
        simp [Fin.sum_univ_two])

/-- Two scalars of mass one and their antifields. -/
def twoScalars : LInfinityTheory 0 Pt :=
  linearTheory ![0, 0, 1, 1] !![0, 0, 1, 0; 0, 0, 0, 1; -1, 0, 0, 0; 0, -1, 0, 0]
    !![0, 0, -1, 0; 0, 0, 0, -1; -1, 0, 0, 0; 0, -1, 0, 0]
    !![0, 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0; 0, 1, 0, 0]
    (fun a b h => by fin_cases a <;> fin_cases b <;> simp at h ⊢)
    (fun a b => by fin_cases a <;> fin_cases b <;> simp)
    (fun a c => by fin_cases a <;> fin_cases c <;> simp [Fin.sum_univ_four])
    (fun a c h => by fin_cases a <;> fin_cases c <;> simp at h ⊢)
    (by
      ext a c
      fin_cases a <;> fin_cases c <;> simp [Matrix.mul_apply, Fin.sum_univ_four])
    (fun a b => by fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_four])

end

end BVTheory.PointModel
