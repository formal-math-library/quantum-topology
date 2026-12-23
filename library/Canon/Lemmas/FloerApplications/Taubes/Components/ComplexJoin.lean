/-
Complex borders joined to complex borders.
-/
import Canon.Lemmas.FloerApplications.Signs.Product.Order
import Canon.Lemmas.FloerApplications.Taubes.ComplexFramingSign

/-!
# Joined complex borders

The real border of a complex border followed by that of another one is, up to the names of its
places, the real border of the two complex borders joined.

## Main results

* `FarFloer.Taubes.isReordered_joinComplex`: the comparison.
-/

open SingularInstanton FarFloer.Signs

noncomputable section

namespace FarFloer.Taubes

variable {U T : Type*} (JT : T → T) {k l k' l' : ℕ} (ψ : Fin k → T) (Q : U → Fin l → ℂ)
  (M : Matrix (Fin l) (Fin k) ℂ) (ψ' : Fin k' → T) (Q' : U → Fin l' → ℂ)
  (M' : Matrix (Fin l') (Fin k') ℂ)

/-- The real border of two complex borders joined. -/
def joinComplex : Border U T :=
  Border.ofComplex JT (k + k') (l + l') (Fin.append ψ ψ') (fun u => Fin.append (Q u) (Q' u))
    (Matrix.of fun i j => Fin.addCases (fun i₁ => Fin.addCases (M i₁) 0 j)
      (fun i₂ => Fin.addCases 0 (M' i₂) j) i)

/-- It is the first real border followed by the second, up to the names of the places. -/
theorem isReordered_joinComplex : IsReordered (joinComplex JT ψ Q M ψ' Q' M')
    ((Border.ofComplex JT k l ψ Q M).append (Border.ofComplex JT k' l' ψ' Q' M')) 1 := by
  have e1 : ∀ {m m' : ℕ} (a : Fin m) (x : Fin 2), finCongr (add_mul m m' 2)
      (part (Fin.castAdd m' a) x) = Fin.castAdd (m' * 2) (part a x) := fun a x => Fin.ext rfl
  have e2 : ∀ {m m' : ℕ} (a : Fin m') (x : Fin 2), finCongr (add_mul m m' 2)
      (part (Fin.natAdd m a) x) = Fin.natAdd (m * 2) (part a x) := fun {m} _ a x => Fin.ext (by
    show (x : ℕ) + 2 * (m + a) = m * 2 + (x + 2 * a)
    ring)
  refine ⟨finCongr (add_mul k k' 2), finCongr (add_mul l l' 2), fun j => ?_, fun u i => ?_,
    fun i j => ?_, ?_⟩
  · obtain ⟨a, x, rfl⟩ : ∃ a x, j = part a x := ⟨_, _, (part_divNat_modNat j).symm⟩
    show (if ((part a x).modNat : ℕ) = 0 then Fin.append ψ ψ' (part a x).divNat
        else JT (Fin.append ψ ψ' (part a x).divNat)) =
      Fin.append (fun j : Fin (k * 2) => if (j.modNat : ℕ) = 0 then ψ j.divNat else JT (ψ j.divNat))
        (fun j : Fin (k' * 2) => if (j.modNat : ℕ) = 0 then ψ' j.divNat else JT (ψ' j.divNat))
        (finCongr (add_mul k k' 2) (part a x))
    induction a using Fin.addCases <;>
      simp only [e1, e2, Fin.append_left, Fin.append_right, modNat_part, divNat_part]
  · obtain ⟨a, x, rfl⟩ : ∃ a x, i = part a x := ⟨_, _, (part_divNat_modNat i).symm⟩
    show (if ((part a x).modNat : ℕ) = 0 then (Fin.append (Q u) (Q' u) (part a x).divNat).re
        else (Fin.append (Q u) (Q' u) (part a x).divNat).im) =
      Fin.append (fun i : Fin (l * 2) => if (i.modNat : ℕ) = 0 then (Q u i.divNat).re
          else (Q u i.divNat).im)
        (fun i : Fin (l' * 2) => if (i.modNat : ℕ) = 0 then (Q' u i.divNat).re
          else (Q' u i.divNat).im) (finCongr (add_mul l l' 2) (part a x))
    induction a using Fin.addCases <;>
      simp only [e1, e2, Fin.append_left, Fin.append_right, modNat_part, divNat_part]
  · obtain ⟨a, x, rfl⟩ : ∃ a x, i = part a x := ⟨_, _, (part_divNat_modNat i).symm⟩
    obtain ⟨b, y, rfl⟩ : ∃ b y, j = part b y := ⟨_, _, (part_divNat_modNat j).symm⟩
    let N : Matrix (Fin (l + l')) (Fin (k + k')) ℂ := Matrix.of fun i j =>
      Fin.addCases (fun i₁ => Fin.addCases (M i₁) 0 j) (fun i₂ => Fin.addCases 0 (M' i₂) j) i
    let R : ∀ {m n : ℕ}, Matrix (Fin n) (Fin m) ℂ → Matrix (Fin (n * 2)) (Fin (m * 2)) ℝ :=
      fun A => Matrix.of fun i j =>
        if (i.modNat : ℕ) = (j.modNat : ℕ) then (A i.divNat j.divNat).re
        else if (i.modNat : ℕ) = 0 then -(A i.divNat j.divNat).im else (A i.divNat j.divNat).im
    show R N (part a x) (part b y) = Fin.addCases (motive := fun _ => ℝ)
      (fun i₁ : Fin (l * 2) => Fin.addCases (motive := fun _ => ℝ) (R M i₁)
        (0 : Fin (k' * 2) → ℝ) (finCongr (add_mul k k' 2) (part b y)))
      (fun i₂ => Fin.addCases (motive := fun _ => ℝ) (0 : Fin (k * 2) → ℝ) (R M' i₂)
        (finCongr (add_mul k k' 2) (part b y))) (finCongr (add_mul l l' 2) (part a x))
    induction a using Fin.addCases <;> induction b using Fin.addCases <;>
      simp only [e1, e2, R, N, Matrix.of_apply, modNat_part, divNat_part, Fin.addCases_left,
        Fin.addCases_right, Pi.zero_apply, Complex.zero_re, Complex.zero_im, neg_zero, ite_self]
  · exact (congrArg₂ (· * ·) (placeSign_finCongr _) (placeSign_finCongr _)).trans (one_mul 1)

end FarFloer.Taubes

end
