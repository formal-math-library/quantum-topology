/-
The fundamental class of standard generators under automorphisms that keep the relator.
-/
import Canon.Bridge.Proofs.Casson.Heegaard.MarkingWords
import Canon.Lemmas.LinearAlgebra.SymplecticBasis
import Canon.Lemmas.SU2Rep.FoxSumInvariance
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Change.WordAutomorphism

/-!
# Automorphisms that keep the relator keep the fundamental class

If new generators are conjugates of the images of old ones under an endomorphism of the free group
that fixes the product of the commutators, the Fox sums of all two-cocycles agree: in the central
extension of a cocycle the product of the commutators of any lifts is the same.  So the Goldman
forms agree, and on first homology such an endomorphism has determinant one.

## Main results

* `Bridge.foxSum_eq_of_relatorEquiv`, `Bridge.goldmanForm_eq_of_relatorEquiv`
* `Bridge.det_exponentMatrix_eq_one`
-/

noncomputable section

open Matrix SU2Rep
open Canon.SurfaceWord (orientableWord)

namespace Bridge

variable {g : ℕ} {Γ : Type*} [Group Γ]

/-- The standard word in pairs is the product of the commutators. -/
theorem lift_orientableWord (v : Fin g × Fin 2 → Γ) :
    FreeGroup.lift v (orientableWord g) =
      commutatorProd (fun i => v (i, 0)) (fun i => v (i, 1)) g := by
  rw [commutatorProd, List.take_of_length_le (by simp)]
  simp [orientableWord, map_list_prod, List.map_ofFn, Function.comp_def, commutatorElement_def]

variable {a b a' b' : Fin g → Γ}

/-- Generators that come from others by an endomorphism fixing the relator and a conjugation have
the same Fox sums. -/
theorem foxSum_eq_of_relatorEquiv (f : TwoCocycle Γ) (hR : commutatorProd a b g = 1)
    (s : FreeGroup (Fin g × Fin 2) →* FreeGroup (Fin g × Fin 2))
    (hs : s (orientableWord g) = orientableWord g) (γ : Γ)
    (h : ∀ j, ![a' j.1, b' j.1] j.2 =
      γ * FreeGroup.lift (fun k => ![a k.1, b k.1] k.2) (s (FreeGroup.of j)) * γ⁻¹) :
    foxSum a' b' f.toFun = foxSum a b f.toFun := by
  have hw : orientableWord g = commutatorProd
      (fun i => FreeGroup.of ((i, 0) : Fin g × Fin 2)) (fun i => FreeGroup.of (i, 1)) g := by
    conv_lhs => rw [← FreeGroup.lift_of_apply (orientableWord g)]
    exact lift_orientableWord FreeGroup.of
  rw [hw] at hs
  exact foxSum_eq_of_relatorEndomorphism f hR s hs γ h

/-- So they have the same Goldman form on crossed homomorphisms. -/
theorem goldmanForm_eq_of_relatorEquiv (hR : commutatorProd a b g = 1)
    (s : FreeGroup (Fin g × Fin 2) →* FreeGroup (Fin g × Fin 2))
    (hs : s (orientableWord g) = orientableWord g) (γ : Γ)
    (h : ∀ j, ![a' j.1, b' j.1] j.2 =
      γ * FreeGroup.lift (fun k => ![a k.1, b k.1] k.2) (s (FreeGroup.of j)) * γ⁻¹)
    {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ} {u v : Γ → Matrix (Fin 2) (Fin 2) ℂ}
    (hu : u ∈ cocycles ρ) (hv : v ∈ cocycles ρ) :
    goldmanForm a' b' ρ u v = goldmanForm a b ρ u v :=
  foxSum_eq_of_relatorEquiv (TwoCocycle.ofCupForm ρ hu.2 hv.2) hR s hs γ h

/-- The skew form of pairs. -/
def pairForm (g : ℕ) : Matrix (Fin g × Fin 2) (Fin g × Fin 2) ℝ :=
  Matrix.of fun r t => if r.1 = t.1 then ((t.2 : ℕ) : ℝ) - ((r.2 : ℕ) : ℝ) else 0

/-- Numbered in consecutive pairs it is the standard one. -/
theorem pairForm_submatrix (g : ℕ) :
    (pairForm g).submatrix (pairIdx g) (pairIdx g) = Matrix.pairsMatrix ℝ (2 * g) := by
  ext p q
  obtain ⟨⟨i, c⟩, rfl⟩ := (pairIdx g).symm.surjective p
  obtain ⟨⟨k, d⟩, rfl⟩ := (pairIdx g).symm.surjective q
  simp only [pairForm, submatrix_apply, of_apply, Equiv.apply_symm_apply, pairsMatrix_apply,
    Fin.ext_iff]
  have hp : ∀ (i : Fin g) (c : Fin 2), (((pairIdx g).symm (i, c) : Fin (2 * g)) : ℕ) =
      2 * (i : ℕ) + c := fun i c => by simp [pairIdx]; ring
  rw [hp, hp]
  fin_cases c <;> fin_cases d <;> by_cases hik : (i : ℕ) = k <;> simp [hik] <;>
    first | omega | rw [if_neg (by omega), if_neg (by omega)]

/-- An endomorphism that fixes the relator has determinant one on first homology. -/
theorem det_exponentMatrix_eq_one (s : FreeGroup (Fin g × Fin 2) →* FreeGroup (Fin g × Fin 2))
    (hs : s (orientableWord g) = orientableWord g) :
    (Canon.CassonHeegaard.exponentMatrix fun j => s (FreeGroup.of j)).det = 1 := by
  set E := Canon.CassonHeegaard.exponentMatrix fun j => s (FreeGroup.of j)
  let A := Multiplicative (Fin g × Fin 2 → ℤ)
  let v : Fin g × Fin 2 → A := fun j => Multiplicative.ofAdd (Pi.single j 1)
  let π : Fin g × Fin 2 → A →* Multiplicative ℤ := fun k =>
    AddMonoidHom.toMultiplicative (Pi.evalAddMonoidHom (fun _ : Fin g × Fin 2 => ℤ) k)
  have hvs : ∀ j k, (π k (FreeGroup.lift v (s (FreeGroup.of j)))).toAdd = E j k := fun j k =>
    congrArg Multiplicative.toAdd (DFunLike.congr_fun (FreeGroup.ext_hom
      ((π k).comp (FreeGroup.lift v))
      (FreeGroup.lift fun i => Multiplicative.ofAdd (if i = k then (1 : ℤ) else 0))
      fun i => by simp [π, v, AddMonoidHom.toMultiplicative, Pi.single_apply, eq_comm])
      (s (FreeGroup.of j)))
  have hπ : ∀ k (x : Fin g × Fin 2 → ℤ), (π k (Multiplicative.ofAdd x)).toAdd = x k :=
    fun _ _ => rfl
  set Er := E.map (Int.cast : ℤ → ℝ)
  have hform : ∀ (B : Matrix (Fin g × Fin 2) (Fin g × Fin 2) ℝ) k l,
      (Bᵀ * pairForm g * B) k l =
        ∑ i : Fin g, (B (i, 0) k * B (i, 1) l - B (i, 1) k * B (i, 0) l) := fun B k l => by
    simp only [Matrix.mul_apply, transpose_apply, pairForm, of_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, mul_ite, mul_zero]
    exact Finset.sum_congr rfl fun i _ => by simp; ring
  have hkey : Erᵀ * pairForm g * Er = pairForm g := by
    ext k l
    have e := foxSum_eq_of_relatorEquiv (TwoCocycle.cup (π k) (π l))
      (a := fun i => v (i, 0)) (b := fun i => v (i, 1))
      (a' := fun i => FreeGroup.lift v (s (FreeGroup.of (i, 0))))
      (b' := fun i => FreeGroup.lift v (s (FreeGroup.of (i, 1))))
      (commutatorProd_eq_one_of_commute _ _ (fun _ => mul_comm _ _) g) s hs 1 (fun j => by
        have hv : (fun k : Fin g × Fin 2 => ![v (k.1, 0), v (k.1, 1)] k.2) = v :=
          funext fun ⟨i, c⟩ => by fin_cases c <;> rfl
        rw [hv, one_mul, inv_one, mul_one]
        obtain ⟨i, c⟩ := j
        fin_cases c <;> rfl)
    rw [foxSum_cup, foxSum_cup] at e
    simp only [hvs] at e
    have h1 := hform 1 k l
    rw [transpose_one, one_mul, mul_one] at h1
    rw [hform, h1]
    refine e.trans (Finset.sum_congr rfl fun i _ => ?_)
    simp only [v, hπ, Pi.single_apply, Matrix.one_apply]
    simp [eq_comm]
  have hn : Even (2 * g) := even_two_mul g
  set P := Er.submatrix (pairIdx g) (pairIdx g)
  have hP : Pᵀ * Matrix.pairsMatrix ℝ (2 * g) * P = Matrix.pairsMatrix ℝ (2 * g) := by
    rw [← pairForm_submatrix, transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, hkey]
  have hd := congrArg Matrix.pairSum hP
  rw [Matrix.pairSum_transpose_mul_mul hn, det_submatrix_equiv_self] at hd
  have hd1 : Er.det = 1 :=
    mul_right_cancel₀ (Matrix.pairSum_pairsMatrix_pos hn).ne' (hd.trans (one_mul _).symm)
  have hcast : (E.det : ℝ) = Er.det := RingHom.map_det (Int.castRingHom ℝ) _
  exact_mod_cast hcast.trans hd1

end Bridge
