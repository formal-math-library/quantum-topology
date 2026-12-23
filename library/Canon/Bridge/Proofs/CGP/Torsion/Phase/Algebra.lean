/-
The two forms of the quadratic function of a charge on a surgery presentation.
-/
import Canon.CGP.QuadraticLinking
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SurgeryQuadratic

/-!
# The quadratic function of a charge in the two parts of the library

`CGP.IsQuadraticLinkingValue.discriminantFunction` takes the Chern vector of the conjugate
structure and coordinates `β` with values in `ℂ/ℤ`; `Canon.surgeryQuadratic` takes the Chern
vector of the structure itself and lifts `a = 2 β` with values in `ℂ/2ℤ`.  For a charge `k` of
the structure the conjugate one has the charge `2 - k`, up to twice the range of the linking
matrix, and then the two functions agree modulo one.

## Main results

* `Canon.surgeryQuadratic_add_mulVec`: changing the charge by twice the range of the matrix.
* `CGP.IsQuadraticLinkingValue.coe_discriminantFunction_conj`: the two functions agree.
-/

noncomputable section

open Matrix

namespace Canon

variable {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ} {a : Fin n → ℂ}

/-- A charge changed by twice the image of the matrix gives the same quadratic function modulo
one, when the matrix carries the lifts into the even integers. -/
theorem surgeryQuadratic_add_mulVec (hB : B.IsSymm) (k : Fin n → ℤ)
    (ha : ∀ i, ∃ l : ℤ, ∑ j, (B i j : ℂ) * a j = 2 * l) (d : Fin n → ℤ) :
    (QuotientAddGroup.mk (surgeryQuadratic B
        (chernVectorOfCharge B fun i => k i + 2 * (B *ᵥ d) i) a) :
        ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) =
      QuotientAddGroup.mk (surgeryQuadratic B (chernVectorOfCharge B k) a) := by
  choose l hl using ha
  have h : ∑ i, a i * (((B *ᵥ d) i : ℤ) : ℂ) = 2 * ((∑ j, d j * l j : ℤ) : ℂ) := by
    simp only [mulVec, dotProduct]
    push_cast
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    calc ∑ i, a i * ((B i j : ℂ) * (d j : ℂ))
        = (d j : ℂ) * ∑ i, (B j i : ℂ) * a i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [hB.apply i j]; ring
      _ = _ := by rw [hl j]; ring
  rw [QuotientAddGroup.eq, surgeryQuadratic_eq, surgeryQuadratic_eq]
  refine AddSubgroup.mem_zmultiples_iff.2 ⟨-(∑ j, d j * l j), ?_⟩
  have hs : ∑ i, a i * (chernVectorOfCharge B (fun i => k i + 2 * (B *ᵥ d) i) i : ℂ) =
      ∑ i, a i * (chernVectorOfCharge B k i : ℂ) -
        2 * ∑ i, a i * (((B *ᵥ d) i : ℤ) : ℂ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [chernVectorOfCharge]; push_cast; ring
  rw [hs, h, zsmul_eq_mul, mul_one]
  push_cast
  ring

end Canon

namespace CGP.IsQuadraticLinkingValue

open Canon

variable {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ} {a : Fin n → ℂ}

/-- The discriminant function of the negative of a vector at half the lifts. -/
theorem discriminantFunction_neg_half (B : Matrix (Fin n) (Fin n) ℤ) (s : Fin n → ℤ)
    (a : Fin n → ℂ) :
    discriminantFunction B (fun i => -s i) (fun i => a i / 2) = surgeryQuadratic B s a := by
  rw [discriminantFunction, surgeryQuadratic, Finset.sum_congr rfl fun (j : Fin n) _ =>
    show ((-s j : ℤ) : ℂ) * (a j / 2) = -(a j / 2 * (s j : ℂ)) by push_cast; ring,
    Finset.sum_neg_distrib]
  ring

/-- With the charge `2 - k` and twice the image of the matrix for the conjugate structure, the
discriminant function at half the lifts is the quadratic function of the charge `k`, modulo
one. -/
theorem coe_discriminantFunction_conj (hB : B.IsSymm) {k k' c d : Fin n → ℤ}
    (ha : ∀ i, ∃ l : ℤ, ∑ j, (B i j : ℂ) * a j = 2 * l)
    (hk' : ∀ i, k' i = 2 - k i + 2 * (B *ᵥ d) i) (hc : ∀ i, k' i = 1 - c i + ∑ j, B j i) :
    (QuotientAddGroup.mk (discriminantFunction B c fun i => a i / 2) :
        ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) =
      QuotientAddGroup.mk (surgeryQuadratic B (chernVectorOfCharge B k) a) := by
  have hsum : ∀ i, (B *ᵥ fun _ => (1 : ℤ)) i = ∑ j, B j i := fun i => by
    simp only [mulVec, dotProduct, mul_one]
    exact Finset.sum_congr rfl fun j _ => by rw [hB.apply]
  have e : c = fun i =>
      -chernVectorOfCharge B (fun i => k i + 2 * (B *ᵥ fun j => 1 - d j) i) i := by
    funext i
    have h1 : (B *ᵥ fun j => 1 - d j) i = ∑ j, B j i - (B *ᵥ d) i := by
      rw [show (fun j => 1 - d j) = (fun _ => (1 : ℤ)) - d from rfl, mulVec_sub, Pi.sub_apply,
        hsum]
    have h2 : ∑ j, B i j = ∑ j, B j i := Finset.sum_congr rfl fun j _ => hB.apply j i
    simp only [chernVectorOfCharge]
    have := hc i
    rw [hk' i] at this
    rw [h1, h2]
    linarith
  rw [e, discriminantFunction_neg_half, surgeryQuadratic_add_mulVec hB k ha]

end CGP.IsQuadraticLinkingValue

end
