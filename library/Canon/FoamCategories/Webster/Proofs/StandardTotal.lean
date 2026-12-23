/-
Dimensions without grading of the diagrams between two triples.
-/
import Canon.FoamCategories.Webster.Proofs.StandardMiddle
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Dimensions of the diagrams between two triples

The graded dimensions at `q = 1` are dimensions.  At `q = 1` the sum over the splittings of two
words into blocks factors over the choices at the last red strands of both words, with no degree.

## Main definitions

* `FloerLinks.Webster.between`: the diagrams between two triples.
* `FloerLinks.Webster.totalHom`: the value of a Laurent polynomial at one.

## Main statements

* `FloerLinks.Webster.totalHom_gdim_le`: the graded dimension at one is at most the dimension.
* `FloerLinks.Webster.totalHom_layerCount_cut`: the factorisation at `q = 1`.
-/

noncomputable section

namespace FloerLinks.Webster

open Canon Canon.Stendhal
open Canon.TensorProductAlgebra (corner gdim)
open LaurentPolynomial (T)
open scoped Classical

universe u v

variable {I : Type u} {D : CartanDatum I} {k : Type v} [Field k] (P : KLRParameters D k)

/-- The value of a Laurent polynomial at one. -/
def totalHom : LaurentPolynomial ℤ →+* ℤ := LaurentPolynomial.eval₂ (RingHom.id ℤ) 1

/-- A power of the variable has the value one. -/
@[simp]
theorem totalHom_T (n : ℤ) : totalHom (T n) = 1 := by
  simp [totalHom]

/-- The value at one is the sum of the coefficients. -/
theorem totalHom_eq_sum (p : LaurentPolynomial ℤ) :
    totalHom p = p.coeff.sum fun _ a => a := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq, AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index] <;> simp
  | C_mul_T n a =>
    rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
      Finsupp.sum_single_index rfl, LaurentPolynomial.single_eq_C_mul_T]
    simp [totalHom]

variable {ℓ : ℕ} (lam : Fin ℓ → I → ℕ) {ν : I →₀ ℕ}

/-- The diagrams between two triples. -/
def between (t z : Triple ν ℓ) : Submodule k (TensorProductAlgebra P lam ν) :=
  LinearMap.range ((LinearMap.mulRight k (TensorProductAlgebra.e P lam z)).comp
    (LinearMap.mulLeft k (TensorProductAlgebra.e P lam t)))

/-- Products through the two vertical strands lie between them. -/
theorem mul_mem_between (t z : Triple ν ℓ) (y : TensorProductAlgebra P lam ν) :
    TensorProductAlgebra.e P lam t * y * TensorProductAlgebra.e P lam z ∈ between P lam t z :=
  ⟨y, rfl⟩

/-- What lies between two triples is fixed by their vertical strands. -/
theorem fixed_of_mem_between {t z : Triple ν ℓ} {x : TensorProductAlgebra P lam ν}
    (hx : x ∈ between P lam t z) :
    TensorProductAlgebra.e P lam t * x = x ∧ x * TensorProductAlgebra.e P lam z = x := by
  obtain ⟨y, rfl⟩ := hx
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
  exact ⟨by rw [← mul_assoc, ← mul_assoc, TensorProductAlgebra.e_mul_self],
    by rw [mul_assoc, TensorProductAlgebra.e_mul_self]⟩

/-- The graded pieces between two triples lie between them. -/
theorem corner_le_between (t z : Triple ν ℓ) (i : ℤ) :
    corner P lam t z i ≤ between P lam t z := fun x hx => by
  rw [← hx.2.2, ← hx.2.1]
  exact mul_mem_between P lam t z x

/-- The dimension of a sum of finitely many spaces is at most the sum of their dimensions. -/
theorem finrank_finset_sup_le {ι V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]
    (s : Finset ι) (M : ι → Submodule k V) :
    Module.finrank k (s.sup M : Submodule k V) ≤ ∑ i ∈ s, Module.finrank k (M i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    have := Submodule.finrank_sup_add_finrank_inf_eq (M i) (s.sup M)
    omega

/-- **The graded dimension at one is at most the dimension.** -/
theorem totalHom_gdim_le (t z : Triple ν ℓ) :
    totalHom (gdim P lam t z) ≤ Module.finrank k (between P lam t z) := by
  set S := (gdim P lam t z).coeff.support
  rw [totalHom_eq_sum, Finsupp.sum,
    Finset.sum_congr rfl fun i _ => TensorProductAlgebra.coeff_gdim P lam t z i]
  rw [← Nat.cast_sum, Nat.cast_le]
  have hind : iSupIndep fun i : ℤ => corner P lam t z i :=
    (Stendhal.isInternal_quotient_degreePiece P lam ν).submodule_iSupIndep.mono
      fun i x hx => hx.1
  calc ∑ i ∈ S, Module.finrank k (corner P lam t z i)
      = Module.finrank k (S.sup fun i => corner P lam t z i : Submodule k _) := by
        induction S using Finset.induction_on with
        | empty => rw [Finset.sum_empty, Finset.sup_empty, finrank_bot]
        | insert i s hi ih =>
          have hdis : Disjoint (corner P lam t z i) (s.sup fun i => corner P lam t z i) := by
            refine (hind i).mono_right (Finset.sup_le fun j hj => ?_)
            exact le_iSup₂_of_le j (fun h => hi (h ▸ hj)) le_rfl
          have := Submodule.finrank_sup_add_finrank_inf_eq (corner P lam t z i)
            (s.sup fun i => corner P lam t z i)
          rw [disjoint_iff.1 hdis, finrank_bot] at this
          rw [Finset.sup_insert, Finset.sum_insert hi, ih]
          omega
    _ ≤ _ := Submodule.finrank_mono (Finset.sup_le fun i _ => corner_le_between P lam t z i)

variable {P}

/-- A splitting sum of a combination of test functions. -/
theorem splitSum_sum_mul {ι : Type*} {d : I → ℤ} {a : I → I → ℤ} {L : ℕ → I → ℤ}
    (l : List (Option I)) (cs : List ι) (g : ι → LaurentPolynomial ℤ)
    (G : ι → List (List I) → LaurentPolynomial ℤ) :
    splitSum d a L l (fun X => (cs.map fun c => g c * G c X).sum) =
      (cs.map fun c => g c * splitSum d a L l (G c)).sum := by
  have h : (fun X => (cs.map fun c => g c * G c X).sum) = (cs.map fun c => g c • G c).sum := by
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      funext X
      simp [← ih]
  rw [h, map_list_sum, List.map_map]
  simp [Function.comp_def]

/-- **The count at `q = 1` factors over the choices at the last red strands.** -/
theorem totalHom_layerCount_cut (L : ℕ → I → ℕ) {A A' : Type*} [Monoid A] [Monoid A']
    (word : ℕ → ℕ → A) (word' : ℕ → ℕ → A') {w₁ z₁ : List (Option I)} {ws zs : List I}
    (hw : w₁.countP Option.isNone = ℓ) (hz : z₁.countP Option.isNone = ℓ) :
    totalHom (layerCount P L (w₁ ++ none :: ws.reverse.map some)
        (z₁ ++ none :: zs.reverse.map some)) =
      ((cutChoices (symmetriser D) D.a (fun i => (L ℓ i : ℤ)) word' w₁.length ws).map fun c' =>
        ((cutChoices (symmetriser D) D.a (fun i => (L ℓ i : ℤ)) word z₁.length zs).map fun c =>
          totalHom (blockDim P (L ℓ) c'.sel c.sel *
            layerCount P L (w₁ ++ c'.unsel.map some) (z₁ ++ c.unsel.map some))).sum).sum := by
  rw [layerCount, splitSum_cut (word := word') (P₀ := w₁.length) w₁ ws, map_list_sum,
    List.map_map, hw]
  refine congrArg List.sum (List.map_congr_left fun c' _ => ?_)
  simp only [Function.comp_apply, map_mul, totalHom_T, one_mul]
  have hcount : (w₁ ++ c'.unsel.map some).countP Option.isNone = ℓ := by
    rw [List.countP_append, hw, List.countP_map]
    simp
  rw [splitSum_congr (w₁ ++ c'.unsel.map some) (G := fun X =>
    ((cutChoices (symmetriser D) D.a (fun i => (L ℓ i : ℤ)) word z₁.length zs).map fun c =>
      (T c.deg * blockDim P (L ℓ) c'.sel c.sel) *
        splitSum (symmetriser D) D.a (fun m i => (L m i : ℤ)) (z₁ ++ c.unsel.map some)
          (blocksDim P L X)).sum) fun X hX _ => ?_, splitSum_sum_mul, map_list_sum, List.map_map]
  · refine congrArg List.sum (List.map_congr_left fun c _ => ?_)
    simp only [Function.comp_apply, map_mul, totalHom_T, one_mul]
    rfl
  · rw [splitSum_cut (word := word) (P₀ := z₁.length) z₁ zs, hz]
    refine congrArg List.sum (List.map_congr_left fun c _ => ?_)
    rw [show (fun Y => blocksDim P L (c'.sel :: X) (c.sel :: Y)) =
      blockDim P (L ℓ) c'.sel c.sel • blocksDim P L X from funext fun Y => by
        rw [blocksDim, hX.trans hcount]
        rfl, map_smul, smul_eq_mul, mul_assoc]

end FloerLinks.Webster

end
