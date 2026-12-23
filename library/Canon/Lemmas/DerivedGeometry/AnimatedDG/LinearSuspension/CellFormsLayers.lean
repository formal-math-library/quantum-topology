import Canon.DerivedGeometry.DG.Comparison
import Canon.Lemmas.Algebra.PolynomialDiffOperator
import Canon.Lemmas.DerivedGeometry.AnimatedDG.LinearSuspension.CellCoordinates
import Canon.Lemmas.DerivedGeometry.AnimatedDG.LinearSuspension.CellPolynomials

/-!
# The top coefficient of a product of cells in the forms

A map `φ` from a simplicial algebra `A` to the cycles of `R ⊗ Ω(Δ^•)` pairs the homogeneous
polynomials of degree `w` in the cells of `Δⁿ` over `A` with the cycles of degree `-nw`: a product
of cells goes to the product of their classes and the image of the coefficient. For odd `n` and
`w ≥ 2` this pairing vanishes on the symmetric tensors, since classes of odd degree anticommute.

* `DerivedGeometry.cellPairing`, `DerivedGeometry.isMooreEquivalence_cellPairing`.
* `DerivedGeometry.cellPairing_cellSection_eq_zero`: the vanishing.
* `DerivedGeometry.CellCoordinates.coeffForms_cell_mul`: the coefficients of a product with a cell.
-/

universe u

open CategoryTheory Simplicial Opposite MvPolynomial
open DerivedGeometry.simplexCells DerivedGeometry.CellCoordinates

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k}
  {A : SimplicialObject (CommAlgCat.{u} k)} {n : ℕ}

variable (R) in
/-- The cycles of degree zero, as the cycles of a degree that is zero. -/
def cyclesOfDegreeZero {e : ℤ} (he : e = 0) :
    additiveGroups (cycleAlgebra R) ⟶ cyclesObj (formsComplex R) e where
  app d := AddCommGrpCat.ofHom (AddMonoidHom.mk'
    (fun z : (cycleAlgebra R).obj d => ⟨⟨z.1, by rw [he]; exact z.2.1⟩,
      AddSubgroup.mem_iInf.2 (mem_cycles_formsComplex z.2.2)⟩)
    fun _ _ => rfl)
  naturality _ _ _ := rfl

theorem bijective_cyclesOfDegreeZero {e : ℤ} (he : e = 0) (d : SimplexCategoryᵒᵖ) :
    Function.Bijective ((cyclesOfDegreeZero R he).app d) := by
  subst he
  refine ⟨fun a b h => ?_, fun z => ?_⟩
  · exact Subtype.ext (congrArg (fun z : (cyclesObj (formsComplex R) 0).obj d => z.1.1) h)
  · exact ⟨⟨z.1.1, z.1.2, d_val_cycle z⟩, rfl⟩

variable (φ : A ⟶ cycleAlgebra R) (n)

/-- The products of classes of cells and images of coefficients. -/
def cellPairing (w : ℕ) : cellPowers A n w ⟶ cyclesObj (formsComplex R) (-((n * w : ℕ) : ℤ)) :=
  match w with
  | 0 => Functor.whiskerRight φ (additiveGroupFunctor k) ≫ cyclesOfDegreeZero R (by simp)
  | w + 1 => classPairing (cellPairing w) n (by push_cast; ring)

/-- The value of the pairing, as a form. -/
abbrev pairingForm (w : ℕ) (d : SimplexCategoryᵒᵖ) :
    (cellPowers A n w).obj d →+ (Level R d).obj.carrier :=
  cycleElement (cellPairing n φ w) d

variable {n φ}

theorem pairingForm_cell {w : ℕ} {d : SimplexCategoryᵒᵖ} (θ : d.unop ⟶ ⦋n⦌)
    (z : (cellPowers A n w).obj d) :
    pairingForm n φ (w + 1) d (cell θ z) =
      ((tensorForms R).map θ.op).hom.toAlgHom (simplexClass R n) * pairingForm n φ w d z :=
  classPairing_cell (cellPairing n φ w) _ θ z

/-- The pairing is a Moore equivalence when the map of coefficients is one. -/
theorem isMooreEquivalence_cellPairing [Algebra ℚ k]
    (hR : ∀ p : ℤ, p < 0 → ∀ a ∈ R.obj.deg p, R.obj.d a = 0 →
      ∃ b ∈ R.obj.deg (p + 1), R.obj.d b = a)
    (hφ : IsMooreEquivalence (Functor.whiskerRight φ (additiveGroupFunctor k))) (w : ℕ) :
    IsMooreEquivalence (cellPairing n φ w) := by
  induction w with
  | zero => exact hφ.comp (.of_bijective (bijective_cyclesOfDegreeZero _))
  | succ w ih =>
    exact isMooreEquivalence_classPairing ih (neg_nonpos.2 (Int.natCast_nonneg _)) hR n _

/-- A sum of anticommuting terms over pairs vanishes. -/
theorem sum_sum_eq_zero_of_anti {S : Type*} [AddCommGroup S] [Module k S] [Algebra ℚ k] {ι : Type*}
    (s : Finset ι) (f : ι → ι → S) (hf : ∀ a b, f a b = -f b a) :
    ∑ a ∈ s, ∑ b ∈ s, f a b = 0 := by
  set T := ∑ a ∈ s, ∑ b ∈ s, f a b
  have h : T = -T := by
    conv_lhs => rw [show T = ∑ a ∈ s, ∑ b ∈ s, f a b from rfl, Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => hf a b
  have h2 : ((1 + 1 : ℕ) : k) • T = 0 := by
    rw [Nat.cast_smul_eq_nsmul, two_nsmul]
    nth_rw 1 [h]
    exact neg_add_cancel T
  rw [← one_smul k T, ← succ_mul_invSucc (k := k) 1, mul_comm, mul_smul, h2, smul_zero]

/-- Classes of odd degree anticommute, so the pairing kills the symmetric tensors of two or more
cells of an odd dimension. -/
theorem cellPairing_cellSection_eq_zero [Algebra ℚ k] {d : SimplexCategoryᵒᵖ} {w : ℕ}
    (h : ¬(Odd n → w ≤ 1)) (P : CellPolynomial A n d) :
    pairingForm n φ w d (cellSection A n w d P) = 0 :=
  match w, h, P with
  | 0, h, _ => absurd (fun _ => Nat.zero_le 1) h
  | 1, h, _ => absurd (fun _ => le_rfl) h
  | w + 3, h, P => by
    classical
    let _ := Fintype.ofFinite (CellIndex n d)
    rw [cellSection_succ]
    refine (map_sum (pairingForm n φ (w + 3) d) _ _).trans (Finset.sum_eq_zero fun θ _ => ?_)
    rw [pairingForm_cell, cellPairing_cellSection_eq_zero (w := w + 2)
      (fun h' => h fun ho => absurd (h' ho) (by omega)), mul_zero]
  | 2, h, P => by
    have ho : Odd n := Classical.not_not.1 fun h' => h fun ho => absurd ho h'
    let _ := Fintype.ofFinite (CellIndex n d)
    let ω (θ : CellIndex n d) : (Level R d).obj.carrier :=
      ((tensorForms R).map θ.1.op).hom.toAlgHom (simplexClass R n)
    let q (θ ψ : CellIndex n d) : CellPolynomial A n d :=
      C (algebraMap k (A.obj d) (invSucc k 0)) *
        (C (algebraMap k (A.obj d) (invSucc k 1)) * pderiv ψ (pderiv θ P))
    let a (θ ψ : CellIndex n d) : (Level R d).obj.carrier :=
      pairingForm n φ 0 d (cellSection A n 0 d (q θ ψ))
    have key : pairingForm n φ 2 d (cellSection A n 2 d P) =
        ∑ θ, ∑ ψ, ω θ * (ω ψ * a θ ψ) := by
      rw [cellSection_succ]
      refine (map_sum (pairingForm n φ 2 d) _ _).trans (Finset.sum_congr rfl fun θ _ => ?_)
      rw [pairingForm_cell, cellSection_succ]
      refine (congrArg _ (map_sum (pairingForm n φ 1 d) _ _)).trans
        ((Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl fun ψ _ => ?_))
      rw [pairingForm_cell, pderiv_C_mul]
    rw [key]
    refine sum_sum_eq_zero_of_anti (k := k) Finset.univ _ fun θ ψ => ?_
    have hω : ∀ θ, ω θ ∈ (Level R d).obj.deg (-(n : ℤ)) := fun θ =>
      ((tensorForms R).map θ.1.op).hom.map_mem (simplexClass_mem n)
    have ha : a θ ψ = a ψ θ := by
      simp only [a, q, pderiv_pderiv_swap ψ θ P]
    have hn : ((-(n : ℤ)) * -(n : ℤ)).negOnePow = -1 := by
      rw [neg_mul_neg, Int.negOnePow_odd]
      exact_mod_cast ho.mul ho
    rw [ha, ← mul_assoc, ← mul_assoc, mul_eq_negOnePow_smul (hω θ) (hω ψ), hn]
    simp

namespace CellCoordinates

variable {R' : CommDGAlgCat.{u} k} {i : R ⟶ R'} (c : CellCoordinates i n) {d : SimplexCategoryᵒᵖ}

theorem coeffForms_eq_zero_of_not_le {r : ℕ} (hr : ¬(Odd n → r ≤ 1))
    (z : (Level R' d).obj.carrier) : c.coeffForms r d z = 0 := by
  obtain ⟨N, -, hz⟩ := c.exists_expansion_forms z
  rw [hz, map_sum]
  exact Finset.sum_eq_zero fun s _ => by
    rw [c.coeffForms_genForms_pow_mul, if_neg fun h => hr h.2]

/-- The coefficients of the product of a power with a cell, from the exponent of the power on. -/
theorem coeffForms_cell_mul {a b : (Level R d).obj.carrier}
    (ha : a ∈ (Level R d).obj.deg (-(n : ℤ))) (hb : b ∈ (Level R d).obj.deg 0) {r s : ℕ}
    (hrs : r < s) (u : (Level R d).obj.carrier) :
    c.coeffForms s d ((c.genForms d * mapForms i d a + mapForms i d b) *
        (c.genForms d ^ r * mapForms i d u)) =
      if s = r + 1 ∧ (Odd n → s ≤ 1) then a * u else 0 := by
  let σ : ℤ := ((-(n : ℤ) * ((n : ℤ) * r)).negOnePow : ℤ)
  have h₁ : c.genForms d * mapForms i d a * (c.genForms d ^ r * mapForms i d u) =
      σ • (c.genForms d ^ (r + 1) * mapForms i d (a * u)) := by
    rw [mul_assoc, ← mul_assoc (mapForms i d a), mul_eq_negOnePow_smul
      (((tensorFormsHom i).app d).hom.map_mem ha) (c.genForms_pow_mem d r), smul_mul_assoc,
      mul_smul_comm]
    simp only [σ, map_mul, pow_succ', mul_assoc]
  have h₂ : mapForms i d b * (c.genForms d ^ r * mapForms i d u) =
      c.genForms d ^ r * mapForms i d (b * u) := by
    rw [← mul_assoc, mul_eq_negOnePow_smul (((tensorFormsHom i).app d).hom.map_mem hb)
      (c.genForms_pow_mem d r), zero_mul, Int.negOnePow_zero, Units.val_one, one_smul, map_mul,
      mul_assoc]
  rw [add_mul, h₁, h₂, map_add, map_zsmul, c.coeffForms_genForms_pow_mul,
    c.coeffForms_genForms_pow_mul, if_neg fun h : s = r ∧ _ => absurd h.1 (by omega), add_zero]
  split_ifs with h
  · have hσ : σ = 1 := by
      obtain ⟨rfl, h⟩ := h
      rcases Nat.even_or_odd n with he | ho
      · simp only [σ]
        rw [Int.negOnePow_even _ (((Int.even_coe_nat n).2 he).neg.mul_right _), Units.val_one]
      · obtain rfl : r = 0 := by have := h ho; omega
        simp [σ]
    rw [hσ, one_smul]
  · rw [smul_zero]

end CellCoordinates

end DerivedGeometry

end
