import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.FiltrationProduct
import Canon.Lemmas.ClassicalLanglands.LineModule.Chart

/-!
# Graded modules over the symbols of a chart
-/

noncomputable section

open MvPolynomial

namespace DifferentialFrame

variable {R D E : Type*} [CommRing R] [Ring D] [Ring E] {n : ℕ}

/-- The symbols on the product with a line as an algebra over those of the base. -/
local instance lineAlgebra :
    Algebra (MvPolynomial (Fin n) R) (MvPolynomial (Fin (n + 1)) (Polynomial R)) :=
  (lineSymbol R n).toAlgebra

theorem adjoin_lineSymbol : Algebra.adjoin (MvPolynomial (Fin n) R)
    {(C Polynomial.X : MvPolynomial (Fin (n + 1)) (Polynomial R)), X (Fin.last n)} = ⊤ := by
  rw [eq_top_iff]
  rintro s -
  induction s using MvPolynomial.induction_on with
  | C f =>
    induction f using Polynomial.induction_on with
    | C r =>
      rw [show (C (Polynomial.C r) : MvPolynomial (Fin (n + 1)) (Polynomial R)) =
        algebraMap (MvPolynomial (Fin n) R) _ (C r) by
          simp [RingHom.algebraMap_toAlgebra, lineSymbol]]
      exact Subalgebra.algebraMap_mem _ _
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial m r hp =>
      rw [pow_succ, ← mul_assoc, map_mul]
      exact mul_mem hp (Algebra.subset_adjoin (Set.mem_insert _ _))
  | add p q hp hq => exact add_mem hp hq
  | mul_X p i hp =>
    refine mul_mem hp (Fin.lastCases ?_ (fun i => ?_) i)
    · exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)
    · rw [show (X i.castSucc : MvPolynomial (Fin (n + 1)) (Polynomial R)) =
        algebraMap (MvPolynomial (Fin n) R) _ (X i) by
          simp [RingHom.algebraMap_toAlgebra, lineSymbol]]
      exact Subalgebra.algebraMap_mem _ _

theorem aeval_eq_lineExtend (p : Polynomial (MvPolynomial (Fin n) R)) :
    Polynomial.aeval (C Polynomial.X : MvPolynomial (Fin (n + 1)) (Polynomial R)) p =
      lineExtend R n p := rfl

namespace IsLineChart

variable {Φ : DifferentialFrame R D n} {Ψ : DifferentialFrame (Polynomial R) E (n + 1)}
  {M : Type*} [AddCommGroup M] [Module D M] [Module E M] {t d : Module.End D M}
  (h : IsLineChart Φ Ψ t d)

/-- The graded module of a filtration over a chart, as a module over the symbols of the chart. -/
instance (G : Ψ.Filtration M) :
    Module (MvPolynomial (Fin (n + 1)) (Polynomial R)) (h.restrict G).Gr :=
  inferInstanceAs (Module _ G.Gr)

instance (G : Ψ.Filtration M) : IsScalarTower (MvPolynomial (Fin n) R)
    (MvPolynomial (Fin (n + 1)) (Polynomial R)) (h.restrict G).Gr := by
  refine IsScalarTower.of_algebraMap_smul fun s y => ?_
  induction y using (h.restrict G).gr_induction with
  | zero => rw [smul_zero, smul_zero]
  | add y z hy hz => rw [smul_add, smul_add, hy, hz]
  | cls j x =>
    induction s using MvPolynomial.induction_on' with
    | monomial α c =>
      rw [(h.restrict G).monomial_smul_cls]
      refine (G.smul_cls (lineSymbol_isHomogeneous (isHomogeneous_monomial c rfl)) j x).trans ?_
      exact G.cls_congr rfl (h.nf_lineSymbol_smul _ _)
    | add p q hp hq => rw [map_add, add_smul, add_smul, hp, hq]

theorem grMap_coord (G : Ψ.Filtration M)
    (ht : ∀ j, ∀ x ∈ (h.restrict G).level j, t x ∈ (h.restrict G).level j) (y : (h.restrict G).Gr) :
    Filtration.grMap _ _ t ht y =
      (C Polynomial.X : MvPolynomial (Fin (n + 1)) (Polynomial R)) • y := by
  induction y using (h.restrict G).gr_induction with
  | zero => rw [map_zero, smul_zero]
  | add y z hy hz => rw [map_add, smul_add, hy, hz]
  | cls j x =>
    rw [Filtration.grMap_cls]
    refine Eq.trans ?_ (G.smul_cls (isHomogeneous_C _ Polynomial.X) j x).symm
    exact G.cls_congr (zero_add j).symm (by
      change t x = Ψ.nf (C Polynomial.X) • (x : M)
      rw [nf_C, h.coeff_X_smul])

theorem grMap_op (G : Ψ.Filtration M)
    (hd : ∀ j, ∀ x ∈ (h.restrict G).raise.level j, d x ∈ (h.restrict G).level j)
    (y : (h.restrict G).Gr) :
    Filtration.grMap _ _ d hd ((h.restrict G).grRaise y) =
      (X (Fin.last n) : MvPolynomial (Fin (n + 1)) (Polynomial R)) • y := by
  induction y using (h.restrict G).gr_induction with
  | zero => rw [map_zero, map_zero, smul_zero]
  | add y z hy hz => rw [map_add, map_add, smul_add, hy, hz]
  | cls j x =>
    rw [Filtration.grMap_grRaise_cls]
    refine Eq.trans ?_ (G.smul_cls (isHomogeneous_X _ (Fin.last n)) j x).symm
    exact G.cls_congr (add_comm j 1) (by
      change d x = Ψ.nf (X (Fin.last n)) • (x : M)
      rw [nf_X, h.op_last_smul])

end IsLineChart

end DifferentialFrame
