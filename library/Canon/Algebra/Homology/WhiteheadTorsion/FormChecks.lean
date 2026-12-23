import Canon.Algebra.Homology.WhiteheadTorsion

universe u v

namespace BasedChainComplex.Sanity.DetForm

open AlgebraicKTheory
open Matrix Matrix.StableGeneralLinearGroup
open Matrix.GeneralLinearGroup (stabilizeSucc stabilize elementary)

/-- `ReducedK₁.det` as it was written before its instances were spelt out. -/
noncomputable def det' (R : Type u) [CommRing R] :
    ReducedK₁ R →* Rˣ ⧸ Subgroup.zpowers (-1 : Rˣ) :=
  have succ (n : ℕ) (A : GL (Fin n) R) :
      ((stabilizeSucc R n A : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R).det =
        (A : Matrix (Fin n) (Fin n) R).det := by
    set M := ((stabilizeSucc R n A : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    have hrow (j : Fin (n + 1)) : M (Fin.last n) j = if j = Fin.last n then 1 else 0 := by
      induction j using Fin.lastCases with
      | last => simp only [stabilizeSucc, Units.coe_map, MonoidHom.coe_mk, OneHom.coe_mk, of_apply,
          Fin.lastCases_last, ↓reduceIte, M]
      | cast j => simp only [stabilizeSucc, Units.coe_map, MonoidHom.coe_mk, OneHom.coe_mk,
          of_apply, Fin.lastCases_castSucc, Fin.lastCases_last, Fin.castSucc_ne_last, ↓reduceIte, M]
    have hsub : M.submatrix Fin.castSucc Fin.castSucc = A := by
      ext i j
      simp only [stabilizeSucc, Units.coe_map, MonoidHom.coe_mk, OneHom.coe_mk, submatrix_apply,
        of_apply, Fin.lastCases_castSucc, M]
    rw [Matrix.det_succ_row _ (Fin.last n)]
    simp only [hrow, Fin.succAbove_last, hsub, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Fin.val_last, ← two_mul, pow_mul, neg_one_sq,
      one_pow, one_mul]
  let d : StableGeneralLinearGroup R →* Rˣ :=
    { toFun := DirectLimit.lift _ (fun n A => Matrix.GeneralLinearGroup.det A) fun n m h A => by
        simp only [stabilize, MonoidHom.coe_mk, OneHom.coe_mk]
        induction m, h using Nat.le_induction with
        | base => rw [Nat.leRecOn_self]
        | succ k hk ih => rw [Nat.leRecOn_succ hk, ih]; exact Units.ext (succ k _).symm
      map_one' := by
        rw [DirectLimit.one_def (G := fun n : ℕ => GL (Fin n) R) (f := stabilize R) 0]
        exact map_one Matrix.GeneralLinearGroup.det
      map_mul' := fun x y => DirectLimit.induction₂ _ (fun i a b => by
        rw [DirectLimit.mul_def (G := fun n : ℕ => GL (Fin n) R) (f := stabilize R)]
        exact map_mul Matrix.GeneralLinearGroup.det a b) x y }
  QuotientGroup.lift _ (QuotientGroup.lift _ ((QuotientGroup.mk' _).comp d)
    (Subgroup.normalClosure_le_normal ((Subgroup.closure_le _).2 (by
      rintro _ ⟨n, i, j, hij, r, rfl⟩
      exact MonoidHom.mem_ker.2 (by
        show (QuotientGroup.mk (Matrix.GeneralLinearGroup.det (elementary i j hij r)) :
          Rˣ ⧸ Subgroup.zpowers (-1 : Rˣ)) = 1
        rw [show Matrix.GeneralLinearGroup.det (elementary i j hij r) = 1 from
          Units.ext (by classical exact Matrix.det_transvection_of_ne i j hij r)]
        rfl)))))
    (Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 (MonoidHom.mem_ker.2 (by
      show (QuotientGroup.mk (d (ofUnit R (-1))) : Rˣ ⧸ Subgroup.zpowers (-1 : Rˣ)) = 1
      rw [QuotientGroup.eq_one_iff, show d (ofUnit R (-1)) = -1 from Units.ext (by
        show (Matrix.scalar (Fin 1) (-1 : R)).det = -1
        simp only [scalar_apply, det_unique, Fin.default_eq_zero, Fin.isValue,
          diagonal_apply_eq])]
      exact Subgroup.mem_zpowers _))))

example : type_of% @det'.{u} = type_of% @AlgebraicKTheory.ReducedK₁.det.{u} := rfl

example : @det'.{u} = @AlgebraicKTheory.ReducedK₁.det.{u} := rfl

end BasedChainComplex.Sanity.DetForm
