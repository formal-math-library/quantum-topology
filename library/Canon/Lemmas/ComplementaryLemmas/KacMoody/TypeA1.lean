import Canon.Lemmas.ComplementaryLemmas.KacMoody.Minimal
import Canon.Lemmas.ComplementaryLemmas.KacMoody.StandardLattice

/-!
# The minimal Kac–Moody group of type `A₁`

The minimal Kac–Moody group of type `A₁` over a field `k` is `SL₂(k)`, and its Borel subgroup
consists of the upper triangular matrices.
-/

open ComplementaryLemmas.MinimalKacMoody ComplementaryLemmas.SL2Presentation Finsupp MatrixGroups

noncomputable section

namespace ComplementaryLemmas.TypeA1

variable (k : Type*) [Field k]

/-- The matrices by which the minimal group of type `A₁` acts on the standard lattice. -/
def matrixRep : datum.MinimalKacMoodyGroup k →* Matrix (Fin 2) (Fin 2) k :=
  MonoidHom.comp (LinearMap.toMatrixAlgEquiv (Finsupp.basisSingleOne (R := k) (ι := Fin 2)) :
    Module.End k (Fin 2 →₀ k) →* Matrix (Fin 2) (Fin 2) k) (rep k standard)

theorem matrixRep_apply (g : datum.MinimalKacMoodyGroup k) (i j : Fin 2) :
    matrixRep k g i j = rep k standard g (single j 1) i := by
  change LinearMap.toMatrixAlgEquiv (Finsupp.basisSingleOne (R := k) (ι := Fin 2)) _ i j = _
  rw [LinearMap.toMatrixAlgEquiv_apply, coe_basisSingleOne, basisSingleOne_repr]
  rfl

theorem matrixRep_torus (t : Multiplicative ℤ →* kˣ) :
    matrixRep k (torus datum k t) = !![(t (.ofAdd 1) : k), 0; 0, (t (.ofAdd 1) : k)⁻¹] := by
  ext i j
  rw [matrixRep_apply, MinimalKacMoody.rep_torus]
  refine (standard.torusEnd_apply t (single j 1) i).trans ?_
  fin_cases i <;> fin_cases j <;> simp [standard]

theorem rep_rootHom_single (s : ℤˣ) (a : k) (j : Fin 2) :
    rep k standard (rootHom datum k s () (.ofAdd a)) (single j 1) =
      single j 1 + a • IntegrableLattice.ofInt k (shift s (single j 1)) := by
  rw [MinimalKacMoody.rep_rootHom]
  refine (standard.rootAction_apply s () a (N := 2) fun n hn ↦ ?_).trans ?_
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact (IntegrableLattice.baseChange_single _ _).trans (map_zero _)
  · rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, one_smul, pow_one,
      standard.divPow_zero, IntegrableLattice.baseChange_id, IntegrableLattice.baseChange_single]
    rfl

theorem matrixRep_rootHom_one (a : k) :
    matrixRep k (rootHom datum k 1 () (.ofAdd a)) = !![1, a; 0, 1] := by
  ext i j
  rw [matrixRep_apply, rep_rootHom_single, shift_one]
  fin_cases i <;> fin_cases j <;> simp [IntegrableLattice.ofInt]

theorem matrixRep_rootHom_neg_one (a : k) :
    matrixRep k (rootHom datum k (-1) () (.ofAdd a)) = !![1, 0; a, 1] := by
  ext i j
  rw [matrixRep_apply, rep_rootHom_single, shift_neg_one]
  fin_cases i <;> fin_cases j <;> simp [IntegrableLattice.ofInt]

theorem det_matrixRep (g : datum.MinimalKacMoodyGroup k) : (matrixRep k g).det = 1 := by
  induction g using MinimalKacMoody.induction_on with
  | torus t => rw [matrixRep_torus, Matrix.det_fin_two_of]; simp
  | rootHom s i a =>
    obtain rfl | rfl := Int.units_eq_one_or s
    · exact (congrArg Matrix.det (matrixRep_rootHom_one k a.toAdd)).trans (by simp)
    · exact (congrArg Matrix.det (matrixRep_rootHom_neg_one k a.toAdd)).trans (by simp)
  | mul g h hg hh => rw [map_mul, Matrix.det_mul, hg, hh, one_mul]

/-- The homomorphism from the minimal group of type `A₁` to `SL₂(k)`. -/
def toSL : datum.MinimalKacMoodyGroup k →* SL(2, k) where
  toFun g := ⟨matrixRep k g, det_matrixRep k g⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' g h := Subtype.ext (map_mul _ g h)

theorem toSL_comp_rootHom_one : (toSL k).comp (rootHom datum k 1 ()) = upper :=
  MonoidHom.ext fun a ↦ Subtype.ext (matrixRep_rootHom_one k a.toAdd)

theorem toSL_comp_rootHom_neg_one : (toSL k).comp (rootHom datum k (-1) ()) = lower :=
  MonoidHom.ext fun a ↦ Subtype.ext (matrixRep_rootHom_neg_one k a.toAdd)

theorem toSL_torus (t : Multiplicative ℤ →* kˣ) :
    toSL k (torus datum k t) = diag (t (.ofAdd 1)) :=
  Subtype.ext (matrixRep_torus k t)

theorem cocharacter_apply_one (t : Multiplicative ℤ →* kˣ) :
    IntegrableLattice.cocharacter datum k () (t (.ofAdd 1)) = t := by
  refine MonoidHom.ext_mint ?_
  exact zpow_one _

/-- The minimal Kac–Moody group of type `A₁` is `SL₂(k)`. -/
def equivSL : datum.MinimalKacMoodyGroup k ≃* SL(2, k) where
  __ := toSL k
  invFun := (MinimalKacMoody.relations datum k ()).toHom
  left_inv g := by
    change (MinimalKacMoody.relations datum k ()).toHom (toSL k g) = g
    induction g using MinimalKacMoody.induction_on with
    | torus t =>
      rw [toSL_torus]
      refine ((MinimalKacMoody.relations datum k ()).value_diag _).trans ?_
      rw [MonoidHom.comp_apply, cocharacter_apply_one]
    | rootHom s i a =>
      obtain rfl | rfl := Int.units_eq_one_or s
      · rw [← MonoidHom.comp_apply (toSL k), toSL_comp_rootHom_one]
        exact (MinimalKacMoody.relations datum k ()).value_upper a.toAdd
      · rw [← MonoidHom.comp_apply (toSL k), toSL_comp_rootHom_neg_one]
        exact (MinimalKacMoody.relations datum k ()).toHom_lower a.toAdd
    | mul g h hg hh => rw [map_mul, map_mul, hg, hh]
  right_inv g := by
    refine DFunLike.congr_fun ((relations_self (k := k)).existsUnique_hom.unique
      (y₁ := (toSL k).comp (MinimalKacMoody.relations datum k ()).toHom) (y₂ := MonoidHom.id _)
      ⟨MonoidHom.ext fun a ↦ ?_, MonoidHom.ext fun a ↦ ?_, MonoidHom.ext fun u ↦ ?_⟩
      ⟨rfl, rfl, rfl⟩) g
    · exact (congrArg (toSL k) ((MinimalKacMoody.relations datum k ()).value_upper a.toAdd)).trans
        (DFunLike.congr_fun (toSL_comp_rootHom_one k) a)
    · exact (congrArg (toSL k) ((MinimalKacMoody.relations datum k ()).toHom_lower a.toAdd)).trans
        (DFunLike.congr_fun (toSL_comp_rootHom_neg_one k) a)
    · refine (congrArg (toSL k) ((MinimalKacMoody.relations datum k ()).value_diag u)).trans
        ((toSL_torus k _).trans ?_)
      exact congrArg diag (zpow_one u)

/-- In rank one only the simple root is positive. -/
theorem eq_nil_of_isReduced {w : List Unit}
    (h : datum.cartan.toCoxeterMatrix.toCoxeterSystem.IsReduced (w ++ [()])) : w = [] := by
  rcases w.eq_nil_or_concat with rfl | ⟨w, i, rfl⟩
  · rfl
  · have h1 := (h.drop w.length).eq
    rw [List.concat_eq_append, List.append_assoc, List.drop_left] at h1
    have h2 : datum.cartan.toCoxeterMatrix.toCoxeterSystem.wordProd [i, ()] = 1 := by
      rw [CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_singleton]
      exact datum.cartan.toCoxeterMatrix.toCoxeterSystem.simple_mul_simple_self ()
    have h3 : ([i] ++ [()] : List Unit) = [i, ()] := rfl
    rw [h3, h2, CoxeterSystem.length_one] at h1
    cases h1

/-- The positive real root groups are those of the simple root, and likewise for the negative. -/
theorem realRootGroup_eq (s : ℤˣ) : realRootGroup datum k s = (rootHom datum k s ()).range := by
  refine le_antisymm ((Subgroup.closure_le _).2 ?_) ?_
  · rintro g ⟨w, i, a, hw, rfl⟩
    obtain rfl := eq_nil_of_isReduced hw
    exact ⟨a, by simp [weylLift]⟩
  · rintro _ ⟨a, rfl⟩
    refine Subgroup.subset_closure ⟨[], (), a, ?_, by simp [weylLift]⟩
    exact (congrArg _ (CoxeterSystem.wordProd_singleton _ _)).trans
      (CoxeterSystem.length_simple _ _)

theorem mem_unipotentRadical {g : datum.MinimalKacMoodyGroup k} :
    g ∈ unipotentRadical datum k ↔
      matrixRep k g 0 0 = 1 ∧ matrixRep k g 1 0 = 0 ∧ matrixRep k g 1 1 = 1 := by
  rw [unipotentRadical, realRootGroup_eq]
  constructor
  · rintro ⟨a, rfl⟩
    have := matrixRep_rootHom_one k a.toAdd
    rw [ofAdd_toAdd] at this
    simp [this]
  · rintro ⟨h0, h1, h2⟩
    refine ⟨.ofAdd (matrixRep k g 0 1), (equivSL k).injective (Subtype.ext ?_)⟩
    refine (matrixRep_rootHom_one k _).trans (?_ : _ = matrixRep k g)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h0, h1, h2]

theorem mem_borel {g : datum.MinimalKacMoodyGroup k} :
    g ∈ borel datum k ↔ matrixRep k g 1 0 = 0 := by
  constructor
  · intro h
    let S : Subgroup (datum.MinimalKacMoodyGroup k) :=
      { carrier := {g | matrixRep k g 1 0 = 0}
        one_mem' := by simp
        mul_mem' := fun {g h} (hg : _ = _) (hh : _ = _) ↦ by
          change matrixRep k (g * h) 1 0 = 0
          rw [map_mul, Matrix.mul_apply, Fin.sum_univ_two, hg, hh, zero_mul, mul_zero, add_zero]
        inv_mem' := fun {g} (hg : _ = _) ↦ by
          have hd := det_matrixRep k g
          rw [Matrix.det_fin_two, hg, mul_zero, sub_zero] at hd
          have h1 : (matrixRep k (g⁻¹ * g)) 1 0 = 0 := by simp
          rw [map_mul, Matrix.mul_apply, Fin.sum_univ_two, hg, mul_zero, add_zero] at h1
          exact (mul_eq_zero.1 h1).resolve_right (left_ne_zero_of_mul_eq_one hd) }
    have hS : borel datum k ≤ S := by
      refine sup_le ?_ ?_
      · rintro _ ⟨t, rfl⟩
        change matrixRep k _ 1 0 = 0
        simp [matrixRep_torus]
      · intro g hg
        exact ((mem_unipotentRadical k).1 hg).2.1
    exact hS h
  · intro h
    have hd := det_matrixRep k g
    rw [Matrix.det_fin_two, h, mul_zero, sub_zero] at hd
    have h0 : matrixRep k g 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hd
    have : g = torus datum k (zpowersHom _ (Units.mk0 _ h0)) *
        rootHom datum k 1 () (.ofAdd (matrixRep k g 0 1 / matrixRep k g 0 0)) := by
      refine (equivSL k).injective (Subtype.ext ?_)
      change matrixRep k g = matrixRep k _
      rw [map_mul, matrixRep_rootHom_one, matrixRep_torus]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h]
      · field_simp
      · field_simp
        linear_combination hd
    rw [this]
    refine mul_mem (Subgroup.mem_sup_left ⟨_, rfl⟩) (Subgroup.mem_sup_right ?_)
    rw [unipotentRadical, realRootGroup_eq]
    exact ⟨_, rfl⟩

end ComplementaryLemmas.TypeA1
