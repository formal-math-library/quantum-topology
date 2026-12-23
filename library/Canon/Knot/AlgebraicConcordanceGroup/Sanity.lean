/-
Tests for Levine's algebraic concordance group.
-/
import Canon.Knot.AlgebraicConcordanceGroup
import Canon.Knot.AlgebraicConcordance.Sanity
import Canon.Knot.Arf.Sanity
import Canon.Lemmas.AlgebraicConcordance.BlockForm
import Canon.Lemmas.AlgebraicConcordance.GroupMaps
import Canon.Lemmas.AlgebraicConcordance.WitnessFour
import Canon.Lemmas.Inertia.Diagonal
import Mathlib.GroupTheory.OrderOfElement

/-!
# Tests for the algebraic concordance group

* Two forms have one class exactly when they are algebraically concordant; the sum of classes is
  the class of an orthogonal sum, the zero class that of the form on the zero module and the
  opposite class that of the negative form.
* Every abstract Seifert form on any module is algebraically concordant to one of the forms whose
  classes make up the group.
* The orthogonal sum puts the two Gram matrices in diagonal blocks, the first form's first.
* No abstract Seifert form has rank one, and the zero form is one only in rank zero.
* The forms may be degenerate; the trefoil's class is not zero and has infinite order, the
  figure-eight knot's has order two, the class with rows `1, 1` and `0, -5` has order four, and a
  metabolic form gives zero.
* The signature of the symmetrised Gram matrix and the Arf invariant are homomorphisms of the
  group to `ℤ` and to `ℤ/2`, the trefoil's values being `-2` and `1`.
* Classes whose symmetrised forms are Witt equivalent can differ.
-/

namespace Knot.AlgebraicConcordanceGroup

open AbstractSeifertForm LinearMap.BilinForm

/-- Two forms have the same class exactly when they are algebraically concordant. -/
theorem mk_eq_mk_iff (U V : AbstractSeifertForm) :
    mk U = mk V ↔ U.form.IsAlgebraicallyConcordant V.form :=
  Quotient.eq

/-- Every class is the class of a form. -/
theorem mk_surjective : Function.Surjective mk :=
  Quotient.mk_surjective

/-- The sum of two classes is the class of the orthogonal sum. -/
theorem mk_add (U V : AbstractSeifertForm) : mk U + mk V = mk (AbstractSeifertForm.add U V) :=
  rfl

/-- The orthogonal sum on coordinates is isometric to the orthogonal sum of the forms. -/
theorem exists_isometry_add (U V : AbstractSeifertForm) :
    ∃ e : (Fin (AbstractSeifertForm.add U V).rank → ℤ) ≃ₗ[ℤ] (Fin U.rank → ℤ) × (Fin V.rank → ℤ),
      ∀ x y, (AbstractSeifertForm.add U V).form x y =
        U.form (e x).1 (e y).1 + V.form (e x).2 (e y).2 :=
  ⟨splitEquiv U.rank V.rank, fun _ _ => rfl⟩

/-- The opposite of a class is the class of the negative form. -/
theorem neg_mk (U : AbstractSeifertForm) : -mk U = mk (AbstractSeifertForm.neg U) :=
  rfl

/-- The zero class is the class of every form on the zero module. -/
theorem mk_eq_zero_of_rank_zero (U : AbstractSeifertForm) (h : U.rank = 0) : mk U = 0 := by
  refine (mk_eq_mk_iff U AbstractSeifertForm.zero).2 ?_
  have : Subsingleton (Fin U.rank → ℤ) := by rw [h]; infer_instance
  have : Subsingleton ((Fin U.rank → ℤ) × (Fin AbstractSeifertForm.zero.rank → ℤ)) :=
    ⟨fun p q => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim (α := Fin 0 → ℤ) _ _)⟩
  exact isMetabolic_of_subsingleton _

/-- A class is zero exactly when the form is metabolic. -/
theorem mk_eq_zero_iff (U : AbstractSeifertForm) : mk U = 0 ↔ U.form.IsMetabolic := by
  let e : (Fin U.rank → ℤ) ≃ₗ[ℤ] (Fin U.rank → ℤ) × (Fin 0 → ℤ) :=
    LinearEquiv.ofLinearMap (LinearMap.inl ℤ _ _) (LinearMap.fst ℤ _ _)
      (LinearMap.ext fun x => Prod.ext rfl (Subsingleton.elim _ _)) (LinearMap.ext fun x => rfl)
  refine (mk_eq_mk_iff U AbstractSeifertForm.zero).trans ⟨fun h => ?_, fun h => ?_⟩
  · exact IsMetabolic.of_isometry h e.symm fun x y => by simp [e, AbstractSeifertForm.zero]
  · exact IsMetabolic.of_isometry h e fun x y => by simp [e, AbstractSeifertForm.zero]

/-- **No class is lost by using coordinates.**  Every abstract Seifert form on any module is
algebraically concordant to an abstract Seifert form on some `ℤ ^ n`. -/
theorem exists_isAlgebraicallyConcordant {M : Type*} [AddCommGroup M]
    {V : LinearMap.BilinForm ℤ M} (hV : V.IsSeifertForm) :
    ∃ U : AbstractSeifertForm, V.IsAlgebraicallyConcordant U.form := by
  obtain ⟨n, b, hb⟩ := hV
  exact ⟨⟨n, V.comp b.equivFun.symm.toLinearMap b.equivFun.symm.toLinearMap,
      IsSeifertForm.of_isometry ⟨n, b, hb⟩ b.equivFun fun x y => by simp⟩,
    IsAlgebraicallyConcordant.of_isometry b.equivFun fun x y => by simp⟩

/-- Abstract Seifert forms may be degenerate: the form with rows `0, 1` and `0, 0` has a nonzero
radical vector, although its skew part is unimodular. -/
theorem exists_degenerate :
    ∃ (U : AbstractSeifertForm) (x : Fin U.rank → ℤ), x ≠ 0 ∧ ∀ y, U.form x y = 0 :=
  ⟨⟨2, Matrix.toBilin' (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ),
      (isSeifertForm_toBilin'_iff _).2 (by simp [Matrix.det_fin_two])⟩, ![0, 1],
    fun h => by simpa using congrFun h 1,
    fun y => by simp [Matrix.toBilin'_apply', dotProduct, Matrix.mulVec, Fin.sum_univ_two]⟩

/-- The trefoil's abstract Seifert form. -/
noncomputable def trefoil : AbstractSeifertForm :=
  ⟨2, Matrix.toBilin' (!![-1, 1; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ),
    isSeifertForm_values.1⟩

/-- The trefoil's class is not zero. -/
theorem mk_trefoil_ne_zero : mk trefoil ≠ 0 :=
  fun h => not_isMetabolic_trefoil ((mk_eq_zero_iff trefoil).1 h)

/-- A negative definite form of positive rank has a nonzero class. -/
theorem mk_ne_zero_of_negDef (U : AbstractSeifertForm) (hU : 0 < U.rank)
    (h : ∀ x, x ≠ 0 → U.form x x < 0) : mk U ≠ 0 := by
  intro h0
  obtain ⟨x, hx, hx0⟩ := ((mk_eq_zero_iff U).1 h0).exists_isotropic hU
  exact (h x hx).ne hx0

/-- The classes of negative definite forms of positive rank are closed under sums. -/
theorem exists_negDef_of_nsmul (n : ℕ) :
    ∃ U : AbstractSeifertForm, 0 < U.rank ∧ (∀ x, x ≠ 0 → U.form x x < 0) ∧
      mk U = (n + 1) • mk trefoil := by
  have ht : ∀ x : Fin 2 → ℤ, x ≠ 0 → trefoil.form x x < 0 := by
    intro x hx
    change Matrix.toBilin' (!![-1, 1; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ) x x < 0
    simp [Matrix.toBilin'_apply', dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    rcases eq_or_ne (x 0) 0 with h0 | h0
    · have h1 : x 1 ≠ 0 := fun h1 => hx (funext fun i => by fin_cases i <;> simp [h0, h1])
      rw [h0]
      nlinarith [mul_self_pos.2 h1]
    · nlinarith [mul_self_pos.2 h0, sq_nonneg (2 * x 1 - x 0)]
  induction n with
  | zero => exact ⟨trefoil, two_pos, ht, (one_nsmul _).symm⟩
  | succ n ih =>
    obtain ⟨U, hr, hU, hc⟩ := ih
    refine ⟨AbstractSeifertForm.add U trefoil, Nat.add_pos_left hr _, fun x hx => ?_, ?_⟩
    · obtain ⟨e, he⟩ := exists_isometry_add U trefoil
      rw [he]
      rcases eq_or_ne (e x).1 0 with h1 | h1
      · have h2 : (e x).2 ≠ 0 := fun h2 => hx (e.injective ((Prod.ext h1 h2).trans (map_zero e).symm))
        simpa [h1] using ht _ h2
      · rcases eq_or_ne (e x).2 0 with h2 | h2
        · simpa [h2] using hU _ h1
        · linarith [hU _ h1, ht _ h2]
    · rw [← mk_add, hc, succ_nsmul (mk trefoil) (n + 1)]

/-- **The group is infinite**: the trefoil's class has infinite order. -/
theorem nsmul_mk_trefoil_ne_zero {n : ℕ} (hn : n ≠ 0) : n • mk trefoil ≠ 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  obtain ⟨U, hr, hU, hc⟩ := exists_negDef_of_nsmul n
  exact hc ▸ mk_ne_zero_of_negDef U hr hU

/-- The figure-eight knot's abstract Seifert form. -/
noncomputable def figureEight : AbstractSeifertForm :=
  ⟨2, Matrix.toBilin' (!![1, 1; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ),
    (isSeifertForm_toBilin'_iff _).2 (by simp [Matrix.det_fin_two])⟩

/-- **The group has two-torsion**: the figure-eight knot's form is isometric to its negative and
has no nonzero isotropic vector. -/
theorem two_nsmul_mk_figureEight : 2 • mk figureEight = 0 ∧ mk figureEight ≠ 0 := by
  constructor
  · have e : mk figureEight = -mk figureEight := by
      rw [neg_mk, mk_eq_mk_iff]
      let f : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) :=
        { toFun := fun x => ![x 1, x 0 + x 1]
          map_add' := fun x y => by ext i; fin_cases i <;> simp [add_add_add_comm]
          map_smul' := fun c x => by ext i; fin_cases i <;> simp [mul_add]
          invFun := fun y => ![y 1 - y 0, y 0]
          left_inv := fun x => by ext i; fin_cases i <;> simp
          right_inv := fun y => by ext i; fin_cases i <;> simp }
      refine IsAlgebraicallyConcordant.of_isometry f fun (x y : Fin 2 → ℤ) => ?_
      change -(Matrix.toBilin' (!![1, 1; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ)
          ![x 1, x 0 + x 1] ![y 1, y 0 + y 1]) =
        Matrix.toBilin' (!![1, 1; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ) x y
      simp [Matrix.toBilin'_apply', dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [two_nsmul]
    nth_rw 2 [e]
    exact add_neg_cancel _
  · intro h
    obtain ⟨x, hx, h0⟩ := ((mk_eq_zero_iff figureEight).1 h).exists_isotropic two_pos
    change Matrix.toBilin' (!![1, 1; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ) x x = 0 at h0
    simp [Matrix.toBilin'_apply', dotProduct, Matrix.mulVec, Fin.sum_univ_two] at h0
    have h4 : (2 * x 0 + x 1) ^ 2 = 5 * x 1 ^ 2 := by linear_combination 4 * h0
    have h1 : x 1 = 0 := by
      by_contra hne
      have hsq : IsSquare ((5 : ℤ) : ℚ) := ⟨((2 * x 0 + x 1 : ℤ) : ℚ) / (x 1 : ℚ), by
        have hne' : (x 1 : ℚ) ≠ 0 := Int.cast_ne_zero.2 hne
        field_simp
        exact_mod_cast (by linarith : 5 * x 1 ^ 2 = (2 * x 0 + x 1) ^ 2)⟩
      rw [Rat.isSquare_intCast_iff] at hsq
      norm_num at hsq
    have h0' : x 0 = 0 := by simpa [h1] using h4
    exact hx (funext fun i => by fin_cases i <;> assumption)

/-- The orthogonal sum restricts to the two forms and has no cross terms. -/
theorem add_form_append (U V : AbstractSeifertForm) (x y : Fin U.rank → ℤ)
    (x' y' : Fin V.rank → ℤ) :
    (AbstractSeifertForm.add U V).form (Fin.append x x') (Fin.append y y') =
      U.form x y + V.form x' y' := by
  have h : ∀ (u : Fin U.rank → ℤ) (v : Fin V.rank → ℤ),
      splitEquiv U.rank V.rank (Fin.append u v) = (u, v) := fun u v =>
    Prod.ext (funext fun i => Fin.append_left u v i) (funext fun i => Fin.append_right u v i)
  simp [h]

/-- The sum of the trefoil's and the figure-eight knot's forms has their matrices as its diagonal
blocks, the trefoil's first. -/
theorem toMatrix'_add_trefoil_figureEight :
    LinearMap.BilinForm.toMatrix' (AbstractSeifertForm.add trefoil figureEight).form =
      (!![-1, 1, 0, 0; 0, -1, 0, 0; 0, 0, 1, 1; 0, 0, 0, -1] : Matrix (Fin 4) (Fin 4) ℤ) := by
  have key : ∀ x y : Fin (2 + 2) → ℤ, (AbstractSeifertForm.add trefoil figureEight).form x y =
      trefoil.form ![x 0, x 1] ![y 0, y 1] + figureEight.form ![x 2, x 3] ![y 2, y 3] := by
    intro x y
    have e : ∀ z : Fin (2 + 2) → ℤ, splitEquiv 2 2 z = (![z 0, z 1], ![z 2, z 3]) := fun z =>
      Prod.ext (funext fun k => by fin_cases k <;> rfl) (funext fun k => by fin_cases k <;> rfl)
    change trefoil.form (splitEquiv 2 2 x).1 (splitEquiv 2 2 y).1 +
      figureEight.form (splitEquiv 2 2 x).2 (splitEquiv 2 2 y).2 = _
    rw [e, e]
  ext (i : Fin (2 + 2)) (j : Fin (2 + 2))
  refine (LinearMap.BilinForm.toMatrix'_apply _ _ _).trans ((key _ _).trans ?_)
  fin_cases i <;> fin_cases j <;> rfl

/-- The sum of the trefoil's form and its negative is metabolic; that of two copies is not. -/
theorem isMetabolic_add_trefoil :
    (AbstractSeifertForm.add trefoil (AbstractSeifertForm.neg trefoil)).form.IsMetabolic ∧
      ¬ (AbstractSeifertForm.add trefoil trefoil).form.IsMetabolic := by
  rw [← mk_eq_zero_iff, ← mk_eq_zero_iff, ← mk_add, ← mk_add, ← neg_mk, ← two_nsmul]
  exact ⟨add_neg_cancel _, nsmul_mk_trefoil_ne_zero two_ne_zero⟩

/-- A sum of two classes is the class of `W` exactly when `(U ⊕ V) ⊕ -W` is metabolic, the
orthogonal sum being taken on the product of the modules. -/
theorem mk_add_mk_eq_mk_iff (U V W : AbstractSeifertForm) :
    mk U + mk V = mk W ↔ (orthogonalSum U.form V.form).IsAlgebraicallyConcordant W.form := by
  let e := (splitEquiv U.rank V.rank).symm
  rw [mk_add, mk_eq_mk_iff]
  refine ⟨fun h => IsMetabolic.of_isometry h (e.symm.prodCongr (LinearEquiv.refl ℤ _))
      fun x y => ?_,
    fun h => IsMetabolic.of_isometry h (e.prodCongr (LinearEquiv.refl ℤ _)) fun x y => ?_⟩
  all_goals simp [e]

/-- A metabolic form of positive rank, with rows `0, 1` and `0, 0`, gives the zero class. -/
theorem mk_unknot_genus_one_eq_zero :
    mk ⟨2, Matrix.toBilin' (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ),
      (isSeifertForm_toBilin'_iff _).2 (by simp [Matrix.det_fin_two])⟩ = 0 := by
  refine (mk_eq_zero_iff _).2 ⟨Submodule.span ℤ {![1, 0]}, Submodule.span ℤ {![0, 1]}, ?_, ?_, ?_⟩
  · refine IsCompl.of_eq (Submodule.eq_bot_iff _ |>.2 fun x hx => ?_) ?_
    · obtain ⟨⟨a, rfl⟩, b, hb⟩ := And.imp Submodule.mem_span_singleton.1
        Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx)
      have := congrFun hb 0
      simp_all
    · refine Submodule.eq_top_iff'.2 fun x => Submodule.mem_sup.2
        ⟨x 0 • ![1, 0], Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
          x 1 • ![0, 1], Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
          funext fun i => by fin_cases i <;> simp⟩
  · refine ⟨(LinearEquiv.toSpanNonzeroSingleton ℤ _ ![1, 0] fun h => ?_).symm ≪≫ₗ
      LinearEquiv.toSpanNonzeroSingleton ℤ _ ![0, 1] fun h => ?_⟩
    · simpa using congrFun h 0
    · simpa using congrFun h 1
  · intro x hx y hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hy
    simp [Matrix.toBilin'_apply', dotProduct, Matrix.mulVec, Fin.sum_univ_two]

/-- The trefoil and its mirror image, whose Seifert matrix is the negative, are inverse. -/
theorem mk_trefoil_add_mirror :
    mk trefoil + mk ⟨2, Matrix.toBilin' (!![1, -1; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ),
      (isSeifertForm_toBilin'_iff _).2 (by simp [Matrix.det_fin_two])⟩ = 0 := by
  rw [show mk ⟨2, Matrix.toBilin' (!![1, -1; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ), _⟩ = -mk trefoil from
    ?_, add_neg_cancel]
  rw [neg_mk, mk_eq_mk_iff]
  refine IsAlgebraicallyConcordant.of_isometry (LinearEquiv.refl ℤ _) fun (x y : Fin 2 → ℤ) => ?_
  change -(Matrix.toBilin' (!![-1, 1; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ) x y) =
    Matrix.toBilin' (!![1, -1; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) x y
  simp [Matrix.toBilin'_apply', dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  ring

/-- No abstract Seifert form has rank one: the skew part of such a form is zero. -/
theorem rank_ne_one (U : AbstractSeifertForm) : U.rank ≠ 1 := by
  intro h
  obtain ⟨n, b, hb⟩ := U.isSeifertForm
  obtain rfl : n = 1 := by
    simpa [h] using (Module.finrank_eq_card_basis b).symm
  simp at hb

/-- The zero form is an abstract Seifert form only on the zero module. -/
theorem rank_eq_zero_of_form_eq_zero (U : AbstractSeifertForm) (h : U.form = 0) : U.rank = 0 := by
  obtain ⟨n, b, hb⟩ := U.isSeifertForm
  have hn : n = U.rank := by simpa using (Module.finrank_eq_card_basis b).symm
  by_contra h0
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  simp [h] at hb

/-- The figure-eight knot's class has order two. -/
theorem addOrderOf_mk_figureEight : addOrderOf (mk figureEight) = 2 :=
  addOrderOf_eq_prime two_nsmul_mk_figureEight.1 two_nsmul_mk_figureEight.2

/-- **An invariant that is additive and vanishes on metabolic forms is a homomorphism of the
group.** -/
theorem exists_addMonoidHom_of_additive {R : Type*} [AddCommGroup R] (g : AbstractSeifertForm → R)
    (hadd : ∀ U V, g (AbstractSeifertForm.add U V) = g U + g V)
    (hneg : ∀ U, g (AbstractSeifertForm.neg U) = -g U)
    (hmet : ∀ U, U.form.IsMetabolic → g U = 0) :
    ∃ φ : Knot.AlgebraicConcordanceGroup →+ R, ∀ U, φ (mk U) = g U := by
  have hwd : ∀ U V, mk U = mk V → g U = g V := fun U V h => by
    have h0 : mk (AbstractSeifertForm.add U (AbstractSeifertForm.neg V)) = 0 := by
      rw [← mk_add, ← neg_mk, h, add_neg_cancel]
    have h1 := hmet _ ((mk_eq_zero_iff _).1 h0)
    rwa [hadd, hneg, add_neg_eq_zero] at h1
  refine ⟨AddMonoidHom.mk' (fun x => g (mk_surjective x).choose) fun x y => ?_, fun U =>
    hwd _ _ (mk_surjective (mk U)).choose_spec⟩
  show g (mk_surjective (x + y)).choose =
    g (mk_surjective x).choose + g (mk_surjective y).choose
  rw [← hadd]
  refine hwd _ _ ((mk_surjective (x + y)).choose_spec.trans ?_)
  rw [← mk_add, (mk_surjective x).choose_spec, (mk_surjective y).choose_spec]

/-- The signature of the symmetrised Gram matrix. -/
noncomputable def symmSignature (U : AbstractSeifertForm) : ℤ :=
  ((LinearMap.BilinForm.toMatrix' U.form + (LinearMap.BilinForm.toMatrix' U.form).transpose).map
    (Int.cast : ℤ → ℝ)).signature

/-- The signature of the symmetrised matrix of a block sum is the sum of the signatures. -/
theorem signature_symm_blockSum {ι κ ρ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Fintype ρ] [DecidableEq ρ] (A : Matrix ι ι ℤ) (D : Matrix κ κ ℤ)
    (e : ι ⊕ κ ≃ ρ) :
    (((Matrix.fromBlocks A 0 0 D).reindex e e +
        ((Matrix.fromBlocks A 0 0 D).reindex e e).transpose).map (Int.cast : ℤ → ℝ)).signature =
      ((A + A.transpose).map (Int.cast : ℤ → ℝ)).signature +
        ((D + D.transpose).map (Int.cast : ℤ → ℝ)).signature := by
  have h : ((Matrix.fromBlocks A 0 0 D).reindex e e +
      ((Matrix.fromBlocks A 0 0 D).reindex e e).transpose).map (Int.cast : ℤ → ℝ) =
      (Matrix.fromBlocks ((A + A.transpose).map (Int.cast : ℤ → ℝ)) 0 0
        ((D + D.transpose).map (Int.cast : ℤ → ℝ))).submatrix e.symm e.symm := by
    ext i j
    rcases hi : e.symm i with a | a <;> rcases hj : e.symm j with b | b <;> simp [hi, hj]
  rw [h, Matrix.signature_submatrix_equiv]
  simp [Matrix.signature, Matrix.posInertia_fromBlocks_zero, Matrix.negInertia_fromBlocks_zero]
  ring

/-- **The signature homomorphism** to `ℤ`; its value at the trefoil is `-2`, so it is not zero. -/
theorem exists_addMonoidHom_signature :
    ∃ σ : Knot.AlgebraicConcordanceGroup →+ ℤ,
      (∀ U, σ (mk U) = symmSignature U) ∧ σ (mk trefoil) = -2 := by
  obtain ⟨σ, hσ⟩ := exists_addMonoidHom_of_additive symmSignature (fun U V => by
      unfold symmSignature
      rw [toMatrix'_add]
      exact signature_symm_blockSum _ _ finSumFinEquiv)
    (fun U => by
      unfold symmSignature
      rw [← Matrix.signature_neg]
      congr 1
      ext i j
      simp [AbstractSeifertForm.neg, LinearMap.BilinForm.toMatrix'_apply]
      ring)
    signature_eq_zero_of_isMetabolic
  refine ⟨σ, hσ, (hσ trefoil).trans ?_⟩
  have h : (LinearMap.BilinForm.toMatrix' (Matrix.toBilin' (!![-1, 1; 0, -1] :
      Matrix (Fin 2) (Fin 2) ℤ)) + (LinearMap.BilinForm.toMatrix' (Matrix.toBilin'
      (!![-1, 1; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ))).transpose).map (Int.cast : ℤ → ℝ) =
      -(!![2, -1; -1, 2] : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [LinearMap.BilinForm.toMatrix'_toBilin']
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hP : (!![2, -1; -1, 2] : Matrix (Fin 2) (Fin 2) ℝ).signature = 2 := by
    have hD : Matrix.diagonal ![(2 : ℝ), 3 / 2] = !![2, 0; 0, 3 / 2] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    have e : (!![2, -1; -1, 2] : Matrix (Fin 2) (Fin 2) ℝ) =
        (!![1, 0; -(1 / 2), 1] : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.diagonal ![2, 3 / 2] *
          (!![1, 0; -(1 / 2), 1] : Matrix (Fin 2) (Fin 2) ℝ).transpose := by
      rw [hD]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    have e' := (Matrix.isHermitian_diagonal ![(2 : ℝ), 3 / 2]).signature_congr
      (!![1, 0; -(1 / 2), 1] : Matrix (Fin 2) (Fin 2) ℝ).transpose (by simp [Matrix.det_fin_two])
    rw [Matrix.transpose_transpose, ← e] at e'
    rw [e', Matrix.signature_diagonal]
    simp [Fin.sum_univ_two]
  exact (congrArg Matrix.signature h).trans ((Matrix.signature_neg _).trans (congrArg Neg.neg hP))

/-- The Arf invariant of the Gram matrix modulo two. -/
noncomputable def gramArf (U : AbstractSeifertForm) : WithTop (ZMod 2) :=
  Knot.IsArfInvariant.seifertMatrixArf (LinearMap.BilinForm.toMatrix' U.form)

/-- **The Arf homomorphism** to `ℤ/2`; the trefoil and the figure-eight knot have the value `1`,
so the first four integers `n` give the values `n mod 2` on `n` trefoils. -/
theorem exists_addMonoidHom_arf :
    ∃ a : Knot.AlgebraicConcordanceGroup →+ ZMod 2,
      (∀ U, ((a (mk U) : ZMod 2) : WithTop (ZMod 2)) = gramArf U) ∧
        a (mk trefoil) = 1 ∧ a (mk figureEight) = 1 := by
  have hne : ∀ U, gramArf U ≠ ⊤ := fun U =>
    Knot.ArfSanity.seifertMatrixArf_ne_top_of_isUnit_det_sub_transpose _
      (isUnit_det_skew_toMatrix' U)
  have hval : ∀ U (z : ZMod 2), gramArf U = z → (gramArf U).untop (hne U) = z :=
    fun U z h => WithTop.coe_injective ((WithTop.coe_untop _ _).trans h)
  obtain ⟨a, ha⟩ := exists_addMonoidHom_of_additive (fun U => (gramArf U).untop (hne U))
    (fun U V => hval _ _ <| by
      rw [WithTop.coe_add, WithTop.coe_untop, WithTop.coe_untop]
      unfold gramArf
      rw [toMatrix'_add, Knot.ArfSanity.seifertMatrixArf_reindex,
        Knot.ArfSanity.seifertMatrixArf_fromBlocks])
    (fun U => by
      rw [ZMod.neg_eq_self_mod_two]
      refine hval _ _ ?_
      rw [WithTop.coe_untop]
      unfold gramArf
      rw [show LinearMap.BilinForm.toMatrix' (AbstractSeifertForm.neg U).form =
        -LinearMap.BilinForm.toMatrix' U.form from map_neg _ _,
        Knot.ArfSanity.seifertMatrixArf_neg])
    (fun U h => hval _ _ <| by
      obtain ⟨k, e, P, B, C, D, hP, hB, hG⟩ := U.exists_blocks_of_isMetabolic h
      unfold gramArf
      rw [← Knot.ArfSanity.seifertMatrixArf_congr _ P hP,
        ← Knot.ArfSanity.seifertMatrixArf_reindex _ e, hG,
        Knot.ArfSanity.seifertMatrixArf_of_metabolic B C D hB])
  refine ⟨a, fun U => by rw [ha, WithTop.coe_untop], (ha trefoil).trans (hval _ _ ?_),
    (ha figureEight).trans (hval _ _ ?_)⟩
  · unfold gramArf trefoil
    rw [LinearMap.BilinForm.toMatrix'_toBilin']
    refine (Knot.ArfSanity.seifertMatrixArf_twistKnot (-1)).trans ?_
    rfl
  · unfold gramArf figureEight
    rw [LinearMap.BilinForm.toMatrix'_toBilin',
      Knot.ArfSanity.seifertMatrixArf_of_odd_det _ ⟨-3, by rw [Matrix.det_fin_two]; rfl⟩,
      if_neg (by rw [Matrix.det_fin_two]; decide)]

/-- **A class of order four.**  The form with rows `1, 1` and `0, -5` has class of order four:
`5 = 1² + 2²`, and `3` divides `4 * 5 + 1` exactly once. -/
theorem addOrderOf_mk_twistForm_one_neg_five : addOrderOf (mk (twistForm 1 (-5))) = 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine addOrderOf_eq_prime_pow (p := 2) (n := 1) (fun h => ?_) ?_
  · rw [pow_one] at h
    have h2 := (sum_twist_eq_zero_iff (fun _ : Unit × Fin 2 => (1 : ℤ))
      fun _ => -((5 : ℕ) : ℤ)).1 (by simpa [Finset.sum_const] using h)
    exact AlgConc.Witness.not_hasMetaboliser_two_twistSum (fun _ : Unit => 5) () (q := 3)
      (by norm_num) (by norm_num) (by norm_num) (fun i hi => absurd rfl hi) h2
  · have h4 := (sum_twist_eq_zero_iff (fun _ : Fin 4 => (1 : ℤ)) fun _ => -(1 ^ 2 + 2 ^ 2)).2
      (AlgConc.Witness.hasMetaboliser_four_twist 1 2)
    simpa [Finset.sum_const] using h4

/-- **The classes see more than the symmetrised forms.**  The forms with rows `1, 1` and `0, -5`
and with rows `1, 1` and `0, -47` have Witt equivalent symmetrised forms, their determinants
`-21` and `-189` differing by a square, but different classes. -/
theorem mk_twistForm_ne : mk (twistForm 1 (-5)) ≠ mk (twistForm 1 (-47)) := by
  intro h
  rw [← sub_eq_zero, sub_eq_add_neg, neg_mk, mk_add, mk_eq_zero_iff] at h
  obtain ⟨M₁, M₂, hc, ⟨f⟩, h0⟩ := h
  have hdim : Module.finrank ℤ M₁ = 2 := by
    have h1 := (Submodule.prodEquivOfIsCompl M₁ M₂ hc).finrank_eq
    rw [Module.finrank_prod, ← f.finrank_eq, Module.finrank_fin_fun] at h1
    change _ = 2 + 2 at h1
    omega
  let v := Module.finBasisOfFinrankEq ℤ M₁ hdim
  let w : Fin 2 → Fin (2 + 2) → ℤ := fun i => (v i).1
  let p : Fin 2 → (Fin 2 → ℤ) × (Fin 2 → ℤ) := fun i => splitEquiv 2 2 (w i)
  -- the two forms take equal values on the pairs in the metabolizer
  have key : ∀ i j, (p i).1 0 * ((p j).1 0 + (p j).1 1) - 5 * ((p i).1 1 * (p j).1 1) =
      (p i).2 0 * ((p j).2 0 + (p j).2 1) - 47 * ((p i).2 1 * (p j).2 1) := by
    intro i j
    have h1 : Matrix.toBilin' (AlgConc.Witness.twist 1 (-5)) (p i).1 (p j).1 +
        -(Matrix.toBilin' (AlgConc.Witness.twist 1 (-47)) (p i).2 (p j).2) = 0 :=
      h0 _ (v i).2 _ (v j).2
    simp [Matrix.toBilin'_apply', dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      AlgConc.Witness.twist] at h1
    linear_combination h1
  set dx := (p 0).1 0 * (p 1).1 1 - (p 0).1 1 * (p 1).1 0 with hdx
  set dy := (p 0).2 0 * (p 1).2 1 - (p 0).2 1 * (p 1).2 0 with hdy
  have hskew : dx = dy := by linear_combination key 0 1 - key 1 0
  have hdet : -5 * dx ^ 2 = -47 * dy ^ 2 := by
    have h1 := congrArg₂ (fun a b : ℤ => a - b)
      (congrArg₂ (fun a b : ℤ => a * b) (key 0 0) (key 1 1))
      (congrArg₂ (fun a b : ℤ => a * b) (key 0 1) (key 1 0))
    linear_combination h1
  have hy0 : dy = 0 := by
    have : dy ^ 2 = 0 := by rw [hskew] at hdet; omega
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  have hx0 : dx = 0 := hskew.trans hy0
  -- a combination of the basis vectors has no component in the first form
  obtain ⟨c, d, hcd, h1⟩ : ∃ c d : ℤ, ¬(c = 0 ∧ d = 0) ∧
      ∀ k, c * (p 0).1 k + d * (p 1).1 k = 0 := by
    by_cases hz : (p 0).1 0 = 0 ∧ (p 1).1 0 = 0
    · by_cases hz' : (p 0).1 1 = 0 ∧ (p 1).1 1 = 0
      · exact ⟨1, 0, by simp, fun k => by fin_cases k <;> simp [hz, hz']⟩
      · refine ⟨(p 1).1 1, -(p 0).1 1, fun h => hz' ⟨neg_eq_zero.1 h.2, h.1⟩, fun k => ?_⟩
        fin_cases k <;> simp [hz] <;> ring
    · refine ⟨(p 1).1 0, -(p 0).1 0, fun h => hz ⟨neg_eq_zero.1 h.2, h.1⟩, fun k => ?_⟩
      fin_cases k
      · simp; ring
      · simp only [Fin.mk_one]
        linear_combination -hx0 + hdx
  -- so its component in the second form is isotropic and vanishes
  set y0 := c * (p 0).2 0 + d * (p 1).2 0 with hy0'
  set y1 := c * (p 0).2 1 + d * (p 1).2 1 with hy1'
  have hiso : y0 * (y0 + y1) - 47 * (y1 * y1) = 0 := by
    linear_combination (-(c * c)) * key 0 0 + (-(c * d)) * key 0 1 + (-(d * c)) * key 1 0 +
      (-(d * d)) * key 1 1 + (c * (p 0).1 0 + d * (p 1).1 0 + (c * (p 0).1 1 + d * (p 1).1 1)) *
      h1 0 - 5 * (c * (p 0).1 1 + d * (p 1).1 1) * h1 1
  have h4 : (2 * y0 + y1) ^ 2 = 189 * y1 ^ 2 := by linear_combination 4 * hiso
  have hy1 : y1 = 0 := by
    by_contra hne
    have hsq : IsSquare ((189 : ℤ) : ℚ) := ⟨((2 * y0 + y1 : ℤ) : ℚ) / (y1 : ℚ), by
      have hne' : (y1 : ℚ) ≠ 0 := Int.cast_ne_zero.2 hne
      field_simp
      exact_mod_cast (by linarith : 189 * y1 ^ 2 = (2 * y0 + y1) ^ 2)⟩
    rw [Rat.isSquare_intCast_iff] at hsq
    obtain ⟨r, hr⟩ := hsq
    have hr' : r.natAbs * r.natAbs = 189 := by
      rw [← Int.natAbs_mul, ← hr]
      rfl
    have : r.natAbs ≤ 14 := by nlinarith
    interval_cases r.natAbs <;> omega
  have hy00 : y0 = 0 := by simpa [hy1] using h4
  have hsum : c • w 0 + d • w 1 = 0 := by
    refine (splitEquiv 2 2).injective ?_
    rw [map_add, map_smul, map_smul, map_zero]
    refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
    · exact h1 k
    · fin_cases k
      · exact hy00
      · exact hy1
  have hlin := Fintype.linearIndependent_iff.1 v.linearIndependent ![c, d]
    (by rw [Fin.sum_univ_two]; exact Subtype.ext hsum)
  exact hcd ⟨hlin 0, hlin 1⟩

/-- The symmetrised forms of the forms with rows `1, 1` and `0, -5` and with rows `1, 1` and
`0, -47` are algebraically concordant. -/
theorem isAlgebraicallyConcordant_symm_twistForm :
    ((twistForm 1 (-5)).form + (twistForm 1 (-5)).form.flip).IsAlgebraicallyConcordant
      ((twistForm 1 (-47)).form + (twistForm 1 (-47)).form.flip) := by
  let T : ℤ → LinearMap.BilinForm ℤ (Fin 2 → ℤ) := fun b =>
    Matrix.toBilin' (AlgConc.Witness.twist 1 b)
  change (orthogonalSum (T (-5) + (T (-5)).flip) (-(T (-47) + (T (-47)).flip))).IsMetabolic
  let inc : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) × (Fin 2 → ℤ) :=
    { toFun := fun z => (![z 0 + 2 * z 1, -3 * z 1], z)
      map_add' := fun z z' => Prod.ext (funext fun i => by fin_cases i <;> simp <;> ring) rfl
      map_smul' := fun r z => Prod.ext (funext fun i => by fin_cases i <;> simp <;> ring) rfl }
  let M₂ : Submodule ℤ ((Fin 2 → ℤ) × (Fin 2 → ℤ)) := LinearMap.range (LinearMap.inl ℤ _ _)
  refine ⟨LinearMap.range inc, M₂, IsCompl.of_eq ?_ ?_, ⟨?_⟩, ?_⟩
  · refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
    obtain ⟨⟨z, rfl⟩, w, hw⟩ := Submodule.mem_inf.1 hx
    have hz : z = 0 := (congrArg Prod.snd hw).symm
    rw [hz, map_zero]
  · refine Submodule.eq_top_iff'.2 fun x => Submodule.mem_sup.2
      ⟨inc x.2, ⟨x.2, rfl⟩, (x.1 - (inc x.2).1, 0), ⟨_, rfl⟩, ?_⟩
    exact Prod.ext (add_sub_cancel _ _) (add_zero _)
  · exact (LinearEquiv.ofInjective inc fun z z' e => (congrArg Prod.snd e :)).symm ≪≫ₗ
      LinearEquiv.ofInjective (LinearMap.inl ℤ _ _) LinearMap.inl_injective
  · rintro _ ⟨z, rfl⟩ _ ⟨z', rfl⟩
    simp [T, inc, AlgConc.Witness.twist, Matrix.toBilin'_apply', dotProduct,
      Matrix.mulVec, Fin.sum_univ_two]
    ring

end Knot.AlgebraicConcordanceGroup
