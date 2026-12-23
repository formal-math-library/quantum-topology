/-
The algebraic concordance group through rational forms, and its signature homomorphism.
-/
import Canon.Knot.AlgebraicConcordanceGroup
import Canon.Lemmas.AlgebraicConcordance.Invariant
import Canon.Lemmas.AlgebraicConcordance.Metaboliser
import Canon.Lemmas.AlgebraicConcordance.WitnessBlocks
import Mathlib.Data.ZMod.Basic

/-!
# The algebraic concordance group through rational forms

The rational form of an abstract Seifert form is admissible, a finite sum of classes vanishes
exactly when the sum of the rational forms has a metaboliser, and the signature invariant is a
homomorphism of the group to a free abelian group with kernel killed by four, provided that
totally positive elements of number fields are sums of four squares.

## Main results

* `Knot.AlgebraicConcordanceGroup.sum_eq_zero_iff`: vanishing of a sum of classes.
* `Knot.AlgebraicConcordanceGroup.exists_hom_four_nsmul`: the homomorphism.
* `Knot.AlgebraicConcordanceGroup.instCountable`: the group is countable.

This file contains lemmas and auxiliary definitions only.
-/

open Module AlgConc LinearMap.BilinForm Matrix

namespace AbstractSeifertForm

/-- A rational form agreeing with an integral one on the lattice is its rational form. -/
theorem eq_ratForm {ι : Type*} [Fintype ι] [DecidableEq ι] {V : LinearMap.BilinForm ℤ (ι → ℤ)}
    {B : LinearMap.BilinForm ℚ (ι → ℚ)}
    (h : ∀ x y, B (ratIncl ι x) (ratIncl ι y) = (V x y : ℚ)) : B = ratForm V := by
  refine LinearMap.BilinForm.ext_basis (Pi.basisFun ℚ ι) fun i j => ?_
  have e : ∀ i, (Pi.basisFun ℚ ι) i = ratIncl ι (Pi.single i 1) := fun i => by
    funext k
    by_cases hk : k = i
    · subst hk; simp [ratIncl]
    · simp [ratIncl, hk]
  rw [e, e, h, ratForm_ratIncl]

/-- The rational form of an abstract Seifert form is admissible. -/
theorem isAdmissible_ratForm (U : AbstractSeifertForm) : IsAdmissible (ratForm U.form) := by
  refine ⟨U.isSeifertForm.isSkewUnimodular, fun v hv => ?_⟩
  obtain ⟨n, b, hb⟩ := U.isSeifertForm
  have hdet : (LinearMap.BilinForm.toMatrix b (U.form + U.form.flip)).det ≠ 0 := by
    intro h0
    let q : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)
    have key : (LinearMap.BilinForm.toMatrix b (U.form + U.form.flip)).map q =
        (LinearMap.BilinForm.toMatrix b (U.form - U.form.flip)).map q := by
      ext i j
      simp [q, CharTwo.sub_eq_add]
    have h1 := congrArg Matrix.det key
    rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← RingHom.map_det,
      h0, map_zero] at h1
    exact (hb.map q).ne_zero h1.symm
  obtain ⟨k, hk, x, hx⟩ := exists_ratIncl_eq v
  have hx0 : x = 0 :=
    (LinearMap.BilinForm.nondegenerate_of_det_ne_zero _ b hdet).1 x fun y => by
      have h1 := hv (ratIncl _ y)
      have h2 : ratForm U.form (k • v) (ratIncl _ y) +
          ratForm U.form (ratIncl _ y) (k • v) = 0 := by
        rw [map_zsmul, LinearMap.smul_apply, map_zsmul, ← smul_add, h1, smul_zero]
      rw [← hx, ratForm_ratIncl, ratForm_ratIncl] at h2
      have h3 : U.form x y + U.form y x = 0 := by exact_mod_cast h2
      simpa using h3
  rw [hx0, map_zero] at hx
  exact (smul_eq_zero.1 hx.symm).resolve_left hk

/-- The identification of `ℚ ^ m × ℚ ^ n` with `ℚ ^ (m + n)`. -/
def ratSplit (m n : ℕ) : ((Fin m → ℚ) × (Fin n → ℚ)) ≃ₗ[ℚ] (Fin (m + n) → ℚ) :=
  ((LinearEquiv.funCongrLeft ℚ ℚ finSumFinEquiv) ≪≫ₗ
    LinearEquiv.sumArrowLequivProdArrow (Fin m) (Fin n) ℚ ℚ).symm

/-- The rational form of an orthogonal sum. -/
theorem ratForm_add (U V : AbstractSeifertForm) (x y : (Fin U.rank → ℚ) × (Fin V.rank → ℚ)) :
    ratForm (add U V).form (ratSplit U.rank V.rank x) (ratSplit U.rank V.rank y) =
      prodForm (ratForm U.form) (ratForm V.form) x y := by
  let e := ratSplit U.rank V.rank
  have h : (prodForm (ratForm U.form) (ratForm V.form)).comp e.symm.toLinearMap
      e.symm.toLinearMap = ratForm (add U V).form := by
    refine eq_ratForm fun x y => ?_
    have he : ∀ z, e.symm (ratIncl _ z) =
        (ratIncl _ (splitEquiv U.rank V.rank z).1, ratIncl _ (splitEquiv U.rank V.rank z).2) :=
      fun z => rfl
    rw [LinearMap.BilinForm.comp_apply, LinearEquiv.coe_coe, he, he, prodForm_apply,
      ratForm_ratIncl, ratForm_ratIncl]
    simp [splitEquiv]
  rw [← h]
  simp [e]

/-- The rational form of the negative. -/
theorem ratForm_neg (U : AbstractSeifertForm) : ratForm (neg U).form = -ratForm U.form :=
  (eq_ratForm fun x y => by simp [neg, ratForm_ratIncl]).symm

/-- The form of a genus one matrix. -/
def twistForm (a b : ℤ) : AbstractSeifertForm where
  rank := 2
  form := Matrix.toBilin' (Witness.twist a b)
  isSeifertForm := ⟨2, Pi.basisFun ℤ (Fin 2), by
    have h : LinearMap.BilinForm.toMatrix (Pi.basisFun ℤ (Fin 2))
        (Matrix.toBilin' (Witness.twist a b) - (Matrix.toBilin' (Witness.twist a b)).flip) =
        Witness.twist a b - (Witness.twist a b)ᵀ := by
      ext i j
      simp [Matrix.toBilin'_single]
    rw [h, Witness.det_twist_sub_transpose]
    exact isUnit_one⟩

/-- The rational form of a genus one matrix. -/
theorem ratForm_twistForm (a b : ℤ) :
    ratForm (twistForm a b).form =
      Matrix.toBilin' ((Witness.twist a b).map (Int.cast : ℤ → ℚ)) := by
  show Matrix.toBilin' ((LinearMap.BilinForm.toMatrix' (Matrix.toBilin' (Witness.twist a b))).map
    (Int.cast : ℤ → ℚ)) = _
  rw [LinearMap.BilinForm.toMatrix'_toBilin']

end AbstractSeifertForm

namespace Knot.AlgebraicConcordanceGroup

open AbstractSeifertForm

/-- A finite sum of classes is the class of a form whose rational form is the sum. -/
theorem exists_mk_eq_sum : ∀ (n : ℕ) (U : Fin n → AbstractSeifertForm),
    ∃ W : AbstractSeifertForm, mk W = ∑ i, mk (U i) ∧
      ∃ e : (∀ i, Fin (U i).rank → ℚ) ≃ₗ[ℚ] (Fin W.rank → ℚ),
        ∀ x y, ratForm W.form (e x) (e y) = piForm (fun i => ratForm (U i).form) x y := by
  intro n
  induction n with
  | zero =>
    intro U
    exact ⟨AbstractSeifertForm.zero, (Finset.sum_empty).symm.trans (by rw [Finset.univ_eq_empty]),
      LinearEquiv.ofSubsingleton _ _, fun x y => by
        rw [piForm_apply, Finset.univ_eq_empty, Finset.sum_empty,
          Subsingleton.elim (α := Fin 0 → ℚ) (LinearEquiv.ofSubsingleton _ _ x) 0, map_zero,
          LinearMap.zero_apply]⟩
  | succ n ih =>
    intro U
    obtain ⟨W, hW, e, he⟩ := ih fun i => U i.succ
    refine ⟨add (U 0) W, ?_, ?_⟩
    · rw [Fin.sum_univ_succ, ← hW]
      rfl
    let g : (∀ i, Fin (U i).rank → ℚ) ≃ₗ[ℚ]
        (Fin (U 0).rank → ℚ) × ∀ i : Fin n, Fin (U i.succ).rank → ℚ :=
      { toFun := fun x => (x 0, fun i => x i.succ)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun x => Fin.cons x.1 x.2
        left_inv := fun x => funext fun i => by cases i using Fin.cases <;> rfl
        right_inv := fun x => rfl }
    refine ⟨g ≪≫ₗ (LinearEquiv.refl ℚ _).prodCongr e ≪≫ₗ ratSplit (U 0).rank W.rank, fun x y => ?_⟩
    rw [piForm_apply, Fin.sum_univ_succ]
    refine (ratForm_add (U 0) W _ _).trans ?_
    show ratForm (U 0).form (x 0) (y 0) + ratForm W.form (e _) (e _) = _
    rw [he, piForm_apply]

/-- **A sum of classes vanishes exactly when the sum of the rational forms has a metaboliser.** -/
theorem sum_eq_zero_iff {o : Type*} [Fintype o] (U : o → AbstractSeifertForm) :
    ∑ i, mk (U i) = 0 ↔ HasMetaboliser (piForm fun i => ratForm (U i).form) := by
  let σ := (Fintype.equivFin o).symm
  obtain ⟨W, hW, e, he⟩ := exists_mk_eq_sum _ fun i => U (σ i)
  rw [← σ.sum_comp, ← hW, mk_eq_zero_iff_hasMetaboliser]
  let P : (∀ i, Fin (U (σ i)).rank → ℚ) ≃ₗ[ℚ] ∀ i, Fin (U i).rank → ℚ :=
    LinearEquiv.piCongrLeft ℚ (fun i => Fin (U i).rank → ℚ) σ
  have hP : ∀ x i, P x (σ i) = x i := fun x i =>
    Equiv.piCongrLeft_apply_apply (fun i => Fin (U i).rank → ℚ) σ x i
  have hPf : ∀ x y, piForm (fun i => ratForm (U i).form) (P x) (P y) =
      piForm (fun i => ratForm (U (σ i)).form) x y := fun x y => by
    rw [piForm_apply, piForm_apply, ← σ.sum_comp]
    simp only [hP]
  exact ⟨fun h => h.of_equiv (e.symm ≪≫ₗ P) fun x y => by
      rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, hPf, ← he, e.apply_symm_apply,
        e.apply_symm_apply],
    fun h => h.of_equiv (P.symm ≪≫ₗ e) fun x y => by
      rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, he, ← hPf, P.apply_symm_apply,
        P.apply_symm_apply]⟩

/-- A sum of classes of genus one matrices vanishes exactly when the block matrix has a
metaboliser. -/
theorem sum_twist_eq_zero_iff {o : Type*} [Fintype o] [DecidableEq o] (a b : o → ℤ) :
    ∑ i, mk (twistForm (a i) (b i)) = 0 ↔ HasMetaboliser (Matrix.toBilin'
      ((blockDiagonal' fun i => Witness.twist (a i) (b i)).map (Int.cast : ℤ → ℚ))) := by
  rw [sum_eq_zero_iff]
  let e : (∀ i, Fin (twistForm (a i) (b i)).rank → ℚ) ≃ₗ[ℚ] ((Σ _ : o, Fin 2) → ℚ) :=
    { toFun := fun x p => x p.1 p.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun x i j => x ⟨i, j⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have he : ∀ x y, Matrix.toBilin' ((blockDiagonal' fun i => Witness.twist (a i) (b i)).map
      (Int.cast : ℤ → ℚ)) (e x) (e y) =
      piForm (fun i => ratForm (twistForm (a i) (b i)).form) x y := fun x y => by
    rw [piForm_apply, Matrix.toBilin'_apply', blockDiagonal'_map _ _ Int.cast_zero,
      Witness.dotProduct_blockDiagonal'_mulVec]
    exact Finset.sum_congr rfl fun i _ => by
      rw [ratForm_twistForm]
      exact (Matrix.toBilin'_apply' _ _ _).symm
  exact ⟨fun h => h.of_equiv e he, fun h => h.of_equiv e.symm fun x y => by
    rw [← he, e.apply_symm_apply, e.apply_symm_apply]⟩

/-- **The signature homomorphism**, with kernel killed by four. -/
theorem exists_hom_four_nsmul
    (hFS : ∀ (K : Type) [Field K] [NumberField K] (x : K), (∀ v : K →+* ℝ, 0 < v x) →
      ∃ a b c d, x = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) :
    ∃ Φ : AlgebraicConcordanceGroup →+ (ℂ →₀ ℤ), ∀ x, Φ x = 0 → (4 : ℕ) • x = 0 := by
  let f : AlgebraicConcordanceGroup → (ℂ →₀ ℤ) :=
    Quotient.lift (fun U => formInvariant (ratForm U.form)) fun U V h =>
      formInvariant_eq_of_witt U.isAdmissible_ratForm V.isAdmissible_ratForm
        ((isAlgebraicallyConcordant_iff_witt _ _).1 h)
  have hadd : ∀ x y, f (x + y) = f x + f y := by
    rintro ⟨U⟩ ⟨V⟩
    show formInvariant (ratForm (add U V).form) = formInvariant _ + formInvariant _
    rw [← formInvariant_prod U.isAdmissible_ratForm V.isAdmissible_ratForm]
    refine formInvariant_eq_of_witt (add U V).isAdmissible_ratForm
      (U.isAdmissible_ratForm.prod V.isAdmissible_ratForm) ?_
    exact (Witt.of_equiv (ratSplit U.rank V.rank) (ratForm_add U V)).symm
  refine ⟨AddMonoidHom.mk' f hadd, ?_⟩
  rintro ⟨U⟩ h
  have h4 := hasMetaboliser_four_of_formInvariant_eq_zero hFS U.isAdmissible_ratForm h
  have := (sum_eq_zero_iff fun _ : Fin 4 => U).2 h4
  rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at this

/-- The group is countable. -/
instance instCountable : Countable AlgebraicConcordanceGroup := by
  have : Countable AbstractSeifertForm := by
    refine Function.Injective.countable
      (f := fun U : AbstractSeifertForm =>
        (⟨U.rank, LinearMap.BilinForm.toMatrix' U.form⟩ : Σ n, Fin n → Fin n → ℤ)) ?_
    rintro ⟨m, V, hV⟩ ⟨n, W, hW⟩ h
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
    cases LinearMap.BilinForm.toMatrix'.injective (eq_of_heq h)
    rfl
  exact Quotient.countable

end Knot.AlgebraicConcordanceGroup
