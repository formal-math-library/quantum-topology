import Canon.Algebra.Vertex.FreeBoson.Prym
import Canon.Lemmas.ComplementaryLemmas.PrymPropagator.DoubleCover
import Canon.Lemmas.ComplementaryLemmas.PrymPropagator.Torus
import Mathlib.Data.Set.Card

open Complex Set Matrix TopologicalRecursion FreeBoson RiemannSurface
open scoped Real ContDiff Manifold

noncomputable section

namespace PrymSanity

open ComplementaryLemmas ComplementaryLemmas.PrymPropagator

/-- The intersection form `(a, b)·(c, d) = ad - bc` of the torus on `ℤ²`, `A = (1, 0)`,
`B = (0, 1)`. -/
def torusPairing : ℤ × ℤ →+ ℤ × ℤ →+ ℤ :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => x.1 * y.2 - x.2 * y.1)
    fun a b => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    fun a b => AddMonoidHom.ext fun y => show (a + b).1 * y.2 - (a + b).2 * y.1 =
      (a.1 * y.2 - a.2 * y.1) + (b.1 * y.2 - b.2 * y.1) by
        simp only [Prod.fst_add, Prod.snd_add]; ring

/-- The `A`-cycle of the torus. -/
abbrev torusA : Fin 1 → ℤ × ℤ := ![(1, 0)]

/-- The `B`-cycle of the torus. -/
abbrev torusB : Fin 1 → ℤ × ℤ := ![(0, 1)]

/-- `π_*(a, b) = (a, 2b)`: the push-forward of the connected double cover of the torus unwrapping
the `B`-direction. -/
def torusCoverPush : ℤ × ℤ →+ ℤ × ℤ :=
  AddMonoidHom.mk' (fun x => (x.1, 2 * x.2)) fun a b => Prod.ext rfl (mul_add 2 a.2 b.2)

/-- The straight path `s ↦ c s` in `ℂ`. -/
def linePath (c : ℂ) : ℝ → ℂ := fun s => c * s

theorem deriv_linePath (c : ℂ) (t : ℝ) : deriv (linePath c) t = c := by
  have h : HasDerivAt (linePath c) (c * ((1 : ℝ) : ℂ)) t :=
    (hasDerivAt_id' (x := t)).ofReal_comp.const_mul c
  rw [h.deriv, ofReal_one, mul_one]

theorem integralAlong_linePath (c : ℂ) : integralAlong (fun _ => (1 : ℂ)) (linePath c) = c := by
  simp only [integralAlong, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    Function.id_comp, one_mul, deriv_linePath, intervalIntegral.integral_const, sub_zero,
    one_smul]

theorem neg_comp_linePath (c : ℂ) : (Neg.neg : ℂ → ℂ) ∘ linePath c = linePath (-c) := by
  funext s; simp [linePath, neg_mul]

/-- On the torus with the canonical twist (cut along `A`), the field is double-valued around `B`.
Catalogue: qt-not-twist-structure-delta-epsilon. -/
theorem monodromy_canonical_B :
    TwistStructure.monodromy torusPairing torusA torusB (TwistStructure.canonical 0) (0, 1) = 1 :=
  by decide

/-- On the torus with the canonical twist (cut along `A`), the field is single-valued around `A`.
Catalogue: qt-not-twist-structure-delta-epsilon. -/
theorem monodromy_canonical_A :
    TwistStructure.monodromy torusPairing torusA torusB (TwistStructure.canonical 0) (1, 0) = 0 :=
  by decide

/-- For every twist on the torus, the basis-cycle monodromy is the intersection with the branch
cycle: around `A` it is `2ε`, around `B` it is `2δ`.
Catalogue: qt-not-twist-structure-delta-epsilon. -/
theorem cycleMonodromy_eq_monodromy (x y : ZMod 2) :
    TwistStructure.cycleMonodromy (![x], ![y]) (Sum.inl 0) =
        TwistStructure.monodromy torusPairing torusA torusB (![x], ![y]) (1, 0) ∧
      TwistStructure.cycleMonodromy (![x], ![y]) (Sum.inr 0) =
        TwistStructure.monodromy torusPairing torusA torusB (![x], ![y]) (0, 1) := by
  revert x y; decide

/-- Every fibre of the double cover has exactly two points.
Catalogue: qt-con-unramified-double-cover-associated-to-a-twisted-sector. -/
theorem doubleCover_ncard_fibre {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {g : ℕ} {A B : Fin g → ℝ → X} {s : TwistStructure g}
    (D : TwistDoubleCover X A B s) (x : D.Cover) : {y | D.proj y = D.proj x}.ncard = 2 := by
  have h : {y | D.proj y = D.proj x} = {x, D.involution x} := by
    ext y
    refine ⟨fun hy => ?_, ?_⟩
    · rcases D.eq_or_eq_involution x y hy with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    rintro (rfl | rfl)
    · rfl
    · exact D.proj_involution x
  rw [h, ncard_pair (D.involution_ne x).symm]

/-- Every point of the base `Σ` has exactly two preimages (false for the empty cover).
Catalogue: qt-con-unramified-double-cover-associated-to-a-twisted-sector. -/
theorem doubleCover_ncard_preimage {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {g : ℕ} {A B : Fin g → ℝ → X} {s : TwistStructure g}
    (D : TwistDoubleCover X A B s) (x : X) : {y | D.proj y = x}.ncard = 2 := by
  obtain ⟨y, rfl⟩ := D.surjective_proj x
  exact doubleCover_ncard_fibre D y

/-- For the canonical twist, a lift of `A_g` closes up and a lift of `B_g` ends on the other sheet.
Catalogue: qt-con-unramified-double-cover-associated-to-a-twisted-sector. -/
theorem doubleCover_canonical_lift {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {n : ℕ} {A B : Fin (n + 1) → ℝ → X}
    (D : TwistDoubleCover X A B (TwistStructure.canonical n)) (γ δ : ℝ → D.Cover)
    (hγ : ContinuousOn γ (Icc 0 1)) (hγA : ∀ r ∈ Icc (0 : ℝ) 1, D.proj (γ r) = A (Fin.last n) r)
    (hδ : ContinuousOn δ (Icc 0 1)) (hδB : ∀ r ∈ Icc (0 : ℝ) 1, D.proj (δ r) = B (Fin.last n) r) :
    γ 1 = γ 0 ∧ δ 1 = D.involution (δ 0) := by
  have h1 : ((1 : ZMod 2)).val = 1 := rfl
  refine ⟨?_, ?_⟩
  · simpa [TwistStructure.cycleMonodromy, TwistStructure.canonical] using
      D.lift_monodromy (Sum.inl (Fin.last n)) γ hγ hγA
  · simpa [TwistStructure.cycleMonodromy, TwistStructure.canonical, h1] using
      D.lift_monodromy (Sum.inr (Fin.last n)) δ hδ hδB

/-- A family that is a reindexed `ℤ`-basis and has the standard pairings is a symplectic basis. -/
theorem isSymplecticBasis_of_basis {g : ℕ} {ι H : Type*} [AddCommGroup H] (φ : H →+ H →+ ℤ)
    (A B : Fin g → H) (b : Module.Basis ι ℤ H) (σ : Fin g ⊕ Fin g ≃ ι)
    (hb : Sum.elim A B = b ∘ σ) (hAA : ∀ i j, φ (A i) (A j) = 0)
    (hBB : ∀ i j, φ (B i) (B j) = 0) (hAB : ∀ i j, φ (A i) (B j) = if i = j then 1 else 0) :
    IsSymplecticBasis φ A B :=
  ⟨hb ▸ b.linearIndependent.comp σ σ.injective,
    by rw [hb, EquivLike.range_comp]; exact b.span_eq, hAA, hBB, hAB⟩

/-- The connected double cover of the torus unwrapping `B` (`π_*(a, b) = (a, 2b)`, `t_* = id`)
carries the adapted canonical basis `Ã_1 = (1, 0)`, `2B̃_1 = (0, 1)` for the standard form
`(a, b)·(c, d) = ad - bc`.
Catalogue: qt-con-homology-basis-on-the-double-cover-adapted-to-the-branch-cyc. -/
theorem isAdaptedHomologyBasis_torus :
    IsAdaptedHomologyBasis torusCoverPush (AddMonoidHom.id (ℤ × ℤ)) torusPairing torusA torusB
      ![] ![] (1, 0) (0, 1) := by
  refine ⟨isSymplecticBasis_of_basis _ _ _ (Module.Basis.finTwoProd ℤ) finSumFinEquiv ?_
    ?_ ?_ ?_, fun i => i.elim0, fun i => i.elim0, by decide, by decide, rfl, rfl⟩
  · have h0 : finSumFinEquiv (m := 1) (n := 1) (Sum.inl 0) = 0 := rfl
    have h1 : finSumFinEquiv (m := 1) (n := 1) (Sum.inr 0) = 1 := rfl
    funext i; rcases i with i | i <;> fin_cases i <;> simp [Fin.append, Fin.addCases, h0, h1]
  all_goals intro i j; fin_cases i; fin_cases j; decide

/-- The trivial cover `π_* = id` admits no adapted basis with `2B̃_g = B`: the lift of `B_g`
must be traversed twice.
Catalogue: qt-con-homology-basis-on-the-double-cover-adapted-to-the-branch-cyc. -/
theorem not_isAdaptedHomologyBasis_id :
    ¬ IsAdaptedHomologyBasis (AddMonoidHom.id (ℤ × ℤ)) (AddMonoidHom.id (ℤ × ℤ)) torusPairing
      torusA torusB ![] ![] (1, 0) (0, 1) := fun h => absurd h.piStar_B2last (by decide)

/-- The index set `Ã_i, B̃_i, tÃ_i, tB̃_i (i < g), Ã_g, 2B̃_g` of the adapted family. -/
abbrev AdIdx (n : ℕ) : Type := ((Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n)) ⊕ Fin 2

/-- `H₁(Σ) = ℤ^{2g}` of the base, on the symplectic basis `A_i, B_i`. -/
abbrev HBase (n : ℕ) : Type := Fin (n + 1) ⊕ Fin (n + 1) → ℤ

/-- `H₁(Σ̃) = ℤ^{4g-2}` of the cover, on the adapted family. -/
abbrev HCover (n : ℕ) : Type := AdIdx n → ℤ

/-- The cycle `A_i` of the base. -/
def homA (n : ℕ) (i : Fin (n + 1)) : HBase n := Pi.basisFun ℤ _ (Sum.inl i)

/-- The cycle `B_i` of the base. -/
def homB (n : ℕ) (i : Fin (n + 1)) : HBase n := Pi.basisFun ℤ _ (Sum.inr i)

/-- The sheet interchange on the index set: `Ã_i ↔ tÃ_i`, `B̃_i ↔ tB̃_i`. -/
def idxSwap (n : ℕ) : AdIdx n ≃ AdIdx n := Equiv.sumCongr (Equiv.sumComm _ _) (Equiv.refl _)

/-- `t_*` on `H₁(Σ̃)`. -/
def tStar (n : ℕ) : HCover n →+ HCover n :=
  ((Pi.basisFun ℤ (AdIdx n)).constr ℤ fun j => Pi.basisFun ℤ _ (idxSwap n j)).toAddMonoidHom

/-- The images under `π_*` of the adapted family. -/
def piImage (n : ℕ) : AdIdx n → HBase n :=
  Sum.elim (Sum.elim (Sum.elim (homA n ∘ Fin.castSucc) (homB n ∘ Fin.castSucc))
    (Sum.elim (homA n ∘ Fin.castSucc) (homB n ∘ Fin.castSucc)))
    ![homA n (Fin.last n), 2 • homB n (Fin.last n)]

/-- `π_*` on `H₁(Σ̃)`. -/
def piStar (n : ℕ) : HCover n →+ HBase n :=
  ((Pi.basisFun ℤ (AdIdx n)).constr ℤ (piImage n)).toAddMonoidHom

/-- `Ã_i` in `H₁(Σ̃)`. -/
def covA (n : ℕ) (i : Fin n) : HCover n := Pi.basisFun ℤ _ (Sum.inl (Sum.inl (Sum.inl i)))

/-- `B̃_i` in `H₁(Σ̃)`. -/
def covB (n : ℕ) (i : Fin n) : HCover n := Pi.basisFun ℤ _ (Sum.inl (Sum.inl (Sum.inr i)))

/-- `Ã_g` in `H₁(Σ̃)`. -/
def covALast (n : ℕ) : HCover n := Pi.basisFun ℤ _ (Sum.inr 0)

/-- `2B̃_g` in `H₁(Σ̃)`. -/
def covB2Last (n : ℕ) : HCover n := Pi.basisFun ℤ _ (Sum.inr 1)

theorem constr_basisFun {n : ℕ} {M : Type} [AddCommGroup M] (f : AdIdx n → M) (j : AdIdx n) :
    ((Pi.basisFun ℤ (AdIdx n)).constr ℤ f).toAddMonoidHom (Pi.basisFun ℤ _ j) = f j :=
  by simp only [LinearMap.toAddMonoidHom_coe, Module.Basis.constr_basis]

theorem adaptedFamily_eq (n : ℕ) :
    adaptedFamily (tStar n) (covA n) (covB n) (covALast n) (covB2Last n) =
      ⇑(Pi.basisFun ℤ (AdIdx n)) := by
  funext j
  rcases j with ((i | i) | (i | i)) | i
  · rfl
  · rfl
  · show (Pi.basisFun ℤ (AdIdx n)).constr ℤ _ (Pi.basisFun ℤ _ _) = _
    rw [Module.Basis.constr_basis]; rfl
  · show (Pi.basisFun ℤ (AdIdx n)).constr ℤ _ (Pi.basisFun ℤ _ _) = _
    rw [Module.Basis.constr_basis]; rfl
  · fin_cases i <;> rfl

/-- `Fin (n + n + 1) ≃ (Fin n ⊕ Fin n) ⊕ Fin 1`: the handles `i < g`, their `t`-images, and `g`. -/
def splitIdx (n : ℕ) : Fin (n + n + 1) ≃ (Fin n ⊕ Fin n) ⊕ Fin 1 :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _))

/-- The index set `A`-side ⊕ `B`-side of the symplectic condition of `IsAdaptedHomologyBasis`
(`Ã_i, tÃ_i, Ã_g` and `B̃_i, tB̃_i, 2B̃_g`), matched with the index set of the adapted family. -/
def symIdx (n : ℕ) : Fin (n + n + 1) ⊕ Fin (n + n + 1) ≃ AdIdx n :=
  (Equiv.sumCongr (splitIdx n) (splitIdx n)).trans ((Equiv.sumSumSumComm _ _ _ _).trans
    (Equiv.sumCongr (Equiv.sumSumSumComm _ _ _ _) finSumFinEquiv))

/-- The Gram matrix of the standard form on `H₁(Σ̃)`: `[[0, 1], [-1, 0]]` in the order of
`symIdx`. -/
def stdGram (n : ℕ) : Matrix (AdIdx n) (AdIdx n) ℤ :=
  (fromBlocks 0 1 (-1) 0 : Matrix (Fin (n + n + 1) ⊕ Fin (n + n + 1)) _ ℤ).submatrix
    (symIdx n).symm (symIdx n).symm

/-- The standard intersection form of `H₁(Σ̃)`: `Ã_i · B̃_i = tÃ_i · tB̃_i = Ã_g · 2B̃_g = 1`, the
other pairings of the adapted family `0` up to antisymmetry. -/
def stdForm (n : ℕ) : HCover n →+ HCover n →+ ℤ :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => x ⬝ᵥ (stdGram n *ᵥ y))
    fun y y' => by simp only [mulVec_add, dotProduct_add])
    fun x x' => AddMonoidHom.ext fun y => by
      simp only [add_dotProduct, AddMonoidHom.mk'_apply, AddMonoidHom.add_apply]

theorem stdForm_single (n : ℕ) (j k : AdIdx n) :
    stdForm n (Pi.single j 1) (Pi.single k 1) = stdGram n j k := by
  simp only [stdForm, AddMonoidHom.mk'_apply, mulVec_single_one, single_one_dotProduct]
  rfl

theorem symFamily_eq (n : ℕ) :
    Sum.elim (Fin.append (Fin.append (covA n) (tStar n ∘ covA n)) ![covALast n])
      (Fin.append (Fin.append (covB n) (tStar n ∘ covB n)) ![covB2Last n]) =
      ⇑(Pi.basisFun ℤ (AdIdx n)) ∘ symIdx n := by
  funext x
  rcases x with j | j <;> induction j using Fin.addCases with
  | left k => induction k using Fin.addCases <;>
      simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply, Fin.append_left,
        Fin.append_right, covA, covB, tStar, constr_basisFun, symIdx, splitIdx,
        Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
        finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd] <;> rfl
  | right k =>
      rw [Subsingleton.elim k 0]
      simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply, Fin.append_right]
      simp [symIdx, splitIdx, covALast, covB2Last]
      rfl

/-- The adapted family is an adapted canonical homology basis for the standard form, for every
base genus `n + 1`.
Catalogue: qt-con-homology-basis-on-the-double-cover-adapted-to-the-branch-cyc. -/
theorem isAdaptedHomologyBasis_adapted (n : ℕ) :
    IsAdaptedHomologyBasis (piStar n) (tStar n) (stdForm n) (homA n) (homB n) (covA n) (covB n)
      (covALast n) (covB2Last n) where
  isSymplecticBasis := by
    have h := symFamily_eq n
    have hA := fun i => congrFun h (Sum.inl i)
    have hB := fun i => congrFun h (Sum.inr i)
    simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply] at hA hB
    refine isSymplecticBasis_of_basis _ _ _ _ (symIdx n) h ?_ ?_ ?_ <;> intro i j <;>
      simp [hA, hB, stdForm_single, stdGram, one_apply]
  piStar_A _ := constr_basisFun _ _
  piStar_B _ := constr_basisFun _ _
  piStar_Alast := constr_basisFun _ _
  piStar_B2last := constr_basisFun _ _
  tStar_Alast := constr_basisFun _ _
  tStar_B2last := constr_basisFun _ _

/-- `B̃_1 + Ã_2 - tÃ_2` in place of `B̃_1` (base genus three): a unimodular change of the
adapted family that keeps every `π_*`/`t_*` condition, since `π_*` kills `Ã_2 - tÃ_2`. -/
def shearedB : Fin 2 → HCover 2 :=
  ![covB 2 0 + covA 2 1 - tStar 2 (covA 2 1), covB 2 1]

/-- The sheared family is still `π_*`-compatible (`π_*(B̃_1 + Ã_2 - tÃ_2) = B_1`), but it is not
a canonical basis (`(B̃_1 + Ã_2 - tÃ_2) · B̃_2 = 1`), so it is not adapted: an adapted basis is
symplectic, not only a `π_*`/`t_*`-compatible `ℤ`-basis.
Catalogue: qt-con-homology-basis-on-the-double-cover-adapted-to-the-branch-cyc. -/
theorem not_isAdaptedHomologyBasis_sheared :
    (∀ i, piStar 2 (shearedB i) = homB 2 i.castSucc) ∧
      ¬ IsAdaptedHomologyBasis (piStar 2) (tStar 2) (stdForm 2) (homA 2) (homB 2) (covA 2)
        shearedB (covALast 2) (covB2Last 2) := by
  refine ⟨fun i => ?_, fun h => ?_⟩
  · fin_cases i <;>
      simp [shearedB, piStar, tStar, covA, covB, idxSwap, piImage]
  · have h01 := h.isSymplecticBasis.pairing_B_B (Fin.castAdd 1 (Fin.castAdd 2 0))
      (Fin.castAdd 1 (Fin.castAdd 2 1))
    simp only [Fin.append_left] at h01
    simp [shearedB, covA, covB, tStar, idxSwap, stdForm_single] at h01
    revert h01
    decide

theorem isAdaptedHomologyBasis_genusTwo :
    IsAdaptedHomologyBasis (piStar 1) (tStar 1) (stdForm 1) (homA 1) (homB 1) (covA 1) (covB 1)
      (covALast 1) (covB2Last 1) :=
  isAdaptedHomologyBasis_adapted 1

/-- `dz` is odd under `z ↦ -z`: `(-)^* dz = -dz`.
Catalogue: qt-def-prym-differentials. -/
theorem pullbackForm_neg_one (p : ℂ) : pullbackForm (Neg.neg : ℂ → ℂ) (fun _ => 1) p = -1 := by
  simp only [pullbackForm, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, Function.id_comp, Function.comp_id, id_eq, one_mul, deriv_neg']

/-- `dz` is a Prym differential for `z ↦ -z` on `ℂ`.
Catalogue: qt-def-prym-differentials. -/
theorem isPrymDifferential_neg_one : IsPrymDifferential (Neg.neg : ℂ → ℂ) (fun _ => 1) := by
  have hc : ∀ p : ℂ, chartCoeff (fun _ => (1 : ℂ)) p = fun _ => 1 := fun p => by
    funext z
    simp only [chartCoeff, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, Function.id_comp, one_mul, deriv_id]
  unfold IsPrymDifferential IsFirstKind IsMeromorphicForm
  refine ⟨⟨fun p => ?_, fun p => ?_⟩, pullbackForm_neg_one⟩
  · rw [hc]; exact analyticAt_const.meromorphicAt
  · rw [hc]; exact analyticAt_const.meromorphicOrderAt_nonneg

/-- A nonzero form is never a Prym differential for the identity: `dz` is not odd under `id`.
Catalogue: qt-def-prym-differentials. -/
theorem not_isPrymDifferential_id : ¬ IsPrymDifferential (id : ℂ → ℂ) (fun _ => 1) := by
  intro h
  have h0 := h.2 0
  simp only [pullbackForm, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, Function.id_comp, id_eq, one_mul, deriv_id] at h0
  norm_num at h0

/-- On `ℂ` with `t = -id`, `v = dz`, `Ã = [0, 1]`, `B̃ = [0, i]`: the Prym periods are `2` and
`2i`, so `Π = (i)`.
Catalogue: qt-def-prym-differentials. -/
theorem prymPeriodMatrix_line :
    prymPeriodMatrix (Neg.neg : ℂ → ℂ) ![linePath 1] ![linePath I] ![fun _ => 1] = !![I] := by
  have prymPeriod_linePath : ∀ c : ℂ,
      prymPeriod (Neg.neg : ℂ → ℂ) (fun _ => 1) (linePath c) = 2 * c := fun c => by
    rw [prymPeriod, neg_comp_linePath, integralAlong_linePath, integralAlong_linePath]; ring
  have hA : (of fun i j : Fin 1 => prymPeriod (Neg.neg : ℂ → ℂ) (![fun _ => (1 : ℂ)] j)
      (![linePath 1] i)) = !![2] := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp [prymPeriod_linePath]
  have hB : (of fun i j : Fin 1 => prymPeriod (Neg.neg : ℂ → ℂ) (![fun _ => (1 : ℂ)] j)
      (![linePath I] i)) = !![2 * I] := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp [prymPeriod_linePath]
  have hinv : (!![(2 : ℂ)])⁻¹ = !![1 / 2] := inv_eq_right_inv (by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp only [Matrix.mul_apply, Fin.sum_univ_one, of_apply, cons_val_zero, one_apply_eq]
    norm_num)
  rw [prymPeriodMatrix, hA, hB, hinv]
  ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp only [Matrix.mul_apply, Fin.sum_univ_one, of_apply, cons_val_zero]
  ring

/-- Degenerate witness: `n = 0` on `ℂ` with `t = id`, where every Prym differential vanishes
(`id^*η = η = -η`). It shows the fields are jointly satisfiable, nothing more.
Catalogue: qt-def-prym-differentials. -/
theorem isPrymBasis_id_zero : IsPrymBasis (id : ℂ → ℂ) (![] : Fin 0 → ℝ → ℂ) ![] := by
  refine ⟨fun i => i.elim0, fun η hη => ⟨![], Filter.Eventually.of_forall fun p => ?_⟩,
    fun i => i.elim0⟩
  have h := hη.2 p
  simp only [pullbackForm, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, Function.comp_id, id_eq, deriv_id, mul_one] at h
  rw [Fin.sum_univ_zero]
  linear_combination h / 2

/-- The un-halved `dz` on `ℂ` with `t = -id`, `Ã = [0, 1]` has Prym period `2`, so it is not a
normalized Prym basis: the normalization is `δ_ij` for the difference of periods.
Catalogue: qt-def-prym-differentials. -/
theorem not_isPrymBasis_neg_one :
    ¬ IsPrymBasis (Neg.neg : ℂ → ℂ) ![linePath 1] ![fun _ => 1] := by
  intro h
  have h0 := h.prymPeriod_A 0 0
  simp only [Matrix.cons_val_zero, if_true] at h0
  rw [prymPeriod, neg_comp_linePath, integralAlong_linePath, integralAlong_linePath] at h0
  norm_num at h0

/-- Two copies of `dz` on `ℂ` with `t = -id`, `Ã_1 = Ã_2 = [0, ½]`: every Prym period is `1`, so
the diagonal conditions hold but the off-diagonal `δ_12 = 0` fails; not a normalized basis.
Catalogue: qt-def-prym-differentials. -/
theorem not_isPrymBasis_offDiagonal :
    ¬ IsPrymBasis (Neg.neg : ℂ → ℂ) ![linePath (1 / 2), linePath (1 / 2)]
      ![fun _ => 1, fun _ => 1] := by
  intro h
  have h01 := h.prymPeriod_A 0 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, zero_ne_one,
    if_false] at h01
  rw [prymPeriod, neg_comp_linePath, integralAlong_linePath, integralAlong_linePath] at h01
  norm_num at h01

/-- The `B`-period `Π e` is zero on the Prym variety of `Π = (i)`.
Catalogue: qt-def-prym-variety. -/
theorem prymVariety_I_eq_zero : (QuotientAddGroup.mk (fun _ => I) : PrymVariety !![I]) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).mpr (AddMonoidHom.mem_range.mpr ⟨(0, fun _ => 1), by
    funext i; rw [Subsingleton.elim i 0]; simp⟩)

/-- The `A`-periods `ℤ^{g-1}` vanish on every Prym variety.
Catalogue: qt-def-prym-variety. -/
theorem prymVariety_one_eq_zero {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) :
    (QuotientAddGroup.mk (fun _ => 1) : PrymVariety P) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).mpr (AddMonoidHom.mem_range.mpr ⟨(fun _ => 1, 0), by
    funext i; simp⟩)

/-- The half-period `½` is not a period of the Prym variety of `Π = (i)`.
Catalogue: qt-def-prym-variety. -/
theorem prymVariety_half_ne_zero :
    (QuotientAddGroup.mk (fun _ => (1 / 2 : ℂ)) : PrymVariety !![I]) ≠ 0 := by
  intro h
  obtain ⟨⟨m, k⟩, hmk⟩ := AddMonoidHom.mem_range.mp ((QuotientAddGroup.eq_zero_iff _).mp h)
  have h0 := congrArg (fun v : Fin 1 → ℂ => (v 0).re) hmk
  simp at h0
  have h2 : ((2 * m 0 : ℤ) : ℝ) = 1 := by push_cast; linarith
  have h3 : 2 * m 0 = 1 := by exact_mod_cast h2
  omega

/-- The printed formula, without the integral over the twisted handle, is the case `a = 0`.
Catalogue: qt-con-twisted-propagator-f-t-and-twisted-prime-form-e-t. -/
theorem twistedPrimeForm_zero {Y : Type*} (E : Y → Y → ℂ) (t : Y → Y) (τgg : ℂ) (z w : Y) :
    twistedPrimeForm E t τgg 0 z w = E z w / E z (t w) * cexp (-(1 / 2) * I * π * τgg) := by
  rw [twistedPrimeForm]
  congr 2
  simp only [Pi.zero_apply]
  ring

/-- Genus-zero check: `E = z - w`, `t = -id`, `τ_gg = i`, `a = 0` give the constant factor
`e^{-½ iπ · i} = e^{π/2}` and `E_t(2, 1) = (1 / 3) e^{π/2}`; with `a = id` there is one more factor
`e^{iπ(2 - 1)} = -1`.
Catalogue: qt-con-twisted-propagator-f-t-and-twisted-prime-form-e-t. -/
theorem twistedPrimeForm_example :
    twistedPrimeForm (fun z w : ℂ => z - w) Neg.neg I 0 2 1 = cexp (π / 2) / 3 ∧
      twistedPrimeForm (fun z w : ℂ => z - w) Neg.neg I id 2 1 = -cexp (π / 2) / 3 := by
  have h : -(1 / 2) * I * (π : ℂ) * I = π / 2 := by
    linear_combination -(π / 2 : ℂ) * I_sq
  have h' : I * (π : ℂ) * (2 - 1) - 1 / 2 * I * π * I = π / 2 + π * I := by
    linear_combination -(π / 2 : ℂ) * I_sq
  refine ⟨by rw [twistedPrimeForm_zero, h]; ring, ?_⟩
  simp only [twistedPrimeForm, id, h', Complex.exp_add, exp_pi_mul_I]
  ring

/-- One turn `b` around the closed lift of twice the `B`-cycle of the twisted handle leaves the
twisted prime form as it is. The Abelian integral `a` of this handle grows by `τ_gg` between the
sheets and by `2 τ_gg` in the turn, which multiplies a prime form by `c · e^{-2πi(a z - a w)}`.
Catalogue: qt-con-twisted-propagator-f-t-and-twisted-prime-form-e-t. -/
theorem twistedPrimeForm_turn {Y : Type*} {E : Y → Y → ℂ} {t b : Y → Y} {τgg c : ℂ} {a : Y → ℂ}
    (hc : c ≠ 0) (hE : ∀ z w, E (b z) w = c * cexp (-2 * π * I * (a z - a w)) * E z w)
    (ht : ∀ w, a (t w) = a w + τgg) (hb : ∀ z, a (b z) = a z + 2 * τgg) (z w : Y) :
    twistedPrimeForm E t τgg a (b z) w = twistedPrimeForm E t τgg a z w := by
  have h1 : cexp (-2 * π * I * (a z - a w)) =
      cexp (-2 * π * I * (a z - a (t w))) * cexp (-2 * π * I * τgg) := by
    rw [← Complex.exp_add, ht]
    congr 1
    ring
  have h2 : cexp (I * π * (a (b z) - a w) - 1 / 2 * I * π * τgg) =
      cexp (I * π * (a z - a w) - 1 / 2 * I * π * τgg) * cexp (2 * π * I * τgg) := by
    rw [← Complex.exp_add, hb]
    congr 1
    ring
  have h3 : cexp (-2 * π * I * τgg) * cexp (2 * π * I * τgg) = 1 := by
    rw [← Complex.exp_add, show -2 * π * I * τgg + 2 * π * I * τgg = 0 by ring, Complex.exp_zero]
  rw [twistedPrimeForm, hE, hE, h1, h2, twistedPrimeForm]
  rw [show c * (cexp (-2 * π * I * (a z - a (t w))) * cexp (-2 * π * I * τgg)) * E z w =
    c * cexp (-2 * π * I * (a z - a (t w))) * (cexp (-2 * π * I * τgg) * E z w) by ring,
    mul_div_mul_left _ _ (mul_ne_zero hc (exp_ne_zero _)), mul_div_assoc]
  linear_combination (E z w / E z (t w)) * cexp (I * π * (a z - a w) - 1 / 2 * I * π * τgg) * h3

/-- On the torus `ℂ / (ℤ + τ ℤ)` with the double cover `ℂ / (ℤ + 2τ ℤ)` the twisted prime form is
`i θ₁ / θ₄`.
Catalogue: qt-con-twisted-propagator-f-t-and-twisted-prime-form-e-t. -/
theorem twistedPrimeForm_torus (τ z w : ℂ) :
    twistedPrimeForm (fun z w => thetaOne (2 * τ) (z - w)) (· + τ) τ id z w =
      I * (thetaOne (2 * τ) (z - w) / thetaFour (2 * τ) (z - w)) := by
  have h := thetaOne_sub_half (2 * τ) (z - w)
  rw [show z - w - 2 * τ / 2 = z - (w + τ) by ring] at h
  have he : cexp (π * I * (z - w - 2 * τ / 4)) = cexp (I * π * (z - w) - 1 / 2 * I * π * τ) := by
    congr 1
    ring
  have h0 := exp_ne_zero (I * π * (z - w) - 1 / 2 * I * π * τ)
  rw [twistedPrimeForm, h, he]
  simp only [id]
  generalize cexp (I * π * (z - w) - 1 / 2 * I * π * τ) = e at h0 ⊢
  rw [show -I * e * thetaFour (2 * τ) (z - w) = e * (-I * thetaFour (2 * τ) (z - w)) by ring,
    div_mul_eq_mul_div, mul_comm _ e, mul_div_mul_left _ _ h0, neg_mul, div_neg,
    div_mul_eq_div_div_swap, div_I]
  ring

/-- The twisted prime form of the torus belongs to the double cover `ℂ / (ℤ + 2τ ℤ)`, up to a sign.
Catalogue: qt-con-twisted-propagator-f-t-and-twisted-prime-form-e-t. -/
theorem twistedPrimeForm_torus_periods (τ z w : ℂ) :
    twistedPrimeForm (fun z w => thetaOne (2 * τ) (z - w)) (· + τ) τ id (z + 1) w =
        -twistedPrimeForm (fun z w => thetaOne (2 * τ) (z - w)) (· + τ) τ id z w ∧
      twistedPrimeForm (fun z w => thetaOne (2 * τ) (z - w)) (· + τ) τ id (z + 2 * τ) w =
        twistedPrimeForm (fun z w => thetaOne (2 * τ) (z - w)) (· + τ) τ id z w := by
  constructor
  · rw [twistedPrimeForm, show z + 1 - w = z - w + 1 by ring,
      show z + 1 - (w + τ) = z - (w + τ) + 1 by ring, thetaOne_add_one, thetaOne_add_one,
      neg_div_neg_eq, twistedPrimeForm, ← mul_neg]
    congr 1
    rw [← mul_neg_one, ← exp_pi_mul_I, ← Complex.exp_add]
    congr 1
    simp only [id]
    ring
  · refine twistedPrimeForm_turn (b := (· + 2 * τ)) (c := -cexp (-π * I * (2 * τ)))
      (neg_ne_zero.2 (exp_ne_zero _)) (fun z w => ?_) (fun _ => rfl) (fun _ => rfl) z w
    rw [show z + 2 * τ - w = z - w + 2 * τ by ring, thetaOne_add_period, neg_mul _ (cexp _),
      ← Complex.exp_add]
    congr 3
    simp only [id]
    ring

/-- The change of the sheet turns the twisted prime form of the torus into its inverse, up to the
sign.
Catalogue: qt-con-twisted-propagator-f-t-and-twisted-prime-form-e-t. -/
theorem twistedPrimeForm_torus_sheet (τ z w : ℂ) :
    twistedPrimeForm (fun z w => thetaOne (2 * τ) (z - w)) (· + τ) τ id (z + τ) w =
      -(twistedPrimeForm (fun z w => thetaOne (2 * τ) (z - w)) (· + τ) τ id z w)⁻¹ := by
  have h := thetaOne_add_period (2 * τ) (z - (w + τ))
  rw [show z - (w + τ) + 2 * τ = z + τ - w by ring,
    show -π * I * (2 * τ + 2 * (z - (w + τ))) = -(I * π * (z - w) + I * π * (z - w)) by ring,
    Complex.exp_neg, Complex.exp_add] at h
  have h1 : I * π * (z + τ - w) - 1 / 2 * I * π * τ = I * π * (z - w) + 1 / 2 * I * π * τ := by ring
  simp only [twistedPrimeForm, id]
  rw [h, h1, show z + τ - (w + τ) = z - w by ring, Complex.exp_sub, Complex.exp_add]
  have he := exp_ne_zero (I * π * (z - w))
  have he' := exp_ne_zero (1 / 2 * I * π * τ)
  field_simp

/-- On the torus `ℂ / (ℤ + τ ℤ)`, with the prime form `θ₁(z - w)`, the propagator is
`|θ₁(z - w)|² exp[-2π (Im(z - w))² / Im τ]`.
Catalogue: qt-con-twisted-propagator-f-t-and-twisted-prime-form-e-t. -/
theorem bosonPropagator_torus (τ z w : ℂ) :
    bosonPropagator !![τ] (fun z : ℂ => ![z]) (fun z w => thetaOne τ (z - w)) z w =
      ‖thetaOne τ (z - w)‖ ^ 2 * Real.exp (-2 * π * ((z - w).im ^ 2 / τ.im)) := by
  have hm : (!![τ].map im)⁻¹ = !![τ.im⁻¹] := by
    rw [inv_subsingleton]
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp
  rw [bosonPropagator, hm]
  congr 3
  simp [dotProduct, mulVec]
  ring

/-- The propagator of the torus is a function on the torus.
Catalogue: qt-con-twisted-propagator-f-t-and-twisted-prime-form-e-t. -/
theorem bosonPropagator_torus_periodic {τ : ℂ} (hτ : 0 < τ.im) (z w : ℂ) :
    bosonPropagator !![τ] (fun z : ℂ => ![z]) (fun z w => thetaOne τ (z - w)) (z + 1) w =
        bosonPropagator !![τ] (fun z : ℂ => ![z]) (fun z w => thetaOne τ (z - w)) z w ∧
      bosonPropagator !![τ] (fun z : ℂ => ![z]) (fun z w => thetaOne τ (z - w)) (z + τ) w =
        bosonPropagator !![τ] (fun z : ℂ => ![z]) (fun z w => thetaOne τ (z - w)) z w := by
  simp only [bosonPropagator_torus]
  rw [show z + 1 - w = z - w + 1 by ring, show z + τ - w = z - w + τ by ring]
  exact ⟨torusPropagator_add_one τ _, torusPropagator_add_period hτ _⟩

/-- The torus `ℂ / (ℤ + 2τ ℤ)` is a double cover of `ℂ / (ℤ + τ ℤ)`, and the twisted propagator is
`|θ₁ / θ₄|²`.
Catalogue: qt-con-twisted-propagator-f-t-and-twisted-prime-form-e-t. -/
theorem twistedPropagator_torus {τ : ℂ} (hτ : 0 < τ.im) (z w : ℂ) :
    twistedPropagator !![2 * τ] (fun z : ℂ => ![z]) (fun z w => thetaOne (2 * τ) (z - w)) (· + τ)
      z w = ‖thetaOne (2 * τ) (z - w) / thetaFour (2 * τ) (z - w)‖ ^ 2 :=
  propagator_div hτ (bosonPropagator_torus (2 * τ)) z w

/-- The twisted field changes its sign with the sheet: the twisted propagator turns into its
inverse, if the propagator of the cover is the same at `t z, t w` as at `z, w`.
Catalogue: qt-con-twisted-propagator-f-t-and-twisted-prime-form-e-t. -/
theorem twistedPropagator_involution {Y J : Type*} [Fintype J] [DecidableEq J] {τ : Matrix J J ℂ}
    {u : Y → J → ℂ} {E : Y → Y → ℂ} {t : Y → Y} (ht : Function.Involutive t)
    (h : ∀ z w, bosonPropagator τ u E (t z) (t w) = bosonPropagator τ u E z w) (z w : Y) :
    twistedPropagator τ u E t (t z) w = (twistedPropagator τ u E t z w)⁻¹ ∧
      twistedPropagator τ u E t z (t w) = (twistedPropagator τ u E t z w)⁻¹ := by
  simp only [twistedPropagator, inv_div, ht w, h]
  refine ⟨?_, trivial⟩
  rw [← h (t z) w, ht z]

/-- The twisted propagator in the form of the source. The handles of the double cover come in pairs,
exchanged by `t`, and one more, which `t` fixes. In this basis the period matrix has the blocks
`a, b, c; b, a, c; cᵀ, cᵀ, 2 τ_gg`, and the Prym period matrix is `Π = a - b`. The vector `U(z)`
consists of the integrals from `t z` to `z` of the Prym differentials `½ (ω_i - ω_{t i})`.
Catalogue: qt-con-twisted-propagator-f-t-and-twisted-prime-form-e-t. -/
theorem twistedPropagator_eq_prym {n : ℕ} {Y : Type*} {a b : Matrix (Fin n) (Fin n) ℂ}
    {c : Fin n → ℂ} {τgg : ℂ} (ha : a.IsSymm) (hb : b.IsSymm)
    (hdet : IsUnit ((coverMatrix a b c (2 * τgg)).map im).det)
    {u : Y → (Fin n ⊕ Fin n) ⊕ Fin 1 → ℂ} {t : Y → Y} {k : (Fin n ⊕ Fin n) ⊕ Fin 1 → ℂ}
    (hu : ∀ z j, u (t z) j = u z (exchange n j) + k j)
    (hk : ∀ j, k j + k (exchange n j) = coverMatrix a b c (2 * τgg) j (.inr 0))
    {U : Y → Fin n → ℂ} (hU : ∀ z i, U z i = ((u z (.inl (.inl i)) - u z (.inl (.inr i))) -
      (u (t z) (.inl (.inl i)) - u (t z) (.inl (.inr i)))) / 2) (E : Y → Y → ℂ) (z w : Y) :
    twistedPropagator (coverMatrix a b c (2 * τgg)) u E t z w =
      ‖twistedPrimeForm E t τgg (fun z => u z (.inr 0)) z w‖ ^ 2 *
        Real.exp (4 * π * ((fun i => (U z i).im) ⬝ᵥ ((a - b).map im)⁻¹ *ᵥ
          fun i => (U w i).im)) := by
  have h := div_eq_prym (Equiv.refl _) ha hb rfl hdet hu hk
    (F := bosonPropagator (coverMatrix a b c (2 * τgg)) u E) (fun _ _ => rfl) hU z w
  have hexp : ‖cexp (I * π * (u z (.inr 0) - u w (.inr 0)) - 1 / 2 * I * π * τgg)‖ ^ 2 =
      Real.exp (-2 * π * (u z (.inr 0) - u w (.inr 0)).im + π * τgg.im) := by
    rw [Complex.norm_exp, ← Real.exp_nat_mul]
    congr 1
    simp
    ring
  rw [twistedPropagator, h, twistedPrimeForm, norm_mul, mul_pow, hexp]
  simp only [Equiv.refl_symm, Equiv.refl_apply]
  ring

/-- `2 Re(-½ iπR w) = πR Im w`: the real form of the printed `-½ iπR w + c.c.`. -/
theorem two_mul_re_soliton (R : ℝ) (w : ℂ) :
    2 * (-(1 / 2) * I * π * R * w).re = π * R * w.im := by
  have h : -(1 / 2) * I * (π : ℂ) * (R : ℂ) * w = ((π * R / 2 : ℝ) : ℂ) * (-I * w) := by
    push_cast; ring
  rw [h, re_ofReal_mul, neg_mul, Complex.neg_re, I_mul_re, neg_neg]; ring

/-- With `Π = (i)`, `R = 1`, `u = z`: the soliton of winding `n = 1` is `φ_cl(1) = π`, its change
along the `Ã`-period `u ↦ u + e`.
Catalogue: qt-con-classical-soliton-part-of-the-twisted-field-phi-cl. -/
theorem classicalSoliton_winding_n :
    classicalSoliton 1 !![I] (fun z : ℂ => ![z]) 0 ![1] 1 = π := by
  have hm : (!![I] : Matrix (Fin 1) (Fin 1) ℂ).map im = 1 := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp
  have hc : (!![I] : Matrix (Fin 1) (Fin 1) ℂ).map (starRingEnd ℂ) = !![-I] := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp
  unfold classicalSoliton
  rw [two_mul_re_soliton, hm, hc]
  simp [dotProduct]

/-- With `Π = (i)`, `R = 1`, `u = z`: the soliton of winding `m = 1` is `φ_cl(i) = π`, its change
along the `B̃`-period `u ↦ u + Π e`; with the prefactor `+½ i` the value would be `-π`.
Catalogue: qt-con-classical-soliton-part-of-the-twisted-field-phi-cl. -/
theorem classicalSoliton_winding_m :
    classicalSoliton 1 !![I] (fun z : ℂ => ![z]) ![1] 0 I = π := by
  have hm : (!![I] : Matrix (Fin 1) (Fin 1) ℂ).map im = 1 := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp
  have hc : (!![I] : Matrix (Fin 1) (Fin 1) ℂ).map (starRingEnd ℂ) = !![-I] := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp
  unfold classicalSoliton
  rw [two_mul_re_soliton, hm, hc]
  simp [dotProduct]

/-- With `Π = (1 + i)` (real part not `0`), `R = 1`, `u = z`: the soliton of winding `n = 1`,
`m = 0` does not change along the `B̃`-period `u ↦ u + Π e`: `φ_cl(1 + i) = 0`. This is the
conjugate on `Π`: with `m - Π n` in place of `m - Π̄ n` the value would be `-2π`.
Catalogue: qt-con-classical-soliton-part-of-the-twisted-field-phi-cl. -/
theorem classicalSoliton_B_period_conj :
    classicalSoliton 1 !![1 + I] (fun z : ℂ => ![z]) 0 ![1] (1 + I) = 0 := by
  have hm : (!![1 + I] : Matrix (Fin 1) (Fin 1) ℂ).map im = 1 := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp
  have hc : (!![1 + I] : Matrix (Fin 1) (Fin 1) ℂ).map (starRingEnd ℂ) = !![1 - I] := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp [sub_eq_add_neg]
  unfold classicalSoliton
  rw [two_mul_re_soliton, hm, hc]
  simp [dotProduct]

/-- The characteristic `(γ, 0)` of the `τ`-theta at `γ = 0` is `0`. -/
theorem snoc_zero_zero (n : ℕ) :
    (Fin.snoc (α := fun _ => ℤ) (0 : Fin n → ℤ) 0 : Fin (n + 1) → ℤ) = 0 := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact Fin.snoc_last _ _
  · exact Fin.snoc_castSucc _ _ j

/-- At `γ = 0` the classical factor is `ϑ(0 | 2Π) / ϑ[0; 0 ⋯ 0 ½](0 | 2τ)`: zero characteristic
on the `Π`-theta, `β = ½` on the twisted handle only on the `τ`-theta.
Catalogue: qt-def-classical-factor-c-epsilon-delta. -/
theorem classicalFactor_zero {n : ℕ} (τ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (P : Matrix (Fin n) (Fin n) ℂ) :
    classicalFactor τ P 0 = riemannThetaChar (2 • P) 0 0 0 /
      riemannThetaChar (2 • τ) (Pi.single (Fin.last n) 1) 0 0 := by
  rw [classicalFactor, snoc_zero_zero]

/-- Genus one: the Prym variety is a point, there is no `γ` to choose, `ϑ(0 | 2Π) = 1`, so
`c = 1 / ϑ[0; ½](0 | 2τ)`.
Catalogue: qt-def-classical-factor-c-epsilon-delta. -/
theorem classicalFactor_genus_one (τ : Matrix (Fin 1) (Fin 1) ℂ)
    (P : Matrix (Fin 0) (Fin 0) ℂ) (γ : Fin 0 → ℤ) :
    classicalFactor τ P γ = (riemannThetaChar (2 • τ) (fun _ => 1) 0 0)⁻¹ := by
  have h : riemannThetaChar (2 • P) 0 0 0 = 1 := by
    rw [riemannThetaChar, tsum_fintype]; simp
  have h1 : (Pi.single (Fin.last 0) 1 : Fin 1 → ℤ) = fun _ => 1 := by
    funext i; fin_cases i; simp
  rw [Subsingleton.elim γ 0, classicalFactor, h, snoc_zero_zero, h1, one_div]

/-- Genus one: `c = (Σ_k (-1)^k e^{2πiτk²})⁻¹`, the series of `ϑ[0; ½](0 | 2τ)`; the sign
`(-1)^k` pins `β = ½`, `α = 0`, and the exponent pins the doubling `2τ`.
Catalogue: qt-def-classical-factor-c-epsilon-delta. -/
theorem classicalFactor_genus_one_series (τ : Matrix (Fin 1) (Fin 1) ℂ)
    (P : Matrix (Fin 0) (Fin 0) ℂ) (γ : Fin 0 → ℤ) :
    classicalFactor τ P γ = (∑' k : ℤ, (-1) ^ k * cexp (2 * π * I * τ 0 0 * k ^ 2))⁻¹ := by
  rw [classicalFactor_genus_one, riemannThetaChar,
    ← (Equiv.funUnique (Fin 1) ℤ).symm.tsum_eq]
  congr 1
  refine tsum_congr fun k => ?_
  have hk : cexp (k * (π * I)) = (-1) ^ k := by rw [exp_int_mul, exp_pi_mul_I]
  rw [← hk, ← Complex.exp_add]
  congr 1
  simp only [Fin.sum_univ_one, Equiv.funUnique_symm_apply, Pi.zero_apply, Int.cast_zero,
    zero_div, add_zero, Matrix.smul_apply, nsmul_eq_mul]
  simp [uniqueElim]
  ring

/-- Genus two at `γ = 0`: `c = Σ_k e^{2πiΠk²} / Σ_{k ∈ ℤ²} (-1)^{k₂} e^{2πi k·τ·k}`. The numerator
has no sign (the `Π`-theta has `β = 0`), the denominator the sign of the twisted handle
only (`β = (0, ½)`); the all-`½` reading would give `(-1)^k` above and `(-1)^{k₁ + k₂}` below.
Catalogue: qt-def-classical-factor-c-epsilon-delta. -/
theorem classicalFactor_genus_two_series (τ : Matrix (Fin 2) (Fin 2) ℂ)
    (P : Matrix (Fin 1) (Fin 1) ℂ) :
    classicalFactor τ P 0 = (∑' k : ℤ, cexp (2 * π * I * P 0 0 * k ^ 2)) /
      ∑' k : Fin 2 → ℤ, (-1 : ℂ) ^ k 1 * cexp (2 * π * I * ∑ i, ∑ j, (k i : ℂ) * τ i j * k j) := by
  rw [classicalFactor_zero]
  unfold riemannThetaChar
  congr 1
  · rw [← (Equiv.funUnique (Fin 1) ℤ).symm.tsum_eq]
    refine tsum_congr fun k => ?_
    congr 1
    simp [Matrix.smul_apply, uniqueElim]
    ring
  · refine tsum_congr fun k => ?_
    have hk : cexp (k 1 * (π * I)) = (-1) ^ k 1 := by rw [exp_int_mul, exp_pi_mul_I]
    rw [← hk, ← Complex.exp_add]
    congr 1
    simp [Fin.sum_univ_two, Matrix.smul_apply, Pi.single_apply]
    ring

/-- Genus two at the characteristic `γ = ½` (`γ = ![1]`):
`c = Σ_k e^{2πiΠ(k + ½)²} / Σ_{k ∈ ℤ²} (-1)^{k₂} e^{2πi (k + (½, 0))·τ·(k + (½, 0))}`. The shift
`γ` enters the numerator and the first slot of the denominator; the sign stays on the twisted
handle. A declaration that ignored `γ` would have the series of `classicalFactor_genus_two_series`.
Catalogue: qt-def-classical-factor-c-epsilon-delta. -/
theorem classicalFactor_genus_two_series_half (τ : Matrix (Fin 2) (Fin 2) ℂ)
    (P : Matrix (Fin 1) (Fin 1) ℂ) :
    classicalFactor τ P ![1] = (∑' k : ℤ, cexp (2 * π * I * P 0 0 * (k + 1 / 2) ^ 2)) /
      ∑' k : Fin 2 → ℤ, (-1 : ℂ) ^ k 1 * cexp (2 * π * I *
        ∑ i, ∑ j, (k i + ![1 / 2, 0] i : ℂ) * τ i j * (k j + ![1 / 2, 0] j)) := by
  have hs : (Fin.snoc (α := fun _ => ℤ) ![1] 0 : Fin 2 → ℤ) = ![1, 0] := by
    funext i; fin_cases i <;> rfl
  rw [classicalFactor, hs]
  unfold riemannThetaChar
  congr 1
  · rw [← (Equiv.funUnique (Fin 1) ℤ).symm.tsum_eq]
    refine tsum_congr fun k => ?_
    congr 1
    simp [Matrix.smul_apply, uniqueElim]
    ring
  · refine tsum_congr fun k => ?_
    have hk : cexp (k 1 * (π * I)) = (-1) ^ k 1 := by rw [exp_int_mul, exp_pi_mul_I]
    rw [← hk, ← Complex.exp_add]
    congr 1
    simp [Fin.sum_univ_two, Matrix.smul_apply, Pi.single_apply]
    ring

end PrymSanity
