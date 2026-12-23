/-
Type D structures of repeated words.
-/
import Canon.Lemmas.BorderedFloer.CurveExistence.Reduction
import Canon.Lemmas.BorderedFloer.CurveUniqueness.Merge
import Canon.Lemmas.BorderedFloer.CurveUniqueness.Repetition
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Unwinding repeated words

A word repeated several times with a local system has the same type D structure as the word with
the local system that moves each sheet to the next one and applies the given automorphism after
the last.

## Main definitions

* `BorderedFloer.CurveUniqueness.windMatrix`: the local system of an unwound repetition.

## Main statements

* `BorderedFloer.CurveUniqueness.isHomotopyEquivalent_of_renaming`: renaming generators.
* `BorderedFloer.CurveUniqueness.isHomotopyEquivalent_repeatWord`: unwinding repetitions.
-/

noncomputable section

namespace BorderedFloer.CurveUniqueness

open TorusAlgebra CurveClassification

/-- Structures that differ by the names of their generators only are homotopy equivalent. -/
theorem isHomotopyEquivalent_of_renaming {G G' : Type*} [Fintype G] [DecidableEq G] [Fintype G']
    [DecidableEq G'] {N : TypeD G} {N' : TypeD G'} (e : G ≃ G')
    (hi : ∀ x, N'.idem (e x) = N.idem x) (hδ : ∀ x y, N'.δ (e x) (e y) = N.δ x y) :
    N.IsHomotopyEquivalent N' := by
  have hi' : ∀ z, N.idem (e.symm z) = N'.idem z := fun z => by rw [← hi, e.apply_symm_apply]
  have hN' : N'.δ = N.δ.submatrix e.symm e.symm :=
    Matrix.ext fun a b => by rw [Matrix.submatrix_apply, ← hδ, e.apply_symm_apply,
      e.apply_symm_apply]
  have hid : N'.idMatrix = N.idMatrix.submatrix e.symm e.symm := by
    rw [TypeD.idMatrix, TypeD.idMatrix, Matrix.submatrix_diagonal_equiv]
    exact congrArg _ (funext fun z => congrArg ι (hi' z).symm)
  refine ⟨N.idMatrix.submatrix id e.symm, N.idMatrix.submatrix e.symm id, 0, 0, fun x z => ?_,
    fun z x => ?_, fun a b => by simp, fun a b => by simp, ?_, ?_, ?_, ?_⟩
  · rw [← hi']
    exact isCompatible_idMatrix x (e.symm z)
  · rw [← hi']
    exact isCompatible_idMatrix (e.symm z) x
  · rw [hN', Matrix.submatrix_mul_equiv, idMatrix_mul isCompatible_δ,
      ← Matrix.submatrix_id_id N.δ, ← Matrix.submatrix_mul _ _ id id e.symm Function.bijective_id,
      mul_idMatrix isCompatible_δ, Matrix.submatrix_id_id]
    exact CurveExistence.add_self _
  · rw [hN', Matrix.submatrix_mul_equiv, mul_idMatrix isCompatible_δ,
      ← Matrix.submatrix_id_id N.δ, ← Matrix.submatrix_mul _ _ e.symm id id Function.bijective_id,
      idMatrix_mul isCompatible_δ, Matrix.submatrix_id_id]
    exact CurveExistence.add_self _
  · rw [Matrix.submatrix_mul_equiv, idMatrix_mul isCompatible_idMatrix, Matrix.submatrix_id_id]
    simp
  · rw [← Matrix.submatrix_mul _ _ e.symm id e.symm Function.bijective_id,
      idMatrix_mul isCompatible_idMatrix, hid]
    simp

variable {l s n : ℕ}

/-- The letters of a repetition as sheets of letters of the word. -/
def sheetEquiv (l s : ℕ) : Fin (s + 1) × Fin (l + 1) ≃ Fin (l + s * (l + 1) + 1) :=
  finProdFinEquiv.trans (finCongr (by ring))

/-- A sheet shows the word. -/
theorem repeatWord_sheetEquiv (v : Fin (l + 1) → ZMod 4) (a : Fin (s + 1)) (j : Fin (l + 1)) :
    repeatWord v s (sheetEquiv l s (a, j)) = v j :=
  congrArg v (Fin.ext (by
    simp [sheetEquiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]))

/-- The following letter is on the same sheet or starts the next one. -/
theorem sheetEquiv_add_one (a : Fin (s + 1)) (j : Fin (l + 1)) :
    sheetEquiv l s (a, j) + 1 = sheetEquiv l s (if j = Fin.last l then a + 1 else a, j + 1) := by
  refine Fin.ext ?_
  have hj := j.isLt
  have ha := a.isLt
  by_cases h : j = Fin.last l
  · subst h
    by_cases h' : a = Fin.last s
    · subst h'
      simp only [sheetEquiv, Equiv.trans_apply, if_true, Fin.last_add_one, Fin.val_add,
        finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val, Fin.val_last, Fin.val_one']
      simp [show l + (l + 1) * s + 1 = l + s * (l + 1) + 1 by ring]
    · have hlt : (a : ℕ) < s := Fin.val_lt_last h'
      simp only [sheetEquiv, Equiv.trans_apply, if_true, Fin.last_add_one,
        finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val]
      rw [Fin.val_add_one_of_lt (Fin.lt_def.2 (by simp; nlinarith)),
        Fin.val_add_one_of_lt (Fin.lt_def.2 hlt)]
      simp
      ring
  · have hlt : (j : ℕ) < l := Fin.val_lt_last h
    simp only [sheetEquiv, Equiv.trans_apply, if_neg h, finCongr_apply, Fin.val_cast,
      finProdFinEquiv_apply_val]
    rw [Fin.val_add_one_of_lt (Fin.lt_def.2 (by simp; nlinarith)),
      Fin.val_add_one_of_lt (Fin.lt_def.2 hlt)]
    simp
    ring

/-- The last letter is the last one of the last sheet. -/
theorem arcMatrix_sheetEquiv (Φ : GL (Fin n) (ZMod 2)) (a : Fin (s + 1)) (j : Fin (l + 1)) :
    arcMatrix Φ (sheetEquiv l s (a, j)) = if j = Fin.last l then arcMatrix Φ a else 1 := by
  have hlast : Fin.last (l + s * (l + 1)) = sheetEquiv l s (Fin.last s, Fin.last l) :=
    Fin.ext (by simp [sheetEquiv]; ring)
  simp only [arcMatrix, hlast, (sheetEquiv l s).injective.eq_iff, Prod.mk.injEq]
  by_cases h : j = Fin.last l <;> simp [h]

/-- The sheets moved on by one, with the local system after the last. -/
def windProd (s : ℕ) (Φ : GL (Fin n) (ZMod 2)) :
    (Matrix (Fin (s + 1) × Fin n) (Fin (s + 1) × Fin n) (ZMod 2))ˣ where
  val := Matrix.of fun x y => if x.1 = y.1 + 1 then (arcMatrix Φ y.1).1 x.2 y.2 else 0
  inv := Matrix.of fun x y => if y.1 = x.1 + 1 then ((arcMatrix Φ x.1)⁻¹).1 x.2 y.2 else 0
  val_inv := by
    ext ⟨a, p⟩ ⟨c, q⟩
    simp only [Matrix.mul_apply, Matrix.of_apply]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (a - 1)
      (fun b _ hb => Finset.sum_eq_zero fun z _ => by
        rw [if_neg (fun h => hb (eq_sub_of_add_eq h.symm)), zero_mul]) (by simp)]
    simp only [sub_add_cancel, if_true]
    by_cases hac : c = a
    · subst hac
      simp only [if_true]
      rw [← Matrix.mul_apply, ← Units.val_mul, mul_inv_cancel]
      simp [Matrix.one_apply]
    · simp [hac, Ne.symm hac]
  inv_val := by
    ext ⟨a, p⟩ ⟨c, q⟩
    simp only [Matrix.mul_apply, Matrix.of_apply]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (a + 1)
      (fun b _ hb => Finset.sum_eq_zero fun z _ => by
        rw [if_neg hb, zero_mul]) (by simp)]
    simp only [if_true, add_left_inj]
    by_cases hac : a = c
    · subst hac
      simp only [if_true]
      rw [← Matrix.mul_apply, ← Units.val_mul, inv_mul_cancel]
      simp [Matrix.one_apply]
    · simp [hac]

/-- The local system of an unwound repetition. -/
def windMatrix (s : ℕ) (Φ : GL (Fin n) (ZMod 2)) : GL (Fin ((s + 1) * n)) (ZMod 2) :=
  Units.map (Matrix.reindexAlgEquiv (ZMod 2) (ZMod 2)
    finProdFinEquiv).toRingEquiv.toRingHom.toMonoidHom (windProd s Φ)

/-- The transport along an arc of the word agrees with that along the arcs of the repetition. -/
theorem arcMatrix_windMatrix (Φ : GL (Fin n) (ZMod 2)) (j : Fin (l + 1)) (a a' : Fin (s + 1))
    (p q : Fin n) :
    (arcMatrix (windMatrix s Φ) j).1 (finProdFinEquiv (a', q)) (finProdFinEquiv (a, p)) =
      (if a' = if j = Fin.last l then a + 1 else a then
        (arcMatrix Φ (sheetEquiv l s (a, j))).1 q p else 0) ∧
    ((arcMatrix (windMatrix s Φ) j)⁻¹).1 (finProdFinEquiv (a', q)) (finProdFinEquiv (a, p)) =
      (if a = if j = Fin.last l then a' + 1 else a' then
        ((arcMatrix Φ (sheetEquiv l s (a', j)))⁻¹).1 q p else 0) := by
  rw [arcMatrix_sheetEquiv, arcMatrix_sheetEquiv]
  by_cases h : j = Fin.last l
  · constructor <;> simp [arcMatrix, h, windMatrix, windProd]
  · constructor <;>
      simp only [arcMatrix, h, if_false, inv_one, Units.val_one, Matrix.one_apply,
        EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] <;>
      split_ifs <;> simp_all

/-- The generators of a repetition as generators of the word. -/
def unwindEquiv (l s n : ℕ) :
    Fin (l + s * (l + 1) + 1) × Fin n ≃ Fin (l + 1) × Fin ((s + 1) * n) :=
  (((sheetEquiv l s).symm.trans (Equiv.prodComm _ _)).prodCongr (Equiv.refl _)).trans
    ((Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr finProdFinEquiv))

/-- The arrows of the unwound word are those of the repetition. -/
theorem wordArrows_unwindEquiv {v : Fin (l + 1) → ZMod 4} (hv : IsReducedWord v)
    (Φ : GL (Fin n) (ZMod 2)) (x y : Fin (l + s * (l + 1) + 1) × Fin n) :
    wordArrows v (windMatrix s Φ) (unwindEquiv l s n x) (unwindEquiv l s n y) =
      wordArrows (repeatWord v s) Φ x y := by
  obtain ⟨x, p⟩ := x
  obtain ⟨y, q⟩ := y
  obtain ⟨⟨a, j⟩, rfl⟩ := (sheetEquiv l s).surjective x
  obtain ⟨⟨a', j'⟩, rfl⟩ := (sheetEquiv l s).surjective y
  refine Subtype.ext (Matrix.ext fun σ τ => ?_)
  have hun : ∀ b i z, unwindEquiv l s n (sheetEquiv l s (b, i), z) =
      (i, finProdFinEquiv (b, z)) := fun b i z => by simp [unwindEquiv]
  rw [hun, hun, coe_wordArrows hv, coe_wordArrows (isReducedWord_repeatWord hv s),
    ← (sheetEquiv l s).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [sheetEquiv_add_one, repeatWord_sheetEquiv, EmbeddingLike.apply_eq_iff_eq,
    Prod.mk.injEq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_add_distrib, (arcMatrix_windMatrix Φ i a a' p q).1,
    (arcMatrix_windMatrix Φ i a a' p q).2]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Finset.sum_eq_single a (fun b _ hb => if_neg fun h => hb h.1.1.symm) (by simp)]
    split_ifs <;> grind
  · rw [Finset.sum_eq_single a' (fun b _ hb => if_neg fun h => hb h.2.1.1.symm) (by simp)]
    split_ifs <;> grind

/-- A family of repetitions has the type D structure of the words with the wound local systems. -/
theorem isHomotopyEquivalent_repeatWord {r : ℕ} {l rk : Fin r → ℕ} (s : Fin r → ℕ)
    (v : ∀ c, Fin (l c + 1) → ZMod 4) (hv : ∀ c, IsReducedWord (v c))
    (Φ : ∀ c, GL (Fin (rk c)) (ZMod 2)) :
    (wordTypeD (fun c => repeatWord (v c) (s c)) (fun c => isReducedWord_repeatWord (hv c) _)
        Φ).IsHomotopyEquivalent
      (wordTypeD v hv fun c => windMatrix (s c) (Φ c)) := by
  refine isHomotopyEquivalent_of_renaming
    (Equiv.sigmaCongrRight fun c => unwindEquiv (l c) (s c) (rk c)) (fun x => ?_) ?_
  · obtain ⟨c, i, p⟩ := x
    obtain ⟨⟨a, j⟩, rfl⟩ := (sheetEquiv (l c) (s c)).surjective i
    simp [wordTypeD, unwindEquiv, repeatWord_sheetEquiv]
  · rintro ⟨c, x⟩ ⟨d, y⟩
    rcases eq_or_ne c d with rfl | hcd
    · simpa [wordTypeD] using wordArrows_unwindEquiv (hv c) (Φ c) x y
    · simp [wordTypeD, Matrix.blockDiagonal'_apply_ne _ _ _ hcd]

end BorderedFloer.CurveUniqueness
