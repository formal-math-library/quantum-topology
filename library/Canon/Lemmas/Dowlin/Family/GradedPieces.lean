/-
Gradings of the vertex pieces of the resolution and of the equivalences into them.
-/
import Canon.Lemmas.Dowlin.Family.GradedOps
import Canon.Lemmas.Dowlin.Family.Pieces
import Canon.Lemmas.Dowlin.Family.Signs

/-!
# Gradings of vertex pieces

The pieces of the resolution of a graded family are graded by `Dowlin.Family.pieceGrading`.  A
graded equivalence from a model into a piece gives one from the value of the model at a choice, or
from its cone at the block, into the piece of one more block; from the extension of a cone by a
pair a graded equivalence leads into the cone of the extension.

## Main declarations

* `Dowlin.Family.pieceGrading`.
* `Dowlin.Family.exists_isGraded_equivalence_zero`, and the steps
  `Dowlin.Family.Equivalence.IsGraded.exists_succ_evalAt`,
  `Dowlin.Family.Equivalence.IsGraded.exists_succ_cone`,
  `Dowlin.Family.Equivalence.IsGraded.exists_succ_negFamily_cone`.
* `Dowlin.Family.IsGraded.exists_equivalence_pair_cone`.
-/

open MvPolynomial Function Matrix

namespace Dowlin

variable {K : Type*} [CommRing K] {σ : Type*} {m : ℕ}

namespace Family

variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {F : Family (MvPolynomial σ K) m ι} {g : (Fin m → Bool) → ι → ℤ} {κ : MvPolynomial σ K}

/-- The grading of a piece. -/
def pieceGrading (g : (Fin m → Bool) → ι → ℤ) (crossing : Fin m → Bool) (k : ℕ) (hk : k ≤ m)
    {v : Fin k → Bool} (c : Fin m → Bool) (x : Piece (ι := ι) crossing k hk v) : ℤ :=
  resGrading g crossing k hk c x.1

variable (crossing : Fin m → Bool)

/-- A graded family is, before any resolution, equivalent to its only piece. -/
theorem exists_isGraded_equivalence_zero (hF : F.IsGraded g) (v : Fin 0 → Bool) :
    ∃ E : Equivalence F (F.pieceFamily κ crossing 0 (Nat.zero_le m) v),
      E.IsGraded g (pieceGrading g crossing 0 (Nat.zero_le m)) := by
  refine ⟨F.equivalenceReindex ((Equiv.uniqueProd ι (Fin 0 → Fin 3)).symm.trans
    (Equiv.subtypeUnivEquiv fun _ => funext fun j => j.elim0).symm), ?_⟩
  refine ⟨hF, ?_, fun c x y => ?_⟩
  · exact ⟨fun c x y => (hF.mat c _ _).of_eq (by simp [pieceGrading, resGrading]),
      fun c j x => (hF.gauge c j _).of_eq (by simp [pieceGrading, resGrading]), hF.slope⟩
  · exact (IsTotalDegree.one_apply (g c) _ _).of_eq (by simp [pieceGrading, resGrading])

variable {crossing} {k : ℕ} (hk : k + 1 ≤ m) {v : Fin (k + 1) → Bool}

omit [Fintype ι] [DecidableEq ι] in
/-- The grading of an index of the piece of one more block. -/
theorem pieceGrading_extendPiece (c : Fin m → Bool) (a : Fin 3)
    (ha : slotBit (crossing ⟨k, hk⟩) a = v (Fin.last k))
    (x : Piece (ι := ι) crossing k (Nat.le_of_succ_le hk) (v ∘ Fin.castSucc)) :
    pieceGrading g crossing (k + 1) hk c (extendPiece crossing hk v a ha x) =
      pieceGrading g crossing k (Nat.le_of_succ_le hk)
          (update c ⟨k, hk⟩ (slotChoice (crossing ⟨k, hk⟩) a)) x +
        slotShift (crossing ⟨k, hk⟩) a := by
  simp only [pieceGrading, resGrading_succ, extendPiece, Equiv.symm_apply_apply, slotGrading]

/-- A constant can be added to a grading. -/
theorem IsGraded.add_const (hF : F.IsGraded g) (a : ℤ) : F.IsGraded fun c x => g c x + a :=
  ⟨fun c x y => (hF.mat c x y).of_eq (by ring), fun c j x => (hF.gauge c j x).of_eq (by ring),
    hF.slope⟩

namespace Equivalence.IsGraded

variable {N : Family (MvPolynomial σ K) m ι'} {g' : (Fin m → Bool) → ι' → ℤ}
  {E : Equivalence N (F.pieceFamily κ crossing k (Nat.le_of_succ_le hk) (v ∘ Fin.castSucc))}

/-- The grading of the target can be replaced by an equal one. -/
theorem congr_right {G : Family (MvPolynomial σ K) m ι} {E : Equivalence N G}
    {g'' : (Fin m → Bool) → ι → ℤ} (h : E.IsGraded g' g) (hg : ∀ c x, g c x = g'' c x) :
    E.IsGraded g' g'' :=
  (funext₂ hg : g = g'') ▸ h

omit [Fintype ι'] [DecidableEq ι'] in
/-- The signs between two halves have degree zero. -/
theorem isTotalDegree_halfSign (x : ι' ⊕ ι') :
    IsTotalDegree 0 (C (Sum.elim (fun _ => 1) (fun _ => -1) x : MvPolynomial σ K) :
      MvPolynomial (Fin m) (MvPolynomial σ K)) := by
  rcases x with x | x <;> simp only [Sum.elim_inl, Sum.elim_inr, map_neg, map_one]
  exacts [IsTotalDegree.one, IsTotalDegree.one.neg]

/-- A constant can be added to the two gradings of an equivalence. -/
theorem add_const {G : Family (MvPolynomial σ K) m ι} {E : Equivalence N G}
    (h : E.IsGraded g' g) (a : ℤ) :
    E.IsGraded (fun c x => g' c x + a) fun c y => g c y + a :=
  ⟨h.source.add_const a, h.target.add_const a, fun c x y => (h.map c x y).of_eq (by ring)⟩

variable (h : E.IsGraded g' (pieceGrading g crossing k (Nat.le_of_succ_le hk)))
  (hκ : IsTotalDegree 0 (C κ : MvPolynomial (Fin m) (MvPolynomial σ K)))

include h hκ

/-- **A model of a piece gives a model of the next one, at a block with the bit of the crossing.** -/
theorem exists_succ_evalAt (hv : v (Fin.last k) = crossing ⟨k, hk⟩) :
    ∃ E' : Equivalence (N.evalAt κ ⟨k, hk⟩ (!crossing ⟨k, hk⟩))
        (F.pieceFamily κ crossing (k + 1) hk v),
      E'.IsGraded (fun c => g' (update c ⟨k, hk⟩ (!crossing ⟨k, hk⟩)))
        (pieceGrading g crossing (k + 1) hk) := by
  obtain ⟨a, key, hc, hs⟩ : ∃ a, (∀ d, slotBit (crossing ⟨k, hk⟩) d = v (Fin.last k) ↔ d = a) ∧
      slotChoice (crossing ⟨k, hk⟩) a = (!crossing ⟨k, hk⟩) ∧
      slotShift (crossing ⟨k, hk⟩) a = 0 := by
    rw [hv]
    cases crossing ⟨k, hk⟩
    · exact ⟨0, fun d => by fin_cases d <;> simp [slotBit], rfl, rfl⟩
    · exact ⟨2, fun d => by fin_cases d <;> simp [slotBit], rfl, rfl⟩
  rw [F.pieceFamily_succ_evalAt κ crossing hk v a hv key]
  refine ⟨(E.evalAt κ _ _).trans (equivalenceReindex _ (oneEquiv crossing hk v a key)),
    ((h.evalAt hκ _ _).trans
      (isGraded_equivalenceReindex (h.target.evalAt hκ _ _) _)).congr_right fun c z => ?_⟩
  obtain ⟨x, rfl⟩ := (oneEquiv crossing hk v a key).surjective z
  rw [Equiv.symm_apply_apply, oneEquiv_apply, pieceGrading_extendPiece, hc, hs, add_zero]

/-- **A model of a piece gives a model of the next one, at a negative block with the bit zero.** -/
theorem exists_succ_cone (hs : crossing ⟨k, hk⟩ = true) (hv : v (Fin.last k) = false) :
    ∃ E' : Equivalence (N.cone κ ⟨k, hk⟩) (F.pieceFamily κ crossing (k + 1) hk v),
      E'.IsGraded (coneGrading g' ⟨k, hk⟩) (pieceGrading g crossing (k + 1) hk) := by
  have key : ∀ d, slotBit (crossing ⟨k, hk⟩) d = v (Fin.last k) ↔ d = 0 ∨ d = 1 := by
    intro d
    rw [hs, hv]
    fin_cases d <;> simp [slotBit]
  rw [F.pieceFamily_succ_cone κ crossing hk v hs key]
  refine ⟨(E.cone κ _).trans (equivalenceReindex _ (coneEquiv crossing hk v 0 1 (by decide) key)),
    ((h.cone hκ _).trans (isGraded_equivalenceReindex (h.target.cone hκ _) _)).congr_right
      fun c z => ?_⟩
  obtain ⟨x, rfl⟩ := (coneEquiv crossing hk v 0 1 (by decide) key).surjective z
  rw [Equiv.symm_apply_apply, coneEquiv_apply]
  rcases x with x | x <;>
    simp [pieceGrading_extendPiece, coneGrading, hs, slotChoice, slotShift]

/-- **A model of a piece gives a model of the next one, at a positive block with the bit one.** -/
theorem exists_succ_negFamily_cone (hs : crossing ⟨k, hk⟩ = false)
    (hv : v (Fin.last k) = true) :
    ∃ E' : Equivalence ((N.cone κ ⟨k, hk⟩).twist (Sum.elim (fun _ => 1) fun _ => -1)
        halfSign_mul_self).negFamily (F.pieceFamily κ crossing (k + 1) hk v),
      E'.IsGraded (fun c x => coneGrading g' ⟨k, hk⟩ c x - 1)
        (pieceGrading g crossing (k + 1) hk) := by
  have key : ∀ d, slotBit (crossing ⟨k, hk⟩) d = v (Fin.last k) ↔ d = 2 ∨ d = 1 := by
    intro d
    rw [hs, hv]
    fin_cases d <;> simp [slotBit]
  rw [F.pieceFamily_succ_negFamily_cone κ crossing hk v hs key]
  have hd := ((h.cone hκ ⟨k, hk⟩).twist halfSign_mul_self halfSign_mul_self
    isTotalDegree_halfSign isTotalDegree_halfSign).negFamily.add_const (-1)
  refine ⟨((E.cone κ _).twist _ halfSign_mul_self _ halfSign_mul_self).negFamily.trans
    (equivalenceReindex _ (coneEquiv crossing hk v 2 1 (by decide) key)),
    (hd.trans (isGraded_equivalenceReindex hd.target _)).congr_right fun c z => ?_⟩
  obtain ⟨x, rfl⟩ := (coneEquiv crossing hk v 2 1 (by decide) key).surjective z
  rw [Equiv.symm_apply_apply, coneEquiv_apply]
  rcases x with x | x <;>
    simp [pieceGrading_extendPiece, coneGrading, hs, slotChoice, slotShift]

end Equivalence.IsGraded

variable {j : Fin m} {f f' : MvPolynomial σ K} {a : ℤ}

/-- **From the extension of a cone by a pair a graded equivalence leads into the cone of the
extension.** -/
theorem IsGraded.exists_equivalence_pair_cone (hF : F.IsGraded g)
    (hκ : IsTotalDegree 0 (C κ : MvPolynomial (Fin m) (MvPolynomial σ K)))
    (hf : IsTotalDegree a (C f : MvPolynomial (Fin m) (MvPolynomial σ K)))
    (hf' : IsTotalDegree (2 - a) (C f' : MvPolynomial (Fin m) (MvPolynomial σ K))) :
    ∃ E : Equivalence ((F.cone κ j).pair f f') ((F.pair f f').cone κ j),
      E.IsGraded
        (fun c => Sum.elim (coneGrading g j c) fun x => coneGrading g j c x + a - 1)
        (coneGrading (fun c => Sum.elim (g c) fun x => g c x + a - 1) j) := by
  have hback : (((F.cone κ j).pair f f').twist pairSign pairSign_mul_self).reindex
      (Equiv.sumSumSumComm ι ι ι ι).symm = (F.pair f f').cone κ j := by
    rw [← cone_pair]
    refine eq_of_data (fun c x y => ?_) rfl rfl fun i x => ?_
    · simp only [Family.reindex, Family.twist, mul_diagonal, diagonal_mul,
        Matrix.submatrix_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
      set z := Equiv.sumSumSumComm ι ι ι ι
      have hp : ∀ w : (ι ⊕ ι) ⊕ (ι ⊕ ι), (C (pairSign w : MvPolynomial σ K) : MvPolynomial (Fin m) (MvPolynomial σ K)) *
          C (pairSign w) = 1 := fun w => by rw [← C_mul, pairSign_mul_self, C_1]
      linear_combination (((F.pair f f').cone κ j).mat c x y *
        (C (pairSign (z y)) * C (pairSign (z y)))) * hp (z x) +
          ((F.pair f f').cone κ j).mat c x y * hp (z y)
    · rcases x with (x | x) | (x | x) <;> simp [Family.reindex, Family.twist]
  have hsrc := (hF.cone hκ j).pair hf hf'
  have hsign : ∀ x : (ι ⊕ ι) ⊕ (ι ⊕ ι), IsTotalDegree 0
      (C (pairSign x : MvPolynomial σ K) : MvPolynomial (Fin m) (MvPolynomial σ K)) := by
    intro x
    rcases x with x | x | x <;> simp only [pairSign, Sum.elim_inl, Sum.elim_inr, map_neg, map_one]
    exacts [IsTotalDegree.one, IsTotalDegree.one.neg, IsTotalDegree.one]
  have htgt := hsrc.twist pairSign_mul_self hsign
  have hsgn : (((F.cone κ j).pair f f').equivalenceTwist pairSign pairSign_mul_self).IsGraded
      (fun c => Sum.elim (coneGrading g j c) fun x => coneGrading g j c x + a - 1)
      (fun c => Sum.elim (coneGrading g j c) fun x => coneGrading g j c x + a - 1) := by
    refine ⟨hsrc, htgt, fun c x y => ?_⟩
    rcases eq_or_ne x y with rfl | hxy
    · simpa [equivalenceTwist] using hsign x
    · simpa [equivalenceTwist, diagonal_apply_ne _ hxy] using IsTotalDegree.zero
  rw [← hback]
  refine ⟨_, (hsgn.trans (isGraded_equivalenceReindex htgt
    (Equiv.sumSumSumComm ι ι ι ι).symm)).congr_right fun c z => ?_⟩
  rcases z with (x | x) | (x | x) <;> simp [coneGrading]
  ring

end Family

end Dowlin
