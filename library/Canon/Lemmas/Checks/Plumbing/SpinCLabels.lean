/-
The spinᶜ structures of a plumbed 3-manifold and their labels.
-/
import Canon.Lemmas.Plumbing.BlowUpLabel
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-!
# The spinᶜ structures of a plumbed 3-manifold

The spinᶜ structures of the plumbed 4-manifold `W` are the characteristic vectors of its
intersection form, and those of the boundary `Y` are their classes modulo the image of
`H²(W, ∂W)`, twice the image of the linking matrix `M`.  `Plumbing.Graph.IsSpinCLabel` and
`Plumbing.Graph.SameSpinCLabel` speak of vectors with the parity of the degrees instead.  The two
descriptions agree by `K ↦ K - M (1, …, 1)`, with conjugation going to the sign change, and the
labels are an affine space over `H₁(Y) = ℤˢ / M ℤˢ`.

## Main definitions

* `SpinCLabels.IsCharacteristic`: the characteristic vectors of the intersection form.
* `SpinCLabels.structureSetoid`, `SpinCLabels.labelSetoid`: the two spaces of classes.
* `SpinCLabels.structureEquiv`: the identification of both.
* `SpinCLabels.Homology`: the group `ℤˢ / M ℤˢ`, over which the labels are an affine space.

## Main results

* `SpinCLabels.isCharacteristic_iff`: the characteristic vectors have the parities of the weights.
* `SpinCLabels.structureEquiv_conj`: conjugation is the sign change.
* `SpinCLabels.natCard_label`: the number of labels is `|det M|`, the order of `H₁(Y)`.
-/

open Matrix Plumbing

namespace Checks.SpinCLabels

variable {s : ℕ} (Γ : Graph s)

/-- The **characteristic vectors** of the plumbed 4-manifold: the classes `K` with
`⟨K, x⟩ ≡ ⟨x, x⟩` modulo `2` for every class `x` of degree `2`. -/
def IsCharacteristic (K : Fin s → ℤ) : Prop :=
  ∀ x : Fin s → ℤ, K ⬝ᵥ x ≡ x ⬝ᵥ Γ.linkingMatrix *ᵥ x [ZMOD 2]

/-- The linking matrix applied to `(1, …, 1)` adds the degrees to the weights. -/
theorem linkingMatrix_mulVec_one (v : Fin s) :
    (Γ.linkingMatrix *ᵥ 1) v = Γ.weight v + Γ.degree v := by
  classical
  have h (j : Fin s) : Γ.linkingMatrix v j =
      (if v = j then Γ.weight v else 0) + if Γ.graph.Adj v j then 1 else 0 := by
    rcases eq_or_ne v j with rfl | hj
    · simp [Graph.linkingMatrix]
    · simp [Graph.linkingMatrix, hj]
  simp [mulVec, dotProduct, h, Finset.sum_add_distrib, Graph.degree, Set.ncard_eq_toFinset_card',
    SimpleGraph.neighborSet]

/-- The linking matrix is symmetric. -/
theorem linkingMatrix_symm (i j : Fin s) : Γ.linkingMatrix i j = Γ.linkingMatrix j i := by
  rcases eq_or_ne i j with rfl | hij
  · rfl
  · by_cases h : Γ.graph.Adj i j
    · simp [Graph.linkingMatrix, hij, hij.symm, h, h.symm]
    · simp [Graph.linkingMatrix, hij, hij.symm, h, mt SimpleGraph.Adj.symm h]

/-- The intersection form modulo `2`: the edges count twice. -/
theorem dotProduct_mulVec_modEq (x : Fin s → ℤ) :
    x ⬝ᵥ Γ.linkingMatrix *ᵥ x ≡ Γ.weight ⬝ᵥ x [ZMOD 2] := by
  refine (ZMod.intCast_eq_intCast_iff _ _ 2).1 ?_
  have hoff : ∑ p ∈ Finset.univ.offDiag,
      (x p.1 * (Γ.linkingMatrix p.1 p.2 * x p.2) : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun p _ ↦ p.swap) (fun p _ ↦ ?_) (fun p hp _ h ↦ ?_)
      (fun p hp ↦ ?_) fun p _ ↦ p.swap_swap
    · rw [Prod.fst_swap, Prod.snd_swap, linkingMatrix_symm Γ p.2 p.1,
        mul_left_comm (x p.2 : ZMod 2), mul_comm (x p.2 : ZMod 2), mul_left_comm,
        CharTwo.add_self_eq_zero]
    · exact (Finset.mem_offDiag.1 hp).2.2 (congrArg Prod.snd h)
    · simpa [eq_comm] using hp
  simp only [dotProduct, mulVec, Finset.mul_sum, Int.cast_sum, Int.cast_mul]
  rw [← Finset.sum_product', Finset.univ_product_univ, ← Finset.univ_product_univ,
    ← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag _), hoff, add_zero,
    Finset.sum_diag]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hsq (a : ZMod 2) : a * a = a := by revert a; decide
  simp only [Graph.linkingMatrix, of_apply, if_true]
  rw [mul_left_comm, hsq]

/-- A vector is characteristic when its entries have the parities of the weights. -/
theorem isCharacteristic_iff (K : Fin s → ℤ) :
    IsCharacteristic Γ K ↔ ∀ v, K v ≡ Γ.weight v [ZMOD 2] := by
  refine ⟨fun h v ↦ ?_, fun h x ↦ ?_⟩
  · simpa using (h (Pi.single v 1)).trans (dotProduct_mulVec_modEq Γ _)
  · refine Int.ModEq.trans ?_ (dotProduct_mulVec_modEq Γ x).symm
    refine (ZMod.intCast_eq_intCast_iff _ _ 2).1 ?_
    simp only [dotProduct, Int.cast_sum, Int.cast_mul,
      fun v ↦ (ZMod.intCast_eq_intCast_iff (K v) (Γ.weight v) 2).2 (h v)]

/-- The **spinᶜ structures of the boundary** as restrictions of those of the 4-manifold: two
characteristic vectors restrict to the same one when they differ by the image of a class of
`H²(W, ∂W)`, twice. -/
def structureSetoid : Setoid {K : Fin s → ℤ // IsCharacteristic Γ K} where
  r K K' := ∃ n : Fin s → ℤ, K'.1 - K.1 = 2 • Γ.linkingMatrix *ᵥ n
  iseqv := ⟨fun _ ↦ ⟨0, by simp⟩, Graph.SameSpinCLabel.symm, Graph.SameSpinCLabel.trans⟩

/-- The labels of spinᶜ structures, up to standing for the same one. -/
def labelSetoid : Setoid {a : Fin s → ℤ // Γ.IsSpinCLabel a} where
  r a a' := Γ.SameSpinCLabel a.1 a'.1
  iseqv := ⟨fun _ ↦ ⟨0, by simp⟩, Graph.SameSpinCLabel.symm, Graph.SameSpinCLabel.trans⟩

/-- `K - M (1, …, 1)` is a label exactly when `K` is characteristic. -/
theorem isSpinCLabel_sub_iff (K : Fin s → ℤ) :
    Γ.IsSpinCLabel (K - Γ.linkingMatrix *ᵥ 1) ↔ IsCharacteristic Γ K := by
  rw [isCharacteristic_iff]
  refine forall_congr' fun v ↦ ?_
  rw [Pi.sub_apply, linkingMatrix_mulVec_one, Int.ModEq, Int.ModEq]
  omega

/-- **The identification of the two descriptions**, `K ↦ K - M (1, …, 1)`. -/
noncomputable def structureEquiv : Quotient (structureSetoid Γ) ≃ Quotient (labelSetoid Γ) :=
  Quotient.congr
    { toFun K := ⟨K.1 - Γ.linkingMatrix *ᵥ 1, (isSpinCLabel_sub_iff Γ _).2 K.2⟩
      invFun a := ⟨a.1 + Γ.linkingMatrix *ᵥ 1, (isSpinCLabel_sub_iff Γ _).1 (by simpa using a.2)⟩
      left_inv K := by simp
      right_inv a := by simp }
    fun K K' ↦ exists_congr fun n ↦ by simp

/-- The conjugate of a spinᶜ structure, which has the opposite first Chern class. -/
def conj : Quotient (structureSetoid Γ) → Quotient (structureSetoid Γ) :=
  Quotient.map (fun K ↦ ⟨-K.1, (isCharacteristic_iff Γ _).2 fun v ↦ by
    have := (isCharacteristic_iff Γ _).1 K.2 v
    rw [Int.ModEq] at this ⊢
    rw [Pi.neg_apply]
    omega⟩) fun _ _ ↦ Graph.SameSpinCLabel.neg

/-- **Conjugation is the sign change of labels.** -/
theorem structureEquiv_conj (x : Quotient (structureSetoid Γ)) {a b : {a // Γ.IsSpinCLabel a}}
    (ha : structureEquiv Γ x = Quotient.mk _ a)
    (hb : structureEquiv Γ (conj Γ x) = Quotient.mk _ b) :
    Γ.SameSpinCLabel (-a.1) b.1 := by
  induction x using Quotient.inductionOn with | h K => ?_
  have h1 : Γ.SameSpinCLabel (K.1 - Γ.linkingMatrix *ᵥ 1) a := Quotient.exact ha
  have h2 : Γ.SameSpinCLabel (-K.1 - Γ.linkingMatrix *ᵥ 1) b := Quotient.exact hb
  refine h1.neg.symm.trans (Graph.SameSpinCLabel.trans ⟨-1, ?_⟩ h2)
  rw [mulVec_neg]
  abel

/-- The first homology `ℤˢ / M ℤˢ` of the plumbed 3-manifold. -/
abbrev Homology : Type :=
  (Fin s → ℤ) ⧸ LinearMap.range Γ.linkingMatrix.mulVecLin

/-- **The spinᶜ structures are an affine space over the first homology**: the class of `n` moves the
label `a` to `a + 2 n`. -/
noncomputable instance : AddTorsor (Homology Γ) (Quotient (labelSetoid Γ)) where
  vadd := Quotient.map₂ (fun n a ↦ ⟨a.1 + (2 : ℤ) • n, fun v ↦ by
      simpa [Int.ModEq] using a.2 v⟩) <| by
    intro n n' h a a' ⟨k, hk⟩
    obtain ⟨m, hm⟩ := (Submodule.quotientRel_def _).1 h
    refine ⟨k - m, ?_⟩
    rw [mulVecLin_apply] at hm
    rw [mulVec_sub, hm, smul_sub, ← hk]
    module
  zero_vadd p := by
    induction p using Quotient.inductionOn with | h a => ?_
    exact congrArg (Quotient.mk _) (Subtype.ext (by simp))
  add_vadd g h p := by
    induction p using Quotient.inductionOn with | h a => ?_
    induction g using Submodule.Quotient.induction_on with | H g => ?_
    induction h using Submodule.Quotient.induction_on with | H h => ?_
    refine congrArg (Quotient.mk _) (Subtype.ext ?_)
    change a.1 + (2 : ℤ) • (g + h) = a.1 + (2 : ℤ) • h + (2 : ℤ) • g
    module
  vsub := Quotient.map₂ (fun a b v ↦ (a.1 v - b.1 v) / 2) <| by
    intro a a' ⟨n, hn⟩ b b' ⟨m, hm⟩
    refine (Submodule.quotientRel_def _).2 ⟨m - n, funext fun v ↦ ?_⟩
    have h1 := congrFun hn v
    have h2 := congrFun hm v
    rw [mulVecLin_apply, mulVec_sub]
    simp at h1 h2 ⊢
    omega
  nonempty := ⟨Quotient.mk _ ⟨fun v ↦ Γ.degree v, fun v ↦ rfl⟩⟩
  vsub_vadd' p q := by
    induction p using Quotient.inductionOn with | h a => ?_
    induction q using Quotient.inductionOn with | h b => ?_
    refine congrArg (Quotient.mk _) (Subtype.ext (funext fun v ↦ ?_))
    have := ((a.2 v).trans (b.2 v).symm).symm.dvd
    change b.1 v + 2 * ((a.1 v - b.1 v) / 2) = a.1 v
    omega
  vadd_vsub' g p := by
    induction p using Quotient.inductionOn with | h a => ?_
    induction g using Submodule.Quotient.induction_on with | H g => ?_
    refine congrArg (Quotient.mk _) (funext fun v ↦ ?_)
    change (a.1 v + 2 * g v - a.1 v) / 2 = g v
    omega

/-- **The number of spinᶜ structures** of a plumbed rational homology sphere is `|det M|`, the order
of its first homology. -/
theorem natCard_label (h : Γ.linkingMatrix.det ≠ 0) :
    Nat.card (Quotient (labelSetoid Γ)) = Γ.linkingMatrix.det.natAbs := by
  have hinj : Function.Injective Γ.linkingMatrix.mulVecLin :=
    (injective_iff_map_eq_zero _).2 fun v hv ↦ eq_zero_of_mulVec_eq_zero h hv
  rw [← LinearMap.det_toLin', Nat.card_congr (Equiv.vaddConst (Classical.arbitrary _)).symm,
    ← Submodule.natAbs_det_equiv _ (LinearEquiv.ofInjective _ hinj)]
  rfl

end Checks.SpinCLabels
