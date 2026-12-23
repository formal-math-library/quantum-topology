/-
Two discs, each with one incoming open string.
-/
import Canon.Bordism.OpenClosed.RestrictedTQFT.Widening.SewnDiscs
import Canon.Lemmas.ComplementaryLemmas.OpenClosed.Clifford.Theory
import Canon.Lemmas.OpenClosedTFT.AnnulusStrip
import Canon.Lemmas.OpenClosedTFT.SumSurface

/-!
# The exchange of two discs

Two equal discs, each with one incoming open string, may be exchanged.  The exchange of two odd
states has the sign `-1`, but in the theory of `ComplementaryLemmas.Clifford` the product of two odd states
over the two discs is not zero.

## Main definitions and results

* `ComplementaryLemmas.Clifford.twoDiscs`: the surface.
* `ComplementaryLemmas.Clifford.isEquivalent_twoDiscs`: the exchange of the two discs.
* `ComplementaryLemmas.Clifford.product_twoDiscs_ne_zero`: the product of two odd states.
-/

open Set Manifold TensorProduct
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.Clifford

open OpenClosedTopologicalFieldTheory OpenClosedBorderedSurface OpenClosedSewnDiscs
open OpenClosedHalfStrip

/-- Two discs, each with an open string and free boundary elsewhere. -/
def twoDiscs : OpenClosedBorderedSurface.{0} Unit := disjointUnion (oneArc 0 true) (oneArc 0 true)

/-- The two open strings. -/
def discStrings : Fin 2 → Fin twoDiscs.n := (![0, 2] : Fin 2 → Fin 4)

theorem isString_discStrings (i : Fin 2) :
    IsString twoDiscs true (some ((), ())) (discStrings i) := by
  fin_cases i
  · exact isString_disjointUnion_left (isString_oneArc 0 true)
  · exact isString_disjointUnion_right (isString_oneArc 0 true)

/-- A piece without label is one of the two open strings. -/
theorem exists_discStrings {k : Fin twoDiscs.n} (hk : twoDiscs.label k = none) :
    ∃ i, discStrings i = k := by
  change Fin 4 at k
  fin_cases k
  · exact ⟨0, rfl⟩
  · exact absurd hk (Option.some_ne_none ())
  · exact ⟨1, rfl⟩
  · exact absurd hk (Option.some_ne_none ())

/-- The two open strings come in, in any order. -/
theorem isEnumeration_twoDiscs (σ : Equiv.Perm (Fin 2)) :
    IsEnumeration twoDiscs (fun _ => some ((), ())) (fun _ : Fin 0 => none)
      (fun i => discStrings (σ i)) fun j => j.elim0 := by
  have hinj : Function.Injective discStrings :=
    (by decide : Function.Injective (![0, 2] : Fin 2 → Fin 4))
  refine ⟨hinj.comp σ.injective, Function.injective_of_subsingleton _,
    fun i => isString_discStrings (σ i), fun j => j.elim0, fun k s hk => ?_, fun k s hk => ?_⟩
  · obtain ⟨i, rfl⟩ := exists_discStrings hk.1
    exact ⟨σ.symm i, congrArg discStrings (σ.apply_symm_apply i)⟩
  · obtain ⟨i, rfl⟩ := exists_discStrings hk.1
    exact (OpenClosedAnnulusStrip.not_both_directions ⟨(isString_discStrings i).2.1, hk.2.1⟩).elim

theorem map_inl_map_swap {W : Type*} (p : Piece W) :
    (p.map Sum.inl).map Sum.swap = (p.map Sum.inr : Piece (W ⊕ W)) := by
  rcases p with ⟨P, ε | ⟨x, y⟩⟩ <;> simp [Piece.map, image_image]

theorem map_inr_map_swap {W : Type*} (p : Piece W) :
    (p.map Sum.inr).map Sum.swap = (p.map Sum.inl : Piece (W ⊕ W)) := by
  rcases p with ⟨P, ε | ⟨x, y⟩⟩ <;> simp [Piece.map, image_image]

/-- The two discs may be exchanged. -/
theorem isEquivalent_twoDiscs :
    IsEquivalent twoDiscs twoDiscs discStrings (fun j : Fin 0 => j.elim0)
      (fun i => discStrings (Equiv.swap 0 1 i)) fun j => j.elim0 := by
  refine ⟨Diffeomorph.sumComm (𝓡∂ 2) (oneArc 0 true).W ∞ (oneArc 0 true).W,
    Orientation.preserves_sumSwap _ _, (finAddFlip : Fin (2 + 2) ≃ Fin (2 + 2)), fun k => ?_,
    fun i => ?_, fun j => j.elim0⟩
  · change Fin 4 at k
    fin_cases k
    exacts [⟨map_inl_map_swap ((oneArc 0 true).piece (0 : Fin 2)), rfl⟩,
      ⟨map_inl_map_swap ((oneArc 0 true).piece (1 : Fin 2)), rfl⟩,
      ⟨map_inr_map_swap ((oneArc 0 true).piece (0 : Fin 2)), rfl⟩,
      ⟨map_inr_map_swap ((oneArc 0 true).piece (1 : Fin 2)), rfl⟩]
  · fin_cases i <;> rfl

/-- The boundary runs from each of the two open strings back to itself. -/
theorem runs_twoDiscs (i : Open fun _ : Fin 2 => some ((), ())) :
    Runs (b := fun _ : Fin 0 => none) twoDiscs discStrings (fun j => j.elim0) (.inl i)
      (.inl i) := by
  have h0 : discPt 0 ∈ discEdge (0 + 1) (0 + 2 * Real.pi) :=
    discPt_add_two_pi 0 ▸ right_mem_discEdge (by linarith [one_lt_two_pi])
  have h1 : discPt (0 + 1) ∈ discEdge (0 + 1) (0 + 2 * Real.pi) :=
    left_mem_discEdge (by linarith [one_lt_two_pi])
  obtain ⟨i, hi⟩ := i
  fin_cases i
  · exact ⟨(1 : Fin 4), Option.some_ne_none (), ⟨.inl _, rfl, mem_image_of_mem _ h1⟩, .inl _, rfl,
      mem_image_of_mem _ h0⟩
  · exact ⟨(3 : Fin 4), Option.some_ne_none (), ⟨.inr _, rfl, mem_image_of_mem _ h1⟩, .inr _, rfl,
      mem_image_of_mem _ h0⟩

/-- If the multiplications by `ξ` at the two ends of an incoming string agree on a kernel, it is
zero on the even state of this string. -/
theorem eq_zero_of_actIn {I J : Type*} [Fintype I] [LinearOrder I] {K : Kernel I J} {i : I}
    (h : actIn i true K = actIn i false K) {x : I → ZMod 2} {y : J → ZMod 2} (hx : x i = 0) :
    K (x, y) = 0 := by
  have h1 := congrFun h (x + Pi.single i 1, y)
  have h2 : x + Pi.single i 1 + Pi.single i 1 = x := by
    rw [add_assoc, ← Pi.single_add, add_self, Pi.single_zero, add_zero]
  rw [actIn_apply, actIn_apply, h2, Pi.add_apply, hx, Pi.single_eq_same, if_pos rfl,
    if_neg Bool.false_ne_true, add_zero, zero_add, sgn_add, sgn_one, mul_neg_one, neg_mul] at h1
  exact (mul_eq_zero.1 (self_eq_neg.1 h1)).resolve_left (sgn_ne_zero _)

/-- The amplitude of the two discs is not zero on two odd states. -/
theorem IsAmplitude.twoDiscs_ne_zero {K : Kernel (Open fun _ : Fin 2 => some ((), ()))
    (Open fun _ : Fin 0 => (none : Option (Unit × Unit)))}
    (hK : IsAmplitude twoDiscs discStrings (fun j => j.elim0) K) {x y} (hx : ∀ i, x i = 1) :
    K (x, y) ≠ 0 := by
  intro h
  have hloop : ¬ HasLoop twoDiscs := by
    rintro ⟨k, hk, he⟩
    change Fin 4 at k
    fin_cases k
    · exact hk rfl
    · exact (insert_nonempty (Sum.inl _) {Sum.inl _}).ne_empty he
    · exact hk rfl
    · exact (insert_nonempty (Sum.inr _) {Sum.inr _}).ne_empty he
  refine pow_ne_zero _ two_ne_zero ((hK.norm_eq hloop).symm.trans
    (Finset.sum_eq_zero fun z _ => mul_eq_zero_of_left ?_ _))
  by_cases hz : ∀ i, z.1 i = 1
  · rw [← h]
    exact congrArg K (Prod.ext (funext fun i => (hz i).trans (hx i).symm)
      (funext fun j => j.1.elim0))
  · obtain ⟨i, hi⟩ := not_forall.1 hz
    exact eq_zero_of_actIn (hK.leave_eq _ _ (runs_twoDiscs i)) ((eq_zero_or_one _).resolve_right hi)

/-- **The product of two odd states** over the two discs is not zero. -/
theorem product_twoDiscs_ne_zero :
    product twoDiscs (isEnumeration_twoDiscs 1)
      (⨂ₜ[ℂ] _, (Pi.single ⟨1, Or.inr rfl⟩ 1 : States (some ((), ())))) ≠ 0 := by
  have h1 := stateBasis_apply (fun _ : Fin 2 => some ((), ())) fun _ => ⟨1, Or.inr rfl⟩
  rw [product, ← h1, ofKernel_stateBasis, Fintype.sum_unique]
  exact smul_ne_zero ((isAmplitude_amplitude (isEnumeration_twoDiscs 1)).twoDiscs_ne_zero
    fun _ => rfl) ((stateBasis _).ne_zero _)

end ComplementaryLemmas.Clifford
