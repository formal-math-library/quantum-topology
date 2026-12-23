/-
Tests of the chain groups of the Khovanov bracket as graded vector spaces.
-/
import Canon.Khovanov.BracketChainGroup
import Canon.Khovanov.Basic.Sanity
import Canon.Lemmas.Diagram.CircleCard
import Canon.Lemmas.Diagram.CircleCount
import Canon.Lemmas.Lee.Positive
import Mathlib.Algebra.DirectSum.Module

/-!
# Tests of the chain groups of the Khovanov bracket

The part of degree `m` of `⟦D⟧^r` is tested against the degree of an enhanced state and the
chains of a bidegree of `Canon/Khovanov/Basic.lean`, on basis vectors (the tensor of labels `v₊`
over a vertex of height `r` with `k` circles has degree `k + r`, that of labels `v₋` degree
`r - k`), by the decomposition of the chain group into its homogeneous parts, and by dimensions:
the graded dimension of `⟦D⟧^r` is the sum of `qʳ (q + q⁻¹)ᵏ` over the vertices of height `r`.
The values are those of the round circle, of the two diagrams of the unknot with one crossing,
which tell the 0-smoothing from the 1-smoothing, and of Bar-Natan's trefoil, whose vertex `000`
carries `V ⊗ V` and whose vertex `111` carries `V ⊗ V ⊗ V {3}`.
-/

namespace KhovanovB

namespace BracketChainGroupSanity

open Diagram Diagram.Example BasicSanity

/-! ### The degree -/

/-- Link. The part of degree `m` consists of the functions that vanish away from the enhanced
states of degree `m`, for the degree `KhovanovB.EnhancedState.qDegree` of an enhanced state, the
number of labels `v₊` minus the number of labels `v₋` plus the height. -/
theorem mem_bracketChainGroup_iff_qDegree (K : Type) [Field K] (D : PD) (r m : ℤ)
    (f : {x : EnhancedState D // x.height = r} → K) :
    f ∈ bracketChainGroup K D r m ↔ ∀ x, f x ≠ 0 → x.1.qDegree = m := by
  refine forall_congr' fun x => imp_congr_right fun _ => ?_
  have hx := x.2
  unfold EnhancedState.qDegree
  constructor <;> intro h <;> omega

/-- Link. Restriction to the enhanced states of height `r` is a linear isomorphism from the
chains of height `r` and degree `m` of the Khovanov bracket, `KhovanovB.bracketPiece`, onto the
part of degree `m` of the chain group `⟦D⟧^r`. -/
theorem exists_linearEquiv_bracketPiece (K : Type) [Field K] (D : PD) (r m : ℤ) :
    ∃ e : bracketPiece K D r m ≃ₗ[K] bracketChainGroup K D r m,
      ∀ (f : bracketPiece K D r m) (x : {x : EnhancedState D // x.height = r}),
        (e f : {x : EnhancedState D // x.height = r} → K) x = (f : EnhancedState D → K) x.1 := by
  classical
  refine ⟨{
    toFun := fun f => ⟨fun x => (f : EnhancedState D → K) x.1,
      (mem_bracketChainGroup_iff_qDegree K D r m _).2 fun x hx => (f.2 x.1 hx).2⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    invFun := fun g => ⟨fun x => if h : x.height = r then
        (g : {x : EnhancedState D // x.height = r} → K) ⟨x, h⟩ else 0, by
      intro x hx
      by_cases h : x.height = r
      · simp only [dif_pos h] at hx
        exact ⟨h, (mem_bracketChainGroup_iff_qDegree K D r m _).1 g.2 ⟨x, h⟩ hx⟩
      · simp only [dif_neg h] at hx
        exact absurd rfl hx⟩
    left_inv := fun f => by
      apply Subtype.ext
      funext x
      by_cases h : x.height = r
      · simp [h]
      · have hx : (f : EnhancedState D → K) x = 0 := by
          by_contra hx
          exact h (f.2 x hx).1
        simp [h, hx]
    right_inv := fun g => by
      apply Subtype.ext
      funext x
      simp [x.2] }, fun _ _ => rfl⟩

/-! ### Basis vectors -/

/-- Property. The basis vector of an enhanced state of height `r` is homogeneous of exactly one
degree, the degree of the enhanced state. -/
theorem single_mem_bracketChainGroup_iff (K : Type) [Field K] (D : PD) (r : ℤ)
    (x : {x : EnhancedState D // x.height = r}) (m : ℤ) :
    Pi.single x (1 : K) ∈ bracketChainGroup K D r m ↔ x.1.qDegree = m := by
  rw [mem_bracketChainGroup_iff_qDegree]
  constructor
  · intro h
    exact h x (by simp)
  · intro h y hy
    have hyx : y = x := by
      by_contra hne
      exact hy (Pi.single_eq_of_ne hne 1)
    rw [hyx]
    exact h

/-- Value (`V^{⊗k}{r}` in its top degree). Over a vertex `α` of height `r` whose smoothing has
`k` circles, the tensor `v₊ ⊗ ⋯ ⊗ v₊` is homogeneous of degree `k + r`, and of no other
degree. -/
theorem single_plus_mem_iff (K : Type) [Field K] (D : PD) (s : D.State) (r : ℤ)
    (h : EnhancedState.height ⟨s, fun _ => false⟩ = r) (m : ℤ) :
    Pi.single (⟨⟨s, fun _ => false⟩, h⟩ : {x : EnhancedState D // x.height = r}) (1 : K) ∈
        bracketChainGroup K D r m ↔ m = D.numCircles s + r := by
  have hq : EnhancedState.qDegree (⟨s, fun _ => false⟩ : EnhancedState D) =
      D.numCircles s + r := by
    unfold EnhancedState.qDegree
    rw [h]
    simp [D.card_circle s]
  rw [single_mem_bracketChainGroup_iff, hq]
  exact eq_comm

/-- Value (`V^{⊗k}{r}` in its bottom degree). Over a vertex `α` of height `r` whose smoothing
has `k` circles, the tensor `v₋ ⊗ ⋯ ⊗ v₋` is homogeneous of degree `r - k`, and of no other
degree. -/
theorem single_minus_mem_iff (K : Type) [Field K] (D : PD) (s : D.State) (r : ℤ)
    (h : EnhancedState.height ⟨s, fun _ => true⟩ = r) (m : ℤ) :
    Pi.single (⟨⟨s, fun _ => true⟩, h⟩ : {x : EnhancedState D // x.height = r}) (1 : K) ∈
        bracketChainGroup K D r m ↔ m = r - D.numCircles s := by
  have hq : EnhancedState.qDegree (⟨s, fun _ => true⟩ : EnhancedState D) =
      r - D.numCircles s := by
    unfold EnhancedState.qDegree
    rw [h]
    simp [D.card_circle s]
    ring
  rw [single_mem_bracketChainGroup_iff, hq]
  exact eq_comm

/-- Non-example. On the round circle the sum `v₊ + v₋` is homogeneous of no degree. -/
theorem one_notMem_bracketChainGroup_unknot (m : ℤ) :
    (fun _ => 1 : {x : EnhancedState unknot // x.height = 0} → ℚ) ∉
      bracketChainGroup ℚ unknot 0 m := by
  intro h
  rw [mem_bracketChainGroup_iff_qDegree] at h
  have h1 := h ⟨mk unknot (st0 1) [] [], by decide⟩ one_ne_zero
  have h2 := h ⟨mk unknot (st0 1) [] [loop], by decide⟩ one_ne_zero
  have e1 : (mk unknot (st0 1) [] []).qDegree = 1 := by decide
  have e2 : (mk unknot (st0 1) [] [loop]).qDegree = -1 := by decide
  simp only [e1, e2] at h1 h2
  omega

/-! ### The decomposition into homogeneous parts -/

/-- Property. The chain group `⟦D⟧^r` is the direct sum of its homogeneous parts. -/
theorem isInternal_bracketChainGroup (K : Type) [Field K] (D : PD) (r : ℤ) :
    DirectSum.IsInternal (bracketChainGroup K D r) := by
  classical
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · intro m
    rw [Submodule.disjoint_def]
    intro f hf hf'
    let N : Submodule K ({x : EnhancedState D // x.height = r} → K) :=
      LinearMap.ker (LinearMap.funLeft K K
        (Subtype.val : {x : {x : EnhancedState D // x.height = r} // x.1.qDegree = m} → _))
    have hN : ⨆ j, ⨆ (_ : j ≠ m), bracketChainGroup K D r j ≤ N := by
      refine iSup₂_le fun j hj g hg => ?_
      rw [LinearMap.mem_ker]
      funext y
      by_contra hy
      exact hj (((mem_bracketChainGroup_iff_qDegree K D r j g).1 hg y.1 hy).symm.trans y.2)
    have hfN : f ∈ N := hN hf'
    funext x
    by_contra hx
    have hxm := (mem_bracketChainGroup_iff_qDegree K D r m f).1 hf x hx
    exact hx (congrFun (LinearMap.mem_ker.1 hfN) ⟨x, hxm⟩)
  · rw [eq_top_iff]
    intro f _
    rw [← Finset.univ_sum_single f]
    refine Submodule.sum_mem _ fun x _ => ?_
    refine Submodule.mem_iSup_of_mem x.1.qDegree ?_
    rw [mem_bracketChainGroup_iff_qDegree]
    intro y hy
    have hyx : y = x := by
      by_contra hne
      exact hy (Pi.single_eq_of_ne hne _)
    rw [hyx]

/-! ### Dimensions -/

/-- Property. The dimension of the part of degree `m` of `⟦D⟧^r` is the number of enhanced
states of height `r` and degree `m`. -/
theorem finrank_bracketChainGroup (K : Type) [Field K] (D : PD) (r m : ℤ) :
    Module.finrank K (bracketChainGroup K D r m) =
      Nat.card {x : EnhancedState D // x.height = r ∧ x.qDegree = m} := by
  obtain ⟨e, -⟩ := exists_linearEquiv_bracketPiece K D r m
  rw [← e.finrank_eq]
  exact finrank_bracketPiece K D r m

/-- Value (`qdim ⟦D⟧^r`). The graded dimension of the chain group `⟦D⟧^r`, the sum over the
degrees `m` of `qᵐ` times the dimension of the part of degree `m`, is the sum of
`qʳ (q + q⁻¹)ᵏ` over the vertices `α` of height `r`, where `k` is the number of circles of the
smoothing at `α`: the graded dimension of the sum of the spaces `V^{⊗k}{r}`. -/
theorem finsum_finrank_bracketChainGroup (K : Type) [Field K] (D : PD) (r : ℤ) :
    ∑ᶠ m : ℤ, Module.finrank K (bracketChainGroup K D r m) •
        (LaurentPolynomial.T m : LaurentPolynomial ℤ) =
      ∑ s ∈ Finset.univ.filter
          (fun s : D.State => ((Finset.univ.filter fun c => s c = true).card : ℤ) = r),
        LaurentPolynomial.T r *
          (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) ^ D.numCircles s := by
  rw [← finsum_finrank_bracketPiece K D r]
  refine finsum_congr fun m => ?_
  obtain ⟨e, -⟩ := exists_linearEquiv_bracketPiece K D r m
  rw [e.finrank_eq]

/-- The dimension of the part of degree `m` of `⟦D⟧^r` is the multiplicity of `(r, m)` in the
list of the heights and degrees of the enhanced states of `D`. -/
theorem finrank_eq_count (D : PD) (M : Multiset (ℤ × ℤ))
    (hM : (Finset.univ.val.map fun x : EnhancedState D => (x.height, x.qDegree)) = M)
    (r m : ℤ) : Module.finrank ℚ (bracketChainGroup ℚ D r m) = Multiset.count (r, m) M := by
  rw [finrank_bracketChainGroup, card_height_qDegree, hM]

/-- Value. The chain group `⟦○⟧^0` of the round circle is `V`: one dimension in each of the
degrees `1` and `-1`, and none in the other degrees. -/
theorem finrank_bracketChainGroup_unknot (m : ℤ) :
    Module.finrank ℚ (bracketChainGroup ℚ unknot 0 m) = if m = 1 ∨ m = -1 then 1 else 0 := by
  rw [finrank_eq_count unknot (Multiset.replicate 1 (0, 1) + Multiset.replicate 1 (0, -1))
    (by decide)]
  simp only [Multiset.count_add, Multiset.count_replicate, Prod.mk.injEq, true_and]
  split_ifs <;> omega

/-- Value (the 0-smoothing of a positive crossing). The crossing of the diagram `kink` of the
unknot is positive.  Its 0-smoothing, which respects the orientation, has two circles, so that
`⟦D⟧^0 = V ⊗ V` has the dimensions `1, 2, 1` in the degrees `2, 0, -2`; its 1-smoothing has one
circle, and `⟦D⟧^1 = V{1}` has one dimension in each of the degrees `2` and `0`. -/
theorem finrank_bracketChainGroup_kink (m : ℤ) :
    kink.sign kinkOrientation (0 : Fin 1) = 1 ∧
      Module.finrank ℚ (bracketChainGroup ℚ kink 0 m) =
        (if m = 2 ∨ m = -2 then 1 else if m = 0 then 2 else 0) ∧
      Module.finrank ℚ (bracketChainGroup ℚ kink 1 m) = if m = 2 ∨ m = 0 then 1 else 0 := by
  have hM : (Finset.univ.val.map fun x : EnhancedState kink => (x.height, x.qDegree)) =
      Multiset.replicate 1 (0, 2) + Multiset.replicate 2 (0, 0) + Multiset.replicate 1 (0, -2) +
        Multiset.replicate 1 (1, 2) + Multiset.replicate 1 (1, 0) := by decide
  refine ⟨by decide, ?_, ?_⟩
  · rw [finrank_eq_count kink _ hM]
    simp only [Multiset.count_add, Multiset.count_replicate, Prod.mk.injEq, true_and]
    split_ifs <;> omega
  · rw [finrank_eq_count kink _ hM]
    simp only [Multiset.count_add, Multiset.count_replicate, Prod.mk.injEq, true_and]
    split_ifs <;> omega

/-- Value (the 0-smoothing of a negative crossing). The crossing of the diagram `kinkNeg` of the
unknot is negative.  Its 0-smoothing has one circle, so that `⟦D⟧^0 = V` has one dimension in
each of the degrees `1` and `-1`; its 1-smoothing, which respects the orientation, has two
circles, and `⟦D⟧^1 = V ⊗ V {1}` has the dimensions `1, 2, 1` in the degrees `3, 1, -1`. -/
theorem finrank_bracketChainGroup_kinkNeg (m : ℤ) :
    Example.kinkNeg.sign kinkNegOrientation (0 : Fin 1) = -1 ∧
      Module.finrank ℚ (bracketChainGroup ℚ Example.kinkNeg 0 m) =
        (if m = 1 ∨ m = -1 then 1 else 0) ∧
      Module.finrank ℚ (bracketChainGroup ℚ Example.kinkNeg 1 m) =
        if m = 3 ∨ m = -1 then 1 else if m = 1 then 2 else 0 := by
  have hM : (Finset.univ.val.map fun x : EnhancedState Example.kinkNeg =>
      (x.height, x.qDegree)) =
      Multiset.replicate 1 (0, 1) + Multiset.replicate 1 (0, -1) + Multiset.replicate 1 (1, 3) +
        Multiset.replicate 2 (1, 1) + Multiset.replicate 1 (1, -1) := by decide
  refine ⟨by decide, ?_, ?_⟩
  · rw [finrank_eq_count _ _ hM]
    simp only [Multiset.count_add, Multiset.count_replicate, Prod.mk.injEq, true_and]
    split_ifs <;> omega
  · rw [finrank_eq_count _ _ hM]
    simp only [Multiset.count_add, Multiset.count_replicate, Prod.mk.injEq, true_and]
    split_ifs <;> omega

/-- Value (the trefoil of the source, `n₊ = 3`). Bar-Natan's diagram of the right-handed trefoil
has an orientation for which its three crossings are positive; its vertex `000` has two circles
and its vertex `111` three. -/
theorem numCircles_trefoil :
    (∃ o : trefoil.Orientation, ∀ c, trefoil.sign o c = 1) ∧
      trefoil.numCircles (st false false false) = 2 ∧
      trefoil.numCircles (st true true true) = 3 :=
  ⟨⟨⟨outOf fun _ => 1, by decide, by decide, fun i => i.elim0⟩, by decide⟩, by decide,
    by decide⟩

/-- Value (the trefoil of the source). For Bar-Natan's trefoil `⟦D⟧^0 = V ⊗ V` has the
dimensions `1, 2, 1` in the degrees `2, 0, -2` and `⟦D⟧^3 = V ⊗ V ⊗ V {3}` the dimensions
`1, 3, 3, 1` in the degrees `6, 4, 2, 0`. -/
theorem finrank_bracketChainGroup_trefoil (m : ℤ) :
    Module.finrank ℚ (bracketChainGroup ℚ trefoil 0 m) =
        (if m = 2 ∨ m = -2 then 1 else if m = 0 then 2 else 0) ∧
      Module.finrank ℚ (bracketChainGroup ℚ trefoil 3 m) =
        if m = 6 ∨ m = 0 then 1 else if m = 4 ∨ m = 2 then 3 else 0 := by
  constructor
  · rw [finrank_eq_count trefoil _ degrees_trefoil]
    simp only [Multiset.count_add, Multiset.count_replicate, Prod.mk.injEq, true_and,
      Int.reduceEq, false_and, if_false, add_zero]
    split_ifs <;> omega
  · rw [finrank_eq_count trefoil _ degrees_trefoil]
    simp only [Multiset.count_add, Multiset.count_replicate, Prod.mk.injEq, true_and,
      Int.reduceEq, false_and, if_false, add_zero, zero_add]
    split_ifs <;> omega

/-- Value (the trefoil of the source). The three vertices of height `1` of Bar-Natan's trefoil
have one circle each and the three of height `2` two circles each: `⟦D⟧^1`, three copies of
`V{1}`, has the dimension `3` in each of the degrees `2, 0`, and `⟦D⟧^2`, three copies of
`V ⊗ V {2}`, has the dimensions `3, 6, 3` in the degrees `4, 2, 0`. -/
theorem finrank_bracketChainGroup_trefoil_middle (m : ℤ) :
    Module.finrank ℚ (bracketChainGroup ℚ trefoil 1 m) = (if m = 2 ∨ m = 0 then 3 else 0) ∧
      Module.finrank ℚ (bracketChainGroup ℚ trefoil 2 m) =
        if m = 4 ∨ m = 0 then 3 else if m = 2 then 6 else 0 := by
  constructor
  · rw [finrank_eq_count trefoil _ degrees_trefoil]
    simp only [Multiset.count_add, Multiset.count_replicate, Prod.mk.injEq, true_and,
      Int.reduceEq, false_and, if_false, add_zero, zero_add]
    split_ifs <;> omega
  · rw [finrank_eq_count trefoil _ degrees_trefoil]
    simp only [Multiset.count_add, Multiset.count_replicate, Prod.mk.injEq, true_and,
      Int.reduceEq, false_and, if_false, add_zero, zero_add]
    split_ifs <;> omega

/-! ### The sequence of chain groups -/

/-- Property. The chain group `⟦D⟧^r` of a diagram with `n` crossings is not the zero space
exactly for `0 ≤ r ≤ n`: the bracket is the sequence `⟦D⟧^0, …, ⟦D⟧^n`. -/
theorem nonempty_height_iff (D : PD) (r : ℤ) :
    Nonempty {x : EnhancedState D // x.height = r} ↔ 0 ≤ r ∧ r ≤ D.numCrossings := by
  constructor
  · rintro ⟨x, hx⟩
    have h1 : (Finset.univ.filter fun c => x.state c = true).card ≤ D.numCrossings := by
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Finset.card_univ, Fintype.card_fin]
    unfold EnhancedState.height at hx
    omega
  · rintro ⟨h0, hn⟩
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have hk : k ≤ D.numCrossings := by exact_mod_cast hn
    refine ⟨⟨⟨fun c => decide ((c : ℕ) < k), fun _ => false⟩, ?_⟩⟩
    unfold EnhancedState.height
    simp only [decide_eq_true_eq]
    rw [Fin.card_filter_val_lt, min_eq_right hk]

/-! ### The two smoothings -/

/-- Convention. For an oriented diagram the smoothing of a crossing that respects the
orientation, the one chosen by `Diagram.PD.orientedState`, is the 0-smoothing exactly at the
positive crossings and the 1-smoothing exactly at the negative crossings. -/
theorem orientedState_eq_iff_sign (D : PD) (o : D.Orientation) (c : D.Crossing) :
    (D.orientedState o c = false ↔ D.sign o c = 1) ∧
      (D.orientedState o c = true ↔ D.sign o c = -1) := by
  rw [D.orientedState_eq_decide_sign o c]
  rcases D.sign_eq_one_or o c with h | h <;> simp [h]

end BracketChainGroupSanity

end KhovanovB
