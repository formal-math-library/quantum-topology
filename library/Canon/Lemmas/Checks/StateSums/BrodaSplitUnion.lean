import Canon.Lemmas.Dichromatic.SplitUnion
import Canon.QuantumInvariant.Broda

/-!
# The generalized Broda invariant is multiplicative

The value `ω_C(L) * x ^ (ν(L) - |L|) * N ^ (-ν(L))` of a framed link is normalised so that it
depends only on the 4-manifold that the link presents. The split union of two links presents the
connected sum of the manifolds. This file proves that its value is the product of the two values.

* `linkingMatrix_splitUnion`: the linking matrix of a split union has the two linking matrices as
  diagonal blocks.
* `nullity_splitUnion`, `kirbySum_splitUnion`: nullities add up and invariants multiply.
* `value_splitUnion`: the values multiply.

The unknot with framing `0` and the Hopf link with framings `0` have the value `1`, so a pair of
handles that cancel may be added to a presentation without a change of its value.
-/

open CategoryTheory MonoidalCategory CategoryTheory.Limits TensorCat ReshetikhinTuraev Dichromatic

universe w v u

namespace Checks.StateSums

section Crossings

variable {a b : ℕ} {N : ℕ} {ι : Fin a → Fin N} {f : Fin (a - 1) → Fin (N - 1)}

/-- The exchange of two neighbouring strands among all strands restricts to their exchange among the
strands in the image of `ι`. -/
theorem adjSwap_apply (hι : Function.Injective ι)
    (h₀ : ∀ i, (⟨(f i).val, by omega⟩ : Fin N) = ι ⟨i.val, by omega⟩)
    (h₁ : ∀ i, (⟨(f i).val + 1, by omega⟩ : Fin N) = ι ⟨i.val + 1, by omega⟩)
    (i : Fin (a - 1)) (x : Fin a) :
    Braid.BraidGroup.adjSwap N (f i) (ι x) = ι (Braid.BraidGroup.adjSwap a i x) := by
  unfold Braid.BraidGroup.adjSwap
  rw [h₀, h₁]
  exact hι.swap_apply _ _ x

/-- The crossing numbers of a word on some of the strands, between these strands. -/
theorem crossingAux_map (hι : Function.Injective ι)
    (h₀ : ∀ i, (⟨(f i).val, by omega⟩ : Fin N) = ι ⟨i.val, by omega⟩)
    (h₁ : ∀ i, (⟨(f i).val + 1, by omega⟩ : Fin N) = ι ⟨i.val + 1, by omega⟩)
    (w : List (Fin (a - 1) × Bool)) (P : Equiv.Perm (Fin N)) (p : Equiv.Perm (Fin a))
    (hP : ∀ x, P (ι x) = ι (p x)) (x y : Fin a) :
    crossingAux (w.map fun l => (f l.1, l.2)) P (ι x) (ι y) = crossingAux w p x y := by
  induction w generalizing P p with
  | nil => rfl
  | cons l w ih =>
    rw [List.map_cons, crossingAux, crossingAux, ih (P * Braid.BraidGroup.adjSwap N (f l.1))
      (p * Braid.BraidGroup.adjSwap a l.1) fun z => ?_]
    · simp only [h₀, h₁, hP, hι.eq_iff]
    · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, adjSwap_apply hι h₀ h₁, hP]

/-- A word on some of the strands has no crossings with another strand. -/
theorem crossingAux_map_eq_zero (hι : Function.Injective ι)
    (h₀ : ∀ i, (⟨(f i).val, by omega⟩ : Fin N) = ι ⟨i.val, by omega⟩)
    (h₁ : ∀ i, (⟨(f i).val + 1, by omega⟩ : Fin N) = ι ⟨i.val + 1, by omega⟩)
    (w : List (Fin (a - 1) × Bool)) (P : Equiv.Perm (Fin N)) {z : Fin N}
    (hz : ∀ x, P (ι x) ≠ z) (z' : Fin N) :
    crossingAux (w.map fun l => (f l.1, l.2)) P z z' = 0 := by
  induction w generalizing P with
  | nil => rfl
  | cons l w ih =>
    rw [List.map_cons, crossingAux, ih (P * Braid.BraidGroup.adjSwap N (f l.1)) fun x => ?_,
      add_zero, if_neg]
    · rw [h₀, h₁]
      rintro (h | h)
      · exact hz _ h.1.symm
      · exact hz _ h.1.symm
    · rw [Equiv.Perm.mul_apply, adjSwap_apply hι h₀ h₁]
      exact hz _

/-- The crossings of a word are those of its first part and those of its second part. -/
theorem crossingAux_append (v w : List (Fin (N - 1) × Bool)) (P : Equiv.Perm (Fin N))
    (z z' : Fin N) : crossingAux (v ++ w) P z z' =
      crossingAux v P z z' + crossingAux w (P * (Braid.strandPerm v)⁻¹) z z' := by
  induction v generalizing P with
  | nil => simp [crossingAux]
  | cons l v ih =>
    rw [List.cons_append, crossingAux, crossingAux, ih, add_assoc, Braid.strandPerm_cons,
      mul_inv_rev, mul_assoc]
    simp [Braid.BraidGroup.adjSwap]

end Crossings

section Link

variable {a b : ℕ} (w : List (Fin (a - 1) × Bool)) (w' : List (Fin (b - 1) × Bool))

/-- The braid of the left link keeps the places of the strands of the right link. -/
theorem inv_strandPerm_rightPos (x : Fin b) :
    (1 * (Braid.strandPerm (w.map (leftLetter b)))⁻¹) (rightPos a x) = rightPos a x := by
  have h := strandPerm_splitUnion_rightPos w ([] : List (Fin (b - 1) × Bool)) x
  rw [splitUnion, List.map_nil, List.append_nil] at h
  rw [one_mul, Equiv.Perm.inv_eq_iff_eq]
  exact h.symm

/-- The strands of the second word meet no other strand. -/
theorem crossingAux_rightLetter (P : Equiv.Perm (Fin (b + a))) {z : Fin (b + a)}
    (hz : ∀ x, P (rightPos a x) ≠ z) (z' : Fin (b + a)) :
    crossingAux (w'.map (rightLetter a)) P z z' = 0 :=
  crossingAux_map_eq_zero (f := fun i => ⟨i.val + a, by omega⟩) (rightPos_injective a)
    (fun _ => rfl) (fun i => Fin.ext (by simp only [rightPos]; omega)) w' P hz z'

/-- The crossings of a split union between strands of the first word. -/
theorem crossing_leftPos_leftPos (x y : Fin a) :
    crossing (splitUnion w w') (leftPos b x) (leftPos b y) = crossing w x y := by
  rw [crossing, splitUnion, crossingAux_append, crossingAux_rightLetter, add_zero]
  · exact crossingAux_map (f := fun i => ⟨i.val, by omega⟩) (leftPos_injective b) (fun _ => rfl)
      (fun _ => rfl) w 1 1 (fun _ => rfl) x y
  · intro z
    rw [inv_strandPerm_rightPos]
    exact (leftPos_ne_rightPos x z).symm

/-- The strands of the first word meet no other strand. -/
theorem crossingAux_leftLetter (y : Fin b) (z' : Fin (b + a)) :
    crossingAux (w.map (leftLetter b)) 1 (rightPos a y) z' = 0 :=
  crossingAux_map_eq_zero (f := fun i => ⟨i.val, by omega⟩) (leftPos_injective b) (fun _ => rfl)
    (fun _ => rfl) w 1 (fun z => leftPos_ne_rightPos z y) z'

/-- The crossings of a split union between strands of the second word. -/
theorem crossing_rightPos_rightPos (x y : Fin b) :
    crossing (splitUnion w w') (rightPos a x) (rightPos a y) = crossing w' x y := by
  rw [crossing, splitUnion, crossingAux_append, crossingAux_leftLetter, zero_add]
  exact crossingAux_map (f := fun i => ⟨i.val + a, by omega⟩) (rightPos_injective a)
    (fun _ => rfl) (fun i => Fin.ext (by simp only [rightPos]; omega)) w' _ 1
      (inv_strandPerm_rightPos w) x y

/-- A split union has no crossings between the two words. -/
theorem crossing_leftPos_rightPos (x : Fin a) (y : Fin b) :
    crossing (splitUnion w w') (leftPos b x) (rightPos a y) = 0 := by
  rw [crossing, splitUnion, crossingAux_append, crossingAux_comm, crossingAux_leftLetter,
    crossingAux_rightLetter, add_zero]
  intro z
  rw [inv_strandPerm_rightPos]
  exact (leftPos_ne_rightPos x z).symm

/-- A sum over all strands of a split union. -/
theorem sum_strands {M : Type*} [AddCommMonoid M] (F : Fin (b + a) → M) :
    ∑ z, F z = ∑ x : Fin a, F (leftPos b x) + ∑ y : Fin b, F (rightPos a y) := by
  refine (Fintype.sum_bijective (Sum.elim (leftPos b) (rightPos a)) ⟨?_, fun z => ?_⟩ _ _
    fun _ => rfl).symm.trans (Fintype.sum_sum_type _)
  · exact (leftPos_injective b).sumElim (rightPos_injective a) leftPos_ne_rightPos
  · obtain ⟨x, rfl⟩ | ⟨y, rfl⟩ := eq_leftPos_or_eq_rightPos z
    exacts [⟨.inl x, rfl⟩, ⟨.inr y, rfl⟩]

/-- **The linking matrix of a split union** has the two linking matrices as diagonal blocks. -/
theorem linkingMatrix_splitUnion :
    (linkingMatrix (splitUnion w w')).submatrix (componentEquiv w w') (componentEquiv w w') =
      Matrix.fromBlocks (linkingMatrix w) 0 0 (linkingMatrix w') := by
  have hl : ∀ x, Component.mk (splitUnion w w') (leftPos b x) =
      componentEquiv w w' (.inl (Component.mk w x)) := fun _ => rfl
  have hr : ∀ y, Component.mk (splitUnion w w') (rightPos a y) =
      componentEquiv w w' (.inr (Component.mk w' y)) := fun _ => rfl
  have h0 : ∀ x y, crossing (splitUnion w w') (rightPos a y) (leftPos b x) = 0 := fun x y =>
    (crossing_comm _ _ _).trans (crossing_leftPos_rightPos w w' x y)
  ext (c | c) (d | d) <;>
    simp [linkingMatrix, sum_strands, hl, hr, h0, crossing_leftPos_leftPos,
      crossing_rightPos_rightPos, crossing_leftPos_rightPos]

end Link

section Rank

/-- The rank of a matrix with two diagonal blocks. -/
theorem rank_fromBlocks {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m m ℚ)
    (B : Matrix n n ℚ) : (Matrix.fromBlocks A 0 0 B).rank = A.rank + B.rank := by
  let e := LinearEquiv.sumArrowLequivProdArrow m n ℚ ℚ
  let i := (LinearMap.range A.mulVecLin).subtype.prodMap (LinearMap.range B.mulVecLin).subtype
  have hi : LinearMap.range i = LinearMap.range (A.mulVecLin.prodMap B.mulVecLin) := by
    rw [LinearMap.range_prodMap, LinearMap.range_prodMap, Submodule.range_subtype,
      Submodule.range_subtype]
  have h : (Matrix.fromBlocks A 0 0 B).mulVecLin =
      e.symm.toLinearMap ∘ₗ (A.mulVecLin.prodMap B.mulVecLin) ∘ₗ e.toLinearMap := by
    refine LinearMap.ext fun x => ?_
    rw [Matrix.mulVecLin_apply, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.zero_mulVec,
      add_zero, zero_add]
    rfl
  rw [Matrix.rank, h, LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _ e.range,
    LinearEquiv.finrank_map_eq, ← hi, LinearMap.finrank_range_of_inj, Module.finrank_prod]
  · rfl
  · exact (Submodule.subtype_injective _).prodMap (Submodule.subtype_injective _)

end Rank

section Value

variable {a b : ℕ} (w : List (Fin (a - 1) × Bool)) (w' : List (Fin (b - 1) × Bool))

/-- The number of components of a split union. -/
theorem card_component_splitUnion : Fintype.card (Component (splitUnion w w')) =
    Fintype.card (Component w) + Fintype.card (Component w') := by
  rw [← Fintype.card_congr (componentEquiv w w'), Fintype.card_sum]

/-- **The nullities of the linking matrices add up.** -/
theorem nullity_splitUnion : Broda.IsInvariant.nullity (splitUnion w w') =
    Broda.IsInvariant.nullity w + Broda.IsInvariant.nullity w' := by
  have h : ((linkingMatrix (splitUnion w w')).map (Int.cast : ℤ → ℚ)).rank =
      ((linkingMatrix w).map (Int.cast : ℤ → ℚ)).rank +
        ((linkingMatrix w').map (Int.cast : ℤ → ℚ)).rank := by
    rw [← rank_fromBlocks, ← Matrix.rank_submatrix _ (componentEquiv w w') (componentEquiv w w'),
      Matrix.submatrix_map, linkingMatrix_splitUnion, Matrix.fromBlocks_map]
    simp
  have h₁ := Matrix.rank_le_card_width ((linkingMatrix w).map (Int.cast : ℤ → ℚ))
  have h₂ := Matrix.rank_le_card_width ((linkingMatrix w').map (Int.cast : ℤ → ℚ))
  rw [Broda.IsInvariant.nullity, h, card_component_splitUnion, Broda.IsInvariant.nullity,
    Broda.IsInvariant.nullity]
  omega

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C] (k : Type*) [Field k] [Linear k C] {J : Type*} [Fintype J]
  {θ : 𝟭 C ≅ 𝟭 C} (V : J → C) [HasBiproduct V]

/-- **The invariant of a split union**, with every component coloured by the Kirby colour, is the
product of the invariants. -/
theorem kirbySum_splitUnion (hθ : IsTwist θ) (hk : Function.Bijective (algebraMap k (End (𝟙_ C)))) :
    braidClosureValue.kirbySum k θ V (splitUnion w w') =
      braidClosureValue.kirbySum k θ V w * braidClosureValue.kirbySum k θ V w' := by
  let E : (Component w → J) × (Component w' → J) ≃ (Component (splitUnion w w') → J) :=
    (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans
      ((componentEquiv w w').arrowCongr (Equiv.refl _))
  have hE : ∀ p x, E p (componentEquiv w w' x) = Sum.elim p.1 p.2 x := fun p x =>
    congrArg (Sum.elim p.1 p.2) ((componentEquiv w w').symm_apply_apply x)
  rw [braidClosureValue.kirbySum, braidClosureValue.kirbySum, braidClosureValue.kirbySum,
    Finset.sum_mul_sum, ← E.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [colouredTrace_splitUnion w w' θ V hθ, endScalar_comp hk, ← (componentEquiv w w').prod_comp,
    Fintype.prod_sum_type]
  have hl : (fun c => E (p, q) (leftComponent w w' c)) = p := funext fun c => hE (p, q) (.inl c)
  have hr : (fun c => E (p, q) (rightComponent w w' c)) = q := funext fun c => hE (p, q) (.inr c)
  simp only [hl, hr, hE, Sum.elim_inl, Sum.elim_inr]
  ring

/-- **The value of a split union is the product of the values**, as for a connected sum. -/
theorem value_splitUnion (hθ : IsTwist θ) (hk : Function.Bijective (algebraMap k (End (𝟙_ C))))
    {x : k} (hx : x ≠ 0) (hN : premodularDim k θ ≠ 0) :
    Broda.IsInvariant.value k θ V x (splitUnion w w') =
      Broda.IsInvariant.value k θ V x w * Broda.IsInvariant.value k θ V x w' := by
  rw [Broda.IsInvariant.value, kirbySum_splitUnion w w' k V hθ hk, nullity_splitUnion,
    card_component_splitUnion]
  push_cast
  rw [add_sub_add_comm, zpow_add₀ hx, neg_add, zpow_add₀ hN, Broda.IsInvariant.value,
    Broda.IsInvariant.value]
  ring

end Value

end Checks.StateSums
