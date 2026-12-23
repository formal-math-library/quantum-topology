/-
The dichromatic invariant of a split union of two closed braids.
-/
import Canon.Lemmas.BraidRep.CablePlace
import Canon.Lemmas.Braid.Geometric
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.ReshetikhinTuraev.LinkingMatrix
import Canon.Lemmas.TensorCat.EndScalar
import Canon.QuantumInvariant.Dichromatic

/-!
# Multiplicativity for split unions

For words `w` on `a` strands and `w'` on `b` strands, `Dichromatic.splitUnion w w'` is the word
on `b + a` strands with the letters of `w` on the first `a` strands and those of `w'` on the
others; its closure is the split union of the closures.  The invariant of a split union of
coloured closed braids is the product of theirs, so the same holds of the evaluation and of the
normalised invariant of dotted links.

* `Dichromatic.colouredTrace_splitUnion`.
* `Dichromatic.colourEvaluation_splitUnion`, `Dichromatic.kirbyEvaluation_splitUnion`.
* `Dichromatic.linkInvariant_splitUnion`.
-/

universe w v v' u u'

open CategoryTheory MonoidalCategory Limits TensorCat ReshetikhinTuraev BraidRep

namespace Dichromatic

variable {a b : ℕ}

/-- A letter of a word on the first strands as a letter on all strands. -/
def leftLetter (b : ℕ) (l : Fin (a - 1) × Bool) : Fin (b + a - 1) × Bool :=
  (⟨l.1.val, by omega⟩, l.2)

/-- A letter of a word on the last strands as a letter on all strands. -/
def rightLetter (a : ℕ) (l : Fin (b - 1) × Bool) : Fin (b + a - 1) × Bool :=
  (⟨l.1.val + a, by omega⟩, l.2)

/-- The word of the split union of two closed braids. -/
def splitUnion (w : List (Fin (a - 1) × Bool)) (w' : List (Fin (b - 1) × Bool)) :
    List (Fin (b + a - 1) × Bool) :=
  w.map (leftLetter b) ++ w'.map (rightLetter a)

/-- A position among the first strands. -/
def leftPos (b : ℕ) (x : Fin a) : Fin (b + a) := ⟨x.val, by omega⟩

/-- A position among the last strands. -/
def rightPos (a : ℕ) (x : Fin b) : Fin (b + a) := ⟨x.val + a, by omega⟩

theorem leftPos_injective (b : ℕ) : Function.Injective (leftPos b : Fin a → Fin (b + a)) :=
  fun _ _ h => Fin.ext (Fin.ext_iff.1 h :)

theorem rightPos_injective (a : ℕ) : Function.Injective (rightPos a : Fin b → Fin (b + a)) :=
  fun _ _ h => Fin.ext (Nat.add_right_cancel (Fin.ext_iff.1 h :))

theorem leftPos_ne_rightPos (x : Fin a) (y : Fin b) : leftPos b x ≠ rightPos a y := fun h => by
  simp only [leftPos, rightPos, Fin.ext_iff] at h
  omega

theorem eq_leftPos_or_eq_rightPos (z : Fin (b + a)) :
    (∃ x : Fin a, z = leftPos b x) ∨ ∃ y : Fin b, z = rightPos a y := by
  by_cases h : z.val < a
  · exact Or.inl ⟨⟨z.val, h⟩, rfl⟩
  · exact Or.inr ⟨⟨z.val - a, by omega⟩, Fin.ext (show z.val = z.val - a + a by omega)⟩

theorem adjSwap_leftLetter_leftPos (l : Fin (a - 1) × Bool) (x : Fin a) :
    Braid.BraidGroup.adjSwap (b + a) (leftLetter b l).1 (leftPos b x) =
      leftPos b (Braid.BraidGroup.adjSwap a l.1 x) :=
  (leftPos_injective b).swap_apply ⟨l.1.val, by omega⟩ ⟨l.1.val + 1, by omega⟩ x

theorem adjSwap_rightLetter_rightPos (l : Fin (b - 1) × Bool) (x : Fin b) :
    Braid.BraidGroup.adjSwap (b + a) (rightLetter a l).1 (rightPos a x) =
      rightPos a (Braid.BraidGroup.adjSwap b l.1 x) := by
  have h2 : (⟨(rightLetter a l).1.val + 1, by
      have := l.1.isLt; simp only [rightLetter]; omega⟩ : Fin (b + a)) =
      rightPos a ⟨l.1.val + 1, by omega⟩ :=
    Fin.ext (show l.1.val + a + 1 = l.1.val + 1 + a by omega)
  unfold Braid.BraidGroup.adjSwap
  rw [h2]
  exact (rightPos_injective a).swap_apply ⟨l.1.val, by omega⟩ ⟨l.1.val + 1, by omega⟩ x

theorem adjSwap_leftLetter_rightPos (l : Fin (a - 1) × Bool) (x : Fin b) :
    Braid.BraidGroup.adjSwap (b + a) (leftLetter b l).1 (rightPos a x) = rightPos a x := by
  have h := l.1.isLt
  unfold Braid.BraidGroup.adjSwap
  refine Equiv.swap_apply_of_ne_of_ne ?_ ?_ <;>
    simp only [leftLetter, rightPos, ne_eq, Fin.ext_iff] <;> omega

theorem adjSwap_rightLetter_leftPos (l : Fin (b - 1) × Bool) (x : Fin a) :
    Braid.BraidGroup.adjSwap (b + a) (rightLetter a l).1 (leftPos b x) = leftPos b x := by
  have h := l.1.isLt
  unfold Braid.BraidGroup.adjSwap
  refine Equiv.swap_apply_of_ne_of_ne ?_ ?_ <;>
    simp only [rightLetter, leftPos, ne_eq, Fin.ext_iff] <;> omega

theorem strandPerm_splitUnion_leftPos (w : List (Fin (a - 1) × Bool))
    (w' : List (Fin (b - 1) × Bool)) (x : Fin a) :
    Braid.strandPerm (splitUnion w w') (leftPos b x) = leftPos b (Braid.strandPerm w x) := by
  induction w generalizing x with
  | nil =>
    induction w' with
    | nil => rfl
    | cons l w' ih =>
      change (Braid.strandPerm (w'.map (rightLetter a)) *
        Braid.BraidGroup.adjSwap (b + a) (rightLetter a l).1) (leftPos b x) = leftPos b x
      rw [Equiv.Perm.mul_apply, adjSwap_rightLetter_leftPos]
      exact ih
  | cons l w ih =>
    change (Braid.strandPerm (splitUnion w w') *
      Braid.BraidGroup.adjSwap (b + a) (leftLetter b l).1) (leftPos b x) = _
    rw [Equiv.Perm.mul_apply, adjSwap_leftLetter_leftPos, ih]
    rfl

theorem strandPerm_splitUnion_rightPos (w : List (Fin (a - 1) × Bool))
    (w' : List (Fin (b - 1) × Bool)) (x : Fin b) :
    Braid.strandPerm (splitUnion w w') (rightPos a x) = rightPos a (Braid.strandPerm w' x) := by
  induction w with
  | nil =>
    induction w' generalizing x with
    | nil => rfl
    | cons l w' ih =>
      change (Braid.strandPerm (w'.map (rightLetter a)) *
        Braid.BraidGroup.adjSwap (b + a) (rightLetter a l).1) (rightPos a x) = _
      rw [Equiv.Perm.mul_apply, adjSwap_rightLetter_rightPos]
      exact ih _
  | cons l w ih =>
    change (Braid.strandPerm (splitUnion w w') *
      Braid.BraidGroup.adjSwap (b + a) (leftLetter b l).1) (rightPos a x) = _
    rw [Equiv.Perm.mul_apply, adjSwap_leftLetter_rightPos, ih]

variable (w : List (Fin (a - 1) × Bool)) (w' : List (Fin (b - 1) × Bool))

theorem strandPerm_splitUnion_pow_leftPos (j : ℕ) (x : Fin a) :
    (Braid.strandPerm (splitUnion w w') ^ j) (leftPos b x) =
      leftPos b ((Braid.strandPerm w ^ j) x) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ, pow_succ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      strandPerm_splitUnion_leftPos, ih]

theorem strandPerm_splitUnion_pow_rightPos (j : ℕ) (x : Fin b) :
    (Braid.strandPerm (splitUnion w w') ^ j) (rightPos a x) =
      rightPos a ((Braid.strandPerm w' ^ j) x) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ, pow_succ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      strandPerm_splitUnion_rightPos, ih]

/-- A component of the first closure in the split union. -/
def leftComponent : Component w → Component (splitUnion w w') :=
  Quotient.map (sa := Equiv.Perm.SameCycle.setoid (Braid.strandPerm w))
    (sb := Equiv.Perm.SameCycle.setoid (Braid.strandPerm (splitUnion w w'))) (leftPos b)
    fun x y h => by
      obtain ⟨j, -, hj⟩ := Equiv.Perm.SameCycle.exists_pow_eq' h
      exact ⟨(j : ℤ), by rw [zpow_natCast, strandPerm_splitUnion_pow_leftPos, hj]⟩

/-- A component of the second closure in the split union. -/
def rightComponent : Component w' → Component (splitUnion w w') :=
  Quotient.map (sa := Equiv.Perm.SameCycle.setoid (Braid.strandPerm w'))
    (sb := Equiv.Perm.SameCycle.setoid (Braid.strandPerm (splitUnion w w'))) (rightPos a)
    fun x y h => by
      obtain ⟨j, -, hj⟩ := Equiv.Perm.SameCycle.exists_pow_eq' h
      exact ⟨(j : ℤ), by rw [zpow_natCast, strandPerm_splitUnion_pow_rightPos, hj]⟩

/-- The components of a split union. -/
noncomputable def componentEquiv : Component w ⊕ Component w' ≃ Component (splitUnion w w') :=
  Equiv.ofBijective (Sum.elim (leftComponent w w') (rightComponent w w')) <| by
    constructor
    · rintro (c | c) (d | d) h <;> obtain ⟨x, rfl⟩ := Component.mk_surjective _ c <;>
        obtain ⟨y, rfl⟩ := Component.mk_surjective _ d <;>
        obtain ⟨j, -, hj⟩ := ((Component.mk_eq_mk_iff _ _ _).1 h).exists_pow_eq'
      · rw [strandPerm_splitUnion_pow_leftPos] at hj
        exact congrArg Sum.inl ((Component.mk_eq_mk_iff _ _ _).2
          ⟨(j : ℤ), by rw [zpow_natCast]; exact leftPos_injective b hj⟩)
      · rw [strandPerm_splitUnion_pow_leftPos] at hj
        exact absurd hj (leftPos_ne_rightPos _ _)
      · rw [strandPerm_splitUnion_pow_rightPos] at hj
        exact absurd hj.symm (leftPos_ne_rightPos _ _)
      · rw [strandPerm_splitUnion_pow_rightPos] at hj
        exact congrArg Sum.inr ((Component.mk_eq_mk_iff _ _ _).2
          ⟨(j : ℤ), by rw [zpow_natCast]; exact rightPos_injective a hj⟩)
    · intro c
      obtain ⟨z, rfl⟩ := Component.mk_surjective _ c
      rcases eq_leftPos_or_eq_rightPos z with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · exact ⟨Sum.inl (Component.mk w x), rfl⟩
      · exact ⟨Sum.inr (Component.mk w' y), rfl⟩

section Action

variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [BraidedCategory D]

/-- The morphism of a letter placed on its two strands. -/
def letterHom (X : D) (s : Bool) : X ⊗ X ⟶ X ⊗ X :=
  if s then (β_ X X).hom else (β_ X X).inv

/-- The action of a word with one more letter in front. -/
theorem rep_mk_cons_hom (X : D) {n : ℕ} (l : Fin (n - 1) × Bool)
    (u : List (Fin (n - 1) × Bool)) :
    (rep X n (Braid.BraidGroup.mk n (FreeGroup.mk (l :: u)))).hom =
      (rep X n (Braid.BraidGroup.mk n (FreeGroup.mk u))).hom ≫
        placeNat X (letterHom X l.2) n l.1 := by
  obtain ⟨i, s⟩ := l
  have h1 : (FreeGroup.mk ((i, s) :: u) : FreeGroup (Fin (n - 1))) =
      FreeGroup.mk [(i, s)] * FreeGroup.mk u := rfl
  have key : (rep X n (Braid.BraidGroup.mk n (FreeGroup.mk [(i, s)]))).hom =
      placeNat X (letterHom X s) n i := by
    cases n with
    | zero => exact i.elim0
    | succ m =>
      cases s with
      | true =>
        have h2 : (FreeGroup.mk [(i, true)] : FreeGroup (Fin (m + 1 - 1))) = FreeGroup.of i := rfl
        rw [h2, Braid.BraidGroup.mk_of, rep_σ X m i, gen_hom]
        exact (placeNat_eq_place X (β_ X X).hom m i).symm
      | false =>
        have h2 : (FreeGroup.mk [(i, false)] : FreeGroup (Fin (m + 1 - 1))) =
            (FreeGroup.of i)⁻¹ := rfl
        rw [h2, map_inv, map_inv, Braid.BraidGroup.mk_of, rep_σ X m i]
        exact (gen_inv X m i).trans (placeNat_eq_place X (β_ X X).inv m i).symm
  rw [h1, map_mul, map_mul, ← key]
  rfl

theorem rep_mk_nil_hom (X : D) (n : ℕ) :
    (rep X n (Braid.BraidGroup.mk n (FreeGroup.mk ([] : List (Fin (n - 1) × Bool))))).hom =
      𝟙 _ := by
  have h1 : (FreeGroup.mk ([] : List (Fin (n - 1) × Bool))) = 1 := rfl
  rw [h1, map_one, map_one]
  rfl

/-- The braid of a split union acts by the two braids on the two blocks of strands. -/
theorem rep_mk_splitUnion (X : D) :
    (rep X (b + a) (Braid.BraidGroup.mk (b + a) (FreeGroup.mk (splitUnion w w')))).hom =
      (tensorPowMul X a b).inv ≫
        ((rep X a (Braid.BraidGroup.mk a (FreeGroup.mk w))).hom ⊗ₘ
          (rep X b (Braid.BraidGroup.mk b (FreeGroup.mk w'))).hom) ≫
          (tensorPowMul X a b).hom := by
  induction w with
  | nil =>
    rw [rep_mk_nil_hom X a, id_tensorHom]
    induction w' with
    | nil =>
      rw [rep_mk_nil_hom X b, MonoidalCategory.whiskerLeft_id, Category.id_comp,
        Iso.inv_hom_id]
      exact rep_mk_nil_hom X (b + a)
    | cons l w' ih =>
      change (rep X (b + a) (Braid.BraidGroup.mk (b + a) (FreeGroup.mk
        (rightLetter a l :: splitUnion [] w')))).hom = _
      rw [rep_mk_cons_hom, rep_mk_cons_hom, ih]
      change _ ≫ placeNat X (letterHom X l.2) (b + a) (l.1.val + a) = _
      rw [← tensorPowMul_conj_whiskerLeft_placeNat X (letterHom X l.2) b l.1.val a]
      simp
  | cons l w ih =>
    change (rep X (b + a) (Braid.BraidGroup.mk (b + a) (FreeGroup.mk
      (leftLetter b l :: splitUnion w w')))).hom = _
    rw [rep_mk_cons_hom, rep_mk_cons_hom, ih]
    change _ ≫ placeNat X (letterHom X l.2) (b + a) l.1.val = _
    rw [← tensorPowMul_conj_whiskerRight_placeNat X (letterHom X l.2) b a l.1.val (by omega)]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id]

omit [BraidedCategory D] in
/-- Endomorphisms applied factor by factor split into the two blocks. -/
theorem tensorPowMap_split (X : D) : ∀ (a : ℕ) (f : Fin (b + a) → (X ⟶ X)),
    braidClosureValue.tensorPowMap (b + a) f =
      (tensorPowMul X a b).inv ≫
        (braidClosureValue.tensorPowMap a (fun x => f (leftPos b x)) ⊗ₘ
          braidClosureValue.tensorPowMap b (fun x => f (rightPos a x))) ≫
          (tensorPowMul X a b).hom
  | 0, f => by
    change _ = (λ_ _).inv ≫ (𝟙 (𝟙_ D) ⊗ₘ _) ≫ (λ_ _).hom
    rw [id_tensorHom, id_whiskerLeft]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
    rfl
  | a + 1, f => by
    have ih := tensorPowMap_split X a (fun x : Fin (b + a) => f x.succ)
    change f 0 ⊗ₘ braidClosureValue.tensorPowMap (b + a) (fun x => f x.succ) =
      (X ◁ (tensorPowMul X a b).inv ≫ (α_ X (tensorPow X a) (tensorPow X b)).inv) ≫
        ((f 0 ⊗ₘ braidClosureValue.tensorPowMap a
            (fun x => f (leftPos b x).succ)) ⊗ₘ
          braidClosureValue.tensorPowMap b (fun x => f (rightPos a x).succ)) ≫
          (α_ X (tensorPow X a) (tensorPow X b)).hom ≫ X ◁ (tensorPowMul X a b).hom
    rw [ih, associator_naturality_assoc, Category.assoc, Iso.inv_hom_id_assoc,
      ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    simp

variable [RightRigidCategory D] [Preadditive D] (θ : 𝟭 D ≅ 𝟭 D) {I : Type*} (V : I → D)
  [HasBiproduct V]

/-- The invariant of a split union of coloured closed braids is the product of theirs. -/
theorem colouredTrace_splitUnion (hθ : IsTwist θ) (col : Component (splitUnion w w') → I) :
    braidClosureValue.colouredTrace θ V (splitUnion w w') col =
      braidClosureValue.colouredTrace θ V w (fun c => col (leftComponent w w' c)) ≫
        braidClosureValue.colouredTrace θ V w' (fun c => col (rightComponent w w' c)) := by
  unfold braidClosureValue.colouredTrace
  rw [rep_mk_splitUnion, tensorPowMap_split (⨁ V) a]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [tensorHom_comp_tensorHom_assoc, ribbonTrace_conj, ribbonTrace_tensorHom hθ]
  rfl

end Action

section Evaluation

variable {k : Type w} [Field k] {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D]
  [MonoidalCategory D] [BraidedCategory D] [RightRigidCategory D] {θ : 𝟭 D ≅ 𝟭 D}

/-- The evaluation is multiplicative under split union. -/
theorem colourEvaluation_splitUnion (hθ : IsTwist θ)
    (hk : Function.Bijective (algebraMap k (End (𝟙_ D)))) {I J : Type*} [Fintype I] [Fintype J]
    (V : I ⊕ J → D) (c : I ⊕ J → k) [HasBiproduct V] (d : Set (Component w))
    (d' : Set (Component w')) :
    colourEvaluation k θ V c (splitUnion w w')
        (componentEquiv w w' '' (Sum.inl '' d ∪ Sum.inr '' d')) =
      colourEvaluation k θ V c w d * colourEvaluation k θ V c w' d' := by
  classical
  let E : (Component w → I ⊕ J) × (Component w' → I ⊕ J) ≃
      (Component (splitUnion w w') → I ⊕ J) :=
    (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans
      ((componentEquiv w w').arrowCongr (Equiv.refl _))
  have hl : ∀ p x, E p (leftComponent w w' x) = p.1 x := fun p x => by
    change Sum.elim p.1 p.2 ((componentEquiv w w').symm (componentEquiv w w' (Sum.inl x))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have hr : ∀ p x, E p (rightComponent w w' x) = p.2 x := fun p x => by
    change Sum.elim p.1 p.2 ((componentEquiv w w').symm (componentEquiv w w' (Sum.inr x))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have hcond : ∀ p, (∀ x, ((E p x).isLeft = true ↔
      x ∈ componentEquiv w w' '' (Sum.inl '' d ∪ Sum.inr '' d'))) ↔
      (∀ x, ((p.1 x).isLeft = true ↔ x ∈ d)) ∧ ∀ x, ((p.2 x).isLeft = true ↔ x ∈ d') := by
    intro p
    rw [(componentEquiv w w').surjective.forall, Sum.forall]
    simp only [(componentEquiv w w').injective.mem_set_image, Set.mem_union,
      Set.mem_image, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, exists_eq_right, and_false,
      exists_false, or_false, false_or]
    exact and_congr (forall_congr' fun x => iff_congr (by rw [← hl p x]; rfl) Iff.rfl)
      (forall_congr' fun x => iff_congr (by rw [← hr p x]; rfl) Iff.rfl)
  rw [colourEvaluation, colourEvaluation, colourEvaluation, Finset.sum_mul_sum, ← E.sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [ite_zero_mul_ite_zero, colouredTrace_splitUnion w w' θ V hθ, endScalar_comp hk]
  refine if_congr (hcond (p, q)) ?_ rfl
  rw [← (componentEquiv w w').prod_comp, Fintype.prod_sum_type]
  change ((∏ x, c (E (p, q) (leftComponent w w' x))) *
    ∏ x, c (E (p, q) (rightComponent w w' x))) * _ = _
  simp only [hl, hr]
  ring

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] {F : C ⥤ D}
  [Fintype (SimpleClass C)] [Fintype (SimpleClass D)] [HasBiproduct (colour F)]

/-- The evaluation for the Kirby colours is multiplicative under split union. -/
theorem kirbyEvaluation_splitUnion (hθ : IsTwist θ)
    (hk : Function.Bijective (algebraMap k (End (𝟙_ D)))) (d : Set (Component w))
    (d' : Set (Component w')) :
    kirbyEvaluation k θ F (splitUnion w w')
        (componentEquiv w w' '' (Sum.inl '' d ∪ Sum.inr '' d')) =
      kirbyEvaluation k θ F w d * kirbyEvaluation k θ F w' d' :=
  colourEvaluation_splitUnion w w' hθ hk _ _ d d'

omit [Field k] in
/-- The dotted components of a split union. -/
theorem ncard_splitUnion (d : Set (Component w)) (d' : Set (Component w')) :
    (componentEquiv w w' '' (Sum.inl '' d ∪ Sum.inr '' d')).ncard = d.ncard + d'.ncard := by
  rw [Set.ncard_image_of_injective _ (componentEquiv w w').injective, Set.ncard_union_eq,
    Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective]
  rw [Set.disjoint_left]
  rintro _ ⟨x, -, rfl⟩ ⟨y, -, h⟩
  exact Sum.inr_ne_inl h

/-- The invariant of dotted links is multiplicative under split union. -/
theorem linkInvariant_splitUnion (hθ : IsTwist θ)
    (hk : Function.Bijective (algebraMap k (End (𝟙_ D)))) (hC : kirbyDim k C ≠ 0)
    (d : Set (Component w)) (d' : Set (Component w')) :
    linkInvariant k θ F (splitUnion w w')
        (componentEquiv w w' '' (Sum.inl '' d ∪ Sum.inr '' d')) =
      linkInvariant k θ F w d * linkInvariant k θ F w' d' := by
  have hc : (componentEquiv w w' '' (Sum.inl '' d ∪ Sum.inr '' d'))ᶜ.ncard =
      dᶜ.ncard + d'ᶜ.ncard := by
    have h := Set.ncard_add_ncard_compl (componentEquiv w w' '' (Sum.inl '' d ∪ Sum.inr '' d'))
    rw [ncard_splitUnion, ← Nat.card_congr (componentEquiv w w'), Nat.card_sum,
      ← Set.ncard_add_ncard_compl d, ← Set.ncard_add_ncard_compl d'] at h
    omega
  rw [linkInvariant, linkInvariant, linkInvariant, kirbyEvaluation_splitUnion w w' hθ hk,
    ncard_splitUnion, hc, div_mul_div_comm, pow_add, mul_mul_mul_comm _ _ _ (_ ^ d'.ncard),
    ← zpow_add₀ hC]
  congr 3
  push_cast
  ring

end Evaluation

end Dichromatic
