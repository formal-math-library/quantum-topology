/-
A contractible complex of images of idempotents on 1-morphisms: the alternating sum of the
classes in the split Grothendieck category vanishes.
-/
import Canon.Lemmas.Bicategory.Decategorification
import Canon.Bicategory.GradedDecategorification

/-!
# The classes of the terms of a contractible complex

Let `f 0, …, f (M + 1)` be 1-morphisms of a locally preadditive bicategory with idempotents
`e i`, and let `d i : f i ⟶ f (i + 1)` and `s i : f (i + 1) ⟶ f i` be 2-morphisms between the
images of the `e i`, that is `e i ≫ d i = d i = d i ≫ e (i + 1)` and
`e (i + 1) ≫ s i = s i = s i ≫ e i`. They form a contraction
(`CategoryTheory.Bicategory.IsContraction`) when `d 0 ≫ s 0 = e 0`,
`s i ≫ d i + d (i + 1) ≫ s (i + 1) = e (i + 1)`, `s M ≫ d M = e (M + 1)` and
`s (i + 1) ≫ s i ≫ d i ≫ d (i + 1) = 0`; the last condition holds when `d` is a differential,
and also when `s ≫ s = 0`, so that the conditions are the same for the 2-morphisms read
backwards. Then the images of the `e i` are the terms of a split exact sequence, and

* `CategoryTheory.Bicategory.IsContraction.sum_neg_one_pow_smul_classOfIdem`: the alternating
  sum of the classes of the images vanishes in the split Grothendieck category;
* `CategoryTheory.Bicategory.IsContraction.sum_neg_one_pow_smul_classOfShiftedIdem`: the same
  for a graded bicategory and homogeneous `d i` and `s i`, with grading shifts;
* `CategoryTheory.Bicategory.IsContraction.map`: a contraction is carried along maps of
  2-morphisms that are additive and compatible with the vertical composition.
-/

namespace CategoryTheory.Bicategory

open Bicategory

universe w v u w' v' u'

section Contraction

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]

/-- A contraction of a complex of images of idempotents: 1-morphisms `f 0, …, f (M + 1)` with
endomorphisms `e i`, 2-morphisms `d i : f i ⟶ f (i + 1)` and `s i : f (i + 1) ⟶ f i` between
the images of the `e i`, with `d 0 ≫ s 0 = e 0`,
`s i ≫ d i + d (i + 1) ≫ s (i + 1) = e (i + 1)`, `s M ≫ d M = e (M + 1)` and
`s (i + 1) ≫ s i ≫ d i ≫ d (i + 1) = 0`. -/
structure IsContraction {a b : B} (M : ℕ) (f : ℕ → (a ⟶ b)) (e : ∀ i, f i ⟶ f i)
    (d : ∀ i, f i ⟶ f (i + 1)) (s : ∀ i, f (i + 1) ⟶ f i) : Prop where
  /-- The 2-morphism `d i` begins with `e i`. -/
  idem_comp_d : ∀ i, i ≤ M → e i ≫ d i = d i
  /-- The 2-morphism `d i` ends in `e (i + 1)`. -/
  d_comp_idem : ∀ i, i ≤ M → d i ≫ e (i + 1) = d i
  /-- The 2-morphism `s i` begins with `e (i + 1)`. -/
  idem_comp_s : ∀ i, i ≤ M → e (i + 1) ≫ s i = s i
  /-- The 2-morphism `s i` ends in `e i`. -/
  s_comp_idem : ∀ i, i ≤ M → s i ≫ e i = s i
  /-- Two steps back followed by two steps forward vanish. -/
  s_s_d_d : ∀ i, i < M → s (i + 1) ≫ s i ≫ d i ≫ d (i + 1) = 0
  /-- At the first term, a step forward followed by a step back is the idempotent. -/
  d_comp_s_zero : d 0 ≫ s 0 = e 0
  /-- At a middle term, the two ways around add up to the idempotent. -/
  s_comp_d_add : ∀ i, i < M → s i ≫ d i + d (i + 1) ≫ s (i + 1) = e (i + 1)
  /-- At the last term, a step back followed by a step forward is the idempotent. -/
  s_comp_d_last : s M ≫ d M = e (M + 1)

namespace IsContraction

variable {a b : B} {M : ℕ} {f : ℕ → (a ⟶ b)} {e : ∀ i, f i ⟶ f i} {d : ∀ i, f i ⟶ f (i + 1)}
  {s : ∀ i, f (i + 1) ⟶ f i}

/-- A contraction is carried along maps of 2-morphisms that are additive and compatible with
the vertical composition. -/
theorem map (h : IsContraction M f e d s) {B' : Type u'} [Bicategory.{w', v'} B']
    [∀ a b : B', Preadditive (a ⟶ b)] {a' b' : B'} {f' : ℕ → (a' ⟶ b')}
    (Φ : ∀ i j, (f i ⟶ f j) →+ (f' i ⟶ f' j))
    (hΦ : ∀ (i j l : ℕ) (η : f i ⟶ f j) (θ : f j ⟶ f l), Φ i l (η ≫ θ) = Φ i j η ≫ Φ j l θ) :
    IsContraction M f' (fun i => Φ i i (e i)) (fun i => Φ i (i + 1) (d i))
      (fun i => Φ (i + 1) i (s i)) where
  idem_comp_d i hi := by rw [← hΦ, h.idem_comp_d i hi]
  d_comp_idem i hi := by rw [← hΦ, h.d_comp_idem i hi]
  idem_comp_s i hi := by rw [← hΦ, h.idem_comp_s i hi]
  s_comp_idem i hi := by rw [← hΦ, h.s_comp_idem i hi]
  s_s_d_d i hi := by rw [← hΦ, ← hΦ, ← hΦ, h.s_s_d_d i hi, map_zero]
  d_comp_s_zero := by rw [← hΦ, h.d_comp_s_zero]
  s_comp_d_add i hi := by rw [← hΦ, ← hΦ, ← map_add, h.s_comp_d_add i hi]
  s_comp_d_last := by rw [← hΦ, h.s_comp_d_last]

variable [LocallyPreadditive B]

/-- The alternating sum of the classes of the terms of a contractible complex of images of
idempotents vanishes: for a contraction of 1-morphisms `f 0, …, f (M + 1)` with idempotents
`e i`, the sum of the classes `(-1) ^ i • [f i, e i]` is zero. -/
theorem sum_neg_one_pow_smul_classOfIdem (h : IsContraction M f e d s)
    (he : ∀ i, e i ≫ e i = e i) :
    ∑ i ∈ Finset.range (M + 2),
      ((-1 : ℤ) ^ i) • SplitGrothendieck.classOfIdem (f i) (e i) (he i) = 0 := by
  -- the composites `s i ≫ d i` are idempotents
  have hv : ∀ i, i ≤ M → (s i ≫ d i) ≫ s i ≫ d i = s i ≫ d i := by
    intro i hi
    rcases i with _ | i
    · rw [Category.assoc, ← Category.assoc (d 0), h.d_comp_s_zero, h.idem_comp_d 0 hi]
    · have h1 : d (i + 1) ≫ s (i + 1) = e (i + 1) - s i ≫ d i :=
        eq_sub_of_add_eq' (h.s_comp_d_add i (by omega))
      rw [Category.assoc, ← Category.assoc (d (i + 1)), h1, Preadditive.sub_comp,
        Preadditive.comp_sub, h.idem_comp_d (i + 1) hi, Category.assoc, h.s_s_d_d i (by omega),
        sub_zero]
  -- the composites `d i ≫ s i` are idempotents
  have hu : ∀ i, i ≤ M → (d i ≫ s i) ≫ d i ≫ s i = d i ≫ s i := by
    intro i hi
    rcases i with _ | i
    · rw [h.d_comp_s_zero, he 0]
    · have h1 : d (i + 1) ≫ s (i + 1) = e (i + 1) - s i ≫ d i :=
        eq_sub_of_add_eq' (h.s_comp_d_add i (by omega))
      have h2 : e (i + 1) ≫ s i ≫ d i = s i ≫ d i := by
        rw [← Category.assoc, h.idem_comp_s i (by omega)]
      have h3 : (s i ≫ d i) ≫ e (i + 1) = s i ≫ d i := by
        rw [Category.assoc, h.d_comp_idem i (by omega)]
      rw [h1, Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.comp_sub, he (i + 1), h2,
        h3, hv i (by omega), sub_self, sub_zero]
  -- the two composites have the same class
  have huv : ∀ i (hi : i ≤ M), SplitGrothendieck.classOfIdem (f i) (d i ≫ s i) (hu i hi) =
      SplitGrothendieck.classOfIdem (f (i + 1)) (s i ≫ d i) (hv i hi) := fun i hi =>
    SplitGrothendieck.classOfIdem_eq_of_factor _ _ (d i) (s i) rfl rfl
  -- the class of a middle term is the sum of the classes of the two composites
  have hsum : ∀ i (hi : i < M),
      SplitGrothendieck.classOfIdem (f (i + 1)) (e (i + 1)) (he (i + 1)) =
        SplitGrothendieck.classOfIdem (f (i + 1)) (s i ≫ d i) (hv i hi.le) +
          SplitGrothendieck.classOfIdem (f (i + 1)) (d (i + 1) ≫ s (i + 1)) (hu (i + 1) hi) := by
    intro i hi
    have h1 : d (i + 1) ≫ s (i + 1) = e (i + 1) - s i ≫ d i :=
      eq_sub_of_add_eq' (h.s_comp_d_add i hi)
    have h12 : (s i ≫ d i) ≫ d (i + 1) ≫ s (i + 1) = 0 := by
      rw [h1, Preadditive.comp_sub, Category.assoc, h.d_comp_idem i hi.le, hv i hi.le, sub_self]
    have h21 : (d (i + 1) ≫ s (i + 1)) ≫ s i ≫ d i = 0 := by
      rw [h1, Preadditive.sub_comp, ← Category.assoc, h.idem_comp_s i hi.le, hv i hi.le,
        sub_self]
    rw [← SplitGrothendieck.classOfIdem_add _ _ _ (hv i hi.le) (hu (i + 1) hi) h12 h21]
    exact SplitGrothendieck.classOfIdem_congr _ (h.s_comp_d_add i hi).symm _ _
  -- the partial alternating sums
  have key : ∀ m (hm : m ≤ M),
      ∑ i ∈ Finset.range (m + 1),
          ((-1 : ℤ) ^ i) • SplitGrothendieck.classOfIdem (f i) (e i) (he i) =
        ((-1 : ℤ) ^ m) • SplitGrothendieck.classOfIdem (f m) (d m ≫ s m) (hu m hm) := by
    intro m hm
    induction m with
    | zero =>
      rw [Finset.sum_range_one]
      exact congrArg _ (SplitGrothendieck.classOfIdem_congr _ h.d_comp_s_zero.symm _ _)
    | succ m ih =>
      rw [Finset.sum_range_succ, ih (by omega), hsum m (by omega), huv m (by omega), pow_succ,
        smul_add, mul_smul, mul_smul, neg_one_zsmul, neg_one_zsmul, smul_neg, smul_neg]
      abel
  rw [Finset.sum_range_succ, key M le_rfl, huv M le_rfl, pow_succ, mul_smul, neg_one_zsmul,
    smul_neg, SplitGrothendieck.classOfIdem_congr _ h.s_comp_d_last.symm (he (M + 1))
      (hv M le_rfl), add_neg_cancel]

end IsContraction

end Contraction

section Graded

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]

/-- The graded form of `IsContraction.sum_neg_one_pow_smul_classOfIdem`: in a graded
bicategory, for a contraction with idempotents `e i` of degree zero on 1-morphisms `f i` with
grading shifts `t i`, a differential `d i` of degree `t i - t (i + 1)` and a contracting
homotopy `s i` of degree `t (i + 1) - t i`, the alternating sum of the classes of the shifted
images vanishes. -/
theorem IsContraction.sum_neg_one_pow_smul_classOfShiftedIdem {a b : B} {M : ℕ}
    {f : ℕ → (a ⟶ b)} {e : ∀ i, f i ⟶ f i} {d : ∀ i, f i ⟶ f (i + 1)}
    {s : ∀ i, f (i + 1) ⟶ f i} (h : IsContraction M f e d s) (he : ∀ i, e i ≫ e i = e i)
    (t : ℕ → ℤ) (hedeg : ∀ i, e i ∈ Grading.deg (f i) (f i) 0)
    (hddeg : ∀ i, d i ∈ Grading.deg (f i) (f (i + 1)) (t i - t (i + 1)))
    (hsdeg : ∀ i, s i ∈ Grading.deg (f (i + 1)) (f i) (t (i + 1) - t i)) :
    ∑ i ∈ Finset.range (M + 2), ((-1 : ℤ) ^ i) •
      SplitGrothendieck.classOfShiftedIdem (f i) (t i) (e i) (he i) (hedeg i) = 0 :=
  IsContraction.sum_neg_one_pow_smul_classOfIdem (B := Shifted B) (a := Shifted.mk a)
    (b := Shifted.mk b)
    (f := fun i => (Shifted.Hom.mk (f i) (t i) : Shifted.Hom (Shifted.mk a) (Shifted.mk b)))
    (e := fun i => ⟨e i, Grading.mem_of_eq (sub_self (t i)).symm (hedeg i)⟩)
    (d := fun i => ⟨d i, hddeg i⟩) (s := fun i => ⟨s i, hsdeg i⟩)
    { idem_comp_d := fun i hi => Subtype.ext (h.idem_comp_d i hi)
      d_comp_idem := fun i hi => Subtype.ext (h.d_comp_idem i hi)
      idem_comp_s := fun i hi => Subtype.ext (h.idem_comp_s i hi)
      s_comp_idem := fun i hi => Subtype.ext (h.s_comp_idem i hi)
      s_s_d_d := fun i hi => Subtype.ext (h.s_s_d_d i hi)
      d_comp_s_zero := Subtype.ext h.d_comp_s_zero
      s_comp_d_add := fun i hi => Subtype.ext (h.s_comp_d_add i hi)
      s_comp_d_last := Subtype.ext h.s_comp_d_last }
    (fun i => Subtype.ext (he i))

end Graded

end CategoryTheory.Bicategory
