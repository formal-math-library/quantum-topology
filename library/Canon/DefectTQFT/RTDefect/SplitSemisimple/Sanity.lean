/-
Tests of split semisimple categories.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.SplitSemisimple

/-!
# Split semisimple categories, tested

Finite-dimensional vector spaces over any field are an example.  In a category with kernels the
simple objects obey Schur's lemma, so only their endomorphisms have to be scalars
(`isSplitSemisimple_iff_of_hasKernels`).  Without kernels this is not enough: two lines with a
nilpotent morphism between them are semisimple with scalar endomorphisms, but not split semisimple
(`OddLines.not_isSplitSemisimple`).  In a split semisimple category every morphism splits
(`exists_comp_comp_eq`), as that nilpotent one does not.
-/

namespace RefinedNotions

universe w v u

open CategoryTheory Limits TensorCat DefectTQFT.RTDefect

/-- Finite-dimensional vector spaces are split semisimple. -/
theorem isSplitSemisimple_vectorSpaces (k : Type u) [Field k] :
    IsSplitSemisimple k (FGModuleCat.{u} k) :=
  .fgModuleCat k

section General

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- With kernels a category is split semisimple if it is semisimple with scalar endomorphisms of its
simple objects. -/
theorem isSplitSemisimple_iff_of_hasKernels [HasKernels C] :
    IsSplitSemisimple k C ↔
      IsSemisimple C ∧ ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X)) :=
  ⟨fun h => ⟨h.1, h.2.1⟩, fun h => .of_hasKernels h.1 h.2⟩

/-- There are no nonzero morphisms between simple objects that are not isomorphic. -/
theorem eq_zero_of_isEmpty_iso (h : IsSplitSemisimple k C) {X Y : C} [Simple X] [Simple Y]
    [IsEmpty (X ≅ Y)] (f : X ⟶ Y) : f = 0 := by
  by_contra hf
  have := h.2.2 X Y f inferInstance inferInstance hf
  exact isEmptyElim (asIso f)

/-- Every morphism `f` splits: there is a morphism `g` back with `f ≫ g ≫ f = f`. -/
theorem exists_comp_comp_eq (h : IsSplitSemisimple k C) {X Y : C} (f : X ⟶ Y) :
    ∃ g : Y ⟶ X, f ≫ g ≫ f = f := by
  classical
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := h.1.1 X
  obtain ⟨m, T, c, hT, ⟨hc⟩, ⟨e'⟩⟩ := h.1.1 Y
  -- by induction on the number of simple summands of `Y` to which `f` is not zero
  induction hd : (Finset.univ.filter fun j => f ≫ e'.hom ≫ c.π j ≠ 0).card using
    Nat.strong_induction_on generalizing f with | _ d ih
  subst hd
  by_cases hf : ∃ j, f ≫ e'.hom ≫ c.π j ≠ 0
  · obtain ⟨j, hj⟩ := hf
    obtain ⟨i, hi⟩ : ∃ i, b.ι i ≫ e.inv ≫ f ≫ e'.hom ≫ c.π j ≠ 0 := by
      by_contra! h0
      refine hj ?_
      rw [← cancel_epi e.inv, comp_zero, ← Category.id_comp (e.inv ≫ _), ← IsBilimit.total hb,
        Preadditive.sum_comp]
      exact Finset.sum_eq_zero fun i _ => by rw [Category.assoc, h0, comp_zero]
    have := h.2.2 _ _ _ (hS i) (hT j) hi
    set a := b.ι i ≫ e.inv ≫ f ≫ e'.hom ≫ c.π j with ha
    obtain ⟨g₀, hg₀⟩ : ∃ g₀ : Y ⟶ X, (f - f ≫ g₀ ≫ f) ≫ e'.hom ≫ c.π j = 0 :=
      ⟨e'.hom ≫ c.π j ≫ inv a ≫ b.ι i ≫ e.inv, by
        simp only [Preadditive.sub_comp, Category.assoc, ← ha, IsIso.inv_hom_id,
          Category.comp_id, sub_self]⟩
    have hlt : (Finset.univ.filter fun l => (f - f ≫ g₀ ≫ f) ≫ e'.hom ≫ c.π l ≠ 0).card <
        (Finset.univ.filter fun l => f ≫ e'.hom ≫ c.π l ≠ 0).card := by
      refine Finset.card_lt_card ⟨fun l hl => ?_, fun hs => ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
        refine fun h0 => hl ?_
        simp only [Preadditive.sub_comp, Category.assoc, h0, comp_zero, sub_zero]
      · exact (Finset.mem_filter.1 (hs (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩))).2 hg₀
    obtain ⟨g, hg⟩ := ih _ hlt (f - f ≫ g₀ ≫ f) rfl
    have h1 : f ≫ (𝟙 Y - g₀ ≫ f) = f - f ≫ g₀ ≫ f := by simp
    have h2 : (𝟙 X - f ≫ g₀) ≫ f = f - f ≫ g₀ ≫ f := by simp
    refine ⟨g₀ + (𝟙 Y - g₀ ≫ f) ≫ g ≫ (𝟙 X - f ≫ g₀), ?_⟩
    rw [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, Category.assoc, h2,
      reassoc_of% h1, hg]
    simp
  · push Not at hf
    have h0 : f = 0 := by
      rw [← cancel_mono e'.hom, zero_comp, ← Category.comp_id (f ≫ e'.hom), ← IsBilimit.total hc,
        Preadditive.comp_sum]
      exact Finset.sum_eq_zero fun j _ => by
        rw [← Category.assoc, Category.assoc f, hf, zero_comp]
    exact ⟨0, by rw [h0, zero_comp]⟩

end General

/-- Two lines, an even and an odd one. -/
inductive OddLines : Type
  | even
  | odd
  deriving DecidableEq

namespace OddLines

/-- The morphisms are rational numbers.  The composition of two morphisms between different lines is
zero, every other one is the product. -/
instance : Category.{0} OddLines where
  Hom _ _ := ℚ
  id _ := (1 : ℚ)
  comp {x y z} f g := if x ≠ y ∧ y ≠ z then (0 : ℚ) else (f * g : ℚ)
  id_comp f := by simp
  comp_id f := by simp
  assoc {w x y z} f g h := by
    cases w <;> cases x <;> cases y <;> cases z <;> simp [mul_assoc]

theorem comp_def {x y z : OddLines} (f : x ⟶ y) (g : y ⟶ z) :
    f ≫ g = if x ≠ y ∧ y ≠ z then (0 : ℚ) else (show ℚ from f) * (show ℚ from g) :=
  rfl

instance : Preadditive OddLines where
  homGroup _ _ := inferInstanceAs (AddCommGroup ℚ)
  add_comp x y z f f' g := by
    simp only [comp_def]
    split_ifs
    · exact (add_zero (0 : ℚ)).symm
    · exact add_mul (R := ℚ) _ _ _
  comp_add x y z f g g' := by
    simp only [comp_def]
    split_ifs
    · exact (add_zero (0 : ℚ)).symm
    · exact mul_add (R := ℚ) _ _ _

instance : Linear ℚ OddLines where
  homModule _ _ := inferInstanceAs (Module ℚ ℚ)
  smul_comp x y z r f g := by
    simp only [comp_def]
    split_ifs
    · exact (mul_zero (r : ℚ)).symm
    · exact mul_assoc (G := ℚ) _ _ _
  comp_smul x y z f r g := by
    simp only [comp_def]
    split_ifs
    · exact (mul_zero (r : ℚ)).symm
    · exact mul_left_comm (G := ℚ) _ _ _

/-- The morphism `1` between two lines. -/
def unit (x y : OddLines) : x ⟶ y :=
  (1 : ℚ)

theorem unit_ne_zero (x y : OddLines) : unit x y ≠ 0 :=
  one_ne_zero (α := ℚ)

/-- Going from a line to the other and back is zero. -/
theorem comp_eq_zero {x y : OddLines} (h : x ≠ y) (f : x ⟶ y) (g : y ⟶ x) : f ≫ g = 0 :=
  if_pos ⟨h, h.symm⟩

/-- So no morphism between the two lines is invertible. -/
theorem not_isIso {x y : OddLines} (h : x ≠ y) (f : x ⟶ y) : ¬ IsIso f := fun _ =>
  unit_ne_zero x x ((IsIso.hom_inv_id f).symm.trans (comp_eq_zero h f _))

/-- Both lines are simple. -/
instance simple (x : OddLines) : Simple x where
  mono_isIso_iff_nonzero {y} f _ := by
    refine ⟨fun _ h => unit_ne_zero x x ?_, fun hf => ?_⟩
    · exact (IsIso.inv_hom_id f).symm.trans ((congrArg (_ ≫ ·) h).trans comp_zero)
    · obtain rfl : y = x := by
        by_contra h
        exact unit_ne_zero x y ((cancel_mono f).1
          ((comp_eq_zero (Ne.symm h) (unit x y) f).trans zero_comp.symm))
      have h (a b : y ⟶ y) : a ≫ b = (show ℚ from a) * (show ℚ from b) :=
        if_neg fun h : y ≠ y ∧ y ≠ y => h.1 rfl
      exact ⟨((show ℚ from f)⁻¹ : ℚ), (h _ _).trans (mul_inv_cancel₀ (G₀ := ℚ) hf),
        (h _ _).trans (inv_mul_cancel₀ (G₀ := ℚ) hf)⟩

/-- The lines are semisimple, with scalar endomorphisms. -/
theorem isSemisimple_and_scalar : IsSemisimple OddLines ∧
    ∀ X : OddLines, Simple X → Function.Bijective (algebraMap ℚ (End X)) :=
  ⟨⟨fun X => IsSemisimpleObject.of_simple X⟩, fun X _ =>
    ⟨fun r s h => by simpa using (show (r * 1 : ℚ) = s * 1 from h),
      fun f => ⟨f, mul_one (M := ℚ) f⟩⟩⟩

/-- But they are not split semisimple. -/
theorem not_isSplitSemisimple : ¬ IsSplitSemisimple ℚ OddLines := fun h =>
  not_isIso (x := even) (y := odd) (by decide) _
    (h.2.2 _ _ (unit even odd) inferInstance inferInstance (unit_ne_zero _ _))

end OddLines

end RefinedNotions
