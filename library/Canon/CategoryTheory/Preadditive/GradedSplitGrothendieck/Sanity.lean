/-
Tests for the split Grothendieck group of a graded additive category.
-/
import Canon.CategoryTheory.Preadditive.GradedSplitGrothendieck
import Canon.CategoryTheory.Preadditive.GradedSplitGrothendieck.Widening.Underlying
import Canon.Lemmas.CategoryTheory.GradedRank

/-!
# Tests for `GradedSplitGrothendieckGroup`

* The two relations hold, with their consequences (isomorphic objects, zero objects, iterated
  shifts); the classes span the module and generate it as a group; the universal property.
* The group under the module is the split Grothendieck group of the category, on which `qˢ` acts
  by the shift.
* For the complexes of finite-dimensional rational vector spaces, the dimensions of the terms are
  defined on `K₀`; the class of the line in degree `0` generates a free module of rank one, so
  that `q` does not act trivially and the classes `[ℚ{s}]` are distinct.
-/

namespace CategoryTheory.GradedSplitGrothendieckSanity

open Limits LaurentPolynomial GradedSplitGrothendieckGroup

universe v u

section General

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasBinaryBiproducts C]
  [HasShift C ℤ]

/-- Relation (i): `[f] = [f₁] + [f₂]` whenever `f ≅ f₁ ⊕ f₂`. -/
theorem of_eq_add_of_iso {f f₁ f₂ : C} (e : f ≅ f₁ ⊞ f₂) :
    (of f : GradedSplitGrothendieckGroup C) = of f₁ + of f₂ :=
  GradedSplitGrothendieckGroup.of_eq_add_of_iso e

/-- The class of a direct sum is the sum of the classes. -/
theorem of_biprod (f₁ f₂ : C) :
    (of (f₁ ⊞ f₂) : GradedSplitGrothendieckGroup C) = of f₁ + of f₂ :=
  of_eq_add_of_iso (Iso.refl _)

/-- Relation (ii): `[f{s}] = qˢ [f]`. -/
theorem of_shift (f : C) (s : ℤ) :
    (of (f⟦s⟧) : GradedSplitGrothendieckGroup C) = (T s : ℤ[T;T⁻¹]) • of f :=
  GradedSplitGrothendieckGroup.of_shift f s

/-- Isomorphic objects have the same class. -/
theorem of_eq_of_iso {f g : C} (e : f ≅ g) : (of f : GradedSplitGrothendieckGroup C) = of g := by
  have h : (of f : GradedSplitGrothendieckGroup C) + of f = of g + of f :=
    (of_biprod f f).symm.trans (of_eq_add_of_iso (biprod.mapIso e (Iso.refl f)))
  exact add_right_cancel h

/-- A zero object has class `0`. -/
theorem of_eq_zero_of_isZero {z : C} (hz : IsZero z) :
    (of z : GradedSplitGrothendieckGroup C) = 0 := by
  have h := of_eq_add_of_iso (hz.iso ((biprod_isZero_iff z z).2 ⟨hz, hz⟩))
  simpa using h

/-- The shift by `0` does not change the class. -/
theorem of_shift_zero (f : C) : (of (f⟦(0 : ℤ)⟧) : GradedSplitGrothendieckGroup C) = of f := by
  rw [of_shift, T_zero, one_smul]

/-- Shifting twice multiplies the class by `qˢ⁺ᵗ`. -/
theorem of_shift_shift (f : C) (s t : ℤ) :
    (of ((f⟦s⟧)⟦t⟧) : GradedSplitGrothendieckGroup C) = (T (s + t) : ℤ[T;T⁻¹]) • of f := by
  rw [of_shift, of_shift, smul_smul, ← T_add, add_comm]

/-- The class of `f₁ ⊕ f₂{s}` is `[f₁] + qˢ [f₂]`. -/
theorem of_biprod_shift (f₁ f₂ : C) (s : ℤ) :
    (of (f₁ ⊞ f₂⟦s⟧) : GradedSplitGrothendieckGroup C) = of f₁ + (T s : ℤ[T;T⁻¹]) • of f₂ := by
  rw [of_biprod, of_shift]

/-- The module `K₀(C)` is spanned by the classes of the objects. -/
theorem span_range_of :
    Submodule.span ℤ[T;T⁻¹] (Set.range (of : C → GradedSplitGrothendieckGroup C)) = ⊤ :=
  GradedSplitGrothendieckGroup.span_range_of

/-- The classes of the objects generate `K₀(C)` already as an abelian group. -/
theorem closure_range_of :
    AddSubgroup.closure (Set.range (of : C → GradedSplitGrothendieckGroup C)) = ⊤ :=
  GradedSplitGrothendieckGroup.closure_range_of

/-- The universal property: a function `φ` on the objects with values in a `ℤ[q, q⁻¹]`-module
that satisfies the two relations factors through exactly one linear map `K₀(C) → A`. -/
theorem existsUnique_linearMap {A : Type*} [AddCommGroup A] [Module ℤ[T;T⁻¹] A] (φ : C → A)
    (h₁ : ∀ f f₁ f₂ : C, (f ≅ f₁ ⊞ f₂) → φ f = φ f₁ + φ f₂)
    (h₂ : ∀ (f : C) (s : ℤ), φ (f⟦s⟧) = (T s : ℤ[T;T⁻¹]) • φ f) :
    ∃! L : GradedSplitGrothendieckGroup C →ₗ[ℤ[T;T⁻¹]] A, ∀ f : C, L (of f) = φ f := by
  refine ⟨lift φ h₁ h₂, lift_of φ h₁ h₂, fun L hL => ?_⟩
  refine LinearMap.ext_on_range span_range_of fun f => ?_
  rw [hL, lift_of]

/-- Two linear maps out of `K₀(C)` that agree on the classes of the objects are equal. -/
theorem linearMap_ext {A : Type*} [AddCommGroup A] [Module ℤ[T;T⁻¹] A]
    {L L' : GradedSplitGrothendieckGroup C →ₗ[ℤ[T;T⁻¹]] A} (h : ∀ f : C, L (of f) = L' (of f)) :
    L = L' :=
  LinearMap.ext_on_range span_range_of h

/-- A combination of objects is a relation exactly when every function on the objects that
satisfies the two relations, extended linearly, kills it. -/
theorem mem_relations_iff (x : C →₀ ℤ[T;T⁻¹]) :
    x ∈ relations C ↔ ∀ φ : C → GradedSplitGrothendieckGroup C,
      (∀ f f₁ f₂ : C, (f ≅ f₁ ⊞ f₂) → φ f = φ f₁ + φ f₂) →
      (∀ (f : C) (s : ℤ), φ (f⟦s⟧) = (T s : ℤ[T;T⁻¹]) • φ f) →
        Finsupp.linearCombination ℤ[T;T⁻¹] φ x = 0 := by
  constructor
  · intro hx φ h₁ h₂
    have h : lift φ h₁ h₂ (mk C x) = 0 := by rw [(mk_eq_zero_iff x).2 hx, map_zero]
    exact h
  · intro h
    have h' := h of (fun _ _ _ e => of_eq_add_of_iso e) of_shift
    have key : Finsupp.linearCombination ℤ[T;T⁻¹] (of : C → GradedSplitGrothendieckGroup C) =
        mk C :=
      Finsupp.lhom_ext' fun f => LinearMap.ext_ring (by simp [of])
    rw [key] at h'
    exact (mk_eq_zero_iff x).1 h'

/-- The abelian group under the module `K₀(C)` is the split Grothendieck group of `C`: the
classes of the objects correspond, and `qˢ [f]` corresponds to the class of the shift `f{s}`. -/
theorem exists_addEquiv_splitGrothendieckGroup :
    ∃ e : GradedSplitGrothendieckGroup C ≃+ SplitGrothendieckGroup C,
      (∀ f : C, e (of f) = SplitGrothendieckGroup.of f) ∧
        ∀ (f : C) (s : ℤ), e ((T s : ℤ[T;T⁻¹]) • of f) = SplitGrothendieckGroup.of (f⟦s⟧) :=
  GradedSplitGrothendieckGroup.exists_addEquiv_splitGrothendieckGroup

end General

section Complexes

open CategoryTheory.GradedRank

/-- The additive category of cochain complexes of finite-dimensional rational vector spaces; the
grading shift is the shift of complexes, `(K{s})ⁱ = Kⁱ⁺ˢ`. -/
abbrev Complexes : Type 1 := CochainComplex (FGModuleCat.{0} ℚ) ℤ

/-- The complex with the line `ℚ` in degree `0` and zero in the other degrees. -/
noncomputable def line : Complexes :=
  (HomologicalComplex.single (FGModuleCat.{0} ℚ) (ComplexShape.up ℤ) 0).obj (FGModuleCat.of ℚ ℚ)

/-- The sequence of the dimensions of the terms of a complex. -/
noncomputable def termRank (K : Complexes) : IntSeq :=
  fun i => (Module.finrank ℚ (K.X i) : ℤ)

/-- The dimensions of the terms, as a linear map on `K₀` with values in the sequences of
integers, on which `T s` acts by translation. -/
noncomputable def gradedRank :
    GradedSplitGrothendieckGroup Complexes →ₗ[ℤ[T;T⁻¹]] IntSeq :=
  lift termRank
    (fun K K₁ K₂ e => IntSeq.ext fun i => by
      change (Module.finrank ℚ (K.X i) : ℤ) =
        (Module.finrank ℚ (K₁.X i) : ℤ) + (Module.finrank ℚ (K₂.X i) : ℤ)
      rw [finrank_X_eq_add_of_iso e i, Nat.cast_add])
    (fun K s => IntSeq.ext fun i => (IntSeq.T_smul_apply s (termRank K) i).symm)

theorem gradedRank_of (K : Complexes) (i : ℤ) :
    gradedRank (of K) i = Module.finrank ℚ (K.X i) :=
  congrArg (fun a : IntSeq => a i) (lift_of termRank _ _ K)

theorem gradedRank_of_line (i : ℤ) : gradedRank (of line) i = if i = 0 then 1 else 0 := by
  rw [gradedRank_of, line, finrank_X_single]
  split_ifs <;> rfl

/-- The dimensions of the terms of a complex depend only on its class in `K₀`, additively, and
multiplication by `qˢ` translates them by `s`. -/
theorem exists_addMonoidHom_finrank :
    ∃ φ : GradedSplitGrothendieckGroup Complexes →+ (ℤ → ℤ),
      (∀ (K : Complexes) (i : ℤ), φ (of K) i = Module.finrank ℚ (K.X i)) ∧
        ∀ (s : ℤ) (x : GradedSplitGrothendieckGroup Complexes) (i : ℤ),
          φ ((T s : ℤ[T;T⁻¹]) • x) i = φ x (i + s) :=
  ⟨{ toFun := fun x => gradedRank x
     map_zero' := map_zero gradedRank
     map_add' := map_add gradedRank }, gradedRank_of, fun s x i => by
    change gradedRank ((T s : ℤ[T;T⁻¹]) • x) i = gradedRank x (i + s)
    rw [map_smul, IntSeq.T_smul_apply]⟩

/-- The class of the line in degree `0` generates a free module of rank one: no nonzero Laurent
polynomial kills it. -/
theorem smul_of_line_injective :
    Function.Injective fun p : ℤ[T;T⁻¹] => p • (of line : GradedSplitGrothendieckGroup Complexes) := by
  intro p p' h
  have h' : p • gradedRank (of line) = p' • gradedRank (of line) := by
    rw [← map_smul, ← map_smul]
    exact congrArg gradedRank h
  refine LaurentPolynomial.ext fun i => ?_
  have hi := congrFun h' (-i)
  rwa [IntSeq.smul_apply_of_delta p _ gradedRank_of_line,
    IntSeq.smul_apply_of_delta p' _ gradedRank_of_line, neg_neg] at hi

/-- The class of the line is not zero. -/
theorem of_line_ne_zero : (of line : GradedSplitGrothendieckGroup Complexes) ≠ 0 := by
  intro h
  have h' := gradedRank_of_line 0
  rw [h, map_zero] at h'
  exact zero_ne_one h'

/-- The powers of `q` act on the class of the line without fixed points: `qˢ [ℚ] = qᵗ [ℚ]` only
for `s = t`. -/
theorem T_smul_of_line_eq_iff (s t : ℤ) :
    (T s : ℤ[T;T⁻¹]) • (of line : GradedSplitGrothendieckGroup Complexes) =
      (T t : ℤ[T;T⁻¹]) • of line ↔ s = t := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have h' := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff s)
    (smul_of_line_injective h : (T s : ℤ[T;T⁻¹]) = T t)
  simp only [T_apply, if_true] at h'
  by_contra hst
  rw [if_neg (Ne.symm hst)] at h'
  exact one_ne_zero h'

/-- The classes of the shifts of the line are pairwise distinct. -/
theorem of_shift_line_eq_iff (s t : ℤ) :
    (of (line⟦s⟧) : GradedSplitGrothendieckGroup Complexes) = of (line⟦t⟧) ↔ s = t := by
  rw [of_shift, of_shift, T_smul_of_line_eq_iff]

/-- The class of the shift of the line by `1` is `q` times the class of the line. -/
theorem of_shift_line :
    (of (line⟦(1 : ℤ)⟧) : GradedSplitGrothendieckGroup Complexes) = (T 1 : ℤ[T;T⁻¹]) • of line :=
  of_shift line 1

/-- The class of the plane in degree `0` is twice the class of the line. -/
theorem of_biprod_line :
    (of (line ⊞ line) : GradedSplitGrothendieckGroup Complexes) = of line + of line :=
  of_biprod line line

/-- `[ℚ ⊕ ℚ{1}] = (1 + q) [ℚ]`. -/
theorem of_biprod_line_shift :
    (of (line ⊞ line⟦(1 : ℤ)⟧) : GradedSplitGrothendieckGroup Complexes) =
      (1 + T 1 : ℤ[T;T⁻¹]) • of line := by
  rw [of_biprod_shift, add_smul, one_smul]

/-- The plane and the line have different classes. -/
theorem of_biprod_line_ne : (of (line ⊞ line) : GradedSplitGrothendieckGroup Complexes) ≠ of line := by
  rw [of_biprod_line]
  intro h
  exact of_line_ne_zero (by simpa using h)

end Complexes

end CategoryTheory.GradedSplitGrothendieckSanity
