/-
The total complex of a map of complexes, seen as a complex with two terms.
-/
import Canon.Lemmas.CategoryTheory.Limits.FiniteSupportCoproduct
import Mathlib.Algebra.Homology.ComplexShapeSigns
import Mathlib.Algebra.Homology.Double
import Mathlib.Algebra.Homology.TotalComplexSymmetry
import Mathlib.CategoryTheory.Comma.Arrow
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Total complexes of two-term complexes

A map of complexes is a complex with two terms, in two successive heights, that are themselves
complexes.  Its total complex is the direct sum of the terms of both, and the map is negated in the
odd degrees of its source.

## Main definitions

* `ClarkMorrisonWalker.CrossingTensor.pair`: the total complex.
* `ClarkMorrisonWalker.CrossingTensor.inl`, `ClarkMorrisonWalker.CrossingTensor.inr`: the terms of
  the two complexes in it.

## Main results

* `ClarkMorrisonWalker.CrossingTensor.existsUnique_desc`: it is the direct sum of these terms.
-/

open CategoryTheory Limits ComplexShape HomologicalComplex

universe v u

noncomputable section

namespace ClarkMorrisonWalker.CrossingTensor

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]

/-- The complex in the heights `k` and `k + 1` whose terms are the two complexes of a map. -/
abbrev rows {K L : CochainComplex C ℤ} (φ : K ⟶ L) (k : ℤ) :
    HomologicalComplex₂ C (up ℤ) (up ℤ) :=
  double φ (show (up ℤ).Rel k (k + 1) from rfl)

instance {K L : CochainComplex C ℤ} (φ : K ⟶ L) (k : ℤ) : (rows φ k).HasTotal (up ℤ) := by
  intro n
  refine hasCoproduct_of_isZero_of_finite _ {p | p.1.1 = k ∨ p.1.1 = k + 1} ?_ ?_
  · refine Set.Finite.of_finite_image (f := fun p => p.1.1)
      ((Set.toFinite {k, k + 1}).subset ?_) ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact hp
    · rintro ⟨⟨i, j⟩, h⟩ - ⟨⟨i', j'⟩, h'⟩ - (rfl : i = i')
      have : i + j = i + j' := h.trans h'.symm
      simp_all
  · rintro ⟨⟨i, j⟩, h⟩ hp
    exact (HomologicalComplex.eval C (up ℤ) j).map_isZero
      (isZero_double_X φ _ i (fun e => hp (.inl e)) fun e => hp (.inr e))

/-- The two heights are different. -/
theorem ne_succ (k : ℤ) : k ≠ k + 1 := (lt_add_one k).ne

/-- The map of two-term complexes that a commutative square gives. -/
def rowsMap {f g : Arrow (CochainComplex C ℤ)} (k : ℤ) (α : f ⟶ g) :
    rows f.hom k ⟶ rows g.hom k :=
  mkHomFromDouble _ (ne_succ k) (α.left ≫ (doubleXIso₀ g.hom _).inv)
    (α.right ≫ (doubleXIso₁ g.hom _ (ne_succ k)).inv)
    (by simp [double_d _ _ (ne_succ k)])
    fun l hl => by rw [double_d_eq_zero₀ _ _ _ _ (ne_succ k).symm, comp_zero]

/-- The double complex with these two rows, indexed by its columns. -/
def columns (k : ℤ) : Arrow (CochainComplex C ℤ) ⥤ HomologicalComplex₂ C (up ℤ) (up ℤ) where
  obj f := (rows f.hom k).flip
  map α := (HomologicalComplex₂.flipFunctor C (up ℤ) (up ℤ)).map (rowsMap k α)
  map_id f := by
    refine (congrArg (HomologicalComplex₂.flipFunctor C (up ℤ) (up ℤ)).map ?_).trans
      (CategoryTheory.Functor.map_id _ _)
    ext1 <;> simp [rowsMap]
  map_comp α β := by
    refine (congrArg (HomologicalComplex₂.flipFunctor C (up ℤ) (up ℤ)).map ?_).trans
      (Functor.map_comp _ _ _)
    ext1 <;> simp [rowsMap]

instance (k : ℤ) (f : Arrow (CochainComplex C ℤ)) : ((columns k).obj f).HasTotal (up ℤ) :=
  inferInstanceAs ((rows f.hom k).flip.HasTotal (up ℤ))

/-- The **total complex of a map of complexes**, seen as a complex with two terms in the heights
`k` and `k + 1`: the map is negated in the odd degrees of its source. -/
abbrev pair (k : ℤ) : Arrow (CochainComplex C ℤ) ⥤ CochainComplex C ℤ where
  obj f := ((columns k).obj f).total (up ℤ)
  map α := HomologicalComplex₂.total.map ((columns k).map α) (up ℤ)
  map_id f := by rw [CategoryTheory.Functor.map_id, HomologicalComplex₂.total.map_id]
  map_comp α β := by rw [Functor.map_comp, HomologicalComplex₂.total.map_comp]

section

variable (f : Arrow (CochainComplex C ℤ)) (k j : ℤ)

/-- The terms of the first row in the double complex. -/
def first : f.left.X j ⟶ (((columns k).obj f).X j).X k :=
  (doubleXIso₀ f.hom _).inv.f j

/-- The terms of the second row in the double complex. -/
def second : f.right.X j ⟶ (((columns k).obj f).X j).X (k + 1) :=
  (doubleXIso₁ f.hom _ (ne_succ k)).inv.f j

instance : IsIso (first f k j) :=
  inferInstanceAs (IsIso ((doubleXIso₀ f.hom (show (up ℤ).Rel k (k + 1) from rfl)).inv.f j))

instance : IsIso (second f k j) :=
  inferInstanceAs (IsIso ((doubleXIso₁ f.hom (show (up ℤ).Rel k (k + 1) from rfl)
    (ne_succ k)).inv.f j))

/-- The first row carries the differential of the first complex. -/
theorem first_d : first f k j ≫ (((columns k).obj f).d j (j + 1)).f k =
    f.left.d j (j + 1) ≫ first f k (j + 1) :=
  (doubleXIso₀ f.hom (show (up ℤ).Rel k (k + 1) from rfl)).inv.comm j (j + 1)

/-- The second row carries the differential of the second complex. -/
theorem second_d : second f k j ≫ (((columns k).obj f).d j (j + 1)).f (k + 1) =
    f.right.d j (j + 1) ≫ second f k (j + 1) :=
  (doubleXIso₁ f.hom (show (up ℤ).Rel k (k + 1) from rfl) (ne_succ k)).inv.comm j (j + 1)

/-- The first row is sent to the second one by the map of complexes. -/
theorem first_next : first f k j ≫ (((columns k).obj f).X j).d k (k + 1) =
    f.hom.f j ≫ second f k j := by
  have h := double_d f.hom (show (up ℤ).Rel k (k + 1) from rfl) (ne_succ k)
  exact congrArg (fun φ => φ.f j) ((congrArg ((doubleXIso₀ f.hom _).inv ≫ ·) h).trans
    (Iso.inv_hom_id_assoc _ _))

/-- The second row is the last one. -/
theorem second_next : second f k j ≫ (((columns k).obj f).X j).d (k + 1) (k + 1 + 1) = 0 := by
  have h := double_d_eq_zero₀ f.hom (show (up ℤ).Rel k (k + 1) from rfl) (k + 1) (k + 1 + 1)
    (ne_succ k).symm
  exact congrArg (fun φ => φ.f j) ((congrArg ((doubleXIso₁ f.hom _ (ne_succ k)).inv ≫ ·) h).trans
    comp_zero)

/-- The double complex has no other rows. -/
theorem isZero_columns {i : ℤ} (h : i ≠ k) (h' : i ≠ k + 1) :
    IsZero ((((columns k).obj f).X j).X i) :=
  (HomologicalComplex.eval C (up ℤ) j).map_isZero (isZero_double_X f.hom _ i h h')

variable {f} {g : Arrow (CochainComplex C ℤ)} (α : f ⟶ g)

/-- The first row is natural in the map of complexes. -/
theorem first_map : first f k j ≫ (((columns k).map α).f j).f k = α.left.f j ≫ first g k j := by
  have h : (doubleXIso₀ f.hom _).inv ≫ (rowsMap k α).f k =
      α.left ≫ (doubleXIso₀ g.hom _).inv := by simp [rowsMap]
  exact congrArg (fun φ => φ.f j) h

/-- The second row is natural in the map of complexes. -/
theorem second_map : second f k j ≫ (((columns k).map α).f j).f (k + 1) =
    α.right.f j ≫ second g k j := by
  have h : (doubleXIso₁ f.hom _ (ne_succ k)).inv ≫ (rowsMap k α).f (k + 1) =
      α.right ≫ (doubleXIso₁ g.hom _ (ne_succ k)).inv := by simp [rowsMap]
  exact congrArg (fun φ => φ.f j) h

end

omit [HasFiniteBiproducts C] in
/-- The differential of a total complex at one of its summands. -/
theorem ι_d (K : HomologicalComplex₂ C (up ℤ) (up ℤ)) [K.HasTotal (up ℤ)] {i j r : ℤ}
    (h : i + j = r) (h₁ : i + 1 + j = r + 1) (h₂ : i + (j + 1) = r + 1) :
    K.ιTotal (up ℤ) i j r h ≫ (K.total (up ℤ)).d r (r + 1) =
      (K.d i (i + 1)).f j ≫ K.ιTotal (up ℤ) (i + 1) j (r + 1) h₁ +
        i.negOnePow • ((K.X i).d j (j + 1) ≫ K.ιTotal (up ℤ) i (j + 1) (r + 1) h₂) := by
  rw [HomologicalComplex₂.total_d, Preadditive.comp_add, HomologicalComplex₂.ι_D₁,
    HomologicalComplex₂.ι_D₂, K.d₁_eq (up ℤ) (show (up ℤ).Rel i (i + 1) from rfl) j (r + 1) h₁,
    K.d₂_eq (up ℤ) i (show (up ℤ).Rel j (j + 1) from rfl) (r + 1) h₂]
  exact congrArg (· + _) (one_smul _ _)

variable (f : Arrow (CochainComplex C ℤ)) (k : ℤ) {j r : ℤ}

/-- The terms of the first complex in the total complex. -/
def inl (h : j + k = r) : f.left.X j ⟶ ((pair k).obj f).X r :=
  first f k j ≫ ((columns k).obj f).ιTotal (up ℤ) j k r h

/-- The terms of the second complex in the total complex. -/
def inr (h : j + (k + 1) = r) : f.right.X j ⟶ ((pair k).obj f).X r :=
  second f k j ≫ ((columns k).obj f).ιTotal (up ℤ) j (k + 1) r h

/-- The differential at a term of the first complex. -/
theorem inl_d (h : j + k = r) (h' : j + 1 + k = r + 1) (h'' : j + (k + 1) = r + 1) :
    inl f k h ≫ ((pair k).obj f).d r (r + 1) =
      f.left.d j (j + 1) ≫ inl f k h' + j.negOnePow • f.hom.f j ≫ inr f k h'' := by
  refine (Category.assoc _ _ _).trans ((congrArg _ (ι_d _ h h' h'')).trans ?_)
  rw [Preadditive.comp_add, Linear.comp_units_smul, ← Category.assoc, first_d, ← Category.assoc,
    first_next, Category.assoc, Category.assoc]
  rfl

/-- The differential at a term of the second complex. -/
theorem inr_d (h : j + (k + 1) = r) (h' : j + 1 + (k + 1) = r + 1) :
    inr f k h ≫ ((pair k).obj f).d r (r + 1) = f.right.d j (j + 1) ≫ inr f k h' := by
  refine (Category.assoc _ _ _).trans ((congrArg _ (ι_d _ h h' (by omega))).trans ?_)
  rw [Preadditive.comp_add, Linear.comp_units_smul, ← Category.assoc, second_d, ← Category.assoc,
    second_next, Category.assoc, zero_comp, smul_zero, add_zero]
  rfl

/-- The total complex is the **direct sum of the terms** of the two complexes. -/
theorem existsUnique_desc {A : C} (a : ∀ j, j + k = r → (f.left.X j ⟶ A))
    (b : ∀ j, j + (k + 1) = r → (f.right.X j ⟶ A)) :
    ∃! φ : ((pair k).obj f).X r ⟶ A, (∀ j h, inl f k (j := j) h ≫ φ = a j h) ∧
      ∀ j h, inr f k (j := j) h ≫ φ = b j h := by
  have H (j i : ℤ) (h : j + i = r) : ∃ c : (((columns k).obj f).X j).X i ⟶ A,
      (∀ e : k = i, first f k j ≫ eqToHom (by rw [e]) ≫ c = a j (e ▸ h)) ∧
        ∀ e : k + 1 = i, second f k j ≫ eqToHom (by rw [e]) ≫ c = b j (e ▸ h) := by
    by_cases e : k = i
    · subst e
      exact ⟨inv (first f k j) ≫ a j h, fun _ => by simp, fun e => ((ne_succ k) e.symm).elim⟩
    · by_cases e' : k + 1 = i
      · subst e'
        exact ⟨inv (second f k j) ≫ b j h, fun e => ((ne_succ k) e).elim, fun _ => by simp⟩
      · exact ⟨0, fun h => (e h).elim, fun h => (e' h).elim⟩
  choose c hc hc' using H
  refine ⟨((columns k).obj f).totalDesc c, ⟨fun j h => ?_, fun j h => ?_⟩, fun φ hφ => ?_⟩
  · rw [inl, Category.assoc, HomologicalComplex₂.ι_totalDesc]
    simpa using hc j k h rfl
  · rw [inr, Category.assoc, HomologicalComplex₂.ι_totalDesc]
    simpa using hc' j (k + 1) h rfl
  · refine HomologicalComplex₂.total.hom_ext (up ℤ) fun j i h => ?_
    rw [HomologicalComplex₂.ι_totalDesc]
    by_cases e : k = i
    · subst e
      rw [← cancel_epi (first f k j), ← Category.assoc]
      exact (hφ.1 j h).trans (by simpa using (hc j k h rfl).symm)
    · by_cases e' : k + 1 = i
      · subst e'
        rw [← cancel_epi (second f k j), ← Category.assoc]
        exact (hφ.2 j h).trans (by simpa using (hc' j (k + 1) h rfl).symm)
      · exact (isZero_columns f k j (Ne.symm e) (Ne.symm e')).eq_of_src _ _

variable {f} {g : Arrow (CochainComplex C ℤ)} (α : f ⟶ g)

/-- The terms of the first complex are natural. -/
theorem inl_map (h : j + k = r) :
    inl f k h ≫ ((pair k).map α).f r = α.left.f j ≫ inl g k h := by
  refine (Category.assoc _ _ _).trans
    ((congrArg _ (HomologicalComplex₂.ιTotal_map _ _ _ _ _ _ _ _)).trans ?_)
  rw [← Category.assoc, first_map, Category.assoc]
  rfl

/-- The terms of the second complex are natural. -/
theorem inr_map (h : j + (k + 1) = r) :
    inr f k h ≫ ((pair k).map α).f r = α.right.f j ≫ inr g k h := by
  refine (Category.assoc _ _ _).trans
    ((congrArg _ (HomologicalComplex₂.ιTotal_map _ _ _ _ _ _ _ _)).trans ?_)
  rw [← Category.assoc, second_map, Category.assoc]
  rfl

end ClarkMorrisonWalker.CrossingTensor
