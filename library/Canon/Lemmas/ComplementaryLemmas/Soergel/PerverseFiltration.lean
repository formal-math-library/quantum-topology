import Canon.RepresentationTheory.Soergel.Hodge
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.HomotopyCategory.Shift

/-!
# Steps of the perverse filtration

The quotient of two steps of a filtration by direct summands, and the smallest filtration that jumps
at a step other than `0`. Graded rational vector spaces, as complexes of `ℚ`-modules, are the Soergel
bimodules of the trivial Coxeter system over the zero representation; the line `ℚ(-1)` is a shift of
the perverse object `ℚ`.
-/

universe u v

open CategoryTheory Limits

namespace ComplementaryLemmas.PerverseFiltration

section General

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A nonzero object whose only idempotents are `0` and the identity is indecomposable. -/
theorem indecomposable_of_idempotents [HasBinaryBiproducts C] {X : C} (h₀ : ¬ IsZero X)
    (h : ∀ e : X ⟶ X, e ≫ e = e → e = 0 ∨ e = 𝟙 X) : Indecomposable X := by
  refine ⟨h₀, fun Y Z i ↦ ?_⟩
  rcases h (i.hom ≫ biprod.fst ≫ biprod.inl ≫ i.inv) (by simp) with he | he
  · refine Or.inl ((IsZero.iff_id_eq_zero Y).mpr ?_)
    have := congrArg (fun g ↦ biprod.inl ≫ i.inv ≫ g ≫ i.hom ≫ biprod.fst) he
    simpa using this
  · refine Or.inr ((IsZero.iff_id_eq_zero Z).mpr ?_)
    have := congrArg (fun g ↦ biprod.inr ≫ i.inv ≫ g ≫ i.hom ≫ biprod.snd) he
    simpa using this.symm

/-- Let `q` hold exactly where one of `p` and `r` does, and `p` and `r` exclude each other. The sum of
the `f j` with `r j` is a cokernel of the inclusion of the sum with `p j` in the sum with `q j`. -/
theorem exists_isColimit_subtype [HasFiniteBiproducts C] {J : Type*} [Finite J] (f : J → C)
    {p q r : J → Prop} (hq : ∀ j, q j ↔ p j ∨ r j) (hr : ∀ j, p j → ¬ r j) :
    ∃ (i : (⨁ Subtype.restrict p f) ⟶ ⨁ Subtype.restrict q f)
      (π : (⨁ Subtype.restrict q f) ⟶ ⨁ Subtype.restrict r f) (w : i ≫ π = 0),
      i ≫ biproduct.fromSubtype f q = biproduct.fromSubtype f p ∧
        Nonempty (IsColimit (CokernelCofork.ofπ π w)) := by
  classical
  have hp (a : {j // p j}) : q a := (hq a).2 (Or.inl a.2)
  have hr' (a : {j // r j}) : q a := (hq a).2 (Or.inr a.2)
  let i : (⨁ Subtype.restrict p f) ⟶ ⨁ Subtype.restrict q f :=
    biproduct.fromSubtype f p ≫ biproduct.toSubtype f q
  let π : (⨁ Subtype.restrict q f) ⟶ ⨁ Subtype.restrict r f :=
    biproduct.fromSubtype f q ≫ biproduct.toSubtype f r
  let s : (⨁ Subtype.restrict r f) ⟶ ⨁ Subtype.restrict q f :=
    biproduct.fromSubtype f r ≫ biproduct.toSubtype f q
  have hi (a : {j // p j}) :
      biproduct.ι _ a ≫ i = biproduct.ι (Subtype.restrict q f) ⟨a, hp a⟩ :=
    (biproduct.ι_fromSubtype_assoc f p a _).trans
      ((biproduct.ι_toSubtype f q a.1).trans (dif_pos (hp a)))
  have hs (a : {j // r j}) :
      biproduct.ι _ a ≫ s = biproduct.ι (Subtype.restrict q f) ⟨a, hr' a⟩ :=
    (biproduct.ι_fromSubtype_assoc f r a _).trans
      ((biproduct.ι_toSubtype f q a.1).trans (dif_pos (hr' a)))
  have hπ₀ (a : {j // q j}) (h : ¬ r a) : biproduct.ι _ a ≫ π = 0 :=
    (biproduct.ι_fromSubtype_assoc f q a _).trans
      ((biproduct.ι_toSubtype f r a.1).trans (dif_neg h))
  have hπ₁ (a : {j // q j}) (h : r a) :
      biproduct.ι _ a ≫ π = biproduct.ι (Subtype.restrict r f) ⟨a, h⟩ :=
    (biproduct.ι_fromSubtype_assoc f q a _).trans
      ((biproduct.ι_toSubtype f r a.1).trans (dif_pos h))
  have w : i ≫ π = 0 := biproduct.hom_ext' _ _ fun a ↦ by
    rw [← Category.assoc, hi]
    exact (hπ₀ _ (hr a a.2)).trans comp_zero.symm
  have hsπ : s ≫ π = 𝟙 _ := biproduct.hom_ext' _ _ fun a ↦ by
    rw [← Category.assoc, hs]
    exact (hπ₁ _ a.2).trans (Category.comp_id _).symm
  have : Epi π := (SplitEpi.mk s hsπ).epi
  refine ⟨i, π, w, biproduct.hom_ext' _ _ fun a ↦ ?_,
    ⟨CokernelCofork.IsColimit.ofπ' π w fun {Z} k hk ↦ ⟨s ≫ k, biproduct.hom_ext' _ _ fun a ↦ ?_⟩⟩⟩
  · rw [← Category.assoc, hi]
    exact (biproduct.ι_fromSubtype f q ⟨a, hp a⟩).trans (biproduct.ι_fromSubtype f p a).symm
  · rw [← Category.assoc]
    rcases (hq a).1 a.2 with h | h
    · have := biproduct.ι (Subtype.restrict p f) ⟨a, h⟩ ≫= hk
      rw [← Category.assoc, hi, comp_zero] at this
      rw [hπ₀ a (hr a h), zero_comp]
      exact this.symm
    · rw [hπ₁ a h]
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ k) (hs ⟨a, h⟩))

end General

/-- Graded `ℚ`-vector spaces, as complexes, with `X⟦n⟧` in degree `i` equal to `X` in degree
`i + n`. -/
abbrev Graded : Type 1 := CochainComplex (ModuleCat.{0} ℚ) ℤ

instance : HasFiniteBiproducts Graded := HasFiniteBiproducts.of_hasFiniteProducts

/-- The line `ℚ` in degree `0`. -/
noncomputable abbrev line : Graded :=
  (HomologicalComplex.single (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) 0).obj (ModuleCat.of ℚ ℚ)

/-- The line is not zero in degree `0`. -/
theorem not_isZero_line_X_zero : ¬ IsZero (line.X 0) := fun h ↦ by
  have := ModuleCat.subsingleton_of_isZero (h.of_iso
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of ℚ ℚ)).symm)
  exact one_ne_zero (Subsingleton.elim (1 : ℚ) 0)

/-- The line is indecomposable: its endomorphisms are the scalars. -/
theorem indecomposable_line : Indecomposable line := by
  refine indecomposable_of_idempotents (fun h ↦ not_isZero_line_X_zero ?_) fun e he ↦ ?_
  · rw [IsZero.iff_id_eq_zero, ← HomologicalComplex.id_f, h.eq_of_src (𝟙 line) 0,
      HomologicalComplex.zero_f]
  let S := HomologicalComplex.single (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) 0
  obtain ⟨f, rfl⟩ := S.map_surjective e
  have hf : f ≫ f = f := S.map_injective ((S.map_comp f f).trans he)
  have h1 (x : ℚ) : f.hom x = x * f.hom (1 : ℚ) := by
    have := f.hom.map_smul x (1 : ℚ)
    rwa [smul_eq_mul, mul_one, smul_eq_mul] at this
  have h2 : f.hom (1 : ℚ) * f.hom (1 : ℚ) = f.hom (1 : ℚ) :=
    (h1 (f.hom (1 : ℚ))).symm.trans (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hf) (1 : ℚ))
  rcases IsIdempotentElem.iff_eq_zero_or_one.1 h2 with h3 | h3
  · refine Or.inl ((congrArg S.map (ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_))).trans
      (S.map_zero _ _))
    exact (h1 x).trans (by rw [h3, mul_zero]; rfl)
  · refine Or.inr ((congrArg S.map (ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_))).trans
      (S.map_id _))
    exact (h1 x).trans (by rw [h3, mul_one]; rfl)

/-- The decomposition of the line `ℚ(-1)`: one perverse summand `ℚ`, with the shift `-1`. -/
noncomputable def decomposition :
    PerverseDecomposition (fun K : Graded ↦ ∀ n, n ≠ 0 → IsZero (K.X n)) (line⟦(-1 : ℤ)⟧) where
  ι := Unit
  obj _ := line
  shift _ := -1
  indecomposable _ := indecomposable_line
  perverse _ _ hn := HomologicalComplex.isZero_single_obj_X _ _ _ _ hn
  iso := (biproductUniqueIso fun _ : Unit ↦ line⟦(-1 : ℤ)⟧).symm

/-- The sum of the summands `B(i)` of `ℚ(-1)` with `i = -1` is all of `ℚ(-1)`. -/
noncomputable def sumIso :
    (⨁ Subtype.restrict (fun a ↦ decomposition.shift a = -1) decomposition.summand) ≅
      line⟦(-1 : ℤ)⟧ :=
  letI : Unique {a // decomposition.shift a = -1} := ⟨⟨⟨(), rfl⟩⟩, fun _ ↦ rfl⟩
  biproductUniqueIso _

/-- The line `ℚ(-1)` sits in degree `1`. -/
theorem not_isZero_shift_X_one : ¬ IsZero ((line⟦(-1 : ℤ)⟧).X 1) := fun h ↦
  not_isZero_line_X_zero
    (h.of_iso (CochainComplex.shiftFunctorObjXIso line (-1) 1 0 (by norm_num)).symm)

/-- The perverse cohomology `H^1(ℚ(-1)) = ℚ` is zero in degree `1`. -/
theorem isZero_perverseCohomology_X_one : IsZero ((decomposition.perverseCohomology 1).X 1) := by
  have e₁ : (decomposition.perverseCohomology 1).X 1 ≅ ((line⟦(-1 : ℤ)⟧)⟦(1 : ℤ)⟧).X 1 :=
    HomologicalComplex.Hom.isoApp ((shiftFunctor Graded (1 : ℤ)).mapIso sumIso) 1
  have e₂ : ((line⟦(-1 : ℤ)⟧)⟦(1 : ℤ)⟧).X 1 ≅ line.X 1 :=
    CochainComplex.shiftFunctorObjXIso (line⟦(-1 : ℤ)⟧) 1 1 2 (by norm_num) ≪≫
      CochainComplex.shiftFunctorObjXIso line (-1) 2 1 (by norm_num)
  exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ one_ne_zero).of_iso (e₁ ≪≫ e₂)

end ComplementaryLemmas.PerverseFiltration
