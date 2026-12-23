import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Decompositions into indecomposable objects in categories of rational vector spaces

Three categories of vector spaces over `ℚ` and the decompositions of their objects into
indecomposable objects:

* in the finite-dimensional spaces, `FGModuleCat ℚ`, the indecomposable objects are the lines,
  every object is a finite biproduct of lines and the decomposition is unique;
* in all spaces, `ModuleCat ℚ`, the indecomposable objects are again the lines and decompositions
  are unique, but a space of infinite dimension has none;
* in the finite-dimensional spaces of dimension other than `1`, the indecomposable objects are the
  planes and the spaces of dimension `3`; every object decomposes, but `2 + 2 + 2 = 3 + 3`.
-/

universe v u

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.KrullSchmidt

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

section Rank

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]

/-- For a rank function `d` with values in `ℕ` that is invariant under isomorphism, additive on
binary biproducts, zero exactly on the zero objects and that separates isomorphism classes, an
object is indecomposable if and only if its rank is not zero and is not the sum of two nonzero
ranks. -/
theorem indecomposable_iff_of_rank (d : C → ℕ) (hiso : ∀ {X Y : C}, (X ≅ Y) → d X = d Y)
    (hadd : ∀ Y Z : C, d (Y ⊞ Z) = d Y + d Z) (hzero : ∀ X : C, IsZero X ↔ d X = 0)
    (heq : ∀ X Y : C, d X = d Y → Nonempty (X ≅ Y)) (X : C) :
    Indecomposable X ↔ d X ≠ 0 ∧ ∀ Y Z : C, d X = d Y + d Z → d Y = 0 ∨ d Z = 0 := by
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨fun h1 => h0 ((hzero X).2 h1), fun Y Z hYZ => ?_⟩
    obtain ⟨e⟩ := heq X (Y ⊞ Z) (by rw [hadd, hYZ])
    rcases h Y Z e with hz | hz
    · exact Or.inl ((hzero Y).1 hz)
    · exact Or.inr ((hzero Z).1 hz)
  · rintro ⟨h0, h⟩
    refine ⟨fun hz => h0 ((hzero X).1 hz), fun Y Z e => ?_⟩
    rcases h Y Z ((hiso e).trans (hadd Y Z)) with hz | hz
    · exact Or.inl ((hzero Y).2 hz)
    · exact Or.inr ((hzero Z).2 hz)

end Rank

/-! ### Finite-dimensional spaces -/

section FiniteDimensional

/-- Finite biproducts of finite-dimensional rational vector spaces. -/
instance hasFiniteBiproducts_fgModuleCat : HasFiniteBiproducts (FGModuleCat.{0} ℚ) :=
  Abelian.hasFiniteBiproducts

/-- Isomorphic finite-dimensional spaces have the same dimension. -/
theorem finrank_eq_of_iso {X Y : FGModuleCat.{0} ℚ} (e : X ≅ Y) :
    Module.finrank ℚ X = Module.finrank ℚ Y :=
  (FGModuleCat.isoToLinearEquiv e).finrank_eq

/-- Finite-dimensional spaces of the same dimension are isomorphic. -/
theorem nonempty_iso_of_finrank_eq (X Y : FGModuleCat.{0} ℚ)
    (h : Module.finrank ℚ X = Module.finrank ℚ Y) : Nonempty (X ≅ Y) :=
  ⟨(LinearEquiv.ofFinrankEq X Y h).toFGModuleCatIso⟩

/-- A finite-dimensional space is a zero object if and only if its dimension is `0`. -/
theorem isZero_iff_finrank_eq_zero (X : FGModuleCat.{0} ℚ) :
    IsZero X ↔ Module.finrank ℚ X = 0 := by
  rw [IsZero.iff_id_eq_zero]
  constructor
  · intro h
    have : Subsingleton X := subsingleton_of_forall_eq 0 fun x => by
      simpa using congrArg (fun f : X ⟶ X => f.hom.hom x) h
    exact Module.finrank_zero_of_subsingleton
  · intro h
    have : Subsingleton X := Module.finrank_zero_iff.1 h
    ext x
    exact Subsingleton.elim _ _

/-- The dimension of a binary biproduct is the sum of the dimensions. -/
theorem finrank_biprod (Y Z : FGModuleCat.{0} ℚ) :
    Module.finrank ℚ (Y ⊞ Z : FGModuleCat.{0} ℚ) = Module.finrank ℚ Y + Module.finrank ℚ Z := by
  let F := forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)
  have := preservesBinaryBiproduct_of_preservesBiproduct F Y Z
  have : Module.Finite ℚ (F.obj Y) := inferInstanceAs (Module.Finite ℚ Y)
  have : Module.Finite ℚ (F.obj Z) := inferInstanceAs (Module.Finite ℚ Z)
  refine ((F.mapBiprod Y Z ≪≫ ModuleCat.biprodIsoProd _ _).toLinearEquiv.finrank_eq).trans ?_
  exact Module.finrank_prod

/-- The dimension of a finite biproduct is the sum of the dimensions. -/
theorem finrank_biproduct {J : Type} [Fintype J] (Y : J → FGModuleCat.{0} ℚ) :
    Module.finrank ℚ (⨁ Y : FGModuleCat.{0} ℚ) = ∑ i, Module.finrank ℚ (Y i) := by
  let F := forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)
  have : ∀ i, Module.Finite ℚ ((F.obj ∘ Y) i) := fun i => inferInstanceAs (Module.Finite ℚ (Y i))
  refine ((F.mapBiproduct Y ≪≫ ModuleCat.biproductIsoPi _).toLinearEquiv.finrank_eq).trans ?_
  exact Module.finrank_pi_fintype ℚ

/-- The indecomposable finite-dimensional spaces are the lines. -/
theorem indecomposable_iff_finrank_eq_one (X : FGModuleCat.{0} ℚ) :
    Indecomposable X ↔ Module.finrank ℚ X = 1 := by
  rw [indecomposable_iff_of_rank (fun X : FGModuleCat.{0} ℚ => Module.finrank ℚ X)
    finrank_eq_of_iso finrank_biprod isZero_iff_finrank_eq_zero nonempty_iso_of_finrank_eq]
  constructor
  · rintro ⟨h0, h⟩
    have h1 := h (FGModuleCat.of ℚ ℚ) (FGModuleCat.of ℚ (Fin (Module.finrank ℚ X - 1) → ℚ))
    have hY : Module.finrank ℚ (FGModuleCat.of ℚ ℚ) = 1 := Module.finrank_self ℚ
    have hZ : Module.finrank ℚ (FGModuleCat.of ℚ (Fin (Module.finrank ℚ X - 1) → ℚ)) =
        Module.finrank ℚ X - 1 := Module.finrank_fin_fun ℚ
    simp only [hY, hZ] at h1
    omega
  · intro h1
    refine ⟨by omega, fun Y Z h => ?_⟩
    omega

/-- Existence: every finite-dimensional space is a finite biproduct of indecomposable ones. -/
theorem exists_iso_biproduct_indecomposable_fgModuleCat (X : FGModuleCat.{0} ℚ) :
    ∃ (n : ℕ) (Y : Fin n → FGModuleCat.{0} ℚ),
      (∀ i, Indecomposable (Y i)) ∧ Nonempty (X ≅ ⨁ Y) := by
  refine ⟨Module.finrank ℚ X, fun _ => FGModuleCat.of ℚ ℚ,
    fun _ => (indecomposable_iff_finrank_eq_one _).2 (Module.finrank_self ℚ), ?_⟩
  refine nonempty_iso_of_finrank_eq _ _ ?_
  rw [finrank_biproduct]
  simp [Module.finrank_self]

/-- Uniqueness: two decompositions of a finite-dimensional space into indecomposable ones have
the same number of terms, isomorphic in pairs. -/
theorem exists_equiv_of_iso_biproduct_fgModuleCat {m n : ℕ} (Y : Fin m → FGModuleCat.{0} ℚ)
    (Z : Fin n → FGModuleCat.{0} ℚ) (hY : ∀ i, Indecomposable (Y i))
    (hZ : ∀ j, Indecomposable (Z j)) (h : Nonempty ((⨁ Y : FGModuleCat.{0} ℚ) ≅ ⨁ Z)) :
    ∃ e : Fin m ≃ Fin n, ∀ i, Nonempty (Y i ≅ Z (e i)) := by
  obtain ⟨e⟩ := h
  have hY1 := fun i => (indecomposable_iff_finrank_eq_one (Y i)).1 (hY i)
  have hZ1 := fun j => (indecomposable_iff_finrank_eq_one (Z j)).1 (hZ j)
  have hmn : m = n := by
    have := finrank_eq_of_iso e
    rw [finrank_biproduct, finrank_biproduct] at this
    simpa [hY1, hZ1] using this
  exact ⟨finCongr hmn, fun i => nonempty_iso_of_finrank_eq _ _ (by rw [hY1, hZ1])⟩

end FiniteDimensional

/-! ### All spaces -/

section AllSpaces

/-- An indecomposable rational vector space is a line: it is finite-dimensional of
dimension `1`. -/
theorem finrank_eq_one_of_indecomposable_moduleCat (X : ModuleCat.{0} ℚ) (h : Indecomposable X) :
    Module.Finite ℚ X ∧ Module.finrank ℚ X = 1 := by
  obtain ⟨h0, hsplit⟩ := h
  have hne : ∃ v : X, v ≠ 0 := by
    by_contra hall
    have : Subsingleton X :=
      subsingleton_of_forall_eq 0 fun v => by_contra fun hv => hall ⟨v, hv⟩
    exact h0 (ModuleCat.isZero_of_subsingleton X)
  obtain ⟨v, hv⟩ := hne
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (ℚ ∙ v)
  let e : X ≅ ModuleCat.of ℚ (ℚ ∙ v) ⊞ ModuleCat.of ℚ W :=
    (Submodule.prodEquivOfIsCompl (ℚ ∙ v) W hW).symm.toModuleIso ≪≫
      (ModuleCat.biprodIsoProd (ModuleCat.of ℚ (ℚ ∙ v)) (ModuleCat.of ℚ W)).symm
  have hWz : IsZero (ModuleCat.of ℚ W) := by
    rcases hsplit _ _ e with hz | hz
    · exfalso
      have hs : Subsingleton (ℚ ∙ v) := ModuleCat.subsingleton_of_isZero hz
      have h1 : (⟨v, Submodule.mem_span_singleton_self v⟩ : (ℚ ∙ v)) = 0 := Subsingleton.elim _ _
      exact hv (congrArg Subtype.val h1)
    · exact hz
  have hWs : Subsingleton W := ModuleCat.subsingleton_of_isZero hWz
  have hWbot : W = ⊥ := Submodule.eq_bot_iff W |>.2 fun w hw =>
    congrArg Subtype.val (Subsingleton.elim (⟨w, hw⟩ : W) 0)
  have htop : (ℚ ∙ v) = ⊤ := by
    have := hW.sup_eq_top
    rwa [hWbot, sup_bot_eq] at this
  have hfin : Module.Finite ℚ X := Module.finite_def.2 (htop ▸ Submodule.fg_span_singleton v)
  refine ⟨hfin, ?_⟩
  rw [← finrank_top ℚ X, ← htop]
  exact finrank_span_singleton hv

/-- A finite biproduct of finite-dimensional spaces is finite-dimensional, of dimension the sum
of the dimensions. -/
theorem finrank_biproduct_moduleCat {n : ℕ} (Y : Fin n → ModuleCat.{0} ℚ)
    (hY : ∀ i, Module.Finite ℚ (Y i)) :
    Module.Finite ℚ (⨁ Y : ModuleCat.{0} ℚ) ∧
      Module.finrank ℚ (⨁ Y : ModuleCat.{0} ℚ) = ∑ i, Module.finrank ℚ (Y i) := by
  have e : (⨁ Y : ModuleCat.{0} ℚ) ≃ₗ[ℚ] ((i : Fin n) → Y i) :=
    (ModuleCat.biproductIsoPi Y).toLinearEquiv
  exact ⟨Module.Finite.equiv e.symm, e.finrank_eq.trans (Module.finrank_pi_fintype ℚ)⟩

/-- Uniqueness holds among all rational vector spaces: two finite families of indecomposable
spaces with isomorphic biproducts have the same number of terms, isomorphic in pairs. -/
theorem exists_equiv_of_iso_biproduct_moduleCat {m n : ℕ} (Y : Fin m → ModuleCat.{0} ℚ)
    (Z : Fin n → ModuleCat.{0} ℚ) (hY : ∀ i, Indecomposable (Y i))
    (hZ : ∀ j, Indecomposable (Z j)) (h : Nonempty ((⨁ Y : ModuleCat.{0} ℚ) ≅ ⨁ Z)) :
    ∃ e : Fin m ≃ Fin n, ∀ i, Nonempty (Y i ≅ Z (e i)) := by
  obtain ⟨e⟩ := h
  have hY1 := fun i => finrank_eq_one_of_indecomposable_moduleCat (Y i) (hY i)
  have hZ1 := fun j => finrank_eq_one_of_indecomposable_moduleCat (Z j) (hZ j)
  obtain ⟨fY, rY⟩ := finrank_biproduct_moduleCat Y fun i => (hY1 i).1
  obtain ⟨fZ, rZ⟩ := finrank_biproduct_moduleCat Z fun j => (hZ1 j).1
  have hmn : m = n := by
    have := e.toLinearEquiv.finrank_eq
    rw [rY, rZ] at this
    simpa [fun i => (hY1 i).2, fun j => (hZ1 j).2] using this
  refine ⟨finCongr hmn, fun i => ?_⟩
  have := (hY1 i).1
  have := (hZ1 (finCongr hmn i)).1
  exact ⟨(LinearEquiv.ofFinrankEq (Y i) (Z (finCongr hmn i))
    ((hY1 i).2.trans (hZ1 _).2.symm)).toModuleIso⟩

/-- Existence fails among all rational vector spaces: the space of finitely supported sequences
is not a finite biproduct of indecomposable spaces. -/
theorem not_exists_iso_biproduct_indecomposable_moduleCat :
    ¬ ∃ (n : ℕ) (Y : Fin n → ModuleCat.{0} ℚ),
      (∀ i, Indecomposable (Y i)) ∧ Nonempty (ModuleCat.of ℚ (ℕ →₀ ℚ) ≅ ⨁ Y) := by
  rintro ⟨n, Y, hY, ⟨e⟩⟩
  obtain ⟨fY, -⟩ := finrank_biproduct_moduleCat Y fun i =>
    (finrank_eq_one_of_indecomposable_moduleCat (Y i) (hY i)).1
  have hfin : Module.Finite ℚ (ℕ →₀ ℚ) := Module.Finite.equiv e.toLinearEquiv.symm
  have : Finite ℕ := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℚ) (ι := ℕ))
  exact not_finite ℕ

end AllSpaces

/-! ### Finite-dimensional spaces of dimension other than one -/

section DimNeOne

/-- The finite-dimensional rational vector spaces of dimension other than `1`. -/
def dimNeOne : ObjectProperty (FGModuleCat.{0} ℚ) := fun X => Module.finrank ℚ X ≠ 1

/-- A finite sum of natural numbers, none of them `1`, is not `1`. -/
theorem sum_ne_one_of_forall_ne_one {J : Type} [Fintype J] (a : J → ℕ) (h : ∀ j, a j ≠ 1) :
    ∑ j, a j ≠ 1 := by
  intro hs
  by_cases h0 : ∀ j, a j = 0
  · rw [Finset.sum_eq_zero fun j _ => h0 j] at hs
    exact zero_ne_one hs
  · obtain ⟨j, hj⟩ := not_forall.1 h0
    have hle : a j ≤ ∑ i, a i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have := h j
    omega

/-- Having dimension other than `1` is a property of finite-dimensional rational vector spaces that
is closed under isomorphisms. -/
instance dimNeOne_isClosedUnderIsomorphisms : dimNeOne.IsClosedUnderIsomorphisms where
  of_iso e h := fun h1 => h ((finrank_eq_of_iso e).trans h1)

/-- Having dimension other than `1` is a property of finite-dimensional rational vector spaces that
is closed under finite products. -/
instance dimNeOne_isClosedUnderFiniteProducts : dimNeOne.IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape J _ := by
    refine ObjectProperty.IsClosedUnderLimitsOfShape.mk' ?_
    rintro _ ⟨F, hF⟩
    have : Fintype J := Fintype.ofFinite J
    let e : limit F ≅ ⨁ fun j : J => F.obj ⟨j⟩ :=
      HasLimit.isoOfNatIso Discrete.natIsoFunctor ≪≫ (biproduct.isoProduct _).symm
    have key : Module.finrank ℚ (limit F : FGModuleCat.{0} ℚ) ≠ 1 := by
      rw [finrank_eq_of_iso e, finrank_biproduct]
      exact sum_ne_one_of_forall_ne_one _ fun j => hF ⟨j⟩
    exact key

/-- Finite biproducts of finite-dimensional spaces of dimension other than `1`. -/
instance hasFiniteBiproducts_dimNeOne : HasFiniteBiproducts dimNeOne.FullSubcategory :=
  HasFiniteBiproducts.of_hasFiniteProducts

/-- The dimension of an object of the subcategory. -/
theorem finrank_eq_of_iso_dimNeOne {X Y : dimNeOne.FullSubcategory} (e : X ≅ Y) :
    Module.finrank ℚ X.obj = Module.finrank ℚ Y.obj :=
  finrank_eq_of_iso (dimNeOne.ι.mapIso e)

/-- Objects of the subcategory of the same dimension are isomorphic. -/
theorem nonempty_iso_of_finrank_eq_dimNeOne (X Y : dimNeOne.FullSubcategory)
    (h : Module.finrank ℚ X.obj = Module.finrank ℚ Y.obj) : Nonempty (X ≅ Y) := by
  obtain ⟨e⟩ := nonempty_iso_of_finrank_eq X.obj Y.obj h
  exact ⟨dimNeOne.fullyFaithfulι.preimageIso e⟩

/-- An object of the subcategory is a zero object if and only if its dimension is `0`. -/
theorem isZero_iff_finrank_eq_zero_dimNeOne (X : dimNeOne.FullSubcategory) :
    IsZero X ↔ Module.finrank ℚ X.obj = 0 := by
  rw [← isZero_iff_finrank_eq_zero, IsZero.iff_id_eq_zero, IsZero.iff_id_eq_zero]
  constructor
  · intro h
    have := congrArg dimNeOne.ι.map h
    simpa using this
  · intro h
    apply dimNeOne.ι.map_injective
    simpa using h

/-- In the subcategory, the dimension of a binary biproduct is the sum of the dimensions. -/
theorem finrank_biprod_dimNeOne (Y Z : dimNeOne.FullSubcategory) :
    Module.finrank ℚ (Y ⊞ Z : dimNeOne.FullSubcategory).obj =
      Module.finrank ℚ Y.obj + Module.finrank ℚ Z.obj := by
  have := preservesBinaryBiproduct_of_preservesBiproduct dimNeOne.ι Y Z
  exact (finrank_eq_of_iso (dimNeOne.ι.mapBiprod Y Z)).trans (finrank_biprod _ _)

/-- In the subcategory, the dimension of a finite biproduct is the sum of the dimensions. -/
theorem finrank_biproduct_dimNeOne {n : ℕ} (Y : Fin n → dimNeOne.FullSubcategory) :
    Module.finrank ℚ (⨁ Y : dimNeOne.FullSubcategory).obj =
      ∑ i, Module.finrank ℚ (Y i).obj :=
  (finrank_eq_of_iso (dimNeOne.ι.mapBiproduct Y)).trans (finrank_biproduct _)

/-- The space `ℚⁿ`, for `n ≠ 1`, as an object of the subcategory. -/
def dimNeOneObj (n : ℕ) (h : n ≠ 1) : dimNeOne.FullSubcategory :=
  ⟨FGModuleCat.of ℚ (Fin n → ℚ), fun h1 => h ((Module.finrank_fin_fun ℚ).symm.trans h1)⟩

/-- The dimension of `ℚⁿ`. -/
theorem finrank_dimNeOneObj (n : ℕ) (h : n ≠ 1) :
    Module.finrank ℚ (dimNeOneObj n h).obj = n :=
  Module.finrank_fin_fun ℚ

/-- The indecomposable objects of the subcategory are the spaces of dimension `2` or `3`. -/
theorem indecomposable_iff_dimNeOne (X : dimNeOne.FullSubcategory) :
    Indecomposable X ↔ Module.finrank ℚ X.obj = 2 ∨ Module.finrank ℚ X.obj = 3 := by
  rw [indecomposable_iff_of_rank (fun X : dimNeOne.FullSubcategory => Module.finrank ℚ X.obj)
    finrank_eq_of_iso_dimNeOne finrank_biprod_dimNeOne isZero_iff_finrank_eq_zero_dimNeOne
    nonempty_iso_of_finrank_eq_dimNeOne]
  have hX : Module.finrank ℚ X.obj ≠ 1 := X.property
  constructor
  · rintro ⟨h0, h⟩
    by_contra hc
    have h1 := h (dimNeOneObj 2 (by omega))
      (dimNeOneObj (Module.finrank ℚ X.obj - 2) (by omega))
    simp only [finrank_dimNeOneObj] at h1
    omega
  · intro h23
    refine ⟨by omega, fun Y Z h => ?_⟩
    have hY : Module.finrank ℚ Y.obj ≠ 1 := Y.property
    have hZ : Module.finrank ℚ Z.obj ≠ 1 := Z.property
    omega

/-- Every natural number other than `1` is a finite sum of terms equal to `2` or `3`. -/
theorem exists_sum_two_three (n : ℕ) (h : n ≠ 1) :
    ∃ (k : ℕ) (a : Fin k → ℕ), (∀ i, a i = 2 ∨ a i = 3) ∧ ∑ i, a i = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 4 with hlt | hge
    · interval_cases n
      · exact ⟨0, Fin.elim0, fun i => i.elim0, by simp⟩
      · exact absurd rfl h
      · exact ⟨1, fun _ => 2, fun _ => Or.inl rfl, by simp⟩
      · exact ⟨1, fun _ => 3, fun _ => Or.inr rfl, by simp⟩
    · obtain ⟨k, a, ha, hs⟩ := ih (n - 2) (by omega) (by omega)
      refine ⟨k + 1, Fin.cons 2 a, fun i => ?_, ?_⟩
      · refine Fin.cases ?_ (fun j => ?_) i
        · exact Or.inl rfl
        · simpa using ha j
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, hs]
        omega

/-- Existence holds in the subcategory: every object is a finite biproduct of indecomposable
ones. -/
theorem exists_iso_biproduct_indecomposable_dimNeOne (X : dimNeOne.FullSubcategory) :
    ∃ (n : ℕ) (Y : Fin n → dimNeOne.FullSubcategory),
      (∀ i, Indecomposable (Y i)) ∧ Nonempty (X ≅ ⨁ Y) := by
  obtain ⟨k, a, ha, hs⟩ := exists_sum_two_three (Module.finrank ℚ X.obj) X.property
  have ha1 : ∀ i, a i ≠ 1 := fun i => by rcases ha i with h | h <;> omega
  refine ⟨k, fun i => dimNeOneObj (a i) (ha1 i), fun i => ?_, ?_⟩
  · rw [indecomposable_iff_dimNeOne, finrank_dimNeOneObj]
    exact ha i
  · refine nonempty_iso_of_finrank_eq_dimNeOne _ _ ?_
    rw [finrank_biproduct_dimNeOne]
    simp only [finrank_dimNeOneObj, hs]

/-- Uniqueness fails in the subcategory: three planes and two spaces of dimension `3`, all of
them indecomposable, have isomorphic biproducts. -/
theorem exists_iso_biproduct_three_two_dimNeOne :
    ∃ (Y : Fin 3 → dimNeOne.FullSubcategory) (Z : Fin 2 → dimNeOne.FullSubcategory),
      (∀ i, Indecomposable (Y i)) ∧ (∀ j, Indecomposable (Z j)) ∧
        Nonempty ((⨁ Y : dimNeOne.FullSubcategory) ≅ ⨁ Z) := by
  refine ⟨fun _ => dimNeOneObj 2 (by omega), fun _ => dimNeOneObj 3 (by omega), fun i => ?_,
    fun j => ?_, ?_⟩
  · rw [indecomposable_iff_dimNeOne, finrank_dimNeOneObj]
    exact Or.inl rfl
  · rw [indecomposable_iff_dimNeOne, finrank_dimNeOneObj]
    exact Or.inr rfl
  · refine nonempty_iso_of_finrank_eq_dimNeOne _ _ ?_
    rw [finrank_biproduct_dimNeOne, finrank_biproduct_dimNeOne]
    simp [finrank_dimNeOneObj]

end DimNeOne

end CategoryTheory.KrullSchmidt
