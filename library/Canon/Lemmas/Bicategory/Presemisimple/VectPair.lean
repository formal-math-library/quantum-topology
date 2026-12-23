/-
Pairs of finite-dimensional vector spaces.
-/
import Canon.Lemmas.CategoryTheory.Bicategory.MonoidalSingleObjLinear
import Canon.Lemmas.Semisimple.FiniteSemisimpleOfFamily
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts

/-!
# Pairs of finite-dimensional vector spaces

The pairs of finite-dimensional rational vector spaces, tensored part by part, form a linear
monoidal category which is finite semisimple and whose unit, a line in each part, is not simple.
Its one-object bicategory is a linear 2-category.

## Main definitions and results

* `CategoryTheory.VectPair`: the pairs, with their linear monoidal structure.
* `CategoryTheory.VectPair.isFiniteSemisimpleCategory`: they form a finite semisimple category.
* `CategoryTheory.VectPair.not_simple_tensorUnit`: the unit is not simple.
* `CategoryTheory.VectPair.locallyLinear_deloop`: the one-object bicategory is locally linear.
-/

noncomputable section

namespace CategoryTheory

open Limits MonoidalCategory

/-- Pairs of finite-dimensional rational vector spaces, tensored part by part. -/
abbrev VectPair : Type 1 :=
  FGModuleCat.{0} ℚ × FGModuleCat.{0} ℚ

namespace VectPair

/-- Morphisms of pairs are added part by part. -/
abbrev preadditive : Preadditive VectPair where
  homGroup X Y := inferInstanceAs (AddCommGroup ((X.1 ⟶ Y.1) × (X.2 ⟶ Y.2)))
  add_comp _ _ _ f f' g :=
    Prod.ext (Preadditive.add_comp _ _ _ f.1 f'.1 g.1) (Preadditive.add_comp _ _ _ f.2 f'.2 g.2)
  comp_add _ _ _ f g g' :=
    Prod.ext (Preadditive.comp_add _ _ _ f.1 g.1 g'.1) (Preadditive.comp_add _ _ _ f.2 g.2 g'.2)

attribute [local instance] preadditive

/-- Morphisms of pairs are multiplied by scalars part by part. -/
abbrev linear : Linear ℚ VectPair where
  homModule X Y := inferInstanceAs (Module ℚ ((X.1 ⟶ Y.1) × (X.2 ⟶ Y.2)))
  smul_comp _ _ _ r f g :=
    Prod.ext (Linear.smul_comp _ _ _ r f.1 g.1) (Linear.smul_comp _ _ _ r f.2 g.2)
  comp_smul _ _ _ f r g :=
    Prod.ext (Linear.comp_smul _ _ _ f.1 r g.1) (Linear.comp_smul _ _ _ f.2 r g.2)

attribute [local instance] linear

/-- The tensor product of pairs is additive in each variable. -/
theorem monoidalPreadditive : MonoidalPreadditive VectPair where
  whiskerLeft_zero := Prod.ext MonoidalPreadditive.whiskerLeft_zero
    MonoidalPreadditive.whiskerLeft_zero
  zero_whiskerRight := Prod.ext MonoidalPreadditive.zero_whiskerRight
    MonoidalPreadditive.zero_whiskerRight
  whiskerLeft_add f g := Prod.ext (MonoidalPreadditive.whiskerLeft_add f.1 g.1)
    (MonoidalPreadditive.whiskerLeft_add f.2 g.2)
  add_whiskerRight f g := Prod.ext (MonoidalPreadditive.add_whiskerRight f.1 g.1)
    (MonoidalPreadditive.add_whiskerRight f.2 g.2)

attribute [local instance] monoidalPreadditive

/-- The tensor product of pairs is linear in each variable. -/
theorem monoidalLinear : MonoidalLinear ℚ VectPair where
  whiskerLeft_smul X _ _ r f := Prod.ext (MonoidalLinear.whiskerLeft_smul X.1 r f.1)
    (MonoidalLinear.whiskerLeft_smul X.2 r f.2)
  smul_whiskerRight r _ _ f Z := Prod.ext (MonoidalLinear.smul_whiskerRight r f.1 Z.1)
    (MonoidalLinear.smul_whiskerRight r f.2 Z.2)

attribute [local instance] monoidalLinear

open ZeroObject in
/-- Pairs of finite-dimensional vector spaces have finite biproducts, formed part by part. -/
theorem hasFiniteBiproducts : HasFiniteBiproducts VectPair := by
  have : HasFiniteBiproducts (FGModuleCat.{0} ℚ) := Abelian.hasFiniteBiproducts
  have : HasBinaryBiproducts (FGModuleCat.{0} ℚ) := hasBinaryBiproducts_of_finite_biproducts _
  have : HasZeroObject VectPair :=
    ⟨⟨(0, 0), (IsZero.iff_id_eq_zero _).2
      (Prod.ext ((isZero_zero _).eq_of_src _ _) ((isZero_zero _).eq_of_src _ _))⟩⟩
  have : HasBinaryBiproducts VectPair := ⟨fun X Y =>
    hasBinaryBiproduct_of_total
      { pt := (X.1 ⊞ Y.1, X.2 ⊞ Y.2)
        fst := (biprod.fst, biprod.fst)
        snd := (biprod.snd, biprod.snd)
        inl := (biprod.inl, biprod.inl)
        inr := (biprod.inr, biprod.inr)
        inl_fst := Prod.ext biprod.inl_fst biprod.inl_fst
        inl_snd := Prod.ext biprod.inl_snd biprod.inl_snd
        inr_fst := Prod.ext biprod.inr_fst biprod.inr_fst
        inr_snd := Prod.ext biprod.inr_snd biprod.inr_snd }
      (Prod.ext biprod.total biprod.total)⟩
  have : HasFiniteProducts VectPair := hasFiniteProducts_of_has_binary_and_terminal
  exact HasFiniteBiproducts.of_hasFiniteProducts

/-- The line. -/
abbrev unitLine : FGModuleCat.{0} ℚ :=
  FGModuleCat.of ℚ ℚ

/-- The zero space. -/
abbrev zeroSpace : FGModuleCat.{0} ℚ :=
  FGModuleCat.of ℚ (Fin 0 → ℚ)

/-- The two simple pairs. -/
private def simples : Bool → VectPair
  | true => (unitLine, zeroSpace)
  | false => (zeroSpace, unitLine)

private theorem isZero_zeroSpace : IsZero zeroSpace :=
  (IsZero.iff_id_eq_zero _).2 (FGModuleCat.hom_ext (LinearMap.ext fun _ =>
    Subsingleton.elim (α := Fin 0 → ℚ) _ _))

private theorem id_unitLine_ne_zero : 𝟙 unitLine ≠ 0 := fun h => by
  have h1 := congrArg (fun f : unitLine ⟶ unitLine => f.hom.hom (1 : ℚ)) h
  exact one_ne_zero (α := ℚ) h1

private theorem exists_eq_smul_id (f : unitLine ⟶ unitLine) : ∃ c : ℚ, f = c • 𝟙 unitLine := by
  refine ⟨f.hom.hom (1 : ℚ), ?_⟩
  ext
  change f.hom.hom (1 : ℚ) = f.hom.hom (1 : ℚ) * 1
  rw [mul_one]

/-- The inclusion of the line of a basis vector. -/
private def incl {V : FGModuleCat.{0} ℚ} (i : Fin (Module.finrank ℚ V)) : unitLine ⟶ V :=
  FGModuleCat.ofHom (LinearMap.toSpanSingleton ℚ V (Module.finBasis ℚ V i))

/-- The coordinate of a basis vector. -/
private def coord {V : FGModuleCat.{0} ℚ} (i : Fin (Module.finrank ℚ V)) : V ⟶ unitLine :=
  FGModuleCat.ofHom ((Module.finBasis ℚ V).coord i)

private theorem incl_coord {V : FGModuleCat.{0} ℚ} (i j : Fin (Module.finrank ℚ V)) :
    incl i ≫ coord j = if i = j then 𝟙 unitLine else 0 := by
  ext
  change (Module.finBasis ℚ V).coord j ((1 : ℚ) • Module.finBasis ℚ V i) = _
  rw [one_smul, Module.Basis.coord_apply, Module.Basis.repr_self]
  split_ifs with h <;> simp [h]

private theorem sum_coord_incl (V : FGModuleCat.{0} ℚ) :
    ∑ i, coord (V := V) i ≫ incl i = 𝟙 V := by
  ext v
  change ((forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)).map _).hom v = v
  rw [Functor.map_sum, ModuleCat.hom_sum, LinearMap.sum_apply]
  exact (Module.finBasis ℚ V).sum_repr v

/-- The morphisms of pairs compose part by part. -/
private theorem comp_ext {X Y Z : VectPair} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    (h1 : f.1 ≫ g.1 = h.1) (h2 : f.2 ≫ g.2 = h.2) : f ≫ g = h :=
  Prod.ext h1 h2

/-- The line of a basis vector in one of the two parts, as a retract. -/
private def summand (A : VectPair) :
    Fin (Module.finrank ℚ A.1 + Module.finrank ℚ A.2) →
      Σ b : Bool, (simples b ⟶ A) × (A ⟶ simples b) :=
  Fin.addCases (fun a => ⟨true, ((incl a, 0), (coord a, 0))⟩)
    (fun a => ⟨false, ((0, incl a), (0, coord a))⟩)

private theorem summand_left (A : VectPair) (a : Fin (Module.finrank ℚ A.1)) :
    summand A (Fin.castAdd _ a) = ⟨true, ((incl a, 0), (coord a, 0))⟩ :=
  Fin.addCases_left _

private theorem summand_right (A : VectPair) (a : Fin (Module.finrank ℚ A.2)) :
    summand A (Fin.natAdd _ a) = ⟨false, ((0, incl a), (0, coord a))⟩ :=
  Fin.addCases_right _

private theorem nonempty_decomposition (A : VectPair) :
    Nonempty (Semisimple.Decomposition simples A) := by
  refine ⟨⟨_, fun j => (summand A j).1, fun j => (summand A j).2.1,
    fun j => (summand A j).2.2, fun j => ?_, fun i j hij => ?_, ?_⟩⟩
  · refine Fin.addCases (fun a => ?_) (fun a => ?_) j
    · rw [summand_left]
      exact comp_ext ((incl_coord a a).trans (if_pos rfl)) (isZero_zeroSpace.eq_of_src _ _)
    · rw [summand_right]
      exact comp_ext (isZero_zeroSpace.eq_of_src _ _) ((incl_coord a a).trans (if_pos rfl))
  · revert hij
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;>
      refine Fin.addCases (fun b => ?_) (fun b => ?_) j <;>
      intro hij
    · rw [summand_left, summand_left]
      exact comp_ext ((incl_coord a b).trans (if_neg fun h => hij (by rw [h]))) comp_zero
    · rw [summand_left, summand_right]
      exact comp_ext comp_zero zero_comp
    · rw [summand_right, summand_left]
      exact comp_ext zero_comp comp_zero
    · rw [summand_right, summand_right]
      exact comp_ext comp_zero ((incl_coord a b).trans (if_neg fun h => hij (by rw [h])))
  · have hl : ∀ a, (summand A (Fin.castAdd _ a)).2.2 ≫
        (summand A (Fin.castAdd _ a)).2.1 = ((coord a ≫ incl a, 0) : A ⟶ A) := fun a => by
      rw [summand_left]
      exact comp_ext rfl comp_zero
    have hr : ∀ a, (summand A (Fin.natAdd _ a)).2.2 ≫
        (summand A (Fin.natAdd _ a)).2.1 = ((0, coord a ≫ incl a) : A ⟶ A) := fun a => by
      rw [summand_right]
      exact comp_ext comp_zero rfl
    rw [Fin.sum_univ_add, Finset.sum_congr rfl fun a _ => hl a,
      Finset.sum_congr rfl fun a _ => hr a]
    refine Prod.ext ((?_ : _ = _).trans (sum_coord_incl A.1))
      ((?_ : _ = _).trans (sum_coord_incl A.2))
    · exact (congrArg₂ (· + ·) _root_.Prod.fst_sum (Prod.fst_sum.trans Finset.sum_const_zero)).trans
        (add_zero _)
    · exact (congrArg₂ (· + ·) (Prod.snd_sum.trans Finset.sum_const_zero) Prod.snd_sum).trans
        (zero_add _)

/-- The morphism spaces of pairs of finite-dimensional vector spaces are finite-dimensional. -/
theorem finiteDimensional_hom (X Y : VectPair) : FiniteDimensional ℚ (X ⟶ Y) :=
  inferInstanceAs (Module.Finite ℚ ((X.1 ⟶ Y.1) × (X.2 ⟶ Y.2)))

private theorem id_simples_ne_zero (i : Bool) : 𝟙 (simples i) ≠ 0 := by
  intro h
  cases i
  · exact id_unitLine_ne_zero (congrArg _root_.Prod.snd h)
  · exact id_unitLine_ne_zero (congrArg _root_.Prod.fst h)

/-- Pairs of finite-dimensional vector spaces form a finite semisimple category. -/
theorem isFiniteSemisimpleCategory : IsFiniteSemisimpleCategory VectPair ℚ := by
  have := hasFiniteBiproducts
  refine isFiniteSemisimpleCategory_of_family finiteDimensional_hom (X := simples)
    (fun i j hij => ?_) id_simples_ne_zero (fun i f => ?_) nonempty_decomposition
  · cases i <;> cases j <;> first | exact absurd rfl hij | skip
    · exact ⟨fun f g => Prod.ext (isZero_zeroSpace.eq_of_src _ _)
        (isZero_zeroSpace.eq_of_tgt _ _)⟩
    · exact ⟨fun f g => Prod.ext (isZero_zeroSpace.eq_of_tgt _ _)
        (isZero_zeroSpace.eq_of_src _ _)⟩
  · cases i
    · obtain ⟨c, hc⟩ := exists_eq_smul_id f.2
      exact ⟨c, Prod.ext (isZero_zeroSpace.eq_of_src _ _) hc⟩
    · obtain ⟨c, hc⟩ := exists_eq_smul_id f.1
      exact ⟨c, Prod.ext hc (isZero_zeroSpace.eq_of_src _ _)⟩

/-- The unit is not a simple object: its first part is a proper non-zero subobject. -/
theorem not_simple_tensorUnit : ¬Simple (𝟙_ VectPair) := fun h => by
  let f : (simples true) ⟶ 𝟙_ VectPair := (𝟙 unitLine, 0)
  have : Mono f := ⟨fun g g' hg => Prod.ext
    ((Category.comp_id _).symm.trans
      ((congrArg _root_.Prod.fst hg).trans (Category.comp_id _)))
    (isZero_zeroSpace.eq_of_tgt _ _)⟩
  have hf : f ≠ 0 := fun h0 => id_unitLine_ne_zero (congrArg _root_.Prod.fst h0)
  have := (h.mono_isIso_iff_nonzero f).2 hf
  exact id_unitLine_ne_zero
    ((congrArg _root_.Prod.snd (IsIso.inv_hom_id f)).symm.trans comp_zero)

section Deloop

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom

/-- The one-object bicategory of pairs of vector spaces is a linear 2-category. -/
theorem locallyLinear_deloop : Bicategory.LocallyLinear ℚ (MonoidalSingleObj VectPair) :=
  MonoidalSingleObj.locallyLinear ℚ _ finiteDimensional_hom

end Deloop

end VectPair

end CategoryTheory
