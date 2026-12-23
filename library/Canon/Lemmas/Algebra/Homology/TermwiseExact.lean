/-
The termwise functors of complexes that preserve quasi-isomorphisms are the exact ones.
-/
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# Termwise functors that preserve quasi-isomorphisms

An additive functor applied termwise preserves quasi-isomorphisms exactly if it is exact: a short
exact sequence is a complex quasi-isomorphic to zero.  The tensor product with the integers modulo
two is not exact.

## Main statements

* `CochainComplex.forall_quasiIso_map_iff`: the criterion.
* `CochainComplex.not_preservesFiniteLimits_tensorLeft`: the example.
-/

noncomputable section

universe v₁ v₂ u₁ u₂

open CategoryTheory Limits HomologicalComplex
open scoped ZeroObject

namespace CochainComplex

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] {D : Type u₂} [Category.{v₂} D] [Abelian D]

namespace OfShortComplex

/-- The terms of a short complex, put in the degrees `0`, `1` and `2`. -/
def term (S : ShortComplex C) : ℤ → C
  | 0 => S.X₁
  | 1 => S.X₂
  | 2 => S.X₃
  | _ => 0

/-- The maps of a short complex, as differentials. -/
def diff (S : ShortComplex C) : ∀ n : ℤ, term S n ⟶ term S (n + 1)
  | 0 => S.f
  | 1 => S.g
  | _ => 0

/-- Two successive differentials compose to zero. -/
theorem diff_comp (S : ShortComplex C) : ∀ n : ℤ, diff S n ≫ diff S (n + 1) = 0
  | 0 => S.zero
  | 1 => comp_zero
  | (_ + 2 : ℕ) => zero_comp
  | .negSucc _ => zero_comp

end OfShortComplex

/-- A short complex as a cochain complex in the degrees `0`, `1` and `2`. -/
abbrev ofShortComplex (S : ShortComplex C) : CochainComplex C ℤ :=
  of (OfShortComplex.term S) (OfShortComplex.diff S) (OfShortComplex.diff_comp S)

/-- The differential of degree `0` is the first map. -/
theorem ofShortComplex_d_zero (S : ShortComplex C) : (ofShortComplex S).d 0 1 = S.f :=
  of_d _ (OfShortComplex.diff S) 0

/-- The differential of degree `1` is the second map. -/
theorem ofShortComplex_d_one (S : ShortComplex C) : (ofShortComplex S).d 1 2 = S.g :=
  of_d _ (OfShortComplex.diff S) 1

/-- The short complex around the degree `1` is the given one. -/
def ofShortComplexSc (S : ShortComplex C) : (ofShortComplex S).sc' 0 1 2 ≅ S :=
  ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ((Category.id_comp _).trans ((ofShortComplex_d_zero S).symm.trans (Category.comp_id _).symm))
    ((Category.id_comp _).trans ((ofShortComplex_d_one S).symm.trans (Category.comp_id _).symm))

/-- A short exact sequence is an acyclic complex. -/
theorem ofShortComplex_acyclic {S : ShortComplex C} (hS : S.ShortExact) :
    (ofShortComplex S).Acyclic
  | 0 => by
    refine (exactAt_iff' _ (-1) 0 1 (by simp) (by simp)).2
      ((ShortComplex.exact_iff_mono _ ((isZero_zero C).eq_of_src _ _)).2 ?_)
    exact (congrArg (Mono ·) (ofShortComplex_d_zero S)).mpr hS.mono_f
  | 1 => (exactAt_iff' _ 0 1 2 (by simp) (by simp)).2
    ((ShortComplex.exact_iff_of_iso (ofShortComplexSc S)).2 hS.exact)
  | 2 => by
    refine (exactAt_iff' _ 1 2 3 (by simp) (by simp)).2
      ((ShortComplex.exact_iff_epi _ ((isZero_zero C).eq_of_tgt _ _)).2 ?_)
    exact (congrArg (Epi ·) (ofShortComplex_d_one S)).mpr hS.epi_g
  | (_ + 3 : ℕ) => .of_isZero (isZero_zero C)
  | .negSucc _ => .of_isZero (isZero_zero C)

/-- If an additive functor applied termwise preserves quasi-isomorphisms, then it preserves short
exact sequences. -/
theorem shortExact_map_of_quasiIso_map (H : C ⥤ D) [H.Additive]
    (h : ∀ {K L : CochainComplex C ℤ} (f : K ⟶ L) [QuasiIso f],
      QuasiIso ((H.mapHomologicalComplex (ComplexShape.up ℤ)).map f)) {S : ShortComplex C}
    (hS : S.ShortExact) : (S.map H).ShortExact := by
  have hz : IsZero (0 : CochainComplex C ℤ) := Limits.isZero_zero _
  have : QuasiIso (0 : ofShortComplex S ⟶ 0) := ⟨fun i =>
    (quasiIsoAt_iff_exactAt _ i (ofShortComplex_acyclic hS i)).2 (acyclic_of_isZero _ hz i)⟩
  have := h (0 : ofShortComplex S ⟶ 0)
  have ha (i : ℤ) :
      ((H.mapHomologicalComplex (ComplexShape.up ℤ)).obj (ofShortComplex S)).ExactAt i :=
    (exactAt_iff_of_quasiIsoAt ((H.mapHomologicalComplex _).map (0 : ofShortComplex S ⟶ 0)) i).2
      (acyclic_of_isZero _ (Functor.map_isZero _ hz) i)
  have h0 := (exactAt_iff' _ (-1) 0 1 (by simp) (by simp)).1 (ha 0)
  have h1 := (exactAt_iff' _ 0 1 2 (by simp) (by simp)).1 (ha 1)
  have h2 := (exactAt_iff' _ 1 2 3 (by simp) (by simp)).1 (ha 2)
  have hf := (ShortComplex.exact_iff_mono _ ((H.map_isZero (isZero_zero C)).eq_of_src _ _)).1 h0
  have hg := (ShortComplex.exact_iff_epi _ ((H.map_isZero (isZero_zero C)).eq_of_tgt _ _)).1 h2
  refine @ShortComplex.ShortExact.mk _ _ _ _
    ((ShortComplex.exact_iff_of_iso (H.mapShortComplex.mapIso (ofShortComplexSc S))).1 h1) ?_ ?_
  · exact (congrArg (fun f => Mono (H.map f)) (ofShortComplex_d_zero S)).mp hf
  · exact (congrArg (fun f => Epi (H.map f)) (ofShortComplex_d_one S)).mp hg

/-- An additive functor applied termwise preserves quasi-isomorphisms exactly if it is exact. -/
theorem forall_quasiIso_map_iff (H : C ⥤ D) [H.Additive] :
    (∀ {K L : CochainComplex C ℤ} (f : K ⟶ L) [QuasiIso f],
      QuasiIso ((H.mapHomologicalComplex (ComplexShape.up ℤ)).map f)) ↔
      PreservesFiniteLimits H ∧ PreservesFiniteColimits H :=
  ⟨fun h => (H.exact_tfae.out 0 3).1 fun _ => shortExact_map_of_quasiIso_map H h,
    fun ⟨_, _⟩ _ _ _ => inferInstance⟩

/-- The tensor product with the integers modulo two is not exact: it maps the injective doubling of
the integers to zero. -/
theorem not_preservesFiniteLimits_tensorLeft :
    ¬ PreservesFiniteLimits (MonoidalCategory.tensorLeft (ModuleCat.of ℤ (ZMod 2))) := fun _ => by
  let f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ := (2 : ℤ) • 𝟙 _
  have hf : Mono f := (ModuleCat.mono_iff_injective f).2 fun _ _ hab =>
    mul_left_cancel₀ (two_ne_zero (α := ℤ)) hab
  have h2 : (2 : ℤ) • 𝟙 (ModuleCat.of ℤ (ZMod 2)) = 0 := by
    ext x
    change (2 : ℤ) • x = 0
    revert x
    decide
  have h0 : (MonoidalCategory.tensorLeft (ModuleCat.of ℤ (ZMod 2))).map f = 0 := by
    have e : (MonoidalCategory.tensorLeft (ModuleCat.of ℤ (ZMod 2))).map f =
        (MonoidalCategory.tensorRight (ModuleCat.of ℤ ℤ)).map
          ((2 : ℤ) • 𝟙 (ModuleCat.of ℤ (ZMod 2))) := by
      rw [Functor.map_zsmul, Functor.map_zsmul, CategoryTheory.Functor.map_id,
        CategoryTheory.Functor.map_id]
      rfl
    rw [e, h2, Functor.map_zero]
  have hz : IsZero (ModuleCat.of ℤ (ZMod 2)) := (IsZero.of_mono_eq_zero _ h0).of_iso
    (MonoidalCategory.rightUnitor (ModuleCat.of ℤ (ZMod 2))).symm
  exact absurd (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (hz.eq_of_src (𝟙 _) 0))
    (1 : ZMod 2)) (by decide)

end CochainComplex

end
