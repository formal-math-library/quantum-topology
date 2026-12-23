import Canon.CategoryTheory.Monoidal.Fusion.GlobalDimension
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.FieldTheory.IsAlgClosed.Basic

universe u

open CategoryTheory Limits

namespace NumSimpleObjectsOverRat

variable (K : Type u) [Field K]

/-- The line `K` is a simple object of `FGModuleCat K`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds, §1.2.4,
unnumbered (recalled), pdf p. 19.

Catalogue: qt-def-number-of-simple-objects-of-a-semisimple-category. -/
instance simple_line : Simple (FGModuleCat.of K K) := by
  have : Simple ((forget₂ (FGModuleCat.{u} K) (ModuleCat.{u} K)).obj (FGModuleCat.of K K)) :=
    simple_of_finrank_eq_one (k := K) (Module.finrank_self K)
  exact (forget₂ (FGModuleCat K) (ModuleCat K)).simple_of_simple_obj _

/-- Every finite-dimensional vector space is a direct sum of lines, one for each basis vector.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds, §1.2.4,
unnumbered (recalled), pdf p. 19.

Catalogue: qt-def-number-of-simple-objects-of-a-semisimple-category. -/
theorem isSemisimpleObject (V : FGModuleCat.{u} K) : IsSemisimpleObject V := by
  let b := Module.finBasis K V
  refine ⟨Module.finrank K V, fun _ => FGModuleCat.of K K,
    { pt := V
      π := fun i => FGModuleCat.ofHom (b.coord i)
      ι := fun i => FGModuleCat.ofHom (LinearMap.toSpanSingleton K V (b i))
      ι_π := fun i j => ?_ }, fun _ => inferInstance, ⟨isBilimitOfTotal _ ?_⟩, ⟨Iso.refl _⟩⟩
  · ext
    change b.coord j ((1 : K) • b i) = _
    rw [one_smul, Module.Basis.coord_apply, Module.Basis.repr_self]
    by_cases h : i = j
    · subst h; simp only [Finsupp.single_eq_same, ↓reduceDIte, eqToHom_refl,
        ObjectProperty.FullSubcategory.id_hom, ModuleCat.hom_id, LinearMap.id_coe, id_eq]
    · simp only [ne_eq, h, not_false_eq_true, Finsupp.single_eq_of_ne', ↓reduceDIte,
        ObjectProperty.zero_hom, ModuleCat.hom_zero, LinearMap.zero_apply]
  · ext v
    change ((forget₂ (FGModuleCat.{u} K) (ModuleCat.{u} K)).map _).hom v = v
    rw [Functor.map_sum, ModuleCat.hom_sum, LinearMap.sum_apply]
    exact b.sum_repr v

/-- Every simple object of `FGModuleCat K` is isomorphic to the line `K`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds, §1.2.4,
unnumbered (recalled), pdf p. 19.

Catalogue: qt-def-number-of-simple-objects-of-a-semisimple-category. -/
theorem nonempty_iso_line (V : FGModuleCat.{u} K) [Simple V] :
    Nonempty (V ≅ FGModuleCat.of K K) := by
  have hnt : Nontrivial V := by
    by_contra hV
    rw [not_nontrivial_iff_subsingleton] at hV
    refine Simple.not_isZero V ((IsZero.iff_id_eq_zero _).2 ?_)
    ext x
    exact Subsingleton.elim _ _
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let f : FGModuleCat.of K K ⟶ V := FGModuleCat.ofHom (LinearMap.toSpanSingleton K V v)
  have hinj : Function.Injective (LinearMap.toSpanSingleton K V v) := smul_left_injective K hv
  have : Mono f := (ModuleCat.isFG K).ι.mono_of_mono_map
    ((ModuleCat.mono_iff_injective _).2 hinj)
  have hf : f ≠ 0 := fun h => hv (by
    have := congrArg (fun g : FGModuleCat.of K K ⟶ V => g.hom.hom (1 : K)) h
    change LinearMap.toSpanSingleton K V v 1 = 0 at this
    rwa [LinearMap.toSpanSingleton_apply, one_smul] at this)
  have := isIso_of_mono_of_nonzero hf
  exact ⟨(asIso f).symm⟩

/-- All simple objects of `FGModuleCat K` are isomorphic, so there is at most one isomorphism
class of simple objects.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds, §1.2.4,
unnumbered (recalled), pdf p. 19.

Catalogue: qt-def-number-of-simple-objects-of-a-semisimple-category. -/
theorem subsingleton_simpleClasses :
    Subsingleton {x : Quotient (isIsomorphicSetoid (FGModuleCat.{u} K)) // Simple x.out} :=
  ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => Subtype.ext <| by
    obtain ⟨e⟩ := nonempty_iso_line K x.out
    obtain ⟨e'⟩ := nonempty_iso_line K y.out
    calc x = Quotient.mk _ x.out := (Quotient.out_eq x).symm
      _ = Quotient.mk _ y.out := Quotient.sound ⟨e ≪≫ e'.symm⟩
      _ = y := Quotient.out_eq y⟩

/-- `Vec_K = FGModuleCat K` is a finite semisimple category over any field `K`, so its number
of simple objects is defined.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds, §1.2.4,
unnumbered (recalled), pdf p. 19.

Catalogue: qt-def-number-of-simple-objects-of-a-semisimple-category. -/
theorem isFiniteSemisimpleCategory : IsFiniteSemisimpleCategory (FGModuleCat.{u} K) K where
  isSemisimpleObject := isSemisimpleObject K
  comp_ne_zero := fun {X Y Z} _ _ _ {f g} hf hg hfg => by
    have := isIso_of_hom_simple hf
    exact hg (by rw [← IsIso.inv_hom_id_assoc f g, hfg, comp_zero])
  toHasFiniteBiproducts := Abelian.hasFiniteBiproducts
  toIsIdempotentComplete := inferInstance
  finiteDimensional_hom := fun _ _ => inferInstance
  finite_simpleClasses := @Finite.of_subsingleton _ (subsingleton_simpleClasses K)

/-- The number of simple objects of `Vec_K` is `1`, over any field `K`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds, §1.2.4,
unnumbered (recalled), pdf p. 19.
Catalogue: qt-def-number-of-simple-objects-of-a-semisimple-category. -/
theorem numSimpleObjects_eq_one :
    @numSimpleObjects (FGModuleCat.{u} K) _ _ K _ _ (isFiniteSemisimpleCategory K) = 1 :=
  Nat.card_eq_one_iff_unique.2 ⟨subsingleton_simpleClasses K,
    ⟨⟨Quotient.mk _ (FGModuleCat.of K K),
      Simple.of_iso (Quotient.mk_out (s := isIsomorphicSetoid _) (FGModuleCat.of K K)).some⟩⟩⟩

/-- No rational number squares to `2`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds, §1.2.4,
unnumbered (recalled), pdf p. 19.

Catalogue: qt-def-number-of-simple-objects-of-a-semisimple-category. -/
theorem not_exists_mul_self_eq_two : ¬ ∃ q : ℚ, q * q = 2 := by
  rintro ⟨q, hq⟩
  have h : IsSquare (2 : ℚ) := ⟨q, hq.symm⟩
  rw [Rat.isSquare_iff] at h
  obtain ⟨r, hr⟩ := h.1
  have hr' : r * r = 2 := hr.symm
  have h1 : r ≤ 1 := by nlinarith
  have h2 : -1 ≤ r := by nlinarith
  interval_cases r <;> simp at hr'

/-- The scalars of the witness are not algebraically closed: `X² - 2` has no root in `ℚ`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds, §1.2.4,
unnumbered (recalled), pdf p. 19.
Catalogue: qt-def-number-of-simple-objects-of-a-semisimple-category. -/
theorem not_isAlgClosed_rat : ¬ IsAlgClosed ℚ := fun _ => by
  obtain ⟨q, hq⟩ := IsAlgClosed.exists_pow_nat_eq (2 : ℚ) two_pos
  exact not_exists_mul_self_eq_two ⟨q, by rw [← pow_two]; exact hq⟩

/-- No endomorphism of the simple object `ℚ` of `Vec_ℚ` squares to `𝟙 + 𝟙`: an endomorphism is
multiplication by a rational number `q`, and `q * q = 2` has no rational solution. So the
endomorphism algebra of this simple object is not an algebraically closed field.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds, §1.2.4,
unnumbered (recalled), pdf p. 19.
Catalogue: qt-def-number-of-simple-objects-of-a-semisimple-category. -/
theorem not_exists_comp_self_eq_two :
    ¬ ∃ f : FGModuleCat.of ℚ ℚ ⟶ FGModuleCat.of ℚ ℚ, f ≫ f = 𝟙 _ + 𝟙 _ := by
  rintro ⟨f, hf⟩
  have h := congrArg (fun g : FGModuleCat.of ℚ ℚ ⟶ FGModuleCat.of ℚ ℚ => g.hom.hom (1 : ℚ)) hf
  have hq : ∀ x : ℚ, f.hom.hom x = x * f.hom.hom 1 := fun x => by
    conv_lhs => rw [← mul_one x]
    exact f.hom.hom.map_smul x 1
  refine not_exists_mul_self_eq_two ⟨f.hom.hom 1, ?_⟩
  have h' : f.hom.hom (f.hom.hom 1) = 1 + 1 := h
  rw [hq] at h'
  rw [h']
  norm_num

/-- `Vec_ℚ` admits no linear structure over an algebraically closed field `L`, whatever its
characteristic: a root `c` of `X² - 2` in `L` would make `c • 𝟙` an endomorphism of the line
`ℚ` squaring to `𝟙 + 𝟙`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds, §1.2.4,
unnumbered (recalled), pdf p. 19.
Catalogue: qt-def-number-of-simple-objects-of-a-semisimple-category. -/
theorem isEmpty_linear_of_isAlgClosed (L : Type*) [Field L] [IsAlgClosed L] :
    IsEmpty (Linear L (FGModuleCat.{0} ℚ)) := by
  refine ⟨fun _ => ?_⟩
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (2 : L) two_pos
  refine not_exists_comp_self_eq_two ⟨c • 𝟙 _, ?_⟩
  rw [Linear.smul_comp, Linear.comp_smul, smul_smul, ← pow_two, hc, two_smul, Category.id_comp]

/-- The number of simple objects of `Vec_ℚ` is `1`, while the source's standing base field is
absent: `ℚ` is not algebraically closed, and `Vec_ℚ` is linear over no algebraically closed
field `L : Type`. It is not degenerate: the count is that of a category with a nonzero object.
Regime: the source counts over an algebraically closed base field of characteristic zero, where
`End(S)` is the base field; the library's count is that of a finite semisimple category over any
field.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds, §1.2.4,
unnumbered (recalled), pdf p. 19.
Catalogue: qt-def-number-of-simple-objects-of-a-semisimple-category. -/
theorem rat_numSimpleObjects_eq_one_and_not_source_case :
    @numSimpleObjects (FGModuleCat.{0} ℚ) _ _ ℚ _ _ (isFiniteSemisimpleCategory ℚ) = 1 ∧
      ¬ IsAlgClosed ℚ ∧
      ∀ (L : Type) [Field L] [IsAlgClosed L], IsEmpty (Linear L (FGModuleCat.{0} ℚ)) :=
  ⟨numSimpleObjects_eq_one ℚ, not_isAlgClosed_rat,
    fun L _ _ => isEmpty_linear_of_isAlgClosed L⟩

/-- The printed case given back: over the algebraically closed field `ℂ` of characteristic
zero, the number of simple objects of `Vec_ℂ` is `1`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds, §1.2.4,
unnumbered (recalled), pdf p. 19.
Catalogue: qt-def-number-of-simple-objects-of-a-semisimple-category. -/
theorem complex_numSimpleObjects_eq_one_source_case :
    @numSimpleObjects (FGModuleCat.{0} ℂ) _ _ ℂ _ _ (isFiniteSemisimpleCategory ℂ) = 1 ∧
      IsAlgClosed ℂ ∧ CharZero ℂ :=
  ⟨numSimpleObjects_eq_one ℂ, Complex.isAlgClosed, inferInstance⟩

end NumSimpleObjectsOverRat
