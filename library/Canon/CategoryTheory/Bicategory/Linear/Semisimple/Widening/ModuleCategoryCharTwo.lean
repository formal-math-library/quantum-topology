import Canon.CategoryTheory.Bicategory.Linear.Semisimple
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.CategoryTheory.Preadditive.Schur

namespace SemisimpleModCatWidening

open CategoryTheory Limits MonoidalCategory

variable (K : Type) [Field K]

/-- The field `K`, as a one-dimensional `K`-vector space, is a simple object of `Vec_K`. -/
theorem simple_self : Simple (FGModuleCat.of K K) := by
  have : Simple ((forget₂ (FGModuleCat.{0} K) (ModuleCat.{0} K)).obj (FGModuleCat.of K K)) :=
    simple_of_finrank_eq_one (k := K) (Module.finrank_self K)
  exact (forget₂ (FGModuleCat K) (ModuleCat K)).simple_of_simple_obj _

/-- Every finite-dimensional vector space `V` is semisimple: it is a finite direct sum of copies
of the line `K`, one for each vector of a basis. -/
theorem isSemisimpleObject_fg (V : FGModuleCat.{0} K) : IsSemisimpleObject V := by
  have := simple_self K
  let b := Module.finBasis K V
  refine ⟨Module.finrank K V, fun _ => FGModuleCat.of K K,
    { pt := V
      π := fun i => FGModuleCat.ofHom (b.coord i)
      ι := fun i => FGModuleCat.ofHom (LinearMap.toSpanSingleton K V (b i))
      ι_π := fun i j => ?_ },
    fun _ => inferInstance, ⟨isBilimitOfTotal _ ?_⟩, ⟨Iso.refl _⟩⟩
  · ext
    change b.coord j ((1 : K) • b i) = _
    rw [one_smul, Module.Basis.coord_apply, Module.Basis.repr_self]
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  · ext v
    change ((forget₂ (FGModuleCat.{0} K) (ModuleCat.{0} K)).map _).hom v = v
    rw [Functor.map_sum, ModuleCat.hom_sum, LinearMap.sum_apply]
    exact b.sum_repr v

/-- Every simple finite-dimensional vector space is isomorphic to the line `K`. -/
theorem nonempty_iso_self_of_simple (V : FGModuleCat.{0} K) [Simple V] :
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
  have : Simple (FGModuleCat.of K K) := simple_self K
  have hf : f ≠ 0 := fun h => hv (by
    have := congrArg (fun g : FGModuleCat.of K K ⟶ V => g.hom.hom (1 : K)) h
    change LinearMap.toSpanSingleton K V v 1 = 0 at this
    rwa [LinearMap.toSpanSingleton_apply, one_smul] at this)
  have := isIso_of_mono_of_nonzero hf
  exact ⟨(asIso f).symm⟩

/-- `Vec_K` is a finite semisimple category over any field `K`: every space is a finite direct
sum of lines, and every simple object is a line. -/
theorem isFiniteSemisimpleCategory_fg : IsFiniteSemisimpleCategory (FGModuleCat.{0} K) where
  isSemisimpleObject := isSemisimpleObject_fg K
  comp_ne_zero := fun {X Y Z} _ _ _ {f g} hf hg hfg => by
    have := isIso_of_hom_simple hf
    exact hg (by rw [← IsIso.inv_hom_id_assoc f g, hfg, comp_zero])
  toHasFiniteBiproducts := Abelian.hasFiniteBiproducts
  toIsIdempotentComplete := inferInstance
  finiteDimensional_hom := fun _ _ => inferInstance
  finite_simpleClasses := @Finite.of_subsingleton _
    ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => Subtype.ext <| by
      obtain ⟨e⟩ := nonempty_iso_self_of_simple K x.out
      obtain ⟨e'⟩ := nonempty_iso_self_of_simple K y.out
      calc x = Quotient.mk _ x.out := (Quotient.out_eq x).symm
        _ = Quotient.mk _ y.out := Quotient.sound ⟨e ≪≫ e'.symm⟩
        _ = y := Quotient.out_eq y⟩

/-- The right action of a linear monoidal category on itself by `⊗` is bilinear. -/
theorem isLinearRightAction_self (C : Type*) [Category C] [Preadditive C] [Linear K C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear K C] :
    IsLinearRightAction K C C := by
  refine IsLinearRightAction.mk ?_ ?_ ?_ ?_ <;> intros <;>
    first
    | exact MonoidalPreadditive.add_whiskerRight (C := C) _ _
    | exact MonoidalPreadditive.whiskerLeft_add (C := C) _ _
    | exact MonoidalLinear.smul_whiskerRight (R := K) (C := C) _ _ _
    | exact MonoidalLinear.whiskerLeft_smul (R := K) (C := C) _ _ _

/-- The regular module `Vec_K` over `Vec_K`, `⊗` as the action, an object of the declaration over
any field `K`. -/
noncomputable def regular : FinSemisimpleRightModCat.{0, 0, 1, 0, 1} K (FGModuleCat.{0} K) where
  carrier := FGModuleCat.{0} K
  isLinearRightAction := isLinearRightAction_self K (FGModuleCat.{0} K)
  finiteDimensional_hom _ _ := inferInstance
  isFiniteSemisimpleCategory := isFiniteSemisimpleCategory_fg K

/-- The witness: the regular module `Vec_{𝔽₂}` over `Vec_{𝔽₂}`, over the field `ZMod 2`. Not
degenerate: its carrier has the nonzero simple object `𝔽₂`. -/
noncomputable def regularVecZModTwo :
    FinSemisimpleRightModCat.{0, 0, 1, 0, 1} (ZMod 2) (FGModuleCat.{0} (ZMod 2)) :=
  regular (ZMod 2)

/-- The carrier of the witness is `Vec_{𝔽₂}` itself. -/
theorem regularVecZModTwo_carrier : regularVecZModTwo.carrier = FGModuleCat.{0} (ZMod 2) := rfl

/-- The carrier of the witness has a simple, hence nonzero, object. -/
theorem simple_regularVecZModTwo : Simple (FGModuleCat.of (ZMod 2) (ZMod 2)) :=
  simple_self (ZMod 2)

/-- The source's standing assumption fails of the witness's field: `ZMod 2` is not of
characteristic zero. -/
theorem not_charZero_zmod_two : ¬CharZero (ZMod 2) := fun _ =>
  (Nat.cast_ne_zero (R := ZMod 2)).2 two_ne_zero (ZMod.natCast_self 2)

/-- The source's standing assumption, `k` algebraically closed of characteristic zero, fails of
`k = ZMod 2`. -/
theorem not_isAlgClosed_and_charZero_zmod_two : ¬(IsAlgClosed (ZMod 2) ∧ CharZero (ZMod 2)) :=
  fun h => not_charZero_zmod_two h.2

/-- The printed case: an object over `ℂ` with carrier `Vec_ℂ` (the regular module) exists, and `ℂ`
is
algebraically closed of characteristic zero. -/
theorem exists_regular_complex :
    (∃ M : FinSemisimpleRightModCat.{0, 0, 1, 0, 1} ℂ (FGModuleCat.{0} ℂ),
      M.carrier = FGModuleCat.{0} ℂ) ∧ (IsAlgClosed ℂ ∧ CharZero ℂ) :=
  ⟨⟨regular ℂ, rfl⟩, Complex.isAlgClosed, inferInstance⟩

end SemisimpleModCatWidening
